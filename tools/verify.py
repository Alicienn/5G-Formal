"""Produce the evidence of every rule, and the catalogue of objects. Nothing is declared: both are found in the compiled library.

    python tools/verify.py            build, check, and write evidence.json, objects.json and coherence.json in status/
    python tools/verify.py --dry      same work, write nothing: to try a draft
    python tools/verify.py --check    same work, and fail if these files say anything else; right after a run of verify.py it only sees that nothing has moved, except in the CI

What was worked out for a file, a rule or a pair is kept in .cache/kept under the hash of all that it depends on. VERIFY_FRESH=1 ignores it, as the CI does. VERIFY_JOBS=n sets how many programs run at once.

1. Sources: no construct that could fool Lean or this program, every clause cited exists.
2. Lean builds the library. A rule carries a situation that respects it and one that breaks it, both proved: the kernel checks them.
3. The axioms of each rule are listed. Only the three standard ones are accepted, so a `sorry` or `native_decide` leaves it unproved.
4. Each rule with a watch is held against every capture. Packets sent by our own scripts are never judged.
5. Objects, that is every type and function the rules are written with, are listed for tools/find.py. A type says in its documentation what it is and where
   3GPP defines it. Two objects with a common name, or the same content, are refused unless one says why they differ:

       /-- A network slice, as the core network names it.
       From: 23.003 28.4.2, 29.571 5.4.4.2          (or `From: none, REASON` for a type that 3GPP does not define)
       Also: S-NSSAI, slice                         (other names)
       Differs: FiveG.Rrc.Snssai, REASON -/         (only when the program asks)
6. Coherence, for tools/coherence.py: which rules hold together. Its header says how.
A rule is known by the digest of what a reader must see: its text and all it rests on, without comments or proofs of other lemmas, and without the names of a list of names
that nothing else in it says (`meaning`): a word added to a vocabulary does not lapse the reviews of the rules that do not use it. Nor do the clauses that the rule cites count (`uncited`):
a reader judges it under one clause and sees only that one, and a clause that the rule comes to cite waits for its own reading.
"""
import collections, contextlib, functools, hashlib, inspect, json, os, re, subprocess, sys, tempfile, threading, time, zlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import build

ROOT = Path(__file__).resolve().parent.parent
SIDE = int(os.environ.get("VERIFY_JOBS") or min(3, os.cpu_count() or 1))      # Lean processes at the same time; each one loads the library
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"#\w+|\b(axiom|unsafe|partial|native_decide|implemented_by|extern|opaque|include_str|run_cmd|run_tac|run_elab|run_meta|by_elab|elab|elab_rules|macro|macro_rules|"
                       r"syntax|notation|infix[lr]?|prefix|postfix|initialize|builtin_initialize|csimp|debug|IO|attribute|variable|unsafeCast|unsafeIO|dbg_trace|reduceBool|ofReduceBool)\b")


class Fail(Exception): pass


def strip(src):
    """Same number of lines, without comments. Strings are kept."""
    out, i, depth = [], 0, 0
    while i < len(src):
        two = src[i:i + 2]
        if depth == 0 and src[i] == '"':
            m = re.compile(r'"(?:\\.|[^"\\])*"', re.S).match(src, i); t = m[0] if m else '"'; out.append(t); i += len(t)
        elif two == "/-": depth += 1; i += 2
        elif two == "-/" and depth: depth -= 1; i += 2
        elif depth: out.append("\n" if src[i] == "\n" else ""); i += 1
        elif two == "--":
            while i < len(src) and src[i] != "\n": i += 1
        else: out.append(src[i]); i += 1
    return "".join(out)


def library(root): return sorted(p for p in (root / "FiveG").rglob("*.lean") if p != root / "FiveG/Rule.lean")
def module(root, p): return ".".join(p.relative_to(root).with_suffix("").parts)


def run(root, *args, timeout=1800, light=False):
    """The output of a program. Light: it does not load the library, so it needs no slot."""
    if args[:2] == ("lake", "build"): r = build.build(root, *args[2:])
    else:
        with contextlib.nullcontext() if light else build.slot("run"): r = subprocess.run([str(a) for a in args], cwd=root, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
    if r.returncode: raise Fail(f"{' '.join(map(str, args[:4]))}: " + (r.stdout + r.stderr).strip()[-3000:])
    return r.stdout


def side_by_side(f, items):
    """[f(x) for x in items], several at the same time, in the order of the items."""
    with ThreadPoolExecutor(SIDE) as ex: return list(ex.map(f, items))


def warned(out):
    """Refuse the Lean warnings that a successful build prints and nobody would see. Lake prints them again when nothing has to be rebuilt.
    `sorry` is left out: it makes a rule that is not proved, which the evidence says."""
    found = {}
    for f, l, w in re.findall(r"^warning: (FiveG[^:\n]*\.lean):(\d+):\d+: (.*)", out.replace("\\", "/"), re.M):
        if "sorry" not in w: found.setdefault(f, []).append(f"line {l}, {w}")
    if new := [f"{f}: {len(w)} Lean warnings. The first: {w[0]}" for f, w in sorted(found.items())]: raise Fail("\n".join(new))


def lint(root):
    for p in library(root):
        raw = p.read_text(encoding="utf-8")
        if re.search(r"""'\\?"'|\br#*\"""", raw): raise Fail(f"{p.relative_to(root).as_posix()}: quote characters and raw strings are not allowed, they could hide code")
        src = re.sub(r'"(?:\\.|[^"\\])*"', '""', strip(raw))
        if m := FORBIDDEN.search(src): raise Fail(f"{p.relative_to(root).as_posix()}:{src[:m.start()].count(chr(10)) + 1}: {m[0]} is not allowed")
        for i in re.findall(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([\w.]+)", src, re.M):
            if not i.startswith(("FiveG", "Init", "Std")): raise Fail(f"{p.relative_to(root).as_posix()}: may not import {i}")


def stamps(root, mods):
    """{module: the hash that lake gave to all that its compiled form depends on: its text, its imports with theirs, its options, the version of Lean}. Nothing where lake left none."""
    out = {}
    for m in mods:
        try: out[m] = json.loads((root / ".lake/build/lib/lean" / Path(*m.split("."))).with_suffix(".trace").read_text(encoding="utf-8")).get("depHash")
        except (OSError, ValueError): pass
    return out


def kept(root, kind, keys, make):
    """{name: value} for `keys`, {name: key}. `make` gives the values of the names whose key was never seen; a key says all that a value depends on, or is empty, and then nothing is kept.
    A fresh copy of the repository has nothing kept, so the CI works everything out again. VERIFY_FRESH=1 does it here."""
    d = root / ".cache/kept" / kind; d.mkdir(parents=True, exist_ok=True); out = {}; place = lambda n: d / (hashlib.sha256(f"{n}\0{keys[n]}".encode()).hexdigest()[:40] + ".z")
    for n in keys:
        if keys[n] and not os.environ.get("VERIFY_FRESH"):
            try: out[n] = json.loads(zlib.decompress(place(n).read_bytes())); os.utime(place(n))
            except (OSError, ValueError, zlib.error): pass
    new = make([n for n in keys if n not in out]) if len(out) < len(keys) else {}
    for n, v in new.items():
        if keys[n]: t = place(n).with_suffix(f".{os.getpid()}"); t.write_bytes(zlib.compress(json.dumps(v).encode(), 1)); os.replace(t, place(n))
    for f in d.iterdir():                                     # what no run used for a week
        with contextlib.suppress(OSError):
            if time.time() - f.stat().st_mtime > 7 * 86400: f.unlink()
    return out | new


def extractor(once=threading.Lock(), done=[]):
    """Build the program of Extract.lean, once: two threads that build it together replace it while one of them runs it."""
    with once:
        if not done: run(ROOT, "lake", "build", "extract"); done.append(True)


def extracted(root, mods):
    """The lines of Extract.lean. They are kept for each file, under the hash of all that it depends on."""
    st = stamps(root, mods); how = hashlib.sha256((ROOT / "tools/Extract.lean").read_bytes()).hexdigest()
    def make(todo):
        n = SIDE if len(todo) > 20 else 1; out = {m: [] for m in todo}      # a few files are not worth more than one process
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:   # a command line cannot hold the names of all the files
            extractor(); exe = ROOT / ".lake/build/bin" / ("extract" + ".exe" * (os.name == "nt"))      # interpreted, it takes three times the memory and the time
            f = Path(t) / "modules"; f.write_text("\n".join(f"{int(m in out)} {m}" for m in mods), encoding="utf-8")
            for l in sum(side_by_side(lambda i: run(root, "lake", "env", exe, i, n, f).splitlines(), range(n)), []): r = json.loads(l); out[r.pop("in")].append(r)
        return out
    return [r for rs in kept(root, "rows", {m: st.get(m) and st[m] + how for m in mods}, make).values() for r in rs]


def captures(root):
    """{name: path}, after checking that each file is the one its manifest describes."""
    man = json.loads((root / "captures/manifest.json").read_text(encoding="utf-8")); out = {}
    for f in (root / "captures").glob("*.tsv"):
        if f.name not in man: raise Fail(f"{f.name} is not in captures/manifest.json")
    for n, d in man.items():
        f = root / "captures" / n
        if not f.exists() or hashlib.sha256(f.read_bytes()).hexdigest() != d["sha256"]: raise Fail(f"{n} is not the file described in captures/manifest.json")
        rows = [l.split("\t") for l in f.read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")]; last = (0, -1)
        for r in rows:
            if len(r) != 7 or not (r[0] + r[1]).isdigit() or not re.fullmatch(r"([0-9a-f]{2})*", r[5]) or not re.fullmatch(r"-|([0-9a-f]{2})+", r[6]) or int(r[0]) <= last[0] or int(r[1]) < last[1]: raise Fail(f"{n}: packet {r[0]} is malformed or out of order")
            last = int(r[0]), int(r[1])
        out[n] = (f, d["ours"])
    return out


RUNNER = """
set_option linter.all false
open FiveG
def nib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def bytes : List Char -> List UInt8
  | a :: b :: r => (nib a * 16 + nib b).toUInt8 :: bytes r
  | _ => []
def load (f : String) : IO (List Event) := do
  return ((← IO.FS.lines f).toList.filter fun l => l != "" && !l.startsWith "#").filterMap fun l =>
    match l.splitOn "\\t" with
    | [n, t, p, s, d, h, c] => some <| if p == "inside" then .inside n.toNat! t.toNat! s d (bytes h.toList) else
        .packet ⟨n.toNat!, t.toNat!, p, s, d, bytes h.toList, if c == "-" then none else some (bytes c.toList)⟩
    | _ => none
-- the parts --
def main (files : List String) : IO Unit := do
  for f in files do
    let ps ← load f
    let show_ (r : String) (v : List (Nat × Bool)) : IO Unit := IO.println s!"{r}\\t{f}\\t{" ".intercalate (v.map fun (n, b) => s!"{n}:{if b then 1 else 0}")}"
"""


def lean_run(root, mods, body, args, parts=""):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:
        f = Path(t) / "Run.lean"; f.write_text("".join(f"import {m}\n" for m in mods) + RUNNER.replace("-- the parts --", parts) + body, encoding="utf-8"); return run(root, "lake", "env", "lean", "--run", f, *args).splitlines()


def by_capture(root, mods, rules, caps):
    """{rule: {capture: [[number of a packet, whether it respects the rule], ...]}}, for the captures where the rule judges something"""
    out = {r: {} for r in rules}
    parts = [rules[i:i + 500] for i in range(0, len(rules), 500)]
    table = lambda part: "\n".join(f"@[noinline] def part{i} (ps : List Event) := {r}.watch.judge ps" for i, r in enumerate(part)) + \
        "\ndef table : List (String × (List Event → List (Nat × Bool))) := [" + ", ".join(f'("{r}", part{i})' for i, r in enumerate(part)) + "]"
    # one block that names a hundred watches is too deep for Lean's compiler: a table and a loop are not
    for line in sum(side_by_side(lambda part: lean_run(root, mods, "    for (r, g) in table do show_ r (g ps)\n", [p for p, _ in caps.values()], table(part)), parts), []):
        r, path, v = line.split("\t")
        if v: out[r][Path(path).name] = [[int(n), b == "1"] for n, b in (x.split(":") for x in v.split())]
    return out


def on_what(caps): return hashlib.sha256("".join(f"{n} {hashlib.sha256(p.read_bytes()).hexdigest()}\n" for n, (p, _) in sorted(caps.items())).encode() + RUNNER.encode()).hexdigest()


def judge(root, mods, rules, caps, places):
    """{rule: {capture: [how many packets respect it, which packets break it]}}. `places` gives the file of each watch."""
    if not rules or not caps: return {}
    st = stamps(root, mods); what = on_what(caps) + hashlib.sha256(inspect.getsource(by_capture).encode()).hexdigest(); files = {}
    for r in rules: files.setdefault(places[r], []).append(r)
    def make(todo):
        got = by_capture(root, mods, [r for m in todo for r in files[m]], caps); return {m: {r: got[r] for r in files[m]} for m in todo}
    judged = {r: v for rs in kept(root, "judged", {m: st.get(m) and st[m] + what + " ".join(rs) for m, rs in files.items()}, make).values() for r, v in rs.items()}
    src = {name: {int(l.split("\t")[0]): l.split("\t")[3] for l in p.read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")} for name, (p, _) in caps.items()}
    out = {r: {} for r in rules}
    for r in rules:
        for name, seen in judged[r].items():
            if any(n not in src[name] for n, _ in seen): raise Fail(f"{r}.watch judges an event that is not in {name}")
            seen = [(n, b) for n, b in seen if src[name][n] not in caps[name][1]]
            if seen: out[r][name] = [len({n for n, b in seen if b}), sorted({n for n, b in seen if not b})]
    return out


@functools.lru_cache(maxsize=None)
def stripped(p, stamp): return strip(p.read_text(encoding="utf-8")).split("\n")


@functools.lru_cache(maxsize=20000)
def shown(p, stamp, places):
    """What a file has at these places, without comments. Many rules rest on the same places of a file."""
    lines = stripped(p, stamp); spans = []
    for a, b in places:
        if spans and a <= spans[-1][1]: spans[-1][1] = max(b, spans[-1][1])
        else: spans.append([a, b])
    return "\n\n".join("\n".join(l.rstrip() for l in lines[a - 1:b] if l.strip()) for a, b in spans)


def dossier(root, ranges):
    """The text a reader must see, grouped by file, without comments."""
    places = {}
    for m, a, b in ranges: places.setdefault(m, set()).add((a, b))
    files = [((root / Path(*m.split("."))).with_suffix(".lean"), tuple(sorted(places[m]))) for m in sorted(places)]
    return "\n\n".join(shown(p, p.stat().st_mtime_ns, at) for p, at in files)


ENUM = re.compile(r"^inductive (\S+)[^\n]*where\n((?:[ \t]*\|[^\n]*\n?)+)", re.M)
CASE = re.compile(r"\|\s*([\w']+)([^|]*)")
ALL = re.compile(r"^def (\S+)\.all : List \1 := \[([^\]]*)\]", re.M)
PACKED = re.compile(r"^instance : Packs (\S+) := packsIn \[([^\]]*)\]", re.M)
WORD = re.compile(r"[\w']+")


def meaning(text):
    """The text without the cases of an `inductive` that nothing else in it names. The list of all the cases does not count when it only serves to pack the events of a course."""
    if "inductive" not in text: return text
    count = collections.Counter(WORD.findall(text)); packs = "\n".join(re.findall(r"^instance : Packs .*", text, re.M)); lists = {}; gone = {}
    for m in ALL.finditer(text):
        name = re.compile(r"(?<![\w.])" + re.escape(m[1]) + r"\.all\b")
        if len(name.findall(text)) == 1 + len(name.findall(packs)): lists[m[1]] = collections.Counter(WORD.findall(m[2]))
    for m in PACKED.finditer(text): lists[m[1]] = lists.get(m[1], collections.Counter()) + collections.Counter(WORD.findall(m[2]))
    left = lambda m: ", ".join(x.strip() for x in m[2].split(",") if x.strip().lstrip(".") not in gone.get(m[1], ()))
    def cases(m):
        here = collections.Counter(WORD.findall(m[2])); there = lists.get(m[1], {}); found = CASE.findall(m[2])
        gone[m[1]] = {c for c, _ in found if count[c] == here[c] + (there[c] if c in there else 0)}
        return m[0][:m.start(2) - m.start()] + "".join(f"  | {' '.join((c + a).split())}\n" for c, a in found if c not in gone[m[1]])
    text = PACKED.sub(lambda m: f"instance : Packs {m[1]} := packsIn [{left(m)}]", ENUM.sub(cases, text))
    return ALL.sub(lambda m: f"def {m[1]}.all : List {m[1]} := [{left(m)}]" if m[1] in lists else m[0], text)


def uncited(own):
    """The rule without the list of the clauses that it cites."""
    return re.sub(r"sources := \[[^\]]*\]", "sources := []", own, count=1)


MARKS = ROOT / ".cache/marks.json"      # mark of a text -> its digest, so that `meaning` works only on what is new; a fresh copy, such as the CI, has none


class Marks:
    """The digest of the meaning of a text. What was worked out before is kept, under a mark of the code that did it."""
    def __init__(self, frame):
        self.frame = frame; self.how = hashlib.sha256((inspect.getsource(meaning) + repr([p.pattern for p in (ENUM, CASE, ALL, PACKED, WORD)])).encode()).hexdigest()
        try: self.had = json.loads(MARKS.read_text(encoding="utf-8")).get(self.how, {})
        except (OSError, ValueError): self.had = {}

    def digest(self, text):
        k = hashlib.sha256(f"{self.frame}\0{text}".encode()).hexdigest()
        if k not in self.had: self.had[k] = hashlib.sha256((self.frame + meaning(text)).encode()).hexdigest()[:20]
        return self.had[k]

    def keep(self):
        MARKS.parent.mkdir(exist_ok=True); new = MARKS.with_suffix(f".{os.getpid()}"); new.write_text(json.dumps({self.how: self.had}), encoding="utf-8"); os.replace(new, MARKS)


def key(s): return re.sub(r"[^a-z0-9]", "", s.lower())


def catalogue(root, rows, clauses=None):
    """{object: {...}} for tools/find.py, after refusing what is undocumented or there twice."""
    out = {}; differs = {}; kind = {}; users = {}
    for r in rows:
        for o in r.get("rests", []): users.setdefault(o, []).append(r["rule"])
    for o in (r for r in rows if "object" in r):
        n = o["object"]; tags = {t: m[1].strip() for t in ("From", "Also", "Differs") if (m := re.search(rf"^\s*{t}:(.*?)(?=^\s*(?:From|Also|Differs):|\Z)", o["doc"], re.S | re.M))}
        doc = " ".join(re.split(r"^\s*(?:From|Also|Differs):", o["doc"], flags=re.M)[0].split()); src = " ".join(tags.get("From", "").split()); src = [] if src.lower().startswith("none") else [s.strip() for s in src.split(",") if s.strip()]
        if o["type"] and not (doc and tags.get("From")): raise Fail(f"{n}: a type needs a documentation comment that says what it is, with a line `From: <ts> <clause>` or `From: none, <reason>`")
        for s in src:
            if clauses and (len(s.split()) != 2 or s.split()[1] not in clauses(s.split()[0])): raise Fail(f"{n}: `From: {s}` is not a clause")
        differs[n] = tags.get("Differs", ""); kind[n] = (o["type"], o["shape"])
        out[n] = {"doc": doc, "from": src, "also": [a.strip() for a in " ".join(tags.get("Also", "").split()).split(",") if a.strip()], "type": o["type"], "file": o["module"].replace(".", "/") + ".lean", "line": o["line"], "rules": len(users.get(n, []))}
    # functions are compared within their type (`Msg.length` and `Header.length` are two things), types everywhere
    seen = {}
    for n, e in out.items():
        names = {key(n.split(".")[-1]), *map(key, e["also"])} if e["type"] else set(); marks = {("name", k) for k in names} | {("content", kind[n][1])}
        for m in sorted(marks):
            for other in seen.get(m, []):
                if other not in differs[n] and n not in differs[other]: raise Fail(f"{n} and {other} ({out[other]['file']}:{out[other]['line']}) have the same {m[0]}: use the one that exists, or add `Differs: {other}, <reason>` to the documentation of the new one")
            seen.setdefault(m, []).append(n)
    return out


def follow(rows):
    """Give each rule `ranges`, the places of all that its meaning rests on (its own first field says if it is the rule or its watch), and `rests`, their names. Extract.lean writes each arrow once; proofs are not among them."""
    nodes = {r["node"]: r for r in rows if "node" in r}
    for r in (r for r in rows if "rule" in r):
        own = {r["rule"], r["rule"] + ".watch"}; seen = set(); todo = [r["rule"]] + [r["rule"] + ".watch"] * r["watched"]
        while todo:
            n = todo.pop()
            if n in seen: continue
            if n not in nodes: raise Fail(f"{r['rule']} rests on {n}, which Extract.lean did not list")
            seen.add(n); todo += nodes[n]["uses"]
        if lost := [n for n in seen if not nodes[n]["at"]]: raise Fail(f"{lost[0]} is written nowhere: a reader could not see it")
        at = {tuple(nodes[n]["at"]) for n in seen}
        r["ranges"] = sorted([a[0] in own, *a[1:]] for a in at if len(a) > 1); r["rests"] = sorted({a[0] for a in at} - own)


def evidence(root=ROOT, clauses=None, objs=None, coh=None, judged=True):
    """{rule: {...}}; `clauses(ts)` gives the clauses that exist, to refuse a citation of nothing. `objs` receives the catalogue. `judged=False` leaves the captures out: a reader does not see them."""
    objs = {} if objs is None else objs; extra = []
    lint(root); warned(run(root, "lake", "build")); mods = [module(root, p) for p in library(root)]; caps = captures(root)
    if not mods:
        if coh is not None: import coherence; coh.update(coherence.EMPTY)
        return {}
    rows = extracted(root, mods)
    rows.sort(key=lambda r: ("rule" not in r, r.get("rule") or r.get("object") or r.get("subject") or r.get("pair") or r["node"]))
    follow(rows); found = [r for r in rows if "rule" in r]; objs.update(catalogue(root, rows, clauses))
    frame = strip((root / "FiveG/Rule.lean").read_text(encoding="utf-8")); out = {}; marks = Marks(frame)
    names = {}
    for f in found:
        if f["strength"] == "?" or not f["actors"] or not all(a.strip() and a != "?" for a in f["actors"]): raise Fail(f"{f['rule']}: strength and actors must be written out")
        for a in f["actors"]:
            if names.setdefault(key(a), a) != a: raise Fail(f"{f['rule']}: the actor {a!r} is written {names[key(a)]!r} elsewhere")
        if not f["sources"]: raise Fail(f"{f['rule']} cites no clause")
        for ts, c in f["sources"]:
            if clauses and c not in clauses(ts): raise Fail(f"{f['rule']} cites {ts} {c}, which does not exist")
        own, base = (dossier(root, [r[1:] for r in f["ranges"] if r[0] == o]) for o in (True, False)); text = base + "\n\n" + uncited(own)
        out[f["rule"]] = {"sources": f["sources"], "strength": f["strength"], "actors": f["actors"], "on": f["on"], "digest": marks.digest(text), "proved": set(f["axioms"]) <= AXIOMS,
                          "unobservable": f["unobservable"], "watched": f["watched"], "captures": {}, "own": own, "base": [r[1:] for r in f["ranges"] if not r[0]]}
    marks.keep()
    if coh is not None: extra.append((rows, mods, caps))
    for r, v in ({} if not judged else judge(root, mods, [r for r, e in out.items() if e["watched"] and e["proved"]], caps, {r["rule"]: r["at"] for r in found})).items(): out[r]["captures"] = v
    if extra: import coherence; coh.update(coherence.compute(root, out, *extra[0]))
    return out


def saved(ev): return {r: {k: v for k, v in e.items() if k not in ("own", "base")} for r, e in ev.items()}


def near(objs, had):
    """For each new type, the ones it may repeat although nothing proves it: same clause, or a word of the name in common."""
    parts = lambda n, e: {w.lower() for s in (n.split(".")[-1], *e["also"]) for w in re.findall(r"[A-Z]?[a-z]{3,}|[A-Z]{3,}", s)}
    for n in (n for n, e in objs.items() if e["type"] and n not in had):
        like = [o for o, e in objs.items() if o != n and e["type"] and (set(e["from"]) & set(objs[n]["from"]) or parts(o, e) & parts(n, objs[n]))]
        if like: print(f"new type {n}: look at " + ", ".join(like[:5]) + " first, in case one is enough")


def seal(root=ROOT, results=True):
    """The hash of everything that a verification reads, and of what it writes."""
    h = hashlib.sha256(); files = [*(root / "FiveG").rglob("*.lean"), *(root / "captures").iterdir(), *(root / "tools").glob("*.*"), *(root / x for x in ("lakefile.toml", "lean-toolchain", "lake-manifest.json", "specs/outline.json")),
                                   *(root / f"status/{x}.json" for x in ("evidence", "objects", "coherence") if results)]
    for f in sorted(f for f in files if f.is_file()): b = f.read_bytes().replace(b"\r\n", b"\n"); h.update(f"{f.relative_to(root).as_posix()} {len(b)}\n".encode() + b)
    return h.hexdigest()


def main():
    import status
    if other := set(sys.argv[1:]) - {"--dry", "--check"}: sys.exit(__doc__ if other & {"--help", "-h"} else f"unknown: {' '.join(other)}")
    objs, coh = {}, {}; place = ROOT / ".cache/verified"; fresh = os.environ.get("VERIFY_FRESH") or os.environ.get("CI")
    if "--check" in sys.argv and not fresh and place.exists() and place.read_text() == seal(): print("ok, verified a moment ago: nothing has changed since"); return
    before = seal(results=False)
    try: ev = saved(evidence(ROOT, status.tree, objs, coh))
    except (Fail, FileNotFoundError) as e: sys.exit(f"REFUSED: {e}")
    f, g, h = (ROOT / f"status/{x}.json" for x in ("evidence", "objects", "coherence"))
    if "--check" in sys.argv:
        same = status.load(f, {}) == ev and status.load(g, {}) == objs and status.load(h, {}) == coh
        print("ok" if same else "evidence.json, objects.json or coherence.json does not match the library: run tools/verify.py"); sys.exit(not same)
    old, had = status.load(f, {}), status.load(g, {}); [status.save(*x) for x in ((f, ev), (g, objs), (h, coh)) if "--dry" not in sys.argv]; near(objs, had)
    changed = [r for r in ev if r in old and old[r]["digest"] != ev[r]["digest"]]
    if changed: print(f"{len(changed)} rules changed, their reviews lapse: " + ", ".join(changed[:10]) + (", ..." if len(changed) > 10 else ""))
    if "--dry" not in sys.argv and seal(results=False) == before: place.parent.mkdir(exist_ok=True); place.write_text(seal())
    import coherence; coherence.show(coh); bad = [r for r, e in ev.items() if e["strength"] == "must" and any(b for _, b in e["captures"].values())]
    print(f"{len(ev)} rules, {sum(e['proved'] for e in ev.values())} proved, {sum(bool(e['captures']) for e in ev.values())} seen in a capture"); print(*(f"CONTRADICTED by a capture: {r}" for r in bad), sep="\n")


if __name__ == "__main__": import verify; verify.main()             # one copy of this module, shared with coherence.py
