"""Produce the evidence of every rule. Nothing is declared: rules are found in the compiled library and tested here.

    python tools/verify.py            build, check, and write status/evidence.json
    python tools/verify.py --check    same work, and fail if status/evidence.json says anything else

1. Sources: no construct that could fool Lean or this program, every clause cited exists.
2. Lean builds the library. A rule carries a situation that respects it and one that breaks it, both proved: the kernel checks them.
3. The axioms of each rule are listed. Only the three standard ones are accepted, so a `sorry` or `native_decide` leaves it unproved.
4. Each rule with a watch is held against every capture. Packets sent by our own scripts are never judged.
A rule is known by the digest of what a reader must see: its text and all it rests on, without comments or proofs of other lemmas.
"""
import hashlib, json, re, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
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


def run(root, *args, timeout=1800):
    r = subprocess.run(args, cwd=root, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
    if r.returncode: raise Fail(f"{' '.join(map(str, args[:4]))}: " + (r.stdout + r.stderr).strip()[-3000:])
    return r.stdout


def lint(root):
    for p in library(root):
        raw = p.read_text(encoding="utf-8")
        if re.search(r"""'\\?"'|\br#*\"""", raw): raise Fail(f"{p.relative_to(root).as_posix()}: quote characters and raw strings are not allowed, they could hide code")
        src = re.sub(r'"(?:\\.|[^"\\])*"', '""', strip(raw))
        if m := FORBIDDEN.search(src): raise Fail(f"{p.relative_to(root).as_posix()}:{src[:m.start()].count(chr(10)) + 1}: {m[0]} is not allowed")
        for i in re.findall(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([\w.]+)", src, re.M):
            if not i.startswith(("FiveG", "Init", "Std")): raise Fail(f"{p.relative_to(root).as_posix()}: may not import {i}")


def captures(root):
    """{name: path}, after checking that each file is the one its manifest describes."""
    man = json.loads((root / "captures/manifest.json").read_text(encoding="utf-8")); out = {}
    for f in (root / "captures").glob("*.tsv"):
        if f.name not in man: raise Fail(f"{f.name} is not in captures/manifest.json")
    for n, d in man.items():
        f = root / "captures" / n
        if not f.exists() or hashlib.sha256(f.read_bytes()).hexdigest() != d["sha256"]: raise Fail(f"{n} is not the file described in captures/manifest.json")
        out[n] = (f, d["ours"])
    return out


RUNNER = """
open FiveG
def nib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def bytes : List Char -> List UInt8
  | a :: b :: r => (nib a * 16 + nib b).toUInt8 :: bytes r
  | _ => []
def load (f : String) : IO (List Packet) := do
  return ((← IO.FS.lines f).toList.filter fun l => l != "" && !l.startsWith "#").filterMap fun l =>
    match l.splitOn "\\t" with
    | [n, p, s, d, h] => some ⟨n.toNat!, p, s, d, bytes h.toList⟩
    | _ => none
def main (files : List String) : IO Unit := do
  for f in files do
    let ps ← load f
    let show_ (r : String) (v : List (Nat × Bool)) : IO Unit := IO.println s!"{r}\\t{f}\\t{" ".intercalate (v.map fun (n, b) => s!"{n}:{if b then 1 else 0}")}"
"""


def judge(root, mods, rules, caps):
    """{rule: {capture: [how many packets respect it, which packets break it]}}"""
    if not rules or not caps: return {}
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:
        f = Path(t) / "Run.lean"; out = {r: {} for r in rules}
        f.write_text("".join(f"import {m}\n" for m in mods) + RUNNER + "".join(f'    show_ "{r}" ({r}.watch.judge ps)\n' for r in rules), encoding="utf-8")
        for line in run(root, "lake", "env", "lean", "--run", f, *(p for p, _ in caps.values())).splitlines():
            r, path, v = line.split("\t"); name = Path(path).name; p, ours = caps[name]
            src = {int(l.split("\t")[0]): l.split("\t")[2] for l in p.read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")}
            seen = [(int(n), b) for n, b in (x.split(":") for x in v.split())]
            if any(n not in src for n, _ in seen): raise Fail(f"{r}.watch judges a packet that is not in {name}")
            seen = [(n, b) for n, b in seen if src[n] not in ours]
            if seen: out[r][name] = [len({n for n, b in seen if b == "1"}), sorted({n for n, b in seen if b == "0"})]
    return out


def dossier(root, ranges):
    """The text a reader must see, grouped by file, without comments."""
    out = []
    for m in sorted({r[0] for r in ranges}):
        lines = strip((root / Path(*m.split("."))).with_suffix(".lean").read_text(encoding="utf-8")).split("\n"); spans = []
        for a, b in sorted((r[1], r[2]) for r in ranges if r[0] == m):
            if spans and a <= spans[-1][1]: spans[-1][1] = max(b, spans[-1][1])
            else: spans.append([a, b])
        out += ["\n".join(l.rstrip() for l in lines[a - 1:b] if l.strip()) for a, b in spans]
    return "\n\n".join(out)


def evidence(root=ROOT, clauses=None):
    """{rule: {...}}; `clauses(ts)` gives the clauses that exist, to refuse a citation of nothing."""
    lint(root); run(root, "lake", "build"); mods = [module(root, p) for p in library(root)]; caps = captures(root)
    if not mods: return {}
    found = [json.loads(l) for l in run(root, "lake", "env", "lean", "--run", ROOT / "tools/Extract.lean", *mods).splitlines()]
    frame = strip((root / "FiveG/Rule.lean").read_text(encoding="utf-8")); out = {}
    for f in found:
        if not f["sources"]: raise Fail(f"{f['rule']} cites no clause")
        for ts, c in f["sources"]:
            if clauses and c not in clauses(ts): raise Fail(f"{f['rule']} cites {ts} {c}, which does not exist")
        own, base = (dossier(root, [r[1:] for r in f["ranges"] if r[0] == o]) for o in (True, False)); text = base + "\n\n" + own
        out[f["rule"]] = {"sources": f["sources"], "digest": hashlib.sha256((frame + text).encode()).hexdigest()[:20], "proved": set(f["axioms"]) <= AXIOMS,
                          "unobservable": f["unobservable"], "watched": f["watched"], "captures": {}, "own": own, "base": [r[1:] for r in f["ranges"] if not r[0]]}
    for r, v in judge(root, mods, [r for r, e in out.items() if e["watched"] and e["proved"]], caps).items(): out[r]["captures"] = v
    return out


def saved(ev): return {r: {k: v for k, v in e.items() if k not in ("own", "base")} for r, e in ev.items()}


def main():
    import status
    try: ev = saved(evidence(ROOT, lambda ts: status.tree(ts)))
    except (Fail, FileNotFoundError) as e: sys.exit(f"REFUSED: {e}")
    f = ROOT / "status/evidence.json"
    if "--check" in sys.argv:
        same = f.exists() and json.loads(f.read_text(encoding="utf-8")) == ev
        print("ok" if same else "status/evidence.json does not match the library: run tools/verify.py"); sys.exit(not same)
    status.save(f, ev); bad = [r for r, e in ev.items() if any(b for _, b in e["captures"].values())]
    print(f"{len(ev)} rules, {sum(e['proved'] for e in ev.values())} proved, {sum(bool(e['captures']) for e in ev.values())} seen in a capture"); print(*(f"CONTRADICTED by a capture: {r}" for r in bad), sep="\n")


if __name__ == "__main__": main()
