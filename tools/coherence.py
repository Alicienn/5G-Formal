"""Do the rules hold together? Called by tools/verify.py, which writes the answer in status/coherence.json.   python tools/coherence.py shows it.

    python tools/coherence.py why FiveG/X/Subjects.lean     when Lean refuses the scenario of a subject: which of its members are silent or broken

A subject (`FiveG.Subject`) is a set of rules a system must respect together. Its level is
    unchecked    nothing shows them together
    scenario     one course of events, written and proved in Lean or found in a real capture, has every rule at work and none broken
    no conflict  + every pair is settled
    conflict     two of its rules are proved contradictory

Pairs: two rules about the same type, for actors in common. The program tries every situation it knows: the two of each rule, and those of the captures.
A pair is settled when some situation has both rules applying and respected, or when an agent proved in Lean that they never meet (`Apart`) or contradict (`Clash`).
It is reopened, whatever else is known, when the situation given as the good example of one breaks the other, an obligation that applies there too:
either the example is careless, or an obligation forgets an exception, or the text contradicts itself.

What this does not see: rules about different types, which only a scenario brings together; conflicts of three rules; a conflict in a situation nobody wrote.
A rule without a watch takes no part, nor do two rules with no actor in common: the program lists both.
"""
import collections, hashlib, inspect, json, re, subprocess, sys, tempfile
from pathlib import Path
import verify


EMPTY = {"subjects": {}, "loose": [], "unwatched": [], "pairs": 0, "skipped": [], "open": 0, "conflicts": 0}


def compute(root, ev, rows, mods, caps):
    std = lambda r: set(r["axioms"]) <= verify.AXIOMS; inside = {r: e for r, e in ev.items() if e["watched"] and e["proved"]}
    by = collections.defaultdict(list)
    for r, e in sorted(inside.items()): by[e["on"]].append(r)
    said = {}
    for p in (r for r in rows if "pair" in r):
        if not std(p): continue
        a, b = sorted(p["rules"]); old = said.setdefault((a, b), (p["kind"], p["pair"]))
        if {old[0], p["kind"]} == {"Agree", "Clash"}: raise verify.Fail(f"{p['pair']} and {old[1]} cannot both be true")
        if p["kind"] != "Agree": said[a, b] = (p["kind"], p["pair"])
    skipped = {}                                             # same type, no actor in common: fine for two real actors, a hole when two names mean one
    todo = {}                                                # every pair that has to be settled
    for g in by.values():
        for i, a in enumerate(g):
            for b in g[i + 1:]:
                x, y = set(ev[a]["actors"]), set(ev[b]["actors"])
                if x & y or "any" in x | y: todo[a, b] = None
                else: skipped.setdefault(tuple(sorted((", ".join(sorted(x)), ", ".join(sorted(y))))), []).append([a, b])
    seen = verdicts(root, mods, [g for g in by.values() if len(g) > 1], caps, {r["rule"]: r["at"] for r in rows if "rule" in r}) if todo else {}
    must = lambda r: ev[r]["strength"] == "must"
    for a, b in todo:
        va, vb = seen[a], seen[b]; g = by[ev[a]["on"]]; kind = said.get((a, b), ("", ""))[0]; good = {r: va[2 * i] + vb[2 * i] for i, r in enumerate(g)}
        breaks = [x for x, y in ((a, b), (b, a)) if must(y) and good[x][0 if y == a else 1] == "0"]
        if kind == "Clash": todo[a, b] = "conflict"
        elif breaks: todo[a, b] = f"the good example of {breaks[0]} breaks {b if breaks[0] == a else a}"
        elif kind == "Apart" or kind == "Agree" or any(x == y == "1" for x, y in zip(va, vb)): todo[a, b] = "settled"
        elif any(x != "-" != y for x, y in zip(va, vb)): todo[a, b] = "they meet, and one is broken each time"
        else: todo[a, b] = "never seen together: write a situation (`Agree`), or prove that there is none (`Apart`)"
    subjects = {}
    for s in (r for r in rows if "subject" in r):
        rs = s["rules"]; own = {p: v for p, v in todo.items() if p[0] in rs or p[1] in rs}; clash = [p for p, v in own.items() if v == "conflict"]; left = [[*p, v] for p, v in own.items() if v not in ("settled", "conflict")]
        real = [c for c in caps if rs and all(c in ev[r]["captures"] and at_work(ev[r], c) for r in rs)]; shown = rs and all(r in inside for r in rs) and (s["scenario"] and std(s) or real)
        subjects[s["subject"]] = {"title": s["title"], "rules": rs, "level": "conflict" if clash else "unchecked" if not shown else "scenario" if left else "no conflict", "captures": real, "pairs": len(own), "open": left, "conflicts": [[*p, said[p][1]] for p in clash]}
    held = {r for s in subjects.values() for r in s["rules"]}
    return {"subjects": subjects, "loose": sorted(set(ev) - held), "unwatched": sorted(set(ev) - set(inside)), "pairs": len(todo), "skipped": [[*k, len(v), *v[0]] for k, v in sorted(skipped.items())], "open": sum(v not in ("settled", "conflict") for v in todo.values()), "conflicts": sum(v == "conflict" for v in todo.values())}


def at_work(e, c):
    n, bad = e["captures"][c]
    return n > 0 and (e["strength"] == "may" or not bad)


def verdicts(root, mods, groups, caps, places):
    """{rule: one character for each situation of its type}: `1` respected, `0` broken, `-` does not apply. First the two situations of each rule."""
    st = verify.stamps(root, mods); what = verify.on_what(caps) + hashlib.sha256(inspect.getsource(verdicts_of).encode()).hexdigest(); names = {g[0]: g for g in groups}
    key = lambda g: "" if any(places[r] not in st for r in g) else what + " ".join(f"{r} {st[places[r]]}" for r in g)
    def make(todo):
        parts = [[]]
        for g in (names[n] for n in todo):
            if parts[-1] and sum(map(len, parts[-1])) + len(g) > 500: parts.append([])
            parts[-1].append(g)
        got = {r: v for d in verify.side_by_side(lambda part: verdicts_of(root, mods, part, caps), parts) for r, v in d.items()}
        return {n: {r: got[r] for r in names[n]} for n in todo}
    return {r: v for rs in verify.kept(root, "verdicts", {n: key(g) for n, g in names.items()}, make).values() for r, v in rs.items()}


def verdicts_of(root, mods, groups, caps):
    defs = 'def mark (v : Option Bool) : String := match v with | none => "-" | some true => "1" | some false => "0"\n'
    for i, g in enumerate(groups):                            # a definition for each group, then a loop: one block that names them all is too deep for Lean's compiler
        own = ", ".join(f"{r}.respected, {r}.broken" for r in g); read = " ++ ".join(f"((all.flatMap fun es => ({r}.watch.read es).map (·.2)).take 2000)" for r in g)
        defs += f"@[noinline] def group{i} (all : List (List Event)) : List (String × String) :=\n  let xs := [{own}] ++ {read}\n  [" + ", ".join(f'("{r}", String.join (xs.map fun x => mark ({r}.watch.verdict x)))' for r in g) + "]\n"
    defs += "def table : List (List (List Event) → List (String × String)) := [" + ", ".join(f"group{i}" for i in range(len(groups))) + "]"
    body = """    pure ()
  let all ← files.mapM load
  for g in table do for (r, v) in g all do IO.println (r ++ "\\t" ++ v)
"""
    return dict(l.split("\t") for l in verify.lean_run(root, mods, body, [p for p, _ in caps.values()], defs))


def show(c):
    if not c["subjects"] and not c["loose"]: return
    print(f"coherence: {c['pairs']} pairs, {c['open']} open, {c['conflicts']} contradictory; {len(c['loose'])} rules in no subject")
    for x, y, n, a, b in c["skipped"]: print(f"  not compared, no actor in common: {x} / {y} ({n} pairs, such as {a} / {b}). If it is the same thing, give both rules both names")
    for n, s in c["subjects"].items():
        print(f"  {s['title']} ({n}): {s['level']}, {len(s['rules'])} rules"); [print(f"    {a} / {b}: {w}") for a, b, w in s["open"][:10]]; [print(f"    CONFLICT {a} / {b}, proved by {w}") for a, b, w in s["conflicts"]]
        if len(s["open"]) > 10: print(f"    ... {len(s['open']) - 10} more in status/coherence.json")


def why(f):
    """For each subject of a file whose `together` Lean refuses: the members that are silent or broken in the scenario, and by which events."""
    src = (verify.ROOT / f).read_text(encoding="utf-8"); names = re.findall(r"^def (\w+) : Subject\b", src, re.M)
    src, n = re.subn(r"together := Or\.inr \(by decide( \+kernel)?\)", "together := sorry", src)
    src, end = re.match(r"(.*)(^end FiveG[\w.]*\s*)\Z", src, re.S | re.M).groups()
    src += "\n".join(f'''#eval! show IO Unit from do
  IO.println "{s}"
  for (m, i) in {s}.members.zipIdx do
    unless m.atWork {s}.scenario do
      let v := m.watch.judge {s}.scenario
      IO.println s!"  member {{i + 1}} {{repr (m.rule.sources.map fun s => s.ts ++ " " ++ s.clause)}}: {{if v.isEmpty then "silent, the scenario has no case of it" else "events " ++ toString (v.filter (!·.2) |>.map (·.1)) ++ " break it, of " ++ toString v.length}}"''' for s in names) + "\n" + end
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:
        g = Path(t) / "Why.lean"; g.write_text(src, encoding="utf-8"); r = subprocess.run(["lake", "env", "lean", str(g)], cwd=verify.ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
    print("\n".join(l for l in (r.stdout + r.stderr).splitlines() if "declaration uses" not in l))


if __name__ == "__main__" and sys.argv[1:2] == ["why"]: sys.stdout.reconfigure(encoding="utf-8"); [why(f) for f in sys.argv[2:]]
elif __name__ == "__main__": sys.stdout.reconfigure(encoding="utf-8"); show(json.loads((verify.ROOT / "status/coherence.json").read_text(encoding="utf-8")))
