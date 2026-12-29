"""Hold the rules of the library against official tests translated into events. docs/plan.md says when and how.

    python tools/checkpoint.py freeze <package>     record the fingerprint of checkpoints/<package>.lean, before anything is run
    python tools/checkpoint.py run    <package>     judge every course by every rule about the package's events, and write status/checkpoints/<package>.json
    python tools/checkpoint.py check                fail if a result is out of date with the library or a translation

checkpoints/<package>.lean starts with its imports, and defines `cases : List FiveG.Checkpoint.Case` (checkpoints/Case.lean).
Expected course: it must break no rule, and put at work at least one rule of a clause that the test cites.
Forbidden course: it must break at least one obligation that the expected course does not break.
"""
import argparse, hashlib, re, sys, tempfile
from pathlib import Path
import plan, status, verify

DIR, OUT = status.ROOT / "checkpoints", status.STATUS / "checkpoints"
MAIN = """
def main : IO Unit := do
  for c in cases do
    IO.println s!"case\\t{c.id}\\t{"|".intercalate c.cites}\\t{"|".intercalate c.left}"
    for (n, w, es) in ("0", "expected", c.expected) :: ((List.range c.forbidden.length).zip c.forbidden).map (fun (i, f) => (toString (i + 1), f.what, f.events)) do
      IO.println s!"course\\t{n}\\t{w}\\t{es.length}"
      let show_ (r : String) (v : List (Nat × Bool)) : IO Unit := unless v.isEmpty do IO.println s!"{r}\\t{" ".intercalate (v.map fun (n, b) => s!"{n}:{if b then 1 else 0}")}"
"""


def split(pid):
    """Imports, and the rest, of a translation."""
    s = (DIR / f"{pid}.lean").read_text(encoding="utf-8"); return re.findall(r"^import (\S+)", s, re.M), re.sub(r"^import .*\n", "", s, flags=re.M)


def courses(pid, rules, mods):
    """{case: {cites, left, courses: [[what, {rule: [events respected, events broken]}]]}}"""
    imports, body = split(pid); out = {}; root = status.ROOT
    for k in range(0, len(rules), 100):
        text = "".join(f"import {m}\n" for m in sorted({*mods, *imports})) + (DIR / "Case.lean").read_text(encoding="utf-8") + body + MAIN + "".join(f'      show_ "{r}" ({r}.watch.judge es)\n' for r in rules[k:k + 100])
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:
            f = Path(t) / "Run.lean"; f.write_text(text, encoding="utf-8", newline="\n"); lines = verify.run(root, "lake", "env", "lean", "--run", f).splitlines()
        case = course = None
        for l in lines:
            x = l.split("\t")
            if x[0] == "case": case = out.setdefault(x[1], {"cites": [c for c in x[2].split("|") if c], "left": [c for c in x[3].split("|") if c], "courses": {}})
            elif x[0] == "course": course = case["courses"].setdefault(x[1], [x[2], {}])
            else: v = [e.split(":") for e in x[1].split()]; course[1][x[0]] = [[int(n) for n, b in v if b == "1"], [int(n) for n, b in v if b == "0"]]
    return out


def result(pid):
    ev = status.load(status.STATUS / "evidence.json"); n = next(i for i, p in enumerate(plan.load()["packages"]) if p["id"] == pid)
    rules = sorted(r for r, e in ev.items() if e["watched"] and any((o := plan.owner(ts, c)) and o[0] == n for ts, c in e["sources"])); must = {r for r in rules if ev[r]["strength"] == "must"}
    mods = [verify.module(status.ROOT, p) for p in verify.library(status.ROOT)]
    got = courses(pid, rules, mods); cases = {}
    for i, c in got.items():
        base = c["courses"]["0"][1]; broken = lambda v: {r for r, (_, no) in v.items() if no and r in must}; ref = broken(base)
        work = sorted(r for r in base if any(f"{ts} {cl}" in c["cites"] for ts, cl in ev[r]["sources"]))
        cases[i] = {"cites": c["cites"], "left": c["left"], "breaks": {r: base[r][1] for r in sorted(ref)}, "at work": work,
                    "forbidden": [[w, sorted(r for r in broken(v) if r not in ref or set(v[r][1]) - set(base[r][1]))] for k, (w, v) in c["courses"].items() if k != "0"]}
    return {"translation": digest(pid), "library": hashlib.sha256("".join(ev[r]["digest"] for r in rules).encode()).hexdigest()[:16], "cases": cases}


def digest(pid): return hashlib.sha256((DIR / f"{pid}.lean").read_bytes().replace(b"\r\n", b"\n")).hexdigest()
def frozen(pid): return status.load(DIR / "frozen.json", {}).get(pid)


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); a.add_argument("cmd", choices=["freeze", "run", "check"]); a.add_argument("package", nargs="?")
    o = a.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    if o.cmd == "freeze": d = status.load(DIR / "frozen.json", {}); d.setdefault(o.package, []).append(digest(o.package)); status.save(DIR / "frozen.json", d); print(d[o.package][-1])
    elif o.cmd == "run":
        if not frozen(o.package): sys.exit("REFUSED: freeze the translation first")
        d = result(o.package); status.save(OUT / f"{o.package}.json", d); report(d)
    else:
        bad = [p.stem for p in sorted(OUT.glob("*.json")) if status.load(p) != result(p.stem) or digest(p.stem) not in (frozen(p.stem) or [])]
        print(*[f"{b}: run it again" for b in bad] or ["ok"], sep="\n"); sys.exit(bool(bad))


def report(d):
    C = d["cases"]; f = [(i, w, r) for i, c in C.items() for w, r in c["forbidden"]]
    print(f"{len(C)} tests. Expected courses that break nothing: {sum(not c['breaks'] for c in C.values())}, with a cited rule at work: {sum(bool(c['at work']) for c in C.values())}. Forbidden courses caught: {sum(bool(r) for *_, r in f)} of {len(f)}")
    for i, c in C.items():
        if c["breaks"]: print(f"  {i}: expected course breaks {c['breaks']}")
        if not c["at work"]: print(f"  {i}: no rule of {c['cites']} at work")
    for i, w, r in f:
        if not r: print(f"  {i}: not caught: {w}")


if __name__ == "__main__": main()
