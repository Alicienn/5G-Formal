"""Hold the rules of the library against official tests translated into events. docs/plan.md says when and how.

    python tools/checkpoint.py freeze <package>     record the fingerprint of checkpoints/<package>.lean, before anything is run
    python tools/checkpoint.py run    <package>     judge every course by every rule about the package's events, and write status/checkpoints/<package>.json
    python tools/checkpoint.py check                fail if a result was not computed from this library and this frozen translation

checkpoints/<package>.lean starts with its imports, and defines `cases : List FiveG.Checkpoint.Case` (checkpoints/Case.lean).
Expected course: it must break no rule, and put at work at least one rule of a clause that the test cites.
Forbidden course: it must break at least one obligation that the expected course does not break.
A rule that takes more than twenty minutes on one test, or crashes, is listed under `not computed`.
"""
import argparse, hashlib, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import plan, status, verify

DIR, OUT = status.ROOT / "checkpoints", status.STATUS / "checkpoints"
RUN = status.ROOT / ".cache/checkpoint"
SIZE, LIMIT = 6, 1200                 # rules in one process, and its seconds
MAIN = """
def say_ (r : String) (v : List (Nat × Bool)) : IO Unit :=
  unless v.isEmpty do IO.println s!"{r}\\t{(v.filter (·.2)).length}\\t{" ".intercalate ((v.filter (!·.2)).map (toString ·.1))}"
PARTS
def main (args : List String) : IO Unit := do
  if args.isEmpty then for c in cases do IO.println c.id
  for c in cases.filter (args.head? == some ·.id) do
    IO.println s!"case\\t{c.id}\\t{"|".intercalate c.cites}\\t{"|".intercalate c.left}"
    for (n, w, es) in ("0", "expected", c.expected) :: ((List.range c.forbidden.length).zip c.forbidden).map (fun (i, f) => (toString (i + 1), f.what, f.events)) do
      IO.println s!"course\\t{n}\\t{w}"
"""


def split(pid):
    """Imports, and the rest, of a translation."""
    s = (DIR / f"{pid}.lean").read_text(encoding="utf-8"); return re.findall(r"^import (\S+)", s, re.M), re.sub(r"^import .*\n", "", s, flags=re.M)


def courses(pid, rules, mods):
    """{case: {cites, left, courses: {number: [what, {rule: [how many events respect it, which break it]}]}}}. Compiled: some tests have 30,000 events."""
    imports, body = split(pid); out, lost = {}, {}; groups = [rules[k:k + SIZE] for k in range(0, len(rules), SIZE)]
    parts = "".join(f"def part{k} (es : List Event) : IO Unit := do\n" + "".join(f'  say_ "{r}" ({r}.watch.judge es)\n' for r in g) for k, g in enumerate(groups))
    text = "".join(f"import {m}\n" for m in sorted({*mods, *imports})) + (DIR / "Case.lean").read_text(encoding="utf-8") + body + MAIN.replace("PARTS", parts) + "".join(f"      if args[1]? == some \"{k}\" then part{k} es\n" for k in range(len(groups)))
    RUN.mkdir(parents=True, exist_ok=True); (RUN / "Main.lean").write_text(text, encoding="utf-8", newline="\n"); verify.run(status.ROOT, "lake", "build", "checkpoint")
    exe = status.ROOT / ".lake/build/bin" / ("checkpoint.exe" if sys.platform == "win32" else "checkpoint"); case = course = None
    if sys.platform == "win32": deep(exe)
    def one(x):
        i, k = x
        try: return x, verify.run(status.ROOT, exe, i, str(k), timeout=LIMIT, light=True)
        except (verify.Fail, subprocess.TimeoutExpired): return x, None
    jobs = [(i, k) for i in verify.run(status.ROOT, exe, light=True).split("\n")[:-1] for k in range(len(groups))]
    with ThreadPoolExecutor(max(1, (os.cpu_count() or 2) * 3 // 4)) as ex: done = list(ex.map(one, jobs))
    for (i, k), text in done:
        if text is None: lost.setdefault(i, []).extend(groups[k]); continue
        for l in text.splitlines():
            x = l.split("\t")
            if x[0] == "case": case = out.setdefault(x[1], {"cites": [c for c in x[2].split("|") if c], "left": [c for c in x[3].split("|") if c], "courses": {}})
            elif x[0] == "course": course = case["courses"].setdefault(x[1], [x[2], {}])
            else: course[1][x[0]] = [int(x[1]), [int(n) for n in x[2].split()]]
    if gone := set(lost) - set(out): raise verify.Fail(f"nothing could be computed for {gone}")
    return out, lost


def deep(exe):
    """Give the program a stack of 1 GB, in its Windows header: a course of 30,000 events needs more than the usual 8 MB."""
    b = bytearray(exe.read_bytes()); at = int.from_bytes(b[0x3C:0x40], "little") + 24 + 72; b[at:at + 8] = (1 << 30).to_bytes(8, "little"); exe.write_bytes(b)


def library(pid):
    """The rules of the package that can be watched, and their fingerprint."""
    ev = status.load(status.STATUS / "evidence.json"); n = next(i for i, p in enumerate(plan.load()["packages"]) if p["id"] == pid)
    rules = sorted(r for r, e in ev.items() if e["watched"] and any((o := plan.owner(ts, c)) and o[0] == n for ts, c in e["sources"]))
    return rules, hashlib.sha256("".join(ev[r]["digest"] for r in rules).encode()).hexdigest()[:16]


def result(pid):
    ev = status.load(status.STATUS / "evidence.json"); rules = library(pid)[0]; must = {r for r in rules if ev[r]["strength"] == "must"}
    at = {r["rule"]: r["at"] for r in verify.extracted(status.ROOT, [verify.module(status.ROOT, p) for p in verify.library(status.ROOT)]) if "rule" in r}
    mods = {at[r] for r in rules}               # and what they import: the program is compiled, and the whole library takes minutes
    got, lost = courses(pid, rules, mods); cases = {}
    for i, c in got.items():
        base = c["courses"]["0"][1]; broken = lambda v: {r for r, (_, no) in v.items() if no and r in must}; ref = broken(base)
        work = sorted(r for r in base if any(f"{ts} {cl}" in c["cites"] for ts, cl in ev[r]["sources"]))
        cases[i] = {"cites": c["cites"], "left": c["left"], "not computed": lost.get(i, []), "breaks": {r: base[r][1] for r in sorted(ref)}, "at work": work,
                    "forbidden": [[w, sorted(r for r in broken(v) if r not in ref or set(v[r][1]) - set(base[r][1]))] for k, (w, v) in c["courses"].items() if k != "0"]}
    return {"translation": digest(pid), "library": library(pid)[1], "cases": cases}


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
        bad = [p.stem for p in sorted(OUT.glob("*.json")) if (d := status.load(p))["library"] != library(p.stem)[1] or d["translation"] != digest(p.stem) or digest(p.stem) not in (frozen(p.stem) or [])]
        print(*[f"{b}: run it again" for b in bad] or ["ok"], sep="\n"); sys.exit(bool(bad))


def report(d):
    C = d["cases"]; f = [(i, w, r) for i, c in C.items() for w, r in c["forbidden"]]
    print(f"{len(C)} tests. Expected courses that break nothing: {sum(not c['breaks'] for c in C.values())}, with a cited rule at work: {sum(bool(c['at work']) for c in C.values())}. Forbidden courses caught: {sum(bool(r) for *_, r in f)} of {len(f)}")
    for i, c in C.items():
        if c["breaks"]: print(f"  {i}: expected course breaks {c['breaks']}")
        if c["not computed"]: print(f"  {i}: {len(c['not computed'])} rules not computed: {' '.join(x.split('.')[-1] for x in c['not computed'])}")
        if not c["at work"]: print(f"  {i}: no rule of {c['cites']} at work")
    for i, w, r in f:
        if not r: print(f"  {i}: not caught: {w}")


if __name__ == "__main__": main()
