"""Build dashboard/index.html from status/ and problems/ only: no specification text, no network, no model call.

    python tools/dashboard.py [--check]
    python tools/dashboard.py --public FILE     the page for GitHub Pages, which anyone can open: demands found missing by readers
                                                are counted, not quoted; it lists the commits, to show the page as it was at each
"""
import argparse, json, subprocess, sys
from pathlib import Path
import plan
from status import ROOT, STATUS, load

LEVELS = ["confirmed", "checked", "written"]
FIRST_GOAL = "ran-split"          # the last package of a stand-alone 5G network


def packages(ix):
    """[title, part of the first goal, confirmed, checked, written, to do] for each package of the plan, in clauses."""
    done = {(s["ts"], w[0]): w[1] for s in ix["specs"] for w in s.get("work", [])}; ps = plan.load()["packages"]; last = [p["id"] for p in ps].index(FIRST_GOAL)
    out = [[p["title"], n <= last, 0, 0, 0, 0] for n, p in enumerate(ps)]
    for ts, i, (n, _) in plan.clauses(): level = done.get((ts, i)); out[n][2 + (LEVELS.index(level) if level in LEVELS else 3)] += 1
    return out


def commits():
    """[sha, date, subject] of each commit of the branch, the last one first; the page reads the data of an older one from GitHub."""
    log = subprocess.run(["git", "log", "--first-parent", "--format=%H%x09%cI%x09%s"], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", check=True).stdout
    return [l.split("\t", 2) for l in log.splitlines()]


def page(public=False):
    ix = load(STATUS / "index.json"); co = load(STATUS / "coherence.json", {"subjects": {}, "loose": []}); url = {s["ts"]: s["url"] for s in load(ROOT / "specs/sources.json")}
    work = lambda r: [[*w[:3], [f"{len(w[3])} demands"] if public and w[3] else w[3]] for w in r.get("work", [])]
    data = {**({"commits": commits()} if public else {}), "packages": packages(ix), "problems": load(ROOT / "problems/problems.json", []), "rules": ix["rules"], "later": ix["later"], "loose": len(co["loose"]), "subjects": [[s["title"], len(s["rules"]), s["level"], len(s["open"]), [c[:2] for c in s["conflicts"]]] for s in co["subjects"].values()], "detail": {r["ts"]: {"out": r.get("why", ""), "clauses": work(r)} for r in ix["specs"] if "work" in r or "why" in r},
            "specs": [[r["ts"], r["title"], r["version"], r["area"], r["status"], r["confirmed"], r["checked"], r["written"], r["todo"], r["out"], r["words"], r["tables"], r["figures"], url[r["ts"]]] for r in ix["specs"]]}
    return (ROOT / "dashboard/template.html").read_text(encoding="utf-8").replace("/*DATA*/null", json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"))


def write(p, s): p.parent.mkdir(parents=True, exist_ok=True); p.write_text(s, encoding="utf-8", newline="\n"); print(p.name, "written")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument("--check", action="store_true"); p.add_argument("--public", type=Path);
    o = p.parse_args(); out = ROOT / "dashboard/index.html"
    if o.public: write(o.public, page(True))
    elif o.check:
        same = out.exists() and out.read_text(encoding="utf-8") == page()
        print("ok" if same else "dashboard/index.html is out of date: run tools/dashboard.py"); sys.exit(not same)
    else: write(out, page())


if __name__ == "__main__": main()
