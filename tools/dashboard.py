"""Build dashboard/index.html from status/ and problems/ only: no specification text, no network, no model call.

    python tools/dashboard.py [--check]
    python tools/dashboard.py --public FILE --commit SHA --date DATE     the page for GitHub Pages, which anyone can open:
                                                                         demands found missing by readers are counted, not quoted
"""
import argparse, json, sys
from pathlib import Path
from status import ROOT, STATUS, load


def page(public=False, made=""):
    ix = load(STATUS / "index.json"); co = load(STATUS / "coherence.json", {"subjects": {}, "loose": []}); url = {s["ts"]: s["url"] for s in load(ROOT / "specs/sources.json")}
    work = lambda r: [[*w[:3], [f"{len(w[3])} demands"] if public and w[3] else w[3]] for w in r.get("work", [])]
    data = {"made": made, "problems": load(ROOT / "problems/problems.json", []), "rules": ix["rules"], "later": ix["later"], "loose": len(co["loose"]), "subjects": [[s["title"], len(s["rules"]), s["level"], len(s["open"]), [c[:2] for c in s["conflicts"]]] for s in co["subjects"].values()], "detail": {r["ts"]: {"out": r.get("why", ""), "clauses": work(r)} for r in ix["specs"] if "work" in r or "why" in r},
            "specs": [[r["ts"], r["title"], r["version"], r["area"], r["status"], r["confirmed"], r["checked"], r["written"], r["todo"], r["out"], r["words"], r["tables"], r["figures"], url[r["ts"]]] for r in ix["specs"]]}
    return (ROOT / "dashboard/template.html").read_text(encoding="utf-8").replace("/*DATA*/null", json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"))


def write(p, s): p.parent.mkdir(parents=True, exist_ok=True); p.write_text(s, encoding="utf-8", newline="\n"); print(p.name, "written")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument("--check", action="store_true"); p.add_argument("--public", type=Path); p.add_argument("--commit", default=""); p.add_argument("--date", default="")
    o = p.parse_args(); out = ROOT / "dashboard/index.html"
    if o.public: write(o.public, page(True, f"Commit {o.commit[:7]}, {o.date}"))
    elif o.check:
        same = out.exists() and out.read_text(encoding="utf-8") == page()
        print("ok" if same else "dashboard/index.html is out of date: run tools/dashboard.py"); sys.exit(not same)
    else: write(out, page())


if __name__ == "__main__": main()
