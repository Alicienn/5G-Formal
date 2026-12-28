"""Build dashboard/index.html from status/ only: no specification text, no network, no model call.   python tools/dashboard.py [--check]"""
import json, sys
from pathlib import Path
from status import ROOT, STATUS, load


def page():
    ix = load(STATUS / "index.json"); url = {s["ts"]: s["url"] for s in load(ROOT / "specs/sources.json")}
    data = {"rules": ix["rules"], "detail": {r["ts"]: {"out": r.get("why", ""), "clauses": r.get("work", [])} for r in ix["specs"] if "work" in r or "why" in r},
            "specs": [[r["ts"], r["title"], r["version"], r["area"], r["status"], r["confirmed"], r["checked"], r["written"], r["todo"], r["out"], r["words"], r["tables"], r["figures"], url[r["ts"]]] for r in ix["specs"]]}
    return (ROOT / "dashboard/template.html").read_text(encoding="utf-8").replace("/*DATA*/null", json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"))


out = ROOT / "dashboard/index.html"
if "--check" in sys.argv:
    same = out.exists() and out.read_text(encoding="utf-8") == page()
    print("ok" if same else "dashboard/index.html is out of date: run tools/dashboard.py"); sys.exit(not same)
out.write_text(page(), encoding="utf-8", newline="\n"); print("dashboard/index.html written")
