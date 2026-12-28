"""Build dashboard/index.html from status/ only: no specification text, no network, no model call.   python tools/dashboard.py [--check]"""
import json, sys
from pathlib import Path
from status import LEVELS, ROOT, STATUS, level, load

ok = {"proof": lambda e: e.get("proof"), "sabotage": lambda e: e.get("sabotage"), "capture": lambda e: e.get("capture") in ("yes", "n/a"),
      "reader": lambda e: e.get("review") == "accepted", "confirmed": lambda e: level(e) == 3}


def page():
    records = [load(p) for p in sorted(STATUS.glob("*/*.json"))]
    rules = [e for d in records for k in d["clauses"].values() for e in k.get("rules", {}).values()]
    detail = {d["ts"]: {"out": d.get("out", ""), "clauses": [[i, "out: " + k["out"] if "out" in k else "done" if k.get("done") else "open", [[n, LEVELS[level(e)], e.get("lean", "")] for n, e in k.get("rules", {}).items()]] for i, k in d["clauses"].items()]} for d in records}
    url = {s["ts"]: s["url"] for s in load(ROOT / "specs/sources.json")}
    data = {"rules": [len(rules)] + [sum(bool(f(e)) for e in rules) for f in ok.values()], "detail": detail,
            "specs": [[r["ts"], r["title"], r["version"], r["area"], r["status"], r["confirmed"], r["checked"], r["written"], r["todo"], r["out"], r["words"], r["tables"], r["figures"], url[r["ts"]]] for r in load(STATUS / "index.json")["specs"]]}
    return (ROOT / "dashboard/template.html").read_text(encoding="utf-8").replace("/*DATA*/null", json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"))


out = ROOT / "dashboard/index.html"
if "--check" in sys.argv:
    same = out.exists() and out.read_text(encoding="utf-8") == page()
    print("ok" if same else "dashboard/index.html is out of date: run tools/dashboard.py"); sys.exit(not same)
out.write_text(page(), encoding="utf-8", newline="\n"); print("dashboard/index.html written")
