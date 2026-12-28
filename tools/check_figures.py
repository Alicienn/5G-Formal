"""Does every figure named in the trees exist as a readable image?   python tools/check_figures.py"""
import json
from concurrent.futures import ThreadPoolExecutor
from PIL import Image
from spec import OUT

def state(p):
    if not p.exists(): return "missing"
    try:
        with Image.open(p) as im: im.load(); return "tiny" if max(im.size) < 8 else "ok"
    except Exception: return "unreadable"

named, empty = set(), 0
for r in json.loads((OUT / "index.json").read_text(encoding="utf-8")):
    f = OUT / r["file"]
    for c in json.loads(f.read_text(encoding="utf-8"))["clauses"]:
        for b in c["blocks"]:
            if b["t"] == "figure":
                empty += not b["files"]; named.update(f.with_name(r["ts"] + "-figures") / x for x in b["files"])
with ThreadPoolExecutor(8) as ex: res = dict(zip(named, ex.map(state, named)))
print(len(named), "images named,", *(f"{sum(v == k for v in res.values())} {k}," for k in ("ok", "tiny", "missing", "unreadable")), empty, "figures whose image is not in the Word file")
print(*[f"{p.parent.name}/{p.name} {v}" for p, v in res.items() if v in ("missing", "unreadable")][:40], sep="\n")
