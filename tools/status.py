"""Status of every specification, computed from recorded evidence. Nobody writes a status by hand.

    python tools/status.py record <ts> <clause> <rule> --lean NAME [--proof] [--sabotage] [--capture yes|no|n/a] [--review accepted|refused]
    python tools/status.py done   <ts> <clause>             every rule of the clause is listed
    python tools/status.py out    <ts> <clause> --why TEXT  nothing to formalize there
    python tools/status.py out    <ts> --why TEXT           the whole specification is out of scope
    python tools/status.py show   <ts>
    python tools/status.py update                           rebuild status/index.json, which the dashboard reads
    python tools/status.py check                            fail if a record is malformed or the index is out of date

status/<series>/<ts>.json   evidence, only for specifications with work: {ts, out, clauses: {id: {text, done, out, rules: {name: evidence}}}}
status/index.json           all 684 specifications with their counts and status. No text of the specifications in either.

A rule is at the highest level whose evidence it has:
    written    a Lean statement exists
    checked    + it is proved possible to respect (proof) and to break (sabotage)
    confirmed  + an independent reader accepted it against the text, and a real capture shows it (or none can: n/a)
A clause has the level of its weakest rule once `done`; before that it is only `written`. It lapses to `written` when its text changes.
A specification is `confirmed` or `checked` when all its clauses are, `in progress` once one has a rule, else `not started`.
`to sort`: no duty word was found in it. The document was emptied, points elsewhere, or states an algorithm: someone must look.
"""
import argparse, hashlib, json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPECS, STATUS = ROOT / "specs", ROOT / "status"
LEVELS = ["todo", "written", "checked", "confirmed"]
FIELDS = {"lean", "proof", "sabotage", "capture", "review"}
DUTY = re.compile(r"\b(shall|should|must)\b", re.I)
AREAS = [  # first match wins
    ("Conformance tests", r"34\.|36\.5|37\.5|38\.5|37\.14|38\.14|38\.115|38\.176|38\.181|36\.14|31\.12|26\.13[23]"),
    ("Radio performance", r"3[678]\.1|38\.307|36\.307"),
    ("LTE radio", r"36\."), ("Physical layer", r"38\.2|37\.213"), ("Layer 2", r"38\.32|38\.340|38\.314|37\.324|38\.351|38\.391"),
    ("RRC and idle mode", r"38\.3|37\.3"), ("RAN interfaces", r"3[78]\.4"),
    ("NAS", r"24\.(501|502|526|301|008|007)$"), ("Security", r"33\.|35\."),
    ("5G core", r"23\.(50\d|288|548|247|304|256|316)$|29\.(244|281|5\d\d)"),
    ("EPC, IMS and services", r"2[1347]\.|29\."), ("Service requirements", r"22\."), ("Media", r"26\."),
    ("Management and charging", r"28\.|32\."), ("SIM", r"31\.")]


def load(p): return json.loads(p.read_text(encoding="utf-8"))
def save(p, d): p.parent.mkdir(parents=True, exist_ok=True); p.write_text(json.dumps(d, ensure_ascii=False, indent=1) + "\n", encoding="utf-8", newline="\n")
def path(ts): return STATUS / ts[:2] / f"{ts}.json"
def record(ts): return load(path(ts)) if path(ts).exists() else {"ts": ts, "clauses": {}}
def digest(c): return hashlib.sha256(json.dumps(c["blocks"], ensure_ascii=False, sort_keys=True).encode()).hexdigest()[:16]
def area(ts): return next(a for a, r in AREAS if re.match(r, ts))


def tree(ts):
    d = load(SPECS / ts[:2] / f"{ts}.json")
    return {c["id"]: c for c in d["clauses"]}


def to_cover(c):
    """Clauses that ask for something: a duty word outside notes, or code (ASN.1, ABNF). Not the cover, references or change history."""
    if c["id"] in ("front", "Foreword", "Introduction", "1", "2") or re.search(r"change history", c["title"], re.I): return False
    return any(b["t"] == "code" or (b["t"] not in ("note", "editor", "example") and DUTY.search(json.dumps([b.get("text"), b.get("rows")], ensure_ascii=False))) for b in c["blocks"])


def level(e):
    if not e.get("lean"): return 0
    if not (e.get("proof") and e.get("sabotage")): return 1
    return 3 if e.get("review") == "accepted" and e.get("capture") in ("yes", "n/a") else 2


def clause_level(k, text):
    if "out" in k: return None
    low = min((level(e) for e in k.get("rules", {}).values()), default=0)
    return low if low <= 1 or (k.get("done") and k["text"] == text) else 1


def row(r):
    """One line of the index."""
    ts = r["ts"]; t = tree(ts); whole = record(ts); rec = whole["clauses"]; n = [0, 0, 0, 0]; out = 0
    for i, c in t.items():
        if not (i in rec or to_cover(c)): continue
        v = clause_level(rec[i], digest(c)) if i in rec else 0
        if v is None: out += 1
        else: n[v] += 1
    rules = [0, 0, 0, 0]
    for k in rec.values():
        for e in k.get("rules", {}).values(): rules[level(e)] += 1
    total = sum(n)
    s = "out of scope" if whole.get("out") else "to sort" if not total + out else "not started" if not (total - n[0] or out) else "confirmed" if n[3] == total else "checked" if n[2] + n[3] == total else "in progress"
    return {"ts": ts, "title": r["title"], "version": r["version"], "area": area(ts), "status": s, "clauses": total, **dict(zip(LEVELS, n)), "out": out, "rules": rules[1:],
            "words": r["words"], "tables": r["tables"], "figures": r["figures"]}


def index():
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(5) as ex: return list(ex.map(row, load(SPECS / "index.json"), chunksize=8))


def problems():
    for p in sorted(STATUS.glob("*/*.json")):
        d = load(p); t = tree(d["ts"])
        for i, k in d["clauses"].items():
            if i not in t: yield f"{d['ts']} {i}: no such clause"; continue
            if k.get("text") != digest(t[i]): yield f"{d['ts']} {i}: the text changed since the work was done"
            if "out" in k and (k.get("rules") or not k["out"].strip()): yield f"{d['ts']} {i}: out of scope needs a reason and no rule"
            for n, e in k.get("rules", {}).items():
                if set(e) - FIELDS or e.get("capture", "no") not in ("yes", "no", "n/a") or e.get("review", "accepted") not in ("accepted", "refused"): yield f"{d['ts']} {i} {n}: malformed evidence"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("cmd", choices=["record", "done", "out", "show", "update", "check"]); p.add_argument("a", nargs="*")
    p.add_argument("--lean"); p.add_argument("--proof", action="store_true"); p.add_argument("--sabotage", action="store_true")
    p.add_argument("--capture", choices=["yes", "no", "n/a"], default="no"); p.add_argument("--review", choices=["accepted", "refused"]); p.add_argument("--why")
    o = p.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    if o.cmd == "update":
        save(STATUS / "index.json", {"specs": index()}); print("status/index.json written"); return
    if o.cmd == "check":
        bad = list(problems()) + ([] if load(STATUS / "index.json") == {"specs": index()} else ["status/index.json is out of date: run update"])
        print(*bad or ["ok"], sep="\n"); sys.exit(bool(bad))
    ts = o.a[0]
    if o.cmd == "show": print(json.dumps(row(next(r for r in load(SPECS / "index.json") if r["ts"] == ts)), ensure_ascii=False, indent=1)); return
    if ts not in {r["ts"] for r in load(SPECS / "index.json")}: sys.exit(f"unknown specification {ts}")
    d = record(ts)
    if o.cmd == "out" and len(o.a) == 1:
        if not o.why: sys.exit("out needs --why")
        d["out"] = o.why; save(path(ts), d); return
    if o.a[1] not in tree(ts): sys.exit(f"no clause {o.a[1]} in {ts}")
    c = tree(ts)[o.a[1]]; k = d["clauses"].setdefault(o.a[1], {}); now = digest(c)
    if k.get("text") not in (None, now): k.clear()                 # work on another text does not count
    k["text"] = now
    if o.cmd == "out":
        if not o.why or k.get("rules"): sys.exit("out needs --why, and no rule in the clause")
        k["out"] = o.why
    elif o.cmd == "done":
        if not k.get("rules"): sys.exit("no rule recorded in this clause")
        k["done"] = True
    else:
        if not o.lean: sys.exit("--lean is required")
        k.pop("out", None); e = {"lean": o.lean, "proof": o.proof, "sabotage": o.sabotage, "capture": o.capture}
        if o.review: e["review"] = o.review
        k.setdefault("rules", {})[o.a[2]] = e
    save(path(ts), d)


if __name__ == "__main__": main()
