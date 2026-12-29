"""Status of every specification, computed. No command sets a status.

    python tools/status.py show   <ts>
    python tools/status.py scope  <ts> --why TEXT   the owner leaves a whole specification out (empty text: back in)
    python tools/status.py update                   rebuild status/index.json, which the dashboard reads
    python tools/status.py check                    fail if a review is malformed or the index is out of date

status/evidence.json        what tools/verify.py found and tested: every rule of the library
status/reviews/<ts>.json    what readers answered, written by tools/review.py: {clause: {text, reader, date, rules, missing, out, failed}}
status/scope.json           what the owner decided, with the reason: areas kept for later, and specifications left out
status/index.json           all 684 specifications with their counts and status
specs/outline.json          the clauses of each specification without a word of their text: number, parent, fingerprint, whether they ask for something.
                            It stands in for the text, which is not in the repository. Where the text is, `check` compares the two.

A rule is
    written    when it exists in the library
    checked    + Lean proves a situation that respects it and one that breaks it, on the standard axioms
    confirmed  + a reader who caught the planted error accepted this exact text for this exact clause,
               and a real capture shows it without any contradiction, or it states why none can and the reader agrees
A clause has the level of its weakest rule once a reader accepted exactly these rules and found nothing missing; before that it is only `written`.
It is out when a reader agreed there is nothing to formalize. Any change of the text, of a rule or of what it rests on makes the review lapse.
A specification is `confirmed` or `checked` when all its clauses are, `in progress` once one has a rule, else `not started`.
`later`: its area waits, by decision of the owner; it is not counted in the totals of the page.
`to sort`: no duty word, code or table of fields was found in it. The document was emptied, points elsewhere, or states an algorithm: someone must look.
"""
import argparse, functools, hashlib, json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPECS, STATUS = ROOT / "specs", ROOT / "status"
LEVELS = ["todo", "written", "checked", "confirmed"]
PRESENCE = re.compile(r"presence( requirement)?|p|m/o|cardinality|requirement|mandatory/optional", re.I)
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


def load(p, default=None): return json.loads(p.read_text(encoding="utf-8")) if default is None or p.exists() else default
def save(p, d): p.parent.mkdir(parents=True, exist_ok=True); p.write_text(json.dumps(d, ensure_ascii=False, indent=1) + "\n", encoding="utf-8", newline="\n")
def digest(c): return c["digest"] if "digest" in c else hashlib.sha256(json.dumps(c["blocks"], ensure_ascii=False, sort_keys=True).encode()).hexdigest()[:16]
def area(ts): return next(a for a, r in AREAS if re.match(r, ts))


@functools.lru_cache(4)
def tree(ts):
    f = SPECS / ts[:2] / f"{ts}.json"
    if f.exists(): return {c["id"]: c for c in load(f)["clauses"]}
    return {i: {"id": i, "parent": up, "title": "", "blocks": [], "digest": d, "asks": bool(asks)} for i, up, d, asks in outline().get(ts, [])}


@functools.lru_cache(1)
def outline(): return load(SPECS / "outline.json", {})
def has_text(): return next(SPECS.glob("*/*.json"), None) is not None
def save_outline(d): (SPECS / "outline.json").write_text("{\n" + ",\n".join(f"{json.dumps(k)}: {json.dumps(v, ensure_ascii=False, separators=(',', ':'))}" for k, v in d.items()) + "\n}\n", encoding="utf-8", newline="\n")


def fields(rows): return any(PRESENCE.fullmatch(x.strip()) for r in rows[:2] for x in r) or any(x.strip() == "M" for r in rows for x in r)


def to_cover(c):
    """Clauses that ask for something: a duty word outside notes, code (ASN.1, ABNF), or a table saying which fields are mandatory. Not the cover, references or change history."""
    if "asks" in c: return c["asks"]
    if c["id"] in ("front", "Foreword", "Introduction", "1", "2") or re.search(r"change history", c["title"], re.I): return False
    return any(b["t"] == "code" or b["t"] == "table" and fields(b["rows"]) or (b["t"] not in ("note", "editor", "example") and DUTY.search(json.dumps([b.get("text"), b.get("rows")], ensure_ascii=False))) for b in c["blocks"])


def rules_of(ev):
    """{ts: {clause: {rule: evidence}}}"""
    out = {}
    for r, e in ev.items():
        for ts, c in e["sources"]: out.setdefault(ts, {}).setdefault(c, {})[r] = e
    return out


def gates(e, answer):
    """What one rule passed. `answer` is the reader's, or None when there is none for this exact text."""
    broken = e["strength"] == "must" and any(b for _, b in e["captures"].values()); accepted = bool(answer and answer["match"])
    return {"proved": e["proved"], "contradicted": broken, "reader": accepted,
            "seen": not broken and (any(n for n, _ in e["captures"].values()) or bool(e["unobservable"] and accepted and not answer["observable"]))}


def level(e, answer):
    g = gates(e, answer)
    return 1 if not g["proved"] else 3 if g["reader"] and g["seen"] else 2


def answers(review, text, rules):
    """The reader's answers that still hold, and whether the clause was found complete with exactly these rules."""
    if not review or review["text"] != text: return {}, False
    good = {r: a for r, a in review["rules"].items() if r in rules and a["digest"] == rules[r]["digest"]}
    return good, not review["missing"] and set(good) == set(rules) == set(review["rules"]) and all(a["match"] for a in good.values())


def clause(review, text, rules):
    """Level of a clause, None when it is out, and the level of each of its rules."""
    good, complete = answers(review, text, rules); each = {r: level(e, good.get(r)) for r, e in rules.items()}
    if not rules: return (None if review and review["text"] == text and review["out"] else 0), each
    low = min(each.values())
    return low if complete else min(low, 1), each


def scopes(): return load(STATUS / "scope.json", {"later": {}, "out": {}})


def row(a):
    r, rules, scope, later = a; ts = r["ts"]; t = tree(ts); reviews = load(STATUS / f"reviews/{ts}.json", {}); n = [0, 0, 0, 0]; out = 0; work = []
    for i, c in t.items():
        if not (i in rules or to_cover(c)): continue
        v, each = clause(reviews.get(i), digest(c), rules.get(i, {}))
        if v is None: out += 1
        else: n[v] += 1
        if each or i in reviews: work.append([i, "out" if v is None else LEVELS[v], [[k, LEVELS[x]] for k, x in each.items()], reviews.get(i, {}).get("missing", [])])
    total = sum(n)
    s = "out of scope" if scope else "later" if later else "to sort" if not total + out else "not started" if not (total - n[0] or out) else "confirmed" if n[3] == total else "checked" if n[2] + n[3] == total else "in progress"
    return {"ts": ts, "title": r["title"], "version": r["version"], "area": area(ts), "status": s, "clauses": total, **dict(zip(LEVELS, n)), "out": out,
            "words": r["words"], "tables": r["tables"], "figures": r["figures"], **({"why": scope} if scope else {}), **({"work": work} if work else {})}, [[i, c["parent"], digest(c), int(to_cover(c))] for i, c in t.items()]


def index():
    """What status/index.json and specs/outline.json must hold."""
    from concurrent.futures import ProcessPoolExecutor
    ev = load(STATUS / "evidence.json", {}); by = rules_of(ev); scope = scopes(); specs = load(SPECS / "index.json"); best = {}
    with ProcessPoolExecutor(5) as ex: rows = list(ex.map(row, [(r, by.get(r["ts"], {}), scope["out"].get(r["ts"]), scope["later"].get(area(r["ts"]))) for r in specs], chunksize=8))
    lines = {r["ts"]: o for r, o in rows}; rows = [r for r, _ in rows]
    total = dict.fromkeys(["written", "proved", "seen", "contradicted", "reader", "confirmed"], 0)
    for r, e in ev.items():
        g = []                                                   # a rule taken from several clauses must be accepted for each
        for ts, c in e["sources"]:
            a = answers(load(STATUS / f"reviews/{ts}.json", {}).get(c), digest(tree(ts)[c]), by[ts][c])[0].get(r); g.append({**gates(e, a), "confirmed": level(e, a) == 3})
        total["written"] += 1
        for k in total:
            if k != "written": total[k] += all(x[k] for x in g)
    return {"rules": total, "later": scope["later"], "specs": rows}, lines


def problems():
    for p in sorted(STATUS.glob("reviews/*.json")):
        for i, k in load(p).items():
            if i not in tree(p.stem): yield f"{p.stem} {i}: no such clause"
            if set(k) != {"text", "reader", "date", "rules", "missing", "out", "failed"}: yield f"{p.stem} {i}: malformed review"
    known = {r["ts"] for r in load(SPECS / "index.json")}
    if bad := set(scopes()["later"]) - {a for a, _ in AREAS}: yield f"scope: no area {bad}"
    for ts, why in scopes()["out"].items():
        if ts not in known or not why.strip(): yield f"scope: {ts}"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("cmd", choices=["show", "scope", "update", "check"]); p.add_argument("ts", nargs="?"); p.add_argument("--why")
    o = p.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    if o.cmd == "update": d, lines = index(); save(STATUS / "index.json", d); save_outline(lines); print("status/index.json and specs/outline.json written")
    elif o.cmd == "check":
        bad = list(problems())
        if not bad: d, lines = index(); bad = [f"{f} is out of date: run update" for f, a, b in (("status/index.json", load(STATUS / "index.json", {}), d), ("specs/outline.json", outline(), lines)) if a != b]
        print(*bad or ["ok" if has_text() else "ok, against specs/outline.json: the text is not here"], sep="\n"); sys.exit(bool(bad))
    elif not tree(o.ts or ""): sys.exit(f"unknown specification {o.ts}")
    elif o.cmd == "show": print(json.dumps(next(r for r in index()[0]["specs"] if r["ts"] == o.ts), ensure_ascii=False, indent=1))
    else:
        if o.why is None: sys.exit("scope needs --why")
        d = scopes(); d["out"].pop(o.ts, None); d["out"] |= {o.ts: o.why} if o.why.strip() else {}; save(STATUS / "scope.json", d)


if __name__ == "__main__": main()
