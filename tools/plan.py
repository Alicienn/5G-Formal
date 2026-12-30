"""The order of work: which package finishes which clauses, and what its checkpoint holds them against.

    python tools/plan.py show            sizes, tests and progress of every package, in order
    python tools/plan.py show <id>       one package: its specifications, its tests, and the clauses they cite
    python tools/plan.py draw <id> <n>   the tests of a checkpoint, drawn with a fixed seed: fewer than n when there are fewer
    python tools/plan.py left            the clauses with a "shall", "should" or "may", or a table that says what is mandatory or optional, that no rule cites, in each specification that has rules
    python tools/plan.py check           fail unless every clause and every usable test is in exactly one package

plan/packages.json, in order. `specs` and `tests` are patterns: `24.501` a whole specification, `24.501:6` a clause and those under it,
`35\\..*` a family. The longest clause wins, then the first package. So nothing is in two packages, and the last one, `.*`, takes what is left.
`reserved`: security test specifications. Like the conformance tests, nobody opens them before the checkpoint. docs/plan.md says how one runs.
"""
import argparse, collections, functools, json, random, re, sys
import find, status

PLAN = status.ROOT / "plan/packages.json"
CITED = re.compile(r"TS\s*(\d\d\.\d{3}(?:-\d)?)(?:\s*\[\d+\])?,?\s*(?:sub)?clauses?\s*([A-Z]?\d*(?:\.\d+[A-Za-z]*)+)")
DEMAND = re.compile(r"\b(shall|should|may)\b|\t(M|O|C|TV|TLV|LV|TLV-E|LV-E)(?=\t|\n|$)")
UE = ("38.523-1", "37.571-2", "34.229-5")


@functools.lru_cache(None)
def compiled(kind):
    out = []
    for n, p in enumerate(load()["packages"]):
        for x in p[kind]:
            ts, _, c = x.partition(":"); out.append((re.compile(ts), re.compile(re.escape(c) + r"(?![0-9A-Za-z]).*") if c else None, len(c), n, x))
    return sorted(out, key=lambda x: (-x[2], x[3]))


def load(): return status.load(PLAN)
def above(ts, cid):
    """A clause and those above it: RRC messages have a name instead of a number, only their parents tell where they are."""
    t = status.tree(ts); out = [cid]
    while (cid := (t.get(cid) or {}).get("parent")) and cid not in out: out.append(cid)
    return out


def owner(ts, cid, kind="specs"):
    ids = above(ts, cid)
    return next(((n, x) for t, c, _, n, x in compiled(kind) if t.fullmatch(ts) and (c is None or any(map(c.fullmatch, ids)))), None)


def text(c): return "\n".join(map(find.text, c["blocks"]))
def reserved(ts): return any(re.fullmatch(x, ts) for x in load()["reserved"])


@functools.lru_cache(None)
def tests():
    """{(ts, id): (title, [(ts, clause) it cites])}. A UE test is the clause above its `Conformance requirements`; a security test is a clause with a `Test Name`."""
    out = {}
    for r in status.load(status.SPECS / "index.json"):
        ts = r["ts"]; t = status.tree(ts) if ts in UE or reserved(ts) else {}
        for i, c in t.items():
            if ts in UE and re.fullmatch(r"\s*conformance requirements?\s*", c["title"], re.I) and c["parent"] in t:
                if refs := sorted(set(CITED.findall(text(c)))): out[ts, c["parent"]] = (t[c["parent"]]["title"], refs)
            elif ts not in UE and re.search(r"Test Name", text(c), re.I): out[ts, i] = (c["title"], sorted(set(CITED.findall(re.sub(r"\[\d+\]", "", text(c))))))
    return out


def clauses():
    """(ts, clause, package) for every clause to cover outside the areas kept for later and the reserved specifications."""
    s = status.scopes(); by = status.rules_of(status.load(status.STATUS / "evidence.json", {}))
    for r in status.load(status.SPECS / "index.json"):
        ts = r["ts"]
        if status.area(ts) in s["later"] or ts in s["out"] or reserved(ts): continue
        for i, c in status.tree(ts).items():
            if i in by.get(ts, {}) or status.to_cover(c): yield ts, i, owner(ts, i)


def problems():
    ps = load()["packages"]; used = set()
    if len({p["id"] for p in ps}) != len(ps): yield "two packages have the same id"
    for ts, i, o in clauses():
        if o is None: yield f"{ts} {i}: in no package"
        else: used.add(o)
    text = status.has_text()                                                     # without it nobody can tell what is a test
    for (ts, i) in tests():
        o = owner(ts, i, "tests")
        if o is None: yield f"test {ts} {i}: in no package"
        else: used.add((*o, "t"))
    known = [r["ts"] for r in status.load(status.SPECS / "index.json")]          # a specification may have nothing to cover, a named clause may not
    for n, p in enumerate(ps):
        for x in p["specs"] + (p["tests"] if text else []):
            ts, _, c = x.partition(":")
            if not any(re.fullmatch(ts, k) for k in known) or c and not {(n, x), (n, x, "t")} & used: yield f"{p['id']}: `{x}` matches nothing"


def draw(pid, n):
    k = next(i for i, p in enumerate(load()["packages"]) if p["id"] == pid); mine = sorted(t for t in tests() if (o := owner(*t, "tests")) and o[0] == k)
    return mine if len(mine) <= n else sorted(random.Random(pid).sample(mine, n))


def left():
    """{ts: [clause]} for each specification that has rules: the clauses with a demand in their words or in a table that no rule cites."""
    cited = collections.defaultdict(set); [cited[ts].add(c) for e in status.load(status.STATUS / "evidence.json", {}).values() for ts, c in e["sources"]]
    return {ts: [c for c, x in status.tree(ts).items() if c not in cited[ts] and DEMAND.search(text(x))] for ts in sorted(cited)}


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("cmd", choices=["show", "draw", "check", "left"]); a.add_argument("id", nargs="?"); a.add_argument("n", nargs="?", type=int, default=50)
    o = a.parse_args(); sys.stdout.reconfigure(encoding="utf-8"); ps = load()["packages"]
    if o.cmd == "left": return [print(f"{ts}: {len(v)}  {', '.join(v)}") for ts, v in left().items() if not o.id or ts == o.id]
    if o.id and o.id not in [p["id"] for p in ps]: sys.exit(f"unknown package {o.id}")
    if o.cmd == "check": bad = list(problems()); print(*bad[:40] or ["ok" if status.has_text() else "ok for the clauses; the tests were not checked, the text is not here"], sep="\n"); sys.exit(bool(bad))
    if not status.has_text(): sys.exit("this needs the text of the specifications: see `Rebuild everything` in README.md")
    if o.cmd == "draw":
        for t in draw(o.id, o.n): print(*t, tests()[t][0])
        return
    mine = collections.defaultdict(list); T = collections.defaultdict(list); done = {(s["ts"], w[0]): w[1] for s in status.load(status.STATUS / "index.json")["specs"] for w in s.get("work", [])}
    for ts, i, k in clauses(): mine[k[0]].append((ts, i))
    for t in tests(): T[owner(*t, "tests")[0]].append(t)
    cited = {r for _, refs in tests().values() for r in refs}
    if not o.id: print(f"{'':3}{'package':16}{'clauses':>8}{'accepted':>9}{'tests':>7}{'clauses a test cites':>22}")
    for n, p in enumerate(ps):
        c = mine[n]; ok = sum(done.get(x) in ("checked", "confirmed") for x in c); hit = [x for x in c if x in cited]
        if not o.id: print(f"{n + 1:2} {p['id']:16}{len(c):8}{ok:9}{len(T[n]):7}{len(hit):22}")
        elif p["id"] == o.id:
            print(f"{p['title']}. {p['why']}\n{len(c)} clauses, {ok} accepted, {len(T[n])} tests, which cite {len(hit)} of the clauses" + (f"\nAlso: {p['other']}" if p["other"] else ""))
            for ts, k in sorted(collections.Counter(x[0] for x in c).items()): print(f"  {ts}  {k}")


if __name__ == "__main__": main()
