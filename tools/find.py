"""Find anything by any of its names: where it is defined, its format, its Lean object, and where it is used.

    python tools/find.py S-NSSAI                    the summary; `Snssai`, `s-nssai` or `single network slice...` give the same
    python tools/find.py S-NSSAI --show             + the full ASN.1 and YAML definitions
    python tools/find.py S-NSSAI --in 23.502        the clauses of one specification that mention it, most relevant first
    python tools/find.py S-NSSAI --all              every definition and every specification, without cuts
    python tools/find.py --clause 38.413 9.3.1.24   everything around one clause: citations both ways, formats, Lean objects, abbreviations. Read it before writing.
    python tools/find.py --objects [WORD]           the catalogue of Lean objects

Names are compared without case, spaces or hyphens, and an abbreviation leads to what it stands for.
The index is built from specs/ in .cache/find.db the first time, and again when specs/ changes. Lean objects come from status/objects.json (tools/verify.py).
"""
import argparse, collections, hashlib, json, os, re, sqlite3, sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import spec

ROOT = Path(__file__).resolve().parent.parent
SPECS, DB = ROOT / "specs", ROOT / ".cache/find.db"
ASN = re.compile(r"^[ \t]*([A-Za-z][\w-]*)(?:[ \t]*\{[^{}\n]*\}|[ \t]+[A-Z][\w-]*(?:[ \t]+[A-Z]+)?)?[ \t]*::=", re.M)
TITLE = re.compile(r"^(?:Type|Enumeration|Data type|Information element|Resource)\s*:?\s+|\s+(?:IEs?|information element)$|\s+(?:IE )?within .*$", re.I)
PLAIN = {"octetstring", "bitstring", "integer", "boolean", "enumerated", "utf8string", "string", "ietype", "ie", "iename", "shall", "true", "false"}
KINDS = {"asn1": "ASN.1", "yaml": "YAML", "operation": "YAML operation", "clause": "clause", "term": "term", "abbr": "abbreviation"}


def key(s): return re.sub(r"[^a-z0-9]", "", s.lower())
def words(s): return re.findall(r"[a-z0-9]+", re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", s).lower())
def text(b): return "\n".join("\t".join(r) for r in b["rows"]) + "\n" + b.get("caption", "") if b["t"] == "table" else b.get("text", b.get("caption", ""))


def yaml_defs(src):
    """(kind, name, line, body) for every schema and every operation of an OpenAPI file."""
    lines = src.splitlines(); i = 0
    while i < len(lines):
        if m := re.match(r"( +)schemas:\s*$", lines[i]):
            base = len(m[1]); j = i + 1; depth = None; start = None; name = None
            while j <= len(lines):
                l = lines[j] if j < len(lines) else ""; ind = len(l) - len(l.lstrip())
                live = l.strip() and not l.lstrip().startswith("#"); end = j == len(lines) or live and ind <= base
                if live and depth is None and not end: depth = ind
                if end or live and ind == depth:
                    if name: yield "yaml", name, start + 1, "\n".join(lines[start:j]).rstrip()
                    if end: break
                    name, start = l.strip().split(":")[0].strip("'\" "), j
                j += 1
            i = j; continue
        if m := re.match(r"\s+operationId:\s*([\w.-]+)", lines[i]):
            verb = next((k for k in range(i, -1, -1) if re.match(r"\s+(get|post|put|patch|delete|options|head):\s*$", lines[k])), i); path = next((lines[k].strip().rstrip(":") for k in range(verb, -1, -1) if re.match(r"\s+'?/", lines[k])), "")
            yield "operation", m[1], verb + 1, lines[verb].strip().rstrip(":").upper() + " " + path.strip("'")
        i += 1


def asn_defs(src):
    ms = list(ASN.finditer(src))
    for m, n in zip(ms, ms[1:] + [None]): yield m[1], src[m.start():n.start() if n else len(src)].split("-- TAG-")[0].strip()


def scan(path):
    """What one specification gives: clauses for the text index, and definitions."""
    d = json.loads(Path(path).read_text(encoding="utf-8")); ts = Path(path).stem; cl, defs, said = [], [], []; ids = {c["id"] for c in d["clauses"]}
    for c in d["clauses"]:
        said += [(c["id"], *(x.split(" ", 1) if " " in x else (x, "") if re.match(r"\d\d\.\d{3}", x) and x not in ids else (ts, x))) for x in spec.cites(c, ids, ts)]
        body = "\n".join(map(text, c["blocks"])); cl.append((c["id"], c["title"], body)); t = TITLE.sub("", c["title"]).strip()
        if c["id"] not in ("front", "1", "2") and 1 < len(key(t)) < 80: defs.append(("clause", t, c["id"], 0, ""))
        if code := "\n".join(b["text"] for b in c["blocks"] if b["t"] == "code"): defs += [("asn1", n, c["id"], 0, b) for n, b in asn_defs(code)]
        if re.search(r"abbreviation", c["title"], re.I): defs += [("abbr", a.strip(), c["id"], 0, " ".join(e.split())) for b in c["blocks"] if "\t" in b.get("text", "") for a, e in [b["text"].split("\t", 1)] if 1 < len(a.strip()) < 30 and e.strip()]
        elif re.search(r"^(terms|definitions)\b", c["title"], re.I): defs += [("term", m[1], c["id"], 0, "") for b in c["blocks"] if b["t"] == "para" and (m := re.match(r"([^:.\n]{2,60}):\s", b["text"]))]
    for f in sorted(Path(path).with_name(f"{ts}-files").glob("*.y*ml")): defs += [(k, n, f.name, l, b) for k, n, l, b in yaml_defs(f.read_text(encoding="utf-8", errors="replace"))]
    return ts, cl, defs, said


def stamp(): return hashlib.sha256((SPECS / "index.json").read_bytes() + Path(__file__).read_bytes() + Path(spec.__file__).read_bytes()).hexdigest()


def build():
    t = time.time(); print("Building the index, once...", file=sys.stderr, flush=True); DB.parent.mkdir(exist_ok=True); tmp = DB.with_suffix(f".{os.getpid()}.tmp"); tmp.unlink(missing_ok=True)
    q = sqlite3.connect(tmp); q.executescript("pragma journal_mode=off; pragma synchronous=off; pragma cache_size=-200000; create table clause(id integer primary key, ts, cid, title); create table def(id integer primary key, key, name, kind, ts, place, line, body);"
        "create table ref(def, key); create table cite(ts, cid, ts2, cid2); create table meta(stamp); create virtual table txt using fts5(t, content='', detail=full, tokenize='unicode61 remove_diacritics 0');")
    n = 0
    with ProcessPoolExecutor(6) as ex:
        for ts, cl, defs, said in ex.map(scan, sorted((str(p) for p in SPECS.glob("*/*.json")), key=os.path.getsize, reverse=True)):
            for cid, title, body in cl: n += 1; q.execute("insert into clause values(?,?,?,?)", (n, ts, cid, title)); q.execute("insert into txt(rowid,t) values(?,?)", (n, title + "\n" + body))
            q.executemany("insert into cite values(?,?,?,?)", [(ts, *x) for x in said])
            q.executemany("insert into def(key,name,kind,ts,place,line,body) values(?,?,?,?,?,?,?)", [(key(d[1]), d[1], d[0], ts, *d[2:]) for d in defs])
    named = {k for k, in q.execute("select distinct key from def where kind in ('asn1','yaml')")}
    for i, k, kind, body in q.execute("select id,key,kind,body from def where kind in ('asn1','yaml')").fetchall():
        used = {key(x) for x in (re.findall(r"#/components/schemas/([\w.-]+)", body) if kind == "yaml" else re.findall(r"\b[A-Z][\w-]*", re.sub(r"--.*", "", body)))} & named - {k}
        q.executemany("insert into ref values(?,?)", [(i, u) for u in used])
    q.executescript("create index d on def(key); create index r on ref(key); create index c on clause(ts,cid); create index ci on cite(ts,cid); create index cj on cite(ts2,cid2);"); q.execute("insert into meta values(?)", (stamp(),)); q.commit(); q.close(); os.replace(tmp, DB); print(f"done in {time.time() - t:.0f} s", file=sys.stderr)


def db():
    if DB.exists():
        q = sqlite3.connect(DB)
        try:
            if q.execute("select stamp from meta").fetchone() == (stamp(),): return q
        except sqlite3.DatabaseError: pass
        q.close()
    build(); return sqlite3.connect(DB)


def objects():
    f = ROOT / "status/objects.json"
    return json.loads(f.read_text(encoding="utf-8")) if f.exists() else {}


def names_of(o, e): return {key(o.split(".")[-1]), *map(key, e["also"])}


def family(q, what):
    """All the names of one thing: [(name)], what the abbreviation stands for."""
    k = key(what); full = collections.Counter(b for b, in q.execute("select body from def where key=? and kind='abbr'", (k,)))
    short = collections.Counter(a for a, b in q.execute("select name, body from def where kind='abbr' and body=? collate nocase", (what,)))
    for o, e in objects().items():
        if k in names_of(o, e): return {k, *names_of(o, e)}, full, short
    return {k} | {key(a) for a, _ in short.most_common(1)}, full, short


def mentions(q, keys, names):
    """{clause row: count} by phrase, for every spelling."""
    ph = {" ".join(w) for n in names for w in (words(n), re.findall(r"[a-z0-9]+", n.lower())) if w}
    return [r for r, in q.execute("select rowid from txt where txt match ? order by rank limit 200000", (" OR ".join(f'"{p}"' for p in sorted(ph)),))] if ph else []


def lean_line(o, e): return f"  {o}  {e['doc']}  ({e['file']}:{e['line']}; from {', '.join(e['from']) or 'nothing'}; {len(e['rules'])} rules rest on it)"


def cut(xs, n, all_): return xs if all_ else xs[:n]


def lookup(q, what, o):
    keys, full, short = family(q, what); marks = ",".join("?" * len(keys)); ks = sorted(keys)
    ds = q.execute(f"select id,name,kind,ts,place,line,body from def where key in ({marks})", ks).fetchall(); lean = [(n, e) for n, e in objects().items() if names_of(n, e) & keys]
    names = collections.Counter(d[1] for d in ds) or {what: 1}; seen = mentions(q, keys, {what, *names, *(a for n, e in lean for a in e["also"])})
    if o.within:
        rows = {r: (c, t) for r, c, t in q.execute("select id,cid,title from clause where ts=?", (o.within,))}; hits = [r for r in seen if r in rows]
        print(f"{len(hits)} clauses of TS {o.within} mention {what}:"); print(*(f"  {rows[r][0]}  {rows[r][1]}" for r in cut(hits, 60, o.all)), sep="\n"); more(len(hits), 60, o.all); return
    print(what + (f", written {', '.join(n for n, _ in names.most_common(6) if n != what)}" if set(names) - {what} else "") + (": " + " / ".join(b for b, _ in full.most_common(3)) if full else "") + (f" (abbreviation {short.most_common(1)[0][0]})" if short else ""))
    print("\nLean object:" if lean else "\nLean object: none"); print(*(lean_line(*x) for x in lean), sep="\n", end="\n" if lean else "")
    ds = [d for d in ds if d[2] != "abbr"]; order = {"term": 0, "asn1": 1, "yaml": 2, "operation": 3, "clause": 4}; ds.sort(key=lambda d: (order[d[2]], d[3], d[4]))
    print("\nDefined:" if ds else "\nDefined: nowhere under this name")
    show = [d for k in order for d in cut([d for d in ds if d[2] == k], 8, o.all)]
    for _, n, k, ts, place, line, body in show:
        print(f"  {ts} {place}{':' + str(line) if line else ''}  {n}  [{KINDS[k]}]" + (f" {body}" if k == "operation" else f" {len(body.splitlines())} lines" if body else ""))
        if o.show and k in ("asn1", "yaml"): print("\n".join("      " + l.replace("\t", "  ") for l in body.splitlines()))
    more(len(ds), len(show), o.all)
    users = q.execute(f"select distinct d.name,d.ts from ref r join def d on d.id=r.def where r.key in ({marks}) order by d.ts,d.name", ks).fetchall()
    if users: print(f"\nPart of {len(users)} other formats: " + ", ".join(f"{n} ({t})" for n, t in cut(users, 12, o.all)) + ("" if o.all or len(users) <= 12 else ", ..."))
    by = collections.Counter(t for i in range(0, len(seen), 900) for t, in q.execute(f"select ts from clause where id in ({','.join('?' * len(seen[i:i + 900]))})", seen[i:i + 900]))
    print(f"\nMentioned in {len(seen)} clauses of {len(by)} specifications: " + ", ".join(f"{t} ({n})" for t, n in cut(by.most_common(), 15, o.all)) + ("" if o.all or len(by) <= 15 else ", ..."))
    if seen: print("  most about it: " + "; ".join("{} {} {}".format(*q.execute("select ts,cid,title from clause where id=?", (r,)).fetchone()) for r in seen[:5]))


def more(n, shown, all_):
    if n > shown and not all_: print(f"  ... {n - shown} more: --all")


def named_in(q, ts, cid):
    """What a clause names: [(name in the text, definitions)], the more specific names first."""
    c = next((c for c in json.loads((SPECS / ts[:2] / f"{ts}.json").read_text(encoding="utf-8"))["clauses"] if c["id"] == cid), None)
    if not c: sys.exit(f"no clause {cid} in {ts}")
    toks = [m for m in re.finditer(r"[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*", c["title"] + "\n" + "\n".join(map(text, c["blocks"])))]; src = toks[0].string if toks else ""; cand = {}
    for i in range(len(toks)):
        for n in range(1, 7):
            if i + n > len(toks) or n > 1 and not re.fullmatch(r"[ \u00a0]", src[toks[i + n - 2].end():toks[i + n - 1].start()]): break
            s = src[toks[i].start():toks[i + n - 1].end()]
            if re.search(r"[A-Z]", s[1:]) and len(key(s)) > 2: cand.setdefault(key(s), []).append((s, i, n))
    ks = list(cand); defs = {}
    for i in range(0, len(ks), 900):
        for d in q.execute(f"select key,name,kind,ts,place,line,body from def where key in ({','.join('?' * len(ks[i:i + 900]))}) and not (kind='clause' and ts=? and place=?)", (*ks[i:i + 900], ts, cid)): defs.setdefault(d[0], []).append(d[1:])
    longest = {}
    for k in defs:
        for s, i, n in cand[k]:
            for j in range(i, i + n): longest[j] = max(longest.get(j, (0, "")), (n, k))
    kept = {k for _, k in longest.values()}
    return c, [(cand[k][0][0], k, defs[k]) for k in sorted(kept, key=lambda k: cand[k][0][1])]


def clause(q, ts, cid, o):
    c, found = named_in(q, ts, cid); objs = objects(); lean, abbr = [], []; groups = {"Formats, ASN.1 or YAML": [], "Terms and elements defined in a clause": []}
    print(f"TS {ts} {cid} {c['title']}\nText: python tools/spec.py read {ts} {cid}\n")
    for s, k, ds in found:
        lean += [(n, e) for n, e in objs.items() if k in names_of(n, e) and (n, e) not in lean]; ab = collections.Counter(d[5] for d in ds if d[1] == "abbr")
        if ab: abbr.append(f"{s}: {ab.most_common(1)[0][0]}")
        # the same specification first, then the common data types, then the same series
        ds = sorted((d for d in ds if d[1] in ("asn1", "yaml", "term", "clause") and not k.startswith("note") and k not in PLAIN), key=lambda d: (d[2] != ts, d[1] not in ("asn1", "yaml"), d[2] != "29.571", d[2][:2] != ts[:2], d[1] != "term", d[2]))
        fmt = [d for d in ds if d[1] in ("asn1", "yaml")]; line = lambda ds: f"  {s}: " + "; ".join(f"{d[2]} {d[3]}" + (f":{d[4]}" if d[4] else "") for d in ds[:3]) + (f"; {len(ds) - 3} more" if len(ds) > 3 else "")
        if fmt: groups["Formats, ASN.1 or YAML"].append(line(fmt))
        elif ds: groups["Terms and elements defined in a clause"].append(line(ds))
    lean += [(n, e) for n, e in objs.items() if f"{ts} {cid}" in e["from"] and (n, e) not in lean]
    title = lambda t, i: (q.execute("select title from clause where ts=? and cid=?", (t, i)).fetchone() or ["no such clause"])[0] if i else "the whole specification"
    for head, rows in (("Cites", q.execute("select distinct ts2,cid2 from cite where ts=? and cid=? order by ts2!=?,ts2,cid2", (ts, cid, ts)).fetchall()), ("Cited by", q.execute("select distinct ts,cid from cite where ts2=? and cid2=? order by ts!=?,ts,cid", (ts, cid, ts)).fetchall())):
        print(f"{head} ({len(rows)}):" + ("" if rows else " none found")); print(*(f"  {t} {i}".rstrip() + f"  {title(t, i)}" for t, i in cut(rows, 12, o.all)), sep="\n", end="\n" if rows else ""); more(len(rows), 12, o.all)
    print("\nLean objects that may fit:" if lean else "\nLean objects that may fit: none yet"); print(*(lean_line(*x) for x in lean), sep="\n", end="\n" if lean else "")
    for g, rows in groups.items():
        if rows: print(f"\n{g} ({len(rows)}):"); print(*cut(rows, 25, o.all), sep="\n"); more(len(rows), 25, o.all)
    if abbr: print("\nAbbreviations: " + "; ".join(abbr))
    print("\nOne name in full: python tools/find.py NAME --show")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("what", nargs="*"); p.add_argument("--clause", nargs=2, metavar=("TS", "CLAUSE")); p.add_argument("--objects", nargs="?", const="", metavar="WORD"); p.add_argument("--in", dest="within"); p.add_argument("--show", action="store_true"); p.add_argument("--all", action="store_true")
    o = p.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    if o.objects is not None:
        w = key(o.objects); hit = [x for x in sorted(objects().items()) if w in key(x[0] + x[1]["doc"] + "".join(x[1]["also"] + x[1]["from"]))]
        print(*([lean_line(*x) for x in hit] or ["no object" + (f" for {o.objects}" if w else " yet")]), sep="\n")
    elif o.clause: clause(db(), *o.clause, o)
    elif o.what: lookup(db(), " ".join(o.what), o)
    else: p.print_help()


if __name__ == "__main__": main()
