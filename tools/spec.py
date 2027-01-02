"""3GPP specifications as a tree of clauses, built from the original Word files.

    python tools/spec.py build <folder of 3GPP zips>
    python tools/spec.py old <folder of 3GPP zips> <path of soffice>   old .doc files -> .docx, needed before build
    python tools/spec.py figures <path of soffice>            turns the Word drawings into PNG images
    python tools/spec.py toc  29.244 [clause] [--depth N]     titles and sizes only
    python tools/spec.py read 29.244 <clause> [--depth N]     content; deeper clauses are listed, not shown
    python tools/spec.py find 29.244 <regex>                  clauses whose content matches

The text is copyrighted by the 3GPP partners: it stays on your computer, git ignores it. Written to specs/: specs/index.json,
specs/<series>/<number>.json, <number>-figures/ and <number>-files/ (YAML, ABNF, XSD... shipped with the text).
One JSON file per specification: {ts, version, title, clauses: [{id, title, level, parent, blocks, refs}]}, in document order.
A block is {t: para|list|note|editor|example|code|table|figure, ...}. A cell merged downwards is repeated, so a row stands alone;
`spans` gives the width of each cell, in columns. `mark` is the bullet or number of a list item.
"""
import argparse, glob, hashlib, io, json, os, re, shutil, subprocess, sys, tempfile, zipfile
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "specs"
W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"
R = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
REF = re.compile(r"\b(?:sub)?clauses?\s+((?:[A-Z]|\d+)(?:\.\d+[A-Za-z]*)*)(?:\s+(?:of|in)\s+(?:3GPP\s+)?TS\s*(\d\d\.\d{3}(?:-\d+)?))?")


def text(el):
    """Visible text: tabs and line breaks kept, deleted revisions, instructions and duplicate fallbacks skipped."""
    out = []
    def go(e):
        t = e.tag
        if t in (W + "del", W + "moveFrom", W + "instrText") or not isinstance(t, str) or t.endswith("}Fallback"): return
        if t in (W + "t", M + "t"): out.append(e.text or "")
        elif t == W + "tab": out.append("\t")
        elif t in (W + "br", W + "cr"): out.append("\n")
        elif t == W + "noBreakHyphen": out.append("-")
        for c in e:
            if t != W + "pPr": go(c)
        if t == W + "p" and out and out[-1] != "\n": out.append("\n")
    go(el)
    return re.sub(r"[ \xa0]+", " ", "".join(out)).strip()


def table(el):
    rows, spans, above = [], [], {}
    for tr in el.iter(W + "tr"):
        if next(tr.iterancestors(W + "tbl")) is not el: continue
        row, wide, col = [], [], 0
        for tc in (c for c in tr.iter(W + "tc") if next(c.iterancestors(W + "tr")) is tr):
            pr = tc.find(W + "tcPr"); span = 1; merge = None
            if pr is not None:
                g = pr.find(W + "gridSpan"); merge = pr.find(W + "vMerge")
                if g is not None: span = int(g.get(W + "val"))
            v = text(tc)
            if merge is not None and merge.get(W + "val") != "restart": v = v or above.get(col, "")
            above[col] = v
            row.append(v); wide.append(span); col += span
        rows.append(row); spans.append(wide)
    return {"rows": rows} | ({"spans": spans} if any(n > 1 for w in spans for n in w) else {})


def kind(style):
    s = style.lower()
    if s in ("no", "nf", "tan"): return "note"
    if s.startswith("editor"): return "editor"
    if s in ("ex", "ew"): return "example"
    if s in ("pl", "html preformatted"): return "code"
    return "list" if re.fullmatch(r"b\d\+?|list.*", s) else "para"


CODE = (".yaml", ".yml", ".abnf", ".xsd", ".xml", ".yang", ".json", ".asn", ".asn1", ".txt", ".dtd", ".wsdl", ".proto")


def parts(path):
    """(name, bytes) of the Word documents of a zip in reading order, and of its code files. Old .doc files come from the `old` step."""
    docs, code = [], []
    def go(z, depth):
        for n in z.namelist():
            low = n.lower(); base = n.replace("\\", "/").rsplit("/", 1)[-1]
            if base.startswith(("~$", "._")) or "__MACOSX" in n: continue
            if low.endswith((".docx", ".docm")): docs.append((base, z.read(n)))
            elif low.endswith(".doc"):
                new = Path(path).parent / "old" / Path(path).stem / (base[:-4] + ".docx")
                if not new.exists(): raise FileNotFoundError(f"{base} is an old .doc: run the old step")
                docs.append((base, new.read_bytes()))
            elif low.endswith(CODE): code.append((base, z.read(n)))
            elif low.endswith(".zip") and depth < 3: go(zipfile.ZipFile(io.BytesIO(z.read(n))), depth + 1)
    go(zipfile.ZipFile(path), 0)
    key = lambda d: ("cover" not in d[0].lower(), [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", d[0].lower())])
    return sorted(docs, key=key), code


def old(path, soffice):
    out = Path(path).parent / "old" / Path(path).stem; bad = []
    def go(z, depth):
        for n in z.namelist():
            base = n.rsplit("/", 1)[-1]
            if n.lower().endswith(".zip") and depth < 3: go(zipfile.ZipFile(io.BytesIO(z.read(n))), depth + 1)
            if not n.lower().endswith(".doc") or base.startswith("~$") or (out / (base[:-4] + ".docx")).exists(): continue
            out.mkdir(parents=True, exist_ok=True); (out / base).write_bytes(z.read(n))
            with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:
                subprocess.run([soffice, f"-env:UserInstallation={Path(t).as_uri()}", "--headless", "--convert-to", "docx", "--outdir", str(out), str(out / base)], capture_output=True, timeout=280)
            (out / base).unlink()
            if not (out / (base[:-4] + ".docx")).exists(): bad.append(base)
    go(zipfile.ZipFile(path), 0)
    return bad


def safe(path):
    try: return convert(path)
    except Exception as e: return {"ts": Path(path).stem, "error": repr(e)}


def convert(path):
    from lxml import etree
    docs, code = parts(path)
    if not docs: raise ValueError("no Word document inside")
    clauses, stack, num = [], [], Path(path).stem
    digest = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    ts = f"{num[:2]}.{num[2:5]}" + (("-" + num.split("-")[1]) if num.count("-") > 1 else "")
    cur = None; figs = file(ts).with_name(f"{ts}-figures"); figs.mkdir(parents=True, exist_ok=True); stamp = figs / "source.sha256"
    if not stamp.exists() or stamp.read_text() != digest:         # drawings of another version must not stay
        if stamp.exists(): shutil.rmtree(figs); figs.mkdir()
        stamp.write_text(digest)
    def open_clause(level, title):
        nonlocal cur
        title = re.sub(r"^[-\u2013\u2014]\s+", "", title)            # RRC sections have a dash for number: their name is their id
        a = re.match(r"(Annex\s+[A-Z]+\d*(?=[\s:(]|$)|\d+[A-Za-z]*(?:\.\d+[A-Za-z]*)*(?=[\s:(]|$)|[A-Z]{1,2}[a-z]?\d*(?:\.\d+[A-Za-z]*)+(?=[\s:(]|$)|[A-Z]{1,2}\d*(?=\t|$))\s*(.*)", title, re.S)
        cid = re.sub(r"Annex\s+", "", a[1]) if a else re.sub(r"\s+", " ", title)
        while stack and stack[-1][0] >= level: stack.pop()
        seen = sum(c["id"].split("~")[0] == cid for c in clauses)
        cur = {"id": cid + (f"~{seen + 1}" if seen else ""), "title": re.sub(r"\s+", " ", a[2] if a else title).strip(), "level": level, "parent": stack[-1][1] if stack else None, "blocks": [], "refs": []}
        clauses.append(cur); stack.append((level, cur["id"]))
    for part, (name, data) in enumerate(docs):
        d = zipfile.ZipFile(io.BytesIO(data)); pre = f"p{part + 1}-" if len(docs) > 1 else ""
        stems = [Path(n).stem for n in d.namelist() if n.startswith("word/media/")]
        styles = {s.get(W + "styleId"): s.find(W + "name").get(W + "val") for s in etree.fromstring(d.read("word/styles.xml")).iter(W + "style") if s.find(W + "name") is not None}
        rels = {r.get("Id"): r.get("Target") for r in etree.fromstring(d.read("word/_rels/document.xml.rels"))} if "word/_rels/document.xml.rels" in d.namelist() else {}
        body = etree.fromstring(d.read("word/document.xml"), etree.XMLParser(huge_tree=True)).find(W + "body")
        if not clauses: open_clause(1, "front")
        stackless = [e for e in body.iter(W + "p", W + "tbl") if next(e.iterancestors(W + "tbl", W + "p"), None) is None]
        for e in stackless:
            if e.tag == W + "tbl":
                cur["blocks"].append({"t": "table"} | table(e)); continue
            st = e.find(f"{W}pPr/{W}pStyle"); style = styles.get(st.get(W + "val"), "") if st is not None else "Normal"
            if style.lower().startswith("toc"): continue
            v = text(e); h = re.fullmatch(r"(?i)heading (\d)", style)
            if h and v: open_clause(1 if h[1] in "89" else int(h[1]), v); continue
            plan = e.find(f"{W}pPr/{W}outlineLvl"); own = plan is not None and style == "Normal" and re.match(r"(?:\d+|[A-Z])((?:\.\d+[A-Za-z]*)+)\t\S", v)
            if own:
                near = v.split("\t")[0].rsplit(".", 1)[0] + "."
                open_clause(next((c["level"] for c in reversed(clauses) if c["id"].startswith(near) and "." not in c["id"][len(near):]), own[1].count(".") + 1), v); continue       # a heading without the style of one: only its place in the outline of the document tells it
            pics = [rels.get(x.get(R + "id") or x.get(R + "embed"), "") for x in e.iter() if isinstance(x.tag, str) and x.tag.rsplit("}", 1)[1] in ("imagedata", "blip")]
            if pics:
                keep = []
                for p in dict.fromkeys(filter(None, pics)):
                    if "word/" + p not in d.namelist() or p.endswith(".tmp"): continue
                    q = Path(p); to = figs / (pre + q.stem + (q.suffix.replace(".", "-") if stems.count(q.stem) > 1 else "") + q.suffix.lower())
                    if not to.exists() and not to.with_suffix(".png").exists(): to.write_bytes(d.read("word/" + p))
                    keep.append(to.stem + ".png")
                cur["blocks"].append({"t": "figure", "files": keep})
            if not v: continue
            if style == "H6" and re.match(r"[\dA-Z]+(\.\d+[A-Za-z]*)+\s", v): open_clause(6, v); continue
            b = cur["blocks"]
            if style == "TF" and b and b[-1]["t"] in ("figure", "table") and "caption" not in b[-1]: b[-1]["caption"] = v
            elif style == "TH" and re.match(r"Table", v): b.append({"t": "caption", "text": v})
            else:
                k = kind(style); q = {"t": k, "text": v}
                m = re.match(r"(\S{1,6})[\t ]*\t\s*(.+)", v, re.S) if k == "list" else None
                if m: q = {"t": k, "mark": m[1], "text": m[2]}
                if k == "list" and style[1:2].isdigit(): q["level"] = int(style[1])
                b.append(q)
    for c in clauses:
        b = []
        for x in c["blocks"]:
            if x["t"] == "table" and b and b[-1]["t"] == "caption": x["caption"] = "\n".join([b.pop()["text"]] + ([x["caption"]] if "caption" in x else []))
            b.append(x)
        for x in b:
            if x["t"] == "caption": x["t"] = "para"
        c["blocks"] = b
        c["refs"] = sorted({(m[2] + " " if m[2] and m[2] != ts else "") + m[1] for m in REF.finditer(json.dumps(b, ensure_ascii=False).replace("\\u00a0", " "))} - {c["id"]})
    front = " ".join(show(b) for b in clauses[0]["blocks"])
    v = re.search(r"V(\d+\.\d+\.\d+)", front); name = re.search(r"Technical Specification Group [^;]*;\s*(.*?)\s*\(?\s*Release", front, re.S)
    f = file(ts); f.parent.mkdir(parents=True, exist_ok=True)
    head = {"ts": ts, "version": v[1] if v else num.rsplit("-", 1)[1], "title": re.sub(r"[\s/|]+", " ", name[1]).strip(" ;") if name else ""}
    f.write_text(json.dumps(head | {"clauses": clauses}, ensure_ascii=False, indent=1), encoding="utf-8", newline="\n")
    files = {}                                                    # same name, other content: both are kept, as name and name~2
    for n, b in code:
        same = files.setdefault(n.lower(), []); same += [(n, b)] if b not in [x for _, x in same] else []
    to = f.with_name(f"{ts}-files"); shutil.rmtree(to, ignore_errors=True)
    for same in files.values():
        for i, (n, b) in enumerate(same, 1): to.mkdir(exist_ok=True); (to / (n if i == 1 else f"{Path(n).stem}~{i}{Path(n).suffix}")).write_bytes(b)
    k = lambda t: sum(b["t"] == t for c in clauses for b in c["blocks"])
    return head | {"file": f.relative_to(OUT).as_posix(), "clauses": len(clauses), "words": sum(map(size, clauses)), "tables": k("table"), "figures": k("figure"), "files": sum(map(len, files.values())),
                   "source": Path(path).name, "sha256": digest}


def file(ts): return OUT / ts[:2] / f"{ts}.json"


def draw(todo, soffice):
    """A few Word drawings of one folder -> PNG without the white margins. A drawing is dropped once converted: the zip still has it."""
    from PIL import Image, ImageOps
    d = todo[0].parent; left = []; me = Path(tempfile.gettempdir()) / f"spec-soffice-{os.getpid()}"
    need = [f for f in todo if not f.with_suffix(".png").exists()]
    if need:
        try: subprocess.run([soffice, f"-env:UserInstallation={me.as_uri()}", "--headless", "--convert-to", "png", "--outdir", str(d), *map(str, need)], capture_output=True, timeout=240)
        except subprocess.TimeoutExpired: pass
    for f in todo:
        png = f.with_suffix(".png")
        if not png.exists(): left.append(f"{d.name}/{f.name}"); continue
        try:
            with Image.open(png) as im: im = im.convert("RGB")
        except Exception: png.unlink(); left.append(f"{d.name}/{f.name} (unreadable)"); continue
        box = ImageOps.invert(im.convert("L")).getbbox()
        if not box: left.append(f"{d.name}/{f.name} (blank)"); f.unlink(); continue
        im.crop((max(box[0] - 10, 0), max(box[1] - 10, 0), box[2] + 10, box[3] + 10)).save(png, optimize=True); f.unlink()
    return left


def show(b):
    if b["t"] == "table":
        wide = b.get("spans") or [[1] * len(r) for r in b["rows"]]
        cell = lambda v, n: re.sub(r"\s*\n\s*", " / ", v) + (f" <{n} columns>" if n > 1 and v else "")
        return "\n".join(([f"[{b['caption']}]"] if "caption" in b else []) + ["| " + " | ".join(map(cell, r, w)) + " |" for r, w in zip(b["rows"], wide)])
    if b["t"] == "figure": return f"[FIGURE, open the image to see it: {b.get('caption', 'no caption')}] ({', '.join(b['files'])})"
    return {"list": "  " * b.get("level", 1), "editor": "", "note": ""}.get(b["t"], "") + (b["mark"] + " " if "mark" in b else "") + b["text"]


def cites(c, ids, ts):
    """What a clause cites: `9.3.1.24` in the same specification, `23.003 28.4.2`, or `23.003` alone. Tables often give a bare number under "reference"."""
    out = dict.fromkeys(c["refs"])
    for b in c["blocks"]:
        s = json.dumps(b.get("rows") or b.get("text", ""), ensure_ascii=False)
        for d in re.findall(r"\bTS\s+(\d\d\.\d{3}(?:-\d+)*)", s.replace("\\u00a0", " ")):
            if d != ts and not any(x.startswith(d + " ") for x in out): out[d] = None
        if b["t"] == "table" and re.search(r"reference|clause|defin", " ".join(x for r in b["rows"][:2] for x in r), re.I):
            for r in b["rows"][1:]:
                for x in r:
                    for w in re.findall(r"(?<![\w.])(?:[A-Z]|\d+)(?:\.\d+[a-zA-Z]*){1,7}(?![\w.])", x):
                        if w in ids and w != c["id"] and (w.count(".") > 1 or x.strip() == w): out[w] = None
    return sorted(out)


def size(c): return sum(len(show(b).split()) for b in c["blocks"])


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("cmd", choices=["build", "old", "figures", "toc", "read", "find"]); p.add_argument("a"); p.add_argument("b", nargs="?"); p.add_argument("--depth", type=int)
    o = p.parse_args()
    if o.cmd == "build":
        with ProcessPoolExecutor(6) as ex:
            rows = sorted(ex.map(safe, sorted(glob.glob(o.a + "/*.zip"))), key=lambda r: r["ts"])
        for r in rows:
            if "error" in r: print("FAILED", r["ts"], r["error"])
        rows = [r for r in rows if "error" not in r]; print(len(rows), "specifications,", sum(r["clauses"] for r in rows), "clauses,", sum(r["words"] for r in rows), "words")
        (OUT / "index.json").write_text(json.dumps(rows, ensure_ascii=False, indent=1) + "\n", encoding="utf-8", newline="\n")
        return
    if o.cmd == "old":
        zs = sorted(glob.glob(o.a + "/*.zip"))
        with ThreadPoolExecutor(4) as ex:
            for z, bad in zip(zs, ex.map(old, zs, [o.b] * len(zs))):
                if bad: print("FAILED", z, bad)
        return
    if o.cmd == "figures":
        jobs = []
        for d in sorted(OUT.glob("*/*-figures")):
            f = [f for f in sorted(d.iterdir()) if f.suffix not in (".png", ".sha256")]; jobs += [f[i:i + 60] for i in range(0, len(f), 60)]
        bad = []
        with ProcessPoolExecutor(8) as ex:
            for i, left in enumerate(ex.map(draw, jobs, [o.a] * len(jobs)), 1):
                bad += left
                if i % 50 == 0: print(i, "of", len(jobs), "batches", flush=True)
        for t in Path(tempfile.gettempdir()).glob("spec-soffice-*"): shutil.rmtree(t, ignore_errors=True)
        print(sum(map(len, jobs)) - len(bad), "converted,", len(bad), "failed", *bad, sep="\n")
        return
    cl = json.loads(file(o.a).read_text(encoding="utf-8"))["clauses"]; by = {c["id"]: c for c in cl}
    kids = {}
    for c in cl: kids.setdefault(c["parent"], []).append(c)
    def total(c): return size(c) + sum(map(total, kids.get(c["id"], [])))
    def line(c, d): return "  " * d + f"{c['id']}  {c['title']}  ({size(c)} words here, {total(c)} in all)"
    if o.cmd == "read" or (o.cmd == "toc" and o.b):
        if o.b not in by: sys.exit(f"no clause {o.b} in {o.a}")
    if o.cmd == "toc":
        def go(c, d):
            print(line(c, d))
            if d < (o.depth if o.depth is not None else 1): [go(k, d + 1) for k in kids.get(c["id"], [])]
        for c in [by[o.b]] if o.b else kids[None]: go(c, 0)
    elif o.cmd == "read":
        up, c = [], by[o.b]
        while c["parent"]: c = by[c["parent"]]; up.append(f"{c['id']} {c['title']}")
        print(f"TS {o.a}" + "".join(" > " + u for u in reversed(up)))
        def go(c, d):
            print(f"\n{'#' * (d + 1)} {c['id']}  {c['title']}\n" + "\n\n".join(map(show, c["blocks"])))
            ks = kids.get(c["id"], [])
            if d < (o.depth or 0): [go(k, d + 1) for k in ks]
            elif ks: print("\nSubclauses not shown:\n" + "\n".join(line(k, 1) for k in ks))
        go(by[o.b], 0)
        if said := cites(by[o.b], by, o.a): print("\nCites: " + ", ".join(said))
    else:
        for c in cl:
            n = len(re.findall(o.b, c["title"] + "\n" + "\n".join(map(show, c["blocks"]))))
            if n: print(f"{c['id']}  {c['title']}  ({n})")


if __name__ == "__main__": main()
