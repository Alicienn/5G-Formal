"""Is anything lost? Compares the trees with the raw Word text, by a reading that shares only the list of files with spec.py.
    python tools/check_spec.py <folder of 3GPP zips>
Prints the specifications with a lost paragraph or an odd structure, then the totals."""
import glob, io, json, re, sys, zipfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from spec import OUT, parts
flat = lambda s: re.sub(r"[\W_]+", "", s).lower()


def check(z):
    n = Path(z).stem; ts = f"{n[:2]}.{n[2:5]}" + ("-" + n.split("-")[1] if n.count("-") > 1 else "")
    doc = json.loads((OUT / ts[:2] / f"{ts}.json").read_text(encoding="utf-8")); pieces, whole = set(), []
    for c in doc["clauses"]:
        t = [("Annex " if re.fullmatch(r"[A-Z]+\d*", c["id"].split("~")[0]) else "") + c["id"].split("~")[0] + c["title"]]
        for b in c["blocks"]: t += [b.get("mark", "") + b.get("text", ""), b.get("caption", "")] + [v for r in b.get("rows", []) for v in r]
        for x in t: pieces.update(map(flat, x.split("\n"))); whole.append(x)
    whole = flat("".join(whole)); lost, total, seen = [], 0, set()
    for name, data in parts(z)[0]:
        xml = zipfile.ZipFile(io.BytesIO(data)).read("word/document.xml").decode("utf-8")
        toc = "|".join(re.findall(r'<w:style [^>]*w:styleId="([^"]+)"[^>]*>\s*<w:name w:val="(?:toc|TOC) \d"', zipfile.ZipFile(io.BytesIO(data)).read("word/styles.xml").decode("utf-8"))) or "TOC\\d"
        xml = re.sub(r"<mc:Fallback>.*?</mc:Fallback>|<w:del [^>]*>.*?</w:del>|<w:moveFrom [^>]*>.*?</w:moveFrom>", "", xml, flags=re.S)
        for p in xml.split("</w:p>"):
            if re.search(rf'<w:pStyle w:val="(?:{toc})"', p): continue
            t = flat(re.sub(r"&(amp|lt|gt|quot|apos);", " ", "".join(re.findall(r"<(?:w|m):t(?: [^>]*)?>([^<]*)<", p))))
            if not t: continue
            total += 1
            if t in seen or t in pieces or t in whole: seen.add(t)
            else: lost.append(t[:80])
    numbered = sum(bool(re.match(r"\d|[A-Z]{0,2}[a-z]?\d*(\.|$)", c["id"].split("~")[0])) for c in doc["clauses"])
    odd = []
    if numbered < 5: odd.append(f"only {numbered} numbered clauses")
    rep = [c["id"] for c in doc["clauses"] if "~" in c["id"]]
    if len(rep) > 5: odd.append(f"{len(rep)} repeated ids {rep[:4]}")
    big = max(doc["clauses"], key=lambda c: len(c["blocks"]))
    if len(doc["clauses"]) - numbered > 12: odd.append(f"{len(doc['clauses']) - numbered} clauses without a number {[c['id'][:40] for c in doc['clauses'] if not re.match(r'[0-9]|[A-Z]([.]|$)', c['id'])][2:6]}")
    if not doc["title"]: odd.append("no title")
    return ts, total, lost, odd, len(big["blocks"])


if __name__ == "__main__":
    with ProcessPoolExecutor(5) as ex: res = list(ex.map(check, sorted(glob.glob(sys.argv[1] + "/*.zip")), chunksize=4))
    for ts, total, lost, odd, big in res:
        if lost or odd: print(ts, f"lost {len(lost)}/{total}", lost[:2], *odd, sep=" | ")
    print(len(res), "specifications,", sum(r[1] for r in res), "paragraphs,", sum(len(r[2]) for r in res), "lost")
