"""Runs of words that the repository shares with the specifications. The repository is public and their text is not ours: say things in your own words.

    python tools/copied.py [--root <a copy of the repository>] [part of a path]...

A run of 16 words or more is refused in the comments and strings of the Lean files, in docs/, README.md, CLAUDE.md, tools/ and problems/. Every specification that a file cites is compared with it.
It needs the text, so it says so and passes where specs/ is empty. Run by tools/check.py."""
import argparse, functools, json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
N = 16
# first words of a run: why it may stay
FINE = {"ra rnti 1 s id 14 t id": "a formula", "timestamp tue 04 feb 2020": "a header given as an example: values, not a sentence",
        "s nssai 7b 22sst": "the same", "5 4 1 2": "numbers of clauses", "the generator polynomial x32": "a formula",
        "the forbidden tai s for the list": "the name of an information element", "no further uplink and no further downlink": "the name of a value", "indicates no further uplink": "the same",
        "list of one or more plmn s with disaster condition": "the name of a broadcast list", "the list of one or more plmn s with disaster condition": "the same",
        "indication to expect to receive the steering of roaming": "the name of a stored indication"}
CITED = re.compile(r"(?<![\d.])(\d\d\.\d{3}(?:-\d+)?)(?![\d])")
STRING = re.compile(r'"((?:[^"\\]|\\.)*)"')
words = lambda t: re.findall(r"[a-z0-9]+", t.lower())


@functools.lru_cache(maxsize=None)
def runs(ts):
    out = set()
    for p in (ROOT / "specs").glob(f"*/{ts}.json"):
        w = words(p.read_text(encoding="utf-8")); out |= {hash(tuple(w[i:i + N])) for i in range(len(w) - N + 1)}
    return out


def pieces(p, s):
    """(line, text) to compare: in Lean the strings, and the lines without them when they are prose; elsewhere the paragraphs. The quotations of a problem are left to tools/problems.py, which allows 15 words."""
    if p.suffix == ".lean":
        for k, l in enumerate(s.split("\n"), 1):
            yield from ((k, t) for t in STRING.findall(l))
            if "/-" in l or not re.search(r":=|⟨|\|", l): yield k, STRING.sub(" ", l)
            if "/-" in l: yield k, l                       # a quotation inside a comment
    elif p.suffix == ".json":
        for e in json.loads(s): yield from ((e["id"], str(v)) for v in (e["problem"], e["reading"], e["why"]))
    else: yield from ((s[:m.start()].count("\n") + 1, m[0]) for m in re.finditer(r"(?:.+\n?)+", s))


def found(root, only=()):
    files = [*(root / "FiveG").rglob("*.lean"), *(root / "docs").rglob("*.md"), *(root / "tools").glob("*.*"), root / "README.md", root / "CLAUDE.md", root / "problems/problems.json"]
    for p in sorted(p for p in files if p.is_file() and p.suffix in (".lean", ".md", ".py", ".json")):
        name = p.relative_to(root).as_posix()
        if only and not any(o in name for o in only): continue
        s = p.read_text(encoding="utf-8"); G = [g for ts in sorted(set(CITED.findall(s))) if (g := runs(ts))]; seen = set()
        for k, t in pieces(p, s) if G else ():
            w = words(t); i = 0
            while i <= len(w) - N:
                j = i
                while j <= len(w) - N and any(hash(tuple(w[j:j + N])) in g for g in G): j += 1
                if j > i:
                    run = " ".join(w[i:j + N - 1])
                    if (k, run) not in seen and not run.startswith(tuple(FINE)): seen.add((k, run)); yield name, k, j - i + N - 1, run
                i = j + 1


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); a.add_argument("--root", type=Path, default=ROOT); a.add_argument("only", nargs="*"); a = a.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    if not any((ROOT / "specs").glob("*/*.json")): print("no text of the specifications here: nothing compared"); return
    bad = list(found(a.root, a.only))
    for f, k, n, run in bad: print(f"{f}:{k}: {n} words in a row: {run[:220]}")
    print(f"{len(bad)} runs of {N} words or more"); sys.exit(bool(bad))


if __name__ == "__main__": main()
