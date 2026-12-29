"""The problems found in the text of the specifications: problems/problems.json, one entry each.

    python tools/problems.py check [FILE]     the form, the clauses, the rules and, when the text is here, the words quoted
    python tools/problems.py list [TS]        a short list to read

id        <ts>/<number>, never reused
kind      contradiction   two places cannot both be respected, or say different things of the same matter
          reference       a wrong clause, table, document, name or number
          gap             a case that can happen and for which nothing is said
          ambiguity       the words allow two readings that lead to different behaviour
          wording         a slip that misleads nobody: typing, grammar, a definition that nothing uses
          test            a conformance test that departs from the specification that it checks, or cannot be run as written
clauses   "<ts> <clause>", the first one is where the problem is
problem   what is wrong, in our words
quotes    [clause, a few words of it], to find the place: 15 words at most, letter for letter
reading   what our rules do about it; empty if no rule depends on it
rules     the Lean rules concerned
found_by  who reported it first
check     confirmed       someone other than the one who found it read the clauses and agrees
          reported        nobody else has looked yet
          rejected        someone else looked and disagrees: `why` says it. Kept so that it is not reported again
why       the reason of the check, in a sentence
"""
import argparse, json, re, sys
from collections import Counter
import status
from status import ROOT, STATUS, load

FILE = ROOT / "problems/problems.json"
KINDS = ["contradiction", "reference", "gap", "ambiguity", "wording", "test"]
CHECKS = ["confirmed", "reported", "rejected"]
KEYS = ["id", "kind", "clauses", "problem", "quotes", "reading", "rules", "found_by", "check", "why"]
plain = lambda s: " ".join(re.sub(r"[\u00a0\s]+", " ", s.translate({0x2018: "'", 0x2019: "'", 0x201c: '"', 0x201d: '"', 0x2011: "-", 0x2013: "-", 0x2014: "-"})).split()).lower()


def strings(x): return [x] if isinstance(x, str) else [s for v in (x.values() if isinstance(x, dict) else x if isinstance(x, list) else []) for s in strings(v)]


def wrong(rows, rules):
    """What is wrong in a list of entries, one line each."""
    seen = set(); text = status.has_text()
    for e in rows:
        i = e.get("id", "?")
        if list(e) != KEYS: yield f"{i}: the keys must be {', '.join(KEYS)}, in this order"; continue
        if i in seen: yield f"{i}: there twice"
        seen.add(i)
        if not re.fullmatch(r"[\d.-]+/\d+", i) or not e["clauses"] or i.split("/")[0] != e["clauses"][0].split()[0]: yield f"{i}: the id is <ts of the first clause>/<number>"
        if e["kind"] not in KINDS: yield f"{i}: unknown kind {e['kind']}"
        if e["check"] not in CHECKS: yield f"{i}: unknown check {e['check']}"
        if not e["problem"] or not e["found_by"] or (e["check"] != "reported" and not e["why"]): yield f"{i}: problem, found_by, and why once it is checked, cannot be empty"
        for c in e["clauses"] + [q[0] for q in e["quotes"]]:
            if len(c.split()) != 2 or c.split()[1] not in status.tree(c.split()[0]): yield f"{i}: {c} is not a clause"
        for r in e["rules"]:
            if r not in rules: yield f"{i}: {r} is not a rule"
        for c, q in e["quotes"]:
            if len(q.split()) > 15: yield f"{i}: a quote of {len(q.split())} words, 15 at most"
            k = status.tree(c.split()[0]).get(c.split()[-1])
            if text and k and k["blocks"] and plain(q) not in plain(" ".join([k["title"], *strings(k["blocks"])])): yield f"{i}: not in {c}: {q}"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument("do", choices=["check", "list"]); p.add_argument("what", nargs="?")
    o = p.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    if o.do == "check":
        rows = load(__import__("pathlib").Path(o.what) if o.what else FILE); bad = list(wrong(rows, load(STATUS / "evidence.json", {}))); print(*bad, sep="\n") if bad else print(f"ok, {len(rows)} problems: " + ", ".join(f"{n} {k}" for k, n in Counter(e['check'] for e in rows).items())); sys.exit(bool(bad))
    for e in load(FILE):
        if not o.what or any(c.startswith(o.what + " ") for c in e["clauses"]): print(f"{e['id']:12} {e['kind']:13} {e['check']:9} {', '.join(e['clauses'])}: {e['problem']}")


if __name__ == "__main__": main()
