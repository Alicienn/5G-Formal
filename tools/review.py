"""Independent reading of the rules of one clause against its text.

    python tools/review.py packet <ts> <clause> [--out REASON]    write what the reader gets, and print the prompt to give, word for word
    python tools/review.py submit <packet id> --reader NAME       take the answers and update status/reviews/<ts>.json

The reader sees the clause, the rules, and all they rest on, without comments. One item is a copy of a rule with an error planted in it.
Lean has shown that the error changes the verdict on one of its two examples.
A reader who accepts it is refused: nothing is recorded but the failure, and another reader must do the work.
The reader must not be who wrote the rules. The program cannot see that: give the packet to a new agent, with nothing else.
--out asks the reader to agree that a clause has nothing to formalize.
"""
import argparse, datetime, json, random, re, secrets, subprocess, sys, tempfile
from pathlib import Path
import spec, status, verify

DIR, KEYS = verify.ROOT / ".cache/review", verify.ROOT / ".cache/keys"  # apart: a reader who lists the folder of its packet must not come across the answers
SUBTLE = [(r"(?<![\w.⟨\"])\d+(?![\w.\"])", lambda t: str(int(t) + 1)), (r"(?<= )<(?= )", lambda t: "≤"), (r"(?<= )≤(?= )", lambda t: "<"), 
          (r"∧", lambda t: "∨"), (r"∨", lambda t: "∧"), (r"∀", lambda t: "∃"), (r"(?<= )→(?= )", lambda t: "∧"), (r"\btrue\b", lambda t: "false"), (r"\bfalse\b", lambda t: "true")]
COARSE = [(r"(?<= )=(?= )", lambda t: "≠"), (r"(?<= )≠(?= )", lambda t: "=")]

ASK = """You check a formalization against its source. Read this whole file. You may also run, from the repository, `python tools/spec.py read <spec> <clause>` for any clause of any specification: read the ones that the text or an item relies on, rather than judge a value from memory. Open nothing else.

Each item below is one rule in Lean: `strength` says whether the text obliges (`must`, for shall), recommends (`should`) or allows (`may`), `actors` who is concerned, `applies` when it speaks, `demands` what it then asks for, recommends or allows. The two example situations that every rule needs are proved by Lean and left out here. Items are independent: two of them can be versions of the same rule. Some may be wrong.

For each item, decide whether the clause really says this: same strength, same actors, same condition, same demand, same values, no stronger and no weaker. `watch` must find in a capture the situations that `applies` describes.
Then compare the clause with all the items you accept, and list every demand of the clause that none of them states. Notes and examples ask for nothing.

Write your answers as JSON in `{answers}`:
{{"items": {{"A": {{"match": true or false, "observable": true or false, "why": "one sentence"}}, ...}}, "missing": ["one sentence for each demand left out"]}}
`observable` is false only if no captured traffic could ever show the rule at work."""
ASK_OUT = """You check a decision about a specification. Read this whole file. You may also run, from the repository, `python tools/spec.py read <spec> <clause>` for any clause of any specification: read the ones that the text or an item relies on, rather than judge a value from memory. Open nothing else.

Someone says there is nothing to formalize in the clause below, because: {why}

Agree only if the clause itself asks for nothing that a system could respect or break. Write as JSON in `{answers}`: {{"out": true or false, "why": "one sentence"}}"""


FIELD = r"(?m)^(?=\s+(?:sources|strength|actors|applies|demands|respected|broken|respected_ok|broken_ok|unobservable)\b)|^(?=\S)"


def visible(own):
    """The rule without its two proved situations: Lean checks them, and they would give the planted error away."""
    return "".join(p for p in re.split(FIELD, own) if not re.match(r"\s+(respected|broken)", p)).strip()


def plant(own, rng=random):
    """The same rule with one error, a discreet one if possible, in what it demands or else in when it applies."""
    parts = re.split(FIELD, own)
    for swaps, field in ((SUBTLE, "demands"), (SUBTLE, "applies"), (COARSE, "demands"), (COARSE, "applies"), ([], "demands")):
        for i, p in enumerate(parts):
            if not re.match(rf"\s+{field}\b", p) or ":=" not in p and "|" not in p: continue
            at = p.index(":=") + 2 if ":=" in p else 0
            spots = [(m, f) for r, f in swaps for m in re.finditer(r, p[at:])]
            if spots: m, f = rng.choice(spots); new = p[:at + m.start()] + f(m[0]) + p[at + m.end():]
            elif not swaps and at: new = p[:at] + " ¬ (" + p[at:].strip() + ")\n"
            else: continue
            return "".join(parts[:i] + [new] + parts[i + 1:])
    raise verify.Fail("no error can be planted: state `demands` in the rule itself")


def bites(own, bad):
    """Does the error change what the rule says? Lean must refuse one of the two proved examples, and nothing else in the file.
    Without this, a swap that means the same, such as `∃` for `∀` over a single value, would throw away a reader who is right."""
    a, b = next((x, y) for x, y in zip(own.split("\n\n"), bad.split("\n\n")) if x != y)
    for p in verify.library(verify.ROOT):
        src = "\n".join(l.rstrip() for l in verify.strip(p.read_text(encoding="utf-8")).split("\n") if l.strip())
        if a not in src: continue
        first = src[:src.index(a)].count("\n") + 1; proofs = set(); inside = False
        for i, l in enumerate(b.split("\n")):
            if re.match(r"\S|\s+(sources|strength|actors|applies|demands|respected|broken|respected_ok|broken_ok|unobservable)\b", l): inside = bool(re.match(r"\s+(respected_ok|broken_ok)\b", l))
            if inside: proofs.add(first + i)
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:
            f = Path(t) / "Planted.lean"; f.write_text(src.replace(a, b, 1) + "\n", encoding="utf-8")
            out = subprocess.run(["lake", "env", "lean", str(f)], cwd=verify.ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
        errors = [int(n) for n in re.findall(r"Planted\.lean:(\d+):\d+: error", out.stdout + out.stderr)]
        return bool(errors) and errors[0] in proofs
    raise verify.Fail("the planted rule is in no file of the library")


def trap(owns, tries=30):
    """One rule of the clause with an error that changes its meaning."""
    seen = set()
    for _ in range(tries):
        own = random.choice(owns); bad = plant(own)
        if bad not in seen and bites(own, bad): return visible(bad)
        seen.add(bad)
    raise verify.Fail("no error that changes a rule was found: give its examples values that a wrong rule would refuse")


def packet(ts, cid, why=None, ev=None):
    t = status.tree(ts)
    if cid not in t: raise verify.Fail(f"no clause {cid} in {ts}")
    c = t[cid]; ev = verify.evidence(clauses=status.tree) if ev is None else ev; rules = status.rules_of(ev).get(ts, {}).get(cid, {})
    if bool(why) == bool(rules): raise verify.Fail("this clause has rules: --out does not apply" if rules else "no rule cites this clause")
    pid = secrets.token_hex(4); answers = (DIR / f"{pid}.answers.json").as_posix(); key = {"ts": ts, "clause": cid, "text": status.digest(c), "out": why, "items": {}}
    body = [(ASK_OUT if why else ASK).format(ts=ts, answers=answers, why=why), f"# TS {ts}, clause {cid}: {c['title']}\n\n" + "\n\n".join(map(spec.show, c["blocks"]))]
    if figures := [f"specs/{ts[:2]}/{ts}-figures/{f}" for b in c["blocks"] if b["t"] == "figure" for f in b["files"]]: body.append("Figures of the clause, to be opened: " + ", ".join(figures))
    if rules:
        items = [(r, visible(e["own"]), e["digest"]) for r, e in rules.items()]; items.append((None, trap([e["own"] for e in rules.values()]), None)); random.shuffle(items)
        shared = verify.dossier(verify.ROOT, {tuple(x) for e in rules.values() for x in e["base"]})
        body += ["# What a rule is\n\n```lean\n" + "\n".join(l for l in verify.strip((verify.ROOT / "FiveG/Rule.lean").read_text(encoding="utf-8")).split("\n") if l.strip()) + "\n```", f"# Definitions the items use\n\n```lean\n{shared}\n```"]
        for i, (r, own, d) in enumerate(items):
            n = chr(65 + i) if i < 26 else f"A{i}"; key["items"][n] = [r, d]; body.append(f"# Item {n}\n\n```lean\n{own}\n```")
    DIR.mkdir(parents=True, exist_ok=True); KEYS.mkdir(parents=True, exist_ok=True); (DIR / f"{pid}.md").write_text("\n\n".join(body) + "\n", encoding="utf-8", newline="\n"); status.save(KEYS / f"{pid}.json", key)
    return pid


def submit(pid, reader, today=None):
    k, a = status.load(KEYS / f"{pid}.json"), status.load(DIR / f"{pid}.answers.json"); f = status.STATUS / f"reviews/{k['ts']}.json"; d = status.load(f, {})
    if k.get("used"): raise verify.Fail("these answers were already taken")
    fails = d.get(k["clause"], {}).get("failed", 0); new = {"text": k["text"], "reader": reader, "date": today or datetime.date.today().isoformat(), "rules": {}, "missing": [], "out": None, "failed": fails}
    if k["out"]:
        if not isinstance(a.get("out"), bool): raise verify.Fail("the answers must say out: true or false")
        new["out"] = k["out"] if a["out"] else None; new["missing"] = [] if a["out"] else [a.get("why", "")]; result = "agreed" if a["out"] else "refused"
    else:
        it = a.get("items", {})
        if set(it) != set(k["items"]) or not isinstance(a.get("missing"), list) or not all(isinstance(x.get("match"), bool) and isinstance(x.get("observable"), bool) and x.get("why") for x in it.values()): raise verify.Fail("incomplete answers: every item needs match, observable and why, and `missing` must be a list")
        trap = next(n for n, (r, _) in k["items"].items() if r is None)
        if it[trap]["match"]:
            old = d.get(k["clause"]) or {**new, "text": "", "reader": ""}; d[k["clause"]] = {**old, "failed": fails + 1}; status.save(f, d); status.save(KEYS / f"{pid}.json", {**k, "used": True})
            raise verify.Fail(f"the reader accepted the planted error (item {trap}): review thrown away, ask another reader")
        new["rules"] = {r: {"digest": dg, "match": it[n]["match"], "observable": it[n]["observable"], "why": it[n]["why"]} for n, (r, dg) in sorted(k["items"].items(), key=lambda x: str(x[1][0])) if r}
        new["missing"] = a["missing"]; ok = sum(x["match"] for x in new["rules"].values()); result = f"{ok} of {len(new['rules'])} rules accepted, {len(a['missing'])} demands missing"
    d[k["clause"]] = new; status.save(f, d); status.save(KEYS / f"{pid}.json", {**k, "used": True})
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); s = p.add_subparsers(dest="cmd", required=True)
    q = s.add_parser("packet"); q.add_argument("ts"); q.add_argument("clause"); q.add_argument("--out"); q = s.add_parser("submit"); q.add_argument("id"); q.add_argument("--reader", required=True)
    o = p.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    try:
        if o.cmd == "packet": pid = packet(o.ts, o.clause, o.out); print(f"packet {pid}. Prompt for the reader:\n\nRead {(DIR / pid).as_posix()}.md and do what it asks.")
        else: print(submit(o.id, o.reader) + ". Now: python tools/status.py update && python tools/dashboard.py")
    except verify.Fail as e: sys.exit(f"REFUSED: {e}")


if __name__ == "__main__": main()
