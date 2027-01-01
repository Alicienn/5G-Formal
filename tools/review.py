"""Independent reading of the rules of some clauses against their text.

    python tools/review.py packet <ts> <clause>...                write what the reader gets, and print the prompt to give, word for word
    python tools/review.py packet <ts> <clause> --out REASON      the same for a clause with nothing to formalize
    python tools/review.py submit <packet id> --reader NAME       take the answers and update status/reviews/<ts>.json

Several clauses in one packet cost far less than one packet each: starting a reader is most of the price. Take clauses that belong together.
The reader sees each clause with its rules, and all they rest on, without comments. In each clause, one item is a copy of a rule with an error planted in it.
Lean has shown that the error changes the verdict on one of its two examples.
If the reader accepts it, the whole reading of that clause is thrown away: only the failure is recorded, and another reader must do the work.
The reader must not be who wrote the rules. The program cannot see that: give the packet to a new agent, with nothing else.
--out asks the reader to agree that a clause has nothing to formalize.
The reader may also report problems of the text itself. They change nothing in the reading, not even one thrown away: each goes to problems/problems.json as `reported`, for someone else to check.
"""
import argparse, datetime, functools, json, random, re, secrets, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import problems, spec, status, verify

DIR, KEYS = verify.ROOT / ".cache/review", verify.ROOT / ".cache/keys"  # apart: a reader who lists the folder of its packet must not come across the answers
SUBTLE = [(r"(?<![\w.⟨\"])\d+(?![\w.\"])", lambda t: str(int(t) + 1)), (r"(?<= )<(?= )", lambda t: "≤"), (r"(?<= )≤(?= )", lambda t: "<"), 
          (r"∧", lambda t: "∨"), (r"∨", lambda t: "∧"), (r"∀", lambda t: "∃"), (r"(?<= )→(?= )", lambda t: "∧"), (r"\btrue\b", lambda t: "false"), (r"\bfalse\b", lambda t: "true")]
COARSE = [(r"(?<= )=(?= )", lambda t: "≠"), (r"(?<= )≠(?= )", lambda t: "=")]

ASK = """You check a formalization against its source. Read this whole file. You may also run, from the repository, `python tools/spec.py read <spec> <clause>` for any clause of any specification: read the ones that the text or an item relies on, rather than judge a value from memory. Open nothing else. Some specifications say which of two places wins when they differ, as the ASN.1 over the tables of messages in several protocols (their clause 9.1). The winning place then decides: before you refuse a value, a bound, a presence or a criticality because a table differs, look it up there (the output is long: filter it by the name of the element), and do not list as missing what that place overrules.

Each item below is one rule in Lean: `strength` says whether the text obliges (`must`, for shall), recommends (`should`) or allows (`may`), `actors` who is concerned, `applies` when it speaks, `demands` what it then asks for, recommends or allows. The two example situations that every rule needs are proved by Lean and left out here. Items are independent: two of them can be versions of the same rule. Some may be wrong.

The file goes clause by clause. For each item, decide whether the clause above it really says this: same strength, same actors, same condition, same demand, same values, no stronger and no weaker. `watch` must find in a capture the situations that `applies` describes.
Then compare each clause with all the items you accept, whatever clause they are under, and list every demand of the clause that none of them states. A clause that says when to do something may exclude, by this, doing it at another time or to something else: for each action that it ties to a condition, look for an item that objects when the action is done without it. If the text excludes this and no item objects, list it. Examples, and notes in the running text, ask for nothing; a note inside a table that says shall, should or may does ask, like the table itself.

Write your answers as JSON in `{answers}`:
{{"items": {{"1": {{"match": true or false, "observable": true or false, "why": "one sentence"}}, ...}}, "missing": {{"<clause>": ["one sentence for each demand left out"], ...}}}}
`items` has the number of every item, `missing` every clause of this file, with an empty list when nothing is left out.
`observable` is false only if no captured traffic could ever show the rule at work.

Last, and only from what you read anyway: if the text itself is at fault, add to the same JSON {text_ask}
This says nothing of the items, and changes none of your answers on them. Report what you can show in the text, not a doubt of yours about an item; most clauses have nothing of the kind, and then leave `problems` out."""
TEXT_ASK = """`"problems": [{"kind": "...", "clauses": ["<spec> <clause>", ...], "problem": "one or two sentences, in your own words", "quote": "at most 15 words, letter for letter, from the first of these clauses"}, ...]`. `kind` is `contradiction` (two places cannot both be respected), `reference` (a wrong clause, table, name or number), `gap` (a case that can happen and for which nothing is said), `ambiguity` (two readings that lead to different behaviour) or `wording` (a slip that misleads nobody)."""
ASK_OUT = """You check a decision about a specification. Read this whole file. You may also run, from the repository, `python tools/spec.py read <spec> <clause>` for any clause of any specification: read the ones that the text or an item relies on, rather than judge a value from memory. Open nothing else.

Someone says there is nothing to formalize in the clause below, because: {why}

Agree only if the clause itself asks for nothing that a system could respect or break. Write as JSON in `{answers}`: {{"out": true or false, "why": "one sentence"}}"""


FIELD = r"(?m)^(?=\s+(?:sources|strength|actors|applies|demands|respected|broken|respected_ok|broken_ok|unobservable)\b)|^(?=\S)"


def visible(own):
    """The rule without its two proved situations: Lean checks them, and they would give the planted error away."""
    return "".join(p for p in re.split(FIELD, own) if not re.match(r"\s+(respected|broken)", p)).strip()


def errors(own):
    """The same rule with one error in what it demands: a list of versions for each degree, from the most discreet to the coarsest.
    When it applies is changed only as a last resort: the same demand in another situation can still be true, and a reader who is right would be thrown away."""
    parts = re.split(FIELD, own)
    for swaps, field in ((SUBTLE, "demands"), (COARSE, "demands"), ([], "demands"), (SUBTLE, "applies"), (COARSE, "applies")):
        found = []
        for i, p in enumerate(parts):
            if not re.match(rf"\s+{field}\b", p) or ":=" not in p and "|" not in p: continue
            at = p.index(":=") + 2 if ":=" in p else 0
            new = [p[:at + m.start()] + f(m[0]) + p[at + m.end():] for r, f in swaps for m in re.finditer(r, p[at:])]
            if not swaps and at: new = [p[:at] + " ¬ (" + p[at:].strip() + ")\n"]
            found += ["".join(parts[:i] + [n] + parts[i + 1:]) for n in new]
        yield found


def plant(own, rng=random):
    """One of the most discreet errors that the rule allows."""
    if found := next((f for f in errors(own) if f), None): return rng.choice(found)
    raise verify.Fail("no error can be planted: state `demands` in the rule itself")


@functools.lru_cache(None)
def sources():
    """The text of each file of the library, without comments or empty lines. Read once: `bites` looks for a rule in it at every try."""
    return ["\n".join(l.rstrip() for l in verify.strip(p.read_text(encoding="utf-8")).split("\n") if l.strip()) for p in verify.library(verify.ROOT)]


def bites(own, bad):
    """Does the error change what the rule says? Lean must refuse one of the two proved examples, and nothing else in the file.
    Without this, a swap that means the same, such as `∃` for `∀` over a single value, would throw away a reader who is right."""
    a, b = next((x, y) for x, y in zip(own.split("\n\n"), bad.split("\n\n")) if x != y)
    for src in sources():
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


def trap(owns, tries=12, name=""):
    """One rule of the clause with an error that changes its meaning, as discreet as possible: a coarser one is tried only when no finer one changes anything."""
    for degree in zip(*(list(errors(o)) for o in owns)):
        some = [(o, b) for o, found in zip(owns, degree) for b in found]; random.shuffle(some)
        for own, bad in some[:tries]:
            if bites(own, bad): return visible(bad)
    raise verify.Fail(f"{name}: no error that changes a rule was found: give its examples values that a wrong rule would refuse")


def shown(ts, cid):
    c = status.tree(ts)[cid]; files = [f"specs/{ts[:2]}/{ts}-figures/{f}" for b in c["blocks"] if b["t"] == "figure" for f in b["files"]]
    return f"# TS {ts}, clause {cid}: {c['title']}\n\n" + "\n\n".join(map(spec.show, c["blocks"])) + ("\n\nFigures of the clause, to be opened: " + ", ".join(files) if files else "")


def here(own, ts, c):
    """The rule as it is read under this clause: of the clauses that it cites, only this one, and how many others. A general rule cites two hundred, and the list would come again under each of them."""
    m = re.search(r"sources := \[([^\]]*)\]", own); n = m[1].count("⟨") if m else 0
    return own if n < 2 else f'{own[:m.start()]}sources := [⟨"{ts}", "{c}"⟩ and {n - 1} more]{own[m.end():]}'


def packet(ts, cids, why=None, ev=None):
    if not status.has_text(): raise verify.Fail("a reader needs the text of the specifications: see `Rebuild everything` in README.md")
    cids = [cids] if isinstance(cids, str) else list(dict.fromkeys(cids)); t = status.tree(ts)
    if lost := [c for c in cids if c not in t]: raise verify.Fail(f"no clause {', '.join(lost)} in {ts}")
    ev = verify.evidence(clauses=status.tree, judged=False) if ev is None else ev; by = status.rules_of(ev).get(ts, {}); pid = secrets.token_hex(4)
    if why and len(cids) > 1: raise verify.Fail("--out takes one clause at a time")
    for c in cids:
        if bool(why) == bool(by.get(c)): raise verify.Fail(f"{c} has rules: --out does not apply" if why else f"no rule cites {c}")
    key = {"ts": ts, "clauses": {c: status.digest(t[c]) for c in cids}, "out": why, "items": {}}
    body = [(ASK_OUT if why else ASK).format(answers=(DIR / f"{pid}.answers.json").as_posix(), why=why, text_ask=TEXT_ASK)]
    if why: body.append(shown(ts, cids[0]))
    else:
        rules = {r: e for c in cids for r, e in by[c].items()}; shared = verify.dossier(verify.ROOT, {tuple(x) for e in rules.values() for x in e["base"]})
        body += ["# What a rule is\n\n```lean\n" + "\n".join(l for l in verify.strip((verify.ROOT / "FiveG/Rule.lean").read_text(encoding="utf-8")).split("\n") if l.strip()) + "\n```", f"# Definitions the items use\n\n```lean\n{shared}\n```"]
        with ThreadPoolExecutor(4) as ex: traps = list(ex.map(lambda c: trap([e["own"] for e in by[c].values()], name=c), cids))
        for c, bad in zip(cids, traps):
            items = [(r, visible(e["own"]), e["digest"]) for r, e in by[c].items()] + [(None, bad, None)]; random.shuffle(items); body.append(shown(ts, c))
            for r, own, d in items: n = str(len(key["items"]) + 1); key["items"][n] = [r, d, c]; body.append(f"## Item {n}, for clause {c}\n\n```lean\n{here(own, ts, c)}\n```")
    DIR.mkdir(parents=True, exist_ok=True); KEYS.mkdir(parents=True, exist_ok=True); (DIR / f"{pid}.md").write_text("\n\n".join(body) + "\n", encoding="utf-8", newline="\n"); status.save(KEYS / f"{pid}.json", key)
    return pid


def report(found, ts, reader):
    """Adds to the list what a reader says of the text. An entry that is badly formed, or quotes words of one that is there already, is left out: the reading must not fail for it. One line for each."""
    rows = status.load(problems.FILE, []); said = []; known = {(c, problems.plain(q)) for e in rows for c, q in e["quotes"]}
    for x in found if isinstance(found, list) else [found]:
        try:
            first, quote = x["clauses"][0], x["quote"]; of = first.split()[0]
            n = 1 + max((int(e["id"].split("/")[1]) for e in rows if e["id"].split("/")[0] == of), default=0)
            e = {"id": f"{of}/{n}", "kind": x["kind"], "clauses": x["clauses"], "problem": x["problem"], "quotes": [[first, quote]], "reading": "", "rules": [], "found_by": f"reader of {ts}, {reader}", "check": "reported", "why": ""}
            if x["kind"] == "test" or len(quote.split()) < 3: raise ValueError("no quote of three words or more, or a kind that is not for the text of a specification")
            if same := next((q for c, q in known if c == first and (problems.plain(quote) in q or q in problems.plain(quote))), None): said.append(f"problem left out, already there: {first}, {same}"); continue
            if bad := list(problems.wrong([e], {})): raise ValueError("; ".join(bad))
        except Exception as err: said.append(f"problem left out, badly formed ({err}): {json.dumps(x, ensure_ascii=False)}"); continue
        near = [o["id"] for o in rows if o["clauses"][0] == first]; rows.append(e); known.add((first, problems.plain(quote))); said.append(f"problem {e['id']} added: {e['problem']}" + (f" Look whether it is one of {', '.join(near)}." if near else ""))
    if any(" added: " in l for l in said): status.save(problems.FILE, rows)
    return said


def submit(pid, reader, today=None):
    """One line for each clause. The clauses whose planted error was accepted are thrown away, the others are kept."""
    k, file = status.load(KEYS / f"{pid}.json"), DIR / f"{pid}.answers.json"
    if k.get("used"): raise verify.Fail("these answers were already taken")
    a = status.load(file); f = status.STATUS / f"reviews/{k['ts']}.json"; d = status.load(f, {}); said = []; bad = []
    blank = lambda c: {"text": k["clauses"][c], "reader": reader, "date": today or datetime.date.today().isoformat(), "rules": {}, "missing": [], "out": None, "failed": d.get(c, {}).get("failed", 0)}
    if k["out"]:
        if not isinstance(a.get("out"), bool): raise verify.Fail("the answers must say out: true or false")
        c = next(iter(k["clauses"])); d[c] = {**blank(c), "out": k["out"] if a["out"] else None, "missing": [] if a["out"] else [a.get("why", "")]}; said.append("agreed" if a["out"] else "refused")
    else:
        it, missing = a.get("items", {}), a.get("missing")
        if set(it) != set(k["items"]) or not isinstance(missing, dict) or set(missing) != set(k["clauses"]) or not all(isinstance(m, list) for m in missing.values()) \
           or not all(isinstance(x.get("match"), bool) and isinstance(x.get("observable"), bool) and x.get("why") for x in it.values()):
            raise verify.Fail("incomplete answers: every item needs match, observable and why, and `missing` needs a list for each clause")
        for c in k["clauses"]:
            mine = {n: (r, dg) for n, (r, dg, x) in k["items"].items() if x == c}; new = blank(c); planted = next(n for n, (r, _) in mine.items() if r is None)
            if it[planted]["match"]:
                old = d.get(c) or {**new, "text": "", "reader": ""}; d[c] = {**old, "failed": new["failed"] + 1}; bad.append(f"{c}: the reader accepted the planted error (item {planted}), reading thrown away, ask another reader"); continue
            new["rules"] = {r: {"digest": dg, "match": it[n]["match"], "observable": it[n]["observable"], "why": it[n]["why"]} for n, (r, dg) in sorted(mine.items(), key=lambda x: str(x[1][0])) if r}
            new["missing"] = missing[c]; d[c] = new; said.append(f"{c}: {sum(x['match'] for x in new['rules'].values())} of {len(new['rules'])} rules accepted, {len(missing[c])} demands missing")
    status.save(f, d); status.save(KEYS / f"{pid}.json", {**k, "used": True}); file.replace(KEYS / file.name)      # a later reader must not find what this one said: one once did, and its reading was thrown away
    said += report(a["problems"], k["ts"], reader) if a.get("problems") else []
    if bad: raise verify.Fail("\n".join(bad + said))
    return "\n".join(said)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); s = p.add_subparsers(dest="cmd", required=True)
    q = s.add_parser("packet"); q.add_argument("ts"); q.add_argument("clause", nargs="+"); q.add_argument("--out"); q = s.add_parser("submit"); q.add_argument("id"); q.add_argument("--reader", required=True)
    o = p.parse_args(); sys.stdout.reconfigure(encoding="utf-8")
    try:
        if o.cmd == "packet": pid = packet(o.ts, o.clause, o.out); print(f"packet {pid}. Prompt for the reader:\n\nRead {(DIR / pid).as_posix()}.md and do what it asks.")
        else: print(submit(o.id, o.reader) + "\nNow: python tools/status.py update && python tools/dashboard.py")
    except verify.Fail as e: sys.exit(f"REFUSED: {e}")


if __name__ == "__main__": main()
