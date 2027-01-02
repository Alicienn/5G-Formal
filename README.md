# 5G-Formal

Formalization of the 5G specifications (3GPP Release 19, with the LTE parts needed for NSA) in Lean 4, written from the text.
It starts from nothing: no Lean file comes from an earlier project.

**The text of the specifications is not here.** Its copyright belongs to the 3GPP partners, and git ignores it. The [last section](#rebuild-everything-from-the-3gpp-site) says how to rebuild it on your computer from the 3GPP site.
Without it you can read and build the library and check the statuses; reading a clause, searching and reviewing need it.

## Contents

| Path | What it is |
|---|---|
| `specs/index.json` | the 684 specifications: title, version, counts, source file |
| `specs/outline.json` | the clauses of each specification without a word of their text: number, parent, fingerprint, whether they ask for something |
| `specs/<series>/<number>.json` | rebuilt, not in git: one specification as a tree of clauses |
| `specs/<series>/<number>-files/` | rebuilt, not in git: code shipped with it, YAML, ABNF, XSD |
| `specs/<series>/<number>-figures/` | rebuilt, not in git: its figures as PNG |
| `specs/sources.json` | address, size and SHA-256 of every original |
| `FiveG/` | the Lean library |
| `captures/` | real traffic, the rules are held against it |
| `problems/problems.json` | the problems found in the text of the specifications |
| `status/index.json` | the status of the 684 specifications, computed |
| `status/evidence.json` | what the programs found about each rule |
| `status/objects.json` | the catalogue of Lean objects |
| `status/coherence.json` | which rules hold together, by subject |
| `status/scope.json` | the areas kept for later, and why |
| `status/reviews/` | what the independent readers answered |
| `plan/packages.json` | the order of work; `docs/plan.md` explains it and the checkpoints |
| `checkpoints/` | official tests translated into events; `status/checkpoints/` says what the rules answered |
| `dashboard/index.html` | the status page: open it in a browser, no server needed |
| `tools/` | the programs below; the header of each gives its format and options |

## Read a specification

```
python tools/spec.py toc  29.244 7.5            titles and sizes
python tools/spec.py read 29.244 7.2.2.1        one clause; its subclauses are listed with their size
python tools/spec.py read 23.502 4.3.4 --depth 1
python tools/spec.py find 29.244 "Recovery Time Stamp"
```

## Find anything

```
python tools/find.py --clause 38.413 9.3.1.24     what is around a clause: what it cites, what cites it, Lean objects, ASN.1 and YAML formats, terms, abbreviations
python tools/find.py S-NSSAI                      one thing: its Lean object, where it is defined, how much it is used and where
python tools/find.py S-NSSAI --show               + its full ASN.1 and YAML definitions
python tools/find.py S-NSSAI --in 23.502          the clauses of one specification that mention it
python tools/find.py --objects slice              the catalogue of Lean objects
```

Any spelling works: `S-NSSAI`, `Snssai`, or the words of the abbreviation. Defined and used are answered separately, because some names are used in thousands of clauses.
The index (150 MB) is built in `.cache/` on first use, in about half a minute, and again when `specs/` changes.
Links are made by name. A thing that a clause describes without naming it is not found, and one name can cover two things: read the definition.

## Lean objects

An object is any type or function the rules are written with. There is no list to maintain: `tools/verify.py` reads them from the compiled library into `status/objects.json`.
Put each type in the file of its subject, and document it so that others find it:

```lean
/-- A network slice, as the core network names it.
From: 23.003 28.4.2, 29.571 5.4.4.2
Also: S-NSSAI, slice -/
```

- `From` is where 3GPP defines it, or `From: none, <reason>`. A type without it is refused.
- Two types with a common name, or two objects with the same content, are refused, unless one says `Differs: <object>, <reason>`. The same thing may well need two types: ASN.1, JSON and NAS do not write a slice the same way.
- When a new type looks like an existing one, the program names it without refusing.
- What a thing means and how a message carries it are two objects. A type that is always well formed, such as `Fin 256`, cannot carry a rule about format: the situation that breaks the rule could not be written. For such a rule, define what is on the wire, before any check, and a function from it to the meaning.
- Reuse is not an obligation. If the object that exists does not say what your clause says, write another one and state the difference.
- Changing an object makes the reviews of all the rules that rest on it lapse. `find.py` says how many. Prefer adding: a case added to a list of names lapses only the rules that use it.

## Formalize a clause

1. `python tools/find.py --clause <ts> <clause>`: what already exists.
2. Write rules in a file under `FiveG/`. A rule is a `FiveG.Rule` ([FiveG/Rule.lean](FiveG/Rule.lean)): the clauses it comes from, whether the text obliges (`must`, for shall), recommends (`should`) or allows (`may`), who is concerned, when it applies, what it demands, one situation that respects it and one that breaks it, both proved. It may take several sentences or a whole table row. `tests/fixtures/Trial.lean` is an example.
3. If traffic can show it, add `<rule>.watch`, which finds its situations in a capture. If nothing ever can, say why in `unobservable`. `python tools/build.py [module]` builds while sharing the memory of the computer with the other copies; `python tools/opposites.py <part of a path>` lists the rules that may demand the opposite of what they say.
4. `python tools/verify.py` (`--dry` to try without writing) builds, checks the axioms, holds the rules against `captures/`, and writes `status/evidence.json`.
5. `python tools/review.py packet 29.244 7.2.2.1` prints a prompt. Give it, word for word, to a new agent that did not write the rules. Then `python tools/review.py submit <id> --reader <name>`.
6. `python tools/status.py update && python tools/dashboard.py`

A clause with nothing to formalize: `python tools/review.py packet <ts> <clause> --out "<reason>"`. A reader must agree.

## Rules that hold together

Each rule is proved alone. Two correct-looking rules can still contradict each other: "always answer" and "ignore what is malformed".

- **Scenario.** Group the rules that a system must respect together in a `FiveG.Subject`. It needs one course of events where every rule is at work and none is broken: written in Lean, or found by the program in a real capture.
- **Pairs.** Two rules about the same type, with an actor in common, are held against every situation known: the two of each rule, and those of the captures. When the good example of one breaks the other, the pair is open.
- An open pair has four ways out: correct the example; add the exception to `applies` and cite its clause; prove that the two never meet (`FiveG.Apart`); prove that they contradict each other (`FiveG.Clash`), which is then shown on the page as a finding. `FiveG.Agree` gives a situation that the program did not find.

| Level of a subject | What it takes |
|---|---|
| unchecked | nothing shows its rules together |
| scenario | one course of events with all of them at work |
| no conflict | + every pair settled |
| conflict | two of its rules proved contradictory |

`python tools/coherence.py` shows all this, with the rules that take no part: those in no subject, without a watch, or never compared because no actor is common. If two names mean the same node, write both in `actors`.

What it does not see: a conflict between rules about different types (only a scenario brings them together), between three rules, or in a situation nobody wrote. Only a complete model proved to respect every rule excludes them. That is for later, on the main procedures.

What a node does without any packet, such as a timer that expires or a value stored, is an event too: `FiveG.Event.inside`, or a line of a capture with `inside` as protocol, the node as source and what happens as destination.

For Lean to decide a rule by itself, use `Bool` functions, numbers and lists of simple values in `applies` and `demands`, or add `deriving DecidableEq` to your types.

## What a status means

No command sets one: it is computed from what the programs found.

| Level | What it takes |
|---|---|
| written | the rule is in the library |
| checked | Lean proves that it can be respected and that it can be broken, on its three standard axioms only |
| confirmed | a reader accepted this exact text for this exact clause, and a real capture shows it with no contradiction (only an obligation can be contradicted), or the reader agrees that none can |

The reader gets a copy of one rule with an error planted in it. If they accept it, their whole review is thrown away.
A clause has the level of its weakest rule, once the reader finds no demand left out; before that it is only `written`.
When the clause, a rule or anything the rule rests on changes, the review lapses. Comments may change freely.
`later` marks the areas that wait: conformance tests and radio performance (`status/scope.json`). They are not in the totals.
`to sort` marks specifications without any duty word: emptied documents, pointers to another one, algorithms.

GitHub builds the library again on every push, and fails if `status/evidence.json`, the catalogue, the index or the page says anything else than what it finds. It has no text: it trusts `specs/outline.json`, which `status.py check` compares with the text wherever the text is. Run it locally before every commit.
When this passes on `main`, the page is put on <https://alicienn.github.io/5G-Formal/>. **Anyone can open it.** It holds titles, counts, statuses and names of rules, no specification text.

What this does not guarantee:
- The reader is a model or a person, and can be wrong. The planted error shows that they read, not that they are right.
- Nothing proves that the reader is not the author, or that a review file was not edited by hand. Git history shows who changed what.
- A capture shows what one piece of software does. It can contradict a rule; it cannot prove that the rule says what 3GPP meant.

## Problems in the text

`problems/problems.json` lists the places where a specification, or a conformance test, contradicts itself, can be read in two ways, says nothing or cites wrongly. The page shows it with filters. Authors add to it, and so do the readers: what a reader says of the text goes in as `reported` when its answers are taken, whatever they say of the rules. Someone else then confirms or rejects each entry.

```
python tools/problems.py list 38.322     a short list to read
python tools/problems.py check           the form, the clauses, the rules and the words quoted
```

`confirmed` means that one other agent read the clauses and agrees. It is not the opinion of 3GPP, and a later version may have settled the point.

## Captures

`captures/*.tsv`, separated by tabs: packet number, microseconds since the first packet, protocol, source, destination, payload in hexadecimal, and the deciphered payload or `-`. `manifest.json` gives the software, the date, the SHA-256, and `ours`: the senders that are our own scripts, whose packets are never judged.
The two files there are PFCP traffic of Open5GS 2.7.5. They are the only thing taken from earlier work: observations, not formalization.

## Rebuild everything from the 3GPP site

Needs Python 3.11 or later, `pip install -r requirements.txt`, LibreOffice, and about 3 GB. Around 20 minutes, most of it for the figures.

```
python tools/fetch.py specs/sources.json .cache/zip
python tools/spec.py old .cache/zip <path of soffice>
python tools/spec.py build .cache/zip
python tools/spec.py figures <path of soffice>
python tools/check_spec.py .cache/zip
python tools/check_figures.py
```

## Known limits

- `check_spec.py` finds every paragraph of the Word files in the trees, about 6.5 million, except one equation of TS 26.445. It does not check that a table keeps its meaning.
- Equations are flattened to plain text, or are images.
- Some headings have no style in the original. They are found by their place in the outline of the document; about 350, most of them in test specifications, have not even that, and their clause is inside the one before.
- One figure of TS 22.104 is damaged in the original. Twelve are blank once converted.
- Clauses to cover are found by duty words (shall, should, must), by code, and by tables that say which fields are mandatory. A clause that states a rule otherwise is missed until someone adds it.
