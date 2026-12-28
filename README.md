# 5G-Formal

Formalization of the 5G specifications (3GPP Release 19, with the LTE parts needed for NSA) in Lean 4, written from the text.
It starts from nothing: no Lean file comes from an earlier project.

**Keep this repository private.** `specs/` contains the full text of 684 specifications, whose copyright belongs to the 3GPP partners.

## Contents

| Path | What it is |
|---|---|
| `specs/index.json` | the 684 specifications: title, version, counts, source file |
| `specs/<series>/<number>.json` | one specification as a tree of clauses |
| `specs/<series>/<number>-files/` | code shipped with it: YAML, ABNF, XSD |
| `specs/<series>/<number>-figures/` | its figures as PNG; not in git, see below |
| `specs/sources.json` | address, size and SHA-256 of every original |
| `FiveG/` | the Lean library; only the definition of a rule for now |
| `captures/` | real traffic, the rules are held against it |
| `status/index.json` | the status of the 684 specifications, computed |
| `status/evidence.json` | what the programs found about each rule |
| `status/reviews/` | what the independent readers answered |
| `dashboard/index.html` | the status page: open it in a browser, no server needed |
| `tools/` | the programs below; the header of each gives its format and options |

## Read a specification

```
python tools/spec.py toc  29.244 7.5            titles and sizes
python tools/spec.py read 29.244 7.2.2.1        one clause; its subclauses are listed with their size
python tools/spec.py read 23.502 4.3.4 --depth 1
python tools/spec.py find 29.244 "Recovery Time Stamp"
python tools/spec.py refs 29.244 7.2.2.4.1      what it cites, and what cites it
```

## Formalize a clause

1. Write rules in a file under `FiveG/`. A rule is a `FiveG.Rule` ([FiveG/Rule.lean](FiveG/Rule.lean)): the clauses it comes from, when it applies, what it demands, one situation that respects it and one that breaks it, both proved. It may take several sentences or a whole table row. `tests/fixtures/Trial.lean` is an example.
2. If traffic can show it, add `<rule>.watch`, which finds its situations in a capture. If nothing ever can, say why in `unobservable`.
3. `python tools/verify.py` builds, checks the axioms, holds the rules against `captures/`, and writes `status/evidence.json`.
4. `python tools/review.py packet 29.244 7.2.2.1` prints a prompt. Give it, word for word, to a new agent that did not write the rules. Then `python tools/review.py submit <id> --reader <name>`.
5. `python tools/status.py update && python tools/dashboard.py`

A clause with nothing to formalize: `python tools/review.py packet <ts> <clause> --out "<reason>"`. A reader must agree.

## What a status means

No command sets one: it is computed from what the programs found.

| Level | What it takes |
|---|---|
| written | the rule is in the library |
| checked | Lean proves that it can be respected and that it can be broken, on its three standard axioms only |
| confirmed | a reader accepted this exact text for this exact clause, and a real capture shows it with no contradiction, or the reader agrees that none can |

The reader gets a copy of one rule with an error planted in it. If they accept it, their whole review is thrown away.
A clause has the level of its weakest rule, once the reader finds no demand left out; before that it is only `written`.
When the clause, a rule or anything the rule rests on changes, the review lapses. Comments may change freely.
`to sort` marks specifications without any duty word: emptied documents, pointers to another one, algorithms.

GitHub builds the library again on every push, and fails if `status/evidence.json`, the index or the page says anything else than what it finds.

What this does not guarantee:
- The reader is a model or a person, and can be wrong. The planted error shows that they read, not that they are right.
- Nothing proves that the reader is not the author, or that a review file was not edited by hand. Git history shows who changed what.
- A capture shows what one piece of software does. It can contradict a rule; it cannot prove that the rule says what 3GPP meant.

## Captures

`captures/*.tsv`: packet number, protocol, source, destination, payload in hexadecimal, separated by tabs. `manifest.json` gives the software, the date, the SHA-256, and `ours`: the senders that are our own scripts, whose packets are never judged.
The two files there are PFCP traffic of Open5GS 2.7.5. They are the only thing taken from earlier work: observations, not formalization.

## Figures

```
gh release download specs-r19 --pattern "figures.zip" --dir .cache
python -m zipfile -e .cache/figures.zip specs
```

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
- One figure of TS 22.104 is damaged in the original. Twelve are blank once converted.
- Clauses to cover are found by duty words (shall, should, must) and by code. A clause that states a rule without them is missed until someone adds it.
