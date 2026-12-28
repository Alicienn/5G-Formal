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
| `status/index.json` | the status of the 684 specifications, computed |
| `status/<series>/<number>.json` | the evidence behind it, once work has started on a specification |
| `dashboard/index.html` | the status page: open it in a browser, no server needed |
| `FiveG.lean` | root of the Lean library, empty for now |
| `tools/` | the programs below; the header of each gives its format and options |

## Read a specification

```
python tools/spec.py toc  29.244 7.5            titles and sizes
python tools/spec.py read 29.244 7.2.2.1        one clause; its subclauses are listed with their size
python tools/spec.py read 23.502 4.3.4 --depth 1
python tools/spec.py find 29.244 "Recovery Time Stamp"
python tools/spec.py refs 29.244 7.2.2.4.1      what it cites, and what cites it
```

## Record work

```
python tools/status.py record 29.244 7.2.2.1 version-field --lean FiveG.Pfcp.versionField --proof --sabotage --capture yes --review accepted
python tools/status.py done   29.244 7.2.2.1
python tools/status.py update && python tools/dashboard.py
```

A rule is the unit of work; it may take several sentences or a whole table row. Nobody types a status. It follows from the evidence:

| Level | Evidence |
|---|---|
| written | a Lean statement exists |
| checked | it can be respected (proof) and it can be broken (sabotage) |
| confirmed | an independent reader accepted it against the text, and a real capture shows it, or none can |

A clause has the level of its weakest rule, and falls back to `written` when its text changes.
`to sort` marks specifications without any duty word: emptied documents, pointers to another one, algorithms.

The tool stores the evidence it is given. It does not run Lean or read a capture: the programs that do so are still to be written.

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
