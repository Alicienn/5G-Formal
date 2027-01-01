# 5G-Formal

Read `README.md`. Then:

- This repository is public and the 3GPP text is copyrighted. The text stays in `specs/<series>/`, which git ignores: never commit it, never send it to an outside service, and quote at most a sentence in a comment.
- Write Lean from the specification text only. Do not copy from 5G-Lean or any earlier formalization.
- Before you write anything about a clause, run `python tools/find.py --clause <ts> <clause>`; before you define a type, `python tools/find.py <name>`. Reuse the Lean object that exists if it says what your clause says. If not, define another and document it as the README says.
- When a clause ties an action to a condition, ask also what it excludes. If the text leaves no other occasion for the action, write the rule that objects when it is done without one. If another reason stays possible, write no such rule.
- A rule cites every clause whose demand it states, or part of it: a reader is shown only the rules that cite the clause.
- Before you write Lean, read `docs/writing.md`.
- Read with `tools/spec.py`, not the raw JSON: it is far shorter. Read a whole procedure or table, and open the clauses it cites.
- Never edit `specs/`, `status/` or `dashboard/index.html` by hand: use the tools.
- A review goes to a new agent with exactly the prompt printed by `tools/review.py packet`, nothing added. Never review rules you wrote, never open `.cache/keys/`, never write the answers yourself.
- Put every rule in a subject, and settle its open pairs (`python tools/coherence.py`). Never weaken a rule only to close a pair: read the text again. If it really contradicts itself, prove the `Clash`.
- A rule contradicted by a capture is a finding: read the clause again and report it. Do not bend the rule or its `watch` to make it pass.
- A place where the text contradicts itself, can be read in two ways, says nothing or cites wrongly goes in `problems/problems.json` (`python tools/problems.py --help`), as `reported`. Someone else confirms or rejects it. A finding that is only in a report or a comment is lost.
- Work follows `plan/packages.json`, in order (`python tools/plan.py show`); `docs/plan.md` says how a package ends. A clause of a later package may be written early when a rule needs it.
- Never open a conformance test or a specification `reserved` in the plan while writing or reviewing rules: they check the rules afterwards. Only the agent who translates tests at a checkpoint reads them.
- Everything in the repository is in English.
- Before a commit: `python tools/check.py` runs every check, except the slow test of the tools when no tool has changed since `origin/main`; GitHub runs that one for each pull request. Commit only if it exits with 0.
