# 5G-Formal

Read `README.md`. Then:

- The repository contains copyrighted 3GPP text. Never make it public, and never send that text to an outside service.
- Write Lean from the specification text only. Do not copy from 5G-Lean or any earlier formalization.
- Before you write anything about a clause, run `python tools/find.py --clause <ts> <clause>`; before you define a type, `python tools/find.py <name>`. Reuse the Lean object that exists if it says what your clause says. If not, define another and document it as the README says.
- Read with `tools/spec.py`, not the raw JSON: it is far shorter. Read a whole procedure or table, and open the clauses it cites.
- Never edit `specs/`, `status/` or `dashboard/index.html` by hand: use the tools.
- A review goes to a new agent with exactly the prompt printed by `tools/review.py packet`, nothing added. Never review rules you wrote, never open `.cache/review/*.key.json`, never write the answers yourself.
- Put every rule in a subject, and settle its open pairs (`python tools/coherence.py`). Never weaken a rule only to close a pair: read the text again. If it really contradicts itself, prove the `Clash`.
- A rule contradicted by a capture is a finding: read the clause again and report it. Do not bend the rule or its `watch` to make it pass.
- Everything in the repository is in English.
- Before a commit: `python tools/verify.py --check`, `python tools/status.py check`, `python tools/dashboard.py --check`, `python tests/test_tools.py`, `python tests/test_evidence.py`, `python tests/test_find.py`.
