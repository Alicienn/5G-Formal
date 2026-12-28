# 5G-Formal

Read `README.md`. Then:

- The repository contains copyrighted 3GPP text. Never make it public, and never send that text to an outside service.
- Write Lean from the specification text only. Do not copy from 5G-Lean or any earlier formalization.
- Read with `tools/spec.py`, not the raw JSON: it is far shorter. Read a whole procedure or table, and open the clauses it cites.
- Never edit `specs/`, `status/` or `dashboard/index.html` by hand: use the tools.
- Record only evidence that exists. `--review accepted` needs a reader who did not write the rule.
- Everything in the repository is in English.
- Before a commit: `python tools/status.py check`, `python tools/dashboard.py --check`, `python tests/test_tools.py`, `lake build`.
