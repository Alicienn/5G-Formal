# Trial: Sonnet 5.6 as an author, on package 1

Protocol, written on 2026-12-29 before the run. Results go below the line at the end. Writing and repairing are more than half of the price of a package, so this is where a cheaper model would count.

- **Task**: write all the rules of TS 38.322 again, 64 clauses, by one Sonnet 5.6 agent.
- **What it gets**: a copy of the repository as it was before package 1, with today's tools and `CLAUDE.md`, and the vocabulary of events `FiveG/NrRlc/Events.lean`, without which the frozen tests could not judge its rules. No rule of packages 1 to 3, no translation of a test, no report, no git history; the conformance tests are taken out of its copy.
- **Judge**: the 18 frozen official tests of package 1 (SHA-256 `10d04df2…`), run once, before any repair.
- **Marks to compare with**, all before repair: Opus 5.6 on the same clauses, 84 forbidden courses caught of 91 and 17 expected courses accepted of 18, for $10.88; Opus 5.6 on package 2, 111 of 113.
- **Decision, set before**: Sonnet takes over writing if it catches at least 84 of 91, accepts at least 16 of the 17 expected courses that Opus's rules accept, and costs at most $6.50. Between 75 and 83 caught, the price of the repairs decides, and it must be measured. Below, Opus keeps writing.
- **Not equal conditions, both in favour of Sonnet**: the vocabulary is given, and `CLAUDE.md` now asks what a condition excludes, which Opus was not told for package 1. The result can rule Sonnet out better than it can prove it equal.
- **What the tests do not see**: they cite 36 of the 64 clauses. Rules that are wrong elsewhere would only show in a reading.
- If the safety filter stops the author, it is not launched again.

Prompt:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely TS 38.322 (NR RLC): the clauses that `python tools/plan.py show rlc` counts, and also every other clause from 4.2 to 7.4 that says something an RLC entity could respect or break, the formats and fields of clause 6 included. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. Choose the types, the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches must read the common vocabulary of events that is already defined and documented in `FiveG/NrRlc/Events.lean`: do not change this file. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results
