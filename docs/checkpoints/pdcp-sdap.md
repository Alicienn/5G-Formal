# Package 2: `pdcp-sdap` (38.323, 37.324)

Protocol, written on 2026-12-29 before any rule. Results go below the line at the end. Same as [package 1](rlc.md), with the changes that it led to.

- **Clauses**: those that `python tools/plan.py show pdcp-sdap` counts, and the formats, parameters, variables, constants and timers without a duty word.
- **Author**: one Opus 5.6 agent, in a copy of the repository without the checkpoint of package 1, with the prompt below.
- **Readers**: new Opus 5.6 agents, several related clauses each, one planted error in each clause, with the question on what a condition excludes.
- **Repair**: a new author, with the list of defects. Each demand reported missing gets an answer: a new rule, a clause added to a rule, or the reason why the text does not ask it. Then one more reading of what changed. What is still refused stays refused.
- **Safety filter**: a reader stopped by it is not launched again, and its packet is not reworded, cut differently, or given to another model. Its clauses stay `written`.
- **Checkpoint**: all 28 official tests, translated by an agent that sees no rule, frozen before the run, and the 18 of package 1 again.
- **Question put to the tests**: of the clauses accepted by a reader and cited by a test, how many hide an error? Package 1: 2 of 12, before the new question. The threshold stays 10 %.
- **Cost**: by phase, as for package 1. $0.54 a clause to compare with.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely TS 38.323 (NR PDCP) and TS 37.324 (SDAP): the clauses that `python tools/plan.py show pdcp-sdap` counts, and also every other clause from 4.2 on, normative annexes included, that says something an entity could respect or break, the formats, parameters, variables, constants and timers included. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. Choose the types, the grouping and the files yourself; `FiveG/NrRlc/`, the layer below, is an example of the form and may be reused. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches of a protocol must read one common vocabulary of events (PDUs, and what happens inside an entity), defined and documented in one file, `FiveG/NrPdcp/Events.lean` and `FiveG/Sdap/Events.lean`, that someone who never sees the rules can use to write down any course of events. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results

## Writing

Done on 2026-12-29 by one agent: 341 rules for 38.323 and 58 for 37.324, in 23 subjects, all proved, no open pair. $17.92, $0.14 a counted clause (package 1: $10.88, $0.17).

The author says that every rule is at work in at least one of its scenarios, and that it found no demand missing. This is its own reading: it does not count.

Not expressed, by its own account: at most half of the SN space in flight and the minimizing of SN gaps (38.323 5.2.1, notes), the choices left to the UE, the content of a DEFLATE stream and of the UDC dictionary (5.14).
