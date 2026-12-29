# Package 1: `rlc` (38.322)

Protocol, written on 2026-12-29 before any rule. Results go below the line at the end.

- **Clauses**: the 33 that `status.to_cover` finds, and the formats and fields of clause 6, which state layouts without a duty word and are missed by that count.
- **Author**: one Opus 5.6 agent for the whole package, in a copy of the repository, with the prompt below.
- **Readers**: new Opus 5.6 agents, several related clauses each, one planted error in each clause. One repair, one more reading of what changed. What is still refused stays refused.
- **Checkpoint**: as in `docs/plan.md`, with all 18 official tests. The translator gets the tests, the types and the event vocabulary, not the rules. Translations are frozen (SHA-256 here) before they are run against the rules.
- **Cost**: tokens of the agents at list price, for writing and reading, and apart for the checkpoint. Marks to compare with: $1.20 per clause in trial 1, $0.25 to $0.50 wanted.
- **Cost by phase** (asked by the owner, added before any rule): writing, first reading, repair, second reading, translation of tests, repair after the checkpoint, each priced apart, to see which could go to a cheaper model.
- **Sonnet 5.6 as a reader** (same request): the packets of trial 1 with known errors are read again by Sonnet, two readers each, same prompt. 24.560 5.12.2.3.2 is left out, because one reading of it was stopped by a safety filter: 9 clauses, 21 errors remain. Compared with Opus on the same 9 clauses: errors found, right rules refused, price. Sonnet takes over readings only if it finds as many errors to within one reading in twenty and refuses no more than one right rule in fifty.
- **Closed books**: at the end, the transcripts of author and readers are searched for 38.523, 38.508 and 38.509.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely TS 38.322 (NR RLC): the clauses that `python tools/plan.py show rlc` counts, and also every other clause from 4.2 to 7.4 that says something an RLC entity could respect or break, the formats and fields of clause 6 included. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing. Choose the types, the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches must read one common vocabulary of events (PDUs, and what happens inside an entity), defined and documented in one file, `FiveG/NrRlc/Events.lean`, that someone who never sees the rules can use to write down any course of events of an RLC entity. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---
