# Package 6: `ngap`, first slice: PDU sessions and transport of NAS

Protocol, written on 2026-12-29 before any rule. Results go below the line at the end.

- **Slice**: TS 38.413 clauses 8.2 (PDU session management) and 8.6 (transport of NAS messages), and their messages, 9.2.1 and 9.2.5. The information elements of 9.3 come after.
- **Checks**: no official protocol test exists; captures where NGAP is present.
- **Author**: one Opus 5.6 agent, in a copy of the repository without conformance test, reserved specification, translation or report. The owner decided on 2026-12-29 that Opus writes everything (`sonnet-author.md`).
- **Changed in the prompt since package 2**: cases that ask for the same thing are stated once, to write and read less; the vocabulary says what an event does to a state that exists already, which the trial of Sonnet showed to be missing.
- **Readers**: Opus 5.5, several related clauses each, one planted error in each clause.
- **Price**: of the writing, by clause and by thousand words. Package 2: $0.14 and $1.06.
- If the safety filter stops an agent, it is not launched again.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 38.413 (NGAP), clause 8.2 with all its subclauses (PDU session management), clause 8.6 with all its subclauses (transport of NAS messages), and the clauses of their messages, 9.2.1 and 9.2.5 with their subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. Choose the types, the grouping and the files yourself; `FiveG/NrPdcp/` is an example of the form. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches must read one common vocabulary of events (messages, and what happens inside a node), defined and documented in one file, `FiveG/Ngap/Events.lean`, that someone who never sees the rules can use to write down any course of events, and that the other procedures of 38.413 can extend later without a change to what exists. It says what each event does to a state that exists already, such as a second configuration. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results
