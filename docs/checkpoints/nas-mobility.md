# Package 3: `nas-mobility` (24.501 mobility), first slice: de-registration

Protocol, written on 2026-12-29 before any rule. Results go below the line at the end.

The package has 624 clauses and 419,000 words: 670 words a clause, where packages 1 and 2 had about 135. Nobody knows yet whether the price follows the clauses or the words, and the two answers differ by a factor of three to five over the whole plan. One slice is written first, to measure it.

- **Slice**: 24.501 5.5.2 (de-registration, 13 clauses, 16,700 words) and the four messages that it exchanges, 8.2.12 to 8.2.15 (5 clauses, 600 words).
- **Marks set before**, for the writing alone, from package 2 ($17.92): about $2.50 if the price follows the clauses ($0.14 each), about $18 if it follows the words ($1.06 a thousand).
- **Author**: one Opus 5.6 agent, as for package 2, so that only the kind of text changes. Its copy has the rules of packages 1 and 2 and no conformance test, translation or report. A trial of Sonnet as an author runs apart (`sonnet-author.md`).
- **Vocabulary**: the slice defines the events of NAS mobility that the rest of the package will use and extend. This start is paid once, so the slice costs a little more than the clauses that follow.
- **Readers**: Opus 5.5, the choice of the owner since Opus 5.6 is stopped by its safety filter. Checkpoint with the official tests: at the end of the package.
- If the safety filter stops the author, it is not launched again.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clause 5.5.2 with all its subclauses (de-registration) and clauses 8.2.12 to 8.2.15 with their subclauses (its messages). The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. Choose the types, the grouping and the files yourself; `FiveG/NrPdcp/` is an example of the form. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches must read one common vocabulary of events (messages, and what happens inside the UE or the network), defined and documented in one file, `FiveG/Nas/Events.lean`, that someone who never sees the rules can use to write down any course of events, and that the other procedures of 24.501 can extend later without a change to what exists. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results
