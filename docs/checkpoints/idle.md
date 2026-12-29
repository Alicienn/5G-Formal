# Package 10: `idle`, first slice: choosing a network and a cell

Protocol, written on 2026-12-29 before any rule. Results go below, once the rules are written.

- **Slice**: 38.304 clauses 4 and 5, 60 clauses and 17,200 words. Left for later: 38.304 6 to 8, and 23.122.
- **Price expected**: $13 to $20, a new vocabulary included.
- **Why this package**: 145 official tests of the phone cite 47 of its 104 clauses, more tests for its size than any other.
- **Author**: one Opus 5.6 agent, in a copy of the repository without checkpoint, conformance test or reserved specification. If the safety filter stops it, it is not launched again.
- **Order**: started ahead of the plan's order on 2026-12-29, when the owner asked for more work in parallel. The packages before it are not finished; this one touches none of their files.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 38.304 (UE procedures in idle and inactive mode), clauses 4 and 5 with all their subclauses: the states, PLMN and SNPN selection, cell selection and reselection, cell reservations. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option, and what a note says asks for nothing. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Ngap/Events.lean` and `FiveG/Gtpu/Events.lean` show how a vocabulary of events is documented; `FiveG/Nas/` holds what the NAS of the UE knows of its registration: reuse a name of a state or of an identity that exists there. Put the new files in `FiveG/NrIdle/`, and lay down there the vocabulary of events that the whole of 38.304 will share, paging included, so that later slices only add to it; document it in one file. Measured levels, offsets and times are whole numbers or fractions computed exactly, with their unit said; a formula of the text is one definition, used by every rule that needs it. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results

## Writing of the first slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 146 rules for clauses 4 and 5, in 11 subjects, all proved, no open pair. The agent opened no conformance test or reserved specification.

**$10.93: $0.18 a clause, $0.64 a thousand words**, the vocabulary of 38.304 included, for $13 to $20 expected. This is the cheapest slice by words so far.

- **A flaw of the protocol**: the author's copy held `problems/problems.json`, which has entries about conformance tests, and a listing of it showed the author the last lines of one, about PDCP. Nothing in it concerns 38.304. The copies made from now on leave out the entries of kind `test`.
- Many conditions are stated by the course of events and not computed: the author lists altitude ranges, coverage of terrestrial networks, conditions of MBS. For sidelink, HSDN, MBS and T325, a priority that the UE chose and that the course does not state gives a wrong verdict: to look at before the official tests are translated.
- IAB-MT and NCR-MT are not judged on barring.
- 16 problems of the text reported, 38.304/1 to 38.304/16, not checked by anyone else yet.
- At import: one fact, the MICO mode, had been defined in NAS on the same day, by an author working in parallel; the one of NAS is now used. No rule was changed.
- By the author's own measure, the slowest watch timed takes 2 s on 30,000 events; three subjects of 11 were not timed.

No independent reading yet: every clause stays `written`.

## Reading of the first slice

Protocol, written on 2026-12-29 before the reading: the 48 clauses that have rules, in 4 packets, by two new Opus 5.5 sessions, with one planted error in each clause. Expected at $0.08 a clause: $4 to $5.

# Second slice: system information, paging, sidelink

Protocol, written on 2026-12-29 before any rule: 38.304 6, 7 and 8, 23 clauses and 6,900 words. One Opus 5.6 agent, under the conditions of the first slice. Expected: $5 to $6. The vocabulary may only grow by new definitions, because the first slice is read at the same time: this tests whether a finished slice can keep its readings while the next one is written.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 38.304 (UE procedures in idle and inactive mode), clauses 6, 7 and 8 with all their subclauses: reception of broadcast information, paging, sidelink operation. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/NrIdle/` holds clauses 4 and 5, with the vocabulary of events that the whole of 38.304 shares, `FiveG/NrIdle/Events.lean`: reuse its types, its readings and its general rules. Extend the vocabulary only by new definitions, documented there: an independent reading of clauses 4 and 5 is under way, and it lapses for each rule that rests on a definition that changes. If you cannot avoid changing one, say which and why. Measured levels, offsets and times are whole numbers or fractions computed exactly, with their unit said; a formula of the text is one definition, used by every rule that needs it. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.
