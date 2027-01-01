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

# Results, second part

## Reading of the first slice

Done on 2026-12-29 by two new Opus 5.5 sessions for **$5.67, $0.12 a clause** ($4 to $5 expected). Every planted error was found. Of the 48 clauses, **44 had all their rules accepted**, and 4 rules were refused, all rightly:

- `orderOfFrequencies` (5.2.4.7.2, 5.2.4.11) took the greatest NSAG priority for the highest. 24.501 9.11.3.87 says the lowest value is. The most serious error of the slice: the UE would have camped on the wrong frequency.
- `prioritiesMayBeGiven` (5.2.4.1) gave the UE an option of the network.
- `mayNarrowToMobileIab` (5.2.4.1) gave every UE an option of a UE on a vehicle with a mobile-IAB cell.
- `reservedAsIndicated` (4.5) counted the reservation of any network of the cell, not only of the registered or the selected one.

All four are repaired. Demands found missing, and what was done:

- Added: the report of the available CAG-IDs when NAS requests it (4.1, 5.1.1.2); SIB2 or SIB4 as the source of the two beam parameters (5.2.4.7.0); no mobility state without its broadcast parameters (5.2.4.3.0).
- Answered by the repairs: the order of the frequencies, and the vehicle UE.
- Not added: that an unsuitable best cell is excluded at all (5.2.4.4). `excludesUnsuitableCells` already refuses 0 seconds, which stands for no exclusion.
- Not added, because no sentence forbids it: deleting dedicated priorities at another time while camped normally, a highest or lowest priority outside the listed cases, an exclusion wider than the reason allows. To be judged again if a reader insists.

The repaired and new rules have to be read again. This waits for the end of the second slice, which extends the same vocabulary.

## Problems of the text

The reports of the first slice were checked with those of NGAP, PFCP and the services, in one Opus 5.5 session: **$5.32 for 94 entries**. For 38.304, 12 are confirmed and 4 rejected. One rejection touches our rules: for 38.304/6, a UE with only Access Identity 11 or 15 away from home counts as Access Identity 0, so the cell is barred for it, where our rules give no verdict. This rests on two notes and on 24.501 4.5.2, and is left for the slice that writes 24.501 4.5.

## Writing of the second slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 77 new rules for clauses 6, 7 and 8, all proved, no open pair. No command of the transcript names a conformance test or a reserved specification. 13 problems of the text reported, 38.304/17 to 38.304/29.

**$5.81: $0.84 a thousand words**, for $5 to $6 expected.

- **A finished slice kept its readings while the next one was written**: the author only added to the vocabulary, and two readings lapsed, those of `nasIsInformedOfChanges` and `mayChooseLrSignal`, whose rules now cover clauses of this slice too. The repairs of the first slice, made at the same time, met this work in one place only.
- Now every clause of 38.304 that asks for something has its rules. What is left before the checkpoint: 23.122, and the reading of 28 clauses: those of this slice, and those of the first one whose rules were repaired, added or widened.

## Reading of the 28 clauses

Protocol, written on 2026-12-29 before the reading: every clause of 38.304 whose rules are not all accepted, in 2 packets, by one new Opus 5.5 session, with one planted error in each clause. Expected at $0.12 a clause: $3 to $4.

Done on 2026-12-29 by one new Opus 5.5 session for **$4.71, $0.17 a clause**. Every planted error was found. **All 77 rules of the second slice were accepted, and 24 of the 28 clauses had nothing refused and nothing missing**: the repairs of the first reading hold.

Three rules of the first slice, accepted elsewhere before, were refused under other clauses:

- `reselectsWhenMet` read as if every cell that meets the criteria had to be taken. Its watch was right, its statement was not: it now says that the UE does not stay on its serving cell.
- `servedOnSuitableCell` made demands of what camping only makes possible, such as receiving paging. It is now `monitorsSuitableCell`.
- `cellQuantityFromBeams` also bound cell selection, where the text leaves the quantity to the UE.

The exclusion of an unsuitable best cell (5.2.4.4) was found missing a second time, by another reader. The answer given after the first reading was wrong: refusing 0 seconds says nothing of a UE that never decides an exclusion. `excludesUnsuitableBestCell` now asks for it.

Six clauses are left to read again: 4.1, 5.2.1, 5.2.4.4, 5.2.4.5, 5.2.4.6 and 5.2.4.7.0. The two readings of 38.304 cost $10.38, **$0.33 a thousand words**, more than the $0.23 of the plan.

# First slice of 23.122: PLMN selection

Protocol, written on 2026-12-29 before any rule: 23.122 1, 2, 3.1 and 4.1 to 4.4, about 28,000 words. One Opus 5.6 agent, under the conditions of the slices of 38.304. Expected at $0.85 a thousand words: $24. The rest of 23.122, mostly SNPN selection and location registration, makes the second slice.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 23.122 (what a phone does in idle mode, as seen by NAS), clause 1 with its subclauses (the definitions), clause 2, clause 3.1, and clauses 4.1 to 4.4 with all their subclauses: PLMN selection. SNPN selection, location registration and the rest of clause 3 are for a later slice. Demands that concern only GSM, UTRAN or CTS networks are formalized like the others. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/NrIdle/` holds 38.304, the same mode as seen by the radio, and `FiveG/Nas/` the NAS procedures of 24.501, each with its vocabulary of events in `Events.lean`: reuse their types, their facts and their readings wherever they mean the same. Put the new files in `FiveG/NetworkSelection/`, and lay down there the vocabulary of events that the whole of 23.122 will share (the lists of the phone and of its SIM, the networks found with their quality, the choice in automatic and in manual mode), so that the later slice only adds to it; document it in one file. A priority order of the text is one definition, used by every rule that needs it. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points 10 to 13 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

# Third reading of 38.304: the six repaired clauses

Done on 2026-12-29 by a new Opus 5.5 session for $2.43. Every planted error was found and every repaired rule was accepted. One rule was refused and five demands were found missing; all were right or worth a rule:

- `timerIsScaled` took TreselectionNR from the serving cell only, though it can be set for each NR frequency. The event now names the frequency.
- Added: `ranksWithAverages` (5.2.4.6), `relayDiscoversInCoverage` (4.1), `lowersOnlyIfSecondUnsuitable` and `excludesOnlyForAReason` (5.2.4.4). `measuresBeforeEndOfService` now also cites 5.2.4.7.0.

The three readings of 38.304 cost $12.81, **$0.41 a thousand words**. What the readers still find are demands that a condition implies without saying so ("may, if", "while in coverage"): `docs/writing.md` asks authors to look for them.

# Results of the first slice of 23.122

Done on 2026-12-29 for **$15.64** against $24 expected: 124 tool calls, 75 minutes, 216 new rules and 9 of 38.304 extended. No forbidden source was opened. 19 new problems of the text, 23.122/1 to 19. $0.56 a thousand words, the cheapest slice so far: its text repeats the same steps for several kinds of phone, and one order serves many rules.

# Second slice of 23.122: SNPN selection and location registration

Protocol, written on 2026-12-29 before any rule: 23.122 3.2 to 3.11, 4.5 to 4.9, 5, 6 and annexes A and B, about 31,600 words. One Opus 5.6 agent, under the conditions of the first slice. Expected: $20 to $25. Annex C, the steering of roaming (26,000 words), makes a third one.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 23.122 (what a phone does in idle mode, as seen by NAS), clauses 3.2 to 3.11, clauses 4.5 to 4.9 (location registration, pageability, SNPN selection), clauses 5 and 6, and annexes A and B, each with all its subclauses. Annex C, the steering of roaming, is for a later slice. Demands that concern only GSM, UTRAN or CTS networks are formalized like the others. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/NrIdle/` holds 38.304, the same mode as seen by the radio, and `FiveG/Nas/` the NAS procedures of 24.501, each with its vocabulary of events in `Events.lean`: reuse their types, their facts and their readings wherever they mean the same. `FiveG/NetworkSelection/` holds clauses 1, 2, 3.1 and 4.1 to 4.4, PLMN selection, with the vocabulary of events that the whole of 23.122 shares, `FiveG/NetworkSelection/Events.lean`: put the new files there, reuse its types, its readings and its orders, and extend the vocabulary only by additions, documented there. SNPN selection resembles PLMN selection closely: where the two clauses ask for the same thing, one rule over both kinds of network, with its cases sourced by clause, says more than a second rule. A priority order of the text is one definition, used by every rule that needs it. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points 10 to 14 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

Done on 2026-12-30 for **$13.51** against $20 to $25 expected: 158 calls, 60 minutes, 174 new rules, and 51 older ones extended or resting on a definition that was. No forbidden source was opened. $0.43 a thousand words, the cheapest slice so far. 15 new problems of the text, 23.122/22 to 36, not checked by anyone else yet. Clauses 3.1A to 3.1D were in no slice: they go with annex C.

# Third slice of 23.122: steering of roaming, and the forgotten clauses

Protocol, written on 2026-12-30 before any rule: 23.122 3.1A to 3.1D and annex C, about 30,900 words. One Opus 5.6 agent, under the conditions of the first slices. Expected: $13 to $20.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 23.122 (what a phone does in idle mode, as seen by NAS), clauses 3.1A to 3.1D (CSG selection, and PLMN selection triggered by ProSe, V2X and A2X communication) and annex C (steering of roaming over the control plane), each with all its subclauses. In a flow between the UE, the AMF, the UDM and the SOR-AF, each step is a demand on the one that takes it, as far as the text says shall, should or may; what a step refers to in another specification is stated as done there. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/NrIdle/` holds 38.304, the same mode as seen by the radio, and `FiveG/Nas/` the NAS procedures of 24.501, each with its vocabulary of events in `Events.lean`: reuse their types, their facts and their readings wherever they mean the same. `FiveG/NetworkSelection/` holds all the other clauses of 23.122, PLMN and SNPN selection and location registration, with the vocabulary of events that the whole of 23.122 shares, `FiveG/NetworkSelection/Events.lean`: put the new files there, reuse its types, its readings and its orders, and extend the vocabulary only by additions, documented there. Many flows of annex C repeat each other for a PLMN and an SNPN, during registration and after it: where two of them ask for the same thing, one rule over the list of cases, sourced by clause, says more than several. A priority order of the text is one definition, used by every rule that needs it. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$10.13** against $13 to $20 expected: 100 calls, 37 minutes, 121 new rules and 10 extended. No forbidden source was opened. $0.33 a thousand words, the cheapest slice so far. 24 new problems of the text, 23.122/40 to 63, not checked by anyone else yet. 23.122 now has rules for all its clauses.

# First reading of 23.122

2026-12-30, four new agents of Opus 5.5, all 85 clauses in four packets, **$11.91**. All 85 planted errors were found, so all the answers count. 887 of 899 judgements accept the rule. The 12 refusals concern 9 rules; 30 demands are said to be missing, mostly that nothing objects to what a condition excludes. The repair is given to one author.

The repair, by an agent of Opus 5.5 because the safeguards of Opus 5.6 stopped the first message: **$8.00**, 110 calls. 8 of the 9 refused rules were wrong and are corrected. The ninth, `acknowledgesAtRegistration`, stays: the text both skips the acknowledgement and asks for it, 23.122/44. Of the missing demands, about a third were already stated, or are not in the text. The clauses with a change are to be read again.

# Second reading of the repaired clauses

2026-12-30, two new readers of Opus 5.5. 13 clauses of 38.304, **$1.68**: every rule accepted, the 13 planted errors found, 6 demands missing. 23 clauses of 23.122, **$5.34**: 3 rules refused, the 23 planted errors found, 9 demands missing. Most of the missing demands are of one kind: a rule says when to act, and none objects to acting at another time.

The three refusals were right in substance and are corrected: the lift for disaster roaming holds for one list, not for all; the search over all access technologies is that of a PLMN, not of an SNPN; and the rule on limited service now cites 3.1B to 3.1D, where its exception is. The missing demands go to one author, with the priorities that a course does not state.

The 15 missing demands of the second readings, and a doubt of the author on the priorities of reselection, by an agent of Opus 5.5: **$9.53**, 137 calls. 2 rules corrected, 2 extended, 9 new, and 4 demands left out, because another clause also allows what the reader wanted forbidden. The four reselection rules now stay silent when a course of events does not say that sidelink, HSDN, MBS or T325 left the priorities alone.

# Third reading of the changed clauses

2026-12-30, two new readers of Opus 5.5. 10 clauses of 38.304, **$1.82**: every rule accepted, 5 demands missing. 16 clauses of 23.122, **$4.28**: 2 rules refused, 7 demands missing. All 26 planted errors were found.

The two refusals were right and are corrected. One fact stood for a phone that started SNPN access operation mode for an emergency call and for one that stopped it; the text tells the first to go back to a PLMN, and allows the second to go back to an SNPN. Two earlier readers had accepted it.

The demands that were missing are now stated, by the agent that also repaired the core services ([service-base.md](service-base.md)).

2026-12-30, by mistake: a packet of 38.304 clause 7 made on 2026-12-29, before the repairs, was given to one more reader ($1.37). Its answers are not recorded. It found the 11 planted errors, accepted the 87 other items, and named demands that it saw nowhere: in 7.2.1, that the reference frame of the PEI occasion is the one of the UE's own paging frame, and which symbol offset i_s selects; in 7.5.0, not to stop LP-WUS monitoring without the exit condition, and the reference frame of the LP-WUS occasion. To look at in the next repair of this package.

# The rest of 38.304 and 23.122

2027-01-01, two new readers of Opus 5.5. 38.304: 62 of 64 clauses without remark, **$4.62**. 23.122: 78 of 85, **$10.12**; four rules refused, each because it forbids or demands more than the text. The reading of 4.6 was thrown away, since the reader accepted its planted error.
