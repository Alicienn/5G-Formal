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

## Writing

Done on 2026-12-29 by one agent, not stopped by the safety filter: 116 rules (99 must, 4 should, 13 may) for 8.2, 8.6, 9.2.1 and 9.2.5, in 4 subjects, all proved, no open pair.

**$11.19: $0.39 a clause, $0.76 a thousand words** (14,800 words), the start of the vocabulary included. The first slice of NAS cost $0.74 a thousand words.

By the author's own account, which does not count as a reading:

- the message tables agree with all 159 rows of the tables of 9.2.1 and 9.2.5;
- **no capture of the repository carries NGAP**, so no real traffic has met these rules, and a trace would first have to be converted;
- whether a cause is the appropriate one cannot be judged from the message: the writer of a course says which causes fit;
- names of information elements in 8.2.3.2 that match no table are accepted under the closest name, and the choices are in the comments;
- an information element that the table of a message does not list is not objected to.

No independent reading yet: every clause stays `written`.

# Second slice: UE context management

Protocol, written on 2026-12-29 before any rule: 38.413 8.3 and its messages, 9.2.2, 48 clauses and 13,800 words. One Opus 5.6 agent, under the conditions of the first slice. Expected at its price: $10.50. New in the prompt, from the reading of 2026-12-29 (`user-plane.md`): check a rule over several cases case by case, keep an option an option, ask for nothing from a note.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 38.413 (NGAP), clause 8.3 with all its subclauses (UE context management) and the clauses of its messages, 9.2.2 with its subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option, and what a note says asks for nothing. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Ngap/` holds PDU session management and the transport of NAS messages, with the vocabulary of events that all of NGAP shares, `FiveG/Ngap/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

## Writing of the second slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 31 new rules, and older ones extended to the 48 clauses; three new subjects, all proved, no open pair. The transcript opens no conformance test.

**$12.19: $0.25 a clause, $0.88 a thousand words**, for $10.50 expected. The first slice cost $0.76 a thousand words: extending rules that exist gives fewer rules, not cheaper words, as in NAS.

- The vocabulary grew: 147 fingerprints changed, and the sample of 7 clauses read on the same day lapses, as announced.
- 20 problems of the text reported, in `problems/problems.json`, not checked by anyone else yet.
- Not expressed: what an MDT Configuration for E-UTRA holds, an opaque string here; the condition "beyond 10.24 seconds" of 8.3.13.
- By the author's own measure, the slowest watch takes 1.7 s on 24,400 events.

No independent reading of this slice yet.

**Problems of the text**: an Opus 5.5 session that had not written the rules checked the 20 reports for **$1.72**: 9 confirmed, 11 rejected, and one more found, not checked by anyone else. The rejections were then held against our rules:

- 38.413/20: 8.3.1.2 asks that the Security Key be stored without a condition, also when it is then ignored. `storesUeIes` does not ask for it in that case: **to repair**, once the third slice, which works on the same files, is in.
- The other rejected reports ask for no change to a rule.

# Third slice: UE mobility management

Protocol, written on 2026-12-29 before any rule: 38.413 8.4 and its messages, 9.2.3, 63 clauses and 17,300 words. One Opus 5.6 agent, under the conditions of the first slice; its copy of the repository holds the list of known problems of the text. Expected at the price of the second slice: $15.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 38.413 (NGAP), clause 8.4 with all its subclauses (UE mobility management) and the clauses of its messages, 9.2.3 with its subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option, and what a note says asks for nothing. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Ngap/` holds PDU session management, UE context management and the transport of NAS messages, with the vocabulary of events that all of NGAP shares, `FiveG/Ngap/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

## Writing of the third slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 70 rules cite the clauses, of which 25 are new and 45 are older rules extended to them; three new subjects, all proved, no open pair. No command of the transcript names a conformance test or a reserved specification.

**$16.52: $0.26 a clause, $0.95 a thousand words**, for $15 expected.

- 27 problems of the text reported, 38.413/37 to 38.413/63, not checked by anyone else yet.
- No capture shows a handover. The author's scenarios exercise the tables of `Mobility.lean`, but not every case of `Handling.lean`, which the author only compared with the text by reading: a point for the independent reading.
- One older proof that two rules never meet became false, because HANDOVER REQUEST has both of the elements concerned. It is replaced by an example where both are respected.
- At import: `storesUeIes` now asks that the Security Key be stored also when it is then ignored, as noted above from the verdict on 38.413/20.

No independent reading of this slice yet.

# Fourth slice: every other procedure

Protocol, written on 2026-12-29 before any rule: 38.413 8.5 and 8.7 to 8.19 with their messages, 9.2.4 and 9.2.6 to 9.2.17, about 22,000 words. One Opus 5.6 agent, under the conditions of the third slice. Expected at $0.85 a thousand words: $19. New in the prompt: a note under a table that says shall, should or may is stated as a rule. After it, 9.3 and 10 are left, and then NGAP can be read whole.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 38.413 (NGAP), clause 8.5 and clauses 8.7 to 8.19 with all their subclauses (paging, interface management, and every procedure after them) and the clauses of their messages, 9.2.4 and 9.2.6 to 9.2.17 with their subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Ngap/` holds PDU session management, UE context management, UE mobility and the transport of NAS messages, with the vocabulary of events that all of NGAP shares, `FiveG/Ngap/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

**Problems of the third slice**: checked by an Opus 5.5 session on 2026-12-29: 19 confirmed, 9 rejected. No rejection asks for a change of a rule.

Done on 2026-12-29 for **$24.72** against $19 expected: 121 calls, 107 minutes. Paging, interface management and all the other procedures of clause 8 are written, with their messages, 9.2.18 included. No forbidden source was opened. 16 new problems of the text, 38.413/64 to 79. Of NGAP, only the definitions of the elements (9.3) and clause 10 are left; the independent reading waits for them, since they still change the vocabulary.

# Fifth slice: the elements of the radio network layer, and errors

Protocol, written on 2026-12-29 while the agent worked, before any result (its prompt was fixed at its start): 38.413 9.3.1 and 10, about 32,000 words. One Opus 5.6 agent, under the conditions of the fourth slice. Expected: $25 to $30.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 38.413 (NGAP), clause 9.3.1 with all its subclauses (the definitions of the elements of the radio network layer: ranges, lengths, conditions of presence, the meaning of each value, and what the semantics descriptions and the notes ask for) and clause 10 with all its subclauses (unknown, unforeseen and erroneous protocol data). Clauses 9.3.2 to 9.3.6 are for a later slice. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each: most elements are tables of the same form, so one rule over one table of data, with its cases sourced by clause, says more than a rule for each element. `FiveG/Ngap/` holds every procedure of clause 8 and every message of 9.2, with the vocabulary of events that all of NGAP shares, `FiveG/Ngap/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points 10 to 14 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

Done on 2026-12-29 for **$18.68** against $25 to $30 expected: 106 calls, 86 minutes, 34 new rules, and 12 older ones extended. No forbidden source was opened. The clauses are mostly tables, and the rules read them as data: `ElementTables.lean` says what each element holds, `ElementMeanings.lean` what its values stand for, so that few rules cover many clauses. A reader has to compare the lines of these tables with the text, not only the rules.

- 19 new problems of the text, 38.413/81 to 99, not checked by anyone else yet.
- Not expressed: how a quantity is rounded to its unit, and the value of reserved bits, on which the text is silent. The errors of clause 10 are declared by the node, since they depend on the version that it knows.
- Seventeen sentences of the table of meanings were reworded at import, because they kept 16 words or more of the text in a row. The program that looks for this had not read new files until now; run on all the rules, it finds short pieces of 16 to 25 words, and no passage.
- Of NGAP, 9.3.2 to 9.3.6 are left.

Done on 2026-12-30 by a session of Opus 5.5, because the safeguards of Opus 5.6 stopped the first message: **$14.47**, 149 calls. The 147 elements are read by the rules that exist, over their tables; 5 rules are new. No forbidden source was opened. 6 new problems of the text, 38.413/100 to 105, not checked by anyone else yet. 38.413 now has rules for all its elements.

# What the plan had missed

2026-12-30, an agent of Opus 5.5, because the safeguards of Opus 5.6 stopped the first message: **$24.79**, 326 calls, for the clauses that no slice had taken: 38.413 4.1, 6, 8.20, 9.0, 9.1 and 9.2.19, and 29.500 5.3 to 5.5 and 6.14. `tools/plan.py left` finds them: the clauses with a demand that no rule cites. It did not see the clauses that hold only a table, so 9.2.19, the messages of A-IoT, came as a second request; it sees them now. 9 new problems of the text, 38.413/106 to 110 and 29.500/63 to 66, not checked by anyone else yet. Of 38.413, only the ASN.1 of 9.4 and what goes with it are left.

# First reading of the procedures

2026-12-30, three new readers of Opus 5.5, clauses 4, 6, 8 and 10, 235 clauses: **$12.35** ($3.19, $4.11 and $5.05). Every rule is accepted and the 235 planted errors were found. 17 demands are said to be missing, most of them of one kind: nothing objects to an element sent without its condition. They go to one author. Clause 9, the messages and their elements, is still to be read.

The author who took the 17 demands, an agent of Opus 5.5: **$7.69**, 106 calls. Six change the rules: NG SETUP REQUEST is answered, an element on ranging is used, a node goes on without a function that it lacks, a report is due when Dual Connectivity becomes active, and one new rule keeps an element out of a response. The other eleven change nothing: a rule objected already, or the text states a condition without excluding the rest.

# Reading of the messages and their elements

2026-12-30, seven new readers of Opus 5.5, every clause of 38.413 that was written and not read, 653 clauses: **$26.31**, $0.04 a clause. All 653 planted errors were found. 614 clauses are accepted whole; in the 39 others 6 rules are refused and 43 demands are said to be missing. One agent takes them, and the rules that it changes are to be read again.

Three things to know about these readings:

- **One was thrown away** ($2.40, in addition): the reader had opened the answers of earlier readers on the same rules. A new reader did the work again and found five remarks more. Of the 202 readers so far no other had looked at verdicts on its rules, and none at the keys. The tool now puts taken answers out of reach.
- **Under clause 9 the planted error is easy to find.** A general rule stands under each of the clauses that it cites, so its copies can be compared, and the one that differs is the planted one. Most readers did this by script. What the reading is worth there rests on the comparison of each distinct rule, and of the tables, with the text, which they also did.
- Several readers first looked for the form of the answers in other files, because the example showed letters where the items have numbers. The example is corrected.

# The last clauses

2026-12-30, one author of Opus 5.6: the clauses of 38.410, 38.411, 38.412 and 29.413 that were left and the code of 38.413 9.4 and 9.5. **$12.05**, 59 rules, 12 remarks on the text.

- The tables of the ASN.1 are made by a program and read by a small reader of aligned PER, written in Lean. The author tried it on 2,880 random messages, first checked against tshark: all pass, and a changed octet is refused.
- The ASN.1 agrees with the tables of 9.2 in order, presence and criticality.
- The port 38412 and the payload identifiers 60 and 66 are not in the 3GPP text. They are checked against the IANA registries.
- No capture has yet the event that these rules on octets read: they are proved, not confirmed by traffic.

# Repair after the reading

2026-12-30, one author for the 6 refusals and the 43 demands: **$14.42**, 14 new rules, 10 older rules corrected, directly or through a table they read. Launched on Opus 5.6, it ran on Opus 5.5 from its first answer.

- **The readers were right on every refusal.** Two of them concern the sources of E1AP rules: TS 37.483 9.1 is the clause that takes the meaning of the presence from NGAP.
- **19 of the 43 missing demands were turned down**, each with its reason: the line that introduces a message only describes, a note on what this version supports bounds nothing without "shall", or an older rule states the demand already.
- Three corrected rules cite more than 20 clauses each, so 140 clauses of 38.413 wait for a reading, the nine of the ASN.1 among them.

**Second reading, the elements**, 2026-12-30: the 103 clauses of 9.1 to 9.3 whose rules changed, one new agent of Opus 5.5, **$5.04**: the 103 planted errors found, 92 clauses accepted whole, 2 rules refused under 9.3.1.123 only, where they cite a clause that does not say what they ask, 10 demands said to be missing.

Nine of the ten are demands that the repair had turned down: the notes "the current version supports 1", and the messages that follow something "previously" asked for or established. Two readers who did not know of each other name them, against one author: to be settled. The tenth is new: the PLMN in the Trace Reference is coded as 9.3.3.5 says (9.2.10.4).

The packet of all 140 clauses was 3 MB, too much for one reader. The 28 clauses of 4, 8 and 10 and the 9 of the ASN.1 are not read again yet.

# The last clauses

2027-01-01, a new reader of Opus 5.5, **$5.33**: 44 of 47 clauses without remark, three demands missing (4.1: go on with the procedure when a "shall, if supported" function is not supported; 8.2.1.2 and 8.2.3.2: interrupt the procedure only when a handover has become necessary).
