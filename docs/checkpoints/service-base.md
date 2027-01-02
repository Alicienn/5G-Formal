# Package 7: `service-base`, first slice: HTTP between network functions

Protocol, written on 2026-12-29 before any rule. Results go below, once the rules are written.

- **Slice**: 29.500 5.2, 61 clauses and 23,000 words, 15,400 of them on the custom headers.
- **Price expected**: $17 to $25, a new vocabulary included.
- **Author**: one Opus 5.6 agent, in a copy of the repository without checkpoint, conformance test or reserved specification. If the safety filter stops it, it is not launched again.
- **Order**: started ahead of the plan's order on 2026-12-29, when the owner asked for more work in parallel. The packages before it are not finished; this one touches none of their files.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.500 (service based architecture, stage 3), clause 5.2 with all its subclauses: how network functions use HTTP. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option, and what a note says asks for nothing. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Http.lean`, `FiveG/Json.lean` and the files that import them hold HTTP messages and a few services; `FiveG/Ngap/Events.lean` and `FiveG/Gtpu/Events.lean` show how a vocabulary of events is documented. Reuse the HTTP messages. Put the new files in `FiveG/Sbi/`, and lay down there the vocabulary of events that every service of the core will share (consumer, producer, SCP, SEPP, a request on its way through them, what each knew when it sent it), so that later slices only add to it; document it in one file. State a general rule once for all the headers or status codes that it concerns, over their tables, not once for each. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results

## Writing of the first slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 178 rules for 29.500 5.2, in 7 subjects, all proved, no open pair. No command of the transcript names a conformance test or a reserved specification.

**$16.33: $0.27 a clause, $0.71 a thousand words**, the vocabulary of the services included, for $17 to $25 expected. The six slices written on this day cost $90.40 for 108,400 words, **$0.83 a thousand words**.

- 24 problems of the text reported, 29.500/1 to 29.500/24, not checked by anyone else yet. Two more that the author named only in the report are not in the list yet: `no-retries` against the freedom to retry idempotent requests (5.2.3.3.13, 5.2.8), and the note 2 of 5.2.3.2.1 about the networks of the sending SEPP.
- **Notes of tables**: the author made rules of those that say shall, should or may, and none of the notes of the body. The prompt said that a note asks for nothing. The reader will judge; the author of PFCP chose the opposite for the same kind of note, so one of the two has to change.
- Sentences such as "is used" are stated as permissions.
- Two watches take 6 and 9 s on 30,000 events by the author's own measure, more than the few seconds asked for.
- No capture carries HTTP between core functions: no real traffic has met these rules.

No independent reading yet: every clause stays `written`.

## Problems of the text

Checked by an Opus 5.5 session: 21 confirmed, 5 rejected, the two that the author named only in the report among these (29.500/25 and 29.500/26). No rejection asks for a change of a rule. The question of the table notes is settled: they are rules, as here.

# Second slice: the rest of the common rules of the services

Protocol, written on 2026-12-29 before any rule: 29.500 4, 5.1, 6.1 to 6.9, 6.11 and 6.13, about 22,500 words. One Opus 5.6 agent, under the conditions of the first slice, with the table notes settled as rules. Expected at $0.80 a thousand words: $18. Clauses 6.10 and 6.12 (indirect communication and binding, 18,200 words) make the third slice.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.500 (service based architecture, stage 3), clauses 4, 5.1, 6.1 to 6.9, 6.11 and 6.13 with all their subclauses: routing, load and overload control, stateless functions, extensibility, security, priorities, late requests and correlation. Clauses 6.10 and 6.12 are for a later slice. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Sbi/` holds clause 5.2, how network functions use HTTP, with the vocabulary of events that every service of the core shares, `FiveG/Sbi/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. State a general rule once for all the headers or status codes that it concerns, over their tables, not once for each. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points 10 to 13 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

Done on 2026-12-29 for **$19.85** against $18 expected: 156 tool calls, 93 minutes, 289 new rules, and 17 older ones extended. No forbidden source was opened. 16 new problems of the text, 29.500/27 to 42.

192 of the new rules judge a decision that the node declares together with its circumstances, since no message shows it: a capture alone cannot judge them. Of 29.500, 6.10 (indirect communication) and 6.12 are left.

# Third slice: indirect communication and binding

Protocol, written on 2026-12-29 before any rule: 29.500 6.10, 6.12 and annexes A, B and D, about 22,000 words. One Opus 5.6 agent, under the conditions of the other slices. Expected: $19. With it the specification is complete and can be read whole.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.500 (service based architecture, stage 3), clause 6.10 (indirect communication, through an SCP or a SEPP), clause 6.12 (binding between a consumer and a service resource), each with all its subclauses, and annexes A, B and D. With them the specification is complete. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Sbi/` holds clause 5.2, how network functions use HTTP, and the general functionalities of the other clauses, with the vocabulary of events that every service of the core shares, `FiveG/Sbi/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. State a general rule once for all the headers or status codes that it concerns, over their tables, not once for each. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points 10 to 14 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

Done on 2026-12-29 for **$16.24** against $19 expected: 145 calls, 67 minutes, 195 new rules, and 23 older ones extended to these clauses. No forbidden source was opened. **29.500 is now written whole**, so its vocabulary stands still and its independent reading can start.

- 17 new problems of the text, 29.500/44 to 60, not checked by anyone else yet. An eighteenth, the two grammars of the scope of a consumer, had been found the same day by the session that checked the earlier problems: 29.500/43 has thus been found twice, by two agents that did not know of each other.
- Procedures of other specifications are said to be applied, without their content. Decisions that no message shows are said by the node.
- To stop a test of its own, the agent ended every Lean process of the computer. The other authors were told to run again what had failed, and the prompts now forbid it.

# First reading of 29.500: clauses 4 and 5

2026-12-30, two new sessions of Opus 5.5, 56 clauses in four packets, **$8.29**. All 56 planted errors were found, so all the answers count. 341 of 343 judgements accept the rule. Refused: `correlationValuesHaveTheirFormat` (a protection scheme of the SUCI goes to 255, not 999) and `shutdownIsWithoutError` (the clause does not forbid GOAWAY with an error code). 32 demands are said to be missing, most of one kind: nothing objects when a header is sent outside the messages that its clause names.

The repair, by an agent of Opus 5.5 because the safeguards of Opus 5.6 stopped the first message: **$9.95**, 140 calls. 13 new rules, 2 corrected, 1 extended. For about half of the points the author found that the text only describes, and changed nothing. `shutdownIsWithoutError` stays as it is: its act is a graceful shutdown. The reader sees no comment, so the act is now called `shutsDownGracefully`. The clauses with a change are to be read again.

# Real traffic

2026-12-30, a session of Opus 5.5, **$12.06**. Three captures of UERANSIM against Open5GS, made by `tools/capture.py`: a session from the registration to the de-registration, a wrong key, an unknown data network. Rules seen in a capture: 185 instead of 92. Until then, NAS, NGAP, GTP-U and HTTP had none.

What the traffic said against the rules, each time settled by the text:

- `Nas.returnsRequest`: the watch was wrong. The whole message that the phone sends again has more elements than the first one.
- `Sbi.serverNamesAKnownType`: too broad. The table speaks of the NF type when the header gives one.
- `Nas.answersChallengeOnlySo`: the reading was wrong. It took the silence of a capture on what the phone finds for the acceptance of the challenge. A capture now says that this is not known.
- `Sbi.requiredStandardHeadersAreThere`: Open5GS is wrong, its 401 has no WWW-Authenticate.
- `Sbi.requestHasItsPriority`: kept. The text contradicts itself, 29.500/62.

# First reading of 29.500: clause 6 and the annexes

2026-12-30, a reader of Opus 5.5, **$3.52**: 76 clauses. Two entries refused, both in 6.5.3.2, where a should was written as a must, and one demand missing there. One planted error was accepted, so the reading of 6.4.3.4.4 does not count.

A second reader of Opus 5.5 read 6.10 to 6.14 and the annexes, **$4.84**: 59 clauses, 2 rules refused, 4 demands missing, every planted error found. In clause 6, more than 99 of 100 entries are accepted, as in clauses 4 and 5; but a reader finds 5 demands missing in 135 clauses, instead of 32 in 56. The repair goes to one author.

The repair, by an agent of Opus 5.5: **$2.65** for 9 points. Two obligations are now recommendations, three rules are corrected, two are new (`selectedTargetGoesAsAcrossPlmns`, `alternativeUriIsKept`), and the text has one more problem, 29.500/67.

# What lapses a reading

This repair added one word to the shared list of what an NF decides, and the readings of all 682 rules on the core services lapsed, though 6 of them had changed. The same had happened to 294 answers on clauses 4 and 5 before. Since 2026-12-30 the mark of a rule leaves out the names of a list of names (`inductive`) that nothing else in the rule, and in what it rests on, says. Any other change of what the reader saw lapses the reading, as before.

What this gives up: a rule with a default case, "in all the other cases", also covers a name added later, and no reader is asked to look at it again.

The stored answers kept their value only where the old mark was the one of the same rule in a copy of the library that could still be built; the program never replaced the mark of an answer that it could not find again.

# Second reading of the changed clauses

2026-12-30, a new reader of Opus 5.5, **$6.48**: 66 clauses, 53 of them in 4 and 5. Five rules refused, 10 demands missing, all 66 planted errors found. One of the refused rules, `absencesAreUnderstood`, is cited by six clauses. An author takes them with what the readings of idle mode left.

**Repair**, 2026-12-30: one agent of Opus 5.5 took these points with those of idle mode and network selection, for **$18.37** in all: 5 rules corrected, 9 new ones, 5 points where the text excludes nothing. One new problem of the text, 29.500/68.

# The NRF: 29.510 clause 5

Protocol, written on 2026-12-30 before any rule: 29.510 clause 5 and annex D, about 22,900 words: management of the profiles, discovery, access tokens, bootstrapping. The tables of clause 6 come after. One agent of Opus 5.6, in a copy of the repository without the reserved specifications; it continues the vocabulary of `FiveG/Sbi/`. Expected: $15 to $22.

Done on 2026-12-30 for **$12.43**, $0.54 a thousand words, by an agent of Opus 5.6: 215 rules in 19 subjects, no conflict. No forbidden source was opened. 19 problems of the text, 29.510/1 to 19. The first whole slice by this model since the user asked for it again, and the cheapest of its size.

# The NRF: 29.510 clause 6, first part

Protocol, written on 2026-12-30 before any rule: 6.1 without its data model, 6.3 and 6.4, about 21,000 words, mostly tables. One agent of Opus 5.6, which launches no other. Expected: $11 to $18. Then 6.2, 35,600 words, and 6.1.6, 58,000.

**Check of the reported problems**, 2026-12-30: a new agent of Opus 5.5 took 29.510/1 to 19, 38.321/12 to 16 and 24.501/202 for **$2.60**: 19 confirmed, 6 rejected, 4 more found, not checked by anyone else (29.510/20 to 22, 38.321/17). No rule contradicts a rejection. One can say more: the event of a change to CANARY_RELEASE (29.510/19), which `eventIsOfTheOccasion` leaves open, is fixed by the note of table 6.1.6.3.6-1, for the slice on 6.1.6.

29.510 6.1 without its data model, 6.3 and 6.4 done on 2026-12-30 for **$17.32** by an agent of Opus 5.6, alone: 73 new rules, 24 older ones that now cite these clauses, 9 problems of the text, 29.510/23 to 31, not checked yet. No forbidden source was opened. One more rule is contradicted by a capture, `createdResourceIsAtItsUri`: Open5GS answers a registration with a relative Location where the table gives the whole URI. The rule stays. Of the NRF, 6.1.6 and 6.2 are left.

# First readings of 29.500 and 29.510, and the AUSF

2027-01-01, three new readers of Opus 5.5. 29.500: 185 of 194 clauses without remark, **$13.25**. 29.510: 127 of 131, **$5.48**; the table of the parameters of a discovery (6.2.3.2.3.1) was hardly written, and 28 of its demands are missing. A repair is under way.

29.509 (AUSF) and 29.511 (5G-EIR), by an author on Opus 5.6, for **$19.66**: 117 rules in `FiveG/Ausf/` and `FiveG/Eir/`, no new conflict, 16 problems of the text, not checked yet. Since the readings of 29.500 end when a rule gets one more source, the author cites nothing of the new clauses in the shared rules and states what they repeat in short rules of its own.

First reading of 29.509, the same day, by a new reader of Opus 5.5: 111 of 119 clauses without remark, **$4.94**. One rule is refused: `scpNamesTheNewAusf` also demands the instance of the service, which 29.500 only recommends. Missing: that the authentication result is removed in the named cases only, and that no key is given after a failed authentication.

First reading of 29.511, the same day: 17 of 22 clauses without remark, **$1.30**. `answerGivesTheStatus` is refused: it lets the answer carry nothing but the status, where 29.500 allows attributes of a vendor.

# The table of a discovery request

2027-01-01, by an author on Opus 5.6, for **$11.65**: the 39 remarks on 29.500 and 29.510 are settled, none turned down. 103 rules state 29.510 6.2.3.2.3.1, over a table of its 179 parameters; 7 more rules in 29.500, and 2 corrected. 8 readings of 29.500 lapse, none of 29.510. Five problems of the text are reported. Left open: the rules accuse nobody when a profile does not tell whether a parameter matches it.

Its reading, the same day, by a new reader of Opus 5.5, **$3.52**: all 138 rules of the four clauses are accepted, the 103 of the table included; ten demands are missing.

# The shared data types, 29.571, first half

2027-01-01, clauses 5.1 to 5.4 by an author on Opus 5.6, for **$11.73**: 156 rules over tables of types in `FiveG/CommonData/`, 22 problems of the text, not checked yet. No capture announces a value of these types yet.

# 29.500, the repaired clauses read again

2027-01-01, a new reader of Opus 5.5, **$2.17**: 117 of 119 rules accepted, 5 of 14 clauses without remark. What is missing now is mostly the objection to a header used outside its occasions. These remarks wait for a common repair.

# The shared data types, 29.571, second half

2027-01-01, clauses 5.5 to 5.12 by another author on Opus 5.6, for **$10.59**: 136 rules, 25 more problems of the text (29.571/23 to 29.571/47), not checked yet. The specification is now written whole, for $22.32.

2 January 2027, the repaired clauses read again: 29.500 6 of 12 without a remark, 29.511 5 of 7, 29.531 2 of 3, 29.571 3 of 4, 24.501 clause 6 16 of 18. What is left is for one common repair.

The common repair of the night of 2 January 2027, by an author on Opus 5.6, for **$12.06**: 132 remarks over F1AP, the services, security, the sessions and the RRC; 43 new rules, 23 rules changed.
