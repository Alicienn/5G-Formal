# Package 5: `user-plane`, first slice: GTP-U and the PDU session protocol

Protocol, written on 2026-12-29 before any rule. Results go below the line at the end.

- **Slice**: TS 29.281, 38.414 and 38.415 whole: 72 clauses, 11,000 words. PFCP (29.244), 634 clauses, comes after.
- **Checks**: no official protocol test exists; the captures of the repository carry GTP-U where a session is set up.
- **Author**: one Opus 5.6 agent, in a copy of the repository without conformance test, reserved specification, translation or report. The owner decided on 2026-12-29 that Opus writes everything (`sonnet-author.md`).
- **Changed in the prompt since package 2**: cases that ask for the same thing are stated once, to write and read less; the vocabulary says what an event does to a state that exists already, which the trial of Sonnet showed to be missing.
- **Readers**: Opus 5.5, several related clauses each, one planted error in each clause.
- **Price**: of the writing, by clause and by thousand words. Package 2: $0.14 and $1.06.
- If the safety filter stops an agent, it is not launched again.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely TS 29.281 (GTP-U), TS 38.414 and TS 38.415 (PDU session user plane protocol): the clauses that `python tools/plan.py show user-plane` counts in these three, and also every other normative clause of them that says something a node could respect or break, the formats and fields included. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. Choose the types, the grouping and the files yourself; `FiveG/NrPdcp/` is an example of the form. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches must read one common vocabulary of events (messages, and what happens inside a node), defined and documented in one file, `FiveG/Gtpu/Events.lean`, that someone who never sees the rules can use to write down any course of events, and that the other protocols of the user plane can extend later without a change to what exists. It says what each event does to a state that exists already, such as a second configuration. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results

## Writing

Done on 2026-12-29 by one agent, not stopped by the safety filter: 231 rules for the 72 clauses, in 10 subjects, all proved, no open pair.

**$16.71: $0.23 a clause, $1.51 a thousand words** (11,000 words). By words this is twice the price of the first slices of NAS and NGAP ($0.74 and $0.76): this slice is the smallest, and pays for a vocabulary of its own. The names shared with NAS and NGAP and two unused arguments were put right when the work was brought together, without a change to any rule.

**The protocol above was wrong about the captures**: the two that the repository holds carry PFCP only, no GTP-U. No real traffic has met these rules, which only met scenarios of their author.

By the author's own account, which does not count as a reading:

- every rule was seen broken at least once, when the scenarios were changed one event or one bit at a time;
- places where the text is at odds with itself: 29.281 4.6 and table 5.2.1-3 on the first bits of the new extension header types; 5.1 and 4.3.1 on the sequence numbers of indirect forwarding between radio technologies; what is due for an extension header that is required and not known, in a G-PDU without context or an Echo Request; 38.415 has no way to announce burst information alone, and does not say what follows 255 in the PDU sequence number of a set;
- wrong references in 29.281: 8.7 for 8.8, a table in 7.3.3, and [30] in 5.2.2.8;
- readings chosen: a sequence number is not used again within 65,535 requests of a path; every Tunnel Status is forwarded; "same E-RAB" is any flow mapped to it; the example of annex A.1.1 is stated as rules because it says "shall";
- not expressed: the direction of a frame between two UPFs, the use of N-PDU numbers (only described), the content of TS 29.060 (not in the repository).

No independent reading yet: every clause stays `written`.

## Reading

Protocol, written on 2026-12-29 before any answer. Readers: Opus 5.5, new sessions, with nothing but the printed prompts.

- **GTP-U whole**: the 139 clauses of 29.281, 38.414 and 38.415 that a rule cites, in six packets. These specifications are finished, so their vocabulary has no reason to change.
- **A sample of NAS and NGAP**, whose vocabulary still grows: clauses with 4 to 60 rules, drawn with a fixed seed (`random.Random("<ts> sample 1")`), 6 of 24.501 (5.5.2.1, 5.5.2.2.3, 5.5.2.2.4, 5.5.2.2.6, 5.5.2.3.1, 5.6.1.4.1) and 7 of 38.413 (8.2.2.2, 8.2.3.4, 8.2.4.1, 8.2.5.2, 8.6.5.2, 9.2.1.6, 9.2.5.5). It shows whether the way of writing is right; it will lapse when the vocabulary grows.
- **Mark**: writing goes on as it is if at least 95 % of the pairs of a rule and a clause are accepted and the refusals have no common cause. Otherwise the cause goes in the prompt of the authors first.
- `tools/review.py` was changed before this reading: when no discreet error changes a rule of a clause, it now tries a coarser one instead of giving up.

Results, 2026-12-29: 4 sessions, none stopped, **$11.86, or $0.08 a clause**.

| | Clauses | Planted errors caught | Pairs of a rule and a clause accepted | Demands said missing | Clauses accepted |
|---|---|---|---|---|---|
| 29.281, 38.414, 38.415 | 139 | 138 | 424 of 429 | 16 | 123 |
| 38.413, sample | 7 | 7 | 54 of 54 | 0 | 7 |
| 24.501, sample | 6 | 6 | 218 of 221 | 4 | 3 |
| Together | 152 | **151** | **696 of 704, 98.9 %** | 20 | 133 |

- The reading of 29.281 4.3.1 is thrown away: the reader accepted the planted error. Another reader must take it.
- **The first part of the mark is met, the second is not: four of the eight refusals have one cause.** `mayReportIfRequested`, `releaseMayRegister`, `releasesAfterConfiguration` and `providesMapped` state several cases at once and then say, for some of them, more than the text does. The prompt asked to state cases together; it did not ask to check each one. This goes in `docs/writing.md`, before anything else is written.
- Two others make a duty of an option or of a note (`supportsSeveralSources`, `oneKindOfPdcpNumber`), one forbids what the text only leaves unsaid (`joinsOnlyThen`), one forgets a condition that stands in another specification (`mbsNumberGivesCount`).
- Four of the missing demands are uses that the text allows for one purpose only.
- The planted errors measure attention, not judgement: writer and reader are close models, and a misunderstanding that they share would not show here. No official test exists for these protocols, and the repository has no capture of them.
- The refusals and the missing demands are not repaired yet.

### Repairs, 2026-12-29

The 8 refused rules are repaired, and the 20 missing demands sorted. No type or event that the rules of GTP-U share was changed, so the readings of the other clauses still hold.

- **Refused**: three rules of GTP-U are withdrawn, because the text does not ask for them (`joinsOnlyThen`, `supportsSeveralSources`, `oneKindOfPdcpNumber`). `mayReportIfRequested` becomes three rules, one for each thing requested. `usesMbsNumber` says which number the node starts from, and no longer what the PDCP COUNT is. In NAS, `providesMapped`, `releaseMayRegister` and `releasesAfterConfiguration` got the condition that they lacked.
- **Missing, now stated**: 13. In GTP-U: the destination of packets sent to a multicast group, the port of an End Marker, Tunnel Status only from a node that supports it, the length of a frame with a future extension, delay results only if they came from the RAN, and the three permissions of 38.415 5.4.2.1; what 5.4.1.1 lacked came back with its rule. In NAS: T3521 stopped in case g, whatever the TAI, and what the repaired rules of 5.6.1.4.1 and 5.5.2.3.1 now cover.
- **Not stated, 7**:
  - 29.281 13.5, 13.7, 13.9: these clauses say in which procedures a tunnel is used, not that it is excluded elsewhere. The permission is stated.
  - 29.281 5.2.1, extension headers treated independently: each rule already judges each header by itself, whatever the others are.
  - 29.281 4.2.3: a node need not route inner packets. The vocabulary has only the TTL and the discarding.
  - 38.414 5.2, GTP-U used over NG-U: the vocabulary has no event for user data sent without GTP-U.
  - 38.415 4.1: the reader of events finds a frame only in its extension header, so the rule could not be broken.
- The NAS clauses are not read again now: their vocabulary grows with the next slice, and the reading would lapse.

### Reading of the repairs, 2026-12-29

Opus 5.5, new session, the 7 clauses that a repair touched or that had no reading: **$2.11**. All 7 planted errors caught, 4.3.1 of 29.281 included, which now has a valid reading. 65 of 67 pairs accepted, 6 demands said missing.

- `framePadding` refused, rightly: it allowed at most 3 octets after the known fields, and forbade so the future extension of a later version. An earlier reader had accepted it in three other clauses. It is now two rules, one for the length of every frame, one for the padding of a frame that announces nothing unknown.
- `usesMbsNumber` refused again: its names still let the reader take the sequence number for the PDCP COUNT. Renamed.
- Of the 6 missing demands, 3 come from these two rules, and 3 are not stated: the permission to start the procedure whenever there are packets to transfer (5.4.1.1 and 5.4.2.1), and both RFCs rather than one of them for joining a group.
- 5.4.1.1, 5.5.2.1, 5.5.2.2 and 5.5.3.5 of 38.415, and 5.5.1, must be read again.

### Third reading, of 5 clauses of 38.415, 2026-12-29

Opus 5.5, new session: **$1.16**. All 5 planted errors caught, 28 of 30 pairs accepted. 5.5.1, 5.5.2.1, 5.5.2.2 and 5.5.3.5 have a valid reading, the padding included. 5.4.1.1 does not:

- `frameTypeForDirection` refused, rightly, though two earlier readers had accepted it: it demanded the type 0 between two UPFs when data is forwarded, and the clause does not name them. Repaired, not read again yet.
- `usesMbsNumber` refused a third time. The reader takes the number from which the node starts for the PDCP COUNT itself. The rule asks what 5.4.1.1 asks, that the number received be used, and leaves the derivation to 38.300. It is kept as it is, and stays without a valid reading.
- Said missing and not stated: that duplicates are not eliminated for a flow that is not eligible, which the clause does not forbid; that the padding comes after a future extension, since a receiver that does not know the extension cannot tell them apart.

The repairs had left 29 pairs of rules open in GTP-U. They are settled. One of them showed that `mayReportN3n9Delay` also covered a UL frame sent to the NG-RAN: it is now for a frame between UPFs.

# Second slice: PFCP, node related procedures

Protocol, written on 2026-12-29 before any rule: 29.244 6.2 and its messages, 7.4, 99 clauses and 18,200 words. One Opus 5.6 agent, under the conditions of GTP-U. It lays down the events that the whole of PFCP shares. Expected between the price of the NAS and NGAP slices and that of GTP-U by words: $14 to $27.

- **Real traffic**: the two captures of the repository carry PFCP between two independent implementations, and the author may read them. So a capture that agrees with a rule shows less than one that nobody had seen.
- The author's copy holds no checkpoint, conformance test or reserved specification.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), clause 6.2 with all its subclauses (node related procedures) and the clauses of its messages, 7.4 with its subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option, and what a note says asks for nothing. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Pfcp/` holds the message header, the SEID, and the reading of PFCP messages in the captures of the repository; `FiveG/Ngap/Events.lean` and `FiveG/Gtpu/Events.lean` show how a vocabulary of events is documented. Reuse what `FiveG/Pfcp/` has. Lay down the vocabulary of events that the whole of PFCP will share, sessions included, so that later slices only add to it, and document it in one file. State a general rule once for all messages, over their tables, not once for each message. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

## Writing of the second slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 112 new rules for 6.2 and 7.4, all proved, no open pair. No command of the transcript names a conformance test or a reserved specification.

**$13.07: $0.13 a clause, $0.72 a thousand words**, the events of the whole of PFCP included, for $14 to $27 expected. The four slices written on this day cost $0.88, $1.13, $0.95 and $0.72 a thousand words, $0.93 together.

**Real traffic**: eleven of the new rules read the captures. One is contradicted, `requestsAreAnswered`. The UPF of Open5GS 2.7.5 leaves valid Heartbeat Requests without an answer before an association (packets 1, 3, 4, 5, 6 and 8 of `open5gs_probe.tsv`), and answers them once there is one. 29.244 6.2.2.2 asks for an answer at any time, to unknown peers too. It does not answer either the two heartbeats bundled in packet 24, an Association Setup Request without Node ID (25), nor one whose Node ID type is invalid (30). The rule agrees with the text and is kept. This was seen on one version of one implementation, and nothing says whether it was reported to its authors.

- 23 problems of the text reported, 29.244/1 to 29.244/23, not checked by anyone else yet.
- Most information elements are not read from the bytes: the course of events says whether their content is right.
- By the author's own measure, the slowest watch takes 3.6 s on 30,000 events, and about 6 s on two extreme courses.

No independent reading yet: every clause stays `written`.

# Third slice of PFCP: table notes, session procedures, first functions

Protocol, written on 2026-12-29 before any rule: the notes under the tables of 29.244 7.4, then 6.3, 5.3, 5.5 to 5.12, 5.14 to 5.19 and 5.21, about 12,000 words. One Opus 5.6 agent, under the conditions of the second slice. Expected: $10 to $12.

Why the notes: some obligations of 7.4 stand only there (29.244/12, confirmed), and the author of 29.500 made rules of such notes while the author of PFCP did not. From now on a note under a table that says shall, should or may is a rule, and a note of the body is none.

The problems reported in the second slice were checked by an Opus 5.5 session, with those of NGAP mobility, of 38.304 and of 29.500, for $5.32 in all: 17 of PFCP confirmed, 6 rejected, 1 new one reported. No rejection asks for a change of a rule.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), first the notes under the tables of clause 7.4 that say shall, should or may: the rules of 6.2 and 7.4 exist, but left these notes out. Then clause 6.3 with all its subclauses (session related procedures), and clauses 5.3, 5.5 to 5.12, 5.14 to 5.19 and 5.21 with all their subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Pfcp/` holds the message header, the node related procedures and their messages, the reading of PFCP messages in the captures of the repository, and the vocabulary of events that the whole of PFCP shares, `FiveG/Pfcp/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. State a general rule once for all messages, over their tables, not once for each message. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its points 10 to 13 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

Done on 2026-12-29 for **$21.26** against $10 to $12 expected: 179 tool calls, 99 minutes, 147 new rules. The estimate counted the words of the clauses and not the elements and messages that they send the author to read. No forbidden source was opened. 18 new problems of the text, 29.244/25 to 42.

A third contradiction between a rule and a capture: `updatesHaveOnlyChanges` (5.6.3, 6.3.3.2) is broken by packet 11 of `open5gs_session.tsv`, where the Update FAR of the Open5GS SMF repeats what the Create FAR held. The text supports the rule, which stays.

Left for later: `seidUnambiguous` takes about 30 seconds on 2,711 events, since the watches of `Seid.lean` grow with the square of the number of sessions.

# Fourth slice of PFCP: the forwarding model

Protocol, written on 2026-12-29 while the agent worked, before any result (its prompt was fixed at its start): 29.244 5.2, 5.4 and 5.13, about 25,000 words. One Opus 5.6 agent, under the conditions of the third slice. Expected at $1 a thousand words: $25.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), clause 5.2 (the packet forwarding model: detection, forwarding, buffering, quality and usage reporting rules), clause 5.4 (policy and charging control) and clause 5.13 (Ethernet traffic), each with all its subclauses. Clauses 5.20 and 5.22 to 5.31, the session messages of 7.5 and the elements of 8 are for later slices. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Pfcp/` holds the message header, the node related procedures and their messages, the reading of PFCP messages in the captures of the repository, and the vocabulary of events that the whole of PFCP shares, `FiveG/Pfcp/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. State a general rule once for all messages, over their tables, not once for each message. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its points 10 to 13 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

**Check of the reported problems**, 2026-12-29: two new Opus 5.5 sessions took the 121 problems of the text that were waiting, for **$8.00**: $4.43 for the 65 of 24.501, 23.122, 38.304 and 24.560, $3.57 for the 56 of 38.413, 29.244, 29.500 and others. 91 confirmed, 30 rejected, 4 more found and not checked by anyone else. Held against our rules, one rejection asked for a change: `modificationIsAcceptedInPart` was an obligation, and is advice, as 5.2.9 says (29.244/28).

Done on 2026-12-30 for **$21.18** against $25 expected: 186 calls, 118 minutes, 235 new rules, and 17 older ones extended. No forbidden source was opened. 35 of the new rules are seen in the capture of a session, and no obligation among them is broken.

- 13 new problems of the text, 29.244/43 to 55, not checked by anyone else yet.
- At import, two rules on partial acceptance became one, `requestShouldBeAcceptedInPart`: the author and the check of the problems had come to the same reading of 5.2.9 apart from each other.
- **A hole in the cut**: clauses 5.32 to 5.43, 6.4, 6.5, 7.1, 7.2 and 7.6 were in no slice, about 21,000 words. A program now lists, for each specification begun, the clauses that demand something and that no rule cites. It also found 38.413 8.20 and 29.500 6.14.

# Fifth slice of PFCP: 5.20 and 5.22 to 5.31

Protocol, written on 2026-12-30 before any rule: about 17,900 words. One Opus 5.6 agent, under the conditions of the fourth slice. Expected at $0.85 a thousand words: $15. The clauses that the cut had forgotten, 5.32 to 5.43, 6.4, 6.5, 7.1, 7.2 and 7.6, make a sixth one.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), clauses 5.20 (access traffic steering, switching and splitting) and 5.22 to 5.31 (sets of SMFs, virtual network groups, ultra reliable communication, IPTV, time sensitive communication, inter-PLMN security, delivery status, reliable data, pause of charging, L2TP), 5.26A included, each with all its subclauses. Clauses 5.32 to 5.43 are written by someone else at the same time; the session messages of 7.5 and the elements of 8 are for later slices. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Pfcp/` holds the message header, the node related procedures and their messages, the session procedures, the packet forwarding model with its rules, policy control and Ethernet traffic, the reading of PFCP messages in the captures of the repository, and the vocabulary of events that the whole of PFCP shares, `FiveG/Pfcp/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. State a general rule once for all messages, over their tables, not once for each message. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.
