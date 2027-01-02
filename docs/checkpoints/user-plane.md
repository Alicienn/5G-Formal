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

Done on 2026-12-30 for **$14.24**: 153 calls, 49 minutes, 171 new rules. No forbidden source was opened. No capture shows any of these functions yet. 19 new problems of the text, 29.244/57 to 75, not checked by anyone else yet.

# Sixth slice of PFCP: the clauses that the cut had forgotten

Protocol, written on 2026-12-30 before any rule: 29.244 5.32 to 5.43, 6.4, 6.5, 7.1, 7.2 and 7.6, about 21,000 words. One Opus 5.6 agent, under the conditions of the fifth slice. Expected: $18.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), clauses 5.32 to 5.43 (buffering of uplink packets, edge computing, multicast and broadcast, usage per slice, paging policy, measurement per QoS flow, extended reality, monitoring per QoS flow, event subscription, payload headers, partial success of a PFD request, energy consumption), 6.4 and 6.5 (reliable delivery of messages, bundling), 7.1, 7.2 and 7.6 (what every message is made of, and errors), each with all its subclauses. Clauses 5.20 and 5.22 to 5.31 are written by someone else at the same time; the session messages of 7.5 and the elements of 8 are for later slices. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Pfcp/` holds the message header, the node related procedures and their messages, the session procedures, the packet forwarding model with its rules, policy control and Ethernet traffic, the reading of PFCP messages in the captures of the repository, and the vocabulary of events that the whole of PFCP shares, `FiveG/Pfcp/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. State a general rule once for all messages, over their tables, not once for each message. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$16.13**: 170 calls, 68 minutes, 145 new rules; 212 cite these clauses. No forbidden source was opened. `open5gs_probe.tsv` contradicts two of the new rules, and the text agrees with both: the UPF of Open5GS accepts an establishment without Create PDR and Create FAR, and gives a cause 66 without Offending IE. 16 new problems of the text, 29.244/76 to 91, not checked by anyone else yet. Two slices that extend the same vocabulary at the same time had 21 conflicts, all of them additions on both sides.

# Seventh slice of PFCP: the session messages

Protocol, written on 2026-12-30 before any rule: 29.244 7.5, about 63,000 words, nearly all in tables. One Opus 5.6 agent, or Opus 5.5 if the safeguards stop it, in a copy of the repository without the reserved specifications. Expected: $15 to $25, as the element tables of NGAP.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), clause 7.5 with all its subclauses: the messages of a PFCP session, establishment, modification, deletion and report, and the grouped elements that they carry, whatever each clause holds: which elements are mandatory, conditional, optional or not applicable, on which interfaces (the columns Sxa, Sxb, Sxc, N4 and N4mb), what the column of conditions asks for, how often an element may appear, and what the notes of the tables ask for. The elements of clause 8 are for a later slice. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each: the messages and the grouped elements are tables of the same form, so one rule over one table of data, with its cases sourced by clause, says more than a rule for each element. `FiveG/Pfcp/` holds the message header, all the clauses of 5, 6, 7.1 to 7.4 and 7.6, the reading of PFCP messages in the captures of the repository, and the vocabulary of events that the whole of PFCP shares, `FiveG/Pfcp/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. The tables of the node related messages are data in `NodeTables.lean`, read by a few rules of `NodeElements.lean`: add yours in the same form, in files of their own, and extend these rules to them. State a general rule once for all messages, over their tables, not once for each message. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$24.66** by an agent of Opus 5.5, because the safeguards of Opus 5.6 stopped the first message: 311 calls. 52 rules cite 7.5, most of them over tables of data. No forbidden source was opened. 20 new problems of the text, 29.244/95 to 114, not checked by anyone else yet. Open5GS breaks two more rules: its usage report at the end of a session has no start time, and its rejection of a session gives neither the node nor the missing element.

# Eighth slice: the elements, 8.1 to 8.2.75

Protocol, written on 2026-12-30 before any rule: 29.244 8.1 to 8.2.75, about 28,600 words. One agent of Opus 5.5, in a copy of the repository without the reserved specifications. Expected: $15 to $25. The elements 8.2.76 to 8.2.282, 33,600 words, are the ninth and last slice of PFCP.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), clause 8 up to and including 8.2.75: the form of an information element, and the elements 8.2.1 to 8.2.75, whatever each clause holds: its type and the length that it announces, where each field and flag is in the octets, the values that are allowed and what each one stands for, the fields whose presence a flag decides, and what the text asks of a node that fills in or reads the element. The elements 8.2.76 to 8.2.282 are for the next slice, which will continue your tables: choose a form that serves them all. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each: the elements are bytes of the same few shapes, so a few rules over tables of data, a table for the layout and one for the values, with their cases sourced by clause, say more than a rule for each element. `FiveG/Pfcp/` holds the message header, all the clauses of 5, 6 and 7, the reading of PFCP messages in the captures of the repository, and the vocabulary of events that the whole of PFCP shares, `FiveG/Pfcp/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Which elements a message carries is data already, in `NodeTables.lean` and `SessionTables.lean`. `FiveG/Ngap/` holds the elements of another protocol in the same manner, `ElementTables.lean` for the layout and `ElementMeanings.lean` for the values: look at them for the form. A reader has to compare the lines of your tables with the text. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$15.78** against $15 to $25 expected: 171 calls, 68 minutes, 15 new rules over tables, and 24 older ones that now cite clause 8 too. No forbidden source was opened. $0.55 a thousand words. 14 new problems of the text, 29.244/118 to 131, not checked by anyone else yet. The new rules on what a node means or does inside itself can be judged by no capture today; those on the octets can, and the five captures contradict none.

# Ninth and last slice of PFCP: the elements 8.2.76 to 8.2.282

Protocol, written on 2026-12-30 before any rule: about 33,600 words, by one agent of Opus 5.5, under the conditions of the eighth slice, whose tables it continues. Expected: $12 to $20.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 29.244 (PFCP), clauses 8.2.76 to 8.2.282, the information elements that are left, whatever each clause holds: its type and the length that it announces, where each field and flag is in the octets, the values that are allowed and what each one stands for, the fields whose presence a flag decides, and what the text asks of a node that fills in or reads the element. The elements 8.2.1 to 8.2.75 are written, by rules over tables of data, each case with its clause: `ElementLayouts.lean` (which also has the type and the length of every element, 8.1.2), `ElementCoding.lean`, `ElementMeanings.lean`, `ElementHandling.lean`, `ElementSubjects.lean` and `ElementPairs.lean` in `FiveG/Pfcp/`. Continue these tables, and write a new rule only for what no rule there says. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each: the elements are bytes of the same few shapes, so a few rules over tables of data, a table for the layout and one for the values, with their cases sourced by clause, say more than a rule for each element. `FiveG/Pfcp/` holds the message header, all the clauses of 5, 6 and 7, the first elements of 8, the reading of PFCP messages in the captures of the repository, and the vocabulary of events that the whole of PFCP shares, `FiveG/Pfcp/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Which elements a message carries is data already, in `NodeTables.lean` and `SessionTables.lean`. `FiveG/Ngap/` holds the elements of another protocol in the same manner, `ElementTables.lean` for the layout and `ElementMeanings.lean` for the values: look at them for the form. A reader has to compare the lines of your tables with the text. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. The captures carry real PFCP between two independent implementations: read them with the watches wherever the bytes tell enough, and when a capture contradicts a rule, go back to the text: correct the rule if it is wrong, keep it and report it if the text agrees with it. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$8.84** against $12 to $20 expected: 113 calls, 50 minutes, one new rule, and the rows of 201 clauses in the tables of the eighth slice. No forbidden source was opened. $0.26 a thousand words, the cheapest slice so far: the form was there already. 21 new problems of the text, 29.244/132 to 152, not checked by anyone else yet. On a course of 30,000 messages with 12 of the new elements each, the slowest watch takes 12 seconds. Every clause of 29.244 now has its rules.

**Check of the reported problems**, 2026-12-30: a new agent of Opus 5.5 took 29.244/117 to 152 for **$1.99**. 29 confirmed, 7 rejected (one of them a repeat), 8 more found and not checked by anyone else.

**Repair of RLC, PDCP, SDAP and GTP-U**, 2026-12-30: one agent of Opus 5.5 took the 9 refusals and the 61 demands that the readings had left, for **$17.53**. 7 new rules, about 25 made wider or stricter, 4 removed because they came from notes that ask for nothing; for the others the text has only a plain condition, or the rule had been written since.

# The stage 2 clauses: 23.501 5.8 and 23.502 4.4

2026-12-30, one author for what is left of the package: 23.501 5.8 and 23.502 4.4 first, 23.527 after them. The first two are done for **$9.03**, 25,000 words: 112 new rules in `FiveG/UserPlane/`, 4 remarks on the text, 23.501/1 to 4, not checked yet. Launched on Opus 5.6, it ran on Opus 5.5 from its first answer.

- 23 clauses only describe and get no rule; the author names them. They are not marked as such yet: this takes a reader each.
- The rules come from duty words, "only" and explicit exclusions. A sentence in the present tense got a rule in two clauses only, where it lists what applies (5.8.2.13.1 and 5.8.2.13.3.2).
- 5.8.1 says that the UPF should answer ARP itself, 5.8.5.6 that it shall: see 23.501/2. Both are kept.

# The restoration after a failure, 23.527, and the annexes of 29.244

2026-12-30, the same author, continued: 23.527 whole, 38.414 clause 4 and the annexes B and D of 29.244. **$13.96** for both parts together, so $4.93 for this one: 203 new rules, 9 remarks on the text, 23.527/1 to 5 and 29.244/161 to 164, not checked yet. The model was not looked at again for this part.

- Six rules of PFCP and GTP-U cite 23.527 as well now, so their reviews lapse where they had one.
- 23.527 forbids an Error Indication for a while after a restart, and asks for one elsewhere without this exception: 23.527/1. The prohibition wins in the new rules; `Gtpu.errorIsIndicated` does not know the exception.
- The steps of the call flows in the present tense have mostly no rule: 4.4.3.2, 6.7.2, 8.3.2.2, 8.3.4, 8.5 and 8.6. A reader may ask for some, such as the SEID set to zero in 4.4.3.2.
- The price is low because many rules are one deed under named circumstances. They say when a node does something, not always what the message then holds: this is what a reading should look at first.

The reading of 23.527, the same day, by one agent on Opus 5.5: **$2.65** for 64 clauses; 41 are accepted without a remark, one rule is refused, in 8.3.4, and 23 clauses miss demands. They are of three kinds: what a message holds and who receives it (4.3.4, 4.4.2.1, 4.4.3.2, 4.6.2, 5.2.1, 7.3); a restoration indication outside a restoration, which no rule forbids (4.3.2, 4.3.4, 8.2.2); steps told in the present tense (5.3.2.1, 6.2.2, 6.2.3, 6.7.1, 6.7.2, 8.3.2.2 to 8.3.2.4, 8.5, 8.6). To be repaired.

The reading of 23.501 5.8, the same day, by another agent on Opus 5.5: **$2.28** for 37 clauses; 12 are accepted without a remark, three rules are refused in two clauses (5.8.2.17, 5.8.5.6), and 58 demands are missing in 25 clauses. As in 23.527, most are sentences in the present tense that say what a node does: who selects the session type, who buffers in idle mode, what goes in the tunnel header. The criterion of the author, duty words only, was too narrow for stage 2 text. 23.502 4.4 and the annexes of 29.244 are not read yet.

The repair of 23.527, by its author: **$8.16**, 79 rules more. All 23 clauses are treated, and values are compared in the accepted clauses, in annex D of 29.244 and in 23.502 4.4 as well. One point of the reader is turned down: 6.7.2 lets the UDR leave the Reset-ID out, 6.7.1 speaks as if it were always there. The values are read from events that a node declares (`Writing.lean`): no capture supplies them yet. The changed rules are to be read again. What the readings of the day taught is in `docs/writing.md`, 22 to 30.

The repair of 23.501 5.8, by its author: **$4.92**. The three refused rules are corrected and 57 of the 58 missing demands are stated, 13 of them wholly or partly by a source on a rule of PFCP that says the same; one is turned down, because `shorterPrefixMayBeDelegated` states it. With the wider criterion, clauses that had no rule got some: 5.8.2.13.2, 5.8.5.2, 5.8.5.12 and 5.8.5.14 among them.

- To look at in the next reading: `farHasItsAttributes` follows a note under a table to the letter, and so asks for more than a forwarding rule seems to need (23.501/4).
- 23.501 asks for a last usage report in every case, 29.244 only when there is something to report (23.501/5).
- Many rules of PFCP have a new source: their reviews under the clauses of 29.244 are to be compared with `status.py`.
- The whole package, written, read once and repaired, has cost **$31.97** for 23.501 5.8, 23.502 4.4, 23.527 and the annexes of 29.244.

# The first readings of 29.244

2026-12-30, two agents on Opus 5.5, $13.51 for 92 clauses: 0.15 a clause, three times the price of a clause of 23.527 or 24.501 9.11.4, because the clauses are long and their tables come with them.

| Part | Clauses | Without a remark | Rules refused | Demands missing | Cost |
|---|---|---|---|---|---|
| 5.2 to 5.4, how packets are handled | 57 | 49 | 4 | 6 | $5.75 |
| 7.5 without 7.5.4, the messages of a session | 35 | 22 | 2 | 15 | $7.76 |

- 5.2.1A.4 and 5.2.5.3 are lost: the reader accepted an altered rule there. Another reader has to take them.
- Two rules were true for the wrong reason, which no proof shows: `actionsHaveTheirParameters` read elements from which the one it needs had been filtered out, and `packetMatchesEveryField` accepted any value when a filter has no mask.
- `recommendedElementsPresent` names one actor for tables whose messages go both ways; it is refused in four clauses for this alone.
- The whole of 7.5 makes a packet of 1.9 MB, too much for one reader: 7.5.4 is left for later.

One author repairs these points and writes the ten clauses that no rule cites, ports and addresses for the most part.

The author, on Opus 5.6 from the first answer to the last: **$10.92**, 27 minutes. All 6 refused rules are corrected and the 21 missing demands are stated, six of them by a rule that existed. Two points are only partly followed: 5.4.11 implies a second exception to the identification of a session (29.244/166), and 5.4.12 was stated already without the PGW-U as an actor.

- 13 new rules in `Transport.lean` for 4.1 to 4.4. The captures keep neither addresses nor ports, so all but one read events that a node declares; captures that keep the IP and UDP headers would let real traffic check them.
- 5.3.4.1 only introduces others and C.2.1.1 is an example of an informative annex: no rule. A reader has to agree before they count as done.
- A search for the same faults in the rest of PFCP found mixed actors in the notes of the tables, now split, and no other rule that reads what was filtered out. It looked at each rule, not at each row of the tables.
- What the readings taught is in `docs/writing.md`, 31 to 34.

This repair made 281 rules lapse at first, because it changed the state that all the rules of PFCP share. The same author moved what one rule needs out of it, for **$2.78** more: 628 readings hold again instead of 37, and 20 rules lapse, 13 because they were corrected, two for a source added, five from before. `docs/writing.md`, 35, says how to avoid it.

## Readings of 31 December: the elements of N4 and the repaired tunnels

Three readers on Opus 5.5, one packet each.

| Part | Clauses | Without remark | Cost |
|---|---|---|---|
| 23.501 5.8, after its repair | 49 | 40 | $4.90 |
| 29.244 8.1 to 8.2.101 | 102 | 78 | $7.16 |
| 29.244 8.2.102 to 8.2.282 | 176 | 169 | $3.25 |

They refused 10 rules and list 42 missing demands in 40 clauses. Many of these demands are the same one: a field whose flag is not set must be absent, and the layout leaves the extra octets without a word. The first repair should look at this once for all the elements, against what the text says of octets that are present only if specified.

In 23.501 5.8.2.13.1, "the lowest precedence value" is a trap: in 29.244 8.2.11 the lowest value has the highest precedence, so the rule for unknown destinations, read to the letter, would take all the traffic.

Two refusals (8.2.118 and 8.2.263) come from our instruction to readers, which said that notes ask for nothing. A note inside a table is part of the table. The instruction now says so, and another reader must take these two clauses.

A packet now shows, for a rule that cites many clauses, only the clause that it is read under and the number of the others. The rules of the first packet of clause 8 went from 2.1 MB to 0.18 MB.

The same day, two more readers took what was left of 29.244 clause 5, the procedures of N4:

| Part | Clauses | Without remark | Cost |
|---|---|---|---|
| 5.2.1 to 5.22.3 | 70 | 69 | $5.16 |
| 5.22.4 to 5.43 | 86 | 84 | $5.47 |

No rule was refused; three demands are missing (5.2.1, 5.28.1, 5.42). Two clauses that an earlier reader had lost by accepting a planted error, 5.2.1A.4 and 5.2.5.3, are now read.

**Repair of the 43 clauses with remarks**, by one author on Opus 5.6, for **$9.00**: 40 clauses of 29.244 clause 8 and 23.501 5.8, and three of 29.244 clause 5. One new rule, `fieldsNeedTheirFlag`, answers the demand that came back under 18 clauses: no octets after the last field that a flag announces, unless the sender follows a later release. The general definitions stayed as they were, so 57 readings of a rule lapsed out of 2,889, each for a correction. One refusal was turned down (`dhcpv4TakesTheAddressOut`), and another reader must decide.

Two captures contradict a new rule, `assignedFteidHasTheAddressesAsked` (8.2.3): the SMF asks for an IPv4 and an IPv6 address and the UPF gives IPv4 alone. The rule stays at the letter of the text, and problem 29.244/169 says why the text may mean something else.

**All that was left of the package**, the same night: 321 clauses in eleven packets, one reader each, on Opus 5.5.

| Part | Clauses | Without remark | Cost |
|---|---|---|---|
| 29.244, three packets | 246 | 231 | $13.19 |
| 23.527 | 36 | 30 | $3.21 |
| 23.501 5.8, repaired clauses | 10 | 6 | $2.69 |
| 23.502 4.4 | 11 | 8 | $1.07 |
| 29.281 | 10 | 8 | $1.19 |
| 38.415 | 4 | 1 | $0.80 |
| 38.414 | 2 | 1 | $0.51 |
| 29.244 5.3.4.1 and C.2.1.1, nothing to state | 2 | 2 | $0.51 |

34 clauses have remarks: 6 rules refused and 44 demands missing.

**Second repair**, by one author on Opus 5.6, for **$8.84**: the 34 clauses above. 46 new rules, five corrected, one taken away, no point turned down. Only the six refused rules lapse; two clauses outside the remarks are to be read again because of them (29.244 5.2.4.3 and 29.281 4.2.4).

**Final reading** of the clauses of the second repair, by seven new readers on Opus 5.5, for **$9.62**: 37 clauses, 19 without remark. The package stands at 911 clauses accepted of 931, and two more that ask for nothing. The other 18 have 7 rules refused and 23 demands missing. Most of these demands are new: the reader before did not list them. On clauses of prose, two readers do not see the same gaps.

**Third repair**, by the same author, for **$4.75**: the seven refused rules corrected, 16 new rules, six remarks turned down with their reason. These clauses wait for a reading, with five others that a corrected rule touches (23.527 6.6.3 and 6.7.1, and 29.244 5.4.15.1 to 5.4.15.3).

2027-01-01, three short readings of the clauses repaired last, **$3.61**: none of the 6 clauses is accepted whole. In 23.501 and 29.281 nearly every rule is accepted and one to three demands are missing; 23.502 4.4.4, the pause of charging, has two rules refused and ten demands missing. They go in one last repair with the leftovers of the other packages.

**Common repair of the leftovers**, 2027-01-01, by an author on Opus 5.6, for **$9.60**: 82 remarks on 23.501, 23.502, 23.527, 29.244, 29.281, 38.323, 37.324, 38.321, 38.413, 29.509 and 29.511, all settled, one turned down (38.321 5.1.4, the window after the preamble of an LTM candidate cell, 38.321/26). 41 new rules, not read yet.

**Readings given back, 2 January 2027.** Four clauses added to the list of sources of three general rules, for the elements found again, ended the readings of 276 clauses, although no demand had changed. The digest of a rule counted the clauses that it cites; a reader sees only the one at hand and the number of the others. The digest no longer counts them, and each reading was carried over on proof: today's text of the rule, with the list that it has or had in an earlier commit, gives back exactly the digest of the reading. 745 readings of a rule came back in all packages, 48 of rules that really changed did not.
