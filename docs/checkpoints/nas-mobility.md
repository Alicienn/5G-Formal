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

## Writing

Done on 2026-12-29 by one agent, not stopped by the safety filter: 436 rules for 5.5.2 and 8.2.12 to 8.2.15, in 18 subjects, all proved, no open pair. The transcript opens no conformance test. Near half of the rules are in 5.5.2.3.2, the list of rejection causes.

**$12.82: $0.71 a clause, $0.74 a thousand words.** The marks were $2.50 if the price followed the clauses and $18 if it followed the words. It follows the words, a little under the price of package 2 ($1.06 a thousand), start of the vocabulary included.

Eleven comments that kept more than 25 words of the text in a row, or nearly, were rephrased at import. No rule was changed.

The author reports, among others:

- **A choice to check, cause #62**: for a rejection in the registration area, the general states conflict with LIMITED-SERVICE. It exempted this case instead of proving a contradiction of the text.
- Several passages of 5.5.2.3.2 can be read in two ways (#3, #6 and #7, #12 and #13, #36, #72, #74, #76). The choices are in the comments of the rules.
- **Pairs are compared only between rules about the same type of situation.** Rules on different causes meet only in the scenarios.
- Changing one act at a time in its scenarios breaks 345 of the 436 rules; the other 91 are held by their own broken example.

No independent reading yet: every clause stays `written`.

# Second slice: service request

Protocol, written on 2026-12-29 before any rule: 24.501 5.6.1 and its messages, 8.2.16 to 8.2.18, 22 clauses and 27,373 words. One Opus 5.6 agent, under the conditions of the first slice. New: it must reuse the vocabulary and the rules of the first slice, and state once what several cases ask alike. At the price of the first slice it would cost about $20; what it costs less is what reuse is worth.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clause 5.6.1 with all its subclauses (service request) and clauses 8.2.16 to 8.2.18 with their subclauses (its messages). The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Nas/` holds the de-registration procedure, with the vocabulary of events that all of NAS shares, `FiveG/Nas/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where a rejection cause asks for the same as in de-registration, extend the rule that exists to this clause instead of writing it again. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

## Writing of the second slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 392 rules cite 5.6.1 and 8.2.16 to 8.2.18, of which 274 are new and 118 are rules of de-registration extended to them. 38 new subjects, all proved, no open pair. The transcript opens no conformance test.

**$20.03: $0.91 a clause, $0.73 a thousand words**, for $20 expected at the price of the first slice. So reuse made fewer rules but did not make the words cheaper: reading the text and settling the pairs cost the same.

**The vocabulary grew, and the fingerprint of all 436 rules of the first slice changed with it.** A reading of them made before would have been lost. Within a package whose vocabulary still grows, a full reading waits for its last slice; until then a sample shows whether the way of writing is right.

At import, two constants got a line that says why they equal a constant of GTP-U; no rule was changed.

By the author's own account, which does not count as a reading:

- about thirty places where the text conflicts with itself or can be read in two ways; they go to `problems/problems.json` once someone else has checked them;
- when the connection is released, a watch cannot tell which of the two requests, SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST, applied;
- the five retries of 5.6.1.7 l) are a recorded fact, not counted from the events;
- no rule sets a priority between two reasons of rejection that hold at once, because the text gives none;
- the slowest watch takes 4.1 s on 30,000 events.

No independent reading yet: every clause stays `written`.

# Third slice: configuration update, paging, notification

Protocol, written on 2026-12-29 before any rule: 24.501 5.4.4, 5.6.2, 5.6.3 and their messages, 8.2.19, 8.2.20, 8.2.23 and 8.2.24, 26 clauses and 18,900 words. One Opus 5.6 agent, under the conditions of the second slice, with the same new sentences in the prompt as NGAP. Expected at the price of the first two slices: $14.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clause 5.4.4 with all its subclauses (generic UE configuration update), clause 5.6.2 (paging) and clause 5.6.3 (notification) with their subclauses, and the clauses of their messages, 8.2.19, 8.2.20, 8.2.23 and 8.2.24 with their subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option, and what a note says asks for nothing. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Nas/` holds de-registration and service request, with the vocabulary of events that all of NAS shares, `FiveG/Nas/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its point 10 matters most: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

## Writing of the third slice

Done on 2026-12-29 by one agent, not stopped by the safety filter: 157 rules cite the 26 clauses, of which 131 are new and 26 are older rules extended to them; 20 new subjects, all proved, no open pair. No command of the transcript names a conformance test or a reserved specification.

**$21.36: $0.82 a clause, $1.13 a thousand words**, for $14 expected. The third slice of NAS is the dearest by words (0.74, 0.73, 1.13), and the second slice of NGAP was dearer than its first too (0.76, 0.88). Two protocols are few, but the price of a slice does not fall as the library grows: **estimates should count $1 a thousand words, not $0.75**.

- The vocabulary grew again: 710 fingerprints changed, so the sample of NAS read on the same day lapses, as announced.
- Two places where the text contradicts itself are proved as clashes: a CONFIGURATION UPDATE COMMAND that collides with a de-registration (5.4.4.5 c against 5.5.2.2.6), and whether the UE registers before or after the release of the connection (5.4.4.3).
- About forty other places reported as ambiguous or wrong. They go to `problems/problems.json` once someone else has checked them.
- At import: the repairs of the same day to the rules of the service request were merged in, and one proof adapted to them; two comments too close to the text were written again. No other change.
- By the author's own measure, the slowest watch takes 1.8 s on 30,000 events.

No independent reading yet: every clause stays `written`.

**Problems of the text**: an Opus 5.5 session that had not written the rules checked the reports for **$3.61**: 25 confirmed, 6 rejected, and 5 more found, not checked by anyone else. 24.501/64 to 24.501/99. Held against our rules, the rejections ask for no change: in each case the rule already follows the reading that the checker found in the text.

# Fourth slice: security mode, identification, status, slice authentication, errors

Protocol, written on 2026-12-29 before any rule: 24.501 5.4.2, 5.4.3, 5.4.6, 5.4.7 and 7 with their messages, about 13,000 words. One Opus 5.6 agent, under the conditions of the third slice, with points 11 to 13 of `docs/writing.md` new. Expected at $0.85 a thousand words: $11.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clause 5.4.2 (security mode control), 5.4.3 (identification), 5.4.6 (5GMM status), 5.4.7 (network slice-specific authentication and authorization) and clause 7 (unknown, unforeseen and erroneous protocol data) with all their subclauses, and the clauses of their messages, 8.2.21, 8.2.22, 8.2.25 to 8.2.29 and 8.2.31 to 8.2.33 with their subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Nas/` holds de-registration, service request, configuration update, paging and notification, with the vocabulary of events that all of NAS shares, `FiveG/Nas/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points 10 to 13 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

Security mode control, identification, status, slice-specific authentication, clause 7 and their messages were done on 2026-12-29 for **$17.59** against $11 expected: 163 tool calls, 132 minutes, 107 new rules. No forbidden source was opened. 21 new problems of the text, 24.501/100 to 120.

Three contradictions of the text are proved: a slice-specific authentication command that meets a de-registration is ignored by one clause and answered by the other (5.4.7.2.4 c against 5.5.2.2.6 e), for the two sides of the same case; and 5.4.7.2.3 e asks the network both to abort and to go on.

# Next slice: primary authentication

Protocol, written on 2026-12-29 before any rule: 24.501 5.4.1 and its messages, 8.2.1 to 8.2.5, about 21,400 words. One Opus 5.6 agent, under the conditions of the other slices. Expected at $1 a thousand words: $21.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clause 5.4.1 (primary authentication and key agreement) with all its subclauses, and the clauses of its messages, 8.2.1 to 8.2.5 with their subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Nas/` holds de-registration, service request, configuration update, paging and notification, security mode control, identification, network slice-specific authentication and erroneous messages, with the vocabulary of events that all of NAS shares, `FiveG/Nas/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points 10 to 14 come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

Done on 2026-12-30 for **$17.50** against $21 expected: 167 calls, 95 minutes, 74 new rules, and existing ones extended so that 94 rules cite these clauses. No forbidden source was opened. 19 new problems of the text, 24.501/121 to 139, not checked by anyone else yet.

# Next slice of NAS: transport

Protocol, written on 2026-12-30 before any rule: 24.501 5.4.5 and its messages, 8.2.10 and 8.2.11, about 19,500 words. One Opus 5.6 agent, under the conditions of the other slices. Expected at $0.85 a thousand words: $17.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clause 5.4.5 (NAS transport) with all its subclauses, and the clauses of its messages, 8.2.10 and 8.2.11 with their subclauses. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Nas/` holds authentication, de-registration, service request, configuration update, paging and notification, security mode control, identification, network slice-specific authentication and erroneous messages, with the vocabulary of events that all of NAS shares, `FiveG/Nas/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$20.48** by an agent of Opus 5.5, because the safeguards of Opus 5.6 stopped the first message: 232 calls, 118 minutes, 121 new rules and 4 extended. No forbidden source was opened. The captures of UERANSIM carry UL NAS TRANSPORT, and contradict none of these rules. 6 new problems of the text, 24.501/143 to 148, not checked by anyone else yet.

# Security and access control: 4.4 and 4.5

Protocol, written on 2026-12-30 before any rule: 24.501 4.4 and 4.5, about 24,000 words. One agent of Opus 5.5, in a copy of the repository without the reserved specifications: Opus 5.6 has stopped at the first message of the five last slices. Expected: $20 to $25.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clauses 4.4 (NAS security: contexts, sequence numbers, integrity, ciphering) and 4.5 (unified access control), each with all their subclauses. The session management of clause 6 is written by someone else at the same time. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Nas/` holds authentication, de-registration, service request, configuration update, paging and notification, security mode control, identification, network slice-specific authentication, NAS transport and erroneous messages, with the vocabulary of events that all of NAS shares, `FiveG/Nas/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$20.67** against $20 to $25 expected: 238 calls, 120 minutes, 153 new rules, and 9 older ones that now cite these clauses too. No forbidden source was opened. $0.86 a thousand words. 10 new problems of the text, 24.501/159 to 168; a check confirms 8 of them. The largest is in 4.4.4.3: until the security context is in use the AMF processes only some messages, and then two others also after a failed integrity check. Not expressed: that the phone gives its access identities to the lower layers in RRC inactive, since the text leaves open when.

First reading, 2026-12-30, by a new agent of Opus 5.5: **$3.99**, 28 clauses. 214 of 215 judgements accept the rule, 9 demands are missing, and the 28 planted errors were found. The refusal is right: `updatesAfterCheck` updated the stored count for a message that fails the check.

# What the procedures share: 5.3

Protocol, written on 2026-12-30 before any rule: 24.501 5.3, about 36,300 words. One agent of Opus 5.5, under the conditions of the last slice. Expected: $22 to $32.

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely, in TS 24.501, clause 5.3 with all its subclauses: what the procedures of mobility management share (the N1 NAS signalling connection, the temporary identity, the registration area, the service area restrictions, the periodic update, the timers and the lists that the UE keeps, and the rest). The procedures of session management of clause 6 are written by someone else at the same time. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. An option of the text stays an option. A note of the body asks for nothing; a note under a table that says shall, should or may is stated as a rule. When the text only refers to another clause, state that the other procedure is started or applied, and leave its content to that clause. When several cases of the text ask for the same thing, state it once over the list of cases, not once for each. `FiveG/Nas/` holds authentication, de-registration, service request, configuration update, paging and notification, security mode control, identification, network slice-specific authentication, NAS transport, erroneous messages, the security contexts, access control and, in `FiveG/Nas/Session/`, the general part of session management, with the vocabulary of events that all of NAS shares, `FiveG/Nas/Events.lean`: reuse its types, its readings and its general rules, and extend the vocabulary only by additions, documented there. Where the text asks for the same as in a rule that exists, extend this rule to the clause instead of writing it again. Read `docs/writing.md` before you write; its points from 10 on come from real refusals: when one rule states several cases, check each case, and each value or element that it allows or asks for, against the text. Choose the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. The vocabulary says what each event does to a state that exists already. A watch must read a course of 30,000 events in a few seconds. Put scripts and temporary files in `.cache/tmp/` of your folder. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests or specifications that the plan reserves. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express. Say what a condition or a value means in your own words: no sentence of the text, and never 16 words of it in a row, in a comment or a string. Other builds run on this computer: end a program of your own by its process id, never by name.

Done on 2026-12-30 for **$20.94** against $22 to $32 expected: 416 rules in 14 subjects, 1,062 pairs settled by proofs, $0.58 a thousand words. No forbidden source was opened. The work was cut once, when the computer ran out of memory, and resumed. 4 new problems of the text, 24.501/169 to 172, not checked by anyone else yet. At import, `updatesAfterCheck` was corrected as the reader of 4.4 asked, and four comments that followed the text too closely were reworded.

# General clauses: 4.6 to 4.30

Protocol, written on 2026-12-30 before any rule: 24.501 4.6 to 4.30, about 37,000 words in 73 clauses with text: network slicing, NAS over non-3GPP access, interworking with EPC, non-public networks and the rest, with the 9 demands that the readers of 4.4 and 4.5 found missing. One agent of Opus 5.5, under the same conditions as the slices of 6.4 ([nas-session.md](nas-session.md)). Expected: $18 to $30.

**First reading of a part of 5.3**, 2026-12-30: 5.3.5, 5.3.19 and 5.3.20, 8 clauses, one new agent of Opus 5.5, **$2.08**: every planted error found, 69 of 83 rules accepted, 25 demands named as missing, many of them what a condition excludes ("only if the timer is not running"). The six rules turned the right way in 5.3.5.2 are accepted. One more was still inverted, `transportWhenRestricted`, which `tools/opposites.py` had not listed, and `storesStatusForCause31Or62` looks at the wrong status.

**Repair after this reading**, 2026-12-30, and of 6.2: one agent of Opus 5.5, **$8.33**: the 14 refused rules corrected, 8 new rules, 11 rules restricted to a UE without T3245 or extended, 4 demands left aside because the text excludes nothing there. It read every rule of `Mobility/` and `Session/` that forbids something against its clause and found a third one that was inverted, `noCompressionRenegotiationOtherwise` (6.3.2.2). In all, 17 inverted rules: `tools/opposites.py` found 14.

4.6 to 4.30 done on 2026-12-30 for **$19.02**, $0.51 a thousand words, by an agent of Opus 5.5: 333 rules in `FiveG/Nas/General/`, 8 of them for the demands that the readers of 4.4 and 4.5 had found missing, 386 pairs settled. 3 problems of the text, 24.501/189 to 191.

# Registration: 5.5.1

Protocol, written on 2026-12-30 before any rule: 24.501 5.5.1.1 and 5.5.1.2, the initial registration, about 45,000 words in 10 clauses with text, then 5.5.1.3, the registration for mobility and periodic update, about 59,300 words, by someone who starts from the rules of the first, since the texts repeat each other. One agent of **Opus 5.6** for the first: the user asked for this model again for authors, now that a flagged message switches to Opus 5.5 by itself. Expected: $22 to $32.

5.5.1.1 and 5.5.1.2 done on 2026-12-30 for **$19.43** against $22 to $32 expected, $0.43 a thousand words, by an agent of Opus 5.6: 303 new rules in 11 files, about 175 older ones that now cite these clauses, whose readings lapse. No forbidden source was opened. 28 problems of the text, 24.501/203 to 230, not checked yet. A watch that reads a REGISTRATION REJECT takes 13 seconds on a course with 5,000 of them: to look at if a capture has as many.

**First reading of 5.5.1.2**, 2026-12-30: 9 clauses in one packet, one new agent of Opus 5.5, **$6.47**: the 9 planted errors found, 451 of the 492 pairs of a rule and a clause accepted, 41 refused, 27 demands said to be missing, 4 clauses accepted whole. The author was of Opus 5.6.

- **Most refusals under 5.5.1.2.5 have one cause.** The clause sends some rejects to the abnormal cases of 5.5.1.2.7, for example cause 22 without a usable value of T3346 or cause 72 over 3GPP access. The rules for these causes do not leave them out, so they ask for the normal handling there.
- Three rules on the CAG information list and one on the pending NSSAI lack a condition of 5.5.1.2.4 on what the UE indicated.
- Several refusals are of older rules that hold cases of other clauses as well: the rule may be right and only say more than this clause does. They are to be judged one by one.

Nothing is repaired yet. The author of 5.5.1.3, at work when the reading ended, was given it, so as not to repeat the same omission.

# The definitions of the messages: 8.2 and 8.3

2026-12-30, one author for the messages of 24.501 8.2 and 8.3 that no rule cited yet: **$18.98**, 38 rules, 12 remarks on the text, 24.501/231 to 242, not checked yet. Launched on Opus 5.6, it ran on Opus 5.5 from its first answer; Opus 5.6 took part in the correction.

- **A capture found an error that the proofs could not.** `requestSecurityIes` asked for the 5GMM capability in every REGISTRATION REQUEST, as 8.2.6.3 says when it is read alone. In three captures UERANSIM leaves it out of its first request. The author blamed UERANSIM, but 4.4.6 shows that UERANSIM is right: without a security context a UE sends the cleartext elements only, and the entire message comes in SECURITY MODE COMPLETE. The captures show both.
- The correction is in the reading of the message, so all the rules on REGISTRATION REQUEST and CONTROL PLANE SERVICE REQUEST have it at once. The rule and the captures now agree, with no case left out for that purpose.
- **What to keep from it:** a contradiction with a capture is looked at from the text before the software is blamed.
- One pair is contradictory on purpose, 8.2.7.54.1 against 8.2.7.54.2: see 24.501/231.
- On a course of 30,000 events, a third of them requests, the slowest watch takes 19 seconds.

# The registration for mobility and periodic update: 5.5.1.3

2026-12-30, one author, 59,300 words: **$26.91**, $0.45 a thousand words. Launched on Opus 5.6, it ran on Opus 5.5 from its first answer. 471 rules cite the clause: 162 pairs of a new rule and a clause, 309 of a rule of 5.5.1.2 or of the general clauses that is extended to the update. 6 remarks on the text, 24.501/243 to 248, not checked yet.

- The rules that it extends lose their reading, the initial registration's among them. This was expected: the two texts repeat each other, and a rule for both is read once.
- The author had the reading of 5.5.1.2 while at work, and says that the rejects of an abnormal case are left out by the definition of `registrationRejected`. The repair of 5.5.1.2 has to settle it.
- It names what it did not check again; the same repair takes these points.

# The repair of the initial registration

2026-12-30, one agent on Opus 5.5 for the findings of the reading of 5.5.1.2: 41 refusals and 27 missing demands, **$19.21**. Each point is corrected, stated by a new rule, or turned down because another clause that the rule cites asks for it.

- The main fault was real. Only a comment said that the rules on a reject leave out the abnormal cases; the rules did not. `causeTreated` in `Rejection.lean` now says, cause by cause, when a reject is discarded or abnormal, and every rule on a reject starts from it. The rules on service rejects and de-registration that read a registration reject profit from it too.
- New rules forbid an indication outside its only occasion: `noFeatureUnasked`, `noPolicyUnasked`, `noNsagUnasked`, `capabilitiesWithheld`, `s1AndRacsWithheld`. `replacementInAccept` states the slice replacement in the accept.
- Turned down, to look at in the next reading: the mapped S-NSSAIs, the container of the initial message, 4.6.2.2, 4.6.2.7 and 4.6.2.8, and the result value of 5.5.1.2.4.
- `withIntegrity` and `integrityProtected` are two names of the same fact in different courses.
- The changed rules are to be read again; neither 5.5.1.2 nor 5.5.1.3 has been read since.

# Second reading, clauses 4.4 to 5.5.1.3.5

2027-01-01, four new readers of Opus 5.5, **$42.99**: 156 of 209 clauses without remark. 5.5.1.2.5, the largest, has its 205 rules accepted and one demand missing; its reader gave one reason for all of them, not one each. The mobility and periodic registration (5.5.1.3.4 and 5.5.1.3.5) had never been read: 13 rules refused, 29 demands missing. An author on Opus 5.6 repairs all of it.

**Repair**, the same day, by an author on Opus 5.6, for **$16.84**: the 133 remarks on 24.501, 23.122 and 38.304 are settled, with 92 new rules; two rules that rested only on notes are gone. 88 readings of 61 rules lapse. In 5.5.1.3.4 the text contradicts itself on the inclusion mode over untrusted access (24.501/268).

# What was left of 24.501

2027-01-02, in the night, one author on Opus 5.6, **$20.03**: 281 rules for 171 clauses, the states of the phone, the elements of mobility management over tables, the timers and annex D; 25 problems of the text. 24.501 is written whole. About 300 small clauses of 8.2 had never been read; their packets go out the same night.
