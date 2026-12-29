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
