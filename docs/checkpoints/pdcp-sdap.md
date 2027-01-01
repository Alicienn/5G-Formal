# Package 2: `pdcp-sdap` (38.323, 37.324)

Protocol, written on 2026-12-29 before any rule. Results go below the line at the end. Same as [package 1](rlc.md), with the changes that it led to.

- **Clauses**: those that `python tools/plan.py show pdcp-sdap` counts, and the formats, parameters, variables, constants and timers without a duty word.
- **Author**: one Opus 5.6 agent, in a copy of the repository without the checkpoint of package 1, with the prompt below.
- **Readers**: new Opus 5.6 agents, several related clauses each, one planted error in each clause, with the question on what a condition excludes.
- **Repair**: a new author, with the list of defects. Each demand reported missing gets an answer: a new rule, a clause added to a rule, or the reason why the text does not ask it. Then one more reading of what changed. What is still refused stays refused.
- **Safety filter**: a reader stopped by it is not launched again, and its packet is not reworded, cut differently, or given to another model. Its clauses stay `written`.
- **Checkpoint**: all 28 official tests, translated by an agent that sees no rule, frozen before the run, and the 18 of package 1 again.
- **Question put to the tests**: of the clauses accepted by a reader and cited by a test, how many hide an error? Package 1: 2 of 12, before the new question. The threshold stays 10 %.
- **Cost**: by phase, as for package 1. $0.54 a clause to compare with.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely TS 38.323 (NR PDCP) and TS 37.324 (SDAP): the clauses that `python tools/plan.py show pdcp-sdap` counts, and also every other clause from 4.2 on, normative annexes included, that says something an entity could respect or break, the formats, parameters, variables, constants and timers included. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. Choose the types, the grouping and the files yourself; `FiveG/NrRlc/`, the layer below, is an example of the form and may be reused. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches of a protocol must read one common vocabulary of events (PDUs, and what happens inside an entity), defined and documented in one file, `FiveG/NrPdcp/Events.lean` and `FiveG/Sdap/Events.lean`, that someone who never sees the rules can use to write down any course of events. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results

## Writing

Done on 2026-12-29 by one agent: 341 rules for 38.323 and 58 for 37.324, in 23 subjects, all proved, no open pair. $17.92, $0.14 a counted clause (package 1: $10.88, $0.17).

The author says that every rule is at work in at least one of its scenarios, and that it found no demand missing. This is its own reading: it does not count.

Not expressed, by its own account: at most half of the SN space in flight and the minimizing of SN gaps (38.323 5.2.1, notes), the choices left to the UE, the content of a DEFLATE stream and of the UDC dictionary (5.14).

## First reading

129 clauses that carry rules, 13 packets, one new Opus 5.6 reader each, with the question on what a condition excludes.

- **Seven readers of 13 were stopped by the model's safety filter** (category "cryptanalysis") on their first message. As the protocol says, they were not launched again, nor their packets reworded, cut differently, or read by another model or by the coordinator. Their 73 clauses have no reading and stay `written`: 38.323 4.2 to 4.4, 5.1.1, 5.1.3 to 5.1.5, 5.2, 5.3, 5.6, 5.11, 5.14 to 5.17, 6.1, 6.2, 6.3.14 to 6.3.16 and 7, and 37.324 5.3 to 5.5 and 6. The packet on ciphering and integrity was read to the end.
- 5.7.1 was not given to a reader: the examples of its two rules refuse no planted error. To be repaired.
- The six other readers took 55 clauses. **54 of 55 planted errors found.** The one accepted, in 37.324 4.3.1, had changed the kind of bearer in the condition of `deliversPlain`, and what came out is true of the other kind. The failure is counted, and the reading of this clause thrown away. It is a fault of the way errors are planted: Lean shows that the rule has changed, not that it has become false.
- On the 54 clauses left: 315 pairs of a rule and a clause accepted of 325, 44 demands missing, and **24 clauses accepted**. The ten refusals: one wrong rule (`resubmitsBeforeNew`, refused for two clauses, calls a breach the first transmission of an SDU that 5.1.2 orders), rules that leave out a condition of the text (`rohcDecompresses`, `rohcNewFlow`, `ehcNewFlow`, `targetStaysInIr`, `mayNotCompress`), and rules cited for a clause that does not ask for them (`storesUplinkRule`, `storesSidelinkRule`, `defaultHasUplinkHeader`).
- $5.80, $0.11 a clause read.

The tool was too kind: a clause of which the reader had refused a rule still counted as accepted when nothing was missing. Corrected in `tools/status.py`, with a test. Four clauses of this reading were concerned, and none before.

Order of what follows, decided before the tests are run: the tests come before any repair. So they judge the rules that the readers accepted, unchanged, and one repair takes the defects of both.

## The 28 official tests, before any repair

Translated for $5.22 ($0.19 a test) by an agent that saw the vocabulary and no rule; not stopped by the safety filter. Frozen in a commit, then run once against the 399 rules as they were read (SHA-256 `61e6c2a0…`). The run takes 45 seconds, and every pair of a rule and a test has an answer.

| | Package 2 | Package 1, before repair |
|---|---|---|
| Expected courses that break no obligation | 24 of 28 | 17 of 18 |
| Tests that put at work a rule of a clause they cite | 26 of 28 | 18 of 18 |
| Forbidden courses that break an obligation | **111 of 113** | 84 of 91 |

**The four expected courses refused** have two causes:

- 7.1.3.5.5, `toPrimary`: an error of ours. RRC can activate duplication in a reconfiguration (38.331, `duplicationState`); our state only follows the MAC. No reader had finished the clauses concerned, 5.2.1 and 5.11.1.
- 7.1.3.6.4, 7.1.3.6.6 and 7.1.3.6.7, `udcSaysReset`: the text can be read in two ways. We ask for FR = 1 after any reset of the UDC buffer, as the table of B.2.2.2 can be read. The tests expect FR = 0 after the reset of a re-establishment; so they read "reset procedure" in B.1 as that of 5.14.7, started by a checksum error only. A rule must not oblige more than the text surely does.

**The two forbidden courses that nothing objects to**, 7.1.3.6.8 and 7.1.3.6.9, are one fault: the UE sends the first packet uncompressed. A note of B.1 allows this when the data rate is too high, and the course does not tell the rate. No rule is missing.

The two tests without a cited rule at work cite nothing that our rules name: 7.1.3.2.6 only cites clauses of LTE, and 7.1.3.5.7 cites 5.12 as a whole, where our rules cite its subclauses.

**The threshold.** Four clauses accepted by a reader are cited by a test (5.4.1, 5.4.2, 6.3.5, B.2.1), and six more are under a clause cited as a whole (5.12.2, 5.12.3, 5.12.5, 5.12.6.2, B.2.2.2, B.2.2.3). The tests find something in one, B.2.2.2, and it is the ambiguity above. That is 1 of 10 at most, not more than one in ten: the method stays. Ten clauses are few, and this does not show that the new question made the difference with package 1.

## Repair

$9.07, one new author, with the list of the readers' defects and the two kinds of disagreement with the tests, not named as tests. 750 rules in the library, 414 for this package (15 more), all proved, no open pair.

- Every defect got an answer: a rule corrected or added, or a clause added to or taken from the sources of a rule. For two, part of the demand was declined, because no text states it: what the sender writes in FR and Checksum when FU is 0, and the decoding of DEFLATE beyond what the course says.
- Looking for the same kinds in the clauses that no one had read, the author found six more, mostly rules that refused what another clause allows (a PDU stored before it is decompressed, a PDU sent again without being processed again).
- `udcSaysReset` now obliges only after the reset procedure of 5.14.7. FR after the reset of a re-establishment is not judged: the text can be read in two ways.

The same frozen translations, run again:

| | Before | After |
|---|---|---|
| Expected courses that break no obligation | 24 of 28 | 28 of 28 |
| Forbidden courses that break an obligation | 111 of 113 | 111 of 113 |
| Package 1: expected, forbidden | 17 of 18, 90 of 91 | 17 of 18, 90 of 91 |

This shows that the repair works on known errors, not that the rules are complete. Some new rules judge only when the course says what happened (the calculated MAC-I, the ROHC CID, the session ID, the content of a UDC block): a course that does not say it breaks nothing.

## Second reading, first attempt: none

The six packets that had been read to the end the first time (56 clauses, with 5.7.1) went to six new Opus 5.6 readers, same groups, same prompt. **All six were stopped by the model's safety filter** (category "cryptanalysis") on their first message. None was launched again, nor its packet reworded, cut differently, or read by another model or by the coordinator.

The repair had changed the state that the rules share, so all the first readings have lapsed. **No clause of this package has a valid independent reading: 129 of 129 stay `written`.** The rules are proved, free of conflicts, and hold against the 28 official tests; nobody independent has compared them, as they are now, with the text.

## Second reading, by Opus 5.5

This departs from the protocol above, which kept blocked clauses from any other model: the owner of the project then chose another model for the blocked readings, one of the options the notice of the filter gives. Opus 5.5 readers took all thirteen packets, 129 clauses. **None was stopped.** Differences with the earlier readings: each reader was a new session, not a subagent, opened with a short neutral note (use only the files named, write only the answers); one session read one packet, and four sessions read three packets each, one after the other, to pay for fewer starts.

| | Clauses | Planted errors caught | Rules accepted (rule and clause) | Demands said missing | Clauses fully accepted |
|---|---|---|---|---|---|
| 38.323 | 96 | 93 | 640 of 645 | 22 | 74 |
| 37.324 | 33 | 30 | 116 of 116 | 2 | 28 |

- **The six accepted planted errors** (38.323: 5.6, 5.7.2, 5.14.6; 37.324: 4.2.2, 5.2.2, 6.2.2.1) all changed when a rule applies, never what it demands. The changed rule can then still be true: a PDU without a header is delivered whole for a multicast bearer too. They are counted as failures, and these six clauses are still to be read. The program now puts the error in the demand.
- **Five refusals.** Four are rules whose only source is a note (`rohcNewFlow`, `targetStaysInIr`, `ehcNewFlow`, `rxDelivIsPositive`). The fifth, `bufferFilledWithZeros`, is said to forget the standard dictionary.
- **24 demands said missing**, fewer once repetitions are set aside: five are the same one, the reserved bits of a control PDU. They have not been sorted yet, so some may be wrong.

The 28 official tests all pass on these same rules, so what the readers report is not something those tests showed.

## Cost by phase

| Phase | Price | Share |
|---|---|---|
| Writing | $17.92 | 34 % |
| First reading (6 of 13 readers finished) | $5.80 | 11 % |
| Translation of the tests | $5.22 | 10 % |
| Repair | $9.07 | 17 % |
| Second reading (Opus 5.5, 129 clauses) | $15.22 | 29 % |
| **Total** | **$53.23, $0.41 a clause** | |

Package 1: $34.58, $0.54 a clause. The time of the coordinator is in neither. Writing and repair are 51 %. Opening a session cost $0.67 of the $1.49 of the first packet; reading three packets in a session shares it.

## What package 2 says about the method

- One repair, after both the reading and the tests, instead of two: cheaper, and it answered both lists.
- Stating what a condition excludes, asked of the author from the start: 111 of 113 forbidden courses caught before any repair, against 84 of 91. The tests and the protocol differ, so this is a sign, not a measure.
- **The independent reading no longer works with Opus 5.6.** Over the two packages 21 Opus readers of 32 were stopped: 8 of 13 for RLC, 13 of 19 here. With Opus 5.5 none of the five sessions was stopped, on the same clauses.

## Reading of 2026-12-31

One new reader on Opus 5.5 read 44 clauses of 38.323 that had no valid reading, for **$4.16**: 38 without remark. **114 of the package's 129 clauses are accepted**, up from 76. Not read here: 37.324 (seven clauses), and two clauses of 38.323 with older remarks.

For the next repair:

- 4.4: the receiving side decompresses UDC.
- 5.1.5: `reconfigurationKeepsTimers` and `reconfigurationKeepsVariables` rest only on a note of the running text, which asks for nothing.
- 5.14.1: the UDC block should end on a byte boundary, by the flush that the text names.
- 5.14.6: what the standard dictionary contains, and not only its length.
- 5.17: no second indication while the remaining time is already under the threshold.
- B.1: `mayNotCompress` rests only on a note; and no use of the checksum when the flag says that it is absent.

**Repair**, by a new author on Opus 5.6, for **$4.62**, with one demand of 29.531 (6.1.6.2.2): eight new rules; three rules removed, which rested only on notes. The remarks on 37.324 were already answered by newer rules. Turned down: 38.323 5.15, since a DAPS bearer has no primary RLC entity (38.323/16), and the PLMN ID of 29.531 5.2.2.2.3 and 5.2.2.2.4, where the table is the more exact (29.531/3 and 29.531/4). No accepted reading lapses, but the clauses whose rules changed wait for a reading.

**Third reading**, 2027-01-01, after the same repair as RLC: 4 of 8 clauses without remark, **$1.53**. One demand is missing in each of 5.1.5, 5.2.1, 5.14.3 and B.2.2.2; the last is arguable, since B.1 speaks only of the reset procedure.

37.324, the same day: 5 of 7 clauses without remark, **$0.71**. The two refusals are right: a multicast bearer of a PDU session could carry a header, and an entity that never informs NAS was not seen.
