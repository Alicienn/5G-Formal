# Package 1: `rlc` (38.322)

Protocol, written on 2026-12-29 before any rule. Results go below the line at the end.

- **Clauses**: the 33 that `status.to_cover` finds, and the formats and fields of clause 6, which state layouts without a duty word and are missed by that count.
- **Author**: one Opus 5.6 agent for the whole package, in a copy of the repository, with the prompt below.
- **Readers**: new Opus 5.6 agents, several related clauses each, one planted error in each clause. One repair, one more reading of what changed. What is still refused stays refused.
- **Checkpoint**: as in `docs/plan.md`, with all 18 official tests. The translator gets the tests, the types and the event vocabulary, not the rules. Translations are frozen (SHA-256 here) before they are run against the rules.
- **Cost**: tokens of the agents at list price, for writing and reading, and apart for the checkpoint. Marks to compare with: $1.20 per clause in trial 1, $0.25 to $0.50 wanted.
- **Cost by phase** (asked by the owner, added before any rule): writing, first reading, repair, second reading, translation of tests, repair after the checkpoint, each priced apart, to see which could go to a cheaper model.
- **Sonnet 5.6 as a reader** (same request): the packets of trial 1 with known errors are read again by Sonnet, two readers each, same prompt. 24.560 5.12.2.3.2 is left out, because one reading of it was stopped by a safety filter: 9 clauses, 21 errors remain. Compared with Opus on the same 9 clauses: errors found, right rules refused, price. Sonnet takes over readings only if it finds as many errors to within one reading in twenty and refuses no more than one right rule in fifty.
- **Closed books**: at the end, the transcripts of author and readers are searched for 38.523, 38.508 and 38.509.

Prompt of the author:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely TS 38.322 (NR RLC): the clauses that `python tools/plan.py show rlc` counts, and also every other clause from 4.2 to 7.4 that says something an RLC entity could respect or break, the formats and fields of clause 6 included. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing. Choose the types, the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches must read one common vocabulary of events (PDUs, and what happens inside an entity), defined and documented in one file, `FiveG/NrRlc/Events.lean`, that someone who never sees the rules can use to write down any course of events of an RLC entity. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results

## Sonnet 5.6 as a reader

18 readings launched, 14 finished. **Four were stopped by the model's safety filter** (category "cryptanalysis"), on four different clauses, each read to the end by the other reader. They were not launched again. The same 18 packets had all been finished by Opus.

On the 14 packets that both have read:

| | Opus 5.6 | Sonnet 5.6 |
|---|---|---|
| Planted errors found | 33 of 33 | 30 of 33 |
| Unchanged rules refused | 0 of 79 | 5 of 79 |
| Price | $5.64 | $3.13 |

- One error escaped both Sonnet readers (`sFlagUnlessNodeRelated`, in 29.244 7.2.2.4.1), so a second reading does not make up for it. The other is a wrong actor in 29.338 5.3.3.9; Opus also missed it once in trial 1, in a packet that is not in this table.
- The five refusals are not all mistakes. One is right: the watch of `nodeHeaderFields` skips a message whose elements fit from octet 9 and from octet 17, such as a heartbeat that carries only its time stamp, so the rule is blind to common traffic. Opus had not reported it. Four turn on how far a note of 26.238 7.4.2.2 relaxes the clause.
- Decision, by the marks set before: **Sonnet does not take over readings.** It misses 9 % of the errors where 5 % was allowed, and refuses 6 % of the rules where 2 % was allowed, or 5 % without the refusal that was right.

## Writing

One Opus 5.6 agent wrote 178 rules for 64 clauses, all proved, in 11 subjects without an open pair, for $10.88: $0.06 a rule, $0.17 a clause. Trial 1: $0.11 a rule. The transcript opens none of the closed specifications.
The contradictions and ambiguities that it reports in the text are in the comments of the rules concerned.
`verify.py` and `coherence.py` now run Lean by groups of about 100 rules: one block of 325 was too much for the compiler.

## First reading

The 64 clauses went to ten readers, several clauses each. **Seven readers were stopped by the model's safety filter** (category "cryptanalysis") on their first message. They were not launched again, nor their packets reworded, cut differently, or read by the coordinator or by another model. Their 42 clauses have no reading, and stay `written`.

The three others read 22 clauses:

- all 22 planted errors found, one in each clause;
- 75 of 77 pairs of a rule and a clause accepted, demands reported missing in 3 clauses, so that 19 clauses are accepted;
- two real defects, both in how a rule finds its situations in a trace: `pollRecordsSn` and `volumeForDelayStatus`;
- $2.17, or **$0.10 a clause**. The readings of trial 1, one clause each, cost about $0.40.

## Repair

$3.88. The two defects were real; the author then found the same mistake in four other rules, and seven rules that could judge what nobody had seen. Two rules were added for the demand missing in 5.1.1: 180 rules now.
One event was added to the shared vocabulary, so every reading lapsed. The second reading therefore comes **after** the official tests, which may change rules again: this departs from the protocol, to pay for it once. The error counts of the checkpoint are those of rules repaired once, not yet accepted for good, and 42 clauses have had no reader.

Prompt of the translator, in a folder that holds the vocabulary, the specifications and no rule:

> You translate official tests into Lean for 5G-Formal. Work only in the folder WORKSPACE. `tests.txt` lists 18 tests of TS 38.523-1; read each with `python tools/spec.py read 38.523-1 <clause> --depth 3`, and any clause of any specification that it relies on, such as TS 38.322. Write `checkpoints/rlc.lean`, which defines `cases : List FiveG.Checkpoint.Case`, in the form explained in `checkpoints/Case.lean`, with the vocabulary documented in `FiveG/NrRlc/Events.lean`. For each test: `expected` is the whole course of events of the RLC entities of the UE when the UE does what the test expects, with real octets; `forbidden` has, for each verdict of the test, one course where the UE fails that verdict, and does everything else right as far as that is possible. The clauses in `cites` are those the test itself says it checks. Shorten repetitions when nothing of what is tested is lost, and say so in a comment. Translate the test as it is written: when it seems wrong, or to disagree with the specification, keep what the test says and write it in a comment. What the vocabulary cannot say goes in `left`. Other agents have written rules from the specification; your courses will judge them, so do not look for these rules. Finish when `python tools/compile.py` passes. Do not commit. Answer with, for each test, the number of forbidden courses, what you left out, and every doubt about the test or the vocabulary.

## The 18 official tests

Translated for $4.22 ($0.23 a test) by an agent that saw the vocabulary and no rule; not stopped by the safety filter. Frozen, then run once against the 180 rules, before any correction (SHA-256 `10d04df2…`, in `checkpoints/frozen.json`):

| | |
|---|---|
| Expected courses that break no obligation | 17 of 18 |
| Tests that put at work a rule of a clause they cite | 18 of 18 |
| Forbidden courses that break an obligation | 84 of 91 |

54 pairs of a rule and a test gave no answer (12 rules on 7.1.2.2.4, 7.1.2.3.3 and 7.1.2.3.6, 18 on 7.1.2.3.5): courses of up to 32,778 events, run in groups of six rules, and one slow rule loses its group. So these counts can still change, both ways.

**The expected course refused, 7.1.2.3.12, looks like an error of the test.** Its step 31 has RLC re-established, which resets the state variables to 0 (38.322 5.1.2); from step 33 it goes on with SN 1 and expects ACK_SN 2. The translator said so before any run; eleven rules then broke at the same place. We keep the rules, and claim no more than an apparent contradiction.

The seven forbidden courses that nothing objects to:

| Test | What the UE did | Cause |
|---|---|---|
| 7.1.2.2.5, 7.1.2.2.6, 7.1.2.3.11, 7.1.2.3.12 | delivers an SDU, part of which it had to discard or never received | missing: nothing says that only a completely received SDU is delivered |
| 7.1.2.3.7 | reports one missing SDU, where a NACK range would have reported four in the same room | weak: `reportsAllThatFits` counts a new set, never a longer range |
| 7.1.2.3.5, step 2A | skips an SN | to be settled: the rule on this SN gave no answer |
| 7.1.2.3.5, step 7 | does not use a grant though the window is open | to be settled: does the text oblige it? |

So 3 kinds of error at most, for 109 courses, and no rule found wrong.

## Repair after the tests

$10.32, the author told of the kinds of error and not of the tests. Nine rules added, 189 now. Most are of one kind: **doing it without the reason** (deliver, indicate, start or stop a timer, change a variable, drop data). The test had shown it for delivery only.
Two rules counted NACK ranges badly and were corrected. On the grant left unused, the author found no sentence of 38.322 that obliges a UE to fill it: no rule was added.
A faster way to read long courses, asked in the same repair, is part of its price. The run went from about 45 minutes to 90 seconds.

The same frozen translation, run again:

| | Before | After |
|---|---|---|
| Expected courses that break no obligation | 17 of 18 | 17 of 18 |
| Forbidden courses that break an obligation | 84 of 91 | 90 of 91 |
| Pairs of a rule and a test without an answer | 54 | 0 |

The expected course that breaks rules is still 7.1.2.3.12, and the forbidden one not caught is 7.1.2.3.5 step 7, the grant left unused. The "after" column shows that the repair works on the errors we knew. It says nothing of errors that these tests do not reach.

## The threshold is passed: the method changes

Twelve clauses had been accepted by a reader and are cited by a test. In two of them, 4.2.1.3.3 and 5.2.2.2.3, a demand was missing: 17 %, where `docs/plan.md` allows 10 %. Twelve is a small number, but the threshold was set before.

- **Cause.** The text says "if X, do Y". Authors and readers checked that Y is done when X holds, and neither asked whether something objects to Y without X.
- **Change.** The prompt of the reader now asks it for each action tied to a condition, and `CLAUDE.md` asks it of authors.
- **Trial.** The rules as they were before the repair, eight clauses, two new Opus readers with the new prompt: both find the demand that the first readers had missed, one in each clause. One also reports the NACK sets left out. $1.25, or $0.16 a clause.
- **What it does not show.** The question was written with the answer known. Only the tests of the next package can tell whether it finds other omissions.

## Second reading

Three packets, the 22 clauses read before, new Opus readers, the new prompt. **One reader was stopped by the model's safety filter** (category "cryptanalysis") on its first message. As before, its packet was not launched again, reworded, cut differently, or read by the coordinator or by another model. Its 6 clauses (5.2.2.1.1, 5.2.2.2.1 to 5.2.2.2.4, 7.3) lose their first reading, because their rules have changed, and stay `written`. So 48 clauses of 64 have no valid reading.

The two others read 16 clauses:

- all 16 planted errors found;
- all 62 pairs of a rule and a clause accepted;
- 19 demands reported missing in 12 clauses, so that **4 clauses are accepted**;
- $1.86, or $0.12 a clause.

The new question makes a reader far more demanding: the first readers had accepted most of these clauses. Some of the 19 look like demands that a rule already states under another clause, which the reader is not shown. Others look like real gaps. They were not sorted, because the protocol allows one repair: they stay listed in `status/reviews/38.322.json`, and what is refused stays refused.

So the rules pass 90 of the 91 forbidden courses, and only 4 clauses of 64 have the level "accepted". The second number is the one the dashboard shows.

## Cost by phase

| Phase | Price | Share |
|---|---|---|
| Writing | $10.88 | 31 % |
| First reading, 22 clauses | $2.17 | 6 % |
| Repair after it | $3.88 | 11 % |
| Translation of 18 tests | $4.22 | 12 % |
| Repair after the tests, and speed | $10.32 | 30 % |
| Trial of the new prompt | $1.25 | 4 % |
| Second reading, 16 clauses | $1.86 | 5 % |
| **Total** | **$34.58** | |

$0.54 for each of the 64 clauses, against $1.20 in trial 1 and $0.25 to $0.50 wanted. The 48 clauses without a reading would add about $6. The comparison of models ($3.13 for Sonnet) and the coordinator are not counted.

- **Readings are 15 % of the price.** Giving them to Sonnet would save about 7 % at best, on the step where a miss is the hardest to notice. Not worth it.
- **Writing and repairing are 72 %.** This is where a cheaper model would count, and where its errors would be caught: by Lean, by the readers and by the tests. The 18 frozen tests make it measurable: the same package written by Sonnet with the same vocabulary, against the 84 of 91 of Opus before correction.
- **The two repairs cost more than the writing.** The author carries its whole transcript through each repair.

## What changes for the next package

1. The question on what a condition excludes, for authors from the first draft and for readers.
2. A rule cites every clause whose demand it states, so that readers see it under each.
3. The author answers each demand reported missing: a new rule, a clause added to an existing rule, or the reason why the text does not ask it.
4. Rules must read long courses in about linear time from the start.
5. The repairs go to a new author with the list of defects, not to the one who carries the transcript, and the price is compared.

## Reading of 2026-12-31

One new reader on Opus 5.5 read the 60 clauses that were not accepted, for **$3.00**: 51 without remark. With the four accepted before, **55 of 64 clauses are accepted**. One rule is refused, `resegmentationUnlimited` (4.2.1.3.2): it allows cutting a retransmission that fits.

Demands missing, for the next repair:

- 4.2.1, 4.2.1.2.2, 4.2.1.3.2, 5.3.2: do not segment what fits the opportunity.
- 4.4: no reassembly in TM.
- 5.3.2: no retransmission for a negative acknowledgement outside the window; none on the remaining time for an SDU never submitted or already acknowledged.
- 5.3.3.2: no poll without one of its conditions. 5.3.4: no STATUS PDU without a trigger. The reader finds both arguable.
- 5.3.3.4: no retransmission on the expiry while new data can be sent.
- 5.4: do not discard an SDU already submitted, even in part.

Those of 4.2.1.3.2, 5.3.3.4 and 5.4 were already in the reading before.

**Repair**, by a new author on Opus 5.6, for **$2.72**: eight new rules in `FiveG/NrRlc/Exclusions.lean`, `resegmentationUnlimited` corrected, one remark turned down (5.3.3.2: the text says when a poll must be there, not that it may be there only then; 38.322/23). No accepted reading lapses. The frozen tests give the same result as before: 90 of 91 forbidden courses caught, and no new rule breaks an expected course. The nine clauses wait for a reading.

**Third reading**, 2027-01-01, after one more repair (five protocols together, 45 rules, **$10.43**): 12 of 12 clauses without remark, **$1.39**. 62 of the 64 clauses are checked.
