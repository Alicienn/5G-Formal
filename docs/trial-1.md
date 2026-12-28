# Trial 1: what a clause costs, and which check finds which error

Written before any rule. Results go below the line at the end; nothing above it changes afterwards.

## Clauses

- **Header**: 29.244 7.2.2.1, 7.2.2.2, 7.2.2.3, 7.2.2.4.1, 7.2.2.4.2.
- **Random**: ten clauses drawn from the 49,440 left to cover outside `later` and the header (sorted by specification, clause, title; Python `random.Random(20261229).sample`):
  37.483 9.2.1.22, 37.483 9.2.1.23, 36.423 9.1.4.11, 36.423 8.7.9.2, 36.322 4.2.1.1.3 (group RAN); 26.238 7.4.2.2, 29.338 5.3.3.9, 24.560 5.12.2.3.2, 24.560 6.8.6.2.7, 29.536 6.1.6.2.13 (group core).

## Who does what

- One author agent per group, in its own copy of the repository, with the prompt below. The random groups are written twice, by Opus 5.6 and by Sonnet 5.6, each unaware of the other. The header is written by Opus 5.6.
- Readers are new Opus 5.6 agents, one per clause, with exactly the prompt of `tools/review.py`.
- One repair by the author after the readers, then one more reading. What is still refused stays refused and is reported.

Author prompt (GROUP is the list of clauses):

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md and README.md first. Formalize completely these clauses: GROUP. The goal is rules that say exactly what the text says, so that an independent reader comparing them with the clause accepts each one and finds no demand missing. Choose the types, the grouping and the files yourself. Put the rules in subjects, give a watch wherever traffic could show the rule, and settle open pairs. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit. Answer with the list of rules by clause, and anything in the text that is ambiguous, contradictory or that you could not express.

## Cost

Tokens from the transcripts of the agents, at list price (cache of 2026-12-10), overhead of starting an agent included. Reported per rule and per clause, header and random apart, by author model. Work of the coordinating session is not included and is said so. Mark to compare with, not a cap: 0.25 to 0.50 dollars per clause, reading and repair included.

## Errors planted

After the readings, on rules that were accepted. A separate agent, who sees the text and the rules but not how the checks work, writes at least 20 wrong versions, each a plausible misreading (condition forgotten, wrong strength, wrong actor, off by one, exception dropped, values swapped...), with its two example situations changed so that Lean still proves it. Each wrong version replaces the right one, one at a time, and goes through every check:

1. Lean and the lint; 2. captures; 3. search for conflicts with the other rules; 4. a new reader, who gets wrong and right versions mixed without being told how many.

Reported: caught by each check, caught by none, and right rules refused by the reader (false alarms). Captures and conflicts can only be judged where a capture or a neighbouring rule exists: the count of such cases is given.

## What this cannot show

Ten clauses give a rough mean, not a precise one. Authors, readers and planter are of the same family. The planted errors are imagined, so they may be easier than real ones: the errors readers find in the first versions are reported beside them.

---

## Changes made on the way

All dated 2026-12-29.

- **Planted error in `tools/review.py`, changed after the first readings.** The program had planted, in two packets, an "error" with the same meaning as the rule (`∃` for `∀` over a single value), and threw away two readers who were right (36.423 9.1.4.11, Sonnet). It now plants only an error that changes the verdict on one of the two examples of the rule. This also makes the planted error easier to see. Reviews made before the change were kept.
- **The Sonnet author of that clause was told what the two discarded readers had refused**, since the program could not record it.
- **Planted misreadings: two readers for each clause instead of one**, decided before any of these readings, because readers had disagreed on an unchanged rule. The reader sees only the wrong version of a rule, never the right one beside it. 24 wrong versions: 12 of the header, 12 of the core group (Opus).
- **Two readings were stopped by a safety filter of the model** and not asked again: the second reading of 36.423 8.7.9.2 (Sonnet), and one of the two planted readings of 24.560 5.12.2.3.2.

## Results: quality

Rules accepted, and clauses where the reader refused nothing and found nothing missing.

| | First reading: rules | clauses | After the one repair: clauses |
|---|---|---|---|
| Header, Opus | 38 of 39 | 4 of 5 | 4 of 5 |
| Random, Opus | 109 of 110 | 9 of 10 | 10 of 10 |
| Random, Sonnet | 120 of 124 | 4 of 10 | 7 of 10, 2 refused, 1 not read |

- Counts are per clause read: a rule that cites two clauses of the header counts twice there.
- For 36.423 9.1.4.11 (Sonnet), the first reading is that of the two discarded readers, who agreed.
- Still refused: 29.244 7.2.2.3 (`sessionSpareIgnored` does not say that the receiver is in the same state both times); Sonnet: 36.423 9.1.4.11 and 37.483 9.2.1.23.
- The four rules refused at the second reading, header and Sonnet together, had all been accepted, unchanged, at the first. **Of 123 rules read more than once without a change, 4 got different verdicts.** One acceptance is therefore not a stable judgement.

## Results: which check finds which error

| Check | Header (12) | Core (12) |
|---|---|---|
| Lean and the lint, rule alone | 0 | 0 |
| Captures | 2 | no capture |
| Proofs of neighbouring rules and scenarios | 5 | 0 |
| Reader | 12 | 12 |

- **Readers: 44 of 45 judgements right on wrong rules, 24 of 24 errors seen by at least one reader. No false alarm in 112 judgements on right rules.** The miss: a wrong actor (29.338 5.3.3.9), seen by the other reader.
- Captures: 10 of the 12 wrong header rules met at least one packet. One of the two catches is on a packet where Open5GS itself departs from the text, so it proves little.
- Neighbouring proofs: the 5 catches are a build that fails, because those proofs were written for the right rule. An author who misreads from the start would have written others. The search for conflicts between rules found none by itself.

## Results: cost

List price, agents only. The coordinating session is not included.

| | Authors, repair included | Readings | Total | Per clause | Per rule |
|---|---|---|---|---|---|
| Header, Opus (5 clauses, 37 rules) | $3.57 | $2.82 | $6.40 | $1.28 | $0.17 |
| Random, Opus (10 clauses, 110 rules) | $7.50 | $4.47 | $11.97 | $1.20 | $0.11 |
| Random, Sonnet (10 clauses, 128 rules) | $4.10 | $5.43 | $9.53 | $0.95 | $0.07 |

Sonnet has in addition $1.26 of readings that were discarded or stopped ($1.08 per clause with them). The planted errors cost $8.72 (writing $1.19, 19 readings $7.53).

**The mark of $0.25 to $0.50 per clause is missed by a factor of 2 to 5.** Sonnet writes for about half the price, but needed more repair and left 3 clauses of 10 unfinished. A reading costs about $0.40 whatever the size of the clause: $0.26 for a single rule.

## What enters the library

The three Opus groups: 147 rules, all proved. 129 are accepted by a reader for every clause that they cite; 17 also cite a clause that nobody has read against them yet, and 1 is refused. 35 are confirmed. `protocolErrorRejected` is contradicted by a capture: Open5GS 2.7.5 accepts requests without a mandatory IE. The rule stays as the text says. The Sonnet versions are not kept.

## Limits

- Ten random clauses, three authors by model: the comparison of the two models is rough.
- Authors, readers and planter are of the same family, and may share a misreading that nobody here sees.
- The planted errors are imagined. Readers may find them easier than the errors of a real author.
- Captures are PFCP only: outside the header, nothing was compared with real traffic.
- Readers could open only the specification of the clause, so values from others (23.040, 29.482, 29.122) were judged from memory. Corrected in `tools/review.py` after the trial, with the answer keys moved out of the folder that readers open.
