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
