# Order of work, and checkpoints

The packages are in `plan/packages.json`, in order; `python tools/plan.py show` gives their sizes and progress. Written on 2026-12-29, before the first package.

## Order

1. What a package leans on comes before it, as far as the citations between specifications allow.
2. Between equals, the one with the most official tests for its size comes first.
3. The first one is small, because nobody knows yet what a checkpoint costs or finds.

A package says **what gets finished, not what may be read or written**. The specifications lean on each other in circles, so no order cuts them cleanly. When a rule needs a clause of a later package, write that clause now, in full, and it is done for later.

The first three packages are firm. The order of the others is looked at again at every checkpoint, with what was learnt.

## What the official tests are

3GPP publishes tests for the **phone** (38.523-1, 37.571-2, 34.229-5, and the SIM card), and security tests for network functions (33.117, 33.51x). Each test of 38.523-1 gives the clauses that it checks, a sequence of messages, and what makes the phone pass or fail.

There is no 3GPP protocol test for PFCP, NGAP, F1, Xn or the services of the core. There, a checkpoint uses what is left, and is weaker: captures of two independent implementations, broken requests sent to them on purpose, and the flows of 23.502 as expected behaviour.

## The tests stay closed

Whoever writes or reviews rules must not open the conformance tests or the reserved security tests (`reserved` in `plan/packages.json`) before the checkpoint. Otherwise the tests check nothing: the rules would have been written to pass them. At the checkpoint, the transcripts of the authors and readers are searched for these numbers, and what is found is reported.

## Checkpoint

It starts when every clause of the package is accepted by a reader.

1. **Choose.** `python tools/plan.py draw <package> 50`: all the tests, or 50 drawn with a fixed seed.
2. **Translate.** A new agent, who sees the tests and the types of the library but not its rules, writes each test in Lean as situations: the expected behaviour, and for each verdict the behaviour that must fail.
3. **Run.** The expected behaviour must break no rule and put at work at least one rule of a clause that the test cites. Each behaviour that must fail must break at least one obligation.
4. **Count, before any correction.** Each disagreement gets one cause:
   - `wrong`: the rule says something else than the text;
   - `weak`: the rule lets the forbidden behaviour through;
   - `missing`: no rule covers it;
   - `types`: the library cannot express the situation;
   - `translation`: the test was translated badly;
   - `test`: the test and the clause disagree, or the test is older than the clause.
   The text decides, never the test. A rule is not bent to pass a test.
5. **Repair the kind, not the case.** For each `wrong`, `weak` or `missing`, look for the same mistake in the rest of the library, not only under the test that showed it. What changes is read again.
6. **Hold everything together.** All earlier checkpoints run again: a new package can break an old one.
7. **Report** in `docs/checkpoints/<package>.md`: the counts of step 4, the share of clauses that no test cites, what it cost, and what changes in the method. A disagreement not settled stays listed.

The next package starts when every error of ours is repaired. If the readers had accepted more than one in ten of the tested clauses wrongly, the method changes first.

## What a checkpoint does not show

- **Tests touch few clauses**: 21 of the 33 of `rlc`, 101 of the 624 of `nas-mobility`. The error rate found on tested clauses is only a hint for the others, which were not drawn at random.
- A test checks one path. Passing does not prove that a rule is right elsewhere.
- Tests quote the text that they check, so a text that is ambiguous for us may have been read the same way by their authors.
- Timing and radio measurements often cannot be put in a situation: these tests are counted apart.

## Size and cost, measured on 2026-12-29

49,742 clauses are to cover. The 49,592 of the plan hold 15.6 million words; 845 of them, 234,000 words, have their rules: **1.7% of the clauses, 1.5% of the words**.

| | Words | Expected cost |
|---|---|---|
| Packages 1 to 13: a 5G network that stands alone, its phone, radio and core | 4.6 million | about $6,500 |
| Packages 14 to 24: charging, 4G, voice, location, management, services | 10.9 million | about $15,000 |

The cost is $1.40 a thousand words: $0.83 to write (seven slices, 115,000 words), $0.33 to read (38.304, two readings), and about $0.25, a guess, for repairs, last readings and the check of the problems. It leaves out the checkpoints and the session that leads the work. The slices written so far are mostly procedures; tables of elements and RRC messages may cost more or less.
