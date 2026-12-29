# Trial: Sonnet 5.6 as an author, on package 1

Protocol, written on 2026-12-29 before the run. Results go below the line at the end. Writing and repairing are more than half of the price of a package, so this is where a cheaper model would count.

- **Task**: write all the rules of TS 38.322 again, 64 clauses, by one Sonnet 5.6 agent.
- **What it gets**: a copy of the repository as it was before package 1, with today's tools and `CLAUDE.md`, and the vocabulary of events `FiveG/NrRlc/Events.lean`, without which the frozen tests could not judge its rules. No rule of packages 1 and 2, no translation of a test, no report, no git history; the conformance tests are taken out of its copy.
- **Judge**: the 18 frozen official tests of package 1 (SHA-256 `10d04df2…`), run once, before any repair.
- **Marks to compare with**, all before repair: Opus 5.6 on the same clauses, 84 forbidden courses caught of 91 and 17 expected courses accepted of 18, for $10.88; Opus 5.6 on package 2, 111 of 113.
- **Decision, set before**: Sonnet takes over writing if it catches at least 84 of 91, accepts at least 16 of the 17 expected courses that Opus's rules accept, and costs at most $6.50. Between 75 and 83 caught, the price of the repairs decides, and it must be measured. Below, Opus keeps writing.
- **Not equal conditions, both in favour of Sonnet**: the vocabulary is given, and `CLAUDE.md` now asks what a condition excludes, which Opus was not told for package 1. The result can rule Sonnet out better than it can prove it equal.
- **What the tests do not see**: they cite 36 of the 64 clauses. Rules that are wrong elsewhere would only show in a reading.
- If the safety filter stops the author, it is not launched again.

Prompt:

> You write Lean rules for 5G-Formal. Work only in the folder WORKSPACE, a copy of the repository; read its CLAUDE.md, README.md and docs/plan.md first. Formalize completely TS 38.322 (NR RLC): the clauses that `python tools/plan.py show rlc` counts, and also every other clause from 4.2 to 7.4 that says something an RLC entity could respect or break, the formats and fields of clause 6 included. The goal is rules that say exactly what the text says, so that an independent reader comparing them with each clause accepts each one and finds no demand missing, neither what must be done nor what a condition excludes. Choose the types, the grouping and the files yourself. Put the rules in subjects, give each rule a watch, and settle open pairs. All watches must read the common vocabulary of events that is already defined and documented in `FiveG/NrRlc/Events.lean`: do not change this file. A watch must read a course of 30,000 events in a few seconds. Finish when `python tools/verify.py` passes. Do not run the review, do not look outside the folder, do not commit, do not open conformance tests. Answer with the list of clauses with the number of rules of each, and anything in the text that is ambiguous, contradictory or that you could not express.

---

# Results

Run on 2026-12-29. The author was not stopped by the safety filter. It wrote 245 rules for 67 clauses, all proved, in 16 subjects, no open pair. Its transcript opens no conformance test and nothing outside its folder, and the vocabulary is unchanged. The frozen translation was run once, before any repair.

| Before any repair | Sonnet 5.6 | Opus 5.6 | Mark | |
|---|---|---|---|---|
| Forbidden courses caught | **87 of 91** | 84 of 91 | 84 | reached |
| Expected courses accepted, of the 17 that Opus's rules accept | **15** | 17 | 16 | missed by one |
| Price of the writing | **$6.60** | $10.88 | $6.50 | missed by $0.10 |

**By the marks set before, Sonnet does not take over writing.** Two of the three are missed, both narrowly. The marks are not moved after the result.

What the numbers hide, for whoever decides next:

- **The two expected courses refused, 7.1.2.3.6 and 7.1.2.3.8, have one cause.** RRC changes a parameter of an entity that exists; the course writes this as a second `configured`, and Sonnet's model starts the entity again from zero. The vocabulary does not say what a second `configured` means. Opus had written the vocabulary and knew; Sonnet had to guess. It guessed wrong, and did not list it among its doubts.
- 7.1.2.3.12, refused by both, is the test that seems to contradict 38.322.
- **The four forbidden courses missed**: two lost retransmissions (7.1.2.3.10, steps 6 and 11), a missing poll on a last retransmission (7.1.2.3.6, step 13), and the unused grant that Opus misses too (7.1.2.3.5, step 7).
- **The saving is 39 %, not half.** Sonnet's tokens cost half as much, but it used more of them. Writing is a third of the price of a package, so the whole would cost about 13 % less, if the repairs cost the same. They have not been measured.
- The conditions favoured Sonnet, as said above: the 87 against 84 does not show that it writes better than Opus under today's instructions, which caught 111 of 113 on package 2.

To correct whatever is decided: `Events.lean` must say what a second `configured` does.
