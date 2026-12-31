# Trial 2: Sonnet 5.6 and Opus 5.6 as authors, on the same service interface

Protocol, written on 2026-12-31 before the run. Results go below the line at the end.

- **Task**: write all the rules of TS 29.531, the network slice selection service (NSSF), 74 clauses. No rule cites it yet. It is of the same kind as most of the core functions, the biggest package ahead.
- **Two authors, same conditions**: one on Sonnet 5.6, one on Opus 5.6, each new, each with a copy of the repository at the same commit and the same brief, word for word except for the name of the folder. Neither knows of the other nor of the trial.
- **Two readers**, both on Opus 5.5, both new, one for each author's rules, with the usual packet and its planted errors.
- **What is measured**: the price of the writing; the clauses accepted without remark; the rules refused; the demands missing; the price of the reading.
- **Price to finish**: writing, plus reading, plus repair. The repair is not run: it is estimated from the price of a remark in the repairs of the user plane of the same night, the same for both.
- **Decision, set before**: Sonnet takes over the writing of service interfaces if its price to finish is at most 80 % of Opus's, and if it has at most 1.5 times as many remarks per clause. Else Opus keeps writing.
- **Limits**: one run each. Two different readers, who do not find exactly the same things. The two runs share the computer, which changes the time but not the price.
- The rules of Opus are published, whatever the result. Those of Sonnet are measured, then thrown away.

---

## Results, 2026-12-31

| | Opus 5.6 | Sonnet 5.6 |
|---|---|---|
| Writing | $11.94 | $7.83 |
| Rules written | 124 | 215 |
| Reading, Opus 5.5 | $3.47 | $6.33 |
| Clauses read | 81 | 78 |
| Clauses accepted without remark | 78 (96 %) | 64 (82 %) |
| Refusals, a rule counted in each clause | 0 | 10 (8 rules) |
| Demands missing | 3 | 17 |
| Remarks per clause | 0.04 | 0.35 |
| Repair, estimated at $0.17 a remark | $0.51 | $4.59 |
| **Price to finish** | **$15.92** | **$18.75** |

**Opus keeps writing.** Both conditions fail: Sonnet's price to finish is 118 % of Opus's, where 80 % was the most allowed, and it has nine times as many remarks per clause, where 1.5 times was the most allowed.

- Sonnet's writing is 34 % cheaper, but the reading and the repair take back more than it saves.
- The price of a reading varies with the reader. If Sonnet's had cost the same as Opus's, the two prices to finish would be equal: still no gain.
- Sonnet's faults are mostly conditions made too narrow or too wide, and demands of the tables left out. It listed 13 problems of the text in its answer; Opus filed 20 in `problems/problems.json`.
- Two of Opus's three missing demands are open to discussion: the procedure and the table differ on when the PLMN ID of the SUPI is due (29.531/3 and 29.531/4).
- The limits written above hold: one run each, two readers, one kind of specification. The repair is an estimate.

The rules of Opus are published in `FiveG/Nssf/`. Those of Sonnet are not.
