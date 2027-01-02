# Package 12: `rrc`, first slice: the life of the connection

Protocol, written on 2026-12-30 before any rule. It starts before packages 8 to 11 are finished: it shares no file with the slices of NAS, MAC and the core services that are being written, and NAS, MAC and PDCP, which it speaks to, have their vocabulary.

38.331 has about 196,000 words in clause 5, 37,500 of them on the sidelink. First slice: 4, 5.1, 5.3.1 to 5.3.4, 5.3.6 to 5.3.9, 5.3.11, 5.3.12, 5.3.14 and 5.3.15, about 21,000 words, and the vocabulary for all of RRC. One agent of Opus 5.6, in a copy of the repository without the reserved specifications. Expected: $20 to $30, since the vocabulary is new.

Done on 2026-12-30 for **$65.06** against $20 to $30 expected, $3.10 a thousand words: 230 rules, the vocabulary of RRC, 13 problems of the text, 38.331/1 to 13, not checked yet. No forbidden source was opened, neither by the author nor by its copies. Opus 5.5 did it, after a flagged message.

Why so much: the author wrote the vocabulary, then launched five copies of itself, each with its whole conversation, and each paid to read it again at every call: $51.45 of the $65.06. It then had to repair what the copies had written apart: words defined twice, examples of one that broke the rules of another, 20 rules in no subject. It gained perhaps an hour. The prompts now say to launch no other agent.

**First reading of the first slice**, 2026-12-30: 46 clauses in one packet, one new agent of Opus 5.5, as the author was: **$4.32**. The 46 planted errors found, 32 clauses accepted whole, 2 rules refused, 29 demands said to be missing.

- `generalProtectedOnceActive` asks that every message be ciphered once security is active: RRCReestablishment is not (5.3.7.4), and Paging is on no signalling bearer.
- `generalAlgorithmsWithSync` asks for a reconfiguration with sync whenever the algorithms are given; the reader says that they are also given, unchanged, with the first bearers, from memory and not from a clause: to be looked at.
- The missing demands are mostly prohibitions that no rule states, and fields of SIB1.
- `FiveG.Sdap.defaultHasUplinkHeader` cited 6.3.2, a heading without text, so its reading there is worth nothing. It now cites SDAP-Config, where the field is described.

# Third reading of the repaired clauses

2027-01-01, a new reader of Opus 5.5, **$2.80**: 3 of 15 clauses without remark, one rule refused, 34 demands missing. Most are in the general description of the states (4.2.1) and in the field descriptions of SIB1 and SDAP-Config; the next slice of this package takes them, rather than one more repair.

# System information and resume: 5.2.2 and 5.3.13

2027-01-01, by an author on Opus 5.6, for **$16.10**: 122 rules in 19 subjects, no existing rule changed, 11 problems of the text (38.331/15 to 38.331/25), not checked yet. Not expressed: the access control that the text leaves out after a cell re-selection for positioning, the p-Max of an uplink that it does not name, and the exception for MUSIM, which stands in a note only.

The first part of the reconfiguration (5.3.5.1 to 5.3.5.8), on 1 January 2027, by an author on Opus 5.6, for **$11.81**: 73 rules over 29 clauses, 10 problems of the text. Left open on purpose where two readings of the text differ. What a full configuration releases by itself waits for 5.3.5.11.

The second part of the reconfiguration (5.3.5.9 to the end of 5.3.5), the same day, by another author on Opus 5.6: 89 rules, 14 problems of the text. It found that a rule of the first part forbade a stop of T310 that 5.3.5.13b asks for, which the tools do not see since they only compare rules on the same list of deeds.

The two parts of the reconfiguration cost **$29.29**, repair included: the repair of the first part, by its author, settled 15 remarks of the readers and the stop of T310; six new rules say what a reconfiguration leaves alone.

The measurements (5.5), 2 January 2027, by another author on Opus 5.6, for **$13.88**: 99 rules, the 27 events over one table, 16 problems of the text.

Failures, mobility between systems, logging, capabilities, what the phone reports by itself, broadcast and the timers (5.3.10, 5.4, 5.5a, 5.6, 5.7 without 5.7.4 and 5.7.10, 5.9, 5.10, 7), 2 January 2027, by another author on Opus 5.6, for **$16.03**: 159 rules on about 120 clauses, 17 problems of the text.

The assistance and the information that the phone gives (5.7.4 and 5.7.10, with the fields of their three messages), 2 January 2027, by another author on Opus 5.6, for **$17.02**: 141 rules, 20 problems of the text.
