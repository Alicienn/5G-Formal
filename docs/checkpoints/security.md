# Security architecture: TS 33.501, first part

2027-01-01, clauses 5 and 6.0 to 6.3 by an author on Opus 5.6, for **$8.29**: 373 rules in 23 subjects in `FiveG/Security/`, none broken by a capture, 20 seen in one. 13 problems of the text, not checked yet; one is a contradiction with 29.509 on what the SEAF sends when its own check of the answer fails (33.501/1 to 33.501/13). Left out, because no event could show them: the sentences on the evaluation of hardware, on the goals of the interconnection, and on what an operator decides.

First reading of 5.9.3.2a to 6.1.3.2.0, the same day, by a new reader of Opus 5.5, **$2.17**: all rules accepted, 21 of 23 clauses without remark. Missing: what follows a failed check of AUTN in the USIM, and two objections to a success taken too early.

5.1.1 to 5.9.3.2, another new reader, **$1.31**: 29 of 33 clauses without remark. Two rules on the NRF asked for what the text only describes (5.9.2.2), and the reading of 5.5.1 was thrown away, since the reader accepted the planted error.

# Second part: 6.4 to 6.9

2027-01-01, by another author on Opus 5.6, for **$7.40**: 323 rules in 26 subjects, 10 more problems of the text (33.501/14 to 33.501/23). The author had put the reading of security headers and of four NGAP messages into the shared `Events.lean`, which would have made the readings of the whole first part lapse; these definitions now stand in `Packets.lean`, which only the new rules use.

First readings of the second part, and the repair of what readers left open in six specifications (1 January 2027): 91 clauses read, 77 accepted at once. The repair, by an author on Opus 5.6, settled 128 remarks over 69 clauses for **$15.61**, with 87 new rules; no remark was turned down, and two rules went because the text does not ask for them.

The third part (6.10 to 6.17, 8, 9 and annex A), the same day, by another author on Opus 5.6, for **$7.13**: 409 rules, the derivation of each key compared octet by octet, 15 problems of the text. No capture shows these rules: they rest on their examples and on events that the nodes declare.

The fourth part (7, 7A, 7B, 10 to 12, 14 to 18, annexes B, C and D), the night after, by another author on Opus 5.6, for **$10.17**: 556 rules, 29 problems of the text. The schemes that conceal the identity are computed, curves included, and proved against the test data of annex C.4.

The fifth part (clause 13, the services between functions and between operators), 2 January 2027, by another author on Opus 5.6, for **$6.73**: 277 rules, 14 problems of the text. 33.501 is now written whole.

**Second common repair**, 2 January 2027, by an author on Opus 5.6, for **$10.98**: 169 remarks on 94 clauses of 33.501, 29.512, 38.331, 29.510 and 29.571; 88 new rules, 7 deleted because the text only describes there. 52 accepted readings lapse. Left open: a null `ddNotifCtrl2` in 29.512 5.6.2.49, which needs a change in a shared definition.
