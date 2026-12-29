# Writing clean Lean here

For code written from 2026-12-29 on. Older files are left as they are. Every point comes from errors that authors of this repository really made; a program enforces those marked *checked*.

1. **No Lean warning** in a file you write. `tools/verify.py` refuses them (*checked*); `lake build` shows them all.
2. **Do not paste one fixed `simp` list into every generated proof.** Remove each argument that Lean reports as unused, in the generator too. All 630 old warnings come from this.
3. **Prove with `by decide +kernel`**, not plain `by decide`, which reaches its recursion limit on long examples. Do not raise the limit with `set_option`.
4. **What a watch or a scenario computes must reduce in the kernel.** `List.merge` and `TreeMap.minEntry?` do not: use structural recursion, and `getEntryGE? 0`. Try a new data structure or recursive helper on a one-line `decide +kernel` example before you build rules on it.
5. **Search before you write a helper or a constant**, not only a type: `python tools/find.py --objects <word>`. Two objects with the same content are refused (*checked*).
6. **A type with the name of another protocol's type needs a `Differs:` line** that names it (*checked*). `Message`, `Act`, `Moment` and `Said` are taken. An author who works at the same time as you is invisible to you: who brings the work together merges `main` first, then runs `python tools/verify.py`.
7. **A `{ ... }` over several lines** ends its first line at `{`. If a field follows `{` and the next line is indented less than this field, Lean says `expected '}'`.
8. **Write a constructor in full** (`GtpuAct.configured`) where nothing beside it gives its type, as in a list handed to a general function: protocols share constructor names.
9. **Scripts, outputs and throwaway `.lean` files go in `.cache/tmp/` of your own copy**, never in a folder above it nor in `/tmp`: other agents write there.
10. **When one rule states several cases, check it case by case.** For each case, and each value or element that the rule allows or asks for, the text must say this very thing. A rule over a list of cases and a list of elements easily allows a pair that the text does not: then split it, or let the demand depend on the case. Half of the refusals of the reading of 2026-12-29 come from this.
11. **Look up the direction of a scale.** For a priority, a rank or a level, the clause that defines the element says which end wins, and it is often in another specification: for an NSAG priority, 0 is the highest (24.501 9.11.3.87). An example written with the wrong direction is proved as easily as the right one.
12. **A note of the body asks for nothing; a note under a table that says shall, should or may is a rule**, because it often stands nowhere else. Write it under the clause of the table.
13. **The actor is the one that the sentence allows or obliges.** "Priorities may be provided to the UE" is an option of the network, not of the UE.
14. **A condition also excludes.** When the text allows something "if" or "while" a condition holds, or sets one case apart from the others, write what it leaves out as well as what it allows: a relay that may transmit "while in coverage" does not transmit out of coverage. Name the text that shuts the door; if another sentence opens it again, there is no such rule. Readers of 38.304 found most of the missing demands this way.
