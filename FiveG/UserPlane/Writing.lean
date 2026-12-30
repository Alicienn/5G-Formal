import FiveG.UserPlane.Conduct

/-! How the rules of 23.502 4.4, 23.527 and annex D of 29.244 read the values that a node writes: in a message that it sends, or in something that it records or chooses.

An act (`Conduct.lean`) says only that a node did something. Where a clause says what a message holds or to whom it goes, the event has these values, and next to them those that the node had to go by: the address from which a packet came, the time that it had stored, the cells that restarted. The rule compares them.

A value is a list of numbers: an address, an identifier or a time is one number, a set of cells is several, and a mark that is only there or not is `[1]`. Such an event changes no state either. -/
namespace FiveG.UserPlane
open FiveG.NrRlc (Octets octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part)

instance packsCouple {α β : Type} [Packs α] [Packs β] : Packs (α × β) := ⟨fun p => join [pack p.1, pack p.2], fun o => let l := partsOf o; (part l 0, part l 1)⟩

/-- What a node wrote, among `kinds`, or should have written: a message, a record or a choice. `known`: the circumstances that held then. `given`: the values that it had to go by. `holds`: the values that it wrote. `sent`: it wrote it at all.
From: none, how the stage 2 clauses of the user plane are read -/
structure Writing (κ ι γ : Type) (kinds : List κ) where
  kind : κ
  known : List γ := []
  given : List (ι × List Nat) := []
  holds : List (ι × List Nat) := []
  sent : Bool
deriving DecidableEq

/-- What a clause wants of one value `i` that a node writes. A value `j` that the node had to go by and that the event does not tell did not exist for it: then `copies` and `covers` ask for nothing.
* `has`: it is there.
* `lacks`: it is not there.
* `equals`: it is this value.
* `copies`: it is the value `j` that the node had to go by.
* `covers`: it has at least all the numbers of the value `j` that the node had to go by.
* `avoids`: it is there, and has none of the numbers of the value `j` that the node had to go by.
* `below`: if it is there, its numbers are all less than those of the value `j` that the node had to go by.
* `atMost`, `atLeast`: if it is there, its numbers do not go beyond this one.
From: none, a device of these rules to compare values -/
inductive Want (ι : Type) where
  | has (i : ι)
  | lacks (i : ι)
  | equals (i : ι) (v : List Nat)
  | copies (i j : ι)
  | covers (i j : ι)
  | avoids (i j : ι)
  | below (i j : ι)
  | atMost (i : ι) (n : Nat)
  | atLeast (i : ι) (n : Nat)
deriving DecidableEq

def Want.isMet {ι : Type} [DecidableEq ι] (g h : List (ι × List Nat)) : Want ι → Bool
  | .has i => (h.lookup i).isSome
  | .lacks i => (h.lookup i).isNone
  | .equals i v => h.lookup i == some v
  | .copies i j => (g.lookup j).isNone || h.lookup i == g.lookup j
  | .covers i j => ((g.lookup j).getD []).all ((h.lookup i).getD []).contains
  | .avoids i j => (h.lookup i).isSome && !((h.lookup i).getD []).any ((g.lookup j).getD []).contains
  | .below i j => ((h.lookup i).getD []).all fun a => ((g.lookup j).getD []).all fun b => a < b
  | .atMost i n => ((h.lookup i).getD []).all (· ≤ n)
  | .atLeast i n => ((h.lookup i).getD []).all (n ≤ ·)

/-- One line of the table of a rule: the kind of writing, the circumstances that must all hold, those that must all be missing, and what is then wanted of its values.
From: none, a device of these rules to state a clause as a table -/
abbrev Entry (κ ι γ : Type) := κ × List γ × List γ × List (Want ι)

/-- The line is about this kind of writing, all its circumstances hold, and none of those that it excludes. -/
def Writing.meets {κ ι γ : Type} [DecidableEq κ] [DecidableEq γ] {kinds : List κ} (x : Writing κ ι γ kinds) (t : Entry κ ι γ) : Bool :=
  t.1 == x.kind && t.2.1.all x.known.contains && !t.2.2.1.any x.known.contains
/-- Some line of the table concerns this writing. -/
def Writing.called {κ ι γ : Type} [DecidableEq κ] [DecidableEq γ] {kinds : List κ} (x : Writing κ ι γ kinds) (table : List (Entry κ ι γ)) : Bool := table.any x.meets
/-- Each line of the table that concerns this writing finds in it what it wants. -/
def Writing.fits {κ ι γ : Type} [DecidableEq κ] [DecidableEq ι] [DecidableEq γ] {kinds : List κ} (x : Writing κ ι γ kinds) (table : List (Entry κ ι γ)) : Bool :=
  table.all fun t => !x.meets t || t.2.2.2.all (Want.isMet x.given x.holds)

/-- Two lines can never concern the same writing: other kinds, or a circumstance that one asks for and the other excludes. -/
def Entry.excludes {κ ι γ : Type} [DecidableEq κ] [DecidableEq γ] (a b : Entry κ ι γ) : Bool := a.1 != b.1 || a.2.1.any b.2.2.1.contains || b.2.1.any a.2.2.1.contains
/-- No line of one table can concern the same writing as a line of the other. -/
def entriesApart {κ ι γ : Type} [DecidableEq κ] [DecidableEq γ] (a b : List (Entry κ ι γ)) : Bool := a.all fun s => b.all fun t => s.excludes t

theorem Writing.apart {κ ι γ : Type} [DecidableEq κ] [DecidableEq γ] {kinds : List κ} {a b : List (Entry κ ι γ)} (h : entriesApart a b = true) (x : Writing κ ι γ kinds) (ha : x.called a = true) (hb : x.called b = true) : False := by
  simp only [Writing.called, List.any_eq_true] at ha hb
  obtain ⟨s, hs, ms⟩ := ha
  obtain ⟨t, ht, mt⟩ := hb
  simp only [entriesApart, List.all_eq_true] at h
  have e := h s hs t ht
  simp only [Writing.meets, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_false, beq_iff_eq] at ms mt
  simp only [Entry.excludes, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at e
  rcases e with (e | ⟨c, hc, hc'⟩) | ⟨c, hc, hc'⟩
  · exact e (ms.1.1.trans mt.1.1.symm)
  · exact mt.2 c (by simpa using hc') (ms.1.2 c hc)
  · exact ms.2 c (by simpa using hc') (mt.1.2 c hc)

/-- The event in which a node writes, or fails to write, something of the vocabulary with these words. The time is the number. -/
def written {κ ι γ : Type} [Packs κ] [Packs ι] [Packs γ] (words : String) (n : Nat) (node : String) (m : κ) (k : List γ) (g h : List (ι × List Nat)) (b : Bool) : Event :=
  .inside n n node words (join [pack m, pack k, pack g, pack h, pack b])

/-- The writings of the vocabulary with these words that are of one of `kinds`, each with the number of its event. -/
def writings {κ ι γ : Type} [DecidableEq κ] [Packs κ] [Packs ι] [Packs γ] (words : String) (kinds : List κ) (es : List Event) : List (Nat × Writing κ ι γ kinds) :=
  es.filterMap fun e => match e with
    | .inside n _ _ w d => if w == words then
        let l := partsOf d
        let x : κ := part l 0
        if kinds.contains x then some (n, ⟨x, part l 1, part l 2, part l 3, part l 4⟩) else none
      else none
    | _ => none

end FiveG.UserPlane
