import FiveG.Gtpu.Events

/-! How the rules of the stage 2 clauses on the user plane (23.501 5.8, 23.502 4.4, 23.527) read what a node did.

These clauses speak of what the SMF, the UPF, the UE and the other functions decide and do, mostly without naming a message field. So a node tells it with an act: which deed, in which circumstances, and whether it did it. Each vocabulary (`PlaneEvents.lean` for 23.501, `N4Events.lean` for 23.502, `RestoringEvents.lean` for 23.527, `AnnexEvents.lean` for the annexes of 29.244 and for 38.414) has its own deeds and circumstances, and its own words, so that its acts can be mixed with those of GTP-U, PFCP or NGAP in one course.

An act changes no state: it says by itself all that it is judged on, and is forgotten after. The circumstances that it lists are those that hold when the node acts; one that it does not list does not hold. -/
namespace FiveG.UserPlane
open FiveG.NrRlc (Octets octets placeIn)
open FiveG.Gtpu (Packs pack unpack join partsOf part valueOf)

/-- An enumeration of up to 65,536 values, written in two octets as the place of the value in the list of all; `d` for a place that does not exist. -/
@[reducible] def packsInTwo {α : Type} [DecidableEq α] (all : List α) (d : α) : Packs α := ⟨fun a => octets 2 (placeIn all a), fun o => (all[valueOf o]?).getD d⟩

/-- What a node did, among `deeds`, the circumstances that held then, and whether it did it.
From: none, how the stage 2 clauses of the user plane are read -/
structure Conduct (δ γ : Type) (deeds : List δ) where
  deed : δ
  known : List γ := []
  done : Bool
deriving DecidableEq

/-- One line of the table of a rule: the deed, the circumstances that must all hold, and those that must all be missing.
From: none, a device of these rules to state a clause as a table -/
abbrev Line (δ γ : Type) := δ × List γ × List γ

/-- The line is about this deed, all its circumstances hold, and none of those that it excludes. -/
def Conduct.meets {δ γ : Type} [DecidableEq δ] [DecidableEq γ] {deeds : List δ} (x : Conduct δ γ deeds) (t : Line δ γ) : Bool :=
  t.1 == x.deed && t.2.1.all x.known.contains && !t.2.2.any x.known.contains
/-- Some line of the table concerns what the node did. -/
def Conduct.called {δ γ : Type} [DecidableEq δ] [DecidableEq γ] {deeds : List δ} (x : Conduct δ γ deeds) (table : List (Line δ γ)) : Bool := table.any x.meets

/-- Two lines can never concern the same act: other deeds, or a circumstance that one asks for and the other excludes. -/
def Line.excludes {δ γ : Type} [DecidableEq δ] [DecidableEq γ] (a b : Line δ γ) : Bool := a.1 != b.1 || a.2.1.any b.2.2.contains || b.2.1.any a.2.2.contains
/-- No line of one table can concern the same act as a line of the other. -/
def tablesApart {δ γ : Type} [DecidableEq δ] [DecidableEq γ] (a b : List (Line δ γ)) : Bool := a.all fun s => b.all fun t => s.excludes t

theorem Conduct.apart {δ γ : Type} [DecidableEq δ] [DecidableEq γ] {deeds : List δ} {a b : List (Line δ γ)} (h : tablesApart a b = true) (x : Conduct δ γ deeds) (ha : x.called a = true) (hb : x.called b = true) : False := by
  simp only [Conduct.called, List.any_eq_true] at ha hb
  obtain ⟨s, hs, ms⟩ := ha
  obtain ⟨t, ht, mt⟩ := hb
  simp only [tablesApart, List.all_eq_true] at h
  have e := h s hs t ht
  simp only [Conduct.meets, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_false, beq_iff_eq] at ms mt
  simp only [Line.excludes, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at e
  rcases e with (e | ⟨c, hc, hc'⟩) | ⟨c, hc, hc'⟩
  · exact e (ms.1.1.trans mt.1.1.symm)
  · exact mt.2 c (by simpa using hc') (ms.1.2 c hc)
  · exact ms.2 c (by simpa using hc') (mt.1.2 c hc)

/-- The event in which a node tells an act of the vocabulary with these words. The time is the number. -/
def told {δ γ : Type} [Packs δ] [Packs γ] (words : String) (n : Nat) (node : String) (d : δ) (k : List γ) (b : Bool) : Event :=
  .inside n n node words (join [pack d, pack k, pack b])

/-- The acts of the vocabulary with these words that are about one of `deeds`, each with the number of its event. -/
def conducts {δ γ : Type} [DecidableEq δ] [Packs δ] [Packs γ] (words : String) (deeds : List δ) (es : List Event) : List (Nat × Conduct δ γ deeds) :=
  es.filterMap fun e => match e with
    | .inside n _ _ w d => if w == words then
        let l := partsOf d
        let x : δ := part l 0
        if deeds.contains x then some (n, ⟨x, part l 1, part l 2⟩) else none
      else none
    | _ => none

end FiveG.UserPlane
