import FiveG.Nas.Elements.MmFigures

/-! What the clauses of 24.501 9.11.3 ask of a whole list and not of one of its parts: how many tracking areas it holds in all, and which of its entries may not be alike. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-- An element made of lists or entries, as a node writes it.
From: 24.501 9.11.3.9, 24.501 9.11.3.18A
Differs: FiveG.Nas.SmSeen, any element written, of which the other rules look at one figure at a time -/
structure MmListed where
  seen : SmSeen
deriving DecidableEq

/-- How many tracking areas a partial list holds: the value of its number field plus 1, 16 for an unused value; none for a service area list that gives whole PLMNs, whose number does not count. -/
def taisOfPartialList (i : SmInstance) : Nat :=
  if i.figure == "partial TAI list" || i.figure == "partial service area list" then
    (if smValueIn i.got "Type of list" == 3 then 0 else min (smValueIn i.got "Number of elements" + 1) 16) else 0
def MmListed.tais (x : MmListed) : Nat := ((mmInstances x.seen).map taisOfPartialList).sum

/-- A tracking area identity list and a service area list hold 16 tracking area identities at most, counted over all their partial lists. -/
abbrev mmListsHoldAtMost16Tais : Rule MmListed where
  sources := [⟨"24.501", "9.11.3.9"⟩, ⟨"24.501", "9.11.3.49"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.seen.clause = "9.11.3.9" ∨ x.seen.clause = "9.11.3.49"
  demands x := x.tais ≤ 16
  respected := ⟨{ byUe := false, clause := "9.11.3.9", content := [0x20, 0, 0xf1, 0x10, 0, 0, 1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.9", content := [0x2f, 0, 0xf1, 0x10, 0, 0, 1, 0x20, 0, 0xf1, 0x20, 0, 0, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmListsHoldAtMost16Tais.watch : Watch mmListsHoldAtMost16Tais where read := fun es => (mmSightings es).map fun (n, x) => (n, ⟨x⟩)

/-- The digits of a PLMN in a figure. -/
def plmnFields : List String := ["MCC digit 1", "MCC digit 2", "MCC digit 3", "MNC digit 1", "MNC digit 2", "MNC digit 3"]
/-- The entries of an element that may not be alike: the clause, the figure of an entry, and the fields that tell two entries apart. -/
def differentEntries : List (String × String × List String) := [
  ("9.11.3.18A", "CAG entry", plmnFields), ("9.11.3.86", "extended CAG entry contents", plmnFields), ("9.11.3.29", "DNN with its length", ["DNN value"]), ("9.11.3.30", "LADN", ["DNN value"]),
  ("9.11.3.96", "extended LADN", ["DNN value", "SST", "SD"])]
/-- What tells an entry from another: the values and the octets of these fields. -/
def entryKey (fields : List String) (i : SmInstance) : List (Nat × Octets) := fields.map fun f => (smValueIn i.got f, smDataIn i.got f)
def noTwoAlike : List (List (Nat × Octets)) → Bool
  | [] => true
  | k :: l => !l.contains k && noTwoAlike l
def MmListed.entriesDiffer (x : MmListed) (figure : String) (fields : List String) : Bool := noTwoAlike (((mmInstances x.seen).filter (·.figure == figure)).map (entryKey fields))

/-- Two entries of a list are never for the same thing: one entry at most for a PLMN in a CAG information list, extended or not; different DNNs in a LADN indication and in the LADN
information, and different LADNs, by DNN and S-NSSAI, in the extended LADN information. -/
abbrev mmEntriesAreDifferent : Rule MmListed where
  sources := [⟨"24.501", "9.11.3.18A"⟩, ⟨"24.501", "9.11.3.29"⟩, ⟨"24.501", "9.11.3.30"⟩, ⟨"24.501", "9.11.3.86"⟩, ⟨"24.501", "9.11.3.96"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (differentEntries.lookup x.seen.clause).isSome = true
  demands x := ∀ r ∈ differentEntries.lookup x.seen.clause, x.entriesDiffer r.1 r.2 = true
  respected := ⟨{ byUe := true, clause := "9.11.3.29", content := [2, 1, 0x61, 2, 1, 0x62] }⟩
  broken := ⟨{ byUe := true, clause := "9.11.3.29", content := [2, 1, 0x61, 2, 1, 0x61] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmEntriesAreDifferent.watch : Watch mmEntriesAreDifferent where read := fun es => (mmSightings es).map fun (n, x) => (n, ⟨x⟩)

/-- The two rules speak of different elements. -/
theorem mmListsApart : Apart mmListsHoldAtMost16Tais mmEntriesAreDifferent := ⟨fun x h k => by
  rcases h with h | h <;> simp only [h] at k <;> exact absurd k (by decide +kernel)⟩

end FiveG.Nas
