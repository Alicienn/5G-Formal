import FiveG.F1ap.Events
import FiveG.Aper

/-! F1AP, how the definitions of messages and elements are read (38.473 9.1): what counts when a table and the ASN.1 of 9.4 differ, and the order of the bits of a BIT STRING. -/
namespace FiveG.F1ap

open FiveG.Ngap (putNat putText getNat getText)

/-- The table and the ASN.1 say different things of the same point, and a node follows one of them, or something else. `onCondition`: the point is the condition under which a conditional IE is present.
From: 38.473 9.1 -/
structure Discrepancy where
  onCondition : Bool
  table : String
  asn1 : String
  followed : String
deriving DecidableEq

/-- Where the two differ, the ASN.1 counts, but for the conditions of presence, where the table counts. -/
abbrev followsAsn1ButForConditions : Rule Discrepancy where
  sources := [⟨"38.473", "9.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.table ≠ x.asn1
  demands x := (x.onCondition = false → x.followed = x.asn1) ∧ (x.onCondition = true → x.followed = x.table)
  respected := ⟨false, "optional", "mandatory", "mandatory"⟩
  broken := ⟨true, "present if the trigger is a cell switch", "optional", "optional"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- A BIT STRING that a node writes, first bit first, in an IE for which nothing else is said of the order of its bits. `number`: the value that it stands for, if it stands for one. `imported`: the bits that it takes over from another specification, first bit first, if it does.
From: 38.473 9.1 -/
structure BitString where
  written : List Bool
  number : Option Nat := none
  imported : Option (List Bool) := none
  otherOrder : Bool := false
deriving DecidableEq

/-- Unless something else is said for the IE, the first bit is the most significant one and the last bit the least significant one. -/
abbrev firstBitIsMostSignificant : Rule BitString where
  sources := [⟨"38.473", "9.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.otherOrder = false ∧ x.number ≠ none
  demands x := x.number = some (FiveG.Aper.toNat x.written)
  respected := { written := [true, true, false, false], number := some 12 }
  broken := { written := [false, false, true, true], number := some 12 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- Unless something else is said for the IE, a BIT STRING taken over from another specification begins with the first bit of the information there. -/
abbrev importedBitsKeepTheirFirst : Rule BitString where
  sources := [⟨"38.473", "9.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.otherOrder = false ∧ ∃ l ∈ x.imported, l ≠ []
  demands x := x.written.head? = x.imported.bind (·.head?)
  respected := { written := [true, false, false], imported := some [true, false, false] }
  broken := { written := [false, false, true], imported := some [true, false, false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- The two rules on the order of the bits agree, for a number of 4 bits that another specification defines. -/
def bitOrderAgrees : Agree firstBitIsMostSignificant importedBitsKeepTheirFirst :=
  ⟨{ written := [true, false, false, false], number := some 8, imported := some [true, false, false, false] }, by decide +kernel⟩

/-! ## How a course says it: two more events -/

/-- A node finds that the table and the ASN.1 differ on a point, and follows one of them. -/
def settles (number time : Nat) (node : String) (x : Discrepancy) : Event := .inside number time node "settles a discrepancy" (x.onCondition.toUInt8 :: putText x.table ++ putText x.asn1 ++ putText x.followed)
def octetsOfBits (l : List Bool) : List UInt8 := putNat l.length ++ l.map (·.toUInt8)
def bitsFrom (l : List UInt8) : Option (List Bool × List UInt8) := (getNat l).map fun (n, r) => ((r.take n).map (· == 1), r.drop n)
/-- A node writes a BIT STRING. -/
def writesBits (number time : Nat) (node : String) (x : BitString) : Event :=
  .inside number time node "writes a BIT STRING" ([x.otherOrder.toUInt8, x.number.isSome.toUInt8, x.imported.isSome.toUInt8] ++ octetsOfBits x.written ++ putNat (x.number.getD 0) ++ octetsOfBits (x.imported.getD []))

def discrepancies (l : List Event) : List (Nat × Discrepancy) := l.filterMap fun
  | .inside n _ _ what (c :: data) => if what == "settles a discrepancy" then do
      let (table, r) ← getText data
      let (asn1, r) ← getText r
      let (followed, _) ← getText r
      pure (n, ⟨c == 1, table, asn1, followed⟩) else none
  | _ => none
def bitStrings (l : List Event) : List (Nat × BitString) := l.filterMap fun
  | .inside n _ _ what (o :: hasNumber :: hasImport :: data) => if what == "writes a BIT STRING" then do
      let (written, r) ← bitsFrom data
      let (number, r) ← getNat r
      let (imported, _) ← bitsFrom r
      pure (n, { written, number := if hasNumber == 1 then some number else none, imported := if hasImport == 1 then some imported else none, otherOrder := o == 1 }) else none
  | _ => none

def followsAsn1ButForConditions.watch : Watch followsAsn1ButForConditions where read := discrepancies
def firstBitIsMostSignificant.watch : Watch firstBitIsMostSignificant where read := bitStrings
def importedBitsKeepTheirFirst.watch : Watch importedBitsKeepTheirFirst where read := bitStrings

/-- A gNB-DU meets a presence and a condition on which the table and the ASN.1 differ, then writes three BIT STRINGs. -/
def definitionsCourse : List Event := [
  settles 1 1 "gNB-DU1" ⟨false, "optional", "mandatory", "mandatory"⟩,
  settles 2 2 "gNB-DU1" ⟨true, "present if the trigger is a cell switch", "optional", "present if the trigger is a cell switch"⟩,
  writesBits 3 3 "gNB-DU1" { written := [true, true, false, false], number := some 12 },
  writesBits 4 4 "gNB-DU1" { written := [true, false, false, false], imported := some [true, false, false, false] },
  writesBits 5 5 "gNB-DU1" { written := [false, true], number := some 2, otherOrder := true }]
def definitionsSubject : Subject where
  title := "F1AP: the tables, the ASN.1 and the order of bits"
  members := [⟨followsAsn1ButForConditions.watch⟩, ⟨firstBitIsMostSignificant.watch⟩, ⟨importedBitsKeepTheirFirst.watch⟩]
  scenario := definitionsCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
