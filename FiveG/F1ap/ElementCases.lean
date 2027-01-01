import FiveG.F1ap.IdentitiesTables
import FiveG.F1ap.EutraTables
import FiveG.Aper

/-! F1AP, what some information elements of 38.473 clause 9.3 ask that no row of a table says: the Message Type, how the digits of a PLMN Identity are coded, and an SFN Time Offset that is too great. Written by hand. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie IeValue num word raw group list)

/-! ## 9.3.1.1 Message Type

The title of a message stands for its Message Type, so that the messages of a course do not write this IE. A course that is about it writes it out, as `group "Message Type" [num "Procedure Code" 1, word "Type of Message" "Initiating Message"]`, and gives a message that lacks it the name `""`. -/

/-- The table of 9.3.1.1. The text leaves the presence of the first row empty; the sentence above the table makes the IE mandatory: see `messageTypeIeInEveryMessage`. -/
def messageTypeIeTable : List Row := [
  must_ "Procedure Code" (.integer [(0, 255)]),
  must_ "Type of Message" (.words ["Initiating Message", "Successful Outcome", "Unsuccessful Outcome"])]
/-- The IEs of the messages that are this element. -/
def messageTypeIePlaces : ElementPlaces := { ends := [["Message Type"]] }
/-- An example of this element. -/
def messageTypeIeExample : ElementSent "Message Type" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Procedure Code" 1, word "Type of Message" "Initiating Message"]

/-- The Message Type has its two rows, each once, with values of their types. -/
abbrev messageTypeIeComposition : Rule (ElementSent "Message Type") where
  sources := [⟨"38.473", "9.3.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn messageTypeIeTable x.ies = [] ∧ outsideIn messageTypeIeTable x.ies = [] ∧ invalidIn messageTypeIeTable x.ies = []
  respected := messageTypeIeExample
  broken := { messageTypeIeExample with ies := [num "Procedure Code" 256, word "Type of Message" "Initiating Message"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageTypeIeComposition.watch : Watch messageTypeIeComposition where read := elements "Message Type" messageTypeIePlaces

/-- A message that a node sends: its name, its Message Type if the course writes it out, and the names of the earlier messages that had the same Message Type.
From: 38.473 9.3.1.1 -/
structure TypedMessage where
  name : String
  type : Option (List Ie)
  earlier : List String := []
deriving DecidableEq

/-- Every message has its Message Type. -/
abbrev messageTypeIeInEveryMessage : Rule TypedMessage where
  sources := [⟨"38.473", "9.3.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.name ≠ "" ∨ x.type ≠ none
  respected := ⟨"RESET", none, []⟩
  broken := ⟨"", none, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- The Message Type tells which message it is: two different messages do not have the same one. -/
abbrev messageTypeIeTellsWhichMessage : Rule TypedMessage where
  sources := [⟨"38.473", "9.3.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.type ≠ none ∧ x.earlier ≠ []
  demands x := ∀ n ∈ x.earlier, n = x.name
  respected := ⟨"RESET", some messageTypeIeExample.ies, ["RESET"]⟩
  broken := ⟨"RESET", some messageTypeIeExample.ies, ["RESET ACKNOWLEDGE"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- `seen`: the Message Types that were written out so far, each with the name of its message. -/
def typedFrom (seen : List (List UInt8 × String)) : List Event → List (Nat × TypedMessage)
  | [] => []
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match (headOf p.data).bind fun h => FiveG.Ngap.Message.ofOctets h.2.2 with
      | some m =>
        match named "Message Type" m.ies with
        | i :: _ =>
          let type := FiveG.Ngap.octetsOfAll i.parts
          (p.number, ⟨m.name, some i.parts, (seen.filter (·.1 == type)).map (·.2)⟩) :: typedFrom (if seen.any fun k => k.1 == type && k.2 == m.name then seen else (type, m.name) :: seen) r
        | [] => (p.number, ⟨m.name, none, []⟩) :: typedFrom seen r
      | none => typedFrom seen r
    else typedFrom seen r
  | _ :: r => typedFrom seen r
def messageTypeIeInEveryMessage.watch : Watch messageTypeIeInEveryMessage where read := typedFrom []
def messageTypeIeTellsWhichMessage.watch : Watch messageTypeIeTellsWhichMessage where read := typedFrom []

/-! ## 9.3.1.14 PLMN Identity -/

/-- The digits in octets, two in each, that of the low four bits first. -/
def digitsOf (l : List UInt8) : List Nat := l.flatMap fun o => [o.toNat % 16, o.toNat / 16]
/-- The digits of a PLMN Identity, as far as its octets are given. -/
def plmnDigits (l : List Ie) : Option (List Nat) := match named "PLMN Identity" l with
  | [.mk _ (.octets o) _] => if o.length == 3 then some (digitsOf o) else none
  | _ => none

/-- The three octets have the three digits of the MCC, then the filler 15 and the two digits of the MNC, or the three digits of the MNC: a digit is from 0 to 9, and only the fourth place can have the filler. -/
abbrev plmnIdentityIeDigits : Rule (ElementSent "PLMN Identity") where
  sources := [⟨"38.473", "9.3.1.14"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := plmnDigits x.ies ≠ none
  demands x := ∀ l ∈ plmnDigits x.ies, ∀ p ∈ l.zipIdx, p.1 ≤ 9 ∨ p.1 = 15 ∧ p.2 = 3
  respected := { source := "gNB-CU", target := "gNB-DU", ies := [raw "PLMN Identity" [0x62, 0xF2, 0x10]] }
  broken := { source := "gNB-CU", target := "gNB-DU", ies := [raw "PLMN Identity" [0x62, 0x02, 0xF1]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnIdentityIeDigits.watch : Watch plmnIdentityIeDigits where read := elements "PLMN Identity" plmnIdentityIePlaces

/-! ## 9.3.1.208 SFN Offset -/

/-- The SFN Time Offset in microseconds, if its bits are given. -/
def sfnTimeOffset (l : List Ie) : Option Nat := ((named "SFN Time Offset" l).head?.bind (·.value.bits?)).map FiveG.Aper.toNat

/-- A value above 1024 * 10^4 - 1 is discarded. The deed: `"discards the value"`, for the SFN Time Offset. -/
abbrev sfnOffsetIeTooGreatIsDiscarded : Rule (ElementHandled "SFN Offset") where
  sources := [⟨"38.473", "9.3.1.208"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.deed.what = "discards the value" ∧ x.deed.ie = ["SFN Time Offset"] ∧ ∃ n ∈ sfnTimeOffset x.ies, 10239999 < n
  demands x := x.deed.yes = true
  respected := { receiver := "gNB-CU", ies := [word "SFN Time Offset" "100111000100000000000000"], deed := { what := "discards the value", ie := ["SFN Time Offset"] } }
  broken := { receiver := "gNB-CU", ies := [word "SFN Time Offset" "100111000100000000000000"], deed := { what := "discards the value", yes := false, ie := ["SFN Time Offset"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sfnOffsetIeTooGreatIsDiscarded.watch : Watch sfnOffsetIeTooGreatIsDiscarded where read := elementsHandled "SFN Offset" sfnOffsetIePlaces

/-! ## All of them in one course -/

/-- Two resets, whose Message Type is written out, and a configuration update with a PLMN Identity and an SFN offset that is too great. -/
def elementCasesCourse : List Event :=
  let type := group "Message Type" messageTypeIeExample.ies
  [sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [type, num "Transaction ID" 1, group "Cause" [word "Radio Network Layer" "Unspecified"], word "Reset All" "Reset all"] },
   sends 2 2 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [type, num "Transaction ID" 2, group "Cause" [word "Radio Network Layer" "Unspecified"], word "Reset All" "Reset all"] },
   sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 3, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [0x62, 0xF2, 0x10]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], word "SFN Offset" "100111000100000000000000"]]]] },
   does 4 4 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "discards the value", ie := ["Served Cells To Add List", "Served Cell Information", "SFN Offset"], place := [1] }]
def elementCasesSubject : Subject where
  title := "F1AP elements: Message Type, the digits of a PLMN Identity, an SFN offset that is too great"
  members := [⟨messageTypeIeComposition.watch⟩, ⟨messageTypeIeInEveryMessage.watch⟩, ⟨messageTypeIeTellsWhichMessage.watch⟩, ⟨plmnIdentityIeDigits.watch⟩, ⟨sfnOffsetIeTooGreatIsDiscarded.watch⟩]
  scenario := elementCasesCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
