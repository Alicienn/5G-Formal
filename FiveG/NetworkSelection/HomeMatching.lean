import FiveG.NetworkSelection.Reading

/-! The matching of the home PLMN: with two or three digits of the MNC (23.122 annex A). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- The six steps of the matching. `na`: the phone supports PCS1900 for North America. A SIM of a network that broadcasts two digits there stores 0 as third digit. -/
def homeMatches (na : Bool) (sim broadcast : MatchDigits) : Bool :=
  if sim.mcc != broadcast.mcc then false
  else if broadcast.third.isSome then sim.first == broadcast.first && sim.second == broadcast.second && sim.third == broadcast.third
  else if na && decide (310 ≤ broadcast.mcc) && decide (broadcast.mcc ≤ 316) && sim.third != some 0 then false
  else sim.first == broadcast.first && sim.second == broadcast.second

/-- The match of the home PLMN is made with the MCC and MNC of the IMSI if the EHPLMN list is absent or empty, else with the entries of the list until one matches. It fails if the MCCs differ. If the broadcast MNC has a third digit, all three must be equal. If its place holds "F", the first two are compared; a phone that supports PCS1900 for North America, on a network with an MCC of 310 to 316, first requires that the third digit in the SIM is 0. -/
abbrev homeMatchingSteps : Rule HomeMatching where
  sources := [⟨"23.122", "A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.found = (match x.equivalents with | none | some [] => homeMatches x.na x.imsi x.broadcast | some l => l.any (homeMatches x.na · x.broadcast))
  respected := { na := true, imsi := ⟨310, 1, 2, some 0⟩, broadcast := ⟨310, 1, 2, none⟩, found := true }
  broken := { na := true, imsi := ⟨310, 1, 2, some 4⟩, broadcast := ⟨310, 1, 2, none⟩, found := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeMatchingSteps.watch : Watch homeMatchingSteps where read := carried "decides on the match of the home PLMN"

/-- An MNC has 2 or 3 decimal digits; a network with a 2-digit one broadcasts "F" in place of the 3rd digit. In North America, SIMs store 3-digit MNCs. Except there during the transition period, all networks of an MCC broadcast the same number of digits, and a network issues SIMs with as many digits as it broadcasts. -/
abbrev digitsOfMnc : Rule MncUse where
  sources := [⟨"23.122", "A"⟩]
  strength := .must
  actors := ["network operator"]
  applies _ := True
  demands x := (x.digits = 2 ∨ x.digits = 3) ∧ x.filler = (x.digits == 2) ∧ (310 ≤ x.mcc → x.mcc ≤ 316 → ∀ n ∈ x.sims, n = 3) ∧ (x.transition = false → (∀ n ∈ x.sims, n = x.digits) ∧ ∀ n ∈ x.othersInCountry, n = x.digits)
  respected := { mcc := 208, digits := 2, filler := true, sims := [2], othersInCountry := [2, 2] }
  broken := { mcc := 208, digits := 2, filler := true, sims := [3] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def digitsOfMnc.watch : Watch digitsOfMnc where read := carried "broadcasts an MNC"

/-- In PCS1900 for North America, an operator that uses a 2-digit MNC xy should use the new code xy0. -/
abbrev newCodeOfExisting : Rule (IdleDeed [usesCodeWithZero]) where
  sources := [⟨"23.122", "A"⟩]
  strength := .should
  actors := ["network operator"]
  applies x := x.is usesTwoDigitCode
  demands x := x.done = true
  respected := { deed := usesCodeWithZero, known := [usesTwoDigitCode] }
  broken := { deed := usesCodeWithZero, done := false, known := [usesTwoDigitCode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newCodeOfExisting.watch : Watch newCodeOfExisting where read := occasions [usesCodeWithZero]

/-- In PCS1900 for North America, a new operator given a 3-digit MNC with the same first two digits as an existing operator does not use 0 as 3rd digit. -/
abbrev noZeroForNewOperators : Rule (IdleDeed [usesThirdDigitZero]) where
  sources := [⟨"23.122", "A"⟩]
  strength := .must
  actors := ["network operator"]
  applies x := x.is newOperatorSameDigits
  demands x := x.done = false
  respected := { deed := usesThirdDigitZero, done := false, known := [newOperatorSameDigits] }
  broken := { deed := usesThirdDigitZero, known := [newOperatorSameDigits] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noZeroForNewOperators.watch : Watch noZeroForNewOperators where read := occasions [usesThirdDigitZero]

/-- In PCS1900 for North America, while the transition period lasts, a network that broadcasts a 2-digit MNC has 0 stored as the third MNC digit of its SIMs: the 0 suffix rule, on which the matching of a phone that supports PCS1900 for North America relies. -/
abbrev zeroSuffixStored : Rule (IdleDeed [storesZeroSuffix]) where
  sources := [⟨"23.122", "A"⟩]
  strength := .must
  actors := ["network operator"]
  applies x := x.is naShortMncBroadcast
  demands x := x.done = true
  respected := { deed := storesZeroSuffix, known := [naShortMncBroadcast] }
  broken := { deed := storesZeroSuffix, done := false, known := [naShortMncBroadcast] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroSuffixStored.watch : Watch zeroSuffixStored where read := occasions [storesZeroSuffix]

def homeMatchingScenario : List Event :=
  story 1 "network 1" [(.fact, isUe), (.fact, usesTwoDigitCode), (.deed, usesCodeWithZero)] ++
  story 4 "network 2" [(.fact, isUe), (.fact, newOperatorSameDigits), (.omission, usesThirdDigitZero)] ++
  story 7 "ue 3" [(.deed, decidesHome { imsi := ⟨208, 0, 1, none⟩, broadcast := ⟨208, 0, 1, none⟩, found := true })] ++
  story 8 "network 4" [(.deed, broadcastsMnc { mcc := 208, digits := 2, filler := true, sims := [2] })] ++
  story 9 "network 5" [(.fact, isUe), (.fact, naShortMncBroadcast), (.deed, storesZeroSuffix)]

def homeMatchingSubject : Subject where
  title := "23.122: matching of the home PLMN"
  members := [⟨homeMatchingSteps.watch⟩, ⟨digitsOfMnc.watch⟩, ⟨newCodeOfExisting.watch⟩, ⟨noZeroForNewOperators.watch⟩, ⟨zeroSuffixStored.watch⟩]
  scenario := homeMatchingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
