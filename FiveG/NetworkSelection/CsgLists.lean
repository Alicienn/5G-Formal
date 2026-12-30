import FiveG.NetworkSelection.Events

/-! The CSG lists, the two modes of CSG selection, and the permitted CSG list that NAS gives to the AS (23.122 3.1A). What the user is shown in manual mode is in `Csg.lean`, with 4.4.3.1.3. -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- A phone that supports CSG is provisioned with an Allowed CSG list, an Operator CSG list and the PLMN identities associated with them. The lists may be empty. -/
abbrev csgListsProvisioned : Rule (IdleDeed [provisionsCsgLists]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["HPLMN"]
  applies x := x.is supportsCsgs
  demands x := x.done = true
  respected := { deed := provisionsCsgLists, known := [supportsCsgs] }
  broken := { deed := provisionsCsgLists, done := false, known := [supportsCsgs] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgListsProvisioned.watch : Watch csgListsProvisioned where read := occasions [provisionsCsgLists]

/-- The phone retrieves both lists from the USIM only if they are available there, and in the way of 24.285 only if they are not. -/
abbrev csgListsRetrieved : Rule (IdleDeed [csgListsFromUsim, csgListsBy24285]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := (x.deed = csgListsFromUsim) = (x.is csgListsInUsim)
  respected := { deed := csgListsFromUsim, known := [csgListsInUsim] }
  broken := { deed := csgListsBy24285, known := [csgListsInUsim] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgListsRetrieved.watch : Watch csgListsRetrieved where read := occasions [csgListsFromUsim, csgListsBy24285]

/-- In automatic CSG selection mode, after a PLMN is selected, the phone camps on a cell of this PLMN only if it is not a CSG cell, or if its CSG identity is in the Allowed CSG list or in the Operator CSG list. -/
abbrev automaticCsgCamping : Rule (IdleDeed [campsInAutomaticCsg]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsCsgs ∧ x.is automaticCsgSelection ∧ x.done = true
  demands x := x.is cellWithoutCsg ∨ x.is csgInAllowedList ∨ x.is csgInOperatorList
  respected := { deed := campsInAutomaticCsg, known := [supportsCsgs, automaticCsgSelection, csgInAllowedList] }
  broken := { deed := campsInAutomaticCsg, known := [supportsCsgs, automaticCsgSelection] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def automaticCsgCamping.watch : Watch automaticCsgCamping where read := occasions [campsInAutomaticCsg]

/-- Upon switch on, the phone is in automatic CSG selection mode. -/
abbrev automaticCsgAtSwitchOn : Rule (IdleDeed [startsInAutomaticCsg]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsCsgs ∧ x.is switchedOn
  demands x := x.done = true
  respected := { deed := startsInAutomaticCsg, known := [supportsCsgs, switchedOn] }
  broken := { deed := startsInAutomaticCsg, done := false, known := [supportsCsgs, switchedOn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def automaticCsgAtSwitchOn.watch : Watch automaticCsgAtSwitchOn where read := occasions [startsInAutomaticCsg]

/-- After the user has selected a CSG in manual CSG selection mode, the phone camps on a cell with this CSG identity. -/
abbrev campsOnChosenCsg : Rule (IdleDeed [cellOfCsgSelection]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsCsgs ∧ x.is csgSelectedByUser
  demands x := x.done = true
  respected := { deed := cellOfCsgSelection, known := [supportsCsgs, csgSelectedByUser] }
  broken := { deed := cellOfCsgSelection, done := false, known := [supportsCsgs, csgSelectedByUser] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def campsOnChosenCsg.watch : Watch campsOnChosenCsg where read := occasions [cellOfCsgSelection]

/-- It may then attempt to register with the PLMN associated with this CSG. 4.4.3.1.3 says when it has to. -/
abbrev mayRegisterOnChosenCsg : Rule (IdleDeed [registrationOnCsg]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is supportsCsgs ∧ x.is csgSelectedByUser
  demands x := x.done = true
  respected := { deed := registrationOnCsg, known := [supportsCsgs, csgSelectedByUser] }
  broken := { deed := registrationOnCsg, done := false, known := [supportsCsgs, csgSelectedByUser] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRegisterOnChosenCsg.watch : Watch mayRegisterOnChosenCsg where read := occasions [registrationOnCsg]

/-- NAS provides the permitted CSG list to the AS, and an updated one if its contents have changed. -/
abbrev permittedCsgsProvided : Rule (IdleDeed [givesPermittedCsgs, givesUpdatedCsgs]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["NAS", "MS", "UE"]
  applies x := x.is supportsCsgs ∧ (x.deed = givesPermittedCsgs ∨ x.is permittedCsgsChange)
  demands x := x.done = true
  respected := { deed := givesUpdatedCsgs, known := [supportsCsgs, permittedCsgsChange] }
  broken := { deed := givesPermittedCsgs, done := false, known := [supportsCsgs] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def permittedCsgsProvided.watch : Watch permittedCsgsProvided where read := occasions [givesPermittedCsgs, givesUpdatedCsgs]

/-- The permitted CSG list combines the Operator CSG list and the Allowed CSG list. A CSG of the Operator CSG list that an integrity protected message refused with cause #25 is kept out of it, with its PLMN, as long as `csgExcluded` holds. -/
abbrev permittedCsgsContent : Rule (IdleDeed [putsInPermittedCsgs]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["NAS", "MS", "UE"]
  applies x := x.is supportsCsgs
  demands x := x.done = ((x.is csgInAllowedList || x.is csgInOperatorList) && !x.is csgExcluded)
  respected := { deed := putsInPermittedCsgs, known := [supportsCsgs, csgInOperatorList] }
  broken := { deed := putsInPermittedCsgs, known := [supportsCsgs, csgInOperatorList, csgExcluded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def permittedCsgsContent.watch : Watch permittedCsgsContent where read := occasions [putsInPermittedCsgs]

/-- In manual CSG selection mode, the phone does not indicate to the user that a CSG kept out for this reason is in the Operator CSG list. -/
abbrev excludedCsgNotIndicated : Rule (IdleDeed [givesOperatorCsgList]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgExcluded
  demands x := x.done = false
  respected := { deed := givesOperatorCsgList, done := false, known := [csgExcluded, csgProvided] }
  broken := { deed := givesOperatorCsgList, known := [csgExcluded, csgProvided] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedCsgNotIndicated.watch : Watch excludedCsgNotIndicated where read := occasions [givesOperatorCsgList]

/-- A refused CSG stops being kept out only when the time that the phone has chosen is over, it is switched off, the SIM is removed, or the Operator CSG list is updated. `timerBounds` gives the least time, 60 minutes. -/
abbrev csgExclusionEnds : Rule (IdleDeed [endsCsgExclusion]) where
  sources := [⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgExcluded ∧ x.done = true
  demands x := x.is csgExclusionOver ∨ x.is deactivated ∨ x.is operatorCsgsUpdated
  respected := { deed := endsCsgExclusion, known := [csgExcluded, operatorCsgsUpdated] }
  broken := { deed := endsCsgExclusion, known := [csgExcluded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgExclusionEnds.watch : Watch csgExclusionEnds where read := occasions [endsCsgExclusion]

def csgListsSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsCsgs), (.deed, provisionsCsgLists)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, csgListsInUsim), (.deed, csgListsFromUsim)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, supportsCsgs), (.fact, automaticCsgSelection), (.fact, csgInAllowedList), (.deed, campsInAutomaticCsg)] ++
  story 12 "ue 4" [(.fact, isUe), (.cause, switchedOn), (.fact, supportsCsgs), (.deed, startsInAutomaticCsg)] ++
  story 16 "ue 5" [(.fact, isUe), (.fact, supportsCsgs), (.cause, csgSelectedByUser), (.deed, cellOfCsgSelection)] ++
  story 20 "ue 6" [(.fact, isUe), (.fact, supportsCsgs), (.cause, csgSelectedByUser), (.deed, registrationOnCsg)] ++
  story 24 "ue 7" [(.fact, isUe), (.fact, supportsCsgs), (.cause, permittedCsgsChange), (.deed, givesUpdatedCsgs)] ++
  story 28 "ue 8" [(.fact, isUe), (.fact, supportsCsgs), (.fact, csgInOperatorList), (.deed, putsInPermittedCsgs)] ++
  story 32 "ue 9" [(.fact, isUe), (.fact, csgExcluded), (.fact, csgProvided), (.omission, givesOperatorCsgList)] ++
  story 36 "ue 10" [(.fact, isUe), (.fact, csgExcluded), (.cause, operatorCsgsUpdated), (.deed, endsCsgExclusion)]

def csgListsSubject : Subject where
  title := "23.122: CSG lists and modes of CSG selection"
  members := [⟨csgListsProvisioned.watch⟩, ⟨csgListsRetrieved.watch⟩, ⟨automaticCsgCamping.watch⟩, ⟨automaticCsgAtSwitchOn.watch⟩,
    ⟨campsOnChosenCsg.watch⟩, ⟨mayRegisterOnChosenCsg.watch⟩, ⟨permittedCsgsProvided.watch⟩, ⟨permittedCsgsContent.watch⟩,
    ⟨excludedCsgNotIndicated.watch⟩, ⟨csgExclusionEnds.watch⟩]
  scenario := csgListsSubjectScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
