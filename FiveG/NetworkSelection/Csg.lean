import FiveG.NetworkSelection.Events

/-! Manual selection of a CSG (23.122 4.4.3.1.3). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## CSGs provided to the user -/

/-- The HPLMN may configure, in the USIM if the Operator CSG list is available there or as 24.285 says, whether the phone provides to the user the CSGs of a certain PLMN without any restriction, or only those of the Operator CSG list for this PLMN. -/
abbrev hplmnMayRestrictCsgs : Rule (IdleDeed [configuresCsgDisplay]) where
  sources := [⟨"23.122", "4.4.3.1.3.1"⟩, ⟨"23.122", "3.1A"⟩]
  strength := .may
  actors := ["HPLMN"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := configuresCsgDisplay }
  broken := { deed := configuresCsgDisplay, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hplmnMayRestrictCsgs.watch : Watch hplmnMayRestrictCsgs where read := occasions [configuresCsgDisplay]

/-- For each PLMN, the phone provides to the user the available CSGs, using all access technologies which support CSGs and which it supports; if the HPLMN has configured the restriction for this PLMN, only those of the Operator CSG list. Without a configuration there is no restriction. -/
abbrev csgsProvided : Rule (IdleDeed [providesCsg]) where
  sources := [⟨"23.122", "4.4.3.1.3.1"⟩, ⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgListAsked ∧ x.is csgAvailable
  demands x := x.done = (!x.is csgsRestricted || x.is csgInOperatorList)
  respected := { deed := providesCsg, known := [csgListAsked, csgAvailable] }
  broken := { deed := providesCsg, done := false, known := [csgListAsked, csgAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgsProvided.watch : Watch csgsProvided where read := occasions [providesCsg]

/-- With each CSG, the phone provides the associated PLMN. For a PLMN without restriction, it indicates whether the CSG identity is in the Allowed CSG list or in the Operator CSG list for this PLMN; for one with the restriction, that it is in the Operator CSG list, unless 3.1A forbids it after a refusal with cause #25. -/
abbrev csgInformation : Rule (IdleDeed [givesPlmnOfCsg, givesCsgLists, givesOperatorCsgList]) where
  sources := [⟨"23.122", "4.4.3.1.3.1"⟩, ⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgProvided ∧ (x.deed = givesPlmnOfCsg ∨ (x.deed = givesCsgLists ∧ ¬ x.is csgsRestricted) ∨ (x.deed = givesOperatorCsgList ∧ x.is csgsRestricted ∧ ¬ x.is csgExcluded))
  demands x := x.done = true
  respected := { deed := givesPlmnOfCsg, known := [csgProvided] }
  broken := { deed := givesPlmnOfCsg, done := false, known := [csgProvided] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgInformation.watch : Watch csgInformation where read := occasions [givesPlmnOfCsg, givesCsgLists, givesOperatorCsgList]

/-- The user may select a CSG from the indicated ones. -/
abbrev userMaySelectCsg : Rule (IdleDeed [csgSelection]) where
  sources := [⟨"23.122", "4.4.3.1.3.1"⟩]
  strength := .may
  actors := ["user"]
  applies x := x.is csgProvided ∧ ¬ x.is emergencyPdnConnection
  demands x := x.done = true
  respected := { deed := csgSelection, known := [csgProvided] }
  broken := { deed := csgSelection, done := false, known := [csgProvided] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userMaySelectCsg.watch : Watch userMaySelectCsg where read := occasions [csgSelection]

/-- Manual CSG selection is not performed if the phone has a PDN connection for emergency bearer services. -/
abbrev noCsgSelectionInEmergency : Rule (IdleDeed [manualCsgSelection]) where
  sources := [⟨"23.122", "4.4.3.1.3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is emergencyPdnConnection
  demands x := x.done = false
  respected := { deed := manualCsgSelection, done := false, known := [emergencyPdnConnection] }
  broken := { deed := manualCsgSelection, known := [emergencyPdnConnection] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCsgSelectionInEmergency.watch : Watch noCsgSelectionInEmergency where read := occasions [manualCsgSelection]

/-- Whenever the user selects a CSG in user reselection or in a VPLMN, the procedure of 4.4.3.1.3 is followed. -/
abbrev manualCsgFollowed : Rule (IdleDeed [manualCsgSelection]) where
  sources := [⟨"23.122", "4.4.3.2.3"⟩, ⟨"23.122", "4.4.3.3.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgSelectedByUser ∧ ¬ x.is emergencyPdnConnection
  demands x := x.done = true
  respected := { deed := manualCsgSelection, known := [csgSelectedByUser] }
  broken := { deed := manualCsgSelection, done := false, known := [csgSelectedByUser] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def manualCsgFollowed.watch : Watch manualCsgFollowed where read := occasions [manualCsgSelection]

def csgScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, configuresCsgDisplay)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, csgAvailable), (.cause, csgListAsked), (.deed, providesCsg)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, csgProvided), (.deed, givesPlmnOfCsg)] ++
  story 10 "ue 4" [(.fact, isUe), (.fact, csgProvided), (.deed, csgSelection)] ++
  story 13 "ue 5" [(.fact, isUe), (.fact, emergencyPdnConnection), (.omission, manualCsgSelection)] ++
  story 16 "ue 6" [(.fact, isUe), (.cause, csgSelectedByUser), (.deed, manualCsgSelection)]

def csgSubject : Subject where
  title := "23.122: CSGs provided to the user"
  members := [⟨hplmnMayRestrictCsgs.watch⟩, ⟨csgsProvided.watch⟩, ⟨csgInformation.watch⟩, ⟨userMaySelectCsg.watch⟩,
    ⟨noCsgSelectionInEmergency.watch⟩, ⟨manualCsgFollowed.watch⟩]
  scenario := csgScenario
  together := Or.inr (by decide +kernel)

/-! ## CSG in the registered PLMN and in another one -/

/-- If the user selects, in the registered PLMN, a CSG that is in neither the Allowed CSG list nor the Operator CSG list, or any CSG in another PLMN, the phone attempts to register on a cell of this CSG; in the second case it first selects the PLMN of the CSG. -/
abbrev registersOnCsg : Rule (IdleDeed [registrationOnCsg, selectsPlmnOfCsg]) where
  sources := [⟨"23.122", "4.4.3.1.3.2"⟩, ⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgSelectedByUser ∧ (x.is csgInOtherPlmn ∨ (x.deed = registrationOnCsg ∧ ¬ x.is csgInAllowedList ∧ ¬ x.is csgInOperatorList))
  demands x := x.done = true
  respected := { deed := registrationOnCsg, known := [csgSelectedByUser, csgInOtherPlmn] }
  broken := { deed := registrationOnCsg, done := false, known := [csgSelectedByUser, csgInOtherPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOnCsg.watch : Watch registersOnCsg where read := occasions [registrationOnCsg, selectsPlmnOfCsg]

/-- Within the registered PLMN, the phone returns to automatic CSG selection mode upon successful or unsuccessful completion of the registration, or if it is not possible because the phone is no longer in the coverage of the selected CSG. -/
abbrev csgInRegisteredEnds : Rule (IdleDeed [automaticCsgMode]) where
  sources := [⟨"23.122", "4.4.3.1.3.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onRegisteredPlmnCsg ∧ (x.is lrAccepted ∨ x.is csgRegistrationFails ∨ x.is csgCoverageLost)
  demands x := x.done = true
  respected := { deed := automaticCsgMode, known := [lrAccepted, onRegisteredPlmnCsg] }
  broken := { deed := automaticCsgMode, done := false, known := [lrAccepted, onRegisteredPlmnCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgInRegisteredEnds.watch : Watch csgInRegisteredEnds where read := occasions [automaticCsgMode]

/-- Manual CSG selection within the registered PLMN does not affect the current PLMN selection mode. -/
abbrev csgKeepsPlmnMode : Rule (IdleDeed [changesPlmnMode]) where
  sources := [⟨"23.122", "4.4.3.1.3.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onRegisteredPlmnCsg
  demands x := x.done = false
  respected := { deed := changesPlmnMode, done := false, known := [csgSelectedByUser, onRegisteredPlmnCsg] }
  broken := { deed := changesPlmnMode, known := [csgSelectedByUser, onRegisteredPlmnCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgKeepsPlmnMode.watch : Watch csgKeepsPlmnMode where read := occasions [changesPlmnMode]

/-- If the user selects a CSG in a PLMN different from the registered one, the phone stores a duplicate of the registered PLMN and of the PLMN selection mode in use before, unless this selection follows another manual CSG selection, or a PLMN selection triggered by ProSe communications, V2X communication over PC5 or A2X communication over PC5. -/
abbrev duplicatesStored : Rule (IdleDeed [storesDuplicates]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgSelectedByUser ∧ x.is csgInOtherPlmn
  demands x := x.done = !x.is duplicatesAlreadyStored
  respected := { deed := storesDuplicates, known := [csgSelectedByUser, csgInOtherPlmn] }
  broken := { deed := storesDuplicates, done := false, known := [csgSelectedByUser, csgInOtherPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicatesStored.watch : Watch duplicatesStored where read := occasions [storesDuplicates]

/-- The phone then enters the manual mode of PLMN selection in state M4, Trying PLMN. -/
abbrev csgEntersManualMode : Rule (IdleDeed [entersSelectionState "M4 Trying PLMN"]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is csgSelectedByUser ∧ x.is csgInOtherPlmn
  demands x := x.done = true
  respected := { deed := entersSelectionState "M4 Trying PLMN", known := [csgSelectedByUser, csgInOtherPlmn] }
  broken := { deed := entersSelectionState "M4 Trying PLMN", done := false, known := [csgSelectedByUser, csgInOtherPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgEntersManualMode.watch : Watch csgEntersManualMode where read := occasions [entersSelectionState "M4 Trying PLMN"]

/-- What ends the stay on the selected CSG of another PLMN and brings back the stored duplicates: the registration fails, the coverage is lost, or the E-UTRA capability is disabled and the CSG is not available on UTRAN, as a result of the registration or, once a CS call is over, of a service request. -/
def csgEnds (known : List Act) : Bool := known.contains csgRegistrationFails || known.contains csgCoverageLost || eutraBack known
where eutraBack (known : List Act) : Bool := !known.contains csgOnUtran && ((known.contains lrAccepted && known.contains eutraDisabledByRegistration) || (known.contains csCallEnds && known.contains eutraDisabledByService))

/-- If the registration on the CSG of another PLMN is successful, the phone remains in manual CSG selection mode until the user selects automatic CSG selection mode, it is switched off, or one of the items iv) to viii) is fulfilled. -/
abbrev staysInManualCsgMode : Rule (IdleDeed [automaticCsgMode]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onOtherPlmnCsg ∧ ¬ x.is onRegisteredPlmnCsg ∧ x.done = true
  demands x := csgEnds x.known = true ∨ x.is automaticCsgAsked ∨ x.is switchedOffOnCsg ∨ x.is plmnSelectionAsked
  respected := { deed := automaticCsgMode, known := [csgCoverageLost, onOtherPlmnCsg] }
  broken := { deed := automaticCsgMode, known := [onOtherPlmnCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysInManualCsgMode.watch : Watch staysInManualCsgMode where read := occasions [automaticCsgMode]

/-- If this registration fails or the phone is no longer in the coverage of the CSG; if its E-UTRA capability is disabled as a result of a successful registration and the CSG is not available on UTRAN; or if the capability is disabled as a result of a service request, the CSG is not available on UTRAN and a CS call that the phone performed ends: the phone returns to the stored PLMN selection mode and to automatic CSG selection mode, and uses the stored registered PLMN for further action. -/
abbrev csgDuplicatesRestored : Rule (IdleDeed [restoresPlmnMode, automaticCsgMode, restoresRegistered]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onOtherPlmnCsg ∧ csgEnds x.known = true
  demands x := x.done = true
  respected := { deed := restoresPlmnMode, known := [csgCoverageLost, onOtherPlmnCsg] }
  broken := { deed := restoresPlmnMode, done := false, known := [csgCoverageLost, onOtherPlmnCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgDuplicatesRestored.watch : Watch csgDuplicatesRestored where read := occasions [restoresPlmnMode, automaticCsgMode, restoresRegistered]

/-- In the two cases of a disabled E-UTRA capability, the phone also re-enables it. -/
abbrev eutraReenabledAfterCsg : Rule (IdleDeed [Nas.enablesEutra]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onOtherPlmnCsg ∧ csgEnds.eutraBack x.known = true
  demands x := x.done = true
  respected := { deed := Nas.enablesEutra, known := [lrAccepted, onOtherPlmnCsg, eutraDisabledByRegistration] }
  broken := { deed := Nas.enablesEutra, done := false, known := [lrAccepted, onOtherPlmnCsg, eutraDisabledByRegistration] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraReenabledAfterCsg.watch : Watch eutraReenabledAfterCsg where read := occasions [Nas.enablesEutra]

/-- If the phone is switched off while on the CSG of another PLMN and switched on again, it uses the stored registered PLMN and automatic CSG selection mode for further action. -/
abbrev csgAfterSwitchOn : Rule (IdleDeed [automaticCsgMode, restoresRegistered]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ x.is switchedOffOnCsg
  demands x := x.done = true
  respected := { deed := automaticCsgMode, known := [switchedOn, switchedOffOnCsg] }
  broken := { deed := automaticCsgMode, done := false, known := [switchedOn, switchedOffOnCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csgAfterSwitchOn.watch : Watch csgAfterSwitchOn where read := occasions [automaticCsgMode, restoresRegistered]

/-- It should then return to the stored PLMN selection mode, unless it provides the optional feature of user preferred PLMN selection operating mode at switch on. -/
abbrev modeAfterCsgSwitchOn : Rule (IdleDeed [restoresPlmnMode]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ x.is switchedOffOnCsg ∧ ¬ x.is hasPreferredMode
  demands x := x.done = true
  respected := { deed := restoresPlmnMode, known := [switchedOn, switchedOffOnCsg] }
  broken := { deed := restoresPlmnMode, done := false, known := [switchedOn, switchedOffOnCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modeAfterCsgSwitchOn.watch : Watch modeAfterCsgSwitchOn where read := occasions [restoresPlmnMode]

/-- If the user initiates a PLMN selection while the phone is on the CSG of another PLMN, the phone deletes the stored PLMN selection mode, uses the stored registered PLMN as registered PLMN, returns to automatic CSG selection mode and follows the procedures of 4.4.3.1. So it does, without the return to automatic CSG selection mode, while on the PLMN selected for ProSe, V2X or A2X communication. -/
abbrev plmnSelectionOnCsg : Rule (IdleDeed [deletesStoredMode, automaticCsgMode, restoresRegistered, proceduresOfSwitchOn]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩, ⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is plmnSelectionAsked ∧ (x.is onOtherPlmnCsg ∨ (x.is onSidelinkPlmn ∧ x.deed ≠ automaticCsgMode))
  demands x := x.done = true
  respected := { deed := deletesStoredMode, known := [plmnSelectionAsked, onOtherPlmnCsg] }
  broken := { deed := deletesStoredMode, done := false, known := [plmnSelectionAsked, onOtherPlmnCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnSelectionOnCsg.watch : Watch plmnSelectionOnCsg where read := occasions [deletesStoredMode, automaticCsgMode, restoresRegistered, proceduresOfSwitchOn]

/-- It deletes the stored registered PLMN once this PLMN selection has been completed successfully; if it left a PLMN selected for ProSe, V2X or A2X communication, once it has successfully registered to the PLMN then selected. -/
abbrev storedRegisteredDeleted : Rule (IdleDeed [deletesStoredRegistered]) where
  sources := [⟨"23.122", "4.4.3.1.3.3"⟩, ⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is plmnSelectionCompleted ∧ x.is selectionLeftCsg) ∨ (x.is lrAccepted ∧ x.is selectionLeftSidelink)
  demands x := x.done = true
  respected := { deed := deletesStoredRegistered, known := [plmnSelectionCompleted, selectionLeftCsg] }
  broken := { deed := deletesStoredRegistered, done := false, known := [plmnSelectionCompleted, selectionLeftCsg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedRegisteredDeleted.watch : Watch storedRegisteredDeleted where read := occasions [deletesStoredRegistered]

def csgSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, csgInOtherPlmn), (.cause, csgSelectedByUser), (.deed, registrationOnCsg)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, onRegisteredPlmnCsg), (.cause, lrAccepted), (.deed, automaticCsgMode)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, onRegisteredPlmnCsg), (.cause, csgSelectedByUser), (.omission, changesPlmnMode)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, csgInOtherPlmn), (.cause, csgSelectedByUser), (.deed, storesDuplicates)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, csgInOtherPlmn), (.cause, csgSelectedByUser), (.deed, entersSelectionState "M4 Trying PLMN")] ++
  story 21 "ue 6" [(.fact, isUe), (.fact, onOtherPlmnCsg), (.cause, csgCoverageLost), (.deed, automaticCsgMode)] ++
  story 25 "ue 7" [(.fact, isUe), (.fact, onOtherPlmnCsg), (.cause, csgCoverageLost), (.deed, restoresPlmnMode)] ++
  story 29 "ue 8" [(.fact, isUe), (.fact, onOtherPlmnCsg), (.fact, eutraDisabledByRegistration), (.cause, lrAccepted), (.deed, Nas.enablesEutra)] ++
  story 34 "ue 9" [(.fact, isUe), (.cause, switchedOn), (.fact, switchedOffOnCsg), (.deed, automaticCsgMode)] ++
  story 38 "ue 10" [(.fact, isUe), (.cause, switchedOn), (.fact, switchedOffOnCsg), (.deed, restoresPlmnMode)] ++
  story 42 "ue 11" [(.fact, isUe), (.fact, onOtherPlmnCsg), (.cause, plmnSelectionAsked), (.deed, deletesStoredMode)] ++
  story 46 "ue 12" [(.fact, isUe), (.fact, selectionLeftCsg), (.cause, plmnSelectionCompleted), (.deed, deletesStoredRegistered)]

def csgSecondSubject : Subject where
  title := "23.122: CSG in the registered PLMN and in another one"
  members := [⟨registersOnCsg.watch⟩, ⟨csgInRegisteredEnds.watch⟩, ⟨csgKeepsPlmnMode.watch⟩, ⟨duplicatesStored.watch⟩,
    ⟨csgEntersManualMode.watch⟩, ⟨staysInManualCsgMode.watch⟩, ⟨csgDuplicatesRestored.watch⟩, ⟨eutraReenabledAfterCsg.watch⟩,
    ⟨csgAfterSwitchOn.watch⟩, ⟨modeAfterCsgSwitchOn.watch⟩, ⟨plmnSelectionOnCsg.watch⟩, ⟨storedRegisteredDeleted.watch⟩]
  scenario := csgSecondScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
