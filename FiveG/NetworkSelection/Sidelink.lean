import FiveG.NetworkSelection.Events

/-! PLMN selection triggered by ProSe communications, by V2X communication over PC5 and by A2X communication over PC5 (23.122 3.1B, 3.1C, 3.1D). The three clauses ask for the same, except for the conditions on the PLMN. A PLMN selection that the user then initiates is in `Csg.lean`, with the same case for a CSG. -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- When it needs to perform PLMN selection for ProSe, V2X or A2X communication, the phone stores a duplicate of the registered PLMN and of the PLMN selection mode in use before, unless this selection follows another one due to the same kind of communication or a manual CSG selection in another PLMN. -/
abbrev sidelinkDuplicatesStored : Rule (IdleDeed [storesDuplicates]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSidelinkPlmn ∧ x.is sidelinkSelectionStarts
  demands x := x.done = !x.is followsSidelinkSelection
  respected := { deed := storesDuplicates, known := [needsSidelinkPlmn, sidelinkSelectionStarts] }
  broken := { deed := storesDuplicates, done := false, known := [needsSidelinkPlmn, sidelinkSelectionStarts] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkDuplicatesStored.watch : Watch sidelinkDuplicatesStored where read := occasions [storesDuplicates]

/-- It enters into automatic mode of PLMN selection. -/
abbrev sidelinkEntersAutomaticMode : Rule (IdleDeed [entersAutomaticPlmnMode]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSidelinkPlmn ∧ x.is sidelinkSelectionStarts
  demands x := x.done = true
  respected := { deed := entersAutomaticPlmnMode, known := [needsSidelinkPlmn, sidelinkSelectionStarts] }
  broken := { deed := entersAutomaticPlmnMode, done := false, known := [needsSidelinkPlmn, sidelinkSelectionStarts] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkEntersAutomaticMode.watch : Watch sidelinkEntersAutomaticMode where read := occasions [entersAutomaticPlmnMode]

/-- The first of the two conditions of item iii), for E-UTRA. Only for ProSe communications does it name the cell and the radio interface. -/
def meetsEutraCondition (known : List Act) : Bool :=
  let has := known.contains
  (if has sidelinkIsProse then has advertisedByEutraCell && has providesProseOverEutra && has authorizedForEpsProse
   else has providesV2xOrA2x && has authorizedForV2xOrA2x) &&
  !has (plmnIn eutranNotAllowed) && !has (plmnIn satelliteEutranNotAllowed)
/-- The second one, for NG-RAN. Only for ProSe communications does it name the cell, the radio interface and the relay UE of a 5G ProSe layer-2 remote UE. -/
def meetsNgranCondition (known : List Act) : Bool :=
  let has := known.contains
  (if has sidelinkIsProse then has advertisedByNgranCell && has providesProseOverNr && has authorizedFor5gProse && (!has layer2RemoteUe || has plmnOfRelay)
   else has providesV2xOrA2x && has authorizedForV2xOrA2x) &&
  !has (plmnIn noVoiceInN1) && !has (plmnIn n1NotAllowed) && !has (plmnIn satelliteNgranNotAllowed)

/-- The PLMN chosen for ProSe, V2X or A2X communication is an allowable one, advertised by the cell in the radio resources provisioned for the communication, and meets the condition for E-UTRA or the one for NG-RAN: it provides radio resources for the communication; it is in the list of PLMNs authorized for it; it is in none of the lists "PLMNs with E-UTRAN not allowed" and "PLMNs with satellite E-UTRAN not allowed", or in none of those for N1 mode without voice, for N1 mode not allowed and for satellite NG-RAN not allowed. In a new choice, the PLMNs on which the phone has failed to register are excluded. -/
abbrev sidelinkPlmnConditions : Rule (IdleDeed [sidelinkPlmnChoice]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSidelinkPlmn ∧ x.done = true
  demands x := x.is plmnAllowable ∧ (x.is advertisedByEutraCell ∨ x.is advertisedByNgranCell) ∧ (meetsEutraCondition x.known || meetsNgranCondition x.known) = true ∧ ¬ x.is failedOnPlmn
  respected := { deed := sidelinkPlmnChoice, known := [needsSidelinkPlmn, sidelinkIsProse, plmnAllowable, advertisedByNgranCell, providesProseOverNr, authorizedFor5gProse] }
  broken := { deed := sidelinkPlmnChoice, known := [needsSidelinkPlmn, sidelinkIsProse, plmnAllowable, advertisedByNgranCell, providesProseOverNr] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkPlmnConditions.watch : Watch sidelinkPlmnConditions where read := occasions [sidelinkPlmnChoice]

/-- If a PLMN meets these conditions, the phone attempts to register on it. -/
abbrev registersForSidelink : Rule (IdleDeed [registersOnSidelinkPlmn]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSidelinkPlmn ∧ x.is sidelinkPlmnFound
  demands x := x.done = true
  respected := { deed := registersOnSidelinkPlmn, known := [needsSidelinkPlmn, sidelinkPlmnFound] }
  broken := { deed := registersOnSidelinkPlmn, done := false, known := [needsSidelinkPlmn, sidelinkPlmnFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersForSidelink.watch : Watch registersForSidelink where read := occasions [registersOnSidelinkPlmn]

/-- The phone returns to the stored PLMN selection mode and uses the stored registered PLMN for further action if no PLMN meets the conditions, and when it no longer needs to perform the communication. -/
abbrev sidelinkPlmnRestored : Rule (IdleDeed [restoresPlmnMode, restoresRegistered]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is needsSidelinkPlmn ∧ x.is sidelinkChoiceFails) ∨ x.is sidelinkEnds
  demands x := x.done = true
  respected := { deed := restoresPlmnMode, known := [sidelinkEnds] }
  broken := { deed := restoresPlmnMode, done := false, known := [sidelinkEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkPlmnRestored.watch : Watch sidelinkPlmnRestored where read := occasions [restoresPlmnMode, restoresRegistered]

/-- If the registration on the selected PLMN fails due to PLMN not allowed, EPS services not allowed or 5GS services not allowed, or due to another cause whose handling requires updating a list of forbidden PLMNs, the phone updates the appropriate list. If the handling of the other cause does not require this, it remembers the PLMN as one on which it has failed to register. -/
abbrev sidelinkRefusalListed : Rule (IdleDeed [updatesForbiddenPlmns, remembersFailedPlmn]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onSidelinkPlmn ∧ (x.is refusedOnSidelinkPlmn ∨ x.is failedOtherwise)
  demands x := x.done = (if x.deed = updatesForbiddenPlmns then x.is refusedOnSidelinkPlmn || x.is failureUpdatesPlmnList else x.is failedOtherwise && !x.is failureUpdatesPlmnList)
  respected := { deed := updatesForbiddenPlmns, known := [onSidelinkPlmn, refusedOnSidelinkPlmn] }
  broken := { deed := updatesForbiddenPlmns, done := false, known := [onSidelinkPlmn, refusedOnSidelinkPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkRefusalListed.watch : Watch sidelinkRefusalListed where read := occasions [updatesForbiddenPlmns, remembersFailedPlmn]

/-- The ways open to the phone in the items iv) to vii). The communication in limited service state needs common radio resources of the PLMN and, after another cause, a PLMN of the cell that has refused the registration before with one of the three causes. -/
def sidelinkWays (known : List Act) : List String :=
  let has := known.contains
  if has refusedOnSidelinkPlmn then (if has commonSidelinkResources then [limitedSidelink] else []) ++ [returnToStoredPlmn, newSidelinkChoice]
  else if has failedOtherwise then (if has commonSidelinkResources && has refusedElsewhereForSidelink then [limitedSidelink] else []) ++ [returnToStoredPlmn, newSidelinkChoice]
  else if has sidelinkCoverageLost then [provisionedSidelink, returnToStoredPlmn]
  else (if has commonSidelinkResources then [limitedSidelink] else []) ++ [returnToStoredPlmn]

/-- After a failed registration on the selected PLMN, the phone does one of these, as it chooses: the communication in limited service state, on this PLMN, or after another cause on one of the same cell that has refused it before with one of the three causes, if the PLMN provides the common radio resources that it needs; return to the stored mode and registered PLMN; or a new choice. Out of the coverage of the selected PLMN, it uses provisioned radio resources or returns to the stored values; without a suitable cell on it, it performs the communication in limited service state, on the same condition, or returns to the stored values. -/
abbrev sidelinkPhoneGoesOn : Rule (IdleDeed [goesOnWith limitedSidelink, goesOnWith returnToStoredPlmn, goesOnWith newSidelinkChoice, goesOnWith provisionedSidelink, goesOnWith noWay]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is onSidelinkPlmn ∧ (x.is refusedOnSidelinkPlmn ∨ x.is failedOtherwise ∨ x.is sidelinkCoverageLost ∨ x.is noSuitableSidelinkCell)) ∧ x.done = true
  demands x := x.deed.value ∈ sidelinkWays x.known
  respected := { deed := goesOnWith limitedSidelink, known := [onSidelinkPlmn, refusedOnSidelinkPlmn, commonSidelinkResources] }
  broken := { deed := goesOnWith limitedSidelink, known := [onSidelinkPlmn, refusedOnSidelinkPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkPhoneGoesOn.watch : Watch sidelinkPhoneGoesOn where read := occasions [goesOnWith limitedSidelink, goesOnWith returnToStoredPlmn, goesOnWith newSidelinkChoice, goesOnWith provisionedSidelink, goesOnWith noWay]

/-- While it performs the communication in limited service state in one of these ways, the phone does not search for available and allowable PLMNs. -/
abbrev noSearchDuringSidelink : Rule (IdleDeed [searchAsAtSwitchOn, searchAsInvestigation]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is sidelinkWhileLimited
  demands x := x.done = false
  respected := { deed := searchAsAtSwitchOn, done := false, known := [sidelinkWhileLimited] }
  broken := { deed := searchAsAtSwitchOn, known := [sidelinkWhileLimited] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSearchDuringSidelink.watch : Watch noSearchDuringSidelink where read := occasions [searchAsAtSwitchOn, searchAsInvestigation]

/-- If the phone is switched off while on the PLMN selected for the communication and switched on again, it uses the stored registered PLMN as registered PLMN and behaves as 4.4.3.1 says. -/
abbrev sidelinkAfterSwitchOn : Rule (IdleDeed [restoresRegistered, proceduresOfSwitchOn]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ x.is switchedOffOnSidelink
  demands x := x.done = true
  respected := { deed := restoresRegistered, known := [switchedOn, switchedOffOnSidelink] }
  broken := { deed := restoresRegistered, done := false, known := [switchedOn, switchedOffOnSidelink] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkAfterSwitchOn.watch : Watch sidelinkAfterSwitchOn where read := occasions [restoresRegistered, proceduresOfSwitchOn]

/-- If the PLMN selected for the communication is a VPLMN, the phone does not periodically scan for higher priority PLMNs during the communication. -/
abbrev noPeriodicDuringSidelink : Rule (IdleDeed [periodicHigherPriority]) where
  sources := [⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is sidelinkGoesOn ∧ x.is onVplmn
  demands x := x.done = false
  respected := { deed := periodicHigherPriority, done := false, known := [sidelinkGoesOn, onVplmn] }
  broken := { deed := periodicHigherPriority, known := [sidelinkGoesOn, onVplmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPeriodicDuringSidelink.watch : Watch noPeriodicDuringSidelink where read := occasions [periodicHigherPriority]

def sidelinkSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, needsSidelinkPlmn), (.cause, sidelinkSelectionStarts), (.deed, storesDuplicates)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, needsSidelinkPlmn), (.cause, sidelinkSelectionStarts), (.deed, entersAutomaticPlmnMode)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, needsSidelinkPlmn), (.fact, sidelinkIsProse), (.fact, plmnAllowable), (.fact, advertisedByNgranCell), (.fact, providesProseOverNr), (.fact, authorizedFor5gProse), (.deed, sidelinkPlmnChoice)] ++
  story 17 "ue 4" [(.fact, isUe), (.fact, needsSidelinkPlmn), (.fact, sidelinkPlmnFound), (.deed, registersOnSidelinkPlmn)] ++
  story 21 "ue 5" [(.fact, isUe), (.cause, sidelinkEnds), (.deed, restoresPlmnMode)] ++
  story 24 "ue 6" [(.fact, isUe), (.fact, onSidelinkPlmn), (.fact, refusedOnSidelinkPlmn), (.deed, updatesForbiddenPlmns)] ++
  story 28 "ue 7" [(.fact, isUe), (.fact, onSidelinkPlmn), (.fact, refusedOnSidelinkPlmn), (.fact, commonSidelinkResources), (.deed, goesOnWith limitedSidelink)] ++
  story 33 "ue 8" [(.fact, isUe), (.fact, sidelinkWhileLimited), (.omission, searchAsAtSwitchOn)] ++
  story 36 "ue 9" [(.fact, isUe), (.cause, switchedOn), (.fact, switchedOffOnSidelink), (.deed, restoresRegistered)] ++
  story 40 "ue 10" [(.fact, isUe), (.fact, sidelinkGoesOn), (.fact, onVplmn), (.omission, periodicHigherPriority)]

def sidelinkSubject : Subject where
  title := "23.122: PLMN selection triggered by ProSe, V2X and A2X communication"
  members := [⟨sidelinkDuplicatesStored.watch⟩, ⟨sidelinkEntersAutomaticMode.watch⟩, ⟨sidelinkPlmnConditions.watch⟩, ⟨registersForSidelink.watch⟩,
    ⟨sidelinkPlmnRestored.watch⟩, ⟨sidelinkRefusalListed.watch⟩, ⟨sidelinkPhoneGoesOn.watch⟩, ⟨noSearchDuringSidelink.watch⟩,
    ⟨sidelinkAfterSwitchOn.watch⟩, ⟨noPeriodicDuringSidelink.watch⟩]
  scenario := sidelinkSubjectScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
