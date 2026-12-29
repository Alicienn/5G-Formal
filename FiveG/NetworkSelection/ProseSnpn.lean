import FiveG.NetworkSelection.Events

/-! SNPN selection triggered by ProSe communications (23.122 3.9A). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- When it needs to perform SNPN selection for ProSe communications, the phone stores a duplicate of the registered SNPN and of the SNPN selection mode in use before, unless this selection follows another SNPN selection due to ProSe communications. -/
abbrev snpnDuplicatesStored : Rule (IdleDeed [storesSnpnDuplicates]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSnpnForProse ∧ x.is proseSelectionStarts
  demands x := x.done = !x.is followsProseSelection
  respected := { deed := storesSnpnDuplicates, known := [needsSnpnForProse, proseSelectionStarts] }
  broken := { deed := storesSnpnDuplicates, done := false, known := [needsSnpnForProse, proseSelectionStarts] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnDuplicatesStored.watch : Watch snpnDuplicatesStored where read := occasions [storesSnpnDuplicates]

/-- It enters into automatic mode of SNPN selection. -/
abbrev proseEntersAutomaticMode : Rule (IdleDeed [entersAutomaticSnpnMode]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSnpnForProse ∧ x.is proseSelectionStarts
  demands x := x.done = true
  respected := { deed := entersAutomaticSnpnMode, known := [needsSnpnForProse, proseSelectionStarts] }
  broken := { deed := entersAutomaticSnpnMode, done := false, known := [needsSnpnForProse, proseSelectionStarts] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proseEntersAutomaticMode.watch : Watch proseEntersAutomaticMode where read := occasions [entersAutomaticSnpnMode]

/-- The phone chooses for ProSe communications only an allowable SNPN which is advertised by the NR cell operating in the radio resources provisioned for them, provides radio resources for 5G ProSe communications over NR PC5, is authorized for 5G ProSe communications over PC5, is advertised by the 5G ProSe layer-2 UE-to-network relay UE if the phone is a layer-2 remote UE, and is neither in the list of SNPNs where voice service was not possible in N1 mode nor in the list of those for which N1 mode was disabled after cause #27. A new choice also excludes the SNPNs on which the phone has failed to register. -/
abbrev proseSnpnConditions : Rule (IdleDeed [proseSnpnChoice]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSnpnForProse ∧ x.done = true
  demands x := x.is snpnAllowable ∧ x.is advertisedByNrCell ∧ x.is providesProseResources ∧ x.is authorizedForProse ∧ (x.is layer2RemoteUe → x.is snpnOfRelay) ∧ ¬ x.is noVoiceInN1There ∧ ¬ x.is n1DisabledThere ∧ ¬ x.is failedThere
  respected := { deed := proseSnpnChoice, known := [needsSnpnForProse, snpnAllowable, advertisedByNrCell, providesProseResources, authorizedForProse] }
  broken := { deed := proseSnpnChoice, known := [needsSnpnForProse, snpnAllowable, advertisedByNrCell, providesProseResources] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proseSnpnConditions.watch : Watch proseSnpnConditions where read := occasions [proseSnpnChoice]

/-- If an SNPN meets these conditions, the phone attempts to register on it. -/
abbrev registersForProse : Rule (IdleDeed [registersOnProseSnpn]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsSnpnForProse ∧ x.is proseSnpnFound
  demands x := x.done = true
  respected := { deed := registersOnProseSnpn, known := [needsSnpnForProse, proseSnpnFound] }
  broken := { deed := registersOnProseSnpn, done := false, known := [needsSnpnForProse, proseSnpnFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersForProse.watch : Watch registersForProse where read := occasions [registersOnProseSnpn]

/-- The phone returns to the stored SNPN selection mode and uses the stored registered SNPN for further action if none of the SNPNs meets the conditions, and when it no longer needs to perform ProSe communications. -/
abbrev storedSnpnRestored : Rule (IdleDeed [restoresSnpnMode, restoresSnpn]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is needsSnpnForProse ∧ x.is proseChoiceFails) ∨ x.is proseEnds
  demands x := x.done = true
  respected := { deed := restoresSnpnMode, known := [proseEnds] }
  broken := { deed := restoresSnpnMode, done := false, known := [proseEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedSnpnRestored.watch : Watch storedSnpnRestored where read := occasions [restoresSnpnMode, restoresSnpn]

/-- If the registration on the selected SNPN fails due to temporarily or permanently not authorized for this SNPN or 5GS services not allowed, or due to another cause whose handling requires updating a list of forbidden SNPNs, the phone updates the appropriate list. If the handling of the other cause does not require this, it remembers the SNPN as one on which it has failed to register. -/
abbrev refusalForProseListed : Rule (IdleDeed [updatesForbiddenSnpns, remembersFailedSnpn]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onProseSnpn ∧ (x.is refusedForProse ∨ x.is failedForOtherCause)
  demands x := x.done = (if x.deed = updatesForbiddenSnpns then x.is refusedForProse || x.is failureUpdatesList else x.is failedForOtherCause && !x.is failureUpdatesList)
  respected := { deed := updatesForbiddenSnpns, known := [onProseSnpn, refusedForProse] }
  broken := { deed := updatesForbiddenSnpns, done := false, known := [onProseSnpn, refusedForProse] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalForProseListed.watch : Watch refusalForProseListed where read := occasions [updatesForbiddenSnpns, remembersFailedSnpn]

/-- The ways open to the phone, as the letters A), B), C) of the items iv) to vii) say. ProSe communications in limited service state need common radio resources of the SNPN and, after another cause, an SNPN of the cell that has refused the registration before with one of the three causes. -/
def proseWays (known : List Act) : List String :=
  let has := known.contains
  if has refusedForProse then (if has commonProseResources then [limitedProse] else []) ++ [returnToStored, newProseChoice]
  else if has failedForOtherCause then (if has commonProseResources && has refusedElsewhereForProse then [limitedProse] else []) ++ [returnToStored, newProseChoice]
  else if has proseSnpnCoverageLost then [provisionedProse, returnToStored]
  else (if has commonProseResources then [limitedProse] else []) ++ [returnToStored]

/-- After a failed registration on the selected SNPN, the phone does one of these, as it chooses: ProSe communications in limited service state on this SNPN, or after another cause on one of the same cell that has refused it before with one of the three causes, if the SNPN provides common radio resources that it needs for them; return to the stored mode and registered SNPN; or a new choice. Out of the coverage of the selected SNPN, it uses provisioned radio resources or returns to the stored values; without a suitable cell on it, it performs ProSe communications in limited service state, on the same condition, or returns to the stored values. -/
abbrev proseGoesOn : Rule (IdleDeed [goesOnWith limitedProse, goesOnWith returnToStored, goesOnWith newProseChoice, goesOnWith provisionedProse, goesOnWith noWay]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is onProseSnpn ∧ (x.is refusedForProse ∨ x.is failedForOtherCause ∨ x.is proseSnpnCoverageLost ∨ x.is noSuitableProseCell)) ∧ x.done = true
  demands x := x.deed.value ∈ proseWays x.known
  respected := { deed := goesOnWith limitedProse, known := [onProseSnpn, refusedForProse, commonProseResources] }
  broken := { deed := goesOnWith limitedProse, known := [onProseSnpn, refusedForProse] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proseGoesOn.watch : Watch proseGoesOn where read := occasions [goesOnWith limitedProse, goesOnWith returnToStored, goesOnWith newProseChoice, goesOnWith provisionedProse, goesOnWith noWay]

/-- While it performs ProSe communications in limited service state, the phone does not search for available and allowable SNPNs. -/
abbrev noSearchDuringProse : Rule (IdleDeed [snpnSearchAsAtSwitchOn]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is proseInLimitedService
  demands x := x.done = false
  respected := { deed := snpnSearchAsAtSwitchOn, done := false, known := [proseInLimitedService] }
  broken := { deed := snpnSearchAsAtSwitchOn, known := [proseInLimitedService] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSearchDuringProse.watch : Watch noSearchDuringProse where read := occasions [snpnSearchAsAtSwitchOn]

/-- If the phone is switched off while on the SNPN selected for ProSe communications and switched on again, it uses the stored registered SNPN as registered SNPN and behaves as 4.9.3.1 says. -/
abbrev proseAfterSwitchOn : Rule (IdleDeed [restoresSnpn, snpnProceduresOfSwitchOn]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ x.is switchedOffOnProse
  demands x := x.done = true
  respected := { deed := restoresSnpn, known := [switchedOn, switchedOffOnProse] }
  broken := { deed := restoresSnpn, done := false, known := [switchedOn, switchedOffOnProse] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proseAfterSwitchOn.watch : Watch proseAfterSwitchOn where read := occasions [restoresSnpn, snpnProceduresOfSwitchOn]

/-- If the user initiates an SNPN selection while the phone is on this SNPN, the phone deletes the stored SNPN selection mode, uses the stored registered SNPN as registered SNPN, and follows the procedures of 4.9.3.1. -/
abbrev snpnSelectionOnProse : Rule (IdleDeed [deletesStoredSnpnMode, restoresSnpn, snpnProceduresOfSwitchOn]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onProseSnpn ∧ x.is snpnSelectionAsked
  demands x := x.done = true
  respected := { deed := deletesStoredSnpnMode, known := [onProseSnpn, snpnSelectionAsked] }
  broken := { deed := deletesStoredSnpnMode, done := false, known := [onProseSnpn, snpnSelectionAsked] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSelectionOnProse.watch : Watch snpnSelectionOnProse where read := occasions [deletesStoredSnpnMode, restoresSnpn, snpnProceduresOfSwitchOn]

/-- It deletes the stored registered SNPN once it has successfully registered to the SNPN then selected. -/
abbrev storedSnpnDeleted : Rule (IdleDeed [deletesStoredSnpn]) where
  sources := [⟨"23.122", "3.9A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectionLeftProse ∧ x.is snpnRegistered
  demands x := x.done = true
  respected := { deed := deletesStoredSnpn, known := [selectionLeftProse, snpnRegistered] }
  broken := { deed := deletesStoredSnpn, done := false, known := [selectionLeftProse, snpnRegistered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedSnpnDeleted.watch : Watch storedSnpnDeleted where read := occasions [deletesStoredSnpn]

def proseSnpnScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, needsSnpnForProse), (.cause, proseSelectionStarts), (.deed, storesSnpnDuplicates)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, needsSnpnForProse), (.cause, proseSelectionStarts), (.deed, entersAutomaticSnpnMode)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, needsSnpnForProse), (.fact, snpnAllowable), (.fact, advertisedByNrCell), (.fact, providesProseResources), (.fact, authorizedForProse), (.deed, proseSnpnChoice)] ++
  story 16 "ue 4" [(.fact, isUe), (.fact, needsSnpnForProse), (.fact, proseSnpnFound), (.deed, registersOnProseSnpn)] ++
  story 20 "ue 5" [(.fact, isUe), (.cause, proseEnds), (.deed, restoresSnpnMode)] ++
  story 23 "ue 6" [(.fact, isUe), (.fact, onProseSnpn), (.fact, refusedForProse), (.deed, updatesForbiddenSnpns)] ++
  story 27 "ue 7" [(.fact, isUe), (.fact, onProseSnpn), (.fact, refusedForProse), (.fact, commonProseResources), (.deed, goesOnWith limitedProse)] ++
  story 32 "ue 8" [(.fact, isUe), (.fact, proseInLimitedService), (.omission, snpnSearchAsAtSwitchOn)] ++
  story 35 "ue 9" [(.fact, isUe), (.cause, switchedOn), (.fact, switchedOffOnProse), (.deed, restoresSnpn)] ++
  story 39 "ue 10" [(.fact, isUe), (.fact, onProseSnpn), (.cause, snpnSelectionAsked), (.deed, deletesStoredSnpnMode)] ++
  story 43 "ue 11" [(.fact, isUe), (.fact, selectionLeftProse), (.cause, snpnRegistered), (.deed, deletesStoredSnpn)]

def proseSnpnSubject : Subject where
  title := "23.122: SNPN selection triggered by ProSe communications"
  members := [⟨snpnDuplicatesStored.watch⟩, ⟨proseEntersAutomaticMode.watch⟩, ⟨proseSnpnConditions.watch⟩, ⟨registersForProse.watch⟩,
    ⟨storedSnpnRestored.watch⟩, ⟨refusalForProseListed.watch⟩, ⟨proseGoesOn.watch⟩, ⟨noSearchDuringProse.watch⟩,
    ⟨proseAfterSwitchOn.watch⟩, ⟨snpnSelectionOnProse.watch⟩, ⟨storedSnpnDeleted.watch⟩]
  scenario := proseSnpnScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
