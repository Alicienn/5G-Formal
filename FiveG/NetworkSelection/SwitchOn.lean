import FiveG.NetworkSelection.Events

/-! What the phone does at switch-on, at recovery from lack of coverage, and when it stops operating in SNPN access operation mode, before any procedure of automatic or manual mode (23.122 4.4.3.1.0); the same for SNPNs (4.9.3.1.0). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Return to the registered PLMN -/

/-- The occasions of 4.4.3.1.0 and of 4.9.3.1.0. -/
def returnOccasion (known : List Act) : Bool := known.contains switchedOn || known.contains coverageRecovered || known.contains snpnModeEnds || known.contains snpnModeStarts
/-- The registered PLMN, last used for disaster roaming, is to be ignored at switch on. -/
def ignoresOldDisasterPlmn (known : List Act) : Bool :=
  known.contains switchedOn && known.contains registeredForbidden && known.contains registeredWasForDisaster && (known.contains (registered .non) || !known.contains registeredOffersDisaster || known.contains allowablePlmnAvailable)

/-- At switch-on, at recovery from lack of coverage, or when the phone stops operating in SNPN access operation mode, it selects the registered PLMN or an equivalent PLMN if it is available, unless it uses one of the alternative options of 4.4.3.1.0. With signal level enhanced network selection applicable, and not stopped by requirement v of 4.4.3.1.1, its signal must be equal to or greater than the threshold of the access technology. In the same way, at switch-on, at recovery from lack of coverage, or when it starts operating in SNPN access operation mode, it selects the registered SNPN or an equivalent SNPN if it is available. -/
abbrev selectsRegisteredPlmn : Rule (IdleDeed [registeredSelection]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.9.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := returnOccasion x.known = true ∧ x.is registeredAvailable ∧ ¬ x.is usesAlternative ∧ (x.is senseApplicable ∧ ¬ x.is senseStopped → x.is registeredStrongEnough) ∧ ignoresOldDisasterPlmn x.known = false
  demands x := x.done = true
  respected := { deed := registeredSelection, known := [switchedOn, registeredAvailable] }
  broken := { deed := registeredSelection, done := false, known := [switchedOn, registeredAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsRegisteredPlmn.watch : Watch selectsRegisteredPlmn where read := occasions [registeredSelection]

/-- At switch-on, the phone ignores the registered PLMN and its equivalent PLMNs if the registered PLMN is a forbidden PLMN with which it was registered for disaster roaming services, and the phone is registered via non-3GPP access connected to 5GCN, or no NG-RAN cell of this PLMN broadcasts the disaster related indication or a list that includes the UE determined PLMN with disaster condition, or an allowable PLMN is available. -/
abbrev ignoresDisasterPlmn : Rule (IdleDeed [registeredSelection]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ignoresOldDisasterPlmn x.known = true
  demands x := x.done = false
  respected := { deed := registeredSelection, done := false, known := [switchedOn, registeredForbidden, registeredWasForDisaster] }
  broken := { deed := registeredSelection, known := [switchedOn, registeredForbidden, registeredWasForDisaster] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresDisasterPlmn.watch : Watch ignoresDisasterPlmn where read := occasions [registeredSelection]

/-- At switch-on, at recovery from lack of coverage, or when the phone stops operating in SNPN access operation mode, and it is not in this mode: when signal level enhanced network selection is not applicable, or the phone has stopped applying it, it looks for the registered or equivalent PLMN with all the access technologies of which it is capable, and does not consider the thresholds stored in the USIM. -/
abbrev allTechnologiesForRegistered : Rule (IdleDeed [allTechnologiesSearch, thresholdUse]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := returnOccasion x.known = true ∧ ¬ x.is snpnModeStarts ∧ ¬ x.is snpnMode ∧ (¬ x.is senseApplicable ∨ x.is senseStopped)
  demands x := x.done = decide (x.deed = allTechnologiesSearch)
  respected := { deed := allTechnologiesSearch, known := [switchedOn] }
  broken := { deed := allTechnologiesSearch, done := false, known := [switchedOn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allTechnologiesForRegistered.watch : Watch allTechnologiesForRegistered where read := occasions [allTechnologiesSearch, thresholdUse]

/-- While signal level enhanced network selection applies and has not been stopped by requirement v of 4.4.3.1.1, the phone selects the registered or equivalent PLMN only over an access technology whose received signal is at or above the threshold of the USIM, never over one below it. -/
abbrev noWeakRegisteredTechnology : Rule (IdleDeed [weakTechnologySelection]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := returnOccasion x.known = true ∧ x.is senseApplicable ∧ ¬ x.is senseStopped
  demands x := x.done = false
  respected := { deed := weakTechnologySelection, done := false, known := [switchedOn, senseApplicable] }
  broken := { deed := weakTechnologySelection, known := [switchedOn, senseApplicable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noWeakRegisteredTechnology.watch : Watch noWeakRegisteredTechnology where read := occasions [weakTechnologySelection]

/-- As an alternative in automatic mode, the phone may register to an EHPLMN of which it finds coverage or, if the EHPLMN list is not present or is empty, to the available HPLMN, and not return to the registered or equivalent PLMN. In automatic SNPN selection mode, it may register to a subscribed SNPN, for the selected entry of the "list of subscriber data", of which it finds coverage, and not return to the registered or equivalent SNPN. -/
abbrev homeInstead : Rule (IdleDeed [homeRegistrationInstead]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.9.3.1.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := returnOccasion x.known = true ∧ x.is automaticMode ∧ ((x.is snpnMode ∧ x.is subscribedSnpnAvailable) ∨ (¬ x.is snpnMode ∧ x.is homeAvailable ∧ ¬ x.is homeOptionBarred ∧ (x.is senseApplicable → x.is homeStrongEnough)))
  demands x := x.done = true
  respected := { deed := homeRegistrationInstead, known := [switchedOn, automaticMode, homeAvailable] }
  broken := { deed := homeRegistrationInstead, done := false, known := [switchedOn, automaticMode, homeAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeInstead.watch : Watch homeInstead where read := occasions [homeRegistrationInstead]

/-- The phone uses this alternative only if the SIM configuration of the operator permits it and, when signal level enhanced network selection is applicable, only over an access technology for which the signal is equal to or greater than the threshold. The SIM configuration and the threshold do not concern SNPNs. -/
abbrev homeInsteadOnlyIf : Rule (IdleDeed [homeRegistrationInstead]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.9.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := (¬ x.is snpnMode → ¬ x.is homeOptionBarred ∧ (x.is senseApplicable → x.is homeStrongEnough)) ∧ x.is automaticMode
  respected := { deed := homeRegistrationInstead, known := [switchedOn, automaticMode, homeAvailable] }
  broken := { deed := homeRegistrationInstead, known := [switchedOn, automaticMode, homeAvailable, homeOptionBarred] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeInsteadOnlyIf.watch : Watch homeInsteadOnlyIf where read := occasions [homeRegistrationInstead]

/-- As an alternative in automatic mode, the phone may proceed with the automatic network selection procedure and not return to the registered PLMN: if this PLMN is in its "PLMNs where registration was aborted due to SOR"; if the last registered PLMN is in the lower selection-priority list; if the phone supports eCall and normal call and upper layers request to start an eCall; or if it is in eCall only mode. -/
abbrev automaticInstead : Rule (IdleDeed [automaticProcedureInstead]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is automaticMode ∧ (x.is registeredAbortedBySor ∨ x.is registeredInLspList ∨ (x.is supportsECallAndNormal ∧ x.is eCallAsked) ∨ x.is eCallOnly)
  demands x := x.done = true
  respected := { deed := automaticProcedureInstead, known := [switchedOn, automaticMode, registeredAbortedBySor] }
  broken := { deed := automaticProcedureInstead, done := false, known := [switchedOn, automaticMode, registeredAbortedBySor] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def automaticInstead.watch : Watch automaticInstead where read := occasions [automaticProcedureInstead]

/-- As an alternative in automatic mode, a phone that supports eCall and normal call, asked by upper layers to start an eCall, may proceed as 4.4.3.1.1 says for a phone in eCall only mode. -/
abbrev actsAsECallOnly : Rule (IdleDeed [automaticAsECallOnly]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is automaticMode ∧ x.is supportsECallAndNormal ∧ x.is eCallAsked
  demands x := x.done = true
  respected := { deed := automaticAsECallOnly, known := [usesAlternative, automaticMode, supportsECallAndNormal, eCallAsked] }
  broken := { deed := automaticAsECallOnly, done := false, known := [usesAlternative, automaticMode, supportsECallAndNormal, eCallAsked] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsAsECallOnly.watch : Watch actsAsECallOnly where read := occasions [automaticAsECallOnly]

/-- In A/Gb mode or GSM COMPACT, a phone with voice capability, or one that does not support packet services, does not search for CPBCCH carriers, except during the investigation scan. -/
abbrev noCpbcchSearch : Rule (IdleDeed [cpbcchSearch]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.4.3.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is inAGb ∨ x.is inGsmCompact) ∧ (x.is voiceCapable ∨ ¬ x.is supportsPacketServices) ∧ ¬ x.is investigationScan
  demands x := x.done = false
  respected := { deed := cpbcchSearch, done := false, known := [inAGb, voiceCapable] }
  broken := { deed := cpbcchSearch, known := [inAGb, voiceCapable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCpbcchSearch.watch : Watch noCpbcchSearch where read := occasions [cpbcchSearch]

def switchOnScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, switchedOn), (.fact, registeredAvailable), (.deed, registeredSelection)] ++
  story 5 "ue 2" [(.fact, isUe), (.cause, switchedOn), (.fact, registeredForbidden), (.fact, registeredWasForDisaster), (.omission, registeredSelection)] ++
  story 10 "ue 3" [(.fact, isUe), (.cause, switchedOn), (.deed, allTechnologiesSearch)] ++
  story 13 "ue 4" [(.fact, isUe), (.cause, switchedOn), (.fact, automaticMode), (.fact, homeAvailable), (.deed, homeRegistrationInstead)] ++
  story 18 "ue 5" [(.fact, isUe), (.cause, switchedOn), (.fact, automaticMode), (.fact, homeAvailable), (.deed, homeRegistrationInstead)] ++
  story 23 "ue 6" [(.fact, isUe), (.cause, switchedOn), (.fact, automaticMode), (.fact, registeredAbortedBySor), (.deed, automaticProcedureInstead)] ++
  story 28 "ue 7" [(.fact, isUe), (.fact, usesAlternative), (.fact, automaticMode), (.fact, supportsECallAndNormal), (.fact, eCallAsked), (.deed, automaticAsECallOnly)] ++
  story 34 "ue 8" [(.fact, isUe), (.fact, inAGb), (.fact, voiceCapable), (.omission, cpbcchSearch)] ++
  story 38 "ue 9" [(.fact, isUe), (.cause, switchedOn), (.fact, senseApplicable), (.omission, weakTechnologySelection)]

def switchOnSubject : Subject where
  title := "23.122: return to the registered PLMN"
  members := [⟨selectsRegisteredPlmn.watch⟩, ⟨ignoresDisasterPlmn.watch⟩, ⟨allTechnologiesForRegistered.watch⟩, ⟨homeInstead.watch⟩,
    ⟨homeInsteadOnlyIf.watch⟩, ⟨automaticInstead.watch⟩, ⟨actsAsECallOnly.watch⟩, ⟨noCpbcchSearch.watch⟩, ⟨noWeakRegisteredTechnology.watch⟩]
  scenario := switchOnScenario
  together := Or.inr (by decide +kernel)

/-! ## Mode and outcome at switch-on -/

/-- If successful registration is achieved, the phone indicates the selected PLMN. The same holds for the selected SNPN, except after a registration for onboarding services in SNPN. -/
abbrev selectedPlmnIndicated : Rule (IdleDeed [indicatesSelected]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.9.3.1.0"⟩, ⟨"23.122", "4.9.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is lrAccepted ∧ ¬ x.is registeringForOnboarding ∧ ¬ x.is registeredForOnboarding
  demands x := x.done = true
  respected := { deed := indicatesSelected, known := [lrAccepted] }
  broken := { deed := indicatesSelected, done := false, known := [lrAccepted] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedPlmnIndicated.watch : Watch selectedPlmnIndicated where read := occasions [indicatesSelected]

/-- At switch-on, a phone that provides the optional feature of user preferred PLMN selection operating mode at switch on uses this mode; otherwise it uses the PLMN selection mode that was used before switching off. In SNPN access operation mode, it uses the SNPN selection mode that was used before switching off. -/
abbrev modeAtSwitchOn : Rule (IdleDeed [usesPreferredMode, usesPreviousMode]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.9.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ ¬ x.is switchedOffOnCsg
  demands x := x.done = ((x.is hasPreferredMode && !x.is snpnMode) == (x.deed == usesPreferredMode))
  respected := { deed := usesPreferredMode, known := [switchedOn, hasPreferredMode] }
  broken := { deed := usesPreferredMode, done := false, known := [switchedOn, hasPreferredMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modeAtSwitchOn.watch : Watch modeAtSwitchOn where read := occasions [usesPreferredMode, usesPreviousMode]

/-- At switch-on in manual mode, if neither the registered PLMN nor an equivalent one is available, the phone may select and attempt registration on the highest priority EHPLMN if it is available or, without a list of EHPLMNs or with an empty one, on the HPLMN, instead of performing the manual procedure. -/
abbrev homeInManualMode : Rule (IdleDeed [homeSelectionInManual]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ x.is manualMode ∧ ¬ x.is registeredAvailable ∧ x.is homeAvailable
  demands x := x.done = true
  respected := { deed := homeSelectionInManual, known := [switchedOn, manualMode, homeAvailable] }
  broken := { deed := homeSelectionInManual, done := false, known := [switchedOn, manualMode, homeAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeInManualMode.watch : Watch homeInManualMode where read := occasions [homeSelectionInManual]

/-- A phone supporting CAG that does so follows requirement m) of 4.4.3.1.1. -/
abbrev cagAtManualHome : Rule (IdleDeed [followsCagRequirement]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsCag ∧ x.is attemptsHomeInManual
  demands x := x.done = true
  respected := { deed := followsCagRequirement, known := [supportsCag, attemptsHomeInManual] }
  broken := { deed := followsCagRequirement, done := false, known := [supportsCag, attemptsHomeInManual] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagAtManualHome.watch : Watch cagAtManualHome where read := occasions [followsCagRequirement]

/-- It remains in manual mode. -/
abbrev staysInManualMode : Rule (IdleDeed [leavesManualMode]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is attemptsHomeInManual
  demands x := x.done = false
  respected := { deed := leavesManualMode, done := false, known := [attemptsHomeInManual] }
  broken := { deed := leavesManualMode, known := [attemptsHomeInManual] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysInManualMode.watch : Watch staysInManualMode where read := occasions [leavesManualMode]

/-- If registration is not possible on recovery from lack of coverage because the registered PLMN is unavailable, a phone attached to GPRS services, attached via E-UTRAN or registered via the NG-RAN may continue looking for it for an implementation dependent time. In SNPN access operation mode, a phone may do so for the registered SNPN or an equivalent one. -/
abbrev mayKeepLooking : Rule (IdleDeed [continuedSearchForRegistered]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.9.3.1.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is coverageRecovered ∧ ¬ x.is registeredAvailable ∧ (x.is attachedToGprs ∨ x.is attachedEutran ∨ x.is (registered .gpp) ∨ x.is snpnMode)
  demands x := x.done = true
  respected := { deed := continuedSearchForRegistered, known := [coverageRecovered, registered .gpp] }
  broken := { deed := continuedSearchForRegistered, done := false, known := [coverageRecovered, registered .gpp] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayKeepLooking.watch : Watch mayKeepLooking where read := occasions [continuedSearchForRegistered]

def switchOnSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, lrAccepted), (.deed, indicatesSelected)] ++
  story 4 "ue 2" [(.fact, isUe), (.cause, switchedOn), (.fact, hasPreferredMode), (.deed, usesPreferredMode)] ++
  story 8 "ue 3" [(.fact, isUe), (.cause, switchedOn), (.fact, manualMode), (.fact, homeAvailable), (.deed, homeSelectionInManual)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, supportsCag), (.fact, attemptsHomeInManual), (.deed, followsCagRequirement)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, attemptsHomeInManual), (.omission, leavesManualMode)] ++
  story 20 "ue 6" [(.fact, isUe), (.fact, registered .gpp), (.cause, coverageRecovered), (.deed, continuedSearchForRegistered)]

def switchOnSecondSubject : Subject where
  title := "23.122: mode and outcome at switch-on"
  members := [⟨selectedPlmnIndicated.watch⟩, ⟨modeAtSwitchOn.watch⟩, ⟨homeInManualMode.watch⟩, ⟨cagAtManualHome.watch⟩,
    ⟨staysInManualMode.watch⟩, ⟨mayKeepLooking.watch⟩]
  scenario := switchOnSecondScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
