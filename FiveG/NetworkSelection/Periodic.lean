import FiveG.NetworkSelection.Events

/-! Periodic attempts in a VPLMN: when they are made, when they may wait, and the investigation scan (23.122 4.4.3.3, 4.4.3.4, 4.4.3.5). The timers are in `Timers.lean`, the choice of the PLMN in `Choice.lean`. -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Periodic attempts -/

/-- The three kinds of periodic attempts, as deeds. -/
def periodicDeeds : List Act := [periodicHigherPriority, periodicDisaster, periodicSense]
/-- The phone is in a state in which this kind of attempt is asked for: it is on a VPLMN (the first kind), registered or attached for disaster roaming services (the second), or signal level enhanced network selection is applicable and the averaged signal of the registered PLMN is below the threshold (the third). -/
def asksPeriodic (known : List Act) (deed : Act) : Bool :=
  let has := known.contains
  let disaster := has registeredForDisasterRoaming || has attachedForDisasterRoaming
  if deed = periodicHigherPriority then has onVplmn && !disaster && !(has senseApplicable && has registeredBelowThreshold) else if deed = periodicDisaster then disaster else has senseApplicable && has registeredBelowThreshold
/-- The phone has emergency services: attached for emergency bearer services, registered for emergency services, a PDN connection for emergency bearer services, a PDU session for emergency services. For a phone in disaster roaming, the text only names the last one. -/
def emergencyStops (known : List Act) (deed : Act) : Bool :=
  known.contains emergencyPduSession || (deed != periodicDisaster && (known.contains attachedForEmergency || known.contains registeredForEmergency || known.contains emergencyPdnConnection))
/-- The reasons for which this kind of attempt may be postponed. -/
def postponements (deed : Act) : List Act :=
  [inPowerSaving, receivingEmbms, waitingForEdrx, inRelaxedMonitoring, micoMode] ++
  (if deed = periodicDisaster then [receivingMbs, receivingMulticast, unavailabilityActive] else if deed = periodicSense then [accessStratumOff, unavailabilityActive, storeAndForwardWait] else [accessStratumOff, receivingMbs, receivingMulticast, unavailabilityActive, storeAndForwardWait])
/-- The phone may make a periodic attempt: automatic mode, no emergency services, idle mode or 5GMM-CONNECTED mode with RRC inactive indication. -/
def permitsPeriodic (known : List Act) (deed : Act) : Bool := known.contains automaticMode && !emergencyStops known deed && (known.contains rrcIdle || known.contains rrcInactive)

/-- When its timer expires, the phone attempts to obtain service on a better PLMN: on a higher priority one, if it is in a VPLMN and not registered or attached for disaster roaming services; on an allowable PLMN, if it is; on a combination with a signal at or above the threshold, if signal level enhanced network selection is applicable and the averaged signal of the registered PLMN is below the threshold. Clauses 3.1B to 3.1D make an exception for higher priority PLMNs during ProSe, V2X or A2X communication. -/
abbrev periodicAttemptsMade : Rule (IdleDeed periodicDeeds) where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is periodicTimerExpires ∧ asksPeriodic x.known x.deed = true ∧ permitsPeriodic x.known x.deed = true ∧ (postponements x.deed).all (fun p => !x.is p) = true ∧ ¬ x.is noPeriodicAttempts ∧ ¬ (x.deed = periodicHigherPriority ∧ x.is sidelinkGoesOn)
  demands x := x.done = true
  respected := { deed := periodicHigherPriority, known := [periodicTimerExpires, onVplmn, automaticMode, rrcIdle] }
  broken := { deed := periodicHigherPriority, done := false, known := [periodicTimerExpires, onVplmn, automaticMode, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicAttemptsMade.watch : Watch periodicAttemptsMade where read := occasions periodicDeeds

/-- Periodic attempts are only performed in automatic mode; not while the phone is attached for emergency bearer services, registered for emergency services, or has a PDU session for emergency services or a PDN connection for emergency bearer services (for a phone in disaster roaming, only the PDU session is named); in idle mode or in 5GMM-CONNECTED mode with RRC inactive indication; for a higher priority PLMN, when the phone is roaming; for disaster roaming, when it is registered or attached for it. -/
abbrev periodicAttemptsOnlyThen : Rule (IdleDeed periodicDeeds) where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := permitsPeriodic x.known x.deed = true ∧ (x.deed = periodicHigherPriority → x.is onVplmn) ∧ (x.deed = periodicDisaster → x.is registeredForDisasterRoaming ∨ x.is attachedForDisasterRoaming)
  respected := { deed := periodicHigherPriority, known := [periodicTimerExpires, onVplmn, automaticMode, rrcIdle] }
  broken := { deed := periodicHigherPriority, known := [periodicTimerExpires, onVplmn, automaticMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicAttemptsOnlyThen.watch : Watch periodicAttemptsOnlyThen where read := occasions periodicDeeds

/-- Periodic attempts may be postponed while the phone is in power saving mode, receives an eMBMS transport service in idle mode, is in relaxed monitoring or in MICO mode, and till the next eDRX occasion if it is configured with eDRX. So they may while its unavailability period is activated; except for signal level enhanced network selection, while it receives broadcast or multicast MBS services; except in disaster roaming, when the access stratum is deactivated due to discontinuous coverage and while T3451 or T3452 runs. -/
abbrev periodicAttemptsWait : Rule (IdleDeed (periodicDeeds.map postpones)) where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := periodicDeeds.any (fun d => x.deed == postpones d && (postponements d).any x.is) = true
  demands x := x.done = true
  respected := { deed := postpones periodicHigherPriority, known := [periodicTimerExpires, inPowerSaving] }
  broken := { deed := postpones periodicHigherPriority, done := false, known := [periodicTimerExpires, inPowerSaving] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicAttemptsWait.watch : Watch periodicAttemptsWait where read := occasions (periodicDeeds.map postpones)

/-- If the value stored for T indicates that no periodic attempts shall be made, none is made for a higher priority PLMN nor, in disaster roaming, for an allowable one. -/
abbrev noAttemptsIfToldSo : Rule (IdleDeed periodicDeeds) where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is noPeriodicAttempts ∧ x.deed ≠ periodicSense ∧ x.done = true
  demands x := x.is steeringAsksAttempt
  respected := { deed := periodicHigherPriority, known := [steeringAsksAttempt, onVplmn, automaticMode, rrcIdle, noPeriodicAttempts] }
  broken := { deed := periodicHigherPriority, known := [periodicTimerExpires, onVplmn, automaticMode, rrcIdle, noPeriodicAttempts] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAttemptsIfToldSo.watch : Watch noAttemptsIfToldSo where read := occasions periodicDeeds

/-- If the HPLMN, an EHPLMN or a higher priority PLMN is not found, or if the highest priority PLMN available is the current one or an equivalent one that is not in the "PLMNs where registration was aborted due to SOR", the phone remains on the VPLMN. -/
abbrev remainsOnVplmn : Rule (IdleDeed [remainsOnCurrent]) where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onVplmn ∧ (x.is noHigherPriorityFound ∨ x.is bestIsCurrentOrEquivalent)
  demands x := x.done = true
  respected := { deed := remainsOnCurrent, known := [noHigherPriorityFound, onVplmn] }
  broken := { deed := remainsOnCurrent, done := false, known := [noHigherPriorityFound, onVplmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainsOnVplmn.watch : Watch remainsOnVplmn where read := occasions [remainsOnCurrent]

def periodicScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, onVplmn), (.fact, automaticMode), (.fact, rrcIdle), (.cause, periodicTimerExpires), (.deed, periodicHigherPriority)] ++
  story 7 "ue 2" [(.fact, isUe), (.fact, onVplmn), (.fact, automaticMode), (.fact, rrcIdle), (.cause, periodicTimerExpires), (.deed, periodicHigherPriority)] ++
  story 13 "ue 3" [(.fact, isUe), (.fact, inPowerSaving), (.cause, periodicTimerExpires), (.deed, postpones periodicHigherPriority)] ++
  story 17 "ue 4" [(.fact, isUe), (.fact, onVplmn), (.fact, automaticMode), (.fact, rrcIdle), (.fact, noPeriodicAttempts), (.cause, steeringAsksAttempt), (.deed, periodicHigherPriority)] ++
  story 24 "ue 5" [(.fact, isUe), (.fact, onVplmn), (.cause, noHigherPriorityFound), (.deed, remainsOnCurrent)]

def periodicSubject : Subject where
  title := "23.122: periodic attempts"
  members := [⟨periodicAttemptsMade.watch⟩, ⟨periodicAttemptsOnlyThen.watch⟩, ⟨periodicAttemptsWait.watch⟩, ⟨noAttemptsIfToldSo.watch⟩,
    ⟨remainsOnVplmn.watch⟩]
  scenario := periodicScenario
  together := Or.inr (by decide +kernel)

/-! ## Running and signal level timers -/

/-- The phone does not stop timer T, nor TSENSE, when it activates power saving mode, MICO mode or its unavailability period, nor when the access stratum is deactivated due to discontinuous coverage. The text does not say the last for T in disaster roaming. -/
abbrev searchTimersRunOn : Rule (IdleDeed [stops timerT, stops timerTsense]) where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is activatesPowerSaving ∨ x.is activatesMico ∨ x.is activatesUnavailability ∨ x.is deactivatesAccessStratum) ∧ ¬ (x.deed = stops timerT ∧ x.is deactivatesAccessStratum ∧ (x.is registeredForDisasterRoaming ∨ x.is attachedForDisasterRoaming))
  demands x := x.done = false
  respected := { deed := stops timerT, done := false, known := [activatesPowerSaving] }
  broken := { deed := stops timerT, known := [activatesPowerSaving] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchTimersRunOn.watch : Watch searchTimersRunOn where read := occasions [stops timerT, stops timerTsense]

/-- If T expires while TSENSE runs and the averaged signal of the registered PLMN is below the threshold, the phone stops TSENSE and performs the actions for signal level enhanced network selection instead of the action for T. -/
abbrev senseTimerStopped : Rule (IdleDeed [stops timerTsense, senseActions, actionsOfT]) where
  sources := [⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (expires timerT) ∧ x.is senseTimerRuns ∧ x.is registeredBelowThreshold
  demands x := x.done = !decide (x.deed = actionsOfT)
  respected := { deed := stops timerTsense, known := [expires timerT, senseTimerRuns, registeredBelowThreshold] }
  broken := { deed := stops timerTsense, done := false, known := [expires timerT, senseTimerRuns, registeredBelowThreshold] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def senseTimerStopped.watch : Watch senseTimerStopped where read := occasions [stops timerTsense, senseActions, actionsOfT]

/-- When the phone detects, upon registration or later, that the signal of the current cell of the registered PLMN is below the threshold, it starts TSENSE if it is not already running. -/
abbrev senseTimerStarted : Rule (IdleDeed [starts timerTsense]) where
  sources := [⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is senseApplicable ∧ x.is signalBelowThreshold
  demands x := x.done = !x.is senseTimerRuns
  respected := { deed := starts timerTsense, known := [signalBelowThreshold, senseApplicable] }
  broken := { deed := starts timerTsense, done := false, known := [signalBelowThreshold, senseApplicable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def senseTimerStarted.watch : Watch senseTimerStarted where read := occasions [starts timerTsense]

/-- If at the expiry of TSENSE the averaged signal of the registered PLMN is equal to or greater than the threshold, the phone stays on the current selected PLMN. -/
abbrev staysIfSignalIsBack : Rule (IdleDeed [leavesSelectedPlmn]) where
  sources := [⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (expires timerTsense) ∧ ¬ x.is registeredBelowThreshold
  demands x := x.done = false
  respected := { deed := leavesSelectedPlmn, done := false, known := [expires timerTsense] }
  broken := { deed := leavesSelectedPlmn, known := [expires timerTsense] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysIfSignalIsBack.watch : Watch staysIfSignalIsBack where read := occasions [leavesSelectedPlmn]

def periodicSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, activatesPowerSaving), (.omission, stops timerT)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, senseTimerRuns), (.fact, registeredBelowThreshold), (.cause, expires timerT), (.deed, stops timerTsense)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, senseApplicable), (.cause, signalBelowThreshold), (.deed, starts timerTsense)] ++
  story 13 "ue 4" [(.fact, isUe), (.cause, expires timerTsense), (.omission, leavesSelectedPlmn)]

def periodicSecondSubject : Subject where
  title := "23.122: running and signal level timers"
  members := [⟨searchTimersRunOn.watch⟩, ⟨senseTimerStopped.watch⟩, ⟨senseTimerStarted.watch⟩, ⟨staysIfSignalIsBack.watch⟩]
  scenario := periodicSecondScenario
  together := Or.inr (by decide +kernel)

/-! ## Investigation scan -/

/-- The procedure is supported if the ME supports GSM COMPACT. -/
abbrev investigationMandatory : Rule (IdleDeed [supportsInvestigation]) where
  sources := [⟨"23.122", "4.4.3.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsCompact
  demands x := x.done = true
  respected := { deed := supportsInvestigation, known := [supportsCompact] }
  broken := { deed := supportsInvestigation, done := false, known := [supportsCompact] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def investigationMandatory.watch : Watch investigationMandatory where read := occasions [supportsInvestigation]

/-- Otherwise its support is optional. -/
abbrev investigationOptional : Rule (IdleDeed [supportsInvestigation]) where
  sources := [⟨"23.122", "4.4.3.4"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := ¬ x.is supportsCompact
  demands x := x.done = true
  respected := { deed := supportsInvestigation }
  broken := { deed := supportsInvestigation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def investigationOptional.watch : Watch investigationOptional where read := occasions [supportsInvestigation]

/-- The conditions of the investigation scan: indicated on the SIM, in automatic mode, for a phone capable of both GSM voice and packet service, the selected PLMN not being the highest prioritized one in the current country. -/
def permitsInvestigation (known : List Act) : Bool := known.contains investigationOnSim && known.contains automaticMode && known.contains voiceCapable && known.contains supportsPacketServices && !known.contains onHighestPlmn

/-- If indicated on the SIM, a phone capable of both GSM voice and packet service investigates if there is service from a higher prioritized PLMN not offering GSM voice service, among the HPLMN or its EHPLMNs and the PLMNs of the selector on the SIM, scanning as steps i to iii of 4.4.3.1.1 require without requirements a and b: after each successful PLMN selection and registration, when it is in idle mode, and when it is unable to obtain normal service from a PLMN. -/
abbrev investigationMade : Rule (IdleDeed [performsInvestigation]) where
  sources := [⟨"23.122", "4.4.3.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsInvestigationScan ∧ permitsInvestigation x.known = true ∧ ((x.is selectionAndRegistrationDone ∧ x.is rrcIdle) ∨ x.is normalServiceLost)
  demands x := x.done = true
  respected := { deed := performsInvestigation, known := [normalServiceLost, supportsInvestigationScan, investigationOnSim, automaticMode, voiceCapable, supportsPacketServices] }
  broken := { deed := performsInvestigation, done := false, known := [normalServiceLost, supportsInvestigationScan, investigationOnSim, automaticMode, voiceCapable, supportsPacketServices] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def investigationMade.watch : Watch investigationMade where read := occasions [performsInvestigation]

/-- The scan is restricted to automatic mode, is only performed by a phone capable of both voice and packet data, and only if the selected PLMN is not already the highest prioritized one in the current country. -/
abbrev investigationOnlyThen : Rule (IdleDeed [performsInvestigation]) where
  sources := [⟨"23.122", "4.4.3.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := x.is automaticMode ∧ x.is voiceCapable ∧ x.is supportsPacketServices ∧ ¬ x.is onHighestPlmn
  respected := { deed := performsInvestigation, known := [normalServiceLost, supportsInvestigationScan, investigationOnSim, automaticMode, voiceCapable, supportsPacketServices] }
  broken := { deed := performsInvestigation, known := [normalServiceLost, investigationOnSim, voiceCapable, supportsPacketServices] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def investigationOnlyThen.watch : Watch investigationOnlyThen where read := occasions [performsInvestigation]

/-- The scan after a selection and registration may rely on the information of the PLMN selection already performed. -/
abbrev investigationMayReuse : Rule (IdleDeed [reusesSelectionInformation]) where
  sources := [⟨"23.122", "4.4.3.4"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is selectionAndRegistrationDone
  demands x := x.done = true
  respected := { deed := reusesSelectionInformation, known := [selectionAndRegistrationDone] }
  broken := { deed := reusesSelectionInformation, done := false, known := [selectionAndRegistrationDone] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def investigationMayReuse.watch : Watch investigationMayReuse where read := occasions [reusesSelectionInformation]

/-- After the scan, the phone returns to the registered PLMN. If it found a higher prioritized PLMN not offering GSM voice service, it indicates this to the user, and does not select this PLMN unless the user requests it. -/
abbrev returnsAfterInvestigation : Rule (IdleDeed [returnsToRegistered, indicatesHigherPlmn, selectsHigherPlmn]) where
  sources := [⟨"23.122", "4.4.3.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is investigationEnds ∧ x.deed = returnsToRegistered) ∨ (x.is investigationEnds ∧ x.is foundHigherWithoutVoice ∧ (x.deed = indicatesHigherPlmn ∨ x.deed = selectsHigherPlmn))
  demands x := x.done = !decide (x.deed = selectsHigherPlmn)
  respected := { deed := returnsToRegistered, known := [investigationEnds] }
  broken := { deed := returnsToRegistered, done := false, known := [investigationEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnsAfterInvestigation.watch : Watch returnsAfterInvestigation where read := occasions [returnsToRegistered, indicatesHigherPlmn, selectsHigherPlmn]

def periodicThirdScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsCompact), (.deed, supportsInvestigation)] ++
  story 4 "ue 2" [(.fact, isUe), (.deed, supportsInvestigation)] ++
  story 6 "ue 3" [(.fact, isUe), (.fact, supportsInvestigationScan), (.fact, investigationOnSim), (.fact, automaticMode), (.fact, voiceCapable), (.fact, supportsPacketServices), (.cause, normalServiceLost), (.deed, performsInvestigation)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, supportsInvestigationScan), (.fact, investigationOnSim), (.fact, automaticMode), (.fact, voiceCapable), (.fact, supportsPacketServices), (.cause, normalServiceLost), (.deed, performsInvestigation)] ++
  story 22 "ue 5" [(.fact, isUe), (.cause, selectionAndRegistrationDone), (.deed, reusesSelectionInformation)] ++
  story 25 "ue 6" [(.fact, isUe), (.cause, investigationEnds), (.deed, returnsToRegistered)]

def periodicThirdSubject : Subject where
  title := "23.122: investigation scan"
  members := [⟨investigationMandatory.watch⟩, ⟨investigationOptional.watch⟩, ⟨investigationMade.watch⟩, ⟨investigationOnlyThen.watch⟩,
    ⟨investigationMayReuse.watch⟩, ⟨returnsAfterInvestigation.watch⟩]
  scenario := periodicThirdScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
