import FiveG.NetworkSelection.Events

/-! The lists of PLMNs where an access technology or a capability is not used: what they hold, for how long, and what they change (23.122 3.1, 3.2, 4.9.3.0). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Lists of PLMNs without a capability -/

/-- A list of PLMNs, or of SNPNs, where a capability of the phone was disabled. `disabled`: what makes the phone put the PLMN there. `condition`: what the phone then is. `strength`: whether the text says that it shall, should or may do so.
From: 23.122 3.1, 23.122 4.9.3.0 -/
structure CapabilityList where
  list : String
  timer : String
  disabled : Act
  condition : List Act
  strength : Strength
def capabilityLists : List CapabilityList :=
  [⟨noVoiceInEutran, timerTd, eutraReenabled, [voiceCentric], .should⟩, ⟨eutranNotAllowed, timerTe, eutraDisabledNotAllowed, [disablingEutra], .must⟩,
   ⟨satelliteNgranNotAllowed, timerTs, satelliteNgranDisabledNotAllowed, [disablingSatelliteNgran], .must⟩, ⟨satelliteEutranNotAllowed, timerTl, satelliteEutranDisabledNotAllowed, [disablingSatelliteEutran], .must⟩,
   ⟨noVoiceInN1, timerTf, n1DisabledForVoice, [voiceCentric], .should⟩, ⟨noVoiceInSatelliteNgran, timerTw, satelliteNgranDisabledForVoice, [voiceCentric], .should⟩,
   ⟨n1NotAllowed, timerTg, n1DisabledAfterCause27, [], .should⟩, ⟨nbIotNotAllowed, timerTh, nbIotDisabled, [inNbS1], .may⟩,
   ⟨n1DisabledSnpns, timerTj, n1DisabledInSnpnAfterCause27, [], .should⟩, ⟨noVoiceSnpns, timerTk, n1DisabledInSnpnForVoice, [voiceCentric], .should⟩]
def CapabilityList.shall (r : CapabilityList) : Bool := match r.strength with | .must => true | _ => false
def CapabilityList.should (r : CapabilityList) : Bool := match r.strength with | .should => true | _ => false
def CapabilityList.may (r : CapabilityList) : Bool := match r.strength with | .may => true | _ => false
/-- The entry of the PLMN and the start of the timer, which only happens if the timer is not already running. -/
def capabilityDeeds : List Act := capabilityLists.flatMap fun r => [addsTo r.list, starts r.timer]
/-- The capability of this list has just been disabled in the PLMN, and the deed is the entry of the PLMN or the start of the timer. -/
def CapabilityList.asksFor (r : CapabilityList) (known : List Act) (deed : Act) : Bool :=
  known.contains r.disabled && r.condition.all known.contains && (deed == addsTo r.list || (deed == starts r.timer && !known.contains timerAlreadyRuns))

/-- When the phone disables E-UTRA, satellite NG-RAN or satellite E-UTRAN on a PLMN because this technology is not allowed there, and it supports this disabling for cause #15 and is configured for it, it adds the PLMN to the list and starts TE, TS or TL if this timer is not already running. -/
abbrev capabilityListed : Rule (IdleDeed capabilityDeeds) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := capabilityLists.any (fun r => r.shall && r.asksFor x.known x.deed) = true
  demands x := x.done = true
  respected := { deed := addsTo eutranNotAllowed, known := [eutraDisabledNotAllowed, disablingEutra] }
  broken := { deed := addsTo eutranNotAllowed, done := false, known := [eutraDisabledNotAllowed, disablingEutra] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityListed.watch : Watch capabilityListed where read := occasions capabilityDeeds

/-- The phone should add the PLMN to the list, and start TD, TF, TW or TG if this timer is not already running: when it re-enables, at a PLMN selection, the E-UTRA capability that it had disabled, or disables N1 mode or satellite NG-RAN because IMS voice was not available, if its usage setting is "voice centric"; and when it disables N1 mode after cause #27. In the same way, when it disables N1 mode in an SNPN after cause #27, or because IMS voice was not available with the usage setting "voice centric", it should add the SNPN to the list of those for which N1 mode was disabled, or of those where voice service was not possible in N1 mode, and start TJ or TK. -/
abbrev capabilityShouldBeListed : Rule (IdleDeed capabilityDeeds) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := capabilityLists.any (fun r => r.should && r.asksFor x.known x.deed) = true
  demands x := x.done = true
  respected := { deed := addsTo n1NotAllowed, known := [n1DisabledAfterCause27] }
  broken := { deed := addsTo n1NotAllowed, done := false, known := [n1DisabledAfterCause27] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityShouldBeListed.watch : Watch capabilityShouldBeListed where read := occasions capabilityDeeds

/-- In NB-S1 mode, when the phone disables its NB-IoT capability because of cause #15 with the extended EMM cause "NB-IoT not allowed", it may add the PLMN to the "PLMNs with NB-IoT not allowed" and start TH if it is not already running. -/
abbrev nbIotMayBeListed : Rule (IdleDeed capabilityDeeds) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := capabilityLists.any (fun r => r.may && r.asksFor x.known x.deed) = true
  demands x := x.done = true
  respected := { deed := addsTo nbIotNotAllowed, known := [nbIotDisabled, inNbS1] }
  broken := { deed := addsTo nbIotNotAllowed, done := false, known := [nbIotDisabled, inNbS1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nbIotMayBeListed.watch : Watch nbIotMayBeListed where read := occasions capabilityDeeds

/-- The timers that the text starts only when they do not run yet: TD has no such condition. -/
def CapabilityList.startsOnlyIdle (r : CapabilityList) : Bool := r.timer != timerTd

/-- TE, TS and TL, which the phone must start on a new entry if they do not run yet, are not started again by a new entry while they run. Nor is TH: the phone is only allowed to start it when it does not run, and nothing else starts it. For TF, TG, TW, TJ and TK the condition is a recommendation, and TD has none. -/
abbrev timerNotRestarted : Rule (IdleDeed capabilityDeeds) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is timerAlreadyRuns ∧ capabilityLists.any (fun r => (r.shall || r.may) && x.deed == starts r.timer && x.is r.disabled) = true
  demands x := x.done = false
  respected := { deed := starts timerTe, done := false, known := [eutraDisabledNotAllowed, disablingEutra, timerAlreadyRuns] }
  broken := { deed := starts timerTe, known := [eutraDisabledNotAllowed, disablingEutra, timerAlreadyRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerNotRestarted.watch : Watch timerNotRestarted where read := occasions capabilityDeeds

/-- TF, TG and TW for PLMNs, TJ and TK for SNPNs, which the phone should start on a new entry if they do not run yet, should not be started again by a new entry while they run. TH, whose start is only allowed, is in `timerNotRestarted`; TD, which has no such condition, is left out. -/
abbrev timerShouldNotBeRestarted : Rule (IdleDeed capabilityDeeds) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.is timerAlreadyRuns ∧ capabilityLists.any (fun r => r.should && r.startsOnlyIdle && x.deed == starts r.timer && x.is r.disabled) = true
  demands x := x.done = false
  respected := { deed := starts timerTg, done := false, known := [n1DisabledAfterCause27, timerAlreadyRuns] }
  broken := { deed := starts timerTg, known := [n1DisabledAfterCause27, timerAlreadyRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerShouldNotBeRestarted.watch : Watch timerShouldNotBeRestarted where read := occasions capabilityDeeds

/-- A phone that supports the disabling of E-UTRA, satellite NG-RAN or satellite E-UTRAN for cause #15, and for which the corresponding parameter is present and enabled, maintains the list for it. One that supports access technology utilization control maintains the "PLMNs with associated access technology restrictions". -/
abbrev listsKept : Rule (IdleDeed [maintains eutranNotAllowed, maintains satelliteNgranNotAllowed, maintains satelliteEutranNotAllowed, maintains restrictedTechnologies]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = maintains eutranNotAllowed ∧ x.is disablingEutra) ∨ (x.deed = maintains satelliteNgranNotAllowed ∧ x.is disablingSatelliteNgran) ∨ (x.deed = maintains satelliteEutranNotAllowed ∧ x.is disablingSatelliteEutran) ∨ (x.deed = maintains restrictedTechnologies ∧ x.is supportsUtilizationControl)
  demands x := x.done = true
  respected := { deed := maintains eutranNotAllowed, known := [disablingEutra] }
  broken := { deed := maintains eutranNotAllowed, done := false, known := [disablingEutra] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsKept.watch : Watch listsKept where read := occasions [maintains eutranNotAllowed, maintains satelliteNgranNotAllowed, maintains satelliteEutranNotAllowed, maintains restrictedTechnologies]

/-- The phone should maintain the lists of the PLMNs where voice service was not possible in N1 mode, where it was not possible over satellite NG-RAN in N1 mode, and where N1 mode is not allowed for 3GPP access. So should it the lists of SNPNs for which N1 mode was disabled after cause #27, and where it was disabled because IMS voice was not available and the usage setting was "voice centric". -/
abbrev listsShouldBeKept : Rule (IdleDeed [maintains noVoiceInN1, maintains noVoiceInSatelliteNgran, maintains n1NotAllowed, maintains n1DisabledSnpns, maintains noVoiceSnpns]) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.deed ∈ [maintains n1DisabledSnpns, maintains noVoiceSnpns] → x.is enabledForSnpn
  demands x := x.done = true
  respected := { deed := maintains noVoiceInN1 }
  broken := { deed := maintains noVoiceInN1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsShouldBeKept.watch : Watch listsShouldBeKept where read := occasions [maintains noVoiceInN1, maintains noVoiceInSatelliteNgran, maintains n1NotAllowed, maintains n1DisabledSnpns, maintains noVoiceSnpns]

/-- The phone may support the disabling of E-UTRA, of satellite NG-RAN and of satellite E-UTRAN for cause #15; in NB-S1 mode, it may maintain the "PLMNs with NB-IoT not allowed". -/
abbrev optionsOfTheLists : Rule (IdleDeed [supportsDisabling eutraName, supportsDisabling satelliteNgranName, supportsDisabling satelliteEutranName, maintains nbIotNotAllowed]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.deed = maintains nbIotNotAllowed → x.is inNbS1
  demands x := x.done = true
  respected := { deed := supportsDisabling eutraName }
  broken := { deed := supportsDisabling eutraName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOfTheLists.watch : Watch optionsOfTheLists where read := occasions [supportsDisabling eutraName, supportsDisabling satelliteNgranName, supportsDisabling satelliteEutranName, maintains nbIotNotAllowed]

/-- The entries into the lists of PLMNs, or of SNPNs, without a capability. -/
def capabilityEntries : List Act := capabilityLists.map (addsTo ·.list)
/-- Each of these lists is the list of the networks where the phone disabled a capability for one reason, in one condition, or for TD where it re-enabled the E-UTRA capability that it had disabled: a network enters it only when this has just happened. Starting the timer of a list has no such bound in the text. -/
abbrev capabilityEntryHasItsReason : Rule (IdleDeed capabilityEntries) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := capabilityLists.any (fun r => x.deed == addsTo r.list && x.known.contains r.disabled && r.condition.all x.known.contains) = true
  respected := { deed := addsTo eutranNotAllowed, known := [eutraDisabledNotAllowed, disablingEutra] }
  broken := { deed := addsTo n1NotAllowed, known := [eutraDisabledNotAllowed, disablingEutra] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityEntryHasItsReason.watch : Watch capabilityEntryHasItsReason where read := occasions capabilityEntries

def capabilityListsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, disablingEutra), (.cause, eutraDisabledNotAllowed), (.deed, addsTo eutranNotAllowed)] ++
  story 5 "ue 2" [(.fact, isUe), (.cause, n1DisabledAfterCause27), (.deed, addsTo n1NotAllowed)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, inNbS1), (.cause, nbIotDisabled), (.deed, addsTo nbIotNotAllowed)] ++
  story 12 "ue 4" [(.fact, isUe), (.fact, disablingEutra), (.fact, timerAlreadyRuns), (.cause, eutraDisabledNotAllowed), (.omission, starts timerTe)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, disablingEutra), (.deed, maintains eutranNotAllowed)] ++
  story 20 "ue 6" [(.fact, isUe), (.deed, maintains noVoiceInN1)] ++
  story 22 "ue 7" [(.fact, isUe), (.deed, supportsDisabling eutraName)] ++
  story 25 "ue 8" [(.fact, isUe), (.fact, timerAlreadyRuns), (.cause, n1DisabledAfterCause27), (.omission, starts timerTg)]

def capabilityListsSubject : Subject where
  title := "23.122: lists of PLMNs without a capability"
  members := [⟨capabilityListed.watch⟩, ⟨capabilityShouldBeListed.watch⟩, ⟨nbIotMayBeListed.watch⟩, ⟨timerNotRestarted.watch⟩,
    ⟨timerShouldNotBeRestarted.watch⟩, ⟨listsKept.watch⟩, ⟨listsShouldBeKept.watch⟩, ⟨optionsOfTheLists.watch⟩, ⟨capabilityEntryHasItsReason.watch⟩]
  scenario := capabilityListsScenario
  together := Or.inr (by decide +kernel)

/-! ## What ends or passes over the lists -/

/-- What deletes all that is stored in a list: the switch off, the removal of the SIM, the expiry of its timer and, for some, other events. -/
def deletionCauses : List (String × List Act) :=
  let both := [isOff, uiccRemoved]
  [(laRoaming, forbiddenAreaPeriod :: both), (taRoaming, forbiddenAreaPeriod :: both), (laRegional, forbiddenAreaPeriod :: both), (taRegional, forbiddenAreaPeriod :: both), (ta5Regional, forbiddenAreaPeriod :: both),
   (n1DisabledSnpns, expires timerTj :: subscriberEntriesUpdated :: both), (noVoiceSnpns, expires timerTk :: subscriberEntriesUpdated :: both), (equivalentSnpns, [uiccRemoved, subscriberEntriesUpdated]), (forbiddenExtension, both), (forbiddenForGprs, both),
   (noVoiceInEutran, expires timerTd :: voiceBackInEutran :: voiceDomainChanges :: both), (eutranNotAllowed, expires timerTe :: both), (satelliteNgranNotAllowed, expires timerTs :: both), (satelliteEutranNotAllowed, expires timerTl :: both),
   (noVoiceInN1, expires timerTf :: voiceBackInN1 :: usageChangesForN1 :: both), (noVoiceInSatelliteNgran, expires timerTw :: voiceBackInSatelliteNgran :: usageChangesForSatelliteNgran :: both),
   (n1NotAllowed, expires timerTg :: both), (nbIotNotAllowed, expires timerTh :: both), (restrictedTechnologies, [uiccRemoved])]
/-- The lists that are kept over these events. -/
def keptOver : List (String × List Act) := [(forbiddenPlmns, [isOff, uiccRemoved]), (restrictedTechnologies, [isOff]), (equivalentSnpns, [isOff])]
def allDeletions : List Act := deletes forbiddenPlmns :: deletionCauses.map fun r => deletes r.1

/-- At switch off and at the removal of the SIM, the phone deletes its lists of forbidden areas for roaming, the extension of the "forbidden PLMNs", the "forbidden PLMNs for GPRS service" and the lists of PLMNs without a capability. The areas are also deleted periodically; the others when their timer expires; those about voice when the upper layers indicate that voice is available in the IMS in a cell of the PLMN and technology concerned, or when the voice domain configuration or the usage setting changes so that the disabling is no longer necessary. The access technology restrictions are deleted when the USIM is removed. The lists of forbidden areas for regional provision of service are deleted as those for roaming are; those of 5GS that belong to an SNPN have rules of their own. The lists of SNPNs for which N1 mode was disabled, or where voice service was not possible in N1 mode, are deleted at switch off, at the removal of the USIM, when TJ or TK expires, and when the entries of the "list of subscriber data" for the SNPNs are updated; a list of equivalent SNPNs, when the USIM is removed or its entry of the "list of subscriber data" is updated. -/
abbrev listsDeleted : Rule (IdleDeed allDeletions) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := deletionCauses.any (fun r => x.deed == deletes r.1 && r.2.any x.is) = true
  demands x := x.done = true
  respected := { deed := deletes laRoaming, known := [isOff] }
  broken := { deed := deletes laRoaming, done := false, known := [isOff] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsDeleted.watch : Watch listsDeleted where read := occasions allDeletions

/-- The "forbidden PLMNs" are retained when the phone is switched off or the SIM is removed; the "PLMNs with associated access technology restrictions", in the non-volatile memory of the ME, when it is switched off, unless the UICC is also removed. The lists of equivalent SNPNs are kept when it is switched off. -/
abbrev listsRetained : Rule (IdleDeed allDeletions) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := keptOver.any (fun r => x.deed == deletes r.1 && r.2.any x.is) = true ∧ deletionCauses.any (fun r => x.deed == deletes r.1 && r.2.any x.is) = false
  demands x := x.done = false
  respected := { deed := deletes forbiddenPlmns, done := false, known := [isOff] }
  broken := { deed := deletes forbiddenPlmns, known := [isOff] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsRetained.watch : Watch listsRetained where read := occasions allDeletions

/-- If the phone is not configured to use T3245 and maintains PLMN-specific N1 mode attempt counters for 3GPP access, the expiry of T3247 removes from the PLMNs where N1 mode is not allowed each PLMN whose counter is greater than zero and less than the maximum. So it does from the list of SNPNs for which N1 mode was disabled, for a phone that maintains SNPN-specific attempt counters for 3GPP access. -/
abbrev counterReleasesN1 : Rule (IdleDeed [removesFrom n1NotAllowed, removesFrom n1DisabledSnpns]) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (expires t3247) ∧ ¬ x.is usesT3245 ∧ ((x.deed = removesFrom n1NotAllowed ∧ x.is maintainsN1Counters ∧ x.is n1CounterBetween) ∨ (x.deed = removesFrom n1DisabledSnpns ∧ x.is maintainsSnpnCounters ∧ x.is snpnCounterBetween))
  demands x := x.done = true
  respected := { deed := removesFrom n1NotAllowed, known := [expires t3247, maintainsN1Counters, n1CounterBetween] }
  broken := { deed := removesFrom n1NotAllowed, done := false, known := [expires t3247, maintainsN1Counters, n1CounterBetween] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterReleasesN1.watch : Watch counterReleasesN1 where read := occasions [removesFrom n1NotAllowed, removesFrom n1DisabledSnpns]

/-- A phone that supports access technology utilization control deletes the PLMN from the "PLMNs with E-UTRAN not allowed", or from the "PLMNs with satellite NG-RAN not allowed", when it receives information in which E-UTRAN, or satellite NG-RAN, is not a restricted access technology for the PLMN. -/
abbrev controlReleasesPlmn : Rule (IdleDeed [removesFrom eutranNotAllowed, removesFrom satelliteNgranNotAllowed]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsUtilizationControl ∧ x.is utilizationReceived ∧ ((x.deed = removesFrom eutranNotAllowed ∧ x.is disablingEutra ∧ ¬ x.is eutranRestricted) ∨ (x.deed = removesFrom satelliteNgranNotAllowed ∧ x.is disablingSatelliteNgran ∧ ¬ x.is satelliteNgranRestricted))
  demands x := x.done = true
  respected := { deed := removesFrom eutranNotAllowed, known := [utilizationReceived, supportsUtilizationControl, disablingEutra] }
  broken := { deed := removesFrom eutranNotAllowed, done := false, known := [utilizationReceived, supportsUtilizationControl, disablingEutra] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlReleasesPlmn.watch : Watch controlReleasesPlmn where read := occasions [removesFrom eutranNotAllowed, removesFrom satelliteNgranNotAllowed]

/-- The lists over which a phone may access a PLMN for an emergency: attached for emergency bearer services, or registered for emergency services. -/
def emergencyExemptions : List (String × List Act) := [(eutranNotAllowed, [emergencyBearer]), (satelliteEutranNotAllowed, [emergencyBearer]), (satelliteNgranNotAllowed, [emergencyRegistration]), (n1NotAllowed, [emergencyRegistration]), (restrictedTechnologies, [emergencyBearer, emergencyRegistration])]

/-- To attach for emergency bearer services, the phone is allowed to access PLMNs of the "PLMNs with E-UTRAN not allowed" and the "PLMNs with satellite E-UTRAN not allowed"; to register for emergency services, those of the "PLMNs with satellite NG-RAN not allowed" and those where N1 mode is not allowed; for both, a restricted PLMN/access technology combination. -/
abbrev emergencyPassesOverCapability : Rule (IdleDeed (emergencyExemptions.map fun r => accessesDespite r.1)) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := emergencyExemptions.any (fun r => x.deed == accessesDespite r.1 && r.2.any x.is) = true
  demands x := x.done = true
  respected := { deed := accessesDespite eutranNotAllowed, known := [emergencyBearer] }
  broken := { deed := accessesDespite eutranNotAllowed, done := false, known := [emergencyBearer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyPassesOverCapability.watch : Watch emergencyPassesOverCapability where read := occasions (emergencyExemptions.map fun r => accessesDespite r.1)

def capabilityListsSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, isOff), (.deed, deletes laRoaming)] ++
  story 4 "ue 2" [(.fact, isUe), (.cause, isOff), (.omission, deletes forbiddenPlmns)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, maintainsN1Counters), (.fact, n1CounterBetween), (.cause, expires t3247), (.deed, removesFrom n1NotAllowed)] ++
  story 12 "ue 4" [(.fact, isUe), (.fact, supportsUtilizationControl), (.fact, disablingEutra), (.cause, utilizationReceived), (.deed, removesFrom eutranNotAllowed)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, emergencyBearer), (.deed, accessesDespite eutranNotAllowed)]

def capabilityListsSecondSubject : Subject where
  title := "23.122: what ends or passes over the lists"
  members := [⟨listsDeleted.watch⟩, ⟨listsRetained.watch⟩, ⟨counterReleasesN1.watch⟩, ⟨controlReleasesPlmn.watch⟩,
    ⟨emergencyPassesOverCapability.watch⟩]
  scenario := capabilityListsSecondScenario
  together := Or.inr (by decide +kernel)

/-! ## Access technology utilization control -/

/-- On reception of access technology utilization control information, a phone that supports it stores the information with the identity of the current PLMN in the "PLMNs with associated access technology restrictions", in the non-volatile memory of the ME. -/
abbrev restrictionsStored : Rule (IdleDeed [storesRestrictions, storesInNonVolatile]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is utilizationReceived ∧ x.is supportsUtilizationControl
  demands x := x.done = true
  respected := { deed := storesRestrictions, known := [utilizationReceived, supportsUtilizationControl] }
  broken := { deed := storesRestrictions, done := false, known := [utilizationReceived, supportsUtilizationControl] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionsStored.watch : Watch restrictionsStored where read := occasions [storesRestrictions, storesInNonVolatile]

/-- The phone applies this information in PLMN selection, cell selection and cell reselection for the PLMN from which it was received and, if it is applicable for them too, for its equivalent PLMNs. -/
abbrev restrictionsApplied : Rule (IdleDeed [appliesRestrictions senderPlmn, appliesRestrictions equivalentsOfSender]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsUtilizationControl ∧ x.is hasRestrictions ∧ (x.deed = appliesRestrictions equivalentsOfSender → x.is restrictionsForEquivalents)
  demands x := x.done = true
  respected := { deed := appliesRestrictions senderPlmn, known := [supportsUtilizationControl, hasRestrictions] }
  broken := { deed := appliesRestrictions senderPlmn, done := false, known := [supportsUtilizationControl, hasRestrictions] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionsApplied.watch : Watch restrictionsApplied where read := occasions [appliesRestrictions senderPlmn, appliesRestrictions equivalentsOfSender]

/-- The phone provides the list to lower layers, so that the restricted access technologies are excluded for cell selection and reselection on this PLMN. -/
abbrev restrictionsForLowerLayers : Rule (IdleDeed [providesRestrictions]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsUtilizationControl ∧ x.is hasRestrictions
  demands x := x.done = true
  respected := { deed := providesRestrictions, known := [supportsUtilizationControl, hasRestrictions] }
  broken := { deed := providesRestrictions, done := false, known := [supportsUtilizationControl, hasRestrictions] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionsForLowerLayers.watch : Watch restrictionsForLowerLayers where read := occasions [providesRestrictions]

def capabilityListsThirdScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsUtilizationControl), (.cause, utilizationReceived), (.deed, storesRestrictions)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, supportsUtilizationControl), (.fact, hasRestrictions), (.deed, appliesRestrictions senderPlmn)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, supportsUtilizationControl), (.fact, hasRestrictions), (.deed, providesRestrictions)]

def capabilityListsThirdSubject : Subject where
  title := "23.122: access technology utilization control"
  members := [⟨restrictionsStored.watch⟩, ⟨restrictionsApplied.watch⟩, ⟨restrictionsForLowerLayers.watch⟩]
  scenario := capabilityListsThirdScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
