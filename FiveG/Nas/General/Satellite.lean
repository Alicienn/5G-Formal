import FiveG.Nas.General.Vocabulary

/-! NAS over non-terrestrial networks and minimization of service interruption (24.501 4.23, 4.24) -/
namespace FiveG.Nas

def storesLocationEntryRuleCases : List StepCase :=
  [([sameEntryThere], [], [deletesSameEntry]),
   ([locationListFull], [], [dropsOldestLocationEntry]),
   ([], [], [storesLocationEntry, keepsThreeEntries]),
   ([lowerBoundGiven], [], [startsEntryTimerBounded]),
   ([], [lowerBoundGiven], [startsEntryTimerFree])]

/-- Storing an entry, the UE first deletes one for the same PLMN or PLMN and access technology, deletes the oldest when the list is full (each list holds three or more), keeps the location if known with a distance, and starts a timer of its own value, not below the lower bound if one came. -/
abbrev storesLocationEntryRule : Rule (Step ueStoresLocationEntry) where
  sources := [⟨"24.501", "4.23.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesLocationEntryRuleCases
  demands x := x.done = true
  respected := { facts := [(sameEntryThere, true)], deed := deletesSameEntry, done := true }
  broken := { facts := [(sameEntryThere, true)], deed := deletesSameEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesLocationEntryRule.watch : Watch storesLocationEntryRule where read := fun es => onlyAbout (storesLocationEntryRuleCases.flatMap (·.2.2)) (ueSteps ueStoresLocationEntry .whole es)

def listedPlmnOnlyIfCases : List StepCase :=
  [([], [farFromEntry, forEmergencyAccess], [attemptsListedPlmn])]

/-- The UE accesses a listed PLMN and access technology with specific satellite features only far enough from the stored location, or for emergency services. -/
abbrev listedPlmnOnlyIf : Rule (Step ueAccessesListedPlmn) where
  sources := [⟨"24.501", "4.23.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase listedPlmnOnlyIfCases
  demands x := x.done = false
  respected := { facts := [(farFromEntry, false), (forEmergencyAccess, false)], deed := attemptsListedPlmn, done := false }
  broken := { facts := [(farFromEntry, false), (forEmergencyAccess, false)], deed := attemptsListedPlmn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listedPlmnOnlyIf.watch : Watch listedPlmnOnlyIf where read := fun es => onlyAbout (listedPlmnOnlyIfCases.flatMap (·.2.2)) (ueSteps ueAccessesListedPlmn .whole es)

def endsLocationEntryCases : List StepCase :=
  [([registeredToEntryPlmn], [], [removesLocationEntry]),
   ([entryTimerExpired], [], [removesLocationEntry]),
   ([limitedDeregistered], [], [selectsPlmnAfterEntry])]

/-- An entry goes when the UE registers successfully to its PLMN with satellite features, not for emergency services, or when its timer expires; in 5GMM-DEREGISTERED.LIMITED-SERVICE the UE then selects a PLMN. -/
abbrev endsLocationEntry : Rule (Step ueEntryEnds) where
  sources := [⟨"24.501", "4.23.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsLocationEntryCases
  demands x := x.done = true
  respected := { facts := [(registeredToEntryPlmn, true)], deed := removesLocationEntry, done := true }
  broken := { facts := [(registeredToEntryPlmn, true)], deed := removesLocationEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsLocationEntry.watch : Watch endsLocationEntry where read := fun es => onlyAbout (endsLocationEntryCases.flatMap (·.2.2)) (ueSteps ueEntryEnds .whole es)

def mayDropFarEntryCases : List StepCase :=
  [([farFromEntry], [], [removesLocationEntry])]

/-- The UE may delete an entry when it knows itself far enough from the stored location. -/
abbrev mayDropFarEntry : Rule (Step ueEntryEnds) where
  sources := [⟨"24.501", "4.23.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDropFarEntryCases
  demands x := x.done = true
  respected := { facts := [(farFromEntry, true)], deed := removesLocationEntry, done := true }
  broken := { facts := [(farFromEntry, true)], deed := removesLocationEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDropFarEntry.watch : Watch mayDropFarEntry where read := fun es => onlyAbout (mayDropFarEntryCases.flatMap (·.2.2)) (ueSteps ueEntryEnds .whole es)

def locationListsLifecycleCases : List StepCase :=
  [([switchedOff], [], [keepsLocationLists]),
   ([usimTakenOut], [], [deletesLocationLists]),
   ([timerRanAtOff, offTimeKnown, remainderLeft], [], [restartsWithRemainder]),
   ([timerRanAtOff], [offTimeKnown], [restartsWithRemaining])]

/-- The lists survive switch-off and go with the USIM; a list entry timer, or a disaster wait range timer, running at switch-off restarts with what remained less the time elapsed, or with what remained if the elapsed time is unknown. -/
abbrev locationListsLifecycle : Rule (Step ueLocationListsLifecycle) where
  sources := [⟨"24.501", "4.23.2"⟩, ⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase locationListsLifecycleCases
  demands x := x.done = true
  respected := { facts := [(switchedOff, true)], deed := keepsLocationLists, done := true }
  broken := { facts := [(switchedOff, true)], deed := keepsLocationLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationListsLifecycle.watch : Watch locationListsLifecycle where read := fun es => onlyAbout (locationListsLifecycleCases.flatMap (·.2.2)) (ueSteps ueLocationListsLifecycle .whole es)

def satelliteTimersCases : List StepCase :=
  [([timerOfUeMm], [], [satTimerUeMm]),
   ([timerOfUeSm], [], [satTimerUeSm])]

/-- Via a satellite NG-RAN cell, UE NAS timers take the satellite values of tables 10.2.1 and 10.3.1. -/
abbrev satelliteTimers : Rule (Step satelliteTimerStarts) where
  sources := [⟨"24.501", "4.23.3"⟩, ⟨"24.501", "4.23.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase satelliteTimersCases
  demands x := x.done = true
  respected := { facts := [(timerOfUeMm, true)], deed := satTimerUeMm, done := true }
  broken := { facts := [(timerOfUeMm, true)], deed := satTimerUeMm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteTimers.watch : Watch satelliteTimers where read := fun es => onlyAbout (satelliteTimersCases.flatMap (·.2.2)) (ueSteps satelliteTimerStarts .whole es)

def satelliteTimersNwCases : List StepCase :=
  [([timerOfAmf], [], [satTimerAmf]),
   ([smfExtended], [], [satTimerSmf])]

/-- The AMF takes the satellite values of table 10.2.2, and the SMF those of table 10.3.2 when the AMF indicates extended NAS timers for satellite access. -/
abbrev satelliteTimersNw : Rule (Step satelliteTimerStarts) where
  sources := [⟨"24.501", "4.23.3"⟩, ⟨"24.501", "4.23.4"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.inCase satelliteTimersNwCases
  demands x := x.done = true
  respected := { facts := [(timerOfAmf, true)], deed := satTimerAmf, done := true }
  broken := { facts := [(timerOfAmf, true)], deed := satTimerAmf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteTimersNw.watch : Watch satelliteTimersNw where read := fun es => onlyAbout (satelliteTimersNwCases.flatMap (·.2.2)) (networkSteps satelliteTimerStarts .whole es)

def satelliteTimerFixedCases : List StepCase :=
  [([satelliteAccess], [], [recomputesTimer])]

/-- Via a satellite NG-RAN cell too, a NAS timer value is not computed again before the procedure ends, restarts or aborts. -/
abbrev satelliteTimerFixed : Rule (Step nasTimerRuns) where
  sources := [⟨"24.501", "4.23.3"⟩, ⟨"24.501", "4.23.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase satelliteTimerFixedCases
  demands x := x.done = false
  respected := { facts := [(satelliteAccess, true)], deed := recomputesTimer, done := false }
  broken := { facts := [(satelliteAccess, true)], deed := recomputesTimer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteTimerFixed.watch : Watch satelliteTimerFixed where read := fun es => onlyAbout (satelliteTimerFixedCases.flatMap (·.2.2)) (ueSteps nasTimerRuns .whole es)

def storesSatelliteIndicationCases : List StepCase :=
  [([], [], [storesSatelliteAccess])]

/-- The AMF stores that the UE accesses via a satellite NG-RAN cell. -/
abbrev storesSatelliteIndication : Rule (Step amfLearnsSatellite) where
  sources := [⟨"24.501", "4.23.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase storesSatelliteIndicationCases
  demands x := x.done = true
  respected := { facts := [], deed := storesSatelliteAccess, done := true }
  broken := { facts := [], deed := storesSatelliteAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesSatelliteIndication.watch : Watch storesSatelliteIndication where read := fun es => onlyAbout (storesSatelliteIndicationCases.flatMap (·.2.2)) (networkSteps amfLearnsSatellite .whole es)

def selectsTaiOfTacsCases : List StepCase :=
  [([], [], [buildsTais, takesAsCurrentTai]),
   ([someInArea, someAllowedInArea], [], [picksAllowedInArea]),
   ([someInArea], [someAllowedInArea], [picksInArea]),
   ([someNotForbidden], [someInArea], [picksNotForbidden]),
   ([], [someInArea, someNotForbidden], [picksAnyTai])]

/-- From several TACs the UE builds TAIs and takes as current a TAI of its registration area, preferring one allowed and not non-allowed; without one in the area, one in no forbidden list, else any. -/
abbrev selectsTaiOfTacs : Rule (Step ueGetsSeveralTacs) where
  sources := [⟨"24.501", "4.23.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase selectsTaiOfTacsCases
  demands x := x.done = true
  respected := { facts := [], deed := buildsTais, done := true }
  broken := { facts := [], deed := buildsTais, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsTaiOfTacs.watch : Watch selectsTaiOfTacs where read := fun es => onlyAbout (selectsTaiOfTacsCases.flatMap (·.2.2)) (ueSteps ueGetsSeveralTacs .whole es)

def storesMintCases : List StepCase :=
  [([], [], [storesMintInfo])]

/-- A UE supporting MINT or MINT-EPS stores the disaster roaming information provided in non-volatile memory of the ME. -/
abbrev storesMint : Rule (Step ueMintStores) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesMintCases
  demands x := x.done = true
  respected := { facts := [], deed := storesMintInfo, done := true }
  broken := { facts := [], deed := storesMintInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesMint.watch : Watch storesMint where read := fun es => onlyAbout (storesMintCases.flatMap (·.2.2)) (ueSteps ueMintStores .whole es)

def keepsMintDeregisteredCases : List StepCase :=
  [([], [], [deletesMintInfo])]

/-- Entering 5GMM-DEREGISTERED does not delete it. -/
abbrev keepsMintDeregistered : Rule (Step ueMintDeregisters) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsMintDeregisteredCases
  demands x := x.done = false
  respected := { facts := [], deed := deletesMintInfo, done := false }
  broken := { facts := [], deed := deletesMintInfo, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsMintDeregistered.watch : Watch keepsMintDeregistered where read := fun es => onlyAbout (keepsMintDeregisteredCases.flatMap (·.2.2)) (ueSteps ueMintDeregisters .whole es)

def disasterRegistrationCases : List StepCase :=
  [([], [hasRoamingWaitRange], [registersForDisaster]),
   ([priorityIdentityValid], [], [registersForDisaster]),
   ([hasRoamingWaitRange], [priorityIdentityValid], [startsRoamingWait])]

/-- On a PLMN selected for disaster roaming, the UE registers for disaster roaming services at once without wait range or with a valid priority access identity; otherwise it starts a timer with a random value in the disaster roaming wait range. -/
abbrev disasterRegistration : Rule (Step ueSelectsDisasterPlmn) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disasterRegistrationCases
  demands x := x.done = true
  respected := { facts := [(hasRoamingWaitRange, false)], deed := registersForDisaster, done := true }
  broken := { facts := [(hasRoamingWaitRange, false)], deed := registersForDisaster, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterRegistration.watch : Watch disasterRegistration where read := fun es => onlyAbout (disasterRegistrationCases.flatMap (·.2.2)) (ueSteps ueSelectsDisasterPlmn .whole es)

def quietDuringDisasterWaitCases : List StepCase :=
  [([], [needsEmergencySession], [registersDuringWait])]

/-- While the wait timer runs, no registration on the selected PLMN but for an emergency PDU session. -/
abbrev quietDuringDisasterWait : Rule (Step ueDisasterWaitRuns) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase quietDuringDisasterWaitCases
  demands x := x.done = false
  respected := { facts := [(needsEmergencySession, false)], deed := registersDuringWait, done := false }
  broken := { facts := [(needsEmergencySession, false)], deed := registersDuringWait, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quietDuringDisasterWait.watch : Watch quietDuringDisasterWait where read := fun es => onlyAbout (quietDuringDisasterWaitCases.flatMap (·.2.2)) (ueSteps ueDisasterWaitRuns .whole es)

def emergencyDuringWaitCases : List StepCase :=
  [([needsEmergencySession], [], [emergencyRegistersKeepingTimer])]

/-- For an emergency PDU session, the UE registers as emergency registration and keeps the timer running. -/
abbrev emergencyDuringWait : Rule (Step ueDisasterWaitRuns) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyDuringWaitCases
  demands x := x.done = true
  respected := { facts := [(needsEmergencySession, true)], deed := emergencyRegistersKeepingTimer, done := true }
  broken := { facts := [(needsEmergencySession, true)], deed := emergencyRegistersKeepingTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyDuringWait.watch : Watch emergencyDuringWait where read := fun es => onlyAbout (emergencyDuringWaitCases.flatMap (·.2.2)) (ueSteps ueDisasterWaitRuns .whole es)

def afterDisasterWaitCases : List StepCase :=
  [([], [emergencySessionNow], [registersAtWaitEnd]),
   ([emergencySessionNow], [], [registersAfterEmergencyEnds])]

/-- At expiry, still on the selected PLMN, the UE registers, after the release of its emergency PDU session if it has one. -/
abbrev afterDisasterWait : Rule (Step ueDisasterWaitExpires) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase afterDisasterWaitCases
  demands x := x.done = true
  respected := { facts := [(emergencySessionNow, false)], deed := registersAtWaitEnd, done := true }
  broken := { facts := [(emergencySessionNow, false)], deed := registersAtWaitEnd, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterDisasterWait.watch : Watch afterDisasterWait where read := fun es => onlyAbout (afterDisasterWaitCases.flatMap (·.2.2)) (ueSteps ueDisasterWaitExpires .whole es)

def noWaitAgainCases : List StepCase :=
  [([], [], [restartsWaitTimer])]

/-- After expiry, no new timer with the same wait range until the disaster condition ends, or for return until a PLMN for disaster roaming is selected. -/
abbrev noWaitAgain : Rule (Step ueDisasterWaitExpires) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noWaitAgainCases
  demands x := x.done = false
  respected := { facts := [], deed := restartsWaitTimer, done := false }
  broken := { facts := [], deed := restartsWaitTimer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noWaitAgain.watch : Watch noWaitAgain where read := fun es => onlyAbout (noWaitAgainCases.flatMap (·.2.2)) (ueSteps ueDisasterWaitExpires .whole es)

def whenDisasterEndsCases : List StepCase :=
  [([disasterRoamingWaitRuns], [], [stopsRoamingWait]),
   ([], [alreadyAllowable], [selectsPlmnAfterEntry]),
   ([backToDisasterPlmn], [returnIdentityValid], [startsReturnWait]),
   ([], [backToDisasterPlmn], [registersOnReturn]),
   ([returnIdentityValid], [], [registersOnReturn])]

/-- When the disaster condition ends, the UE stops the roaming wait timer, selects a PLMN unless it already chose an allowable one, and, back on the PLMN with disaster condition with a return wait range and no valid priority access identity, waits a random time in that range in an attempting state; otherwise it registers in the selected PLMN. -/
abbrev whenDisasterEnds : Rule (Step ueDisasterEnds) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase whenDisasterEndsCases
  demands x := x.done = true
  respected := { facts := [(disasterRoamingWaitRuns, true)], deed := stopsRoamingWait, done := true }
  broken := { facts := [(disasterRoamingWaitRuns, true)], deed := stopsRoamingWait, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whenDisasterEnds.watch : Watch whenDisasterEnds where read := fun es => onlyAbout (whenDisasterEndsCases.flatMap (·.2.2)) (ueSteps ueDisasterEnds .whole es)

def disasterAreaTaisCases : List StepCase :=
  [([], [amfOfAllowable], [onlyDisasterTais]),
   ([amfOfAllowable], [], [onlyRestrictedDisasterTais])]

/-- For a UE registered for disaster roaming services, the registration area has only TAIs of the disaster area; in an allowable PLMN, only those that are forbidden or of restricted access technologies. -/
abbrev disasterAreaTais : Rule (Step amfDisasterArea) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase disasterAreaTaisCases
  demands x := x.done = true
  respected := { facts := [(amfOfAllowable, false)], deed := onlyDisasterTais, done := true }
  broken := { facts := [(amfOfAllowable, false)], deed := onlyDisasterTais, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterAreaTais.watch : Watch disasterAreaTais where read := fun es => onlyAbout (disasterAreaTaisCases.flatMap (·.2.2)) (networkSteps amfDisasterArea .whole es)

def emergencyAfterDisasterCases : List StepCase :=
  [([], [], [commandsEmergencyRegisteredMint])]

/-- When the disaster condition ends for a UE with an emergency PDU session, the AMF tells it by the generic UE configuration update that it is registered for emergency services. -/
abbrev emergencyAfterDisaster : Rule (Step amfDisasterOver) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase emergencyAfterDisasterCases
  demands x := x.done = true
  respected := { facts := [], deed := commandsEmergencyRegisteredMint, done := true }
  broken := { facts := [], deed := commandsEmergencyRegisteredMint, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyAfterDisaster.watch : Watch emergencyAfterDisaster where read := fun es => onlyAbout (emergencyAfterDisasterCases.flatMap (·.2.2)) (networkSteps amfDisasterOver .whole es)

def disasterRoamingS1Cases : List StepCase :=
  [([], [needsEmergencyOrFallback], [saysS1Unsupported]),
   ([registeredForDisasterRoaming, needsEmergencyOrFallback], [], [updatesSayingS1]),
   ([registeredForDisasterRoaming, rplmnNoLongerForbidden], [], [deregistersAndSelects])]

/-- Registering for disaster roaming services, the UE says S1 mode is not supported; needing emergency services it registers for mobility updating saying S1 mode is supported; when its registered PLMN leaves the forbidden lists, it de-registers and selects a PLMN. -/
abbrev disasterRoamingS1 : Rule (Step ueDisasterRoams) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disasterRoamingS1Cases
  demands x := x.done = true
  respected := { facts := [(needsEmergencyOrFallback, false)], deed := saysS1Unsupported, done := true }
  broken := { facts := [(needsEmergencyOrFallback, false)], deed := saysS1Unsupported, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterRoamingS1.watch : Watch disasterRoamingS1 where read := fun es => onlyAbout (disasterRoamingS1Cases.flatMap (·.2.2)) (ueSteps ueDisasterRoams .whole es)

def noEpsForDisasterRoamingCases : List StepCase :=
  [([registeredForDisasterRoaming], [needsEmergencyOrFallback], [mintToEps])]

/-- No interworking with EPS while registered for disaster roaming services. -/
abbrev noEpsForDisasterRoaming : Rule (Step ueDisasterRoams) where
  sources := [⟨"24.501", "4.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEpsForDisasterRoamingCases
  demands x := x.done = false
  respected := { facts := [(registeredForDisasterRoaming, true), (needsEmergencyOrFallback, false)], deed := mintToEps, done := false }
  broken := { facts := [(registeredForDisasterRoaming, true), (needsEmergencyOrFallback, false)], deed := mintToEps, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEpsForDisasterRoaming.watch : Watch noEpsForDisasterRoaming where read := fun es => onlyAbout (noEpsForDisasterRoamingCases.flatMap (·.2.2)) (ueSteps ueDisasterRoams .whole es)

end FiveG.Nas
