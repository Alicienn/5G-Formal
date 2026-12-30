import FiveG.Nas.General.Vocabulary

/-! How the AMF handles requested S-NSSAIs, NSSAA and network slice admission control (24.501 4.6.1, 4.6.2.1, 4.6.2.4, 4.6.2.5) -/
namespace FiveG.Nas

def allowsPermittedRequestCases : List StepCase :=
  [([requestPermitted], [], [givesAllowedAs461])]

/-- When the requested NSSAI is permitted by the subscribed S-NSSAIs and the mapped S-NSSAIs given, the AMF gives the allowed NSSAI and its mapped S-NSSAIs as 4.6.1 says. -/
abbrev allowsPermittedRequest : Rule (Step nwGetsRequested) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase allowsPermittedRequestCases
  demands x := x.done = true
  respected := { facts := [(requestPermitted, true)], deed := givesAllowedAs461, done := true }
  broken := { facts := [(requestPermitted, true)], deed := givesAllowedAs461, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowsPermittedRequest.watch : Watch allowsPermittedRequest where read := fun es => onlyAbout (allowsPermittedRequestCases.flatMap (·.2.2)) (networkSteps nwGetsRequested .whole es)

def mayAddSubscribedCases : List StepCase :=
  [([allowsSubscribed], [], [addsSubscribedToAllowed])]

/-- The AMF may put allowed subscribed S-NSSAIs in the allowed NSSAI of the REGISTRATION ACCEPT. -/
abbrev mayAddSubscribed : Rule (Step nwGetsRequested) where
  sources := [⟨"24.501", "4.6.2.1"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayAddSubscribedCases
  demands x := x.done = true
  respected := { facts := [(allowsSubscribed, true)], deed := addsSubscribedToAllowed, done := true }
  broken := { facts := [(allowsSubscribed, true)], deed := addsSubscribedToAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAddSubscribed.watch : Watch mayAddSubscribed where read := fun es => onlyAbout (mayAddSubscribedCases.flatMap (·.2.2)) (networkSteps nwGetsRequested .whole es)

def mayRejectWithoutSlicesCases : List StepCase :=
  [([allRequestedRejected, noDefaultAllowed], [forOnboarding, emergencyUe], [rejectsForNoSlices])]

/-- When every requested S-NSSAI is rejected or none was requested, no default S-NSSAI is allowed, and the UE is neither for onboarding services in SNPN nor for emergency services, the AMF may reject the registration. -/
abbrev mayRejectWithoutSlices : Rule (Step nwGetsRequested) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRejectWithoutSlicesCases
  demands x := x.done = true
  respected := { facts := [(allRequestedRejected, true), (noDefaultAllowed, true), (forOnboarding, false), (emergencyUe, false)], deed := rejectsForNoSlices, done := true }
  broken := { facts := [(allRequestedRejected, true), (noDefaultAllowed, true), (forOnboarding, false), (emergencyUe, false)], deed := rejectsForNoSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectWithoutSlices.watch : Watch mayRejectWithoutSlices where read := fun es => onlyAbout (mayRejectWithoutSlicesCases.flatMap (·.2.2)) (networkSteps nwGetsRequested .whole es)

def setsRequestedMappedCases : List StepCase :=
  [([mappedRequired, requestedMappedMissing], [], [setsRequestedMappedLocally])]

/-- Where mapped S-NSSAIs are required, the AMF sets locally each missing mapped S-NSSAI of the requested NSSAI to the value received. -/
abbrev setsRequestedMapped : Rule (Step nwGetsRequested) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase setsRequestedMappedCases
  demands x := x.done = true
  respected := { facts := [(mappedRequired, true), (requestedMappedMissing, true)], deed := setsRequestedMappedLocally, done := true }
  broken := { facts := [(mappedRequired, true), (requestedMappedMissing, true)], deed := setsRequestedMappedLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsRequestedMapped.watch : Watch setsRequestedMapped where read := fun es => onlyAbout (setsRequestedMappedCases.flatMap (·.2.2)) (networkSteps nwGetsRequested .whole es)

def pendingCountsAsRequestedCases : List StepCase :=
  [([pendingSameAccess], [], [countsPendingAsRequested])]

/-- The S-NSSAIs of the pending NSSAI that were requested over the same access count, with the requested ones, as requested, handled as 5.5.1.3.4 says. -/
abbrev pendingCountsAsRequested : Rule (Step nwGetsRequested) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pendingCountsAsRequestedCases
  demands x := x.done = true
  respected := { facts := [(pendingSameAccess, true)], deed := countsPendingAsRequested, done := true }
  broken := { facts := [(pendingSameAccess, true)], deed := countsPendingAsRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingCountsAsRequested.watch : Watch pendingCountsAsRequested where read := fun es => onlyAbout (pendingCountsAsRequestedCases.flatMap (·.2.2)) (networkSteps nwGetsRequested .whole es)

def noAllowedForQuietNbN1Cases : List StepCase :=
  [([nbN1MobilityAccept], [allowedChanged], [givesAllowedNssai])]

/-- In a registration for mobility registration updating of a UE in NB-N1 mode, the AMF gives no allowed NSSAI unless it changed. -/
abbrev noAllowedForQuietNbN1 : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noAllowedForQuietNbN1Cases
  demands x := x.done = false
  respected := { facts := [(nbN1MobilityAccept, true), (allowedChanged, false)], deed := givesAllowedNssai, done := false }
  broken := { facts := [(nbN1MobilityAccept, true), (allowedChanged, false)], deed := givesAllowedNssai, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAllowedForQuietNbN1.watch : Watch noAllowedForQuietNbN1 where read := fun es => onlyAbout (noAllowedForQuietNbN1Cases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def mayChangeSlicesOfUeCases : List StepCase :=
  [([changesAllowed], [], [changesByRegistration]),
   ([changesAllowed], [], [changesByCommand]),
   ([changesConfiguredOrRejected], [], [changesByRegistration]),
   ([changesConfiguredOrRejected], [], [changesByCommand]),
   ([changesDefault], [], [changesByParameters]),
   ([changesPending], [], [changesByRegistration]),
   ([changesAllowed], [], [triggersRegistrationForAllowed])]

/-- The network may change the allowed NSSAI with its registration area, the configured and the rejected NSSAI in the registration or the generic UE configuration update procedure; the default configured NSSAI by a UE parameters update transparent container; the pending NSSAI in the registration procedure; and may trigger a registration to update the allowed NSSAI. -/
abbrev mayChangeSlicesOfUe : Rule (Step nwChangesSlices) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayChangeSlicesOfUeCases
  demands x := x.done = true
  respected := { facts := [(changesAllowed, true)], deed := changesByRegistration, done := true }
  broken := { facts := [(changesAllowed, true)], deed := changesByRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayChangeSlicesOfUe.watch : Watch mayChangeSlicesOfUe where read := fun es => onlyAbout (mayChangeSlicesOfUeCases.flatMap (·.2.2)) (networkSteps nwChangesSlices .whole es)

def performsNssaaCases : List StepCase :=
  [([subjectToNssaa, primaryDone], [], [startsNssaa])]

/-- The serving network performs NSSAA, by the procedure of 5.4.7, for the S-NSSAIs that the subscription subjects to it. -/
abbrev performsNssaa : Rule (Step nwHandlesSlice) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase performsNssaaCases
  demands x := x.done = true
  respected := { facts := [(subjectToNssaa, true), (primaryDone, true)], deed := startsNssaa, done := true }
  broken := { facts := [(subjectToNssaa, true), (primaryDone, true)], deed := startsNssaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def performsNssaa.watch : Watch performsNssaa where read := fun es => onlyAbout (performsNssaaCases.flatMap (·.2.2)) (networkSteps nwHandlesSlice .whole es)

def noNssaaBeforePrimaryCases : List StepCase :=
  [([], [primaryDone], [startsNssaa])]

/-- No NSSAA before the primary authentication and key agreement completed successfully. -/
abbrev noNssaaBeforePrimary : Rule (Step nwHandlesSlice) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noNssaaBeforePrimaryCases
  demands x := x.done = false
  respected := { facts := [(primaryDone, false)], deed := startsNssaa, done := false }
  broken := { facts := [(primaryDone, false)], deed := startsNssaa, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNssaaBeforePrimary.watch : Watch noNssaaBeforePrimary where read := fun es => onlyAbout (noNssaaBeforePrimaryCases.flatMap (·.2.2)) (networkSteps nwHandlesSlice .whole es)

def nssaaInListsCases : List StepCase :=
  [([nssaaToDo], [], [putsInPending]),
   ([nssaaWon], [], [putsInAllowedOrPartial]),
   ([nssaaLost], [], [putsInNssaaRejected]),
   ([allowedNoNssaa], [], [putsInAllowedOfAccept]),
   ([allowedInSomeTasNoNssaa], [], [putsInPartialOfAccept])]

/-- The AMF puts in the pending NSSAI of the REGISTRATION ACCEPT every S-NSSAI whose NSSAA, other than a re-NSSAA, is to be performed or ongoing; after NSSAA, an S-NSSAI goes to the allowed or partially allowed NSSAI on success, to the rejected NSSAI for the failed or revoked NSSAA on failure; the REGISTRATION ACCEPT also gives the requested S-NSSAIs allowed without need of NSSAA, in the allowed NSSAI, or in the partially allowed NSSAI for those allowed in some TAs. -/
abbrev nssaaInLists : Rule (Step nwHandlesSlice) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nssaaInListsCases
  demands x := x.done = true
  respected := { facts := [(nssaaToDo, true)], deed := putsInPending, done := true }
  broken := { facts := [(nssaaToDo, true)], deed := putsInPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaaInLists.watch : Watch nssaaInLists where read := fun es => onlyAbout (nssaaInListsCases.flatMap (·.2.2)) (networkSteps nwHandlesSlice .whole es)

def nsacWithEacCases : List StepCase :=
  [([eacActive], [forOnboarding, nsacWaived], [nsacBefore]),
   ([eacInactive], [forOnboarding, nsacWaived], [nsacAfter])]

/-- Unless operator policy exempts the S-NSSAI or the UE, with the EAC mode activated the AMF performs NSAC before putting the S-NSSAI in the allowed or partially allowed NSSAI; deactivated, after. -/
abbrev nsacWithEac : Rule (Step nwHandlesSlice) where
  sources := [⟨"24.501", "4.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nsacWithEacCases
  demands x := x.done = true
  respected := { facts := [(eacActive, true), (forOnboarding, false), (nsacWaived, false)], deed := nsacBefore, done := true }
  broken := { facts := [(eacActive, true), (forOnboarding, false), (nsacWaived, false)], deed := nsacBefore, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsacWithEac.watch : Watch nsacWithEac where read := fun es => onlyAbout (nsacWithEacCases.flatMap (·.2.2)) (networkSteps nwHandlesSlice .whole es)

def mayLeaveNsacCases : List StepCase :=
  [([emergencySlice], [], [skipsNsac]),
   ([priorityUe], [], [skipsNsac])]

/-- By operator policy, mobility management based NSAC may not apply, or its result be ignored, for the S-NSSAI of emergency services and for UEs configured for priority services. -/
abbrev mayLeaveNsac : Rule (Step nwHandlesSlice) where
  sources := [⟨"24.501", "4.6.2.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayLeaveNsacCases
  demands x := x.done = true
  respected := { facts := [(emergencySlice, true)], deed := skipsNsac, done := true }
  broken := { facts := [(emergencySlice, true)], deed := skipsNsac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveNsac.watch : Watch mayLeaveNsac where read := fun es => onlyAbout (mayLeaveNsacCases.flatMap (·.2.2)) (networkSteps nwHandlesSlice .whole es)

def noNsacForOnboardingCases : List StepCase :=
  [([forOnboarding], [], [nsacBefore]),
   ([forOnboarding], [], [nsacAfter])]

/-- No mobility management based NSAC for a UE registering or registered for onboarding services in SNPN. -/
abbrev noNsacForOnboarding : Rule (Step nwHandlesSlice) where
  sources := [⟨"24.501", "4.6.2.5"⟩, ⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noNsacForOnboardingCases
  demands x := x.done = false
  respected := { facts := [(forOnboarding, true)], deed := nsacBefore, done := false }
  broken := { facts := [(forOnboarding, true)], deed := nsacBefore, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNsacForOnboarding.watch : Watch noNsacForOnboarding where read := fun es => onlyAbout (noNsacForOnboardingCases.flatMap (·.2.2)) (networkSteps nwHandlesSlice .whole es)

def updatesAfterNssaaCases : List StepCase :=
  [([], [], [updatesListsByCommand])]

/-- After NSSAA, the AMF updates the allowed, partially allowed and rejected NSSAI by the generic UE configuration update procedure. -/
abbrev updatesAfterNssaa : Rule (Step nwCompletesNssaa) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updatesAfterNssaaCases
  demands x := x.done = true
  respected := { facts := [], deed := updatesListsByCommand, done := true }
  broken := { facts := [], deed := updatesListsByCommand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAfterNssaa.watch : Watch updatesAfterNssaa where read := fun es => onlyAbout (updatesAfterNssaaCases.flatMap (·.2.2)) (networkSteps nwCompletesNssaa .whole es)

def sendsNssaaResultWhereCases : List StepCase :=
  [([nssaaWon], [], [sendsAllowedOverItsAccess])]

/-- The new allowed NSSAI goes over the access over which the S-NSSAI was requested. -/
abbrev sendsNssaaResultWhere : Rule (Step nwCompletesNssaa) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sendsNssaaResultWhereCases
  demands x := x.done = true
  respected := { facts := [(nssaaWon, true)], deed := sendsAllowedOverItsAccess, done := true }
  broken := { facts := [(nssaaWon, true)], deed := sendsAllowedOverItsAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsNssaaResultWhere.watch : Watch sendsNssaaResultWhere where read := fun es => onlyAbout (sendsNssaaResultWhereCases.flatMap (·.2.2)) (networkSteps nwCompletesNssaa .whole es)

def noPartialOverNon3gppAfterNssaaCases : List StepCase :=
  [([partialChanged], [], [sendsPartialOverNon3gpp])]

/-- The new partially allowed NSSAI is not sent over non-3GPP access. -/
abbrev noPartialOverNon3gppAfterNssaa : Rule (Step nwCompletesNssaa) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.7.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noPartialOverNon3gppAfterNssaaCases
  demands x := x.done = false
  respected := { facts := [(partialChanged, true)], deed := sendsPartialOverNon3gpp, done := false }
  broken := { facts := [(partialChanged, true)], deed := sendsPartialOverNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPartialOverNon3gppAfterNssaa.watch : Watch noPartialOverNon3gppAfterNssaa where read := fun es => onlyAbout (noPartialOverNon3gppAfterNssaaCases.flatMap (·.2.2)) (networkSteps nwCompletesNssaa .whole es)

def mayRejectOverEitherCases : List StepCase :=
  [([nssaaLost], [], [sendsRejectedOverEither])]

/-- The new rejected NSSAI may go over either access. -/
abbrev mayRejectOverEither : Rule (Step nwCompletesNssaa) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRejectOverEitherCases
  demands x := x.done = true
  respected := { facts := [(nssaaLost, true)], deed := sendsRejectedOverEither, done := true }
  broken := { facts := [(nssaaLost, true)], deed := sendsRejectedOverEither, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectOverEither.watch : Watch mayRejectOverEither where read := fun es => onlyAbout (mayRejectOverEitherCases.flatMap (·.2.2)) (networkSteps nwCompletesNssaa .whole es)

def handlesLostSlicesCases : List StepCase :=
  [([byReauth, someNotAllLost], [], [updatesListsByCommand]),
   ([byReauth, someNotAllLost], [], [asksSmfSliceRelease]),
   ([byReauth, allLost, defaultUsable], [], [updatesWithDefaultsByCommand]),
   ([byReauth, allLost, defaultUsable], [], [asksSmfSliceRelease]),
   ([byReauth, allLost], [defaultUsable, emergencyAtStake], [deregistersWithRejected]),
   ([byReauth, allLost, emergencyAtStake], [defaultUsable], [commandsRejected]),
   ([byReauth, allLost, emergencyAtStake], [defaultUsable], [asksSmfSliceRelease]),
   ([byNsac, someNotAllLost], [], [updatesListsByCommand]),
   ([byNsac, allLost, defaultUsable], [], [updatesWithDefaultsByCommand]),
   ([byNsac, allLost], [defaultUsable, emergencyAtStake], [deregistersWithRejected]),
   ([byNsac, allLost, emergencyAtStake], [defaultUsable], [commandsRejected]),
   ([byNsac, allLost, emergencyAtStake], [defaultUsable], [commandsEmergencyRegistered]),
   ([byNsac, allLost, emergencyAtStake], [defaultUsable], [asksSmfSliceRelease])]

/-- When re-NSSAA fails or authorization is revoked, or NSAC with the EAC mode deactivated finds the maximum reached, for some S-NSSAIs: the AMF updates the lists by the generic UE configuration update; for all but with default S-NSSAIs that can be allowed, it updates them to these defaults; for all without such defaults, it de-registers the UE with the rejected NSSAI, or, with an emergency PDU session, sends the rejected NSSAI in a CONFIGURATION UPDATE COMMAND (after NSAC with the Emergency registered bit set). After re-NSSAA or revocation, and for NSAC in the emergency case, it asks the SMF to release the PDU sessions of the lost S-NSSAIs. -/
abbrev handlesLostSlices : Rule (Step nwLosesSlices) where
  sources := [⟨"24.501", "4.6.2.4"⟩, ⟨"24.501", "4.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesLostSlicesCases
  demands x := x.done = true
  respected := { facts := [(byReauth, true), (someNotAllLost, true)], deed := updatesListsByCommand, done := true }
  broken := { facts := [(byReauth, true), (someNotAllLost, true)], deed := updatesListsByCommand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesLostSlices.watch : Watch handlesLostSlices where read := fun es => onlyAbout (handlesLostSlicesCases.flatMap (·.2.2)) (networkSteps nwLosesSlices .whole es)

def noDeregistrationWithEmergencyCases : List StepCase :=
  [([allLost, emergencyAtStake], [defaultUsable], [deregistersWithRejected])]

/-- With an emergency PDU session established or being established, losing all slices does not make the AMF de-register the UE at once. -/
abbrev noDeregistrationWithEmergency : Rule (Step nwLosesSlices) where
  sources := [⟨"24.501", "4.6.2.4"⟩, ⟨"24.501", "4.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noDeregistrationWithEmergencyCases
  demands x := x.done = false
  respected := { facts := [(allLost, true), (emergencyAtStake, true), (defaultUsable, false)], deed := deregistersWithRejected, done := false }
  broken := { facts := [(allLost, true), (emergencyAtStake, true), (defaultUsable, false)], deed := deregistersWithRejected, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDeregistrationWithEmergency.watch : Watch noDeregistrationWithEmergency where read := fun es => onlyAbout (noDeregistrationWithEmergencyCases.flatMap (·.2.2)) (networkSteps nwLosesSlices .whole es)

def deregistersAfterEmergencyCases : List StepCase :=
  [([deregistrationHeld], [], [deregistersAs5523])]

/-- Once the emergency PDU session is released, the AMF performs the network-initiated de-registration that it held. -/
abbrev deregistersAfterEmergency : Rule (Step nwEmergencyReleased) where
  sources := [⟨"24.501", "4.6.2.4"⟩, ⟨"24.501", "4.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase deregistersAfterEmergencyCases
  demands x := x.done = true
  respected := { facts := [(deregistrationHeld, true)], deed := deregistersAs5523, done := true }
  broken := { facts := [(deregistrationHeld, true)], deed := deregistersAs5523, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistersAfterEmergency.watch : Watch deregistersAfterEmergency where read := fun es => onlyAbout (deregistersAfterEmergencyCases.flatMap (·.2.2)) (networkSteps nwEmergencyReleased .whole es)

def revokesSliceCases : List StepCase :=
  [([], [], [givesAllowedWithoutRevoked]),
   ([], [], [givesNssaaRejectedWithRevoked]),
   ([], [], [asksSmfReleaseOnAccess])]

/-- When the authorization of an S-NSSAI of the allowed or partially allowed NSSAI is revoked, the AMF gives by the generic UE configuration update a new allowed or partially allowed NSSAI without it and a new rejected NSSAI for the failed or revoked NSSAA with it, and asks the SMF to release its PDU sessions for this access. -/
abbrev revokesSlice : Rule (Step nwRevokesSlice) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase revokesSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := givesAllowedWithoutRevoked, done := true }
  broken := { facts := [], deed := givesAllowedWithoutRevoked, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revokesSlice.watch : Watch revokesSlice where read := fun es => onlyAbout (revokesSliceCases.flatMap (·.2.2)) (networkSteps nwRevokesSlice .whole es)

def choosesAccessForReauthCases : List StepCase :=
  [([allowedOnBoth], [], [choosesReauthAccess])]

/-- For an S-NSSAI allowed over both accesses of a UE registered over both in the same PLMN, the AMF chooses the access of the re-NSSAA by operator policy. -/
abbrev choosesAccessForReauth : Rule (Step nwStartsReauth) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase choosesAccessForReauthCases
  demands x := x.done = true
  respected := { facts := [(allowedOnBoth, true)], deed := choosesReauthAccess, done := true }
  broken := { facts := [(allowedOnBoth, true)], deed := choosesReauthAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def choosesAccessForReauth.watch : Watch choosesAccessForReauth where read := fun es => onlyAbout (choosesAccessForReauthCases.flatMap (·.2.2)) (networkSteps nwStartsReauth .whole es)

def mayWithhold5gsmCases : List StepCase :=
  [([], [], [withholds5gsm])]

/-- The AMF may keep from the SMF a 5GSM message for a new PDU session or a modification for an S-NSSAI under re-NSSAA. -/
abbrev mayWithhold5gsm : Rule (Step nwGets5gsmDuringReauth) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayWithhold5gsmCases
  demands x := x.done = true
  respected := { facts := [], deed := withholds5gsm, done := true }
  broken := { facts := [], deed := withholds5gsm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayWithhold5gsm.watch : Watch mayWithhold5gsm where read := fun es => onlyAbout (mayWithhold5gsmCases.flatMap (·.2.2)) (networkSteps nwGets5gsmDuringReauth .whole es)

def nsacResultInRegistrationCases : List StepCase :=
  [([maxForSome], [], [acceptsWithRejected]),
   ([maxForAll, defaultUsable], [], [acceptsWithDefaults]),
   ([maxForAll], [defaultUsable], [rejectsWithRejected])]

/-- When NSAC in a registration finds the maximum reached for some requested S-NSSAIs, the REGISTRATION ACCEPT gives the allowed or partially allowed NSSAI and the rejected NSSAI; for all, it gives the default S-NSSAIs that can be allowed and the rejected NSSAI, or without such defaults the REGISTRATION REJECT gives the rejected NSSAI. -/
abbrev nsacResultInRegistration : Rule (Step nwNsacInRegistration) where
  sources := [⟨"24.501", "4.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nsacResultInRegistrationCases
  demands x := x.done = true
  respected := { facts := [(maxForSome, true)], deed := acceptsWithRejected, done := true }
  broken := { facts := [(maxForSome, true)], deed := acceptsWithRejected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsacResultInRegistration.watch : Watch nsacResultInRegistration where read := fun es => onlyAbout (nsacResultInRegistrationCases.flatMap (·.2.2)) (networkSteps nwNsacInRegistration .whole es)

def processesWhileWaitingCases : List StepCase :=
  [([eacInactive], [], [processesAsAllowed])]

/-- While it waits for the NSACF, the AMF handles signalling about the S-NSSAI as for an allowed one. -/
abbrev processesWhileWaiting : Rule (Step nwSliceSignalling) where
  sources := [⟨"24.501", "4.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase processesWhileWaitingCases
  demands x := x.done = true
  respected := { facts := [(eacInactive, true)], deed := processesAsAllowed, done := true }
  broken := { facts := [(eacInactive, true)], deed := processesAsAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processesWhileWaiting.watch : Watch processesWhileWaiting where read := fun es => onlyAbout (processesWhileWaitingCases.flatMap (·.2.2)) (networkSteps nwSliceSignalling .whole es)

def rejectsWhenMaxReachedCases : List StepCase :=
  [([], [], [rejectsForMaxUes])]

/-- When S-NSSAIs have reached the maximum number of UEs, the AMF sends a rejected NSSAI with them and the cause of the maximum number of UEs reached. -/
abbrev rejectsWhenMaxReached : Rule (Step nwMaxReached) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsWhenMaxReachedCases
  demands x := x.done = true
  respected := { facts := [], deed := rejectsForMaxUes, done := true }
  broken := { facts := [], deed := rejectsForMaxUes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsWhenMaxReached.watch : Watch rejectsWhenMaxReached where read := fun es => onlyAbout (rejectsWhenMaxReachedCases.flatMap (·.2.2)) (networkSteps nwMaxReached .whole es)

end FiveG.Nas
