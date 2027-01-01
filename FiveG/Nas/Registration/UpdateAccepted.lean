import FiveG.Nas.Registration.UpdateVocabulary

/-! What the UE does with the REGISTRATION ACCEPT of a registration for mobility and periodic registration update (24.501 5.5.1.3.4) -/
namespace FiveG.Nas

def restartsT3512OnNewValueCases : List StepCase :=
  [([forUpdate, acceptHas "a T3512 value", t3512Differs, t3512RunsNow], [], [restartsT3512New])]

/-- Given a T3512 value that differs from the stored one while T3512 runs, the UE restarts it with the new value. -/
abbrev restartsT3512OnNewValue : Rule (Step takesAcceptTimers) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsT3512OnNewValueCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "a T3512 value", true), (t3512Differs, true), (t3512RunsNow, true)], deed := restartsT3512New, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "a T3512 value", true), (t3512Differs, true), (t3512RunsNow, true)], deed := restartsT3512New, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsT3512OnNewValue.watch : Watch restartsT3512OnNewValue where read := fun es => onlyAbout (restartsT3512OnNewValueCases.flatMap (·.2.2)) (ueSteps takesAcceptTimers .whole es)

def keepsTimersWithoutValueCases : List StepCase :=
  [([forUpdate], [acceptHas "a T3512 value"], [usesStoredT3512]),
   ([forUpdate], [acceptHas "a non-3GPP de-registration timer value"], [usesStoredNon3gppTimer])]

/-- Without a T3512 value, the UE keeps the stored one; without a non-3GPP de-registration timer value, the stored one or else the default. -/
abbrev keepsTimersWithoutValue : Rule (Step takesAcceptTimers) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsTimersWithoutValueCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "a T3512 value", false)], deed := usesStoredT3512, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "a T3512 value", false)], deed := usesStoredT3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsTimersWithoutValue.watch : Watch keepsTimersWithoutValue where read := fun es => onlyAbout (keepsTimersWithoutValueCases.flatMap (·.2.2)) (ueSteps takesAcceptTimers .whole es)

def noT3324WithoutCases : List StepCase :=
  [([forUpdate], [acceptHas "a T3324 value"], [startsT3324Now])]

/-- Without a T3324 value, the UE does not start T3324 until the network gives one. -/
abbrev noT3324Without : Rule (Step takesAcceptTimers) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noT3324WithoutCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (acceptHas "a T3324 value", false)], deed := startsT3324Now, done := false }
  broken := { facts := [(forUpdate, true), (acceptHas "a T3324 value", false)], deed := startsT3324Now, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3324Without.watch : Watch noT3324Without where read := fun es => onlyAbout (noT3324WithoutCases.flatMap (·.2.2)) (ueSteps takesAcceptTimers .whole es)

def stopsT3448WithoutCases : List StepCase :=
  [([forUpdate, gmmIdle, runsT3448Now], [acceptHas "a T3448 value"], [stopsT3448Here])]

/-- For an update started in 5GMM-IDLE mode, without a T3448 value, the UE stops T3448 if it runs. -/
abbrev stopsT3448Without : Rule (Step takesAcceptTimers) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsT3448WithoutCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (gmmIdle, true), (runsT3448Now, true), (acceptHas "a T3448 value", false)], deed := stopsT3448Here, done := true }
  broken := { facts := [(forUpdate, true), (gmmIdle, true), (runsT3448Now, true), (acceptHas "a T3448 value", false)], deed := stopsT3448Here, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3448Without.watch : Watch stopsT3448Without where read := fun es => onlyAbout (stopsT3448WithoutCases.flatMap (·.2.2)) (ueSteps takesAcceptTimers .whole es)

def keepsTaiListWithoutNewCases : List StepCase :=
  [([forUpdate], [acceptHas "a TAI list", acceptHas "all the PLMN as registration area"], [keepsOldTaiListUp])]

/-- Without a TAI list, the UE considers its old TAI list valid. -/
abbrev keepsTaiListWithoutNew : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsTaiListWithoutNewCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "a TAI list", false), (acceptHas "all the PLMN as registration area", false)], deed := keepsOldTaiListUp, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "a TAI list", false), (acceptHas "all the PLMN as registration area", false)], deed := keepsOldTaiListUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsTaiListWithoutNew.watch : Watch keepsTaiListWithoutNew where read := fun es => onlyAbout (keepsTaiListWithoutNewCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def copiesListsAcrossPlmnsCases : List StepCase :=
  [([forUpdate, areaAcrossPlmns2, storedAllowedRa], [], [storesListForEach]),
   ([forUpdate, areaAcrossPlmns2, storedRejectedRa], [], [storesListForEach]),
   ([forUpdate, areaAcrossPlmns2, storedRejectedNssaa], [], [storesListForEach]),
   ([forUpdate, areaAcrossPlmns2, storedRejectedMax], [], [storesListForEach]),
   ([forUpdate, areaAcrossPlmns2, withPending], [], [storesListForEach]),
   ([forUpdate, areaAcrossPlmns2, storedPartlyRejected], [], [storesListForEach])]

/-- If the registration area has TAIs of equivalent PLMNs, the UE stores, for each of them, the allowed NSSAI and the rejected NSSAI for the registration area, the rejected NSSAIs for failed or revoked NSSAA and for the maximum number of UEs, the pending NSSAI and the partially rejected NSSAI that it already stores. -/
abbrev copiesListsAcrossPlmns : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase copiesListsAcrossPlmnsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (areaAcrossPlmns2, true), (storedAllowedRa, true)], deed := storesListForEach, done := true }
  broken := { facts := [(forUpdate, true), (areaAcrossPlmns2, true), (storedAllowedRa, true)], deed := storesListForEach, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def copiesListsAcrossPlmns.watch : Watch copiesListsAcrossPlmns where read := fun es => onlyAbout (copiesListsAcrossPlmnsCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def dropsForbiddenAfterEmergencyCases : List StepCase :=
  [([forUpdate, acceptHas "a list of equivalent PLMNs", hasEmergencySession], [acceptFromSnpn, registeredForEmergency, registeredForDisasterRoaming], [removesForbiddenLater]),
   ([forUpdate, acceptFromSnpn, acceptHas "a list of equivalent SNPNs", hasEmergencySession], [registeredForEmergency], [removesForbiddenLater])]

/-- With an emergency PDU session, a UE that is registered neither for emergency services nor, for a PLMN, for disaster roaming removes the forbidden PLMNs or SNPNs from the list of equivalent ones when the emergency PDU session is released. -/
abbrev dropsForbiddenAfterEmergency : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsForbiddenAfterEmergencyCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "a list of equivalent PLMNs", true), (hasEmergencySession, true), (acceptFromSnpn, false), (registeredForEmergency, false), (registeredForDisasterRoaming, false)], deed := removesForbiddenLater, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "a list of equivalent PLMNs", true), (hasEmergencySession, true), (acceptFromSnpn, false), (registeredForEmergency, false), (registeredForDisasterRoaming, false)], deed := removesForbiddenLater, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsForbiddenAfterEmergency.watch : Watch dropsForbiddenAfterEmergency where read := fun es => onlyAbout (dropsForbiddenAfterEmergencyCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def takesEmergencyBitCases : List StepCase :=
  [([forUpdate, acceptHas "the emergency registered bit"], [registeredForEmergency], [holdsEmergencyRegistered])]

/-- Told by the emergency registered bit that it is registered for emergency services, a UE not yet so considers itself registered for them and releases locally its non-emergency PDU sessions. -/
abbrev takesEmergencyBit : Rule (Step takesAcceptResult) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesEmergencyBitCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "the emergency registered bit", true), (registeredForEmergency, false)], deed := holdsEmergencyRegistered, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "the emergency registered bit", true), (registeredForEmergency, false)], deed := holdsEmergencyRegistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesEmergencyBit.watch : Watch takesEmergencyBit where read := fun es => onlyAbout (takesEmergencyBitCases.flatMap (·.2.2)) (ueSteps takesAcceptResult .whole es)

def keepsAllowedInUpdateCases : List StepCase :=
  [([forUpdate, onlyPeriodic, acceptHas "the NSSAA to be performed indicator not set"], [acceptHas "an allowed NSSAI"], [keepsAllowedValid]),
   ([forUpdate, nbN1, acceptHas "the NSSAA to be performed indicator not set"], [acceptHas "an allowed NSSAI"], [keepsAllowedValid])]

/-- In a periodic registration update, or a mobility one in NB-N1 mode, without the NSSAA to be performed indicator and without an allowed NSSAI, the UE considers its allowed NSSAI valid. -/
abbrev keepsAllowedInUpdate : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsAllowedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (onlyPeriodic, true), (acceptHas "the NSSAA to be performed indicator not set", true), (acceptHas "an allowed NSSAI", false)], deed := keepsAllowedValid, done := true }
  broken := { facts := [(forUpdate, true), (onlyPeriodic, true), (acceptHas "the NSSAA to be performed indicator not set", true), (acceptHas "an allowed NSSAI", false)], deed := keepsAllowedValid, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsAllowedInUpdate.watch : Watch keepsAllowedInUpdate where read := fun es => onlyAbout (keepsAllowedInUpdateCases.flatMap (·.2.2)) (ueSteps takesAcceptSlices .whole es)

def movesSessionSlicesCases : List StepCase :=
  [([forUpdate, allowedMatchesSession], [], [updatesSessionSlice])]

/-- For an active PDU session whose HPLMN S-NSSAI the allowed NSSAI matches, the UE updates locally the S-NSSAI of the session. -/
abbrev movesSessionSlices : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase movesSessionSlicesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (allowedMatchesSession, true)], deed := updatesSessionSlice, done := true }
  broken := { facts := [(forUpdate, true), (allowedMatchesSession, true)], deed := updatesSessionSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movesSessionSlices.watch : Watch movesSessionSlices where read := fun es => onlyAbout (movesSessionSlicesCases.flatMap (·.2.2)) (ueSteps takesAcceptSlices .whole es)

def mayDropSessionSlicesCases : List StepCase :=
  [([forUpdate, allowedMissesSession], [sessionItselfEmergency, sessionOfOnboarding], [releasesSessionAlone]),
   ([forUpdate, sessionSliceNotHere], [], [startsSessionRelease, startsDataOffChange])]

/-- If the allowed NSSAI does not match it, the UE may release locally the session, if it is neither an emergency PDU session nor one set up for onboarding services; for a session whose S-NSSAI is partially allowed and not allowed in the current TA, the UE may start the PDU session release or a modification for the 3GPP PS data off status. -/
abbrev mayDropSessionSlices : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDropSessionSlicesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (allowedMissesSession, true), (sessionItselfEmergency, false), (sessionOfOnboarding, false)], deed := releasesSessionAlone, done := true }
  broken := { facts := [(forUpdate, true), (allowedMissesSession, true), (sessionItselfEmergency, false), (sessionOfOnboarding, false)], deed := releasesSessionAlone, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDropSessionSlices.watch : Watch mayDropSessionSlices where read := fun es => onlyAbout (mayDropSessionSlicesCases.flatMap (·.2.2)) (ueSteps takesAcceptSlices .whole es)

def smfMayReleaseSliceCases : List StepCase :=
  [([forUpdate, sessionSliceNotHere], [], [startsSessionRelease])]

/-- For such a session, the SMF may start the PDU session release procedure. -/
abbrev smfMayReleaseSlice : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase smfMayReleaseSliceCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sessionSliceNotHere, true)], deed := startsSessionRelease, done := true }
  broken := { facts := [(forUpdate, true), (sessionSliceNotHere, true)], deed := startsSessionRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayReleaseSlice.watch : Watch smfMayReleaseSlice where read := fun es => onlyAbout (smfMayReleaseSliceCases.flatMap (·.2.2)) (networkSteps takesAcceptSlices .whole es)

def waitsForSlicesInUpdateCases : List StepCase :=
  [([forUpdate], [updateForEmergency], [updatesWithUplinkStatus]),
   ([forUpdate], [serviceCaseAllowedInUpdate], [startsServiceHere]),
   ([forUpdate], [sessionCaseAllowedInUpdate], [startsSessionProcedure]),
   ([forUpdate], [transportAllowed], [startsTransportHere])]

/-- Until it gets an allowed or partially allowed NSSAI, the UE does not update with the Uplink data status IE but for emergency services, nor start a service request but for emergency services and fallback, answers to paging or notification over non-3GPP access and the cases of 5.6.1.1, nor a 5GSM procedure but for emergency services, a change of 3GPP PS data off status or a session release, nor a NAS transport but for the containers allowed then. -/
abbrev waitsForSlicesInUpdate : Rule (Step waitsForAllowedNssai) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsForSlicesInUpdateCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (updateForEmergency, false)], deed := updatesWithUplinkStatus, done := false }
  broken := { facts := [(forUpdate, true), (updateForEmergency, false)], deed := updatesWithUplinkStatus, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsForSlicesInUpdate.watch : Watch waitsForSlicesInUpdate where read := fun es => onlyAbout (waitsForSlicesInUpdateCases.flatMap (·.2.2)) (ueSteps waitsForAllowedNssai .whole es)

def takesReactivationAccessCases : List StepCase :=
  [([forUpdate, reactivatedOver3gpp], [], [movesSessionTo3gpp]),
   ([forUpdate, notReactivatedOver3gpp], [], [keepsSessionOnNon3gpp])]

/-- A session that the UE allowed back to 3GPP access is associated with 3GPP access if its user-plane resources were reactivated, and with non-3GPP access if they cannot be. -/
abbrev takesReactivationAccess : Rule (Step takesInitialAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesReactivationAccessCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (reactivatedOver3gpp, true)], deed := movesSessionTo3gpp, done := true }
  broken := { facts := [(forUpdate, true), (reactivatedOver3gpp, true)], deed := movesSessionTo3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesReactivationAccess.watch : Watch takesReactivationAccess where read := fun es => onlyAbout (takesReactivationAccessCases.flatMap (·.2.2)) (ueSteps takesInitialAccept .whole es)

def takesLadnInUpdateCases : List StepCase :=
  [([forUpdate, acceptHas "LADN information"], [], [replacesLadn]),
   ([forUpdate, acceptHas "extended LADN information"], [], [replacesLadn]),
   ([forUpdate, noLadnInUpdate], [], [deletesOldLadn]),
   ([forUpdate, noExtendedLadnInUpdate], [], [deletesOldExtendedLadn])]

/-- With LADN or extended LADN information, the UE replaces the old one; without either IE in the REGISTRATION ACCEPT of an update, it deletes its old information of that kind. -/
abbrev takesLadnInUpdate : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesLadnInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "LADN information", true)], deed := replacesLadn, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "LADN information", true)], deed := replacesLadn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesLadnInUpdate.watch : Watch takesLadnInUpdate where read := fun es => onlyAbout (takesLadnInUpdateCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def takesSessionStatusCases : List StepCase :=
  [([forUpdate, statusCameInAccept], [mapsBearersBack], [releasesSessionsSaidInactive]),
   ([forUpdate, statusCameInAccept, mapsBearersBack], [], [ignoresStatusInAccept]),
   ([forUpdate, bearerStatusInAccept], [], [deletesInactiveQos])]

/-- With a PDU session status IE, the UE releases locally the sessions and MA user plane resources of this access that the AMF says inactive, unless it ignores the IE, as after an idle change from S1 mode with N26 interworking in single-registration mode within its registered network; with an EPS bearer context status IE, it deletes the QoS of the inactive bearers. -/
abbrev takesSessionStatus : Rule (Step takesInitialAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesSessionStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (statusCameInAccept, true), (mapsBearersBack, false)], deed := releasesSessionsSaidInactive, done := true }
  broken := { facts := [(forUpdate, true), (statusCameInAccept, true), (mapsBearersBack, false)], deed := releasesSessionsSaidInactive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesSessionStatus.watch : Watch takesSessionStatus where read := fun es => onlyAbout (takesSessionStatusCases.flatMap (·.2.2)) (ueSteps takesInitialAccept .whole es)

def dropsWithdrawnIdentitiesCases : List StepCase :=
  [([forUpdate, mpsWithdrawn], [], [dropsAccessIdentity1]),
   ([forUpdate, mcsWithdrawn], [], [dropsAccessIdentity2])]

/-- When an update withdraws access identity 1 or 2 during sessions that relied on it, the UE no longer acts with it unless the USIM configures it for the RPLMN or an equivalent PLMN. -/
abbrev dropsWithdrawnIdentities : Rule (Step takesAcceptInterworking) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsWithdrawnIdentitiesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (mpsWithdrawn, true)], deed := dropsAccessIdentity1, done := true }
  broken := { facts := [(forUpdate, true), (mpsWithdrawn, true)], deed := dropsAccessIdentity1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsWithdrawnIdentities.watch : Watch dropsWithdrawnIdentities where read := fun es => onlyAbout (dropsWithdrawnIdentitiesCases.flatMap (·.2.2)) (ueSteps takesAcceptInterworking .whole es)

def leavesOldNon3gppCases : List StepCase :=
  [([forUpdate, acceptOnNewNon3gpp], [], [holdsOldNon3gppGone])]

/-- Accepted over the new non-3GPP access after an update for path switching, the UE considers itself de-registered over the old one. -/
abbrev leavesOldNon3gpp : Rule (Step takesInitialAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesOldNon3gppCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptOnNewNon3gpp, true)], deed := holdsOldNon3gppGone, done := true }
  broken := { facts := [(forUpdate, true), (acceptOnNewNon3gpp, true)], deed := holdsOldNon3gppGone, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesOldNon3gpp.watch : Watch leavesOldNon3gpp where read := fun es => onlyAbout (leavesOldNon3gppCases.flatMap (·.2.2)) (ueSteps takesInitialAccept .whole es)

def entersNonAllowedOn28Cases : List StepCase :=
  [([forUpdate, reactivationCause28], [], [entersNonAllowedService])]

/-- Given cause #28 for a session that cannot be reactivated, the UE enters 5GMM-REGISTERED.NON-ALLOWED-SERVICE as 5.3.5 says. -/
abbrev entersNonAllowedOn28 : Rule (Step takesInitialAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase entersNonAllowedOn28Cases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (reactivationCause28, true)], deed := entersNonAllowedService, done := true }
  broken := { facts := [(forUpdate, true), (reactivationCause28, true)], deed := entersNonAllowedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entersNonAllowedOn28.watch : Watch entersNonAllowedOn28 where read := fun es => onlyAbout (entersNonAllowedOn28Cases.flatMap (·.2.2)) (ueSteps takesInitialAccept .whole es)

def leavesOnBadSorCases : List StepCase :=
  [([forUpdate, acceptHas "a SOR transparent container", triesOtherPlmn], [sorPassesIntegrity], [releasesOnBadSorUp]),
   ([forUpdate, acceptHas "a SOR transparent container", triesOtherSnpn], [sorPassesIntegrity], [releasesOnBadSorUp])]

/-- With a SOR transparent container that fails the integrity check, a UE that attempts to obtain service on another PLMN or SNPN releases the connection after sending REGISTRATION COMPLETE. -/
abbrev leavesOnBadSor : Rule (Step takesAcceptSteering) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesOnBadSorCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "a SOR transparent container", true), (triesOtherPlmn, true), (sorPassesIntegrity, false)], deed := releasesOnBadSorUp, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "a SOR transparent container", true), (triesOtherPlmn, true), (sorPassesIntegrity, false)], deed := releasesOnBadSorUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesOnBadSor.watch : Watch leavesOnBadSor where read := fun es => onlyAbout (leavesOnBadSorCases.flatMap (·.2.2)) (ueSteps takesAcceptSteering .whole es)

def restartsFallbackCases : List StepCase :=
  [([forUpdate, fallbackPending], [], [restartsServiceRequest])]

/-- With an emergency services fallback pending, the UE restarts the service request procedure after the update succeeds. -/
abbrev restartsFallback : Rule (Step takesInitialAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsFallbackCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (fallbackPending, true)], deed := restartsServiceRequest, done := true }
  broken := { facts := [(forUpdate, true), (fallbackPending, true)], deed := restartsServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsFallback.watch : Watch restartsFallback where read := fun es => onlyAbout (restartsFallbackCases.flatMap (·.2.2)) (ueSteps takesInitialAccept .whole es)

def readsDisasterUpdateCases : List StepCase :=
  [([forUpdate, disasterUpdate, acceptHas "the result without additional information on disaster roaming", plmnIsForbidden], [], [holdsDisasterRegistered]),
   ([forUpdate, disasterUpdate, acceptHas "the result without additional information on disaster roaming", rplmnAllowable, disasterCellOffers], [], [holdsDisasterRegistered]),
   ([forUpdate, disasterUpdate, acceptHas "the result without additional information on disaster roaming", rplmnAllowable], [disasterCellOffers], [holdsNormalRegistered])]

/-- After a disaster roaming mobility registration update with no additional information, the UE considers itself registered for disaster roaming if the RPLMN is forbidden, or allowable while the camped cell offers disaster roaming for its PLMN with disaster condition; registered for normal services otherwise. -/
abbrev readsDisasterUpdate : Rule (Step takesAcceptDisaster) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase readsDisasterUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (disasterUpdate, true), (acceptHas "the result without additional information on disaster roaming", true), (plmnIsForbidden, true)], deed := holdsDisasterRegistered, done := true }
  broken := { facts := [(forUpdate, true), (disasterUpdate, true), (acceptHas "the result without additional information on disaster roaming", true), (plmnIsForbidden, true)], deed := holdsDisasterRegistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsDisasterUpdate.watch : Watch readsDisasterUpdate where read := fun es => onlyAbout (readsDisasterUpdateCases.flatMap (·.2.2)) (ueSteps takesAcceptDisaster .whole es)

def takesForbiddenTaisInUpdateCases : List StepCase :=
  [([forUpdate, listedForRoaming, ofOwnPlmns], [alreadyForRoaming], [stores taiForRoaming, takesTaiOffAreaList]),
   ([forUpdate, listedForRegional, ofOwnPlmns], [alreadyForRegional], [stores taiForRegional, takesTaiOffAreaList]),
   ([forUpdate], [ofOwnPlmns], [ignores theTai])]

/-- From a REGISTRATION ACCEPT of an update, the UE stores each forbidden TAI of the serving PLMN or of an equivalent one that is not yet in the list concerned, for roaming or for regional provision of service, in this list, and removes it from its TAI list; it ignores the TAIs of other PLMNs. -/
abbrev takesForbiddenTaisInUpdate : Rule (Step acceptForbidsTai) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesForbiddenTaisInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (listedForRoaming, true), (ofOwnPlmns, true), (alreadyForRoaming, false)], deed := stores taiForRoaming, done := true }
  broken := { facts := [(forUpdate, true), (listedForRoaming, true), (ofOwnPlmns, true), (alreadyForRoaming, false)], deed := stores taiForRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesForbiddenTaisInUpdate.watch : Watch takesForbiddenTaisInUpdate where read := fun es => onlyAbout (takesForbiddenTaisInUpdateCases.flatMap (·.2.2)) (ueSteps acceptForbidsTai .whole es)

def takesServingNidCases : List StepCase :=
  [([forUpdate, acceptWithNid], [], [derivesRsnpnUp])]

/-- With the NID of the serving SNPN, the UE determines the identity of the RSNPN from it and the MCC and MNC of the new 5G-GUTI. -/
abbrev takesServingNid : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesServingNidCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptWithNid, true)], deed := derivesRsnpnUp, done := true }
  broken := { facts := [(forUpdate, true), (acceptWithNid, true)], deed := derivesRsnpnUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesServingNid.watch : Watch takesServingNid where read := fun es => onlyAbout (takesServingNidCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

end FiveG.Nas
