import FiveG.Nas.Registration.UpdateAccepted
import FiveG.Nas.Story

/-! The subjects of: What the UE does with the REGISTRATION ACCEPT of a registration for mobility and periodic registration update (24.501 5.5.1.3.4) -/
namespace FiveG.Nas

def updAccepted0Scenario : List Event :=
  story 1000 "updAc0r0c0" (know [isUe, forUpdate, acceptHas "a T3512 value", t3512Differs, t3512RunsNow] ++ on takesAcceptTimers [restartsT3512New] ++ ends)
  ++ story 1100 "updAc0r1c0" (know [isUe, forUpdate] ++ lack [acceptHas "a T3512 value"] ++ on takesAcceptTimers [usesStoredT3512] ++ ends)
  ++ story 1200 "updAc0r1c1" (know [isUe, forUpdate] ++ lack [acceptHas "a non-3GPP de-registration timer value"] ++ on takesAcceptTimers [usesStoredNon3gppTimer] ++ ends)
  ++ story 1300 "updAc0r2c0" (know [isUe, forUpdate] ++ lack [acceptHas "a T3324 value"] ++ on takesAcceptTimers [] [startsT3324Now] ++ ends)
  ++ story 1400 "updAc0r3c0" (know [isUe, forUpdate, gmmIdle, runsT3448Now] ++ lack [acceptHas "a T3448 value"] ++ on takesAcceptTimers [stopsT3448Here] ++ ends)
  ++ story 1500 "updAc0r4c0" (know [isUe, forUpdate] ++ lack [acceptHas "a TAI list", acceptHas "all the PLMN as registration area"] ++ on takesAcceptLists [keepsOldTaiListUp] ++ ends)
  ++ story 1600 "updAc0r5c0" (know [isUe, forUpdate, areaAcrossPlmns2, storedAllowedRa] ++ on takesAcceptLists [storesListForEach] ++ ends)
  ++ story 1700 "updAc0r5c1" (know [isUe, forUpdate, areaAcrossPlmns2, storedRejectedRa] ++ on takesAcceptLists [storesListForEach] ++ ends)
  ++ story 1800 "updAc0r5c2" (know [isUe, forUpdate, areaAcrossPlmns2, storedRejectedNssaa] ++ on takesAcceptLists [storesListForEach] ++ ends)
  ++ story 1900 "updAc0r5c3" (know [isUe, forUpdate, areaAcrossPlmns2, storedRejectedMax] ++ on takesAcceptLists [storesListForEach] ++ ends)
  ++ story 2000 "updAc0r5c4" (know [isUe, forUpdate, areaAcrossPlmns2, withPending] ++ on takesAcceptLists [storesListForEach] ++ ends)
  ++ story 2100 "updAc0r5c5" (know [isUe, forUpdate, areaAcrossPlmns2, storedPartlyRejected] ++ on takesAcceptLists [storesListForEach] ++ ends)
  ++ story 2200 "updAc0r6c0" (know [isUe, forUpdate, acceptHas "a list of equivalent PLMNs", hasEmergencySession] ++ lack [acceptFromSnpn, registeredForEmergency, registeredForDisasterRoaming] ++ on takesAcceptLists [removesForbiddenLater] ++ ends)
  ++ story 2300 "updAc0r6c1" (know [isUe, forUpdate, acceptFromSnpn, acceptHas "a list of equivalent SNPNs", hasEmergencySession] ++ lack [registeredForEmergency] ++ on takesAcceptLists [removesForbiddenLater] ++ ends)
  ++ story 2400 "updAc0r7c0" (know [isUe, forUpdate, acceptHas "the emergency registered bit"] ++ lack [registeredForEmergency] ++ on takesAcceptResult [holdsEmergencyRegistered] ++ ends)

def updAccepted0Subject : Subject where
  title := "What the UE does with the REGISTRATION ACCEPT of a registration for mobility and periodic registration update (24.501 5.5.1.3.4), part 1"
  members := [⟨restartsT3512OnNewValue.watch⟩, ⟨keepsTimersWithoutValue.watch⟩, ⟨noT3324Without.watch⟩, ⟨stopsT3448Without.watch⟩, ⟨keepsTaiListWithoutNew.watch⟩, ⟨copiesListsAcrossPlmns.watch⟩, ⟨dropsForbiddenAfterEmergency.watch⟩, ⟨takesEmergencyBit.watch⟩]
  scenario := updAccepted0Scenario
  together := Or.inr (by decide +kernel)

def updAccepted1Scenario : List Event :=
  story 1000 "updAc1r0c0" (know [isUe, forUpdate, onlyPeriodic, acceptHas "the NSSAA to be performed indicator not set"] ++ lack [acceptHas "an allowed NSSAI"] ++ on takesAcceptSlices [keepsAllowedValid] ++ ends)
  ++ story 1100 "updAc1r0c1" (know [isUe, forUpdate, nbN1, acceptHas "the NSSAA to be performed indicator not set"] ++ lack [acceptHas "an allowed NSSAI"] ++ on takesAcceptSlices [keepsAllowedValid] ++ ends)
  ++ story 1200 "updAc1r1c0" (know [isUe, forUpdate, allowedMatchesSession] ++ on takesAcceptSlices [updatesSessionSlice] ++ ends)
  ++ story 1300 "updAc1r2c0" (know [isUe, forUpdate, allowedMissesSession] ++ lack [sessionItselfEmergency, sessionOfOnboarding] ++ on takesAcceptSlices [releasesSessionAlone] ++ ends)
  ++ story 1400 "updAc1r2c1" (know [isUe, forUpdate, sessionSliceNotHere] ++ on takesAcceptSlices [startsSessionRelease, startsDataOffChange] ++ ends)
  ++ story 1500 "updAc1r3c0" (know [isNetwork, forUpdate, sessionSliceNotHere] ++ on takesAcceptSlices [startsSessionRelease] ++ ends)
  ++ story 1600 "updAc1r4c0" (know [isUe, forUpdate] ++ lack [updateForEmergency] ++ on waitsForAllowedNssai [] [updatesWithUplinkStatus] ++ ends)
  ++ story 1700 "updAc1r4c1" (know [isUe, forUpdate] ++ lack [serviceCaseAllowedInUpdate] ++ on waitsForAllowedNssai [] [startsServiceHere] ++ ends)
  ++ story 1800 "updAc1r4c2" (know [isUe, forUpdate] ++ lack [sessionCaseAllowedInUpdate] ++ on waitsForAllowedNssai [] [startsSessionProcedure] ++ ends)
  ++ story 1900 "updAc1r4c3" (know [isUe, forUpdate] ++ lack [transportAllowed] ++ on waitsForAllowedNssai [] [startsTransportHere] ++ ends)
  ++ story 2000 "updAc1r5c0" (know [isUe, forUpdate, reactivatedOver3gpp] ++ on takesInitialAccept [movesSessionTo3gpp] ++ ends)
  ++ story 2100 "updAc1r5c1" (know [isUe, forUpdate, notReactivatedOver3gpp] ++ on takesInitialAccept [keepsSessionOnNon3gpp] ++ ends)
  ++ story 2200 "updAc1r6c0" (know [isUe, forUpdate, acceptHas "LADN information"] ++ on takesAcceptLists [replacesLadn] ++ ends)
  ++ story 2300 "updAc1r6c1" (know [isUe, forUpdate, acceptHas "extended LADN information"] ++ on takesAcceptLists [replacesLadn] ++ ends)
  ++ story 2400 "updAc1r6c2" (know [isUe, forUpdate, noLadnInUpdate] ++ on takesAcceptLists [deletesOldLadn] ++ ends)
  ++ story 2500 "updAc1r6c3" (know [isUe, forUpdate, noExtendedLadnInUpdate] ++ on takesAcceptLists [deletesOldExtendedLadn] ++ ends)
  ++ story 2600 "updAc1r7c0" (know [isUe, forUpdate, statusCameInAccept] ++ lack [mapsBearersBack] ++ on takesInitialAccept [releasesSessionsSaidInactive] ++ ends)
  ++ story 2700 "updAc1r7c1" (know [isUe, forUpdate, statusCameInAccept, mapsBearersBack] ++ on takesInitialAccept [ignoresStatusInAccept] ++ ends)
  ++ story 2800 "updAc1r7c2" (know [isUe, forUpdate, bearerStatusInAccept] ++ on takesInitialAccept [deletesInactiveQos] ++ ends)

def updAccepted1Subject : Subject where
  title := "What the UE does with the REGISTRATION ACCEPT of a registration for mobility and periodic registration update (24.501 5.5.1.3.4), part 2"
  members := [⟨keepsAllowedInUpdate.watch⟩, ⟨movesSessionSlices.watch⟩, ⟨mayDropSessionSlices.watch⟩, ⟨smfMayReleaseSlice.watch⟩, ⟨waitsForSlicesInUpdate.watch⟩, ⟨takesReactivationAccess.watch⟩, ⟨takesLadnInUpdate.watch⟩, ⟨takesSessionStatus.watch⟩]
  scenario := updAccepted1Scenario
  together := Or.inr (by decide +kernel)

def updAccepted2Scenario : List Event :=
  story 1000 "updAc2r0c0" (know [isUe, forUpdate, mpsWithdrawn] ++ on takesAcceptInterworking [dropsAccessIdentity1] ++ ends)
  ++ story 1100 "updAc2r0c1" (know [isUe, forUpdate, mcsWithdrawn] ++ on takesAcceptInterworking [dropsAccessIdentity2] ++ ends)
  ++ story 1200 "updAc2r1c0" (know [isUe, forUpdate, acceptOnNewNon3gpp] ++ on takesInitialAccept [holdsOldNon3gppGone] ++ ends)
  ++ story 1300 "updAc2r2c0" (know [isUe, forUpdate, reactivationCause28] ++ on takesInitialAccept [entersNonAllowedService] ++ ends)
  ++ story 1400 "updAc2r3c0" (know [isUe, forUpdate, acceptHas "a SOR transparent container", triesOtherPlmn] ++ lack [sorPassesIntegrity] ++ on takesAcceptSteering [releasesOnBadSorUp] ++ ends)
  ++ story 1500 "updAc2r3c1" (know [isUe, forUpdate, acceptHas "a SOR transparent container", triesOtherSnpn] ++ lack [sorPassesIntegrity] ++ on takesAcceptSteering [releasesOnBadSorUp] ++ ends)
  ++ story 1600 "updAc2r4c0" (know [isUe, forUpdate, fallbackPending] ++ on takesInitialAccept [restartsServiceRequest] ++ ends)
  ++ story 1700 "updAc2r5c0" (know [isUe, forUpdate, disasterUpdate, acceptHas "the result without additional information on disaster roaming", plmnIsForbidden] ++ on takesAcceptDisaster [holdsDisasterRegistered] ++ ends)
  ++ story 1800 "updAc2r5c1" (know [isUe, forUpdate, disasterUpdate, acceptHas "the result without additional information on disaster roaming", rplmnAllowable, disasterCellOffers] ++ on takesAcceptDisaster [holdsDisasterRegistered] ++ ends)
  ++ story 1900 "updAc2r5c2" (know [isUe, forUpdate, disasterUpdate, acceptHas "the result without additional information on disaster roaming", rplmnAllowable] ++ lack [disasterCellOffers] ++ on takesAcceptDisaster [holdsNormalRegistered] ++ ends)
  ++ story 2000 "updAc2r6c0" (know [isUe, forUpdate, listedForRoaming, ofOwnPlmns] ++ lack [alreadyForRoaming] ++ on acceptForbidsTai [stores taiForRoaming, takesTaiOffAreaList] ++ ends)
  ++ story 2100 "updAc2r6c1" (know [isUe, forUpdate, listedForRegional, ofOwnPlmns] ++ lack [alreadyForRegional] ++ on acceptForbidsTai [stores taiForRegional, takesTaiOffAreaList] ++ ends)
  ++ story 2200 "updAc2r6c2" (know [isUe, forUpdate] ++ lack [ofOwnPlmns] ++ on acceptForbidsTai [ignores theTai] ++ ends)
  ++ story 2300 "updAc2r7c0" (know [isUe, forUpdate, acceptWithNid] ++ on takesAcceptLists [derivesRsnpnUp] ++ ends)

def updAccepted2Subject : Subject where
  title := "What the UE does with the REGISTRATION ACCEPT of a registration for mobility and periodic registration update (24.501 5.5.1.3.4), part 3"
  members := [⟨dropsWithdrawnIdentities.watch⟩, ⟨leavesOldNon3gpp.watch⟩, ⟨entersNonAllowedOn28.watch⟩, ⟨leavesOnBadSor.watch⟩, ⟨restartsFallback.watch⟩, ⟨readsDisasterUpdate.watch⟩, ⟨takesForbiddenTaisInUpdate.watch⟩, ⟨takesServingNid.watch⟩]
  scenario := updAccepted2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
