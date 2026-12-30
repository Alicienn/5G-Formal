import FiveG.Nas.Registration.Failing
import FiveG.Nas.Story

/-! The subjects of: the abnormal cases of the initial registration in the UE (24.501 5.5.1.2.7) -/
namespace FiveG.Nas

def regFailing0Scenario : List Event :=
  story 1000 "Faili0p0r0c0" (know [isUe] ++ lack [highPriority, initialIsEmergency, askedToReregister, exceptionInT3346, initialForEmergencySession] ++ on needsInitialInT3346 [] [startsInitialProcedure] ++ ends)
  ++ story 1100 "Faili0p0r1c0" (know [isUe] ++ lack [highPriority, initialIsEmergency, exceptionInT3447] ++ on needsInitialInT3447 [] [startsWithFollowOn] ++ ends)
  ++ story 1200 "Faili0p0r2c0" (know [isUe] ++ on needsInitialInT3346 [performs staysInCell, performs cellReselection] ++ ends)
  ++ story 1300 "Faili0p0r3c0" (know [isUe] ++ on needsInitialInT3447 [performs staysInCell, performs cellReselection] ++ ends)
  ++ story 1400 "Faili0p0r4c0" (know [isUe, initialStillNeeded] ++ on t3447Over [startsInitialProcedure] ++ ends)
  ++ story 1500 "Faili0p0r5c0" (know [isUe] ++ on initialBarred [] [startsInitialProcedure, picksOtherCore] ++ ends)
  ++ story 1600 "Faili0p0r6c0" (know [isUe] ++ on initialBarred [performs staysInCell, performs cellReselection] ++ ends)
  ++ story 1700 "Faili0p0r7c0" (know [isUe] ++ lack [requestWasSent] ++ on initialBarredWidely [actsAsBarred] ++ ends)
  ++ story 1800 "Faili0p0r7c1" (know [isUe, requestWasSent] ++ on initialBarredWidely [actsAsLayerFailure] ++ ends)
  ++ story 1900 "Faili0p0r8c0" (know [isUe, initialStillNeeded] ++ on initialBarringEnds [startsInitialProcedure] ++ ends)

def regFailing0Subject : Subject where
  title := "An initial registration held back by a timer or by access barring"
  members := [⟨notInT3346.watch⟩, ⟨notInT3447.watch⟩, ⟨waitsInCellForT3346.watch⟩, ⟨waitsInCellForT3447.watch⟩, ⟨startsAfterT3447.watch⟩, ⟨notWhenBarred.watch⟩, ⟨waitsInCellWhenBarred.watch⟩, ⟨actsOnWideBarring.watch⟩, ⟨startsAfterBarring.watch⟩]
  scenario := regFailing0Scenario
  together := Or.inr (by decide +kernel)

def regFailing1Scenario : List Event :=
  story 1000 "Faili1p0r0c0" (know [isUe] ++ on initialTimesOut [abortsInitialProcedure] ++ ends)
  ++ story 1100 "Faili1p0r0c1" (know [isUe] ++ lack [initialIsEmergency, initialMovesEmergency] ++ on initialTimesOut [releasesNasHere] ++ ends)
  ++ story 1200 "Faili1p0r1c0" (know [isUe, oddCauseValue] ++ on initialGetsCause [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1300 "Faili1p0r2c0" (know [isUe, causeIs 95] ++ lack [initialIsEmergency, initialMovesEmergency] ++ on initialOddReject [setsAttemptsToFive] ++ ends)
  ++ story 1400 "Faili1p0r2c1" (know [isUe, causeIs 96] ++ lack [initialIsEmergency, initialMovesEmergency] ++ on initialOddReject [setsAttemptsToFive] ++ ends)
  ++ story 1500 "Faili1p0r2c2" (know [isUe, causeIs 97] ++ lack [initialIsEmergency, initialMovesEmergency] ++ on initialOddReject [setsAttemptsToFive] ++ ends)
  ++ story 1600 "Faili1p0r2c3" (know [isUe, causeIs 99] ++ lack [initialIsEmergency, initialMovesEmergency] ++ on initialOddReject [setsAttemptsToFive] ++ ends)
  ++ story 1700 "Faili1p0r2c4" (know [isUe, causeIs 111] ++ lack [initialIsEmergency, initialMovesEmergency] ++ on initialOddReject [setsAttemptsToFive] ++ ends)
  ++ story 1800 "Faili1p0r3c0" (know [isUe, inHomeCountryOrSubscribed, retryConfigured] ++ lack [initialForEmergencySession, emergencySession] ++ on initialNoRrc [countsLayerFailure, abortsInitialProcedure] ++ ends)
  ++ story 1900 "Faili1p0r3c1" (know [isUe, inHomeCountryOrSubscribed, retryConfigured, layerCountBelow] ++ lack [initialForEmergencySession, emergencySession] ++ on initialNoRrc [timesT3511ByMin] ++ ends)
  ++ story 2000 "Faili1p0r3c2" (know [isUe, inHomeCountryOrSubscribed, retryConfigured, layerCountReached] ++ lack [initialForEmergencySession, emergencySession] ++ on initialNoRrc [timesT3502ByMax, setsAttemptsToFive] ++ ends)
  ++ story 2100 "Faili1p0r4c0" (know [isUe] ++ on initialLosesLayer [abortsInitialProcedure] ++ ends)

def regFailing1Subject : Subject where
  title := "How an initial registration fails in the UE"
  members := [⟨abortsOnFailure.watch⟩, ⟨treatsOtherCause.watch⟩, ⟨shouldStopTrying.watch⟩, ⟨retriesAsConfigured.watch⟩, ⟨abortsOnLayerFailure.watch⟩]
  scenario := regFailing1Scenario
  together := Or.inr (by decide +kernel)

def regFailing2Scenario : List Event :=
  story 1000 "Faili2p0r0c0" (know [isUe, runsT3510Still] ++ on initialFailed [stopsT3510Now] ++ ends)
  ++ story 1100 "Faili2p0r0c1" (know [isUe] ++ lack [failedByD1, initialIsEmergency, initialForEmergencySession, attemptsWereFive] ++ on initialFailed [countsAttempt] ++ ends)
  ++ story 1200 "Faili2p0r1c0" (know [isUe, attemptsWereFive] ++ on initialFailed [] [countsAttempt] ++ ends)
  ++ story 1300 "Faili2p0r2c0" (know [isUe] ++ lack [attemptsAtFive, initialIsEmergency] ++ on initialFailed [startsT3511Now, enters attemptingRegistration] ++ ends)
  ++ story 1400 "Faili2p0r3c0" (know [isUe, initialStillNeeded] ++ on t3511OverInitial [startsInitialProcedure] ++ ends)
  ++ story 1500 "Faili2p0r4c0" (know [isUe, attemptsAtFive] ++ on initialFailed [deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, entersAttemptingMaySearch] ++ ends)
  ++ story 1600 "Faili2p0r4c1" (know [isUe, attemptsAtFive] ++ lack [t3502IsZero] ++ on initialFailed [startsT3502Now] ++ ends)
  ++ story 1700 "Faili2p0r4c2" (know [isUe, attemptsAtFive, t3502IsZero] ++ on initialFailed [actsAsT3502Over] ++ ends)
  ++ story 1800 "Faili2p0r4c3" (know [isUe, attemptsAtFive] ++ lack [samePlmnOnBoth] ++ on initialFailed [deletes guti5g, deletes ngKsi, deletes equivalentPlmns, deletes equivalentSnpns] ++ ends)
  ++ story 1900 "Faili2p0r5c0" (know [isUe, attemptsAtFive, samePlmnOnBoth] ++ on initialFailed [] [deletes guti5g, deletes ngKsi, deletes equivalentPlmns, deletes equivalentSnpns] ++ ends)
  ++ story 2000 "Faili2p0r5c1" (know [isUe, attemptsAtFive, t3502IsZero] ++ on initialFailed [] [startsT3502Now] ++ ends)
  ++ story 2100 "Faili2p0r6c0" (know [isUe, attemptsAtFive, singleRegistration, overOrdinaryNgran] ++ on initialFailed [asAttachFailure epsStatus, asAttachFailure emmState, asAttachFailure guti4g, asAttachFailure epsTaiList, asAttachFailure epsLastTai, asAttachFailure equivalentPlmns, asAttachFailure eKsi, triesEutran] ++ ends)
  ++ story 2200 "Faili2p0r6c1" (know [isUe, attemptsAtFive, singleRegistration, overSatelliteNgran] ++ on initialFailed [asSatelliteAttachFailure epsStatus, asSatelliteAttachFailure emmState, asSatelliteAttachFailure guti4g, asSatelliteAttachFailure epsTaiList, asSatelliteAttachFailure epsLastTai, asSatelliteAttachFailure equivalentPlmns, asSatelliteAttachFailure eKsi] ++ ends)
  ++ story 2300 "Faili2p0r7c0" (know [isUe, attemptsAtFive, singleRegistration, overOrdinaryNgran] ++ on initialFailed [disablesN1ForFailure] ++ ends)
  ++ story 2400 "Faili2p0r7c1" (know [isUe, attemptsAtFive, singleRegistration, overSatelliteNgran] ++ on initialFailed [triesOtherRadio, disablesSatelliteForFailure] ++ ends)

def regFailing2Subject : Subject where
  title := "What the UE does once its initial registration has failed"
  members := [⟨countsFailure.watch⟩, ⟨countsNoFurther.watch⟩, ⟨triesAgainSoon.watch⟩, ⟨restartsAfterT3511.watch⟩, ⟨givesUpForNow.watch⟩, ⟨keepsForOtherAccess.watch⟩, ⟨turnsToEpc.watch⟩, ⟨mayDisableForFailure.watch⟩]
  scenario := regFailing2Scenario
  together := Or.inr (by decide +kernel)

def regFailing3Scenario : List Event :=
  story 1000 "Faili3p0r0c0" (know [isUe] ++ on initialMustLeave [abortsInitialProcedure, deregistersNow, givesSameIdentity] ++ ends)
  ++ story 1100 "Faili3p0r1c0" (know [isUe, usimRemoved] ++ lack [runsT3519] ++ on initialMustLeave [leavesLocally] ++ ends)
  ++ story 1200 "Faili3p0r2c0" (know [isUe] ++ on initialMeetsDeregistration [abortsDeregistrationHere, progressesInitial] ++ ends)
  ++ story 1300 "Faili3p0r3c0" (know [isUe] ++ lack [gotAcceptAlready] ++ on taiChangesInInitial [abortsInitialProcedure, restartsInitialAtOnce] ++ ends)
  ++ story 1400 "Faili3p0r3c1" (know [isUe, gotAcceptAlready, inTaiList] ++ on taiChangesInInitial [sendsCompleteStill] ++ ends)
  ++ story 1500 "Faili3p0r3c2" (know [isUe, gotAcceptAlready] ++ lack [inTaiList] ++ on taiChangesInInitial [abortsInitialProcedure, startsMobilityInstead] ++ ends)
  ++ story 1600 "Faili3p0r3c3" (know [isUe, gotGutiInInitial] ++ on taiChangesInInitial [usesAllocatedGuti] ++ ends)
  ++ story 1700 "Faili3p0r4c0" (know [isUe, inTaiList] ++ on completeNotSent [sendsCompleteStill] ++ ends)
  ++ story 1800 "Faili3p0r4c1" (know [isUe] ++ lack [inTaiList] ++ on completeNotSent [abortsInitialProcedure, startsMobilityInstead] ++ ends)
  ++ story 1900 "Faili3p0r5c0" (know [isUe] ++ on requestNotSent [abortsInitialProcedure, restartsInitialAtOnce] ++ ends)
  ++ story 2000 "Faili3p0r6c0" (know [isUe] ++ lack [initialIsEmergency, initialMovesEmergency] ++ on localizedEnds [resets registrationCounter, stopsT3510Now, abortsInitialProcedure, releasesNasHere, entersLimitedOrSnpnSearch] ++ ends)

def regFailing3Subject : Subject where
  title := "An initial registration that meets another event in the UE"
  members := [⟨leavesDuringInitial.watch⟩, ⟨mayLeaveLocally.watch⟩, ⟨prefersRegistration.watch⟩, ⟨followsTaiChange.watch⟩, ⟨repeatsComplete.watch⟩, ⟨repeatsRequest.watch⟩, ⟨leavesLocalizedSnpn.watch⟩]
  scenario := regFailing3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
