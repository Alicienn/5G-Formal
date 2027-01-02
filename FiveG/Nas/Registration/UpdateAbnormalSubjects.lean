import FiveG.Nas.Registration.UpdateAbnormal
import FiveG.Nas.Story

/-! The subjects of: The failures and abnormal cases of the registration for mobility and periodic registration update in the UE (24.501 5.5.1.3.6 to 5.5.1.3.7) -/
namespace FiveG.Nas

def updAbnormal0Scenario : List Event :=
  story 1000 "updAb0r0c0" (know [isUe, forUpdate, updatesForEmergencySession, failedByReject] ++ on updateForEmergencyFails [handlesAsIn "5.5.1.3.5"] ++ ends)
  ++ story 1100 "updAb0r0c1" (know [isUe, forUpdate, updatesForEmergencySession, failedByAuthReject] ++ on updateForEmergencyFails [handlesAuthenticationReject] ++ ends)
  ++ story 1200 "updAb0r0c2" (know [isUe, forUpdate, updatesForEmergencySession, failedByReject, samePlmnAsLast] ++ on updateForEmergencyFails [informsOrRegistersForEmergency] ++ ends)
  ++ story 1300 "updAb0r0c3" (know [isUe, forUpdate, updatesForEmergencySession, failedByAuthReject, samePlmnAsLast] ++ on updateForEmergencyFails [informsOrRegistersForEmergency] ++ ends)
  ++ story 1400 "updAb0r0c4" (know [isUe, forUpdate, updatesForEmergencySession, failedByCaseB] ++ on updateForEmergencyFails [handlesAsIn "5.5.1.3.7", tellsUpperNoAccess] ++ ends)
  ++ story 1500 "updAb0r0c5" (know [isUe, forUpdate, updatesForEmergencySession, failedByCaseCdeg] ++ on updateForEmergencyFails [handlesAsIn "5.5.1.3.7"] ++ ends)
  ++ story 1600 "updAb0r0c6" (know [isUe, forUpdate, updatesForEmergencySession, failedByCaseCdeg, samePlmnAsLast] ++ on updateForEmergencyFails [informsOrRegistersForEmergency] ++ ends)
  ++ story 1700 "updAb0r1c0" (know [isUe, forUpdate, updatesForEmergencyFallback, failedByReject] ++ on updateForEmergencyFails [handlesAsIn "5.5.1.3.5"] ++ ends)
  ++ story 1800 "updAb0r1c1" (know [isUe, forUpdate, updatesForEmergencyFallback, failedByAuthReject] ++ on updateForEmergencyFails [handlesAuthenticationReject] ++ ends)
  ++ story 1900 "updAb0r1c2" (know [isUe, forUpdate, updatesForEmergencyFallback, failedByCaseB] ++ on updateForEmergencyFails [handlesAsIn "5.5.1.3.7", tellsUpperNoAccess] ++ ends)
  ++ story 2000 "updAb0r1c3" (know [isUe, forUpdate, updatesForEmergencyFallback, failedByCaseCdeg] ++ on updateForEmergencyFails [handlesAsIn "5.5.1.3.7"] ++ ends)
  ++ story 2100 "updAb0r1c4" (know [isUe, forUpdate, updatesForEmergencyFallback, failedByCaseCdeg, campedSamePlmn] ++ lack [triesEutraAfter] ++ on updateForEmergencyFails [tellsUpperFailure] ++ ends)
  ++ story 2200 "updAb0r1c5" (know [isUe, forUpdate, updatesForEmergencyFallback, failedByReject, campedSamePlmn] ++ lack [triesEutraAfter] ++ on updateForEmergencyFails [tellsUpperFailure] ++ ends)
  ++ story 2300 "updAb0r1c6" (know [isUe, forUpdate, updatesForEmergencyFallback, failedByAuthReject, campedSamePlmn] ++ lack [triesEutraAfter] ++ on updateForEmergencyFails [tellsUpperFailure] ++ ends)
  ++ story 2400 "updAb0r2c0" (know [isUe, forUpdate, fallbackPending] ++ lack [updatesForEmergencySession, updatesForEmergencyFallback] ++ on fallbackWaitsOnUpdate [abortsForFallback] ++ ends)
  ++ story 2500 "updAb0r3c0" (know [isUe, forUpdate] ++ lack [connectedNow, pagedNow, notifiedOverNon3gpp, highPriority, emergencyHereOrComing, fallbackAsked, gotConfigurationCommand, exceptionInT3346, musimNeedsNewGuti, reportsCoverageGap] ++ on needsUpdateInT3346 [] [startsUpdateAgain] ++ ends)
  ++ story 2600 "updAb0r4c0" (know [isUe, forUpdate] ++ on needsUpdateInT3346 [performs staysInCell, performs cellReselection] ++ ends)
  ++ story 2700 "updAb0r4c1" (know [isUe, forUpdate, forMmtelOrIms] ++ on needsUpdateInT3346 [notifiesCongestion] ++ ends)
  ++ story 2800 "updAb0r5c0" (know [isUe, forUpdate, withFollowOnOrUplink] ++ lack [pagedNow, highPriority, emergencyHereOrComing, fallbackAsked, musimNeedsNewGuti, exceptionByReporting] ++ on needsUpdateInT3447 [] [startsUpdateWithFollowOn] ++ ends)
  ++ story 2900 "updAb0r6c0" (know [isUe, forUpdate, withFollowOnIdle] ++ lack [highPriority, cpOnlyPaged, exceptionByReporting, emergencyHereOrComing, fallbackAsked] ++ on needsUpdateInT3448 [] [startsUpdateFollowOnOnly] ++ ends)
  ++ story 3000 "updAb0r7c0" (know [isUe, forUpdate] ++ on needsUpdateInT3447 [performs staysInCell, performs cellReselection] ++ ends)

def updAbnormal0Subject : Subject where
  title := "The failures and abnormal cases of the registration for mobility and periodic registration update in the UE (24.501 5.5.1.3.6 to 5.5.1.3.7), part 1"
  members := [⟨emergencyUpdateFails.watch⟩, ⟨fallbackUpdateFails.watch⟩, ⟨mayLeaveUpdateForFallback.watch⟩, ⟨noUpdateInT3346.watch⟩, ⟨staysForUpdateBackOff.watch⟩, ⟨noFollowOnInT3447.watch⟩, ⟨noFollowOnInT3448.watch⟩, ⟨staysForGapTimers.watch⟩]
  scenario := updAbnormal0Scenario
  together := Or.inr (by decide +kernel)

def updAbnormal1Scenario : List Event :=
  story 1000 "updAb1r0c0" (know [isUe, forUpdate] ++ on needsUpdateInT3448 [performs staysInCell, performs cellReselection] ++ ends)
  ++ story 1100 "updAb1r1c0" (know [isUe, forUpdate, updateStillNeeded] ++ on backOffEndsForUpdate [startsUpdateAgain] ++ ends)
  ++ story 1200 "updAb1r2c0" (know [isUe, forUpdate] ++ on updateBarred [] [startsUpdateAgain, picksOtherCore] ++ ends)
  ++ story 1300 "updAb1r3c0" (know [isUe, forUpdate] ++ on updateBarred [performs staysInCell, performs cellReselection] ++ ends)
  ++ story 1400 "updAb1r4c0" (know [isUe, forUpdate] ++ lack [requestWasSent] ++ on updateBarredWidely [actsAsBarred] ++ ends)
  ++ story 1500 "updAb1r4c1" (know [isUe, forUpdate, requestWasSent] ++ on updateBarredWidely [actsAsLayerFailure] ++ ends)
  ++ story 1600 "updAb1r5c0" (know [isUe, forUpdate, updateStillNeeded] ++ on updateBarringEnds [startsUpdateAgain] ++ ends)
  ++ story 1700 "updAb1r6c0" (know [isUe, forUpdate] ++ on updateTimesOut [abortsUpdateProcedure, releasesNasHere] ++ ends)
  ++ story 1800 "updAb1r6c1" (know [isUe, forUpdate, updatesForEmergencyFallback] ++ on updateTimesOut [tellsFallbackFailed] ++ ends)
  ++ story 1900 "updAb1r7c0" (know [isUe, forUpdate, oddUpdateCause] ++ on updateGetsCause [takesUpdateRejectAsAbnormal] ++ ends)

def updAbnormal1Subject : Subject where
  title := "The failures and abnormal cases of the registration for mobility and periodic registration update in the UE (24.501 5.5.1.3.6 to 5.5.1.3.7), part 2"
  members := [⟨staysForCpBackOff.watch⟩, ⟨updatesAfterBackOff.watch⟩, ⟨noUpdateWhenBarred.watch⟩, ⟨staysWhenBarred.watch⟩, ⟨actsOnWideBarringInUpdate.watch⟩, ⟨updatesAfterBarring.watch⟩, ⟨abortsUpdateOnTimeout.watch⟩, ⟨treatsOddCauseInUpdate.watch⟩]
  scenario := updAbnormal1Scenario
  together := Or.inr (by decide +kernel)

def updAbnormal2Scenario : List Event :=
  story 1000 "updAb2r0c0" (know [isUe, forUpdate, causeIs 95] ++ on updateGetsCause [setsAttemptsToFive] ++ ends)
  ++ story 1100 "updAb2r0c1" (know [isUe, forUpdate, causeIs 96] ++ on updateGetsCause [setsAttemptsToFive] ++ ends)
  ++ story 1200 "updAb2r0c2" (know [isUe, forUpdate, causeIs 97] ++ on updateGetsCause [setsAttemptsToFive] ++ ends)
  ++ story 1300 "updAb2r0c3" (know [isUe, forUpdate, causeIs 99] ++ on updateGetsCause [setsAttemptsToFive] ++ ends)
  ++ story 1400 "updAb2r0c4" (know [isUe, forUpdate, causeIs 111] ++ on updateGetsCause [setsAttemptsToFive] ++ ends)
  ++ story 1500 "updAb2r1c0" (know [isUe, forUpdate, inHomeCountryOrSubscribed, retryConfigured] ++ lack [updatesForEmergencySession, updatesForEmergencyFallback, emergencySession] ++ on updateNoRrc [countsLayerFailure, abortsUpdateProcedure] ++ ends)
  ++ story 1600 "updAb2r1c1" (know [isUe, forUpdate, inHomeCountryOrSubscribed, retryConfigured, layerCountBelow] ++ lack [updatesForEmergencySession, updatesForEmergencyFallback, emergencySession] ++ on updateNoRrc [timesT3511ByMin] ++ ends)
  ++ story 1700 "updAb2r1c2" (know [isUe, forUpdate, inHomeCountryOrSubscribed, retryConfigured, layerCountReached] ++ lack [updatesForEmergencySession, updatesForEmergencyFallback, emergencySession] ++ on updateNoRrc [timesT3502ByMax, setsAttemptsToFive] ++ ends)
  ++ story 1800 "updAb2r2c0" (know [isUe, forUpdate] ++ on updateLosesLayer [abortsUpdateProcedure] ++ ends)
  ++ story 1900 "updAb2r3c0" (know [isUe, forUpdate] ++ on updateSuspended [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated] ++ ends)
  ++ story 2000 "updAb2r4c0" (know [isUe, forUpdate, runsT3510Still] ++ on updateFailed [stopsT3510Now] ++ ends)
  ++ story 2100 "updAb2r4c1" (know [isUe, forUpdate] ++ lack [updatesForEmergencySession, updatesForEmergencyFallback, attemptsWereFive, failedByD1] ++ on updateFailed [countsAttempt] ++ ends)
  ++ story 2200 "updAb2r5c0" (know [isUe, forUpdate, attemptsWereFive] ++ on updateFailed [] [countsAttempt] ++ ends)
  ++ story 2300 "updAb2r6c0" (know [isUe, forUpdate, attemptsBelowFive, servingTaiOutside] ++ on updateFailed [startsT3511Now, setsUpdateStatus notUpdated, enters attemptingUpdate] ++ ends)
  ++ story 2400 "updAb2r6c1" (know [isUe, forUpdate, attemptsBelowFive, statusOtherThanUpdated] ++ on updateFailed [startsT3511Now, setsUpdateStatus notUpdated, enters attemptingUpdate] ++ ends)
  ++ story 2500 "updAb2r6c2" (know [isUe, forUpdate, attemptsBelowFive, triggeredByCgnv] ++ on updateFailed [startsT3511Now, setsUpdateStatus notUpdated, enters attemptingUpdate] ++ ends)
  ++ story 2600 "updAb2r6c3" (know [isUe, forUpdate, attemptsBelowFive] ++ lack [servingTaiOutside, statusOtherThanUpdated, triggeredByCgnv, afterS1Change] ++ on updateFailed [keepsUpdatedNormal, startsT3511Now] ++ ends)
  ++ story 2700 "updAb2r6c4" (know [isUe, forUpdate, attemptsBelowFive, afterS1Change] ++ lack [servingTaiOutside, statusOtherThanUpdated, triggeredByCgnv] ++ on updateFailed [setsUpdateStatus notUpdated, enters attemptingUpdate, startsT3511Now] ++ ends)
  ++ story 2800 "updAb2r6c5" (know [isUe, forUpdate, attemptsBelowFive, over .gpp, singleRegistration] ++ on updateFailed [epsAsTauFailureBelowFive] ++ ends)
  ++ story 2900 "updAb2r7c0" (know [isUe, forUpdate, attemptsBelowFive, harmlessTriggerOnly, entersConnectedOrS1] ++ lack [servingTaiOutside, statusOtherThanUpdated, afterS1Change] ++ on updateFailed [stopsT3511Now] ++ ends)

def updAbnormal2Subject : Subject where
  title := "The failures and abnormal cases of the registration for mobility and periodic registration update in the UE (24.501 5.5.1.3.6 to 5.5.1.3.7), part 3"
  members := [⟨shouldStopUpdating.watch⟩, ⟨retriesUpdateAsConfigured.watch⟩, ⟨abortsUpdateOnLayerLoss.watch⟩, ⟨restartsOnSuspension.watch⟩, ⟨countsUpdateFailure.watch⟩, ⟨noCountBeyondFive.watch⟩, ⟨retriesUpdateLater.watch⟩, ⟨mayStopT3511.watch⟩]
  scenario := updAbnormal2Scenario
  together := Or.inr (by decide +kernel)

def updAbnormal3Scenario : List Event :=
  story 1000 "updAb3r0c0" (know [isUe, forUpdate, attemptsAtFive] ++ lack [t3502IsZero] ++ on updateFailed [startsT3502Now] ++ ends)
  ++ story 1100 "updAb3r0c1" (know [isUe, forUpdate, attemptsAtFive] ++ on updateFailed [setsUpdateStatus notUpdated, entersAttemptingUpdateMaySearch] ++ ends)
  ++ story 1200 "updAb3r0c2" (know [isUe, forUpdate, attemptsAtFive] ++ lack [samePlmnOnBoth] ++ on updateFailed [deletes equivalentPlmns, deletes equivalentSnpns] ++ ends)
  ++ story 1300 "updAb3r0c3" (know [isUe, forUpdate, attemptsAtFive, t3502IsZero] ++ on updateFailed [actsAsT3502Over] ++ ends)
  ++ story 1400 "updAb3r0c4" (know [isUe, forUpdate, attemptsAtFive, singleRegistration, overOrdinaryNgran] ++ on updateFailed [epsAsTauFailureAtFive] ++ ends)
  ++ story 1500 "updAb3r0c5" (know [isUe, forUpdate, attemptsAtFive, singleRegistration, overOrdinaryNgran] ++ lack [wentToPlmnSearch] ++ on updateFailed [triesEutran] ++ ends)
  ++ story 1600 "updAb3r0c6" (know [isUe, forUpdate, attemptsAtFive, singleRegistration, overSatelliteNgran] ++ on updateFailed [emmAsSatelliteTauFailure] ++ ends)
  ++ story 1700 "updAb3r1c0" (know [isUe, forUpdate, attemptsAtFive, singleRegistration, overOrdinaryNgran] ++ on updateFailed [disablesN1ForFailure] ++ ends)
  ++ story 1800 "updAb3r1c1" (know [isUe, forUpdate, attemptsAtFive, singleRegistration, overSatelliteNgran] ++ on updateFailed [triesOtherRadio, disablesSatelliteForFailure] ++ ends)
  ++ story 1900 "updAb3r2c0" (know [isUe, forUpdate] ++ on t3511OverUpdate [startsUpdateAgain] ++ ends)
  ++ story 2000 "updAb3r3c0" (know [isUe, forUpdate] ++ on taiChangesInUpdate [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated] ++ ends)
  ++ story 2100 "updAb3r4c0" (know [isUe, forUpdate] ++ lack [deregCauseListed] ++ on updateMeetsDeregistration [progressesDeregistrationHere] ++ ends)
  ++ story 2200 "updAb3r4c1" (know [isUe, forUpdate, deregCauseListed] ++ on updateMeetsDeregistration [progressesUpdateHere] ++ ends)
  ++ story 2300 "updAb3r5c0" (know [isUe, forUpdate] ++ on updateRequestNotSent [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated] ++ ends)
  ++ story 2400 "updAb3r6c0" (know [isUe, forUpdate] ++ lack [inTaiList] ++ on updateCompleteNotSent [abortsUpdateProcedure, restartsUpdateAtOnce, setsUpdateStatus notUpdated] ++ ends)
  ++ story 2500 "updAb3r7c0" (know [isUe, forUpdate, leavesBySwitchOff, deregSameAccess] ++ on updateMustLeave [deregistersWithSameIdentity] ++ ends)
  ++ story 2600 "updAb3r7c1" (know [isUe, forUpdate, leavesBySwitchOff] ++ lack [deregSameAccess] ++ on updateMustLeave [progressesBothHere] ++ ends)
  ++ story 2700 "updAb3r7c2" (know [isUe, forUpdate] ++ lack [leavesBySwitchOff] ++ on updateMustLeave [deregistersAfterUpdate] ++ ends)

def updAbnormal3Subject : Subject where
  title := "The failures and abnormal cases of the registration for mobility and periodic registration update in the UE (24.501 5.5.1.3.6 to 5.5.1.3.7), part 4"
  members := [⟨givesUpUpdateForNow.watch⟩, ⟨mayTurnAwayAfterUpdates.watch⟩, ⟨updatesAgainAfterT3511.watch⟩, ⟨restartsOnTaiChange.watch⟩, ⟨settlesDeregistrationCollision.watch⟩, ⟨restartsOnRequestLoss.watch⟩, ⟨restartsOnCompleteLoss.watch⟩, ⟨leavesDuringUpdate.watch⟩]
  scenario := updAbnormal3Scenario
  together := Or.inr (by decide +kernel)

def updAbnormal4Scenario : List Event :=
  story 1000 "updAb4r0c0" (know [isUe, forUpdate] ++ lack [updatesForEmergencySession] ++ on localizedEndsInUpdate [resets registrationCounter, stopsT3510Now, abortsUpdateProcedure, releasesNasHere, entersRegisteredLimitedOrSearch] ++ ends)
  ++ story 1100 "updAb4r1c0" (know [isUe, forUpdate] ++ on tsorCmEndsInUpdate [deregistersAfterUpdate] ++ ends)

def updAbnormal4Subject : Subject where
  title := "The failures and abnormal cases of the registration for mobility and periodic registration update in the UE (24.501 5.5.1.3.6 to 5.5.1.3.7), part 5"
  members := [⟨leavesLocalizedInUpdate.watch⟩, ⟨leavesAfterTsorCm.watch⟩]
  scenario := updAbnormal4Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
