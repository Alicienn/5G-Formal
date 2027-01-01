import FiveG.Nas.Registration.UpdateStart
import FiveG.Nas.Story

/-! The subjects of: when the registration for mobility and periodic registration update starts, its type, and the work of the network before the answer (24.501 5.5.1.3.1, 5.5.1.3.2, 5.5.1.3.3) -/
namespace FiveG.Nas

def updStart0Scenario : List Event :=
  story 1000 "updSt0r0c0" (know [isNetwork, forUpdate, onlyEmergencyPdu] ++ on considersCommonProcedures [skipsToSecurityControl] ++ ends)
  ++ story 1100 "updSt0r1c0" (know [isNetwork, forUpdate, movedWhileConnected, sharedTargetCell, gutiOfOtherPlmnGiven] ++ on considersCommonProcedures [] [authenticatesBeforeCompletion] ++ ends)
  ++ story 1200 "updSt0r1c1" (know [isNetwork, forUpdate, movedWhileConnected, sharedTargetCell, mappedGutiOfOtherPlmnAlone] ++ on considersCommonProcedures [] [authenticatesBeforeCompletion] ++ ends)

def updStart0Subject : Subject where
  title := "Start of the registration for mobility and periodic registration update, part 1"
  members := [⟨maySkipAuthenticationForSession.watch⟩, ⟨noAuthenticationInSharedCell.watch⟩]
  scenario := updStart0Scenario
  together := Or.inr (by decide +kernel)

def updStart1Scenario : List Event :=
  story 1000 "updSt1r0c0" (know [isUe, taiNotInList] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1100 "updSt1r0c1" (know [isUe, t3512ExpiredIdle] ++ lack [registeredForEmergency] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1200 "updSt1r0c2" (know [isUe, toldToRegister] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1300 "updSt1r0c3" (know [isUe, reachedInAttempting] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1400 "updSt1r0c4" (know [isUe, fromS1AfterAttachOrTau] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1500 "updSt1r0c5" (know [isUe, rrcFailureNoSignalling] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1600 "updSt1r0c6" (know [isUe, changedCapability] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1700 "updSt1r0c7" (know [isUe, usageSettingChanged] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1800 "updSt1r0c8" (know [isUe, changesSlices] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 1900 "updSt1r0c9" (know [isUe, changesDrx] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2000 "updSt1r0c10" (know [isUe, emergencyInAttempting] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2100 "updSt1r0c11" (know [isUe, smsNeedChanges] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2200 "updSt1r0c12" (know [isUe, sessionsReleasedLocally] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2300 "updSt1r0c13" (know [isUe, radioChangedIdle] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2400 "updSt1r0c14" (know [isUe, fallbackNoSignalling] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2500 "updSt1r0c15" (know [isUe, needsNewLadn] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2600 "updSt1r0c16" (know [isUe, micoOrTimersChange] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2700 "updSt1r0c17" (know [isUe, inactiveInEquivalentPlmn] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2800 "updSt1r0c18" (know [isUe, restrictedByCause28] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 2900 "updSt1r0c19" (know [isUe, edrxChange] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3000 "updSt1r0c20" (know [isUe, srvccDataChanged] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3100 "updSt1r0c21" (know [isUe, newSlicesInAttempting] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3200 "updSt1r0c22" (know [isUe, capabilityIdsDeleted] ++ lack [nbN1] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3300 "updSt1r0c23" (know [isUe, rejectedElsewhere] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3400 "updSt1r0c24" (know [isUe, cagSelectionMismatch] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3500 "updSt1r0c25" (know [isUe, assistanceChange] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3600 "updSt1r0c26" (know [isUe, changesDrxNb] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3700 "updSt1r0c27" (know [isUe, inactiveNewRatCell] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3800 "updSt1r0c28" (know [isUe, backAfterNotification] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 3900 "updSt1r0c29" (know [isUe, needsDisasterUpdate] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4000 "updSt1r0c30" (know [isUe, needsUasRegistration] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4100 "updSt1r0c31" (know [isUe, needsNewGuti] ++ lack [registeredForEmergency] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4200 "updSt1r0c32" (know [isUe, liftsPagingRestriction] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4300 "updSt1r0c33" (know [isUe, ciotPreferenceChanged] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4400 "updSt1r0c34" (know [isUe, pendingFindsCell] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4500 "updSt1r0c35" (know [isUe, disasterEmergencyRequest] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4600 "updSt1r0c36" (know [isUe, unavailabilityToGive, enoughTimeBeforeUnavailability] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4700 "updSt1r0c37" (know [isUe, endsUnavailability] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4800 "updSt1r0c38" (know [isUe, ranTimingInAttempting] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 4900 "updSt1r0c39" (know [isUe, pathSwitchNeeded] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 5000 "updSt1r0c40" (know [isUe, partialSliceMove] ++ on updateCaseMet [startsUpdate] ++ ends)
  ++ story 5100 "updSt1r0c41" (know [isUe, needsCipheringKeys] ++ on updateCaseMet [startsUpdate] ++ ends)

def updStart1Subject : Subject where
  title := "Start of the registration for mobility and periodic registration update, part 2"
  members := [⟨startsUpdateWhenNeeded.watch⟩]
  scenario := updStart1Scenario
  together := Or.inr (by decide +kernel)

def updStart2Scenario : List Event :=
  story 1000 "updSt2r0c0" (know [isUe] ++ on updateCaseMet [] [startsPeriodicOverNon3gpp] ++ ends)
  ++ story 1100 "updSt2r1c0" (know [isUe, unavailabilityToGive] ++ lack [enoughTimeBeforeUnavailability, taiNotInList, t3512ExpiredIdle, toldToRegister, reachedInAttempting, fromS1AfterAttachOrTau, rrcFailureNoSignalling, changedCapability, usageSettingChanged, changesSlices, changesDrx, emergencyInAttempting, smsNeedChanges, sessionsReleasedLocally, radioChangedIdle, fallbackNoSignalling, needsNewLadn, micoOrTimersChange, inactiveInEquivalentPlmn, restrictedByCause28, edrxChange, srvccDataChanged, newSlicesInAttempting, capabilityIdsDeleted, rejectedElsewhere, cagSelectionMismatch, assistanceChange, changesDrxNb, inactiveNewRatCell, backAfterNotification, needsDisasterUpdate, needsUasRegistration, needsNewGuti, liftsPagingRestriction, ciotPreferenceChanged, pendingFindsCell, disasterEmergencyRequest, endsUnavailability, ranTimingInAttempting, pathSwitchNeeded, partialSliceMove, needsCipheringKeys] ++ on updateCaseMet [] [startsUpdate] ++ ends)

def updStart2Subject : Subject where
  title := "Start of the registration for mobility and periodic registration update, part 3"
  members := [⟨periodicOnlyOver3gpp.watch⟩, ⟨shouldWaitForTime.watch⟩]
  scenario := updStart2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
