import FiveG.Nas.State.StateRegistered
import FiveG.Nas.Story

/-! The subjects of: What the UE does in each substate of 5GMM-REGISTERED (24.501 5.2.3.2). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def stateRegistered0Scenario : List Event :=
  story 1000 "StateRegistered0r0c0" (know [isUe, updateConditionMet] ++ on inNormalReg [initiatesMobility] ++ ends)
  ++ story 1100 "StateRegistered0r0c1" (know [isUe, over3gpp, periodicConditionMet] ++ lack [overNon3gpp] ++ on inNormalReg [initiatesPeriodic] ++ ends)
  ++ story 1200 "StateRegistered0r0c2" (know [isUe, serviceConditionMet] ++ on inNormalReg [startsServiceRequest] ++ ends)
  ++ story 1300 "StateRegistered0r0c3" (know [isUe, pagedOver3gpp] ++ lack [musimIgnoresPaging] ++ on inNormalReg [respondsToPaging] ++ ends)
  ++ story 1400 "StateRegistered0r0c4" (know [isUe, eCallOnly, eCallTimerExpired] ++ on inNormalReg [performsECallInactivity] ++ ends)
  ++ story 1500 "StateRegistered0r0c5" (know [isUe, t3511Expired] ++ on inNormalReg [initiatesMobility] ++ ends)
  ++ story 1600 "StateRegistered0r0c6" (know [isUe, actsAsNetworkRelay] ++ on inNormalReg [relaysAuthentication] ++ ends)
  ++ story 1700 "StateRegistered0r1c0" (know [isUe, overNon3gpp] ++ on inNormalReg [] [initiatesPeriodic] ++ ends)
  ++ story 1800 "StateRegistered0r2c0" (know [isUe] ++ on inNonAllowedReg [behavesAs535] ++ ends)
  ++ story 1900 "StateRegistered0r2c1" (know [isUe, eCallOnly, eCallTimerExpired] ++ on inNonAllowedReg [performsECallInactivity] ++ ends)

def stateRegistered0Subject : Subject where
  title := "What the UE does in each substate of 5GMM-REGISTERED, part 1"
  members := [⟨normalServiceActs.watch⟩, ⟨normalServiceNoPeriodicNon.watch⟩, ⟨nonAllowedActs.watch⟩]
  scenario := stateRegistered0Scenario
  together := Or.inr (by decide +kernel)

def stateRegistered1Scenario : List Event :=
  story 1000 "StateRegistered1r0c0" (know [isUe, t3502Expired] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1100 "StateRegistered1r0c1" (know [isUe, t3511Expired] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1200 "StateRegistered1r0c2" (know [isUe, t3346Expired] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1300 "StateRegistered1r0c3" (know [isUe, offsetExpired] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1400 "StateRegistered1r0c4" (know [isUe, newNetwork, runs "T3346", plmnNotForbidden] ++ lack [equivalentToTimerNetwork, taForbidden] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1500 "StateRegistered1r0c5" (know [isUe, taiIsNew, plmnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1600 "StateRegistered1r0c6" (know [isUe, taiIsNew, snpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1700 "StateRegistered1r0c7" (know [isUe, taiIsNew, localSnpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1800 "StateRegistered1r0c8" (know [isUe, taiIsNew, onboardingSnpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 1900 "StateRegistered1r0c9" (know [isUe, pagedOver3gpp] ++ lack [musimIgnoresPaging] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2000 "StateRegistered1r0c10" (know [isUe, notified3gpp] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2100 "StateRegistered1r0c11" (know [isUe, statusNotUpdated] ++ lack [runs "T3511", runs "T3502", runs "T3346"] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2200 "StateRegistered1r0c12" (know [isUe, timingReconnects, timingChanged] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2300 "StateRegistered1r0c13" (know [isUe, eCallOnly, eCallTimerExpired] ++ on updatingEvent3gpp [performsECallInactivity] ++ ends)
  ++ story 2400 "StateRegistered1r1c0" (know [isUe, wantsEmergencySession] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2500 "StateRegistered1r1c1" (know [isUe, fallbackAsked] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2600 "StateRegistered1r1c2" (know [isUe, wantsSession, highPriorityPlmn] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2700 "StateRegistered1r1c3" (know [isUe, wantsSession, highPrioritySnpn] ++ lack [runs "T3447"] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 2800 "StateRegistered1r1c4" (know [isUe] ++ on updatingEvent3gpp [deregistersLocally, startsEmergencyRegistration] ++ ends)
  ++ story 2900 "StateRegistered1r1c5" (know [isUe, wantsImsService] ++ lack [runs "T3346", inListedNonAllowed, outsideListedAllowed] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 3000 "StateRegistered1r1c6" (know [isUe, nbN1, exceptionalData] ++ lack [t3346ForException] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)
  ++ story 3100 "StateRegistered1r1c7" (know [isUe, taiInList] ++ on updatingEvent3gpp [deregistersNormally] ++ ends)
  ++ story 3200 "StateRegistered1r1c8" (know [isUe] ++ on updatingEvent3gpp [deregistersForOff] ++ ends)
  ++ story 3300 "StateRegistered1r1c9" (know [isUe, fasterRecovery, enteredByFailureUpdate, runs "T3511", shortEvent, stopsLeft] ++ on updatingEvent3gpp [initiatesMobility, countsStop] ++ ends)
  ++ story 3400 "StateRegistered1r1c10" (know [isUe, fasterRecovery, enteredByFailureUpdate, runs "T3502", longEvent, registersLeft] ++ on updatingEvent3gpp [reenablesN1, initiatesMobility, countsRegistration] ++ ends)
  ++ story 3500 "StateRegistered1r2c0" (know [isUe] ++ on updatingEvent3gpp [] [sendsUserData] ++ ends)
  ++ story 3600 "StateRegistered1r2c1" (know [isUe] ++ lack [taiInList] ++ on updatingEvent3gpp [] [deregistersNormally] ++ ends)
  ++ story 3700 "StateRegistered1p0x1" (know [isUe, t3502Expired, wantsEmergencySession] ++ on updatingEvent3gpp [initiatesMobility] ++ ends)

def stateRegistered1Subject : Subject where
  title := "What the UE does in each substate of 5GMM-REGISTERED, part 2"
  members := [⟨updatingUpdates.watch⟩, ⟨updatingMay.watch⟩, ⟨updatingMayNot.watch⟩]
  scenario := stateRegistered1Scenario
  together := Or.inr (by decide +kernel)

def stateRegistered2Scenario : List Event :=
  story 1000 "StateRegistered2r0c0" (know [isUe, t3502Expired] ++ on updatingEventNon [initiatesMobility] ++ ends)
  ++ story 1100 "StateRegistered2r0c1" (know [isUe, t3511Expired] ++ on updatingEventNon [initiatesMobility] ++ ends)
  ++ story 1200 "StateRegistered2r0c2" (know [isUe, t3346Expired] ++ on updatingEventNon [initiatesMobility] ++ ends)
  ++ story 1300 "StateRegistered2r0c3" (know [isUe, statusNotUpdated] ++ lack [runs "T3511", runs "T3502", runs "T3346"] ++ on updatingEventNon [initiatesMobility] ++ ends)
  ++ story 1400 "StateRegistered2r1c0" (know [isUe, wantsEmergencySession] ++ on updatingEventNon [initiatesMobility] ++ ends)
  ++ story 1500 "StateRegistered2r1c1" (know [isUe, wantsSession, highPriorityPlmn] ++ on updatingEventNon [initiatesMobility] ++ ends)
  ++ story 1600 "StateRegistered2r1c2" (know [isUe, wantsImsService] ++ lack [runs "T3346"] ++ on updatingEventNon [initiatesMobility] ++ ends)
  ++ story 1700 "StateRegistered2r1c3" (know [isUe] ++ on updatingEventNon [deregistersLocally, startsEmergencyRegistration] ++ ends)
  ++ story 1800 "StateRegistered2r2c0" (know [isUe] ++ on updatingEventNon [] [sendsUserData] ++ ends)
  ++ story 1900 "StateRegistered2r2c1" (know [isUe] ++ lack [runs "T3346"] ++ on updatingEventNon [] [startsDeregSignalling] ++ ends)
  ++ story 2000 "StateRegistered2r3c0" (know [isUe] ++ on inLimitedReg [performsCellSelection] ++ ends)
  ++ story 2100 "StateRegistered2r3c1" (know [isUe, eCallOnly, eCallTimerExpired] ++ on inLimitedReg [performsECallInactivity] ++ ends)
  ++ story 2200 "StateRegistered2r4c0" (know [isUe] ++ on inLimitedReg [deregistersLocally, startsEmergencyRegistration] ++ ends)
  ++ story 2300 "StateRegistered2r5c0" (know [isUe] ++ on inSearchReg [selectsNetwork] ++ ends)
  ++ story 2400 "StateRegistered2r5c1" (know [isUe, newPlmnSelected] ++ on inSearchReg [resetsAttempts, initiatesMobility] ++ ends)
  ++ story 2500 "StateRegistered2r5c2" (know [isUe, newSnpnSelected, holderOrEquivalentSnpns, globallyUniqueSnpns] ++ on inSearchReg [resetsAttempts, initiatesMobility] ++ ends)
  ++ story 2600 "StateRegistered2r5c3" (know [isUe, newSnpnSelected] ++ lack [holderOrEquivalentSnpns] ++ on inSearchReg [startsInitialRegistration] ++ ends)
  ++ story 2700 "StateRegistered2r5c4" (know [isUe, newSnpnSelected] ++ lack [globallyUniqueSnpns] ++ on inSearchReg [startsInitialRegistration] ++ ends)
  ++ story 2800 "StateRegistered2r6c0" (know [isUe, newSnpnSelected] ++ lack [holderOrEquivalentSnpns] ++ on inSearchReg [deregistersLocally] ++ ends)
  ++ story 2900 "StateRegistered2r6c1" (know [isUe, newSnpnSelected] ++ lack [globallyUniqueSnpns] ++ on inSearchReg [deregistersLocally] ++ ends)
  ++ story 3000 "StateRegistered2r6c2" (know [isUe, newPlmnSelected, cellWithoutNormalService] ++ on inSearchReg [deregistersLocally, startsEmergencyRegistration] ++ ends)
  ++ story 3100 "StateRegistered2r7c0" (know [isUe] ++ on inNoCellReg [performsCellSelection] ++ ends)
  ++ story 3200 "StateRegistered2r7c1" (know [isUe, cellFound] ++ on inNoCellReg [choosesSubstateOfCell] ++ ends)
  ++ story 3300 "StateRegistered2p0x1" (know [isUe, t3502Expired, wantsEmergencySession] ++ on updatingEventNon [initiatesMobility] ++ ends)

def stateRegistered2Subject : Subject where
  title := "What the UE does in each substate of 5GMM-REGISTERED, part 3"
  members := [⟨updatingUpdatesNon.watch⟩, ⟨updatingMayNon.watch⟩, ⟨updatingMayNotNon.watch⟩, ⟨limitedRegActs.watch⟩, ⟨limitedRegMay.watch⟩, ⟨searchRegActs.watch⟩, ⟨searchRegMay.watch⟩, ⟨noCellRegActs.watch⟩]
  scenario := stateRegistered2Scenario
  together := Or.inr (by decide +kernel)

def stateRegistered3Scenario : List Event :=
  story 1000 "StateRegistered3r0c0" (know [isUe] ++ on inUpdateNeeded [performsCellSelection] ++ ends)
  ++ story 1100 "StateRegistered3r0c1" (know [isUe, barringOver] ++ on inUpdateNeeded [entersSubstateAfterBarring] ++ ends)
  ++ story 1200 "StateRegistered3r0c2" (know [isUe, barringOver, updateStillNeeded] ++ on inUpdateNeeded [initiatesMobility] ++ ends)
  ++ story 1300 "StateRegistered3r0c3" (know [isUe, barringOver, deregStillNeeded] ++ on inUpdateNeeded [startsDeregSignalling] ++ ends)
  ++ story 1400 "StateRegistered3r0c4" (know [isUe, eCallOnly, eCallTimerExpired] ++ on inUpdateNeeded [performsECallInactivity] ++ ends)
  ++ story 1500 "StateRegistered3r1c0" (know [isUe] ++ on inUpdateNeeded [] [sendsUserData] ++ ends)
  ++ story 1600 "StateRegistered3r1c1" (know [isUe] ++ lack [requestAnswersPaging, signalsEmergency, barringOver] ++ on inUpdateNeeded [] [sendsSignalling] ++ ends)

def stateRegistered3Subject : Subject where
  title := "What the UE does in each substate of 5GMM-REGISTERED, part 4"
  members := [⟨updateNeededActs.watch⟩, ⟨updateNeededNot.watch⟩]
  scenario := stateRegistered3Scenario
  together := Or.inr (by decide +kernel)

theorem normalServiceActs_or_normalServiceNoPeriodicNon : Apart normalServiceActs normalServiceNoPeriodicNon := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def updatingUpdates_with_updatingMay : Agree updatingUpdates updatingMay := ⟨{ facts := [(t3502Expired, true), (wantsEmergencySession, true)], deed := initiatesMobility, done := true }, by decide +kernel⟩
theorem updatingUpdates_or_updatingMayNot : Apart updatingUpdates updatingMayNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem updatingMay_or_updatingMayNot : Apart updatingMay updatingMayNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def updatingUpdatesNon_with_updatingMayNon : Agree updatingUpdatesNon updatingMayNon := ⟨{ facts := [(t3502Expired, true), (wantsEmergencySession, true)], deed := initiatesMobility, done := true }, by decide +kernel⟩
theorem updatingUpdatesNon_or_updatingMayNotNon : Apart updatingUpdatesNon updatingMayNotNon := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem updatingMayNon_or_updatingMayNotNon : Apart updatingMayNon updatingMayNotNon := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitedRegActs_or_limitedRegMay : Apart limitedRegActs limitedRegMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem searchRegActs_or_searchRegMay : Apart searchRegActs searchRegMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem updateNeededActs_or_updateNeededNot : Apart updateNeededActs updateNeededNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
