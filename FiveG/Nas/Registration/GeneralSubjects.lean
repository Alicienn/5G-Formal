import FiveG.Nas.Registration.General
import FiveG.Nas.Story

/-! The subjects of: what registration is, its counters, and when the initial registration starts (24.501 5.5.1.1, 5.5.1.2.1, 5.5.1.2.2) -/
namespace FiveG.Nas

def regGeneral0p0Scenario : List Event :=
  story 1000 "Gener0p0r0c0" (know [isNetwork] ++ on registrationWanted [] [networkStartsRegistration] ++ ends)
  ++ story 1100 "Gener0p0r1c0" (know [isUe, initiatedOver3gpp] ++ on needsBothAccesses [] [startsOverNon3gpp] ++ ends)
  ++ story 1200 "Gener0p0r1c1" (know [isUe, initiatedOverNon3gpp] ++ on needsBothAccesses [] [startsOver3gpp] ++ ends)
  ++ story 1300 "Gener0p0r2c0" (know [isUe] ++ on registeredOverNon3gppNow [keepsNon3gppState, keepsSecurityContext, keepsTheGuti, keepsNon3gppArea, keepsNon3gppUeTimer] ++ ends)
  ++ story 1400 "Gener0p0r3c0" (know [isNetwork] ++ on registeredOverNon3gppNow [keepsNon3gppState, keepsSecurityContext, keepsTheGuti, keepsNon3gppArea, keepsNon3gppAmfTimer] ++ ends)

def regGeneral0p0Subject : Subject where
  title := "Registration in general, and its counters, part 1"
  members := [⟨onlyUeInitiatesRegistration.watch⟩, ⟨oneRegistrationAtATime.watch⟩, ⟨ueKeepsNon3gppRegistration.watch⟩, ⟨amfKeepsNon3gppRegistration.watch⟩]
  scenario := regGeneral0p0Scenario
  together := Or.inr (by decide +kernel)

def regGeneral0p1Scenario : List Event :=
  story 1000 "Gener0p1r0c0" (know [isUe, justPoweredOn] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1100 "Gener0p1r0c1" (know [isUe, justGotUsim] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1200 "Gener0p1r0c2" (know [isUe, justRegistered] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1300 "Gener0p1r0c3" (know [isUe, justSelectedNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1400 "Gener0p1r0c4" (know [isUe, causeIs 11, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1500 "Gener0p1r0c5" (know [isUe, causeIs 12, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1600 "Gener0p1r0c6" (know [isUe, causeIs 13, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1700 "Gener0p1r0c7" (know [isUe, causeIs 15, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1800 "Gener0p1r0c8" (know [isUe, causeIs 27, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 1900 "Gener0p1r0c9" (know [isUe, causeIs 31, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2000 "Gener0p1r0c10" (know [isUe, causeIs 62, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2100 "Gener0p1r0c11" (know [isUe, causeIs 72, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2200 "Gener0p1r0c12" (know [isUe, causeIs 73, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2300 "Gener0p1r0c13" (know [isUe, causeIs 74, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2400 "Gener0p1r0c14" (know [isUe, causeIs 75, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2500 "Gener0p1r0c15" (know [isUe, causeIs 76, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2600 "Gener0p1r0c16" (know [isUe, causeIs 77, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2700 "Gener0p1r0c17" (know [isUe, causeIs 78, justRefusedRegistration] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2800 "Gener0p1r0c18" (know [isUe, causeIs 3, justRefusedRegistration, invalidCounterBelowMax] ++ lack [integrityProtected] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 2900 "Gener0p1r0c19" (know [isUe, causeIs 6, justRefusedRegistration, invalidCounterBelowMax] ++ lack [integrityProtected] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3000 "Gener0p1r0c20" (know [isUe, causeIs 7, justRefusedRegistration, invalidCounterBelowMax] ++ lack [integrityProtected] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3100 "Gener0p1r0c21" (know [isUe, causeIs 11, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3200 "Gener0p1r0c22" (know [isUe, causeIs 12, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3300 "Gener0p1r0c23" (know [isUe, causeIs 13, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3400 "Gener0p1r0c24" (know [isUe, causeIs 15, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3500 "Gener0p1r0c25" (know [isUe, causeIs 27, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3600 "Gener0p1r0c26" (know [isUe, causeIs 62, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3700 "Gener0p1r0c27" (know [isUe, causeIs 72, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3800 "Gener0p1r0c28" (know [isUe, causeIs 74, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 3900 "Gener0p1r0c29" (know [isUe, causeIs 75, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 4000 "Gener0p1r0c30" (know [isUe, causeIs 76, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 4100 "Gener0p1r0c31" (know [isUe, causeIs 77, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 4200 "Gener0p1r0c32" (know [isUe, causeIs 78, justDeregisteredByNetwork] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 4300 "Gener0p1r0c33" (know [isUe, attemptingSubstate, justChangedTai] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 4400 "Gener0p1r0c34" (know [isUe, attemptingSubstate, justExpiredT3502] ++ on attemptsMoment [resets registrationCounter] ++ ends)
  ++ story 4500 "Gener0p1r0c35" (know [isUe, attemptingSubstate, justStartedT3346] ++ on attemptsMoment [resets registrationCounter] ++ ends)

def regGeneral0p1Subject : Subject where
  title := "Registration in general, and its counters, part 2"
  members := [⟨resetsAttemptCounter.watch⟩]
  scenario := regGeneral0p1Scenario
  together := Or.inr (by decide +kernel)

def regGeneral0p2Scenario : List Event :=
  story 1000 "Gener0p2r0c0" (know [isUe, justDoneInS1, singleRegistration] ++ on attemptsMoment [resetsAttempts3gpp, resetsLowerFailures3gpp] ++ ends)
  ++ story 1100 "Gener0p2r1c0" (know [isUe, justPoweredOn] ++ on attemptsMoment [resetsLowerFailures] ++ ends)
  ++ story 1200 "Gener0p2r1c1" (know [isUe, justGotUsim] ++ on attemptsMoment [resetsLowerFailures] ++ ends)
  ++ story 1300 "Gener0p2r1c2" (know [isUe, justConnected] ++ on attemptsMoment [resetsLowerFailures] ++ ends)
  ++ story 1400 "Gener0p2r1c3" (know [isUe, justRegistered] ++ on attemptsMoment [resetsLowerFailures] ++ ends)
  ++ story 1500 "Gener0p2r1c4" (know [isUe, justExpiredT3502] ++ on attemptsMoment [resetsLowerFailures] ++ ends)
  ++ story 1600 "Gener0p2r1c5" (know [isUe, justSelectedCell] ++ on attemptsMoment [resetsLowerFailures] ++ ends)
  ++ story 1700 "Gener0p2r2c0" (know [isUe] ++ on counterReset [deletesStoredSuci] ++ ends)
  ++ story 1800 "Gener0p2r2c1" (know [isUe, runsT3519] ++ on counterReset [stopsT3519Now] ++ ends)
  ++ story 1900 "Gener0p2r3c0" (know [isUe, justStartedT3502] ++ on retryCountersMoment [resetsRetryCounters] ++ ends)
  ++ story 2000 "Gener0p2r3c1" (know [isUe, justResetAttempts] ++ on retryCountersMoment [resetsRetryCounters] ++ ends)
  ++ story 2100 "Gener0p2r4c0" (know [isUe] ++ on knowsEmergencySupport [tellsEmergencySupport] ++ ends)
  ++ story 2200 "Gener0p2r5c0" (know [isUe] ++ on decidesEmergencyRegistration [weighsEmergencySupport] ++ ends)

def regGeneral0p2Subject : Subject where
  title := "Registration in general, and its counters, part 3"
  members := [⟨resetsAfterS1Success.watch⟩, ⟨resetsLowerLayerCounter.watch⟩, ⟨resetForgetsSuci.watch⟩, ⟨resetsRetryCountersToo.watch⟩, ⟨lowerLayersTellEmergency.watch⟩, ⟨weighsEmergencyIndication.watch⟩]
  scenario := regGeneral0p2Scenario
  together := Or.inr (by decide +kernel)

def regGeneral1Scenario : List Event :=
  story 1000 "Gener1p0r0c0" (know [isUe, forInitial] ++ lack [onlyPeriodic, disasterUpdate] ++ on setsRegistrationType [typeInitial] ++ ends)
  ++ story 1100 "Gener1p0r0c1" (know [isUe, registersForEmergency] ++ lack [onlyPeriodic, disasterUpdate] ++ on setsRegistrationType [typeEmergencyReg] ++ ends)
  ++ story 1200 "Gener1p0r0c2" (know [isUe, registeringForOnboarding] ++ lack [onlyPeriodic, disasterUpdate] ++ on setsRegistrationType [typeOnboarding] ++ ends)
  ++ story 1300 "Gener1p0r0c3" (know [isUe, forDisasterRoaming] ++ lack [onlyPeriodic, disasterUpdate] ++ on setsRegistrationType [typeDisaster] ++ ends)
  ++ story 1400 "Gener1p0r1c0" (know [isNetwork] ++ on acceptsMusimEmergency [] [setsCapability "N1 NAS signalling connection release", setsCapability "paging indication for voice services", setsCapability "reject paging request", setsCapability "paging restriction"] ++ ends)
  ++ story 1500 "Gener1p0r2c0" (know [isUe, needs5gs] ++ on initialNeeded [startsInitial] ++ ends)
  ++ story 1600 "Gener1p0r2c1" (know [isUe, registersForEmergency] ++ on initialNeeded [startsInitial] ++ ends)
  ++ story 1700 "Gener1p0r2c2" (know [isUe, needsSmsOverNas] ++ on initialNeeded [startsInitial] ++ ends)
  ++ story 1800 "Gener1p0r2c3" (know [isUe, leftGeranOrUtran, attachedIn2g3g] ++ lack [succeededSince2g3g] ++ on initialNeeded [startsInitial] ++ ends)
  ++ story 1900 "Gener1p0r2c4" (know [isUe, registeringForOnboarding] ++ on initialNeeded [startsInitial] ++ ends)
  ++ story 2000 "Gener1p0r2c5" (know [isUe, forDisasterRoaming] ++ on initialNeeded [startsInitial] ++ ends)
  ++ story 2100 "Gener1p0r2c6" (know [isUe, leavesUnavailability] ++ on initialNeeded [startsInitial] ++ ends)
  ++ story 2200 "Gener1p0r3c0" (know [isUe, emergencyOnOtherAccess] ++ lack [handsOverEmergencySession] ++ on wantsEmergencyHere [] [startsEmergencyHere] ++ ends)
  ++ story 2300 "Gener1p0r3c1" (know [isUe, overNon3gppNow, emergencyPossible3gpp] ++ on wantsEmergencyHere [] [startsEmergencyHere] ++ ends)
  ++ story 2400 "Gener1p0r4c0" (know [isUe] ++ on sendsInitialRequest [startsT3510Now] ++ ends)
  ++ story 2500 "Gener1p0r4c1" (know [isUe, t3502RunsNow] ++ on sendsInitialRequest [stopsT3502Now] ++ ends)
  ++ story 2600 "Gener1p0r4c2" (know [isUe, t3511RunsNow] ++ on sendsInitialRequest [stopsT3511Now] ++ ends)

def regGeneral1Subject : Subject where
  title := "The start of the initial registration"
  members := [⟨registrationTypeByPurpose.watch⟩, ⟨noMusimFeaturesInEmergency.watch⟩, ⟨initiatesInitialWhenNeeded.watch⟩, ⟨noSecondEmergencyRegistration.watch⟩, ⟨initialRequestTimers.watch⟩]
  scenario := regGeneral1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
