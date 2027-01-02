import FiveG.Nas.State.StateDeregistered
import FiveG.Nas.Story

/-! The subjects of: What the UE does in each substate of 5GMM-DEREGISTERED (24.501 5.2.2.3). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def stateDeregistered0Scenario : List Event :=
  story 1000 "StateDeregistered0r0c0" (know [isUe] ++ lack [runs "T3346"] ++ on inNormalDereg [startsInitialRegistration] ++ ends)
  ++ story 1100 "StateDeregistered0r0c1" (know [isUe, t3346Expired] ++ on inNormalDereg [startsInitialRegistration] ++ ends)
  ++ story 1200 "StateDeregistered0r1c0" (know [isUe, runs "T3346", wantsEmergencyRegistration] ++ on inNormalDereg [startsEmergencyRegistration] ++ ends)
  ++ story 1300 "StateDeregistered0r1c1" (know [isUe, runs "T3346", highPriorityPlmn] ++ on inNormalDereg [startsInitialRegistration] ++ ends)
  ++ story 1400 "StateDeregistered0r1c2" (know [isUe, runs "T3346", highPrioritySnpn] ++ on inNormalDereg [startsInitialRegistration] ++ ends)
  ++ story 1500 "StateDeregistered0r2c0" (know [isUe, runs "T3346"] ++ lack [t3346Expired, wantsEmergencyRegistration, highPriorityPlmn, highPrioritySnpn] ++ on inNormalDereg [] [startsInitialRegistration] ++ ends)
  ++ story 1600 "StateDeregistered0r3c0" (know [isUe, cellGivesNormal] ++ on inLimitedDereg [startsInitialRegistration] ++ ends)
  ++ story 1700 "StateDeregistered0r4c0" (know [isUe] ++ on inLimitedDereg [startsEmergencyRegistration] ++ ends)
  ++ story 1800 "StateDeregistered0p0x1" (know [isUe, t3346Expired, runs "T3346", highPriorityPlmn] ++ on inNormalDereg [startsInitialRegistration] ++ ends)

def stateDeregistered0Subject : Subject where
  title := "What the UE does in each substate of 5GMM-DEREGISTERED, part 1"
  members := [⟨normalRegisters.watch⟩, ⟨normalMayRegisterEarly.watch⟩, ⟨normalWaitsForTimer.watch⟩, ⟨limitedRegisters.watch⟩, ⟨limitedMayRegisterForEmergency.watch⟩]
  scenario := stateDeregistered0Scenario
  together := Or.inr (by decide +kernel)

def stateDeregistered1Scenario : List Event :=
  story 1000 "StateDeregistered1r0c0" (know [isUe, t3502Expired] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1100 "StateDeregistered1r0c1" (know [isUe, t3511Expired] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1200 "StateDeregistered1r0c2" (know [isUe, t3346Expired] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1300 "StateDeregistered1r0c3" (know [isUe, newNetwork, plmnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1400 "StateDeregistered1r0c4" (know [isUe, newNetwork, snpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1500 "StateDeregistered1r0c5" (know [isUe, newNetwork, localSnpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1600 "StateDeregistered1r0c6" (know [isUe, newNetwork, onboardingSnpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1700 "StateDeregistered1r0c7" (know [isUe, newNetwork, plmnNotForbidden] ++ lack [equivalentToTimerNetwork, taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1800 "StateDeregistered1r0c8" (know [isUe, newNetwork, snpnNotForbidden] ++ lack [equivalentToTimerNetwork, taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 1900 "StateDeregistered1r0c9" (know [isUe, newNetwork, localSnpnNotForbidden] ++ lack [equivalentToTimerNetwork, taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2000 "StateDeregistered1r0c10" (know [isUe, newNetwork, onboardingSnpnNotForbidden] ++ lack [equivalentToTimerNetwork, taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2100 "StateDeregistered1r0c11" (know [isUe, taiIsNew, plmnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2200 "StateDeregistered1r0c12" (know [isUe, taiIsNew, snpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2300 "StateDeregistered1r0c13" (know [isUe, taiIsNew, localSnpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2400 "StateDeregistered1r0c14" (know [isUe, taiIsNew, onboardingSnpnNotForbidden] ++ lack [runs "T3346", taForbidden] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2500 "StateDeregistered1r0c15" (know [isUe, statusNotUpdated] ++ lack [runs "T3511", runs "T3502", runs "T3346"] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2600 "StateDeregistered1r1c0" (know [isUe, wantsEmergencyRegistration] ++ on attemptingEvent3gpp [startsEmergencyRegistration] ++ ends)
  ++ story 2700 "StateDeregistered1r1c1" (know [isUe, highPriorityPlmn, runs "T3502"] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2800 "StateDeregistered1r1c2" (know [isUe, highPriorityPlmn, runs "T3346"] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 2900 "StateDeregistered1r1c3" (know [isUe, highPriorityPlmn, runs "T3447"] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 3000 "StateDeregistered1r1c4" (know [isUe, highPrioritySnpn, runs "T3502"] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 3100 "StateDeregistered1r1c5" (know [isUe, highPrioritySnpn, runs "T3346"] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 3200 "StateDeregistered1r1c6" (know [isUe, nbN1, exceptionalData] ++ lack [t3346ForException] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)
  ++ story 3300 "StateDeregistered1r1c7" (know [isUe, wantsEmergencySession] ++ on attemptingEvent3gpp [registersWithTypeInitial] ++ ends)
  ++ story 3400 "StateDeregistered1r1c8" (know [isUe, fasterRecovery, enteredByFailureInitial, runs "T3511", shortEvent, stopsLeft] ++ on attemptingEvent3gpp [startsInitialRegistration, countsStop] ++ ends)
  ++ story 3500 "StateDeregistered1r1c9" (know [isUe, fasterRecovery, enteredByFailureInitial, runs "T3502", longEvent, registersLeft] ++ on attemptingEvent3gpp [reenablesN1, startsInitialRegistration, countsRegistration] ++ ends)
  ++ story 3600 "StateDeregistered1p0x1" (know [isUe, t3502Expired, highPriorityPlmn, runs "T3502"] ++ on attemptingEvent3gpp [startsInitialRegistration] ++ ends)

def stateDeregistered1Subject : Subject where
  title := "What the UE does in each substate of 5GMM-DEREGISTERED, part 2"
  members := [⟨attemptingRegisters.watch⟩, ⟨attemptingMayRegister.watch⟩]
  scenario := stateDeregistered1Scenario
  together := Or.inr (by decide +kernel)

def stateDeregistered2Scenario : List Event :=
  story 1000 "StateDeregistered2r0c0" (know [isUe, t3502Expired] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1100 "StateDeregistered2r0c1" (know [isUe, t3511Expired] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1200 "StateDeregistered2r0c2" (know [isUe, t3346Expired] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1300 "StateDeregistered2r0c3" (know [isUe, newNetwork] ++ lack [runs "T3346"] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1400 "StateDeregistered2r0c4" (know [isUe, newNetwork] ++ lack [equivalentToTimerNetwork] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1500 "StateDeregistered2r0c5" (know [isUe, statusNotUpdated] ++ lack [runs "T3511", runs "T3502", runs "T3346"] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1600 "StateDeregistered2r1c0" (know [isUe, wantsEmergencyRegistration] ++ on attemptingEventNon [startsEmergencyRegistration] ++ ends)
  ++ story 1700 "StateDeregistered2r1c1" (know [isUe, highPriorityPlmn, runs "T3502"] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1800 "StateDeregistered2r1c2" (know [isUe, highPriorityPlmn, runs "T3346"] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)
  ++ story 1900 "StateDeregistered2r1c3" (know [isUe, wantsEmergencySession] ++ on attemptingEventNon [registersWithTypeInitial] ++ ends)
  ++ story 2000 "StateDeregistered2r2c0" (know [isUe] ++ on inSearchDereg [selectsNetwork] ++ ends)
  ++ story 2100 "StateDeregistered2r2c1" (know [isUe, networkSelected] ++ on inSearchDereg [resetsAttempts, startsInitialRegistration] ++ ends)
  ++ story 2200 "StateDeregistered2r3c0" (know [isUe, newPlmnSelected, cellWithoutNormalService] ++ on inSearchDereg [startsEmergencyRegistration] ++ ends)
  ++ story 2300 "StateDeregistered2r4c0" (know [isUe] ++ on inNoSupi [startsEmergencyRegistration] ++ ends)
  ++ story 2400 "StateDeregistered2r5c0" (know [isUe] ++ on inNoCellDereg [performsCellSelection] ++ ends)
  ++ story 2500 "StateDeregistered2r5c1" (know [isUe, cellFound] ++ on inNoCellDereg [choosesSubstateOfCell] ++ ends)
  ++ story 2600 "StateDeregistered2r6c0" (know [isUe, registrationStillNeeded, accessAllowed] ++ on inRegistrationNeeded [startsInitialRegistration] ++ ends)
  ++ story 2700 "StateDeregistered2r7c0" (know [isUe] ++ on inRegistrationNeeded [startsEmergencyRegistration] ++ ends)
  ++ story 2800 "StateDeregistered2p0x1" (know [isUe, t3502Expired, highPriorityPlmn, runs "T3502"] ++ on attemptingEventNon [startsInitialRegistration] ++ ends)

def stateDeregistered2Subject : Subject where
  title := "What the UE does in each substate of 5GMM-DEREGISTERED, part 3"
  members := [⟨attemptingRegistersNon.watch⟩, ⟨attemptingMayRegisterNon.watch⟩, ⟨searchRegisters.watch⟩, ⟨searchMayRegisterForEmergency.watch⟩, ⟨noSupiMayRegisterForEmergency.watch⟩, ⟨noCellSelectsCell.watch⟩, ⟨registrationNeededRegisters.watch⟩, ⟨registrationNeededMayRegisterForEmergency.watch⟩]
  scenario := stateDeregistered2Scenario
  together := Or.inr (by decide +kernel)

def normalRegisters_with_normalMayRegisterEarly : Agree normalRegisters normalMayRegisterEarly := ⟨{ facts := [(t3346Expired, true), (runs "T3346", true), (highPriorityPlmn, true)], deed := startsInitialRegistration, done := true }, by decide +kernel⟩
theorem normalRegisters_or_normalWaitsForTimer : Apart normalRegisters normalWaitsForTimer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem normalMayRegisterEarly_or_normalWaitsForTimer : Apart normalMayRegisterEarly normalWaitsForTimer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitedRegisters_or_limitedMayRegisterForEmergency : Apart limitedRegisters limitedMayRegisterForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def attemptingRegisters_with_attemptingMayRegister : Agree attemptingRegisters attemptingMayRegister := ⟨{ facts := [(t3502Expired, true), (highPriorityPlmn, true), (runs "T3502", true)], deed := startsInitialRegistration, done := true }, by decide +kernel⟩
def attemptingRegistersNon_with_attemptingMayRegisterNon : Agree attemptingRegistersNon attemptingMayRegisterNon := ⟨{ facts := [(t3502Expired, true), (highPriorityPlmn, true), (runs "T3502", true)], deed := startsInitialRegistration, done := true }, by decide +kernel⟩
theorem searchRegisters_or_searchMayRegisterForEmergency : Apart searchRegisters searchMayRegisterForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem registrationNeededRegisters_or_registrationNeededMayRegisterForEmergency : Apart registrationNeededRegisters registrationNeededMayRegisterForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
