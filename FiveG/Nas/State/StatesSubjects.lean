import FiveG.Nas.State.States
import FiveG.Nas.Story

/-! The subjects of: The states of 5GMM in the UE and in the network, their substates, and what the UE does in each (24.501 5.1.3, 5.2). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def states0Scenario : List Event :=
  story 1000 "States0r0c0" (know [isUe] ++ on inNullState [] [performsNoFunction] ++ ends)
  ++ story 1100 "States0r1c0" (know [isUe] ++ on wantsContext [startsInitialRegistration] ++ ends)
  ++ story 1200 "States0r2c0" (know [isUe] ++ on registeredMay [initiatesMobility, startsServiceRequest] ++ ends)
  ++ story 1300 "States0r3c0" (know [isUe] ++ on periodicDueOverNon3gpp [] [initiatesPeriodic] ++ ends)
  ++ story 1400 "States0r4c0" (know [isUe] ++ on initialRegistrationDone [enters registeredState, actsPerSubstate] ++ ends)
  ++ story 1500 "States0r5c0" (know [isUe, over3gpp, eCallOnly, eCallTimersDone, plmnSelected] ++ lack [overNon3gpp, needsECall, needsTestCall] ++ on choosesECallInactive [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 1600 "States0r6c0" (know [isUe, overNon3gpp] ++ on choosesECallInactive [] [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 1700 "States0r6c1" (know [isUe] ++ lack [eCallOnly] ++ on choosesECallInactive [] [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 1800 "States0r6c2" (know [isUe] ++ lack [eCallTimersDone] ++ on choosesECallInactive [] [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 1900 "States0r6c3" (know [isUe] ++ lack [plmnSelected] ++ on choosesECallInactive [] [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 2000 "States0r6c4" (know [isUe, needsECall] ++ on choosesECallInactive [] [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 2100 "States0r6c5" (know [isUe, needsTestCall] ++ on choosesECallInactive [] [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 2200 "States0r7c0" (know [isUe] ++ lack [needsECall, needsTestCall] ++ on signalsInECallInactive [] [signalsToNetwork] ++ ends)
  ++ story 2300 "States0r7c1" (know [isUe] ++ on signalsInECallInactive [] [answersToPaging] ++ ends)
  ++ story 2400 "States0r8c0" (know [isUe, needsECall] ++ on signalsInECallInactive [originatesECall] ++ ends)
  ++ story 2500 "States0r8c1" (know [isUe, needsTestCall] ++ on signalsInECallInactive [originatesTestCall] ++ ends)

def states0Subject : Subject where
  title := "The states of 5GMM in the UE and in the network, their substates, and what the UE does in each, part 1"
  members := [⟨nullStateDoesNothing.watch⟩, ⟨contextComesByInitialRegistration.watch⟩, ⟨registeredMayUpdate.watch⟩, ⟨noPeriodicOverNon3gpp.watch⟩, ⟨registeredAfterInitial.watch⟩, ⟨eCallInactiveChosen.watch⟩, ⟨eCallInactiveNotOtherwise.watch⟩, ⟨eCallInactiveSilent.watch⟩, ⟨eCallInactiveCalls.watch⟩]
  scenario := states0Scenario
  together := Or.inr (by decide +kernel)

def states1Scenario : List Event :=
  story 1000 "States1r0c0" (know [isUe, usimTaken] ++ on leavesECallInactive [enters noSupi] ++ ends)
  ++ story 1100 "States1r0c1" (know [isUe, coverageLost] ++ on leavesECallInactive [enters plmnSearch] ++ ends)
  ++ story 1200 "States1r0c2" (know [isUe, deactivatedByUser] ++ on leavesECallInactive [enters nullState] ++ ends)
  ++ story 1300 "States1r0c3" (know [isUe, askedForECall] ++ on leavesECallInactive [enters attemptingRegistration, establishesCallSoon] ++ ends)
  ++ story 1400 "States1r0c4" (know [isUe, askedForTestCall] ++ on leavesECallInactive [enters attemptingRegistration, establishesTestCall] ++ ends)
  ++ story 1500 "States1r1c0" (know [isUe] ++ lack [usimTaken, coverageLost, deactivatedByUser, askedForECall, askedForTestCall] ++ on leavesECallInactive [] [leavesECall] ++ ends)
  ++ story 1600 "States1r2c0" (know [isUe, noAnswerToUpdate] ++ on updateFails [enters attemptingUpdate] ++ ends)
  ++ story 1700 "States1r2c1" (know [isUe, updateAbnormal] ++ on updateFails [enters attemptingUpdate] ++ ends)
  ++ story 1800 "States1r3c0" (know [isUe] ++ on signalsInAttemptingUpdate [] [startsServiceRequest, initiatesOther5gmm, exchangesData] ++ ends)
  ++ story 1900 "States1r4c0" (know [isUe] ++ lack [micoActive] ++ on actsWithoutCell [] [initiatesMobility, startsServiceRequest, initiatesDeregistration, initiatesOther5gmm] ++ ends)
  ++ story 2000 "States1r4c1" (know [isUe, micoActive] ++ lack [hasToSend] ++ on actsWithoutCell [] [initiatesMobility, startsServiceRequest, initiatesDeregistration, initiatesOther5gmm] ++ ends)
  ++ story 2100 "States1r5c0" (know [isUe, micoActive, hasToSend] ++ on actsWithoutCell [deactivatesMico] ++ ends)
  ++ story 2200 "States1r6c0" (know [isUe, over3gpp, accessBarredByUac] ++ on updateHindered [enters updateNeeded] ++ ends)
  ++ story 2300 "States1r6c1" (know [isUe, connectionRejected] ++ on updateHindered [enters updateNeeded] ++ ends)
  ++ story 2400 "States1r6c2" (know [isUe, resumptionFailed] ++ on updateHindered [enters updateNeeded] ++ ends)
  ++ story 2500 "States1r7c0" (know [isUe] ++ lack [answeringPaging] ++ on signalsInUpdateNeeded [] [startsServiceRequest] ++ ends)
  ++ story 2600 "States1r7c1" (know [isUe] ++ on signalsInUpdateNeeded [] [initiatesOther5gmm] ++ ends)
  ++ story 2700 "States1r8c0" (know [isNetwork] ++ on requestInNetworkDeregistered [answersInitialRegistration, answersDeregistration] ++ ends)

def states1Subject : Subject where
  title := "The states of 5GMM in the UE and in the network, their substates, and what the UE does in each, part 2"
  members := [⟨eCallInactiveLeft.watch⟩, ⟨eCallInactiveLeftOnlyThen.watch⟩, ⟨attemptingUpdateChosen.watch⟩, ⟨attemptingUpdateOnly.watch⟩, ⟨noCellNoProcedure.watch⟩, ⟨noCellLeavesMico.watch⟩, ⟨updateNeededEntered.watch⟩, ⟨updateNeededOnly.watch⟩, ⟨networkMayAnswer.watch⟩]
  scenario := states1Scenario
  together := Or.inr (by decide +kernel)

def states2Scenario : List Event :=
  story 1000 "States2r0c0" (know [isUe, deregistrationPerformed] ++ on entersDeregisteredCase [enters deregistered, actsPerSubstate] ++ ends)
  ++ story 1100 "States2r0c1" (know [isUe, rejectedRegistration] ++ on entersDeregisteredCase [enters deregistered, actsPerSubstate] ++ ends)
  ++ story 1200 "States2r0c2" (know [isUe, serviceRejected] ++ on entersDeregisteredCase [enters deregistered, actsPerSubstate] ++ ends)
  ++ story 1300 "States2r0c3" (know [isUe, justSwitchedOn] ++ on entersDeregisteredCase [enters deregistered, actsPerSubstate] ++ ends)
  ++ story 1400 "States2r0c4" (know [isUe, emergencyIdlePeriodicExpired] ++ on entersDeregisteredCase [enters deregistered, actsPerSubstate] ++ ends)
  ++ story 1500 "States2r1c0" (know [isUe, usimValid] ++ on poweredOn [enters plmnSearch] ++ ends)
  ++ story 1600 "States2r1c1" (know [isUe, subscriberEntryValid] ++ on poweredOn [enters plmnSearch] ++ ends)
  ++ story 1700 "States2r1c2" (know [isUe, eCallOnly] ++ on poweredOn [considersECallTimersExpired] ++ ends)
  ++ story 1800 "States2r2c0" (know [isUe, noCellSelectable] ++ on choosesAfterPowerOn [enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE"] ++ ends)
  ++ story 1900 "States2r2c1" (know [isUe, usimMissing] ++ lack [snpnMode] ++ on choosesAfterPowerOn [enters noSupi] ++ ends)
  ++ story 2000 "States2r2c2" (know [isUe, snpnMode, entryWithoutIdentifier, usimMissing] ++ on choosesAfterPowerOn [enters noSupi] ++ ends)
  ++ story 2100 "States2r2c3" (know [isUe, snpnMode, noValidEntry] ++ on choosesAfterPowerOn [enters noSupi] ++ ends)
  ++ story 2200 "States2r2c4" (know [isUe, suitableCellFound, plmnNotForbidden] ++ lack [taForbidden, eCallOnly] ++ on choosesAfterPowerOn [enters normalService] ++ ends)
  ++ story 2300 "States2r2c5" (know [isUe, suitableCellFound, snpnNotForbidden] ++ lack [taForbidden, eCallOnly] ++ on choosesAfterPowerOn [enters normalService] ++ ends)
  ++ story 2400 "States2r2c6" (know [isUe, suitableCellFound, localSnpnNotForbidden] ++ lack [taForbidden, eCallOnly] ++ on choosesAfterPowerOn [enters normalService] ++ ends)
  ++ story 2500 "States2r2c7" (know [isUe, suitableCellFound, onboardingSnpnNotForbidden] ++ lack [taForbidden, eCallOnly] ++ on choosesAfterPowerOn [enters normalService] ++ ends)
  ++ story 2600 "States2r2c8" (know [isUe, cellWithoutNormalService] ++ lack [eCallOnly] ++ on choosesAfterPowerOn [enters limitedService] ++ ends)
  ++ story 2700 "States2r2c9" (know [isUe, manualSelection, selectedNetworkWithoutCell] ++ on choosesAfterPowerOn [enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE"] ++ ends)
  ++ story 2800 "States2r2c10" (know [isUe, eCallOnly] ++ lack [noCellSelectable, usimMissing, selectedNetworkWithoutCell] ++ on choosesAfterPowerOn [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)

def states2Subject : Subject where
  title := "The states of 5GMM in the UE and in the network, their substates, and what the UE does in each, part 3"
  members := [⟨deregisteredEntered.watch⟩, ⟨searchAtPowerOn.watch⟩, ⟨substateAfterPowerOn.watch⟩]
  scenario := states2Scenario
  together := Or.inr (by decide +kernel)

def states3Scenario : List Event :=
  story 1000 "States3r0c0" (know [isUe] ++ on choosesWhenBack [selectsCell] ++ ends)
  ++ story 1100 "States3r0c1" (know [isUe, noCellFound] ++ on choosesWhenBack [enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE"] ++ ends)
  ++ story 1200 "States3r0c2" (know [isUe, usimMissing] ++ on choosesWhenBack [enters noSupi] ++ ends)
  ++ story 1300 "States3r0c3" (know [isUe, suitableCellFound, noForbiddenPlace] ++ lack [mustRegisterInitially, needsReselection, eCallOnly] ++ on choosesWhenBack [enters normalService] ++ ends)
  ++ story 1400 "States3r0c4" (know [isUe, mustRegisterInitially] ++ lack [needsReselection, usimMissing] ++ on choosesWhenBack [enters attemptingRegistration] ++ ends)
  ++ story 1500 "States3r0c5" (know [isUe, needsReselection] ++ lack [usimMissing, noCellFound] ++ on choosesWhenBack [enters plmnSearch] ++ ends)
  ++ story 1600 "States3r0c6" (know [isUe, cellWithoutNormalService] ++ lack [eCallOnly, needsReselection] ++ on choosesWhenBack [enters limitedService] ++ ends)
  ++ story 1700 "States3r0c7" (know [isUe, eCallOnly, eCallTimersDone] ++ lack [needsReselection, noCellFound, usimMissing, mustRegisterInitially] ++ on choosesWhenBack [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)

def states3Subject : Subject where
  title := "The states of 5GMM in the UE and in the network, their substates, and what the UE does in each, part 4"
  members := [⟨substateWhenBack.watch⟩]
  scenario := states3Scenario
  together := Or.inr (by decide +kernel)

theorem eCallInactiveChosen_or_eCallInactiveNotOtherwise : Apart eCallInactiveChosen eCallInactiveNotOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem eCallInactiveSilent_or_eCallInactiveCalls : Apart eCallInactiveSilent eCallInactiveCalls := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem eCallInactiveLeft_or_eCallInactiveLeftOnlyThen : Apart eCallInactiveLeft eCallInactiveLeftOnlyThen := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCellNoProcedure_or_noCellLeavesMico : Apart noCellNoProcedure noCellLeavesMico := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
