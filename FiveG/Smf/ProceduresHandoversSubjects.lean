import FiveG.Smf.ProceduresHandovers

/-! The subjects of the rules of `FiveG/Smf/ProceduresHandovers.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresHandoversSubject1 : Subject where
  title := "5G SMF procedures: the requests of these procedures"
  members := [⟨handoverUpdatesGoToTheirContext.watch⟩, ⟨handoverUpdatesHaveTheirCode.watch⟩, ⟨handoverUpdateFailureHasAListedCode.watch⟩, ⟨handoverUpdateFailureIsExplained.watch⟩]
  scenario := courseOfAmfMessage 1 handoverUpdatesGoToTheirContext.respected ++
    courseOfAmfMessage 2 handoverUpdatesHaveTheirCode.respected ++
    courseOfAmfMessage 3 handoverUpdateFailureHasAListedCode.respected ++
    courseOfAmfMessage 4 handoverUpdateFailureIsExplained.respected
  together := Or.inr (by decide +kernel)

def proceduresHandoversSubject2 : Subject where
  title := "5G SMF procedures: the state of the handover"
  members := [⟨handoverStateTellsWhereItIs.watch⟩, ⟨handoverStateIsNotFalse.watch⟩]
  scenario := courseOfAmfDeed 1 handoverStateTellsWhereItIs.respected ++
    courseOfAmfDeed 2 handoverStateIsNotFalse.respected
  together := Or.inr (by decide +kernel)

def proceduresHandoversSubject3 : Subject where
  title := "5G SMF procedures: preparation of a handover (1)"
  members := [⟨preparationIsAskedFor.watch⟩, ⟨preparationNamesTheTargetAmf.watch⟩, ⟨preparationAsksTheTarget.watch⟩, ⟨preparationIsKeptInTheContext.watch⟩,
    ⟨targetAmfDoesNotServeYet.watch⟩, ⟨failedPreparationEnds.watch⟩, ⟨failedPreparationTellsTheSource.watch⟩, ⟨targetWithoutResourcesIsNamed.watch⟩,
    ⟨refusedPreparationIsNoHandover.watch⟩, ⟨targetAnswerIsPassedOn.watch⟩]
  scenario := courseOfAmfMessage 1 preparationIsAskedFor.respected ++
    courseOfAmfDeed 2 preparationNamesTheTargetAmf.respected ++
    courseOfAmfMessage 3 preparationAsksTheTarget.respected ++
    courseOfAmfDeed 4 preparationIsKeptInTheContext.respected ++
    courseOfAmfDeed 5 targetAmfDoesNotServeYet.respected ++
    courseOfAmfDeed 6 failedPreparationEnds.respected ++
    courseOfAmfMessage 7 failedPreparationTellsTheSource.respected ++
    courseOfAmfMessage 8 targetWithoutResourcesIsNamed.respected ++
    courseOfAmfDeed 9 refusedPreparationIsNoHandover.respected ++
    courseOfAmfMessage 10 targetAnswerIsPassedOn.respected
  together := Or.inr (by decide +kernel)

def proceduresHandoversSubject4 : Subject where
  title := "5G SMF procedures: preparation of a handover (2)"
  members := [⟨preparationIsCarriedThrough.watch⟩, ⟨preparedHandoverIsAnswered.watch⟩, ⟨preparedMoveFromEpsHasNoCommand.watch⟩, ⟨preparedForwardingHasItsTunnels.watch⟩,
    ⟨moveFromEpsFollowsTheN2Handover.watch⟩]
  scenario := courseOfAmfDeed 1 preparationIsCarriedThrough.respected ++
    courseOfAmfMessage 2 preparedHandoverIsAnswered.respected ++
    courseOfAmfMessage 3 preparedMoveFromEpsHasNoCommand.respected ++
    courseOfAmfDeed 4 preparedForwardingHasItsTunnels.respected ++
    courseOfAmfDeed 5 moveFromEpsFollowsTheN2Handover.respected
  together := Or.inr (by decide +kernel)

def proceduresHandoversSubject5 : Subject where
  title := "5G SMF procedures: execution of a handover"
  members := [⟨executionIsAskedFor.watch⟩, ⟨executionIsForTheSessionsThatMadeIt.watch⟩, ⟨executionIsNotForTheOthers.watch⟩, ⟨executionIsAnswered.watch⟩,
    ⟨executionIsCarriedOut.watch⟩, ⟨handoverOutOfTheLadn.watch⟩, ⟨lateSessionIsReported.watch⟩, ⟨lateSessionsAreAllReported.watch⟩,
    ⟨lateSessionIsDeactivated.watch⟩, ⟨lateSessionLeavesAChoice.watch⟩, ⟨lateSessionFromEpsIsForgotten.watch⟩]
  scenario := courseOfAmfMessage 1 executionIsAskedFor.respected ++
    courseOfAmfDeed 2 executionIsForTheSessionsThatMadeIt.respected ++
    courseOfAmfDeed 3 executionIsNotForTheOthers.respected ++
    courseOfAmfMessage 4 executionIsAnswered.respected ++
    courseOfAmfDeed 5 executionIsCarriedOut.respected ++
    courseOfAmfDeed 6 handoverOutOfTheLadn.respected ++
    courseOfAmfMessage 7 lateSessionIsReported.respected ++
    courseOfAmfDeed 8 lateSessionsAreAllReported.respected ++
    courseOfAmfDeed 9 lateSessionIsDeactivated.respected ++
    courseOfAmfDeed 10 lateSessionLeavesAChoice.respected ++
    courseOfAmfDeed 11 lateSessionFromEpsIsForgotten.respected
  together := Or.inr (by decide +kernel)

def proceduresHandoversSubject6 : Subject where
  title := "5G SMF procedures: cancellation of a handover"
  members := [⟨cancellationIsAskedFor.watch⟩, ⟨cancellationIsAnswered.watch⟩, ⟨cancellationIsCarriedOut.watch⟩]
  scenario := courseOfAmfMessage 1 cancellationIsAskedFor.respected ++
    courseOfAmfMessage 2 cancellationIsAnswered.respected ++
    courseOfAmfDeed 3 cancellationIsCarriedOut.respected
  together := Or.inr (by decide +kernel)

def proceduresHandoversSubject7 : Subject where
  title := "5G SMF procedures: change of the access or of the AMF, and move of QoS flows"
  members := [⟨accessHandoverIsSupported.watch⟩, ⟨targetAmfMayBeInEitherNetwork.watch⟩, ⟨accessHandoverGivesTheTarget.watch⟩, ⟨accessHandoverKeepsTheVsmf.watch⟩,
    ⟨anchorMayControlTheAdmission.watch⟩, ⟨newAmfIntroducesItself.watch⟩, ⟨newAmfTellsTheSmf.watch⟩, ⟨newAmfMayAskForMore.watch⟩,
    ⟨newAmfIsAnswered.watch⟩, ⟨movedFlowsAreNegotiated.watch⟩, ⟨movedFlowsAreListed.watch⟩]
  scenario := courseOfAmfDeed 1 accessHandoverIsSupported.respected ++
    courseOfAmfDeed 2 targetAmfMayBeInEitherNetwork.respected ++
    courseOfAmfMessage 3 accessHandoverGivesTheTarget.respected ++
    courseOfAmfDeed 4 accessHandoverKeepsTheVsmf.respected ++
    courseOfAmfDeed 5 anchorMayControlTheAdmission.respected ++
    courseOfAmfMessage 6 newAmfIntroducesItself.respected ++
    courseOfAmfDeed 7 newAmfTellsTheSmf.respected ++
    courseOfAmfMessage 8 newAmfMayAskForMore.respected ++
    courseOfAmfMessage 9 newAmfIsAnswered.respected ++
    courseOfAmfMessage 10 movedFlowsAreNegotiated.respected ++
    courseOfAmfDeed 11 movedFlowsAreListed.respected
  together := Or.inr (by decide +kernel)

def proceduresHandoversSubject8 : Subject where
  title := "5G SMF procedures: handover to EPS"
  members := [⟨forwardingToEpsIsManaged.watch⟩, ⟨forwardingToEpsShouldBePossible.watch⟩, ⟨forwardingToEpsIsAskedFor.watch⟩, ⟨forwardingToEpsPassesTheEndpoints.watch⟩,
    ⟨forwardingToEpsIsAnswered.watch⟩, ⟨forwardingToEpsHasItsTunnels.watch⟩, ⟨forwardingWithoutEndpointIsRefused.watch⟩, ⟨handoverGoesOnWithoutForwarding.watch⟩,
    ⟨endOfTheMoveToEpsIsTold.watch⟩, ⟨failedMoveToEpsIsSilentOnForwarding.watch⟩, ⟨endOfTheMoveToEpsIsCarriedOut.watch⟩]
  scenario := courseOfAmfDeed 1 forwardingToEpsIsManaged.respected ++
    courseOfAmfDeed 2 forwardingToEpsShouldBePossible.respected ++
    courseOfAmfMessage 3 forwardingToEpsIsAskedFor.respected ++
    courseOfAmfDeed 4 forwardingToEpsPassesTheEndpoints.respected ++
    courseOfAmfMessage 5 forwardingToEpsIsAnswered.respected ++
    courseOfAmfDeed 6 forwardingToEpsHasItsTunnels.respected ++
    courseOfAmfMessage 7 forwardingWithoutEndpointIsRefused.respected ++
    courseOfAmfDeed 8 handoverGoesOnWithoutForwarding.respected ++
    courseOfAmfMessage 9 endOfTheMoveToEpsIsTold.respected ++
    courseOfAmfMessage 10 failedMoveToEpsIsSilentOnForwarding.respected ++
    courseOfAmfDeed 11 endOfTheMoveToEpsIsCarriedOut.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
