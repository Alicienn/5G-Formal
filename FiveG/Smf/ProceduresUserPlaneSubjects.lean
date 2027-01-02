import FiveG.Smf.ProceduresUserPlane

/-! The subjects of the rules of `FiveG/Smf/ProceduresUserPlane.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresUserPlaneSubject1 : Subject where
  title := "5G SMF procedures: any update of an SM context (1)"
  members := [⟨updateHasItsOccasion.watch⟩, ⟨updateGoesToItsContext.watch⟩, ⟨updateSaysSomething.watch⟩, ⟨updateTellsTheWishesOfOthers.watch⟩,
    ⟨updateGivesItsInformation.watch⟩, ⟨updatedContextHasItsCode.watch⟩, ⟨updatedContextIsDescribed.watch⟩, ⟨updateWithoutContentIsEmpty.watch⟩,
    ⟨smfActsOnAnUpdate.watch⟩, ⟨updateMayReleaseBearerIdentities.watch⟩]
  scenario := courseOfAmfDeed 1 updateHasItsOccasion.respected ++
    courseOfAmfMessage 2 updateGoesToItsContext.respected ++
    courseOfAmfMessage 3 updateSaysSomething.respected ++
    courseOfAmfMessage 4 updateTellsTheWishesOfOthers.respected ++
    courseOfAmfMessage 5 updateGivesItsInformation.respected ++
    courseOfAmfMessage 6 updatedContextHasItsCode.respected ++
    courseOfAmfMessage 7 updatedContextIsDescribed.respected ++
    courseOfAmfMessage 8 updateWithoutContentIsEmpty.respected ++
    courseOfAmfDeed 9 smfActsOnAnUpdate.respected ++
    courseOfAmfMessage 10 updateMayReleaseBearerIdentities.respected
  together := Or.inr (by decide +kernel)

def proceduresUserPlaneSubject2 : Subject where
  title := "5G SMF procedures: any update of an SM context (2)"
  members := [⟨updateFailureHasAListedCode.watch⟩, ⟨updateFailureIsExplained.watch⟩, ⟨refusedUpdateAnswersTheUeAndTheRan.watch⟩]
  scenario := courseOfAmfMessage 1 updateFailureHasAListedCode.respected ++
    courseOfAmfMessage 2 updateFailureIsExplained.respected ++
    courseOfAmfMessage 3 refusedUpdateAnswersTheUeAndTheRan.respected
  together := Or.inr (by decide +kernel)

def proceduresUserPlaneSubject3 : Subject where
  title := "5G SMF procedures: the state of the user plane connection"
  members := [⟨userPlaneStateTellsTheTunnel.watch⟩, ⟨userPlaneStateIsNotFalse.watch⟩, ⟨smfMovesTheUserPlaneThroughTheAmf.watch⟩, ⟨smfMayAddAnN1Container.watch⟩,
    ⟨amfBringsTheAnswerBack.watch⟩]
  scenario := courseOfAmfDeed 1 userPlaneStateTellsTheTunnel.respected ++
    courseOfAmfDeed 2 userPlaneStateIsNotFalse.respected ++
    courseOfAmfDeed 3 smfMovesTheUserPlaneThroughTheAmf.respected ++
    courseOfAmfDeed 4 smfMayAddAnN1Container.respected ++
    courseOfAmfDeed 5 amfBringsTheAnswerBack.respected
  together := Or.inr (by decide +kernel)

def proceduresUserPlaneSubject4 : Subject where
  title := "5G SMF procedures: activation of the user plane connection (1)"
  members := [⟨activationIsAskedFor.watch⟩, ⟨activationNamesTheAccessOfTheUe.watch⟩, ⟨activationAsksTheAccessNetwork.watch⟩, ⟨activationHasItsCode.watch⟩,
    ⟨activationIsPrepared.watch⟩, ⟨activationConcernsOneAccess.watch⟩, ⟨otherAccessStaysAsItIs.watch⟩, ⟨exceptionCounterGoesToTheAnchor.watch⟩,
    ⟨silenceOnTheLadnMeansOutside.watch⟩, ⟨activationOutsideOfTheLadnIsRefused.watch⟩]
  scenario := courseOfAmfMessage 1 activationIsAskedFor.respected ++
    courseOfAmfDeed 2 activationNamesTheAccessOfTheUe.respected ++
    courseOfAmfMessage 3 activationAsksTheAccessNetwork.respected ++
    courseOfAmfMessage 4 activationHasItsCode.respected ++
    courseOfAmfDeed 5 activationIsPrepared.respected ++
    courseOfAmfDeed 6 activationConcernsOneAccess.respected ++
    courseOfAmfDeed 7 otherAccessStaysAsItIs.respected ++
    courseOfAmfDeed 8 exceptionCounterGoesToTheAnchor.respected ++
    courseOfAmfDeed 9 silenceOnTheLadnMeansOutside.respected ++
    courseOfAmfMessage 10 activationOutsideOfTheLadnIsRefused.respected
  together := Or.inr (by decide +kernel)

def proceduresUserPlaneSubject5 : Subject where
  title := "5G SMF procedures: activation of the user plane connection (2)"
  members := [⟨whatCannotGoOnIsAnError.watch⟩, ⟨refusedActivationLeavesItDeactivated.watch⟩, ⟨accessNetworkAnswerIsPassedOn.watch⟩, ⟨activationIsCarriedThrough.watch⟩,
    ⟨activationEndsWithItsState.watch⟩]
  scenario := courseOfAmfDeed 1 whatCannotGoOnIsAnError.respected ++
    courseOfAmfMessage 2 refusedActivationLeavesItDeactivated.respected ++
    courseOfAmfMessage 3 accessNetworkAnswerIsPassedOn.respected ++
    courseOfAmfDeed 4 activationIsCarriedThrough.respected ++
    courseOfAmfMessage 5 activationEndsWithItsState.respected
  together := Or.inr (by decide +kernel)

def proceduresUserPlaneSubject6 : Subject where
  title := "5G SMF procedures: deactivation of the user plane connection, and change of its access"
  members := [⟨deactivationIsAskedFor.watch⟩, ⟨deactivationReleasesTheTunnel.watch⟩, ⟨deactivationIsConfirmed.watch⟩, ⟨releasedResourcesLeaveAChoice.watch⟩,
    ⟨answerToReleasedResourcesIsShort.watch⟩, ⟨accessChangeIsAllowed.watch⟩, ⟨accessChangeReachesTheAnchor.watch⟩, ⟨admissionMayPrecedeTheAccessChange.watch⟩]
  scenario := courseOfAmfMessage 1 deactivationIsAskedFor.respected ++
    courseOfAmfDeed 2 deactivationReleasesTheTunnel.respected ++
    courseOfAmfMessage 3 deactivationIsConfirmed.respected ++
    courseOfAmfDeed 4 releasedResourcesLeaveAChoice.respected ++
    courseOfAmfMessage 5 answerToReleasedResourcesIsShort.respected ++
    courseOfAmfMessage 6 accessChangeIsAllowed.respected ++
    courseOfAmfDeed 7 accessChangeReachesTheAnchor.respected ++
    courseOfAmfDeed 8 admissionMayPrecedeTheAccessChange.respected
  together := Or.inr (by decide +kernel)

def proceduresUserPlaneSubject7 : Subject where
  title := "5G SMF procedures: xn based handover"
  members := [⟨switchIsAskedFor.watch⟩, ⟨switchIsAnswered.watch⟩, ⟨switchGivesTheUplinkTunnel.watch⟩]
  scenario := courseOfAmfMessage 1 switchIsAskedFor.respected ++
    courseOfAmfMessage 2 switchIsAnswered.respected ++
    courseOfAmfDeed 3 switchGivesTheUplinkTunnel.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
