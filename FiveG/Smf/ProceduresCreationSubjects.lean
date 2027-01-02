import FiveG.Smf.ProceduresCreation

/-! The subjects of the rules of `FiveG/Smf/ProceduresCreation.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresCreationSubject1 : Subject where
  title := "5G SMF procedures: request to create an SM context"
  members := [⟨creationHasItsOccasion.watch⟩, ⟨creationGoesToTheCollection.watch⟩, ⟨creationHasWhatItAlwaysNeeds.watch⟩, ⟨creationTellsWhatTheUeAsked.watch⟩,
    ⟨multiAccessRequestHasNoRequestType.watch⟩, ⟨requestTypeMayBeGivenOtherwise.watch⟩, ⟨creationTellsWhatTheAmfKnows.watch⟩, ⟨creationTellsOfCiot.watch⟩,
    ⟨creationMayContainMore.watch⟩, ⟨creationOptionsNeedTheirCase.watch⟩]
  scenario := courseOfAmfDeed 1 creationHasItsOccasion.respected ++
    courseOfAmfMessage 2 creationGoesToTheCollection.respected ++
    courseOfAmfMessage 3 creationHasWhatItAlwaysNeeds.respected ++
    courseOfAmfMessage 4 creationTellsWhatTheUeAsked.respected ++
    courseOfAmfMessage 5 multiAccessRequestHasNoRequestType.respected ++
    courseOfAmfMessage 6 requestTypeMayBeGivenOtherwise.respected ++
    courseOfAmfMessage 7 creationTellsWhatTheAmfKnows.respected ++
    courseOfAmfMessage 8 creationTellsOfCiot.respected ++
    courseOfAmfMessage 9 creationMayContainMore.respected ++
    courseOfAmfMessage 10 creationOptionsNeedTheirCase.respected
  together := Or.inr (by decide +kernel)

def proceduresCreationSubject2 : Subject where
  title := "5G SMF procedures: anchor SMF of a new PDU session"
  members := [⟨establishmentNamesTheAnchor.watch⟩, ⟨establishmentMayNameMoreAnchors.watch⟩, ⟨anchorIsTriedAtItsUri.watch⟩, ⟨otherWaysToTheAnchorMayBeTried.watch⟩,
    ⟨otherAnchorNeedsAReason.watch⟩, ⟨thirdNarrowbandSessionMayGoOn.watch⟩, ⟨thirdNarrowbandSessionIsForTheControlPlane.watch⟩]
  scenario := courseOfAmfMessage 1 establishmentNamesTheAnchor.respected ++
    courseOfAmfMessage 2 establishmentMayNameMoreAnchors.respected ++
    courseOfAmfDeed 3 anchorIsTriedAtItsUri.respected ++
    courseOfAmfDeed 4 otherWaysToTheAnchorMayBeTried.respected ++
    courseOfAmfDeed 5 otherAnchorNeedsAReason.respected ++
    courseOfAmfDeed 6 thirdNarrowbandSessionMayGoOn.respected ++
    courseOfAmfMessage 7 thirdNarrowbandSessionIsForTheControlPlane.respected
  together := Or.inr (by decide +kernel)

def proceduresCreationSubject3 : Subject where
  title := "5G SMF procedures: answer to the creation of an SM context"
  members := [⟨createdContextHasItsCode.watch⟩, ⟨createdContextHasItsLocation.watch⟩, ⟨createdContextIsDescribed.watch⟩, ⟨createdUriMayHaveAnotherRoot.watch⟩,
    ⟨knownGpsiIsInTheAnswer.watch⟩, ⟨existingSessionKeepsItsContext.watch⟩, ⟨existingSessionGetsNoNewContext.watch⟩, ⟨collisionIsSeen.watch⟩,
    ⟨collisionIsNotSeenElsewhere.watch⟩, ⟨collidingRequestIsANewOne.watch⟩, ⟨collidedContextShouldGo.watch⟩, ⟨creationIsFollowedByItsActs.watch⟩]
  scenario := courseOfAmfMessage 1 createdContextHasItsCode.respected ++
    courseOfAmfMessage 2 createdContextHasItsLocation.respected ++
    courseOfAmfMessage 3 createdContextIsDescribed.respected ++
    courseOfAmfDeed 4 createdUriMayHaveAnotherRoot.respected ++
    courseOfAmfMessage 5 knownGpsiIsInTheAnswer.respected ++
    courseOfAmfDeed 6 existingSessionKeepsItsContext.respected ++
    courseOfAmfDeed 7 existingSessionGetsNoNewContext.respected ++
    courseOfAmfDeed 8 collisionIsSeen.respected ++
    courseOfAmfDeed 9 collisionIsNotSeenElsewhere.respected ++
    courseOfAmfDeed 10 collidingRequestIsANewOne.respected ++
    courseOfAmfDeed 11 collidedContextShouldGo.respected ++
    courseOfAmfDeed 12 creationIsFollowedByItsActs.respected
  together := Or.inr (by decide +kernel)

def proceduresCreationSubject4 : Subject where
  title := "5G SMF procedures: refused creation of an SM context"
  members := [⟨creationFailureHasAListedCode.watch⟩, ⟨creationFailureIsExplained.watch⟩, ⟨refusedCreationAnswersTheUe.watch⟩, ⟨creationIsRefusedForItsReason.watch⟩,
    ⟨rejectionOfTheAmfIsCarriedOut.watch⟩]
  scenario := courseOfAmfMessage 1 creationFailureHasAListedCode.respected ++
    courseOfAmfMessage 2 creationFailureIsExplained.respected ++
    courseOfAmfMessage 3 refusedCreationAnswersTheUe.respected ++
    courseOfAmfMessage 4 creationIsRefusedForItsReason.respected ++
    courseOfAmfMessage 5 rejectionOfTheAmfIsCarriedOut.respected
  together := Or.inr (by decide +kernel)

def proceduresCreationSubject5 : Subject where
  title := "5G SMF procedures: creation of an SM context in a move from EPS"
  members := [⟨moveFromEpsGivesTheConnection.watch⟩, ⟨moveFromEpsAsksForEachConnection.watch⟩, ⟨movedSessionIsDescribed.watch⟩, ⟨movedSessionIsAccepted.watch⟩,
    ⟨inactiveConnectionIsNotMoved.watch⟩, ⟨preparedMoveMayNameGroups.watch⟩, ⟨amfStoresWhatWasCreated.watch⟩, ⟨userPlaneFollowsTheCreation.watch⟩,
    ⟨refusedCreationEndsTheSteps.watch⟩, ⟨refusedPreparationLeavesNoHandover.watch⟩, ⟨forwardingFromEpsIsTold.watch⟩, ⟨forwardingFollowsTheBearers.watch⟩]
  scenario := courseOfAmfMessage 1 moveFromEpsGivesTheConnection.respected ++
    courseOfAmfDeed 2 moveFromEpsAsksForEachConnection.respected ++
    courseOfAmfMessage 3 movedSessionIsDescribed.respected ++
    courseOfAmfDeed 4 movedSessionIsAccepted.respected ++
    courseOfAmfDeed 5 inactiveConnectionIsNotMoved.respected ++
    courseOfAmfMessage 6 preparedMoveMayNameGroups.respected ++
    courseOfAmfDeed 7 amfStoresWhatWasCreated.respected ++
    courseOfAmfDeed 8 userPlaneFollowsTheCreation.respected ++
    courseOfAmfDeed 9 refusedCreationEndsTheSteps.respected ++
    courseOfAmfDeed 10 refusedPreparationLeavesNoHandover.respected ++
    courseOfAmfMessage 11 forwardingFromEpsIsTold.respected ++
    courseOfAmfDeed 12 forwardingFollowsTheBearers.respected
  together := Or.inr (by decide +kernel)

def proceduresCreationSubject6 : Subject where
  title := "5G SMF procedures: creation of an SM context when the I-SMF or the V-SMF changes"
  members := [⟨movedContextIsNamed.watch⟩, ⟨movedContextIsTheRightOne.watch⟩, ⟨movedContextMayNameItsSmf.watch⟩, ⟨newPartLearnsTheAnchor.watch⟩,
    ⟨newPartMayLearnWhoTheAnchorIs.watch⟩, ⟨handoverGivesN2InformationToTheNewPart.watch⟩, ⟨newPartLearnsOfTheUserPlane.watch⟩, ⟨newPartAsksTheAccessNetwork.watch⟩,
    ⟨newPartGivesItsTunnel.watch⟩, ⟨failedPathSwitchIsTold.watch⟩, ⟨transferNamesTheOldSmf.watch⟩, ⟨admissionMayPrecedeTheMove.watch⟩]
  scenario := courseOfAmfMessage 1 movedContextIsNamed.respected ++
    courseOfAmfDeed 2 movedContextIsTheRightOne.respected ++
    courseOfAmfMessage 3 movedContextMayNameItsSmf.respected ++
    courseOfAmfMessage 4 newPartLearnsTheAnchor.respected ++
    courseOfAmfMessage 5 newPartMayLearnWhoTheAnchorIs.respected ++
    courseOfAmfMessage 6 handoverGivesN2InformationToTheNewPart.respected ++
    courseOfAmfMessage 7 newPartLearnsOfTheUserPlane.respected ++
    courseOfAmfMessage 8 newPartAsksTheAccessNetwork.respected ++
    courseOfAmfDeed 9 newPartGivesItsTunnel.respected ++
    courseOfAmfMessage 10 failedPathSwitchIsTold.respected ++
    courseOfAmfMessage 11 transferNamesTheOldSmf.respected ++
    courseOfAmfDeed 12 admissionMayPrecedeTheMove.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
