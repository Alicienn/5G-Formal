import FiveG.Smf.ProceduresSessionCreation

/-! The subjects of the rules of `FiveG/Smf/ProceduresSessionCreation.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresSessionCreationSubject1 : Subject where
  title := "5G SMF procedures: request to create a PDU session at its anchor"
  members := [⟨sessionCreationHasItsOccasion.watch⟩, ⟨sessionCreationGoesToTheCollection.watch⟩, ⟨sessionCreationHasWhatItAlwaysNeeds.watch⟩, ⟨sessionCreationTellsTheWishesOfTheUe.watch⟩,
    ⟨multiAccessCreationHasNoRequestType.watch⟩, ⟨sessionRequestTypeMayBeGivenOtherwise.watch⟩, ⟨sessionCreationTellsOfCiot.watch⟩, ⟨sessionCreationHasItsTunnels.watch⟩,
    ⟨sessionCreationTellsWhatIsKnown.watch⟩, ⟨sessionCreationMayContainMore.watch⟩, ⟨sessionCreationOptionsNeedTheirCase.watch⟩]
  scenario := courseOfAmfDeed 1 sessionCreationHasItsOccasion.respected ++
    courseOfAmfMessage 2 sessionCreationGoesToTheCollection.respected ++
    courseOfAmfMessage 3 sessionCreationHasWhatItAlwaysNeeds.respected ++
    courseOfAmfMessage 4 sessionCreationTellsTheWishesOfTheUe.respected ++
    courseOfAmfMessage 5 multiAccessCreationHasNoRequestType.respected ++
    courseOfAmfMessage 6 sessionRequestTypeMayBeGivenOtherwise.respected ++
    courseOfAmfMessage 7 sessionCreationTellsOfCiot.respected ++
    courseOfAmfMessage 8 sessionCreationHasItsTunnels.respected ++
    courseOfAmfMessage 9 sessionCreationTellsWhatIsKnown.respected ++
    courseOfAmfMessage 10 sessionCreationMayContainMore.respected ++
    courseOfAmfMessage 11 sessionCreationOptionsNeedTheirCase.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionCreationSubject2 : Subject where
  title := "5G SMF procedures: request to create a PDU session in a given procedure"
  members := [⟨moveFromEpsNamesItsConnection.watch⟩, ⟨creationFitsTheHandover.watch⟩, ⟨downlinkStaysWhileAHandoverIsPrepared.watch⟩, ⟨securityPolicyIsCompared.watch⟩,
    ⟨differentPolicyIsAnswered.watch⟩, ⟨activationAtCreationFollows23502.watch⟩]
  scenario := courseOfAmfMessage 1 moveFromEpsNamesItsConnection.respected ++
    courseOfAmfMessage 2 creationFitsTheHandover.respected ++
    courseOfAmfDeed 3 downlinkStaysWhileAHandoverIsPrepared.respected ++
    courseOfAmfDeed 4 securityPolicyIsCompared.respected ++
    courseOfAmfMessage 5 differentPolicyIsAnswered.respected ++
    courseOfAmfDeed 6 activationAtCreationFollows23502.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionCreationSubject3 : Subject where
  title := "5G SMF procedures: created PDU session"
  members := [⟨createdSessionHasItsCode.watch⟩, ⟨createdSessionHasItsLocation.watch⟩, ⟨createdSessionIsDescribed.watch⟩, ⟨createdSessionHasItsParameters.watch⟩,
    ⟨createdSessionMayHaveMore.watch⟩, ⟨alternativeProfilesMayBeGiven.watch⟩, ⟨sessionUriMayHaveAnotherRoot.watch⟩, ⟨movedSessionHasItsIdentity.watch⟩,
    ⟨groupsMayHelpTheTargetAmf.watch⟩]
  scenario := courseOfAmfMessage 1 createdSessionHasItsCode.respected ++
    courseOfAmfMessage 2 createdSessionHasItsLocation.respected ++
    courseOfAmfMessage 3 createdSessionIsDescribed.respected ++
    courseOfAmfMessage 4 createdSessionHasItsParameters.respected ++
    courseOfAmfMessage 5 createdSessionMayHaveMore.respected ++
    courseOfAmfDeed 6 alternativeProfilesMayBeGiven.respected ++
    courseOfAmfDeed 7 sessionUriMayHaveAnotherRoot.respected ++
    courseOfAmfMessage 8 movedSessionHasItsIdentity.respected ++
    courseOfAmfMessage 9 groupsMayHelpTheTargetAmf.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionCreationSubject4 : Subject where
  title := "5G SMF procedures: PDU session at its anchor (1)"
  members := [⟨consumerUsesTheCreatedSession.watch⟩, ⟨callbackUrisAreBuilt.watch⟩, ⟨earlyUpdateNamesTheSameSession.watch⟩, ⟨existingSessionIsUpdated.watch⟩,
    ⟨existingSessionIsNotDoubled.watch⟩, ⟨sessionCollisionIsSeen.watch⟩, ⟨sessionCollisionIsNotSeenElsewhere.watch⟩, ⟨collidingCreationIsANewOne.watch⟩,
    ⟨collidedSessionShouldGo.watch⟩, ⟨duplicateIsNotToldToTheAmf.watch⟩]
  scenario := courseOfAmfDeed 1 consumerUsesTheCreatedSession.respected ++
    courseOfAmfDeed 2 callbackUrisAreBuilt.respected ++
    courseOfAmfDeed 3 earlyUpdateNamesTheSameSession.respected ++
    courseOfAmfDeed 4 existingSessionIsUpdated.respected ++
    courseOfAmfDeed 5 existingSessionIsNotDoubled.respected ++
    courseOfAmfDeed 6 sessionCollisionIsSeen.respected ++
    courseOfAmfDeed 7 sessionCollisionIsNotSeenElsewhere.respected ++
    courseOfAmfDeed 8 collidingCreationIsANewOne.respected ++
    courseOfAmfDeed 9 collidedSessionShouldGo.respected ++
    courseOfAmfDeed 10 duplicateIsNotToldToTheAmf.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionCreationSubject5 : Subject where
  title := "5G SMF procedures: PDU session at its anchor (2)"
  members := [⟨creationIsFollowedAtTheAnchor.watch⟩, ⟨unsupportedSessionEndsAfterTheMove.watch⟩, ⟨foundSessionIsCreated.watch⟩]
  scenario := courseOfAmfDeed 1 creationIsFollowedAtTheAnchor.respected ++
    courseOfAmfDeed 2 unsupportedSessionEndsAfterTheMove.respected ++
    courseOfAmfDeed 3 foundSessionIsCreated.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionCreationSubject6 : Subject where
  title := "5G SMF procedures: refused creation of a PDU session at its anchor"
  members := [⟨sessionCreationFailureHasAListedCode.watch⟩, ⟨sessionCreationFailureIsExplained.watch⟩, ⟨refusedSessionAnswersTheUe.watch⟩, ⟨sessionCreationIsRefusedForItsReason.watch⟩]
  scenario := courseOfAmfMessage 1 sessionCreationFailureHasAListedCode.respected ++
    courseOfAmfMessage 2 sessionCreationFailureIsExplained.respected ++
    courseOfAmfMessage 3 refusedSessionAnswersTheUe.respected ++
    courseOfAmfMessage 4 sessionCreationIsRefusedForItsReason.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
