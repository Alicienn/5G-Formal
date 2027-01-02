import FiveG.Smf.ProceduresSessionStatus

/-! The subjects of the rules of `FiveG/Smf/ProceduresSessionStatus.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresSessionStatusSubject1 : Subject where
  title := "5G SMF procedures: release of a PDU session at its anchor (1)"
  members := [⟨sessionReleaseHasItsOccasion.watch⟩, ⟨sessionReleaseGoesToItsSession.watch⟩, ⟨sessionReleaseIsSilent.watch⟩, ⟨sessionReleaseReportsTheUsage.watch⟩,
    ⟨sessionReleasePassesTheData.watch⟩, ⟨unfitQosMayEndTheSession.watch⟩, ⟨fitQosIsNoReasonToEndIt.watch⟩, ⟨releasedSessionHasItsCode.watch⟩,
    ⟨releasedSessionIsDescribed.watch⟩, ⟨sessionReleaseWithoutContentIsEmpty.watch⟩]
  scenario := courseOfAmfDeed 1 sessionReleaseHasItsOccasion.respected ++
    courseOfAmfMessage 2 sessionReleaseGoesToItsSession.respected ++
    courseOfAmfDeed 3 sessionReleaseIsSilent.respected ++
    courseOfAmfMessage 4 sessionReleaseReportsTheUsage.respected ++
    courseOfAmfDeed 5 sessionReleasePassesTheData.respected ++
    courseOfAmfDeed 6 unfitQosMayEndTheSession.respected ++
    courseOfAmfDeed 7 fitQosIsNoReasonToEndIt.respected ++
    courseOfAmfMessage 8 releasedSessionHasItsCode.respected ++
    courseOfAmfMessage 9 releasedSessionIsDescribed.respected ++
    courseOfAmfMessage 10 sessionReleaseWithoutContentIsEmpty.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionStatusSubject2 : Subject where
  title := "5G SMF procedures: release of a PDU session at its anchor (2)"
  members := [⟨srvccIsToldToThePcf.watch⟩, ⟨sessionReleaseFailureHasAListedCode.watch⟩, ⟨sessionReleaseFailureIsExplained.watch⟩]
  scenario := courseOfAmfDeed 1 srvccIsToldToThePcf.respected ++
    courseOfAmfMessage 2 sessionReleaseFailureHasAListedCode.respected ++
    courseOfAmfMessage 3 sessionReleaseFailureIsExplained.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionStatusSubject3 : Subject where
  title := "5G SMF procedures: notification of the status of a PDU session"
  members := [⟨sessionStatusIsNotified.watch⟩, ⟨newAnchorMayTellItself.watch⟩, ⟨sessionStatusGoesToItsConsumer.watch⟩, ⟨sessionStatusFitsItsOccasion.watch⟩,
    ⟨sessionStatusHasItsDetails.watch⟩, ⟨unusedDnaiIsNotNamed.watch⟩, ⟨oldSessionMayBeNamedToTheVisitedSide.watch⟩]
  scenario := courseOfAmfDeed 1 sessionStatusIsNotified.respected ++
    courseOfAmfDeed 2 newAnchorMayTellItself.respected ++
    courseOfAmfMessage 3 sessionStatusGoesToItsConsumer.respected ++
    courseOfAmfMessage 4 sessionStatusFitsItsOccasion.respected ++
    courseOfAmfMessage 5 sessionStatusHasItsDetails.respected ++
    courseOfAmfMessage 6 unusedDnaiIsNotNamed.respected ++
    courseOfAmfMessage 7 oldSessionMayBeNamedToTheVisitedSide.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionStatusSubject4 : Subject where
  title := "5G SMF procedures: answer to the status of a PDU session"
  members := [⟨notifiedSessionStatusHasItsCode.watch⟩, ⟨notifiedSessionStatusHasAnEmptyAnswer.watch⟩, ⟨visitedSideFollowsTheStatus.watch⟩, ⟨duplicateReleaseStaysInside.watch⟩,
    ⟨sessionStatusFailureHasAListedCode.watch⟩, ⟨sessionStatusFailureIsExplained.watch⟩]
  scenario := courseOfAmfMessage 1 notifiedSessionStatusHasItsCode.respected ++
    courseOfAmfMessage 2 notifiedSessionStatusHasAnEmptyAnswer.respected ++
    courseOfAmfDeed 3 visitedSideFollowsTheStatus.respected ++
    courseOfAmfDeed 4 duplicateReleaseStaysInside.respected ++
    courseOfAmfMessage 5 sessionStatusFailureHasAListedCode.respected ++
    courseOfAmfMessage 6 sessionStatusFailureIsExplained.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionStatusSubject5 : Subject where
  title := "5G SMF procedures: mobile originated and terminated data"
  members := [⟨dataTravelWithTheirOperation.watch⟩, ⟨dataGoToTheirResource.watch⟩, ⟨dataAreInTheRequest.watch⟩, ⟨exceptionCounterMayBeSent.watch⟩,
    ⟨exceptionCounterNeedsItsCase.watch⟩, ⟨dataAreAnsweredWithoutContent.watch⟩, ⟨dataAreFollowedByTheirActs.watch⟩, ⟨dataTransferFailureHasAListedCode.watch⟩,
    ⟨failedSendingIsExplained.watch⟩, ⟨failedTransferMayBeExplained.watch⟩, ⟨waitingTimeIsPassedOn.watch⟩]
  scenario := courseOfAmfDeed 1 dataTravelWithTheirOperation.respected ++
    courseOfAmfMessage 2 dataGoToTheirResource.respected ++
    courseOfAmfMessage 3 dataAreInTheRequest.respected ++
    courseOfAmfMessage 4 exceptionCounterMayBeSent.respected ++
    courseOfAmfMessage 5 exceptionCounterNeedsItsCase.respected ++
    courseOfAmfMessage 6 dataAreAnsweredWithoutContent.respected ++
    courseOfAmfDeed 7 dataAreFollowedByTheirActs.respected ++
    courseOfAmfMessage 8 dataTransferFailureHasAListedCode.respected ++
    courseOfAmfMessage 9 failedSendingIsExplained.respected ++
    courseOfAmfMessage 10 failedTransferMayBeExplained.respected ++
    courseOfAmfMessage 11 waitingTimeIsPassedOn.respected
  together := Or.inr (by decide +kernel)

def proceduresSessionStatusSubject6 : Subject where
  title := "5G SMF procedures: retrieval from a PDU session context"
  members := [⟨sessionInformationIsRetrieved.watch⟩, ⟨sessionRetrievalGoesToItsContext.watch⟩, ⟨sessionRetrievalMaySayWhatItNeeds.watch⟩, ⟨sessionRetrievalNeedsItsCase.watch⟩,
    ⟨retrievedSessionHasItsCode.watch⟩, ⟨retrievedSessionHasItsRateStatus.watch⟩, ⟨sessionRetrievalFailureHasAListedCode.watch⟩, ⟨failedRetrievalMayBeExplained.watch⟩]
  scenario := courseOfAmfDeed 1 sessionInformationIsRetrieved.respected ++
    courseOfAmfMessage 2 sessionRetrievalGoesToItsContext.respected ++
    courseOfAmfMessage 3 sessionRetrievalMaySayWhatItNeeds.respected ++
    courseOfAmfMessage 4 sessionRetrievalNeedsItsCase.respected ++
    courseOfAmfMessage 5 retrievedSessionHasItsCode.respected ++
    courseOfAmfMessage 6 retrievedSessionHasItsRateStatus.respected ++
    courseOfAmfMessage 7 sessionRetrievalFailureHasAListedCode.respected ++
    courseOfAmfMessage 8 failedRetrievalMayBeExplained.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
