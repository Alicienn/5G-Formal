import FiveG.Amf.ProceduresStatus

/-! The subjects of the rules of `FiveG/Amf/ProceduresStatus.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def amfStatusSubject : Subject where
  title := "5G AMF procedures: changes of the status of an AMF"
  members := [⟨amfStatusOperationsHaveTheirUse.watch⟩, ⟨amfStatusRequestsHaveTheirMethodAndUri.watch⟩, ⟨amfStatusRequestsHaveTheirContent.watch⟩, ⟨endedStatusSubscriptionHasNoContent.watch⟩,
    ⟨statusSubscriptionIsReplacedWhole.watch⟩, ⟨consumerIsReadyForTheStatus.watch⟩, ⟨everySubscriberLearnsTheStatus.watch⟩, ⟨endedStatusSubscriptionIsRemoved.watch⟩,
    ⟨statusIsOfAGuamiAskedFor.watch⟩, ⟨targetAmfIsNamedWithoutUdsf.watch⟩, ⟨amfStatusSuccessHasItsCode.watch⟩, ⟨amfStatusAnswersHaveTheirContent.watch⟩,
    ⟨wholeReplacementMayHaveNoContent.watch⟩, ⟨partialReplacementIsShown.watch⟩, ⟨failedStatusRequestHasAListedCode.watch⟩, ⟨failedStatusRequestIsExplained.watch⟩]
  scenario := courseOfAmfDeed 1 amfStatusOperationsHaveTheirUse.respected ++ courseOfAmfMessage 2 amfStatusRequestsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 amfStatusRequestsHaveTheirContent.respected ++ courseOfAmfMessage 4 endedStatusSubscriptionHasNoContent.respected ++
    courseOfAmfDeed 5 statusSubscriptionIsReplacedWhole.respected ++ courseOfAmfDeed 6 consumerIsReadyForTheStatus.respected ++ courseOfAmfDeed 7 everySubscriberLearnsTheStatus.respected ++
    courseOfAmfDeed 8 endedStatusSubscriptionIsRemoved.respected ++ courseOfAmfMessage 9 statusIsOfAGuamiAskedFor.respected ++ courseOfAmfMessage 10 targetAmfIsNamedWithoutUdsf.respected ++
    courseOfAmfMessage 11 amfStatusSuccessHasItsCode.respected ++ courseOfAmfMessage 12 amfStatusAnswersHaveTheirContent.respected ++
    courseOfAmfMessage 13 wholeReplacementMayHaveNoContent.respected ++ courseOfAmfMessage 14 partialReplacementIsShown.respected ++
    courseOfAmfMessage 15 failedStatusRequestHasAListedCode.respected ++ courseOfAmfMessage 16 failedStatusRequestIsExplained.respected
  together := Or.inr (by decide +kernel)

def bearerIdentitySubject : Subject where
  title := "5G AMF procedures: identities of EPS bearers"
  members := [⟨bearerIdentitiesComeFromTheAmf.watch⟩, ⟨bearerIdentitiesHaveTheirFlows.watch⟩, ⟨changedPriorityIsToldToTheAmf.watch⟩, ⟨mappingUpdateNeedsItsFeature.watch⟩,
    ⟨bearerRequestHasItsMethodAndUri.watch⟩, ⟨bearerRequestNamesTheUe.watch⟩, ⟨bearerRequestHasItsContent.watch⟩, ⟨bearerIdentitiesAreAssigned.watch⟩,
    ⟨scarceBearerIdentitiesMayBeTakenBack.watch⟩, ⟨bearerIdentitiesAreNotTakenBackInVain.watch⟩, ⟨bearerAnswerHasItsCode.watch⟩, ⟨bearerAnswerHasItsLists.watch⟩,
    ⟨releasedAndAssignedMeansReassigned.watch⟩, ⟨failedBearerRequestHasAListedCode.watch⟩, ⟨failedBearerRequestIsExplained.watch⟩, ⟨failedAssignmentListsItsArps.watch⟩]
  scenario := courseOfAmfDeed 1 bearerIdentitiesComeFromTheAmf.respected ++ courseOfAmfDeed 2 bearerIdentitiesHaveTheirFlows.respected ++ courseOfAmfDeed 3 changedPriorityIsToldToTheAmf.respected ++
    courseOfAmfDeed 4 mappingUpdateNeedsItsFeature.respected ++ courseOfAmfMessage 5 bearerRequestHasItsMethodAndUri.respected ++ courseOfAmfMessage 6 bearerRequestNamesTheUe.respected ++
    courseOfAmfMessage 7 bearerRequestHasItsContent.respected ++ courseOfAmfDeed 8 bearerIdentitiesAreAssigned.respected ++ courseOfAmfDeed 9 scarceBearerIdentitiesMayBeTakenBack.respected ++
    courseOfAmfDeed 10 bearerIdentitiesAreNotTakenBackInVain.respected ++ courseOfAmfMessage 11 bearerAnswerHasItsCode.respected ++ courseOfAmfMessage 12 bearerAnswerHasItsLists.respected ++
    courseOfAmfDeed 13 releasedAndAssignedMeansReassigned.respected ++ courseOfAmfMessage 14 failedBearerRequestHasAListedCode.respected ++
    courseOfAmfMessage 15 failedBearerRequestIsExplained.respected ++ courseOfAmfMessage 16 failedAssignmentListsItsArps.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
