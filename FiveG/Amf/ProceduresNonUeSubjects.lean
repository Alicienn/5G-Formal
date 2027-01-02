import FiveG.Amf.ProceduresNonUe

/-! The subjects of the rules of `FiveG/Amf/ProceduresNonUe.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def nonUeTransferSubject : Subject where
  title := "5G AMF procedures: N2 information that belongs to no UE"
  members := [⟨nonUeTransferHasItsOccasions.watch⟩, ⟨nonUeRequestsHaveTheirMethodAndUri.watch⟩, ⟨nonUeTransferHasItsInformation.watch⟩, ⟨nonUeTransferFitsItsProcedure.watch⟩,
    ⟨warningAndTimingNameTheirNodes.watch⟩, ⟨warningMayAskForMore.watch⟩, ⟨warningGoesToItsNodes.watch⟩, ⟨warningGoesNowhereElse.watch⟩, ⟨ranInformationIsForwarded.watch⟩]
  scenario := courseOfAmfDeed 1 nonUeTransferHasItsOccasions.respected ++ courseOfAmfMessage 2 nonUeRequestsHaveTheirMethodAndUri.respected ++ courseOfAmfMessage 3 nonUeTransferHasItsInformation.respected ++
    courseOfAmfMessage 4 nonUeTransferFitsItsProcedure.respected ++ courseOfAmfMessage 5 warningAndTimingNameTheirNodes.respected ++ courseOfAmfMessage 6 warningMayAskForMore.respected ++
    courseOfAmfDeed 7 warningGoesToItsNodes.respected ++ courseOfAmfDeed 8 warningGoesNowhereElse.respected ++ courseOfAmfDeed 9 ranInformationIsForwarded.respected
  together := Or.inr (by decide +kernel)

def nonUeAnswerSubject : Subject where
  title := "5G AMF procedures: answers about N2 information of no UE"
  members := [⟨nonUeSuccessHasItsCode.watch⟩, ⟨nonUeAnswersHaveTheirContent.watch⟩, ⟨endedNonUeSubscriptionIsDeleted.watch⟩, ⟨nrppaResultIsTold.watch⟩, ⟨warningAnswerHasItsElements.watch⟩,
    ⟨stopAnswerMayListUnknownAreas.watch⟩, ⟨missingWarningSubscriptionShouldBeTold.watch⟩, ⟨presentWarningSubscriptionIsNotToldMissing.watch⟩, ⟨timingAnswerMayTellTheFailures.watch⟩,
    ⟨timingAnswerTellsNoOtherResponse.watch⟩, ⟨laterTimingResponsesAreNotified.watch⟩, ⟨failedNonUeRequestHasAListedCode.watch⟩, ⟨failedNonUeRequestIsExplained.watch⟩,
    ⟨failedNonUeTransferHasItsDetails.watch⟩]
  scenario := courseOfAmfMessage 1 nonUeSuccessHasItsCode.respected ++ courseOfAmfMessage 2 nonUeAnswersHaveTheirContent.respected ++ courseOfAmfDeed 3 endedNonUeSubscriptionIsDeleted.respected ++
    courseOfAmfMessage 4 nrppaResultIsTold.respected ++ courseOfAmfMessage 5 warningAnswerHasItsElements.respected ++ courseOfAmfMessage 6 stopAnswerMayListUnknownAreas.respected ++
    courseOfAmfMessage 7 missingWarningSubscriptionShouldBeTold.respected ++ courseOfAmfMessage 8 presentWarningSubscriptionIsNotToldMissing.respected ++
    courseOfAmfMessage 9 timingAnswerMayTellTheFailures.respected ++ courseOfAmfMessage 10 timingAnswerTellsNoOtherResponse.respected ++
    courseOfAmfDeed 11 laterTimingResponsesAreNotified.respected ++ courseOfAmfMessage 12 failedNonUeRequestHasAListedCode.respected ++
    courseOfAmfMessage 13 failedNonUeRequestIsExplained.respected ++ courseOfAmfMessage 14 failedNonUeTransferHasItsDetails.respected
  together := Or.inr (by decide +kernel)

def nonUeSubscriptionSubject : Subject where
  title := "5G AMF procedures: subscription to N2 information of no UE"
  members := [⟨nonUeInformationMayBeSubscribedTo.watch⟩, ⟨warningInformationIsSubscribedTo.watch⟩, ⟨nonUeSubscriptionHasItsContent.watch⟩, ⟨warningSubscriptionMayNameItsConsumer.watch⟩,
    ⟨singleConsumerIsNotNamed.watch⟩, ⟨warningSubscriptionsMayBeKeptApart.watch⟩, ⟨onlyDuplicatesAreRemoved.watch⟩]
  scenario := courseOfAmfDeed 1 nonUeInformationMayBeSubscribedTo.respected ++ courseOfAmfDeed 2 warningInformationIsSubscribedTo.respected ++ courseOfAmfMessage 3 nonUeSubscriptionHasItsContent.respected ++
    courseOfAmfMessage 4 warningSubscriptionMayNameItsConsumer.respected ++ courseOfAmfMessage 5 singleConsumerIsNotNamed.respected ++
    courseOfAmfDeed 6 warningSubscriptionsMayBeKeptApart.respected ++ courseOfAmfDeed 7 onlyDuplicatesAreRemoved.respected
  together := Or.inr (by decide +kernel)

def nonUeNoticeSubject : Subject where
  title := "5G AMF procedures: notification of N2 information of no UE"
  members := [⟨nonUeInformationIsNotified.watch⟩, ⟨nonUeNoticeHasItsInformation.watch⟩, ⟨nonUeNoticeIsAcknowledged.watch⟩, ⟨nonUeAcknowledgementHasNoContent.watch⟩,
    ⟨refusedNonUeNoticeHasAListedCode.watch⟩, ⟨refusedNonUeNoticeIsExplained.watch⟩, ⟨assistanceDataFindTheLmf.watch⟩, ⟨areasOfAWarningMayBeForwarded.watch⟩,
    ⟨areasAreForwardedOnlyWhenAsked.watch⟩, ⟨nodesWithoutAnAreaAreNamed.watch⟩, ⟨warningEventsReachTheirConsumer.watch⟩, ⟨timingStatusGoesToItsConsumer.watch⟩,
    ⟨timingNoticeHasItsReports.watch⟩, ⟨failedRanNodeIsNamedAlone.watch⟩]
  scenario := courseOfAmfDeed 1 nonUeInformationIsNotified.respected ++ courseOfAmfMessage 2 nonUeNoticeHasItsInformation.respected ++ courseOfAmfMessage 3 nonUeNoticeIsAcknowledged.respected ++
    courseOfAmfMessage 4 nonUeAcknowledgementHasNoContent.respected ++ courseOfAmfMessage 5 refusedNonUeNoticeHasAListedCode.respected ++
    courseOfAmfMessage 6 refusedNonUeNoticeIsExplained.respected ++ courseOfAmfDeed 7 assistanceDataFindTheLmf.respected ++ courseOfAmfDeed 8 areasOfAWarningMayBeForwarded.respected ++
    courseOfAmfDeed 9 areasAreForwardedOnlyWhenAsked.respected ++ courseOfAmfMessage 10 nodesWithoutAnAreaAreNamed.respected ++ courseOfAmfDeed 11 warningEventsReachTheirConsumer.respected ++
    courseOfAmfDeed 12 timingStatusGoesToItsConsumer.respected ++ courseOfAmfMessage 13 timingNoticeHasItsReports.respected ++ courseOfAmfMessage 14 failedRanNodeIsNamedAlone.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
