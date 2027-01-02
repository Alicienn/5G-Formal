import FiveG.Amf.ProceduresMulticastAiot

/-! The subjects of the rules of `FiveG/Amf/ProceduresMulticastAiot.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def multicastSessionSubject : Subject where
  title := "5G AMF procedures: N2 messages of multicast sessions"
  members := [⟨multicastMessagesHaveTheirOccasions.watch⟩, ⟨multicastRequestsHaveTheirMethodAndUri.watch⟩, ⟨multicastTransferHasItsContent.watch⟩, ⟨multicastTransferMayHaveMore.watch⟩,
    ⟨nodeListNeedsItsFeature.watch⟩, ⟨multicastMessageGoesToItsNodes.watch⟩, ⟨multicastMessageGoesToNoOtherNode.watch⟩, ⟨multicastSuccessHasItsCode.watch⟩, ⟨multicastAnswerHasItsResult.watch⟩,
    ⟨multicastTransferShouldBeAnsweredEarly.watch⟩, ⟨failedNodesAreReported.watch⟩, ⟨failedNodesAreListedInTheAnswer.watch⟩, ⟨multicastNoticeHasItsContent.watch⟩,
    ⟨eachFailureHasItsCause.watch⟩, ⟨multicastNoticeHasItsCorrelation.watch⟩, ⟨unaskedCorrelationIsNotGiven.watch⟩, ⟨multicastNoticeIsAcknowledged.watch⟩,
    ⟨multicastAcknowledgementHasNoContent.watch⟩]
  scenario := courseOfAmfDeed 1 multicastMessagesHaveTheirOccasions.respected ++ courseOfAmfMessage 2 multicastRequestsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 multicastTransferHasItsContent.respected ++ courseOfAmfMessage 4 multicastTransferMayHaveMore.respected ++ courseOfAmfMessage 5 nodeListNeedsItsFeature.respected ++
    courseOfAmfDeed 6 multicastMessageGoesToItsNodes.respected ++ courseOfAmfDeed 7 multicastMessageGoesToNoOtherNode.respected ++ courseOfAmfMessage 8 multicastSuccessHasItsCode.respected ++
    courseOfAmfMessage 9 multicastAnswerHasItsResult.respected ++ courseOfAmfDeed 10 multicastTransferShouldBeAnsweredEarly.respected ++ courseOfAmfDeed 11 failedNodesAreReported.respected ++
    courseOfAmfMessage 12 failedNodesAreListedInTheAnswer.respected ++ courseOfAmfMessage 13 multicastNoticeHasItsContent.respected ++ courseOfAmfMessage 14 eachFailureHasItsCause.respected ++
    courseOfAmfMessage 15 multicastNoticeHasItsCorrelation.respected ++ courseOfAmfMessage 16 unaskedCorrelationIsNotGiven.respected ++
    courseOfAmfMessage 17 multicastNoticeIsAcknowledged.respected ++ courseOfAmfMessage 18 multicastAcknowledgementHasNoContent.respected
  together := Or.inr (by decide +kernel)

def ambientSubject : Subject where
  title := "5G AMF procedures: messages for the ambient Internet of Things"
  members := [⟨ambientMessagesHaveTheirOccasions.watch⟩, ⟨ambientRequestsHaveTheirMethodAndUri.watch⟩, ⟨ambientDeliveryHasItsContent.watch⟩, ⟨ambientMessageIsForwarded.watch⟩,
    ⟨ambientSuccessIsAnEmpty204.watch⟩, ⟨ambientReportsAreNotified.watch⟩, ⟨ambientNoticeHasItsContent.watch⟩, ⟨ambientSessionEndsWithItsLastMessage.watch⟩,
    ⟨ambientSessionOutlivesItsMessages.watch⟩, ⟨failedDeliveryHasAListedCode.watch⟩, ⟨refusedDeliveryNoticeHasAListedCode.watch⟩, ⟨failedDeliveryMayBeExplained.watch⟩,
    ⟨refusedAmbientNoticeIsExplained.watch⟩]
  scenario := courseOfAmfDeed 1 ambientMessagesHaveTheirOccasions.respected ++ courseOfAmfMessage 2 ambientRequestsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 ambientDeliveryHasItsContent.respected ++ courseOfAmfDeed 4 ambientMessageIsForwarded.respected ++ courseOfAmfMessage 5 ambientSuccessIsAnEmpty204.respected ++
    courseOfAmfDeed 6 ambientReportsAreNotified.respected ++ courseOfAmfMessage 7 ambientNoticeHasItsContent.respected ++ courseOfAmfDeed 8 ambientSessionEndsWithItsLastMessage.respected ++
    courseOfAmfDeed 9 ambientSessionOutlivesItsMessages.respected ++ courseOfAmfMessage 10 failedDeliveryHasAListedCode.respected ++
    courseOfAmfMessage 11 refusedDeliveryNoticeHasAListedCode.respected ++ courseOfAmfMessage 12 failedDeliveryMayBeExplained.respected ++
    courseOfAmfMessage 13 refusedAmbientNoticeIsExplained.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
