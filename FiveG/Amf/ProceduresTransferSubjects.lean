import FiveG.Amf.ProceduresTransfer

/-! The subjects of the rules of `FiveG/Amf/ProceduresTransfer.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def transferRequestSubject : Subject where
  title := "5G AMF procedures: request to transfer N1 and N2 messages"
  members := [⟨transfersGoThroughTheAmf.watch⟩, ⟨ueMessageRequestsHaveTheirMethodAndUri.watch⟩, ⟨transferMayCarryItsInformation.watch⟩, ⟨someTransferInformationHasItsCondition.watch⟩,
    ⟨oldAccessIsNamedInAHandover.watch⟩]
  scenario := courseOfAmfDeed 1 transfersGoThroughTheAmf.respected ++ courseOfAmfMessage 2 ueMessageRequestsHaveTheirMethodAndUri.respected ++ courseOfAmfMessage 3 transferMayCarryItsInformation.respected ++
    courseOfAmfMessage 4 someTransferInformationHasItsCondition.respected ++ courseOfAmfMessage 5 oldAccessIsNamedInAHandover.respected
  together := Or.inr (by decide +kernel)

def transferAnswerSubject : Subject where
  title := "5G AMF procedures: answer to a transfer of N1 and N2 messages"
  members := [⟨acceptedTransferHasItsCode.watch⟩, ⟨acceptedTransferSaysItsState.watch⟩, ⟨storedTransferHasItsUri.watch⟩, ⟨skippedMessageShouldBeTold.watch⟩, ⟨storedMessageIsSentLater.watch⟩,
    ⟨undeliveredMessageIsToldToItsSender.watch⟩, ⟨storedMessageUriIsOnlyAMark.watch⟩, ⟨consumerWaitsWhileTheUeIsSought.watch⟩]
  scenario := courseOfAmfMessage 1 acceptedTransferHasItsCode.respected ++ courseOfAmfMessage 2 acceptedTransferSaysItsState.respected ++ courseOfAmfMessage 3 storedTransferHasItsUri.respected ++
    courseOfAmfMessage 4 skippedMessageShouldBeTold.respected ++ courseOfAmfDeed 5 storedMessageIsSentLater.respected ++ courseOfAmfDeed 6 undeliveredMessageIsToldToItsSender.respected ++
    courseOfAmfDeed 7 storedMessageUriIsOnlyAMark.respected ++ courseOfAmfDeed 8 consumerWaitsWhileTheUeIsSought.respected
  together := Or.inr (by decide +kernel)

def transferRefusalSubject : Subject where
  title := "5G AMF procedures: refusal to transfer N1 and N2 messages"
  members := [⟨refusedTransferHasItsReason.watch⟩, ⟨someRefusalsAreLeftToTheAmf.watch⟩, ⟨bothSmfsAreServedInARelocation.watch⟩, ⟨failedTransferHasAListedCode.watch⟩, ⟨failedTransferIsExplained.watch⟩,
    ⟨refusalMayTellWhenToRetry.watch⟩, ⟨bufferedTransferIsToldItsWait.watch⟩, ⟨sleepingUeIsPagedWhenItWakes.watch⟩, ⟨pagingIsNotDisturbed.watch⟩, ⟨refusedConsumerShouldWait.watch⟩,
    ⟨messagesToANonAllowedAreaMayStop.watch⟩, ⟨smfShouldLearnWhenTheUeIsBack.watch⟩, ⟨invalidSmContextIsRemoved.watch⟩, ⟨invalidSmContextEndsInSilence.watch⟩]
  scenario := courseOfAmfMessage 1 refusedTransferHasItsReason.respected ++ courseOfAmfDeed 2 someRefusalsAreLeftToTheAmf.respected ++ courseOfAmfDeed 3 bothSmfsAreServedInARelocation.respected ++
    courseOfAmfMessage 4 failedTransferHasAListedCode.respected ++ courseOfAmfMessage 5 failedTransferIsExplained.respected ++ courseOfAmfMessage 6 refusalMayTellWhenToRetry.respected ++
    courseOfAmfMessage 7 bufferedTransferIsToldItsWait.respected ++ courseOfAmfDeed 8 sleepingUeIsPagedWhenItWakes.respected ++ courseOfAmfDeed 9 pagingIsNotDisturbed.respected ++
    courseOfAmfDeed 10 refusedConsumerShouldWait.respected ++ courseOfAmfDeed 11 messagesToANonAllowedAreaMayStop.respected ++ courseOfAmfDeed 12 smfShouldLearnWhenTheUeIsBack.respected ++
    courseOfAmfDeed 13 invalidSmContextIsRemoved.respected ++ courseOfAmfDeed 14 invalidSmContextEndsInSilence.respected
  together := Or.inr (by decide +kernel)

def transferFailureNoticeSubject : Subject where
  title := "5G AMF procedures: notification that a transfer failed"
  members := [⟨failedDeliveryIsNotified.watch⟩, ⟨failureNoticeHasItsCause.watch⟩, ⟨failureNoticeNamesItsTransfer.watch⟩, ⟨failureNoticeMayAddTimes.watch⟩, ⟨waitingTimeNeedsExtendedBuffering.watch⟩,
    ⟨notifiedConsumerForgetsTheUri.watch⟩]
  scenario := courseOfAmfDeed 1 failedDeliveryIsNotified.respected ++ courseOfAmfMessage 2 failureNoticeHasItsCause.respected ++ courseOfAmfMessage 3 failureNoticeNamesItsTransfer.respected ++
    courseOfAmfMessage 4 failureNoticeMayAddTimes.respected ++ courseOfAmfMessage 5 waitingTimeNeedsExtendedBuffering.respected ++ courseOfAmfDeed 6 notifiedConsumerForgetsTheUri.respected
  together := Or.inr (by decide +kernel)

def messageSubscriptionSubject : Subject where
  title := "5G AMF procedures: subscription to N1 and N2 messages of a UE"
  members := [⟨pcfSubscribesToUePolicyMessages.watch⟩, ⟨messagesMayBeSubscribedTo.watch⟩, ⟨messageSubscriptionNamesItsClass.watch⟩, ⟨messageSubscriptionHasItsUri.watch⟩,
    ⟨messageSubscriptionAnswersHaveTheirCode.watch⟩, ⟨endedSubscriptionIsDeleted.watch⟩, ⟨failedMessageSubscriptionHasAListedCode.watch⟩, ⟨failedMessageSubscriptionIsExplained.watch⟩,
    ⟨failureNoticeIsAcknowledged.watch⟩, ⟨refusedFailureNoticeHasAListedCode.watch⟩, ⟨refusedFailureNoticeIsExplained.watch⟩]
  scenario := courseOfAmfDeed 1 pcfSubscribesToUePolicyMessages.respected ++ courseOfAmfDeed 2 messagesMayBeSubscribedTo.respected ++ courseOfAmfMessage 3 messageSubscriptionNamesItsClass.respected ++
    courseOfAmfMessage 4 messageSubscriptionHasItsUri.respected ++ courseOfAmfMessage 5 messageSubscriptionAnswersHaveTheirCode.respected ++ courseOfAmfDeed 6 endedSubscriptionIsDeleted.respected ++
    courseOfAmfMessage 7 failedMessageSubscriptionHasAListedCode.respected ++ courseOfAmfMessage 8 failedMessageSubscriptionIsExplained.respected ++
    courseOfAmfMessage 9 failureNoticeIsAcknowledged.respected ++ courseOfAmfMessage 10 refusedFailureNoticeHasAListedCode.respected ++
    courseOfAmfMessage 11 refusedFailureNoticeIsExplained.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
