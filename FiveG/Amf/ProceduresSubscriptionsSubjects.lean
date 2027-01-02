import FiveG.Amf.ProceduresSubscriptions

/-! The subjects of the rules of `FiveG/Amf/ProceduresSubscriptions.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def eventRequestSubject : Subject where
  title := "5G AMF procedures: requests on a subscription to events"
  members := [⟨eventSubscriptionsHaveTheirOperations.watch⟩, ⟨eventsMayBeFollowedForAnother.watch⟩, ⟨eventRequestsHaveTheirMethodAndUri.watch⟩, ⟨newEventSubscriptionHasItsContent.watch⟩,
    ⟨newEventSubscriptionHasOneTarget.watch⟩, ⟨newEventSubscriptionMayHaveOptions.watch⟩, ⟨mutingNeedsItsFeature.watch⟩, ⟨groupMembersAreNamedInTheRequest.watch⟩,
    ⟨notificationsMayBeTurnedOnAndOff.watch⟩, ⟨flagNeedsItsFeature.watch⟩, ⟨expiredSubscriptionIsMadeAnew.watch⟩]
  scenario := courseOfAmfDeed 1 eventSubscriptionsHaveTheirOperations.respected ++ courseOfAmfDeed 2 eventsMayBeFollowedForAnother.respected ++
    courseOfAmfMessage 3 eventRequestsHaveTheirMethodAndUri.respected ++ courseOfAmfMessage 4 newEventSubscriptionHasItsContent.respected ++
    courseOfAmfMessage 5 newEventSubscriptionHasOneTarget.respected ++ courseOfAmfMessage 6 newEventSubscriptionMayHaveOptions.respected ++ courseOfAmfMessage 7 mutingNeedsItsFeature.respected ++
    courseOfAmfMessage 8 groupMembersAreNamedInTheRequest.respected ++ courseOfAmfDeed 9 notificationsMayBeTurnedOnAndOff.respected ++ courseOfAmfDeed 10 flagNeedsItsFeature.respected ++
    courseOfAmfDeed 11 expiredSubscriptionIsMadeAnew.respected
  together := Or.inr (by decide +kernel)

def eventAnswerSubject : Subject where
  title := "5G AMF procedures: answers about a subscription to events"
  members := [⟨eventSuccessHasItsCode.watch⟩, ⟨eventAnswersHaveTheirContent.watch⟩, ⟨subscriptionsAreAcceptedInTheseCases.watch⟩, ⟨presentStateIsInTheAnswer.watch⟩,
    ⟨presentStateIsNotForTheIntermediary.watch⟩, ⟨presentStateGoesToTheThirdParty.watch⟩, ⟨answerMayHaveAnExpiry.watch⟩, ⟨changedExpiryIsAnswered.watch⟩, ⟨eventExpiryTimesAreSpread.watch⟩,
    ⟨mutingSettingsMayBeTold.watch⟩, ⟨unservedUeIsRefused.watch⟩, ⟨mutingInstructionsMayBeRefused.watch⟩, ⟨mutingSettingsNeedTheirFeature.watch⟩, ⟨refusalOfASubscriptionIsTrue.watch⟩,
    ⟨failedEventRequestHasAListedCode.watch⟩, ⟨failedEventRequestIsExplained.watch⟩]
  scenario := courseOfAmfMessage 1 eventSuccessHasItsCode.respected ++ courseOfAmfMessage 2 eventAnswersHaveTheirContent.respected ++ courseOfAmfDeed 3 subscriptionsAreAcceptedInTheseCases.respected ++
    courseOfAmfMessage 4 presentStateIsInTheAnswer.respected ++ courseOfAmfMessage 5 presentStateIsNotForTheIntermediary.respected ++ courseOfAmfDeed 6 presentStateGoesToTheThirdParty.respected ++
    courseOfAmfMessage 7 answerMayHaveAnExpiry.respected ++ courseOfAmfMessage 8 changedExpiryIsAnswered.respected ++ courseOfAmfDeed 9 eventExpiryTimesAreSpread.respected ++
    courseOfAmfMessage 10 mutingSettingsMayBeTold.respected ++ courseOfAmfMessage 11 unservedUeIsRefused.respected ++ courseOfAmfMessage 12 mutingInstructionsMayBeRefused.respected ++
    courseOfAmfMessage 13 mutingSettingsNeedTheirFeature.respected ++ courseOfAmfMessage 14 refusalOfASubscriptionIsTrue.respected ++
    courseOfAmfMessage 15 failedEventRequestHasAListedCode.respected ++ courseOfAmfMessage 16 failedEventRequestIsExplained.respected
  together := Or.inr (by decide +kernel)

def eventHandlingSubject : Subject where
  title := "5G AMF procedures: what the AMF does with a subscription to events"
  members := [⟨singleReportIsNotRepeated.watch⟩, ⟨presentLocationIsNotified.watch⟩, ⟨lastKnownLocationShowsItsAge.watch⟩, ⟨sampleOfTheUesIsReported.watch⟩, ⟨otherUesAreNotReported.watch⟩,
    ⟨mutedEventsAreStored.watch⟩, ⟨mutingInstructionsShouldBeWeighed.watch⟩, ⟨synchronizedSubscriptionsAreMarked.watch⟩, ⟨conflictingSubscriptionIsTerminated.watch⟩,
    ⟨conflictIsTheReasonGiven.watch⟩, ⟨excludedMembersAreNotFollowed.watch⟩]
  scenario := courseOfAmfDeed 1 singleReportIsNotRepeated.respected ++ courseOfAmfDeed 2 presentLocationIsNotified.respected ++ courseOfAmfMessage 3 lastKnownLocationShowsItsAge.respected ++
    courseOfAmfDeed 4 sampleOfTheUesIsReported.respected ++ courseOfAmfDeed 5 otherUesAreNotReported.respected ++ courseOfAmfDeed 6 mutedEventsAreStored.respected ++
    courseOfAmfDeed 7 mutingInstructionsShouldBeWeighed.respected ++ courseOfAmfDeed 8 synchronizedSubscriptionsAreMarked.respected ++
    courseOfAmfDeed 9 conflictingSubscriptionIsTerminated.respected ++ courseOfAmfMessage 10 conflictIsTheReasonGiven.respected ++ courseOfAmfDeed 11 excludedMembersAreNotFollowed.respected
  together := Or.inr (by decide +kernel)

def eventNoticeSubject : Subject where
  title := "5G AMF procedures: notification of events"
  members := [⟨eventNoticesHaveTheirOccasions.watch⟩, ⟨unaskedTerminationIsNotTold.watch⟩, ⟨eventNoticeHasItsContent.watch⟩, ⟨referenceIdentityIsInTheReport.watch⟩,
    ⟨addedSubscriptionTellsItsExpiry.watch⟩, ⟨simpleNoticesAreAcknowledged.watch⟩, ⟨simpleAcknowledgementHasNoContent.watch⟩, ⟨refusedSimpleNoticeHasAnErrorCode.watch⟩,
    ⟨refusedSimpleNoticeShouldBeExplained.watch⟩, ⟨unknownSubscriptionShouldEnd.watch⟩, ⟨intermediaryLearnsOfTheEnd.watch⟩]
  scenario := courseOfAmfDeed 1 eventNoticesHaveTheirOccasions.respected ++ courseOfAmfDeed 2 unaskedTerminationIsNotTold.respected ++ courseOfAmfMessage 3 eventNoticeHasItsContent.respected ++
    courseOfAmfMessage 4 referenceIdentityIsInTheReport.respected ++ courseOfAmfMessage 5 addedSubscriptionTellsItsExpiry.respected ++ courseOfAmfMessage 6 simpleNoticesAreAcknowledged.respected ++
    courseOfAmfMessage 7 simpleAcknowledgementHasNoContent.respected ++ courseOfAmfMessage 8 refusedSimpleNoticeHasAnErrorCode.respected ++
    courseOfAmfMessage 9 refusedSimpleNoticeShouldBeExplained.respected ++ courseOfAmfDeed 10 unknownSubscriptionShouldEnd.respected ++ courseOfAmfDeed 11 intermediaryLearnsOfTheEnd.respected
  together := Or.inr (by decide +kernel)

def eventSynchronizationSubject : Subject where
  title := "5G AMF procedures: synchronization of subscriptions with the UDM"
  members := [⟨synchronizationMayBeStarted.watch⟩, ⟨synchronizationNeedsItsFeature.watch⟩, ⟨synchronizationHasItsInformation.watch⟩, ⟨synchronizationAloneHasNoReport.watch⟩,
    ⟨synchronizedSubscriptionIsDescribed.watch⟩, ⟨oldSubscriptionUriMayBeTold.watch⟩, ⟨unchangedSubscriptionHasNoOldUri.watch⟩, ⟨onlySynchronizedSubscriptionsAreTold.watch⟩,
    ⟨udmBringsSubscriptionsInLine.watch⟩, ⟨udmMayBeAskedToSubscribeAgain.watch⟩]
  scenario := courseOfAmfDeed 1 synchronizationMayBeStarted.respected ++ courseOfAmfDeed 2 synchronizationNeedsItsFeature.respected ++ courseOfAmfMessage 3 synchronizationHasItsInformation.respected ++
    courseOfAmfMessage 4 synchronizationAloneHasNoReport.respected ++ courseOfAmfMessage 5 synchronizedSubscriptionIsDescribed.respected ++
    courseOfAmfMessage 6 oldSubscriptionUriMayBeTold.respected ++ courseOfAmfMessage 7 unchangedSubscriptionHasNoOldUri.respected ++
    courseOfAmfDeed 8 onlySynchronizedSubscriptionsAreTold.respected ++ courseOfAmfDeed 9 udmBringsSubscriptionsInLine.respected ++ courseOfAmfDeed 10 udmMayBeAskedToSubscribeAgain.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
