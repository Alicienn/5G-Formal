import FiveG.Amf.ProceduresContext

/-! The subjects of the rules of `FiveG/Amf/ProceduresContext.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def contextOperationsSubject : Subject where
  title := "5G AMF procedures: operations on the context of a UE"
  members := [⟨contextOperationsHaveTheirOccasion.watch⟩, ⟨contextRequestsHaveTheirMethodAndUri.watch⟩, ⟨registrationNamesTheUeAsItsTargetKnowsIt.watch⟩, ⟨contextRequestsHaveTheirContent.watch⟩,
    ⟨registrationIsToldToTheSource.watch⟩, ⟨validatedUeNeedsNoRegistrationRequest.watch⟩]
  scenario := courseOfAmfDeed 1 contextOperationsHaveTheirOccasion.respected ++ courseOfAmfMessage 2 contextRequestsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 registrationNamesTheUeAsItsTargetKnowsIt.respected ++ courseOfAmfMessage 4 contextRequestsHaveTheirContent.respected ++
    courseOfAmfMessage 5 registrationIsToldToTheSource.respected ++ courseOfAmfMessage 6 validatedUeNeedsNoRegistrationRequest.respected
  together := Or.inr (by decide +kernel)

def contextAnswersSubject : Subject where
  title := "5G AMF procedures: answers about the context of a UE"
  members := [⟨contextSuccessHasItsCode.watch⟩, ⟨contextAnswersHaveTheirContent.watch⟩, ⟨releasedContextHasAnEmptyAnswer.watch⟩, ⟨contextFailureHasAListedCode.watch⟩, ⟨contextFailureIsExplained.watch⟩,
    ⟨failedHandoverHasItsCause.watch⟩, ⟨refusedHandoverTellsWhatTheRanSaid.watch⟩]
  scenario := courseOfAmfMessage 1 contextSuccessHasItsCode.respected ++ courseOfAmfMessage 2 contextAnswersHaveTheirContent.respected ++ courseOfAmfMessage 3 releasedContextHasAnEmptyAnswer.respected ++
    courseOfAmfMessage 4 contextFailureHasAListedCode.respected ++ courseOfAmfMessage 5 contextFailureIsExplained.respected ++ courseOfAmfMessage 6 failedHandoverHasItsCause.respected ++
    courseOfAmfMessage 7 refusedHandoverTellsWhatTheRanSaid.respected
  together := Or.inr (by decide +kernel)

def contextContentSubject : Subject where
  title := "5G AMF procedures: what the context of a UE contains"
  members := [⟨contextHasItsTraceData.watch⟩, ⟨contextHasItsSubscriptions.watch⟩, ⟨contextHasItsPolicies.watch⟩, ⟨contextHasItsOnboardingAndTimers.watch⟩, ⟨srvccDataAreInTheRequest.watch⟩,
    ⟨policyInformationIsStored.watch⟩, ⟨askedAccessHasNoSessionsAtInitialRegistration.watch⟩, ⟨contextMovesWithItsParts.watch⟩, ⟨theSupiMayBeAllThatIsGiven.watch⟩,
    ⟨moreThanTheSupiIsGiven.watch⟩, ⟨validatedContextHasNoSeaf.watch⟩, ⟨validatedUeIsNotCheckedAgain.watch⟩]
  scenario := courseOfAmfMessage 1 contextHasItsTraceData.respected ++ courseOfAmfMessage 2 contextHasItsSubscriptions.respected ++ courseOfAmfMessage 3 contextHasItsPolicies.respected ++
    courseOfAmfMessage 4 contextHasItsOnboardingAndTimers.respected ++ courseOfAmfMessage 5 srvccDataAreInTheRequest.respected ++ courseOfAmfDeed 6 policyInformationIsStored.respected ++
    courseOfAmfMessage 7 askedAccessHasNoSessionsAtInitialRegistration.respected ++ courseOfAmfDeed 8 contextMovesWithItsParts.respected ++ courseOfAmfDeed 9 theSupiMayBeAllThatIsGiven.respected ++
    courseOfAmfDeed 10 moreThanTheSupiIsGiven.respected ++ courseOfAmfMessage 11 validatedContextHasNoSeaf.respected ++ courseOfAmfDeed 12 validatedUeIsNotCheckedAgain.respected
  together := Or.inr (by decide +kernel)

def movedSubscriptionsSubject : Subject where
  title := "5G AMF procedures: subscriptions and trace that move with a UE"
  members := [⟨traceGoesOn.watch⟩, ⟨analyticsMayBeTakenOver.watch⟩, ⟨analyticsNotTakenOverAreListed.watch⟩, ⟨unusedAnalyticsShouldEnd.watch⟩, ⟨unusedAnalyticsMayEnd.watch⟩,
    ⟨movedEventSubscriptionsAreCreated.watch⟩, ⟨groupIsNotSubscribedTwice.watch⟩, ⟨groupDetailsFitTheUe.watch⟩, ⟨eventsMayBeSynchronizedWithTheUdm.watch⟩,
    ⟨synchronizationNeedsTheFeature.watch⟩, ⟨groupSubscriptionOutlivesItsUes.watch⟩, ⟨movedSubscriptionsMayBeAuthorized.watch⟩, ⟨unauthorizedSubscriptionIsNotActive.watch⟩,
    ⟨unauthorizedSubscriptionIsReported.watch⟩]
  scenario := courseOfAmfDeed 1 traceGoesOn.respected ++ courseOfAmfDeed 2 analyticsMayBeTakenOver.respected ++ courseOfAmfMessage 3 analyticsNotTakenOverAreListed.respected ++
    courseOfAmfDeed 4 unusedAnalyticsShouldEnd.respected ++ courseOfAmfDeed 5 unusedAnalyticsMayEnd.respected ++ courseOfAmfDeed 6 movedEventSubscriptionsAreCreated.respected ++
    courseOfAmfDeed 7 groupIsNotSubscribedTwice.respected ++ courseOfAmfDeed 8 groupDetailsFitTheUe.respected ++ courseOfAmfDeed 9 eventsMayBeSynchronizedWithTheUdm.respected ++
    courseOfAmfDeed 10 synchronizationNeedsTheFeature.respected ++ courseOfAmfDeed 11 groupSubscriptionOutlivesItsUes.respected ++ courseOfAmfDeed 12 movedSubscriptionsMayBeAuthorized.respected ++
    courseOfAmfDeed 13 unauthorizedSubscriptionIsNotActive.respected ++ courseOfAmfDeed 14 unauthorizedSubscriptionIsReported.respected
  together := Or.inr (by decide +kernel)

def movedSessionsSubject : Subject where
  title := "5G AMF procedures: PDU sessions and timers of a UE that moves"
  members := [⟨unsupportedSessionsAreNotTransferred.watch⟩, ⟨unsupportedSessionsAreReleased.watch⟩, ⟨onboardedUeMayBeTimed.watch⟩, ⟨onlyOnboardedUesAreTimed.watch⟩,
    ⟨onboardingNeedsATargetThatSupportsIt.watch⟩, ⟨inactivityTimersShouldGoOn.watch⟩, ⟨registrationStatusIsTrue.watch⟩, ⟨registrationStatusNamesWhatEnds.watch⟩, ⟨newPcfIsTold.watch⟩,
    ⟨sourceFollowsTheStatus.watch⟩, ⟨sourceMayTakeItsTime.watch⟩, ⟨oldAmPolicyAssociationEnds.watch⟩]
  scenario := courseOfAmfDeed 1 unsupportedSessionsAreNotTransferred.respected ++ courseOfAmfDeed 2 unsupportedSessionsAreReleased.respected ++ courseOfAmfDeed 3 onboardedUeMayBeTimed.respected ++
    courseOfAmfDeed 4 onlyOnboardedUesAreTimed.respected ++ courseOfAmfDeed 5 onboardingNeedsATargetThatSupportsIt.respected ++ courseOfAmfDeed 6 inactivityTimersShouldGoOn.respected ++
    courseOfAmfMessage 7 registrationStatusIsTrue.respected ++ courseOfAmfMessage 8 registrationStatusNamesWhatEnds.respected ++ courseOfAmfMessage 9 newPcfIsTold.respected ++
    courseOfAmfDeed 10 sourceFollowsTheStatus.respected ++ courseOfAmfDeed 11 sourceMayTakeItsTime.respected ++ courseOfAmfDeed 12 oldAmPolicyAssociationEnds.respected
  together := Or.inr (by decide +kernel)

def relocatedContextSubject : Subject where
  title := "5G AMF procedures: context of a UE that is relocated"
  members := [⟨contextMayBeRelocated.watch⟩, ⟨relocationPassesOnWhatWasReceived.watch⟩, ⟨relocatedCreationKeepsNetworkAndFeatures.watch⟩, ⟨sliceMappingIsPassedOn.watch⟩,
    ⟨locationHasTheApiRootBetweenPlmns.watch⟩, ⟨relocatedContextIsAtTheTarget.watch⟩, ⟨targetAmfIsNamedToTheSource.watch⟩, ⟨relocationFromEpsHasItsSlicesAndTunnels.watch⟩,
    ⟨rejectedHandoverIsToldToTheMme.watch⟩]
  scenario := courseOfAmfDeed 1 contextMayBeRelocated.respected ++ courseOfAmfDeed 2 relocationPassesOnWhatWasReceived.respected ++ courseOfAmfMessage 3 relocatedCreationKeepsNetworkAndFeatures.respected ++
    courseOfAmfMessage 4 sliceMappingIsPassedOn.respected ++ courseOfAmfDeed 5 locationHasTheApiRootBetweenPlmns.respected ++ courseOfAmfMessage 6 relocatedContextIsAtTheTarget.respected ++
    courseOfAmfMessage 7 targetAmfIsNamedToTheSource.respected ++ courseOfAmfDeed 8 relocationFromEpsHasItsSlicesAndTunnels.respected ++ courseOfAmfDeed 9 rejectedHandoverIsToldToTheMme.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
