import FiveG.Sbi.BindingUse

/-! The rules on indirect communication, on the use of bindings and of annexes A and B (29.500 6.10, 6.12, A, B), gathered with a course of events that puts them all to work. -/
namespace FiveG.Sbi
open FiveG.Gtpu (say)

def indirectRoutingMessageScenario : List Event := List.flatten
  [courseOfMessage 1 uriIsThatOfTheHop.respected, courseOfMessage 2 unknownTargetHasThePseudoPath.respected, courseOfMessage 3 pseudoPathIsReplaced.respected,
   courseOfMessage 4 schemeAllowsTheAuthority.respected, courseOfMessage 5 scpAddressHasItsForm.respected, courseOfMessage 6 scpAddressMayHaveMore.respected,
   courseOfMessage 7 targetIsGivenToTheScp.respected, courseOfMessage 8 scpSelectsForTheNextScp.respected, courseOfMessage 9 unchangedTargetIsForwarded.respected,
   courseOfMessage 10 callbackPrefixIsNotGuessed.respected, courseOfMessage 11 targetHeaderEndsAtTheScp.respected, courseOfMessage 12 cacheKeyEndsAtTheScp.respected,
   courseOfMessage 13 cacheableRequestHasTheKey.respected, courseOfMessage 14 cacheKeyFollowsTheApiRoot.respected, courseOfMessage 15 noConnectThroughAnScp.respected,
   courseOfMessage 16 eachHopIsTheRightOne.respected, courseOfMessage 17 interceptedRequestIsPlain.respected]

def indirectRoutingMessageSubject : Subject where
  title := "5G services: messages about routing through SCPs"
  members := [⟨uriIsThatOfTheHop.watch⟩, ⟨unknownTargetHasThePseudoPath.watch⟩, ⟨pseudoPathIsReplaced.watch⟩, ⟨schemeAllowsTheAuthority.watch⟩, ⟨scpAddressHasItsForm.watch⟩,
    ⟨scpAddressMayHaveMore.watch⟩, ⟨targetIsGivenToTheScp.watch⟩, ⟨scpSelectsForTheNextScp.watch⟩, ⟨unchangedTargetIsForwarded.watch⟩, ⟨callbackPrefixIsNotGuessed.watch⟩,
    ⟨targetHeaderEndsAtTheScp.watch⟩, ⟨cacheKeyEndsAtTheScp.watch⟩, ⟨cacheableRequestHasTheKey.watch⟩, ⟨cacheKeyFollowsTheApiRoot.watch⟩, ⟨noConnectThroughAnScp.watch⟩,
    ⟨eachHopIsTheRightOne.watch⟩, ⟨interceptedRequestIsPlain.watch⟩]
  scenario := indirectRoutingMessageScenario
  together := Or.inr (by decide +kernel)

def indirectRoutingDecisionScenario : List Event := List.flatten
  [courseOf 1 missingPrefixIsEmpty.respected, courseOf 2 unknownScpMayDiscover.respected, courseOf 3 indirectIsAsSecure.respected,
   courseOf 4 colocatedScpMayUseHttp.respected, courseOf 5 pathMayHaveSeveralScps.respected, courseOf 6 generalRoutingAppliesToo.respected,
   courseOf 7 tlsNeedsTheKnownScpRouting.respected, courseOf 8 knownScpRoutingMayDoWithoutTls.respected, courseOf 9 interceptionIsWithoutTls.respected,
   courseOf 10 interceptedClientAddressesTheTarget.respected, courseOf 11 eachHopHasItsConnections.respected, courseOf 12 connectionsAreManagedAsUsual.respected,
   courseOf 13 cachesMayUseTheKey.respected, courseOf 14 callbackTypesIgnoreCase.respected]

def indirectRoutingDecisionSubject : Subject where
  title := "5G services: decisions about routing through SCPs"
  members := [⟨missingPrefixIsEmpty.watch⟩, ⟨unknownScpMayDiscover.watch⟩, ⟨indirectIsAsSecure.watch⟩, ⟨colocatedScpMayUseHttp.watch⟩, ⟨pathMayHaveSeveralScps.watch⟩,
    ⟨generalRoutingAppliesToo.watch⟩, ⟨tlsNeedsTheKnownScpRouting.watch⟩, ⟨knownScpRoutingMayDoWithoutTls.watch⟩, ⟨interceptionIsWithoutTls.watch⟩, ⟨interceptedClientAddressesTheTarget.watch⟩,
    ⟨eachHopHasItsConnections.watch⟩, ⟨connectionsAreManagedAsUsual.watch⟩, ⟨cachesMayUseTheKey.watch⟩, ⟨callbackTypesIgnoreCase.watch⟩]
  scenario := indirectRoutingDecisionScenario
  together := Or.inr (by decide +kernel)

def indirectSelectionMessageScenario : List Event := List.flatten
  [courseOfMessage 1 consumerGivesTheFactors.respected, courseOfMessage 2 defaultNotificationIsDescribed.respected, courseOfMessage 3 usualFactorsAreGiven.respected,
   courseOfMessage 4 moreMayBeGiven.respected, courseOfMessage 5 requestedServiceIsFirst.respected, courseOfMessage 6 preferredVersionIsThatOfTheUri.respected,
   courseOfMessage 7 factorsGoOnToTheNextScp.respected, courseOfMessage 8 accessScopeIsGiven.respected, courseOfMessage 9 networksAreNamed.respected,
   courseOfMessage 10 servedNetworkIsNamed.respected, courseOfMessage 11 setOrInstanceIsSelectedAtTheSource.respected, courseOfMessage 12 callbackHeaderHasTheVersion.respected,
   courseOfMessage 13 callbackPrefixIsPassedOn.respected, courseOfMessage 14 otherScopesMayBeGiven.respected, courseOfMessage 15 assertionMayBeGiven.respected]

def indirectSelectionMessageSubject : Subject where
  title := "5G services: messages about selection by SCPs"
  members := [⟨consumerGivesTheFactors.watch⟩, ⟨defaultNotificationIsDescribed.watch⟩, ⟨usualFactorsAreGiven.watch⟩, ⟨moreMayBeGiven.watch⟩, ⟨requestedServiceIsFirst.watch⟩,
    ⟨preferredVersionIsThatOfTheUri.watch⟩, ⟨factorsGoOnToTheNextScp.watch⟩, ⟨accessScopeIsGiven.watch⟩, ⟨networksAreNamed.watch⟩, ⟨servedNetworkIsNamed.watch⟩,
    ⟨setOrInstanceIsSelectedAtTheSource.watch⟩, ⟨callbackHeaderHasTheVersion.watch⟩, ⟨callbackPrefixIsPassedOn.watch⟩, ⟨otherScopesMayBeGiven.watch⟩, ⟨assertionMayBeGiven.watch⟩]
  scenario := indirectSelectionMessageScenario
  together := Or.inr (by decide +kernel)

def indirectSelectionDecisionScenario : List Event := List.flatten
  [courseOf 1 scpMaySelectTheInstance.respected, courseOf 2 nextScpMaySelect.respected, courseOf 3 missingTargetIsSelected.respected,
   courseOf 4 indicatedNrfIsUsed.respected, courseOf 5 scpMaySelectWithoutNrf.respected, courseOf 6 unsupportedFactorGoesToTheNrf.respected,
   courseOf 7 unsupportedFactorMayBeRefused.respected, courseOf 8 selectedInstanceHasTheVersion.respected, courseOf 9 defaultSubscriptionsMayBeRegistered.respected,
   courseOf 10 notificationTypesMayBeConfigured.respected, courseOf 11 defaultSubscriptionsMayBeDiscovered.respected, courseOf 12 endpointIsFoundByTheFactors.respected,
   courseOf 13 defaultTargetMayBeReselected.respected, courseOf 14 producerMayUseTheDefaultBinding.respected, courseOf 15 scpUsesTheBindingOrTheFactors.respected,
   courseOf 16 newEndpointIsFetched.respected, courseOf 17 consumerDiscoversAndSelects.respected, courseOf 18 featuresAreNegotiatedAsUsual.respected,
   courseOf 19 callbackHeaderMarksCallbacks.respected]

def indirectSelectionDecisionSubject : Subject where
  title := "5G services: decisions about selection by SCPs"
  members := [⟨scpMaySelectTheInstance.watch⟩, ⟨nextScpMaySelect.watch⟩, ⟨missingTargetIsSelected.watch⟩, ⟨indicatedNrfIsUsed.watch⟩, ⟨scpMaySelectWithoutNrf.watch⟩,
    ⟨unsupportedFactorGoesToTheNrf.watch⟩, ⟨unsupportedFactorMayBeRefused.watch⟩, ⟨selectedInstanceHasTheVersion.watch⟩, ⟨defaultSubscriptionsMayBeRegistered.watch⟩, ⟨notificationTypesMayBeConfigured.watch⟩,
    ⟨defaultSubscriptionsMayBeDiscovered.watch⟩, ⟨endpointIsFoundByTheFactors.watch⟩, ⟨defaultTargetMayBeReselected.watch⟩, ⟨producerMayUseTheDefaultBinding.watch⟩, ⟨scpUsesTheBindingOrTheFactors.watch⟩,
    ⟨newEndpointIsFetched.watch⟩, ⟨consumerDiscoversAndSelects.watch⟩, ⟨featuresAreNegotiatedAsUsual.watch⟩, ⟨callbackHeaderMarksCallbacks.watch⟩]
  scenario := indirectSelectionDecisionScenario
  together := Or.inr (by decide +kernel)

def indirectAnswersMessageScenario : List Event := List.flatten
  [courseOfMessage 1 producerIsNamed.respected, courseOfMessage 2 producerIsNamedInDetail.respected, courseOfMessage 3 groupIsNamed.respected,
   courseOfMessage 4 onlyTryIsNamed.respected, courseOfMessage 5 namesAreForwardedAsTheyAre.respected, courseOfMessage 6 alternateChfMayBeNamed.respected,
   courseOfMessage 7 locationIsMadeAbsolute.respected, courseOfMessage 8 newTargetIsTold.respected, courseOfMessage 9 retransmissionIsTold.respected,
   courseOfMessage 10 noRetransmissionMayBeTold.respected, courseOfMessage 11 responseInfoIsForwarded.respected, courseOfMessage 12 failureGetsItsRejection.respected,
   courseOfMessage 13 refusedFactorIsNamed.respected, courseOfMessage 14 rejectingRelayIsNamed.respected, courseOfMessage 15 tokenErrorIsPassedOn.respected,
   courseOfMessage 16 tokenRequestMayBeShown.respected, courseOfMessage 17 versionsMayBeTold.respected, courseOfMessage 18 noMatchMayBeExplained.respected,
   courseOfMessage 19 redirectionGivesTheTarget.respected, courseOfMessage 20 newInstanceIsNamed.respected]

def indirectAnswersMessageSubject : Subject where
  title := "5G services: messages about responses through SCPs"
  members := [⟨producerIsNamed.watch⟩, ⟨producerIsNamedInDetail.watch⟩, ⟨groupIsNamed.watch⟩, ⟨onlyTryIsNamed.watch⟩, ⟨namesAreForwardedAsTheyAre.watch⟩,
    ⟨alternateChfMayBeNamed.watch⟩, ⟨locationIsMadeAbsolute.watch⟩, ⟨newTargetIsTold.watch⟩, ⟨retransmissionIsTold.watch⟩, ⟨noRetransmissionMayBeTold.watch⟩,
    ⟨responseInfoIsForwarded.watch⟩, ⟨failureGetsItsRejection.watch⟩, ⟨refusedFactorIsNamed.watch⟩, ⟨rejectingRelayIsNamed.watch⟩, ⟨tokenErrorIsPassedOn.watch⟩,
    ⟨tokenRequestMayBeShown.watch⟩, ⟨versionsMayBeTold.watch⟩, ⟨noMatchMayBeExplained.watch⟩, ⟨redirectionGivesTheTarget.watch⟩, ⟨newInstanceIsNamed.watch⟩]
  scenario := indirectAnswersMessageScenario
  together := Or.inr (by decide +kernel)

def indirectAnswersMessageMoreScenario : List Event := List.flatten
  [courseOfMessage 1 newServiceInstanceMayBeNamed.respected, courseOfMessage 2 relayRedirectionIsComplete.respected, courseOfMessage 3 hopLimitIsSet.respected,
   courseOfMessage 4 hopsAreCounted.respected, courseOfMessage 5 tokenMayBeReturned.respected]

def indirectAnswersMessageMoreSubject : Subject where
  title := "5G services: messages about responses through SCPs, continued"
  members := [⟨newServiceInstanceMayBeNamed.watch⟩, ⟨relayRedirectionIsComplete.watch⟩, ⟨hopLimitIsSet.watch⟩, ⟨hopsAreCounted.watch⟩, ⟨tokenMayBeReturned.watch⟩]
  scenario := indirectAnswersMessageMoreScenario
  together := Or.inr (by decide +kernel)

def indirectAnswersDecisionScenario : List Event := List.flatten
  [courseOf 1 clientCanTellWhereItFailed.respected, courseOf 2 refusedRequestMayGoElsewhere.respected, courseOf 3 noRetryMeansNowhere.respected,
   courseOf 4 noRetryIsObeyed.respected, courseOf 5 clientCanTellIfTheScpRetried.respected, courseOf 6 retransmissionInfoMayDecide.respected,
   courseOf 7 serverHeaderNamesTheOrigin.respected, courseOf 8 viaHeaderExcludesTheRelay.respected, courseOf 9 seppKeepsCodesAndErrors.respected,
   courseOf 10 redirectedRequestIsSentAgain.respected, courseOf 11 newPathIsToldToTheClient.respected, courseOf 12 scpMayFollowTheRedirection.respected,
   courseOf 13 pathChangeIsNotFollowed.respected, courseOf 14 indicatedRelayIsTaken.respected, courseOf 15 locationOfTheRelayIsIgnored.respected,
   courseOf 16 apiRootOfTheRelayIsUsed.respected, courseOf 17 viaIsCheckedForLoops.respected, courseOf 18 hopsAreChecked.respected]

def indirectAnswersDecisionSubject : Subject where
  title := "5G services: decisions about responses through SCPs"
  members := [⟨clientCanTellWhereItFailed.watch⟩, ⟨refusedRequestMayGoElsewhere.watch⟩, ⟨noRetryMeansNowhere.watch⟩, ⟨noRetryIsObeyed.watch⟩, ⟨clientCanTellIfTheScpRetried.watch⟩,
    ⟨retransmissionInfoMayDecide.watch⟩, ⟨serverHeaderNamesTheOrigin.watch⟩, ⟨viaHeaderExcludesTheRelay.watch⟩, ⟨seppKeepsCodesAndErrors.watch⟩, ⟨redirectedRequestIsSentAgain.watch⟩,
    ⟨newPathIsToldToTheClient.watch⟩, ⟨scpMayFollowTheRedirection.watch⟩, ⟨pathChangeIsNotFollowed.watch⟩, ⟨indicatedRelayIsTaken.watch⟩, ⟨locationOfTheRelayIsIgnored.watch⟩,
    ⟨apiRootOfTheRelayIsUsed.watch⟩, ⟨viaIsCheckedForLoops.watch⟩, ⟨hopsAreChecked.watch⟩]
  scenario := indirectAnswersDecisionScenario
  together := Or.inr (by decide +kernel)

def indirectAuthorizationDecisionScenario : List Event := List.flatten
  [courseOf 1 authorizationFollows33501.respected, courseOf 2 validTokenIsReused.respected, courseOf 3 tokenValidityIsDefined.respected,
   courseOf 4 scopeHeaderGivesTheScope.respected, courseOf 5 producerProfileMayGiveTheScope.respected, courseOf 6 scopesMayBeIntersected.respected,
   courseOf 7 otherScopesMayBeRequested.respected, courseOf 8 availableTokenIsReused.respected, courseOf 9 partialTokenMaySuffice.respected,
   courseOf 10 missingScopeNeedsANewToken.respected, courseOf 11 targetScpRequestsTheToken.respected, courseOf 12 nrfGrantsWhatIsAllowed.respected,
   courseOf 13 allowedScopeIsIndicated.respected, courseOf 14 otherScopesAreNotNeeded.respected, courseOf 15 returnedTokenIsKept.respected,
   courseOf 16 refusalIsForwarded.respected, courseOf 17 refusedTokenIsDeleted.respected, courseOf 18 consumerMayRepeatOtherwise.respected,
   courseOf 19 refusedTokenIsNotSentAgain.respected, courseOf 20 scpMayTryANewToken.respected, courseOf 21 scpFetchesTheMissingToken.respected,
   courseOf 22 errorGuidesTheNewToken.respected, courseOf 23 tokenIsForTheWholeSet.respected, courseOf 24 sourceScpAddsTheToken.respected]

def indirectAuthorizationDecisionSubject : Subject where
  title := "5G services: decisions about authorization through SCPs"
  members := [⟨authorizationFollows33501.watch⟩, ⟨validTokenIsReused.watch⟩, ⟨tokenValidityIsDefined.watch⟩, ⟨scopeHeaderGivesTheScope.watch⟩, ⟨producerProfileMayGiveTheScope.watch⟩,
    ⟨scopesMayBeIntersected.watch⟩, ⟨otherScopesMayBeRequested.watch⟩, ⟨availableTokenIsReused.watch⟩, ⟨partialTokenMaySuffice.watch⟩, ⟨missingScopeNeedsANewToken.watch⟩,
    ⟨targetScpRequestsTheToken.watch⟩, ⟨nrfGrantsWhatIsAllowed.watch⟩, ⟨allowedScopeIsIndicated.watch⟩, ⟨otherScopesAreNotNeeded.watch⟩, ⟨returnedTokenIsKept.watch⟩,
    ⟨refusalIsForwarded.watch⟩, ⟨refusedTokenIsDeleted.watch⟩, ⟨consumerMayRepeatOtherwise.watch⟩, ⟨refusedTokenIsNotSentAgain.watch⟩, ⟨scpMayTryANewToken.watch⟩,
    ⟨scpFetchesTheMissingToken.watch⟩, ⟨errorGuidesTheNewToken.watch⟩, ⟨tokenIsForTheWholeSet.watch⟩, ⟨sourceScpAddsTheToken.watch⟩]
  scenario := indirectAuthorizationDecisionScenario
  together := Or.inr (by decide +kernel)

def indirectPlmnsMessageScenario : List Event := List.flatten
  [courseOfMessage 1 targetScpIsGivenToTheSepp.respected, courseOfMessage 2 unselectedTargetIsNotGiven.respected, courseOfMessage 3 unaddressedRequestBetweenSepps.respected,
   courseOfMessage 4 indicatedScpReceivesTheRequest.respected, courseOfMessage 5 unaddressedRequestGoesToAnScp.respected, courseOfMessage 6 reselectableRequestGoesToAnScp.respected,
   courseOfMessage 7 addressedRequestMayGoToAnScp.respected, courseOfMessage 8 targetGoesWithTheRequest.respected, courseOfMessage 9 authorizationCrossesTheScp.respected]

def indirectPlmnsMessageSubject : Subject where
  title := "5G services: messages about indirect communication between PLMNs"
  members := [⟨targetScpIsGivenToTheSepp.watch⟩, ⟨unselectedTargetIsNotGiven.watch⟩, ⟨unaddressedRequestBetweenSepps.watch⟩, ⟨indicatedScpReceivesTheRequest.watch⟩, ⟨unaddressedRequestGoesToAnScp.watch⟩,
    ⟨reselectableRequestGoesToAnScp.watch⟩, ⟨addressedRequestMayGoToAnScp.watch⟩, ⟨targetGoesWithTheRequest.watch⟩, ⟨authorizationCrossesTheScp.watch⟩]
  scenario := indirectPlmnsMessageScenario
  together := Or.inr (by decide +kernel)

def indirectPlmnsDecisionScenario : List Event := List.flatten
  [courseOf 1 targetScpMayReselectInTheSet.respected, courseOf 2 selectionRulesApplyAcrossPlmns.respected, courseOf 3 authorizationRulesApplyAcrossPlmns.respected,
   courseOf 4 sourcePlmnRoutesAsUsual.respected, courseOf 5 relaysActAsScpAndNextScp.respected, courseOf 6 seppFitsTheTargetNetwork.respected,
   courseOf 7 otherScpIsTaken.respected, courseOf 8 lastHopIsRoutedAsUsual.respected, courseOf 9 selectedTargetGoesAsAcrossPlmns.respected]

def indirectPlmnsDecisionSubject : Subject where
  title := "5G services: decisions about indirect communication between PLMNs"
  members := [⟨targetScpMayReselectInTheSet.watch⟩, ⟨selectionRulesApplyAcrossPlmns.watch⟩, ⟨authorizationRulesApplyAcrossPlmns.watch⟩, ⟨sourcePlmnRoutesAsUsual.watch⟩, ⟨relaysActAsScpAndNextScp.watch⟩,
    ⟨seppFitsTheTargetNetwork.watch⟩, ⟨otherScpIsTaken.watch⟩, ⟨lastHopIsRoutedAsUsual.watch⟩, ⟨selectedTargetGoesAsAcrossPlmns.watch⟩]
  scenario := indirectPlmnsDecisionScenario
  together := Or.inr (by decide +kernel)

def bindingUseMessageScenario : List Event := List.flatten
  [courseOfMessage 1 bindingMayBeGiven.respected, courseOfMessage 2 otherServiceBindingMayBeGiven.respected, courseOfMessage 3 servicesMayBeNamed.respected,
   courseOfMessage 4 scopeTellsTheUse.respected, courseOfMessage 5 severalBindingsMayBeGiven.respected, courseOfMessage 6 routingBindingIsForRequests.respected,
   courseOfMessage 7 subscriptionMayBeRouted.respected, courseOfMessage 8 storedBindingRoutesTheRequest.respected, courseOfMessage 9 scpHandlesTheRoutingBinding.respected,
   courseOfMessage 10 oneInstanceHasNoBinding.respected, courseOfMessage 11 differentSetsAreNamed.respected, courseOfMessage 12 groupIsSaid.respected,
   courseOfMessage 13 groupMayHaveAnIdentifier.respected, courseOfMessage 14 updateMayNameItsContexts.respected, courseOfMessage 15 subscriptionMayRestrictUpdates.respected,
   courseOfMessage 16 sourceBindingIsKept.respected, courseOfMessage 17 sourceBindingIsForwarded.respected, courseOfMessage 18 receiverMayBeGiven.respected,
   courseOfMessage 19 listedCallbackHasItsValue.respected, courseOfMessage 20 otherCallbackIsBuilt.respected]

def bindingUseMessageSubject : Subject where
  title := "5G services: messages about use of bindings"
  members := [⟨bindingMayBeGiven.watch⟩, ⟨otherServiceBindingMayBeGiven.watch⟩, ⟨servicesMayBeNamed.watch⟩, ⟨scopeTellsTheUse.watch⟩, ⟨severalBindingsMayBeGiven.watch⟩,
    ⟨routingBindingIsForRequests.watch⟩, ⟨subscriptionMayBeRouted.watch⟩, ⟨storedBindingRoutesTheRequest.watch⟩, ⟨scpHandlesTheRoutingBinding.watch⟩, ⟨oneInstanceHasNoBinding.watch⟩,
    ⟨differentSetsAreNamed.watch⟩, ⟨groupIsSaid.watch⟩, ⟨groupMayHaveAnIdentifier.watch⟩, ⟨updateMayNameItsContexts.watch⟩, ⟨subscriptionMayRestrictUpdates.watch⟩,
    ⟨sourceBindingIsKept.watch⟩, ⟨sourceBindingIsForwarded.watch⟩, ⟨receiverMayBeGiven.watch⟩, ⟨listedCallbackHasItsValue.watch⟩, ⟨otherCallbackIsBuilt.watch⟩]
  scenario := bindingUseMessageScenario
  together := Or.inr (by decide +kernel)

def bindingUseDecisionScenario : List Event := List.flatten
  [courseOf 1 bindingIsStored.respected, courseOf 2 silenceKeepsTheBinding.respected, courseOf 3 changedOwnerEndsTheBinding.respected,
   courseOf 4 receivedUriComesFirst.respected, courseOf 5 boundAlternativeMayBeTaken.respected, courseOf 6 boundEntityIsPreferred.respected,
   courseOf 7 unboundResourceIsExclusive.respected, courseOf 8 contextsMayShareABinding.respected, courseOf 9 groupMayBeUpdatedEverywhere.respected,
   courseOf 10 bindingGuidesTheSelection.respected, courseOf 11 otherServiceUsesTheBinding.respected, courseOf 12 profileMayHaveTheBinding.respected,
   courseOf 13 profileBindingIsFetched.respected, courseOf 14 profileBindingIsKeptUpToDate.respected, courseOf 15 notificationsFollowTheBinding.respected,
   courseOf 16 endpointIsLookedUpAtItsLevel.respected, courseOf 17 otherUriIsDerivedAsUsual.respected, courseOf 18 oneBindingForResourceAndSubscription.respected,
   courseOf 19 callbacksAreBoundLikeNotifications.respected, courseOf 20 alternativeUriIsKept.respected]

def bindingUseDecisionSubject : Subject where
  title := "5G services: decisions about use of bindings"
  members := [⟨bindingIsStored.watch⟩, ⟨silenceKeepsTheBinding.watch⟩, ⟨changedOwnerEndsTheBinding.watch⟩, ⟨receivedUriComesFirst.watch⟩, ⟨boundAlternativeMayBeTaken.watch⟩,
    ⟨boundEntityIsPreferred.watch⟩, ⟨unboundResourceIsExclusive.watch⟩, ⟨contextsMayShareABinding.watch⟩, ⟨groupMayBeUpdatedEverywhere.watch⟩, ⟨bindingGuidesTheSelection.watch⟩,
    ⟨otherServiceUsesTheBinding.watch⟩, ⟨profileMayHaveTheBinding.watch⟩, ⟨profileBindingIsFetched.watch⟩, ⟨profileBindingIsKeptUpToDate.watch⟩, ⟨notificationsFollowTheBinding.watch⟩,
    ⟨endpointIsLookedUpAtItsLevel.watch⟩, ⟨otherUriIsDerivedAsUsual.watch⟩, ⟨oneBindingForResourceAndSubscription.watch⟩, ⟨callbacksAreBoundLikeNotifications.watch⟩, ⟨alternativeUriIsKept.watch⟩]
  scenario := bindingUseDecisionScenario
  together := Or.inr (by decide +kernel)

def fallbackScenario : List Event := say 10 10 "Node 1" (SbiAct.configured {}) :: say 11 11 "Node 1" (SbiAct.fallsBack fallbackFollowsTheOrder.respected.signalled fallbackFollowsTheOrder.respected.available fallbackFollowsTheOrder.respected.chosen) ::
  [say 12 12 "Node 1" (SbiAct.throttles 150 5 [200, 201, 503, 404, 503] 3 84), say 13 13 "Node 2" (SbiAct.configured anScp), say 14 14 "Node 2" (SbiAct.can (.processesHeader "3gpp-sbi-discovery-snssais" true) true)] ++
  courseOfMessage 5 bindingMayBeGiven.respected ++ courseOfMessage 6 ({ sent := relayedErrorNamesTheRelay.respected.sent } : About "Via header of an SCP")

def fallbackSubject : Subject where
  title := "5G services: order of the binding entities, throttling by the client, and what SCPs support and forward"
  members := [⟨fallbackFollowsTheOrder.watch⟩, ⟨acceptsAreCounted.watch⟩, ⟨throttlingStartsAtItsPoint.watch⟩, ⟨rejectionMayFollowTheFormula.watch⟩,
    ⟨bindingHasLevelAndEntity.watch⟩, ⟨scpSupportsTheFactors.watch⟩, ⟨relayedErrorNamesTheRelay.watch⟩]
  scenario := fallbackScenario
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
