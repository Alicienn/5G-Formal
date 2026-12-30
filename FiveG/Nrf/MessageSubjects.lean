import FiveG.Nrf.Hierarchy
import FiveG.Nrf.Notifications

/-! The subjects of the NRF services (29.510 clause 5 and annex D): what is sent. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Nrf
open FiveG.Sbi

def requestsSubject : Subject where
  title := "5G NRF: requests"
  members := [⟨requestHasItsMethodAndPath.watch⟩, ⟨requestHasItsContent.watch⟩, ⟨identifiersAreUuids.watch⟩, ⟨identifiersAreInLowerCase.watch⟩, ⟨customInfoMayBeGiven.watch⟩, ⟨profileMayReferToSharedData.watch⟩,
    ⟨sharedDataNeedsItsFeature.watch⟩, ⟨nrfRegistersWithItsTypeAndServices.watch⟩, ⟨nrfMayRegisterItsTokenService.watch⟩, ⟨nrfMayTellWhomItServes.watch⟩, ⟨relaysHaveAnNfTypeAndIdentity.watch⟩, ⟨scpHasNoServices.watch⟩]
  scenario := nrfCourseOfMessage 1 requestHasItsMethodAndPath.respected ++ nrfCourseOfMessage 2 requestHasItsContent.respected ++ nrfCourseOfMessage 3 identifiersAreUuids.respected ++ nrfCourseOfMessage 4 identifiersAreInLowerCase.respected ++
    nrfCourseOfMessage 5 customInfoMayBeGiven.respected ++ nrfCourseOfMessage 6 profileMayReferToSharedData.respected ++ nrfCourseOfMessage 7 sharedDataNeedsItsFeature.respected ++ nrfCourseOfMessage 8
    nrfRegistersWithItsTypeAndServices.respected ++ nrfCourseOfMessage 9 nrfMayRegisterItsTokenService.respected ++ nrfCourseOfMessage 10 nrfMayTellWhomItServes.respected ++ nrfCourseOfMessage 11
    relaysHaveAnNfTypeAndIdentity.respected ++ nrfCourseOfMessage 12 scpHasNoServices.respected
  together := Or.inr (by decide +kernel)

def heartBeatsCanaryReleaseAndRequestsForSubscriptionsSubject : Subject where
  title := "5G NRF: heart-beats, Canary Release and requests for subscriptions"
  members := [⟨canaryIsRegisteredWithItsConditions.watch⟩, ⟨canaryMayBeAFlagOnly.watch⟩, ⟨canaryMayBeTheStatus.watch⟩, ⟨conditionsMayBeCombined.watch⟩, ⟨conditionsMayBeOfTheseKinds.watch⟩, ⟨entityTagIsSentBack.watch⟩,
    ⟨heartBeatHasNoPrecondition.watch⟩, ⟨heartBeatMayTellTheLoad.watch⟩, ⟨callbackUrisAreDistinct.watch⟩, ⟨acceptedEncodingsMayBeSaid.watch⟩, ⟨validityMayBeSuggested.watch⟩, ⟨monitoredAttributesMayBeListed.watch⟩,
    ⟨subscriptionMayNameItsNfs.watch⟩, ⟨subscriptionUriIsTheOneReceived.watch⟩]
  scenario := nrfCourseOfMessage 1 canaryIsRegisteredWithItsConditions.respected ++ nrfCourseOfMessage 2 canaryMayBeAFlagOnly.respected ++ nrfCourseOfMessage 3 canaryMayBeTheStatus.respected ++ nrfCourseOfMessage 4
    conditionsMayBeCombined.respected ++ nrfCourseOfMessage 5 conditionsMayBeOfTheseKinds.respected ++ nrfCourseOfMessage 6 entityTagIsSentBack.respected ++ nrfCourseOfMessage 7 heartBeatHasNoPrecondition.respected ++
    nrfCourseOfMessage 8 heartBeatMayTellTheLoad.respected ++ nrfCourseOfMessage 9 callbackUrisAreDistinct.respected ++ nrfCourseOfMessage 10 acceptedEncodingsMayBeSaid.respected ++ nrfCourseOfMessage 11
    validityMayBeSuggested.respected ++ nrfCourseOfMessage 12 monitoredAttributesMayBeListed.respected ++ nrfCourseOfMessage 13 subscriptionMayNameItsNfs.respected ++ nrfCourseOfMessage 14 subscriptionUriIsTheOneReceived.respected
  together := Or.inr (by decide +kernel)

def requestsForDiscoveryAndAcrossNetworksSubject : Subject where
  title := "5G NRF: requests for discovery, and across networks"
  members := [⟨completeProfileMayBeRequested.watch⟩, ⟨filtersMayLimitTheList.watch⟩, ⟨profilesMayBeFetchedByInstance.watch⟩, ⟨holdingNrfIsNamed.watch⟩, ⟨nrfSetMayBeDiscovered.watch⟩, ⟨localRoutingIsSaid.watch⟩, ⟨ownNrfIsAsked.watch⟩,
    ⟨homeNetworkIsNamed.watch⟩, ⟨unknownNetworkIsToBeResolved.watch⟩, ⟨scpMayOfferSelectionAtTheTarget.watch⟩, ⟨nrfMayPassOnTheOffer.watch⟩, ⟨nrfInventsNoOffer.watch⟩]
  scenario := nrfCourseOfMessage 1 completeProfileMayBeRequested.respected ++ nrfCourseOfMessage 2 filtersMayLimitTheList.respected ++ nrfCourseOfMessage 3 profilesMayBeFetchedByInstance.respected ++ nrfCourseOfMessage 4
    holdingNrfIsNamed.respected ++ nrfCourseOfMessage 5 nrfSetMayBeDiscovered.respected ++ nrfCourseOfMessage 6 localRoutingIsSaid.respected ++ nrfCourseOfMessage 7 ownNrfIsAsked.respected ++ nrfCourseOfMessage 8
    homeNetworkIsNamed.respected ++ nrfCourseOfMessage 9 unknownNetworkIsToBeResolved.respected ++ nrfCourseOfMessage 10 scpMayOfferSelectionAtTheTarget.respected ++ nrfCourseOfMessage 11 nrfMayPassOnTheOffer.respected ++
    nrfCourseOfMessage 12 nrfInventsNoOffer.respected
  together := Or.inr (by decide +kernel)

def answersToRequestsThatSucceedSubject : Subject where
  title := "5G NRF: answers to requests that succeed"
  members := [⟨successHasItsStatus.watch⟩, ⟨successHasItsContent.watch⟩, ⟨acceptedUpdateNeedsNoContent.watch⟩, ⟨changedAttributesAreShown.watch⟩, ⟨unchangedAttributesMayBeLeftOut.watch⟩, ⟨heartBeatIntervalIsGiven.watch⟩,
    ⟨newIntervalIsToldAtTheHeartBeat.watch⟩, ⟨entityTagStaysTheSame.watch⟩, ⟨newValidityIsTold.watch⟩]
  scenario := nrfCourseOfMessage 1 successHasItsStatus.respected ++ nrfCourseOfMessage 2 successHasItsContent.respected ++ nrfCourseOfMessage 3 acceptedUpdateNeedsNoContent.respected ++ nrfCourseOfMessage 4 changedAttributesAreShown.respected
    ++ nrfCourseOfMessage 5 unchangedAttributesMayBeLeftOut.respected ++ nrfCourseOfMessage 6 heartBeatIntervalIsGiven.respected ++ nrfCourseOfMessage 7 newIntervalIsToldAtTheHeartBeat.respected ++ nrfCourseOfMessage 8
    entityTagStaysTheSame.respected ++ nrfCourseOfMessage 9 newValidityIsTold.respected
  together := Or.inr (by decide +kernel)

def listsSharedDataAndDiscoveryResultsSubject : Subject where
  title := "5G NRF: lists, shared data and discovery results"
  members := [⟨updateMayBeAnsweredWithTheResult.watch⟩, ⟨listHasEveryMatch.watch⟩, ⟨listHasItsCount.watch⟩, ⟨availableSharedDataAreGiven.watch⟩, ⟨emptyMapMeansNoDomain.watch⟩, ⟨mapIsForThoseWhoSupportIt.watch⟩, ⟨mapMayBeGiven.watch⟩,
    ⟨noMatchGivesAnEmptyArray.watch⟩, ⟨reasonOfNoMatchMayBeGiven.watch⟩, ⟨reasonNeedsNoMatch.watch⟩, ⟨onlyDiscoverableInstancesAreGiven.watch⟩, ⟨profilesHaveGenericData.watch⟩, ⟨typeSpecificDataMayBeGiven.watch⟩,
    ⟨customAttributesAreGiven.watch⟩, ⟨addressesStayInTheNetwork.watch⟩]
  scenario := nrfCourseOfMessage 1 updateMayBeAnsweredWithTheResult.respected ++ nrfCourseOfMessage 2 listHasEveryMatch.respected ++ nrfCourseOfMessage 3 listHasItsCount.respected ++ nrfCourseOfMessage 4 availableSharedDataAreGiven.respected ++
    nrfCourseOfMessage 5 emptyMapMeansNoDomain.respected ++ nrfCourseOfMessage 6 mapIsForThoseWhoSupportIt.respected ++ nrfCourseOfMessage 7 mapMayBeGiven.respected ++ nrfCourseOfMessage 8 noMatchGivesAnEmptyArray.respected ++
    nrfCourseOfMessage 9 reasonOfNoMatchMayBeGiven.respected ++ nrfCourseOfMessage 10 reasonNeedsNoMatch.respected ++ nrfCourseOfMessage 11 onlyDiscoverableInstancesAreGiven.respected ++ nrfCourseOfMessage 12
    profilesHaveGenericData.respected ++ nrfCourseOfMessage 13 typeSpecificDataMayBeGiven.respected ++ nrfCourseOfMessage 14 customAttributesAreGiven.respected ++ nrfCourseOfMessage 15 addressesStayInTheNetwork.respected
  together := Or.inr (by decide +kernel)

def discoveryResultsAcrossNetworksSubject : Subject where
  title := "5G NRF: discovery results across networks"
  members := [⟨ignoredParametersMayBeTold.watch⟩, ⟨ignoredParametersArePassedOn.watch⟩, ⟨selectionHereMayBeAskedFor.watch⟩, ⟨onlyOfferedSelectionIsAskedFor.watch⟩, ⟨delegatedSelectionHasNoInstances.watch⟩,
    ⟨selectionMayHaveMoreInformation.watch⟩, ⟨moreInformationNeedsTheWish.watch⟩]
  scenario := nrfCourseOfMessage 1 ignoredParametersMayBeTold.respected ++ nrfCourseOfMessage 2 ignoredParametersArePassedOn.respected ++ nrfCourseOfMessage 3 selectionHereMayBeAskedFor.respected ++ nrfCourseOfMessage 4
    onlyOfferedSelectionIsAskedFor.respected ++ nrfCourseOfMessage 5 delegatedSelectionHasNoInstances.respected ++ nrfCourseOfMessage 6 selectionMayHaveMoreInformation.respected ++ nrfCourseOfMessage 7
    moreInformationNeedsTheWish.respected
  together := Or.inr (by decide +kernel)

def failuresRedirectionsAndTokensSubject : Subject where
  title := "5G NRF: failures, redirections and tokens"
  members := [⟨failureHasItsStatus.watch⟩, ⟨causeNamesTheFailure.watch⟩, ⟨unknownIdentitiesAreNamed.watch⟩, ⟨problemDetailsMayBeGiven.watch⟩, ⟨homeTokenMayBeRequired.watch⟩, ⟨redirectionNamesAnotherInstance.watch⟩,
    ⟨failedRequestExplainsTheError.watch⟩, ⟨mismatchIsAnInvalidClient.watch⟩, ⟨missingInformationMayBeRefused.watch⟩, ⟨tokenHasItsExpiration.watch⟩, ⟨otherScopeIsTold.watch⟩, ⟨tokenIsASignedJwt.watch⟩]
  scenario := nrfCourseOfMessage 1 failureHasItsStatus.respected ++ nrfCourseOfMessage 2 causeNamesTheFailure.respected ++ nrfCourseOfMessage 3 unknownIdentitiesAreNamed.respected ++ nrfCourseOfMessage 4 problemDetailsMayBeGiven.respected ++
    nrfCourseOfMessage 5 homeTokenMayBeRequired.respected ++ nrfCourseOfMessage 6 redirectionNamesAnotherInstance.respected ++ nrfCourseOfMessage 7 failedRequestExplainsTheError.respected ++ nrfCourseOfMessage 8
    mismatchIsAnInvalidClient.respected ++ nrfCourseOfMessage 9 missingInformationMayBeRefused.respected ++ nrfCourseOfMessage 10 tokenHasItsExpiration.respected ++ nrfCourseOfMessage 11 otherScopeIsTold.respected ++
    nrfCourseOfMessage 12 tokenIsASignedJwt.respected
  together := Or.inr (by decide +kernel)

def requestsThroughSeveralNrfsSubject : Subject where
  title := "5G NRF: requests through several NRFs"
  members := [⟨unservedRequestsGoToAnotherNrf.watch⟩, ⟨intermediateNrfHandsOver.watch⟩, ⟨unknownNextHopEndsTheRequest.watch⟩, ⟨nextHopsMayBeConfiguredOrRegistered.watch⟩, ⟨forwardedRequestGoesToTheNextHop.watch⟩,
    ⟨redirectionToTheNextHopIs307.watch⟩, ⟨redirectedRequestGoesToTheLocation.watch⟩, ⟨statusIsPassedOn.watch⟩, ⟨contentIsPassedOn.watch⟩, ⟨createdElsewhereMayHaveAnotherRoot.watch⟩]
  scenario := nrfCourseOf 1 unservedRequestsGoToAnotherNrf.respected ++ nrfCourseOf 2 intermediateNrfHandsOver.respected ++ nrfCourseOf 3 unknownNextHopEndsTheRequest.respected ++ nrfCourseOf 4 nextHopsMayBeConfiguredOrRegistered.respected ++
    nrfCourseOfMessage 5 forwardedRequestGoesToTheNextHop.respected ++ nrfCourseOfMessage 6 redirectionToTheNextHopIs307.respected ++ nrfCourseOfMessage 7 redirectedRequestGoesToTheLocation.respected ++ nrfCourseOfMessage 8
    statusIsPassedOn.respected ++ nrfCourseOfMessage 9 contentIsPassedOn.respected ++ nrfCourseOfMessage 10 createdElsewhereMayHaveAnotherRoot.respected
  together := Or.inr (by decide +kernel)

def subscriptionsInAnotherPlmnSubject : Subject where
  title := "5G NRF: subscriptions in another PLMN"
  members := [⟨subscriptionDataArePassedOn.watch⟩, ⟨identityHasTheHomeNetwork.watch⟩, ⟨locationHasTheOwnRoot.watch⟩, ⟨homeNrfGetsItsOwnIdentity.watch⟩, ⟨holdingNrfGetsItsOwnIdentity.watch⟩, ⟨servingNrfKeepsNoState.watch⟩,
    ⟨identityLeadsToTheHolder.watch⟩, ⟨homeNrfForwardsToTheHolder.watch⟩, ⟨limitsFitTheCachingNrf.watch⟩, ⟨featuresFitTheCachingNrf.watch⟩]
  scenario := nrfCourseOfMessage 1 subscriptionDataArePassedOn.respected ++ nrfCourseOfMessage 2 identityHasTheHomeNetwork.respected ++ nrfCourseOfMessage 3 locationHasTheOwnRoot.respected ++ nrfCourseOfMessage 4
    homeNrfGetsItsOwnIdentity.respected ++ nrfCourseOfMessage 5 holdingNrfGetsItsOwnIdentity.respected ++ nrfCourseOf 6 servingNrfKeepsNoState.respected ++ nrfCourseOf 7 identityLeadsToTheHolder.respected ++ nrfCourseOf 8
    homeNrfForwardsToTheHolder.respected ++ nrfCourseOfMessage 9 limitsFitTheCachingNrf.respected ++ nrfCourseOfMessage 10 featuresFitTheCachingNrf.respected
  together := Or.inr (by decide +kernel)

def notificationsSubject : Subject where
  title := "5G NRF: notifications"
  members := [⟨notificationGoesToTheWholeUri.watch⟩, ⟨notificationHasItsContent.watch⟩, ⟨routingNotificationHasTheMap.watch⟩, ⟨eventIsOfTheOccasion.watch⟩, ⟨matchingChangeIsIndicated.watch⟩, ⟨wholeProfileMayBeSent.watch⟩,
    ⟨changesMayBeSent.watch⟩, ⟨canaryServiceIsRemoved.watch⟩, ⟨authorizationAttributesAreNotShown.watch⟩, ⟨notificationIsDirect.watch⟩]
  scenario := nrfCourseOfMessage 1 notificationGoesToTheWholeUri.respected ++ nrfCourseOfMessage 2 notificationHasItsContent.respected ++ nrfCourseOfMessage 3 routingNotificationHasTheMap.respected ++ nrfCourseOfMessage 4
    eventIsOfTheOccasion.respected ++ nrfCourseOfMessage 5 matchingChangeIsIndicated.respected ++ nrfCourseOfMessage 6 wholeProfileMayBeSent.respected ++ nrfCourseOfMessage 7 changesMayBeSent.respected ++ nrfCourseOfMessage 8
    canaryServiceIsRemoved.respected ++ nrfCourseOfMessage 9 authorizationAttributesAreNotShown.respected ++ nrfCourseOfMessage 10 notificationIsDirect.respected
  together := Or.inr (by decide +kernel)

def whenSubscribersAreNotifiedSubject : Subject where
  title := "5G NRF: when subscribers are notified"
  members := [⟨changesAreNotified.watch⟩, ⟨expiredSubscriptionsAreNotServed.watch⟩, ⟨inaccessibleInstancesAreNotNotified.watch⟩, ⟨otherAuthorizationChangesAreNotNotified.watch⟩, ⟨canaryRegistrationIsNotNotified.watch⟩,
    ⟨changesOfUnknownServicesAreIgnored.watch⟩, ⟨otherChangesAreApplied.watch⟩]
  scenario := nrfCourseOf 1 changesAreNotified.respected ++ nrfCourseOf 2 expiredSubscriptionsAreNotServed.respected ++ nrfCourseOf 3 inaccessibleInstancesAreNotNotified.respected ++ nrfCourseOf 4
    otherAuthorizationChangesAreNotNotified.respected ++ nrfCourseOf 5 canaryRegistrationIsNotNotified.respected ++ nrfCourseOf 6 changesOfUnknownServicesAreIgnored.respected ++ nrfCourseOf 7 otherChangesAreApplied.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nrf
