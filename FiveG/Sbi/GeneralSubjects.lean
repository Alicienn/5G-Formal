import FiveG.Sbi.Control
import FiveG.Sbi.Stateless
import FiveG.Sbi.Features
import FiveG.Sbi.Security
import FiveG.Sbi.Priorities
import FiveG.Sbi.Correlation

/-! The subjects of the general functionalities of the service based interfaces (29.500 4, 5.1, 6.1 to 6.9, 6.11, 6.13). A scenario is made of the good examples of the rules, each played by a node of its own, so that all the rules of the subject judge them all. -/
namespace FiveG.Sbi
open FiveG.Gtpu (say)

def routingMessageScenario : List Event := List.flatten
  [courseOfMessage 1 pseudoHeadersAreThere.respected, courseOfMessage 2 connectHasOnlyTheAuthority.respected, courseOfMessage 3 authorityReplacesTheHostHeader.respected,
   courseOfMessage 4 authorityIsThatOfTheTarget.respected, courseOfMessage 5 authorityAcrossHasThePlmn.respected, courseOfMessage 6 authorityInsideMayOmitThePlmn.respected,
   courseOfMessage 7 otherPlmnIsReachedThroughTheSepp.respected, courseOfMessage 8 applicableProxyIsTaken.respected, courseOfMessage 9 targetIsGivenToTheSepp.respected,
   courseOfMessage 10 nextHopRootMayHaveAPrefix.respected, courseOfMessage 11 targetHeaderStaysInsideThePlmn.respected, courseOfMessage 12 uriRootBetweenSepps.respected,
   courseOfMessage 13 targetHeaderBetweenSepps.respected, courseOfMessage 14 advertisementMayBeGiven.respected, courseOfMessage 15 advertisementHasItsConditions.respected,
   courseOfMessage 16 advertisementIsInTheBody.respected,
   [say 5001 5001 "SEPP" (SbiAct.configured aSepp), say 5002 5002 "SEPP" (SbiAct.supports .telescopicFqdns true), say 5003 5003 "SEPP" (SbiAct.supports .messagePriorityHeader true), say 5004 5004 "SEPP" (SbiAct.supports .loadControlHeader true)]]

def routingMessageSubject : Subject where
  title := "5G services: messages about the service framework, TLS and routing"
  members := [⟨pseudoHeadersAreThere.watch⟩, ⟨connectHasOnlyTheAuthority.watch⟩, ⟨authorityReplacesTheHostHeader.watch⟩, ⟨authorityIsThatOfTheTarget.watch⟩, ⟨authorityAcrossHasThePlmn.watch⟩,
    ⟨authorityInsideMayOmitThePlmn.watch⟩, ⟨otherPlmnIsReachedThroughTheSepp.watch⟩, ⟨applicableProxyIsTaken.watch⟩, ⟨targetIsGivenToTheSepp.watch⟩, ⟨nextHopRootMayHaveAPrefix.watch⟩,
    ⟨targetHeaderStaysInsideThePlmn.watch⟩, ⟨uriRootBetweenSepps.watch⟩, ⟨targetHeaderBetweenSepps.watch⟩, ⟨advertisementMayBeGiven.watch⟩, ⟨advertisementHasItsConditions.watch⟩,
    ⟨advertisementIsInTheBody.watch⟩, ⟨requiredFeaturesAreSupported.watch⟩, ⟨optionalFeaturesMayBeSupported.watch⟩]
  scenario := routingMessageScenario
  together := Or.inr (by decide +kernel)

def routingDecisionScenario : List Event := List.flatten
  [courseOf 1 controlPlaneIsServiceBased.respected, courseOf 2 servicesAreIndependent.respected, courseOf 3 advertisedUriMayBeUsed.respected, courseOf 4 tlsProtectsThePlmn.respected,
   courseOf 5 cacheMissConnectsInbound.respected, courseOf 6 proxyConnectsByAuthority.respected, courseOf 7 proxyMayUseOtherHeaders.respected, courseOf 8 bothTlsMethodsMayBeUsed.respected,
   courseOf 9 conversionIsSkipped.respected, courseOf 10 telescopicFqdnIsFormed.respected, courseOf 11 seppHasTheRoleOfTheScp.respected, courseOf 12 telescopicFqdnWins.respected,
   courseOf 13 messagesAreForwardedAsTheyAre.respected, courseOf 14 httpsBetweenSepps.respected, courseOf 15 serviceMayHaveSeveralOperations.respected,
   courseOf 16 nfMayOfferSeveralServices.respected, courseOf 17 configurationChoosesTheWay.respected]

def routingDecisionSubject : Subject where
  title := "5G services: decisions about the service framework, TLS and routing"
  members := [⟨controlPlaneIsServiceBased.watch⟩, ⟨servicesAreIndependent.watch⟩, ⟨advertisedUriMayBeUsed.watch⟩, ⟨tlsProtectsThePlmn.watch⟩, ⟨cacheMissConnectsInbound.watch⟩,
    ⟨proxyConnectsByAuthority.watch⟩, ⟨proxyMayUseOtherHeaders.watch⟩, ⟨bothTlsMethodsMayBeUsed.watch⟩, ⟨conversionIsSkipped.watch⟩, ⟨telescopicFqdnIsFormed.watch⟩, ⟨seppHasTheRoleOfTheScp.watch⟩,
    ⟨telescopicFqdnWins.watch⟩, ⟨messagesAreForwardedAsTheyAre.watch⟩, ⟨httpsBetweenSepps.watch⟩, ⟨serviceMayHaveSeveralOperations.watch⟩, ⟨nfMayOfferSeveralServices.watch⟩,
    ⟨configurationChoosesTheWay.watch⟩]
  scenario := routingDecisionScenario
  together := Or.inr (by decide +kernel)

def notificationMessageScenario : List Event := List.flatten
  [courseOfMessage 1 notificationGoesToTheCallbackUri.respected, courseOfMessage 2 consumerInfoMayBeGiven.respected, courseOfMessage 3 callbackRootsMayBeGiven.respected,
   courseOfMessage 4 consumerInfoIsPassedOn.respected, courseOfMessage 5 intermediateMayAddItsOwnInfo.respected, courseOfMessage 6 intermediateMarksItsOwnInfo.respected,
   courseOfMessage 7 highestCommonVersionIsInvoked.respected]

def notificationMessageSubject : Subject where
  title := "5G services: messages about notifications and intermediate functions"
  members := [⟨notificationGoesToTheCallbackUri.watch⟩, ⟨consumerInfoMayBeGiven.watch⟩, ⟨callbackRootsMayBeGiven.watch⟩, ⟨consumerInfoIsPassedOn.watch⟩, ⟨intermediateMayAddItsOwnInfo.watch⟩,
    ⟨intermediateMarksItsOwnInfo.watch⟩, ⟨highestCommonVersionIsInvoked.watch⟩]
  scenario := notificationMessageScenario
  together := Or.inr (by decide +kernel)

def notificationDecisionScenario : List Event := List.flatten
  [courseOf 1 eachDirectionHasItsClient.respected, courseOf 2 eachDirectionHasItsServer.respected, courseOf 3 callbackUriIsGiven.respected, courseOf 4 standaloneNotificationIsSpecified.respected,
   courseOf 5 callbackNameIsResolved.respected, courseOf 6 defaultCallbackMayBeGiven.respected, courseOf 7 notificationFitsTheConsumer.respected, courseOf 8 callbackRootIsAdapted.respected,
   courseOf 9 callbackRootIsReplacedAtHome.respected, courseOf 10 callbackUriIsKeptForVisited.respected, courseOf 11 consumerInfoFollowsTheUe.respected,
   courseOf 12 lostSubscriptionIsTerminated.respected, courseOf 13 otherNotFoundMayEndIt.respected, courseOf 14 notFoundStopsNotifications.respected]

def notificationDecisionSubject : Subject where
  title := "5G services: decisions about notifications and intermediate functions"
  members := [⟨eachDirectionHasItsClient.watch⟩, ⟨eachDirectionHasItsServer.watch⟩, ⟨callbackUriIsGiven.watch⟩, ⟨standaloneNotificationIsSpecified.watch⟩, ⟨callbackNameIsResolved.watch⟩,
    ⟨defaultCallbackMayBeGiven.watch⟩, ⟨notificationFitsTheConsumer.watch⟩, ⟨callbackRootIsAdapted.watch⟩, ⟨callbackRootIsReplacedAtHome.watch⟩, ⟨callbackUriIsKeptForVisited.watch⟩,
    ⟨consumerInfoFollowsTheUe.watch⟩, ⟨lostSubscriptionIsTerminated.watch⟩, ⟨otherNotFoundMayEndIt.watch⟩, ⟨notFoundStopsNotifications.watch⟩]
  scenario := notificationDecisionScenario
  together := Or.inr (by decide +kernel)

def controlMessageScenario : List Event := List.flatten
  [courseOfMessage 1 overloadRedirectionMayBeSaid.respected, courseOfMessage 2 overloadMayBeMitigated.respected, courseOfMessage 3 excessiveTrafficMayBeA429.respected,
   courseOfMessage 4 rejectionInOverloadIsA503.respected, courseOfMessage 5 statusMayBeDetailed.respected, courseOfMessage 6 retryTimeMayBeGiven.respected,
   courseOfMessage 7 lessLoadedServerGetsThe307.respected, courseOfMessage 8 unknownLoadGetsNo307.respected, courseOfMessage 9 temporaryRedirectionHasItsUri.respected,
   courseOfMessage 10 upstreamOverloadIsA502.respected, courseOfMessage 11 smfPassesTheOverloadOn.respected,
   [say 5001 5001 "SMF" (SbiAct.configured { nfType := "SMF" }), say 5002 5002 "PCF" (SbiAct.configured { nfType := "PCF", judged := false }), say 5003 5003 "SCP" (SbiAct.configured anScp), say 5004 5004 "AMF" (SbiAct.configured anAmf),
   asks 5011 5011 "AMF" "SMF" 5001 (aGet [("3gpp-sbi-oci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 50%; NF-Instance: " ++ instanceA)]),
   answers 5012 5012 "SMF" "AMF" 5001 (aResponse 200 [("3gpp-sbi-oci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 10%; NF-Set: set1.smfset; S-NSSAI: %7B%22sst%22%3A%201%7D; DNN: internet, Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 20%; NF-Set: set1.smfset; S-NSSAI: %7B%22sst%22%3A%201%7D; DNN: ims"),
     ("3gpp-sbi-lci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Load-Metric: 25%; NF-Set: set1.smfset; S-NSSAI: %7B%22sst%22%3A%201%7D; DNN: internet; Relative-Capacity: 20%")] "{}"),
   asks 5021 5021 "PCF" "SCP" 5002 (aGet [("3gpp-sbi-oci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 10%; Callback-Uri: \"https://pcf12.example.com/serviceY\", Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 10%; SCP-FQDN: scp0.example.com")]),
   asks 5022 5022 "SCP" "AMF" 5003 (aGet [("3gpp-sbi-oci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 10%; Callback-Uri: \"https://pcf12.example.com/serviceY\", Timestamp: \"Tue, 04 Feb 2020 08:49:38 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 10%; SCP-FQDN: scp1.example.com")]) [] (some 5002),
   asks 5031 5031 "PCF" "AMF" 5004 (aGet [("3gpp-sbi-oci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 10%; Callback-Uri: \"https://pcf12.example.com/serviceY\"")]),
   say 5032 5032 "AMF" (SbiAct.appliesControlInfoTo 5004 true { notification := true, uri := "https://pcf12.example.com/serviceY/abc" } true), say 5033 5033 "AMF" (SbiAct.reducesRequests 10 200 180),
   say 5034 5034 "SMF" (SbiAct.metricChanges true 5 false), say 5035 5035 "SMF" (SbiAct.metricChanges false 5 true)]]

def controlMessageSubject : Subject where
  title := "5G services: messages about load and overload control"
  members := [⟨controlInfoIsComplete.watch⟩, ⟨overloadInfoHasOneScope.watch⟩, ⟨onlySmfControlsBySlice.watch⟩, ⟨sliceComesWithDnnAndNf.watch⟩, ⟨sliceLoadHasItsCapacity.watch⟩, ⟨atMostTenDnns.watch⟩,
    ⟨sliceInfosAreOfOneTime.watch⟩, ⟨slicesMayHaveSeveralHeaders.watch⟩, ⟨producerMayGiveSeveral.watch⟩, ⟨othersMayGiveOne.watch⟩, ⟨relayInfoStopsAtTheNextHop.watch⟩, ⟨nfInfoIsForwarded.watch⟩,
    ⟨controlInfoStaysInItsScope.watch⟩, ⟨requestsAreReducedByThePercentage.watch⟩, ⟨smallVariationsAreNotTold.watch⟩, ⟨largerVariationsMayBeTold.watch⟩, ⟨overloadRedirectionMayBeSaid.watch⟩,
    ⟨overloadMayBeMitigated.watch⟩, ⟨excessiveTrafficMayBeA429.watch⟩, ⟨rejectionInOverloadIsA503.watch⟩, ⟨statusMayBeDetailed.watch⟩, ⟨retryTimeMayBeGiven.watch⟩, ⟨lessLoadedServerGetsThe307.watch⟩,
    ⟨unknownLoadGetsNo307.watch⟩, ⟨temporaryRedirectionHasItsUri.watch⟩, ⟨upstreamOverloadIsA502.watch⟩, ⟨smfPassesTheOverloadOn.watch⟩]
  scenario := controlMessageScenario
  together := Or.inr (by decide +kernel)

def controlDecisionScenario : List Event := List.flatten
  [courseOf 1 loadMayGuideSelection.respected, courseOf 2 controlInfoIsSent.respected, courseOf 3 peerSupportDoesNotMatter.respected, courseOf 4 controlInfoIsPiggybacked.respected,
   courseOf 5 unsupportedInfoIsIgnored.respected, courseOf 6 loadIsBalanced.respected, courseOf 7 seppMayTellItsState.respected, courseOf 8 seppInfoIsInTheOuterMessage.respected,
   courseOf 9 changesAreConveyedInTime.respected, courseOf 10 overloadInfoMayBeConveyedWhen.respected, courseOf 11 eachScopeIsHandledAlone.respected, courseOf 12 finerScopeIsApplied.respected,
   courseOf 13 fullSetIsSent.respected, courseOf 14 wholeLevelOnlyIfApplicable.respected, courseOf 15 timestampOrdersTheInfo.respected, courseOf 16 recentInfoReplacesTheStored.respected,
   courseOf 17 oldInfoIsDiscarded.respected, courseOf 18 overloadTimestampFollowsChanges.respected, courseOf 19 reductionTellsTheOverload.respected, courseOf 20 absenceIsNotTheEnd.respected,
   courseOf 21 validityStartsAgain.respected, courseOf 22 sliceLoadIsRelative.respected, courseOf 23 sliceOverloadIsApplied.respected, courseOf 24 noLoadSubscriptionAtTheNrf.respected,
   courseOf 25 onlyNotificationsAreReduced.respected, courseOf 26 priorityUsersArePreferred.respected, courseOf 27 overloadControlHasTwoWays.respected,
   courseOf 28 trafficMayBeRejectedOrRedirected.respected, courseOf 29 trafficIsAbated.respected, courseOf 30 diversionComesFirst.respected, courseOf 31 abatementFollowsPriority.respected,
   courseOf 32 priorityRequestsComeLast.respected, courseOf 33 rejectionsAreMonitored.respected, courseOf 34 acceptedRateImproves.respected, courseOf 35 clientDetectsLoops.respected,
   courseOf 36 noRedirectionWithinTheScope.respected, courseOf 37 throttledRequestFails.respected, courseOf 38 responsesAreNotThrottled.respected, courseOf 39 lossAlgorithmIsUsed.respected,
   courseOf 40 reductionIsAskedInPercent.respected, courseOf 41 registrationTimersFollowTheValidity.respected, courseOf 42 supportIsRegistered.respected, courseOf 43 nrfTellsTheSupport.respected,
   courseOf 44 nrfMayGiveTheLoad.respected, courseOf 45 transportMayControlCongestion.respected]

def controlDecisionSubject : Subject where
  title := "5G services: decisions about load and overload control"
  members := [⟨loadMayGuideSelection.watch⟩, ⟨controlInfoIsSent.watch⟩, ⟨peerSupportDoesNotMatter.watch⟩, ⟨controlInfoIsPiggybacked.watch⟩, ⟨unsupportedInfoIsIgnored.watch⟩, ⟨loadIsBalanced.watch⟩,
    ⟨seppMayTellItsState.watch⟩, ⟨seppInfoIsInTheOuterMessage.watch⟩, ⟨changesAreConveyedInTime.watch⟩, ⟨overloadInfoMayBeConveyedWhen.watch⟩, ⟨eachScopeIsHandledAlone.watch⟩,
    ⟨finerScopeIsApplied.watch⟩, ⟨fullSetIsSent.watch⟩, ⟨wholeLevelOnlyIfApplicable.watch⟩, ⟨timestampOrdersTheInfo.watch⟩, ⟨recentInfoReplacesTheStored.watch⟩, ⟨oldInfoIsDiscarded.watch⟩,
    ⟨overloadTimestampFollowsChanges.watch⟩, ⟨reductionTellsTheOverload.watch⟩, ⟨absenceIsNotTheEnd.watch⟩, ⟨validityStartsAgain.watch⟩, ⟨sliceLoadIsRelative.watch⟩, ⟨sliceOverloadIsApplied.watch⟩,
    ⟨noLoadSubscriptionAtTheNrf.watch⟩, ⟨onlyNotificationsAreReduced.watch⟩, ⟨priorityUsersArePreferred.watch⟩, ⟨overloadControlHasTwoWays.watch⟩, ⟨trafficMayBeRejectedOrRedirected.watch⟩,
    ⟨trafficIsAbated.watch⟩, ⟨diversionComesFirst.watch⟩, ⟨abatementFollowsPriority.watch⟩, ⟨priorityRequestsComeLast.watch⟩, ⟨rejectionsAreMonitored.watch⟩, ⟨acceptedRateImproves.watch⟩,
    ⟨clientDetectsLoops.watch⟩, ⟨noRedirectionWithinTheScope.watch⟩, ⟨throttledRequestFails.watch⟩, ⟨responsesAreNotThrottled.watch⟩, ⟨lossAlgorithmIsUsed.watch⟩, ⟨reductionIsAskedInPercent.watch⟩,
    ⟨registrationTimersFollowTheValidity.watch⟩, ⟨supportIsRegistered.watch⟩, ⟨nrfTellsTheSupport.watch⟩, ⟨nrfMayGiveTheLoad.watch⟩, ⟨transportMayControlCongestion.watch⟩]
  scenario := controlDecisionScenario
  together := Or.inr (by decide +kernel)

def statelessDecisionScenario : List Event := List.flatten
  [courseOf 1 nfMayBecomeStateless.respected, courseOf 2 udrAndUdsfKeepState.respected, courseOf 3 ownDataMayBeInTheUdr.respected, courseOf 4 instancesMayFormASet.respected,
   courseOf 5 interchangeableInstancesMayBeGrouped.respected, courseOf 6 othersAreNotGrouped.respected, courseOf 7 groupMayHaveSeveralSets.respected, courseOf 8 amfSaysWhoReplacesIt.respected,
   courseOf 9 amfMayNameItsService.respected, courseOf 10 namedServiceIsRegistered.respected, courseOf 11 callbackNrfMayBeGiven.respected, courseOf 12 setMayBeDiscovered.respected,
   courseOf 13 callbackNrfIsUsed.respected, courseOf 14 sameAmfServiceIsUsed.respected, courseOf 15 profileEndpointIsUsed.respected, courseOf 16 amfStatusMayBeFollowed.respected,
   courseOf 17 peerChangeMayBeNoticed.respected, courseOf 18 replacedPeerMayRedirect.respected, courseOf 19 newPeerIsSelected.respected, courseOf 20 bindingGuidesTheReselection.respected,
   courseOf 21 reselectionWithoutBinding.respected, courseOf 22 defaultUriOfTheNewConsumer.respected, courseOf 23 callbackUriIsRewritten.respected, courseOf 24 oldPortAndPrefixAreReused.respected,
   courseOf 25 apiRootIsReplaced.respected, courseOf 26 newUriIsUsedFromThenOn.respected, courseOf 27 membersOfASetArePrepared.respected, courseOf 28 anyMemberMaySend.respected,
   courseOf 29 newConsumerGivesItsUri.respected, courseOf 30 explicitSubscriptionIsUpdated.respected, courseOf 31 implicitSubscriptionIsUpdated.respected,
   courseOf 32 statelessNfMayGiveABinding.respected, courseOf 33 updatedBindingMayBeGiven.respected, courseOf 34 restrictedUpdateIsNotSent.respected, courseOf 35 backupAmfMayBeTold.respected,
   courseOf 36 newProducerMayGiveANewUri.respected, courseOf 37 scpReselectsTheTarget.respected]

def statelessDecisionSubject : Subject where
  title := "5G services: decisions about stateless network functions"
  members := [⟨nfMayBecomeStateless.watch⟩, ⟨udrAndUdsfKeepState.watch⟩, ⟨ownDataMayBeInTheUdr.watch⟩, ⟨instancesMayFormASet.watch⟩, ⟨interchangeableInstancesMayBeGrouped.watch⟩,
    ⟨othersAreNotGrouped.watch⟩, ⟨groupMayHaveSeveralSets.watch⟩, ⟨amfSaysWhoReplacesIt.watch⟩, ⟨amfMayNameItsService.watch⟩, ⟨namedServiceIsRegistered.watch⟩, ⟨callbackNrfMayBeGiven.watch⟩,
    ⟨setMayBeDiscovered.watch⟩, ⟨callbackNrfIsUsed.watch⟩, ⟨sameAmfServiceIsUsed.watch⟩, ⟨profileEndpointIsUsed.watch⟩, ⟨amfStatusMayBeFollowed.watch⟩, ⟨peerChangeMayBeNoticed.watch⟩,
    ⟨replacedPeerMayRedirect.watch⟩, ⟨newPeerIsSelected.watch⟩, ⟨bindingGuidesTheReselection.watch⟩, ⟨reselectionWithoutBinding.watch⟩, ⟨defaultUriOfTheNewConsumer.watch⟩,
    ⟨callbackUriIsRewritten.watch⟩, ⟨oldPortAndPrefixAreReused.watch⟩, ⟨apiRootIsReplaced.watch⟩, ⟨newUriIsUsedFromThenOn.watch⟩, ⟨membersOfASetArePrepared.watch⟩, ⟨anyMemberMaySend.watch⟩,
    ⟨newConsumerGivesItsUri.watch⟩, ⟨explicitSubscriptionIsUpdated.watch⟩, ⟨implicitSubscriptionIsUpdated.watch⟩, ⟨statelessNfMayGiveABinding.watch⟩, ⟨updatedBindingMayBeGiven.watch⟩,
    ⟨restrictedUpdateIsNotSent.watch⟩, ⟨backupAmfMayBeTold.watch⟩, ⟨newProducerMayGiveANewUri.watch⟩, ⟨scpReselectsTheTarget.watch⟩]
  scenario := statelessDecisionScenario
  together := Or.inr (by decide +kernel)

def featureMessageScenario : List Event := List.flatten
  [courseOfMessage 1 clientTellsItsFeatures.respected, courseOfMessage 2 clientMayTellThemInAQuery.respected, courseOfMessage 3 serverTellsTheCommonFeatures.respected,
   courseOfMessage 4 vendorDataIsNamedByItsVendor.respected]

def featureMessageSubject : Subject where
  title := "5G services: messages about extensibility and feature negotiation"
  members := [⟨clientTellsItsFeatures.watch⟩, ⟨clientMayTellThemInAQuery.watch⟩, ⟨serverTellsTheCommonFeatures.watch⟩, ⟨vendorDataIsNamedByItsVendor.watch⟩]
  scenario := featureMessageScenario
  together := Or.inr (by decide +kernel)

def featureDecisionScenario : List Event := List.flatten
  [courseOf 1 versionsChangeForAReason.respected, courseOf 2 eachApiNegotiatesAlone.respected, courseOf 3 resourcesTellTheFeatures.respected, courseOf 4 operationsTellTheFeatures.respected,
   courseOf 5 featuresAreAtTheTop.respected, courseOf 6 irrelevantElementsAreOmitted.respected, courseOf 7 elementsOfFeaturesNeedThem.respected, courseOf 8 elementsOfFeaturesAreOptional.respected,
   courseOf 9 featuresApplyFurther.respected, courseOf 10 defaultNotificationsHaveFeatures.respected, courseOf 11 notificationsMayTellTheFeatures.respected,
   courseOf 12 unknownElementsAreIgnored.respected, courseOf 13 onlyNegotiatedFeaturesAreUsed.respected, courseOf 14 allFeaturesAreRegistered.respected, courseOf 15 elementsAreExtensible.respected,
   courseOf 16 queryParametersMayBeAdded.respected, courseOf 17 newParametersHaveAFeature.respected, courseOf 18 oneFeatureMayCoverSeveral.respected, courseOf 19 supportIsCheckedFirst.respected,
   courseOf 20 unfilteredResultIsExpected.respected, courseOf 21 returnedFeaturesMayBeUsed.respected, courseOf 22 newParametersAreChecked.respected,
   courseOf 23 breakingParametersNeedKnownSupport.respected]

def featureDecisionSubject : Subject where
  title := "5G services: decisions about extensibility and feature negotiation"
  members := [⟨versionsChangeForAReason.watch⟩, ⟨eachApiNegotiatesAlone.watch⟩, ⟨resourcesTellTheFeatures.watch⟩, ⟨operationsTellTheFeatures.watch⟩, ⟨featuresAreAtTheTop.watch⟩,
    ⟨irrelevantElementsAreOmitted.watch⟩, ⟨elementsOfFeaturesNeedThem.watch⟩, ⟨elementsOfFeaturesAreOptional.watch⟩, ⟨featuresApplyFurther.watch⟩, ⟨defaultNotificationsHaveFeatures.watch⟩,
    ⟨notificationsMayTellTheFeatures.watch⟩, ⟨unknownElementsAreIgnored.watch⟩, ⟨onlyNegotiatedFeaturesAreUsed.watch⟩, ⟨allFeaturesAreRegistered.watch⟩, ⟨elementsAreExtensible.watch⟩,
    ⟨queryParametersMayBeAdded.watch⟩, ⟨newParametersHaveAFeature.watch⟩, ⟨oneFeatureMayCoverSeveral.watch⟩, ⟨supportIsCheckedFirst.watch⟩, ⟨unfilteredResultIsExpected.watch⟩,
    ⟨returnedFeaturesMayBeUsed.watch⟩, ⟨newParametersAreChecked.watch⟩, ⟨breakingParametersNeedKnownSupport.watch⟩]
  scenario := featureDecisionScenario
  together := Or.inr (by decide +kernel)

def securityMessageScenario : List Event := List.flatten
  [courseOfMessage 1 tokenIsABearerToken.respected, courseOfMessage 2 tokenRequestHasNoAuthorization.respected, courseOfMessage 3 refusedRequestIsNotRepeated.respected,
   courseOfMessage 4 refusalWithoutValidToken.respected, courseOfMessage 5 refusalForScope.respected, courseOfMessage 6 missingClaimsMayBeNamed.respected,
   courseOfMessage 7 mismatchedClaimsMayBeNamed.respected, courseOfMessage 8 assertionIsInTheRequest.respected, courseOfMessage 9 sourceAssertionIsPassedOn.respected,
   courseOfMessage 10 existingSubscriptionIsUpdated.respected]

def securityMessageSubject : Subject where
  title := "5G services: messages about authorization and security between networks"
  members := [⟨tokenIsABearerToken.watch⟩, ⟨tokenRequestHasNoAuthorization.watch⟩, ⟨refusedRequestIsNotRepeated.watch⟩, ⟨refusalWithoutValidToken.watch⟩, ⟨refusalForScope.watch⟩,
    ⟨missingClaimsMayBeNamed.watch⟩, ⟨mismatchedClaimsMayBeNamed.watch⟩, ⟨assertionIsInTheRequest.watch⟩, ⟨sourceAssertionIsPassedOn.watch⟩, ⟨existingSubscriptionIsUpdated.watch⟩]
  scenario := securityMessageScenario
  together := Or.inr (by decide +kernel)

def securityDecisionScenario : List Event := List.flatten
  [courseOf 1 oauthMayBeUsed.respected, courseOf 2 notificationsHaveNoToken.respected, courseOf 3 nrfIssuesTokens.respected, courseOf 4 tokenIsValidatedFirst.respected,
   courseOf 5 serviceNameMayBeEnough.respected, courseOf 6 serviceNameIsNotAlwaysEnough.respected, courseOf 7 operationScopeMayBeRequired.respected, courseOf 8 scopesComeFromTheProfile.respected,
   courseOf 9 requestWithoutTokenIsDecided.respected, courseOf 10 repeatMayHaveANewToken.respected, courseOf 11 applicationLayerIsProtected.respected, courseOf 12 joseProtectsN32.respected,
   courseOf 13 assertionsMayAuthenticate.respected, courseOf 14 assertionIsVerified.respected, courseOf 15 dccfFollowsTheProcedure.respected, courseOf 16 dccfTargetsTheSubscription.respected,
   courseOf 17 subscriptionMayBeModified.respected, courseOf 18 fittingSubscriptionMayBeRepeated.respected, courseOf 19 acceptanceAuthorizesTheSource.respected]

def securityDecisionSubject : Subject where
  title := "5G services: decisions about authorization and security between networks"
  members := [⟨oauthMayBeUsed.watch⟩, ⟨notificationsHaveNoToken.watch⟩, ⟨nrfIssuesTokens.watch⟩, ⟨tokenIsValidatedFirst.watch⟩, ⟨serviceNameMayBeEnough.watch⟩, ⟨serviceNameIsNotAlwaysEnough.watch⟩,
    ⟨operationScopeMayBeRequired.watch⟩, ⟨scopesComeFromTheProfile.watch⟩, ⟨requestWithoutTokenIsDecided.watch⟩, ⟨repeatMayHaveANewToken.watch⟩, ⟨applicationLayerIsProtected.watch⟩,
    ⟨joseProtectsN32.watch⟩, ⟨assertionsMayAuthenticate.watch⟩, ⟨assertionIsVerified.watch⟩, ⟨dccfFollowsTheProcedure.watch⟩, ⟨dccfTargetsTheSubscription.watch⟩, ⟨subscriptionMayBeModified.watch⟩,
    ⟨fittingSubscriptionMayBeRepeated.watch⟩, ⟨acceptanceAuthorizesTheSource.watch⟩]
  scenario := securityDecisionScenario
  together := Or.inr (by decide +kernel)

def priorityMessageScenario : List Event := List.flatten
  [courseOfMessage 1 requestHasItsPriority.respected, courseOfMessage 2 otherPriorityIsInTheResponse.respected, courseOfMessage 3 relaysKeepThePriority.respected,
   courseOfMessage 4 relaysMayChangeThePriority.respected,
   [say 5001 5001 "AMF" (SbiAct.configured anAmf), say 5002 5002 "UDM" (SbiAct.configured { aUdm with judged := false }), asks 5003 5003 "UDM" "AMF" 5001 (aGet [("3gpp-sbi-message-priority", "5")]), answers 5004 5004 "AMF" "UDM" 5001 (aResponse 204),
   say 5005 5005 "AMF" (SbiAct.takesPriority 5001 true 5), asks 5006 5006 "UDM" "AMF" 5002 aGet, say 5007 5007 "AMF" (SbiAct.takesPriority 5002 false 24),
   say 5008 5008 "AMF" (SbiAct.assignsPriorities .priorityService 2 .emergencyCall 3 false), say 5009 5009 "AMF" (SbiAct.assignsPriorities .failureDeregistersUser 10 .ofNonRegisteredUser 20 false)]]

def priorityMessageSubject : Subject where
  title := "5G services: messages about priority of messages"
  members := [⟨requestHasItsPriority.watch⟩, ⟨otherPriorityIsInTheResponse.watch⟩, ⟨relaysKeepThePriority.watch⟩, ⟨relaysMayChangeThePriority.watch⟩, ⟨priorityIsThatOfTheHeader.watch⟩,
    ⟨classesHaveTheirOrder.watch⟩, ⟨requestsThatDeregisterComeBefore.watch⟩]
  scenario := priorityMessageScenario
  together := Or.inr (by decide +kernel)

def priorityDecisionScenario : List Event := List.flatten
  [courseOf 1 streamPriorityIsNotTheMechanism.respected, courseOf 2 headerDecidesThePriority.respected, courseOf 3 streamPriorityIsIgnored.respected, courseOf 4 prioritiesAreCoordinated.respected,
   courseOf 5 highPrioritiesMayBeKeptRare.respected, courseOf 6 valuesAreTheSameEverywhere.respected, courseOf 7 priorityServicesBlockOthers.respected,
   courseOf 8 priorityServiceHasItsValue.respected, courseOf 9 priorityMessagesMayBeRanked.respected, courseOf 10 requestsArePrioritised.respected, courseOf 11 weightFollowsTheHeader.respected,
   courseOf 12 responsesArePrioritised.respected, courseOf 13 requestsAreHandledByPriority.respected, courseOf 14 throttlingFollowsTheHeader.respected, courseOf 15 throttlingIgnoresStreams.respected,
   courseOf 16 serverSetsNoStreamPriority.respected, courseOf 17 priorityMayChooseTheRoute.respected, courseOf 18 responsesHaveNoChoiceOfRoute.respected,
   courseOf 19 priorityMayOrderTheRelay.respected, courseOf 20 trafficMayBeMarked.respected, courseOf 21 eachDscpHasItsConnection.respected, courseOf 22 connectionHasOneDscp.respected,
   courseOf 23 priorityChoosesTheConnection.respected]

def priorityDecisionSubject : Subject where
  title := "5G services: decisions about priority of messages"
  members := [⟨streamPriorityIsNotTheMechanism.watch⟩, ⟨headerDecidesThePriority.watch⟩, ⟨streamPriorityIsIgnored.watch⟩, ⟨prioritiesAreCoordinated.watch⟩, ⟨highPrioritiesMayBeKeptRare.watch⟩,
    ⟨valuesAreTheSameEverywhere.watch⟩, ⟨priorityServicesBlockOthers.watch⟩, ⟨priorityServiceHasItsValue.watch⟩, ⟨priorityMessagesMayBeRanked.watch⟩, ⟨requestsArePrioritised.watch⟩,
    ⟨weightFollowsTheHeader.watch⟩, ⟨responsesArePrioritised.watch⟩, ⟨requestsAreHandledByPriority.watch⟩, ⟨throttlingFollowsTheHeader.watch⟩, ⟨throttlingIgnoresStreams.watch⟩,
    ⟨serverSetsNoStreamPriority.watch⟩, ⟨priorityMayChooseTheRoute.watch⟩, ⟨responsesHaveNoChoiceOfRoute.watch⟩, ⟨priorityMayOrderTheRelay.watch⟩, ⟨trafficMayBeMarked.watch⟩,
    ⟨eachDscpHasItsConnection.watch⟩, ⟨connectionHasOneDscp.watch⟩, ⟨priorityChoosesTheConnection.watch⟩]
  scenario := priorityDecisionScenario
  together := Or.inr (by decide +kernel)

def correlationMessageScenario : List Event := List.flatten
  [courseOfMessage 1 optionsAnswerNamesTheEncodings.respected, courseOfMessage 2 unsupportedEncodingIsRefused.respected, courseOfMessage 3 successMayNameTheEncodings.respected,
   courseOfMessage 4 requestMayNameTheEncodings.respected, courseOfMessage 5 requestMayTellItsTimeout.respected, courseOfMessage 6 resentRequestHasNewTimes.respected,
   courseOfMessage 7 relayMayKeepTheTimes.respected, courseOfMessage 8 relayKeepsTheTimeout.respected, courseOfMessage 9 upstreamRequestMayHaveTimes.respected,
   courseOfMessage 10 upstreamTimeIsShorter.respected, courseOfMessage 11 ueMayBeNamed.respected, courseOfMessage 12 oneIdentifierOfEachType.respected, courseOfMessage 13 supiIsPreferred.respected,
   courseOfMessage 14 responseMayNameTheSameUe.respected, courseOfMessage 15 successMayNameTheUe.respected, courseOfMessage 16 errorDoesNotNameTheUe.respected,
   courseOfMessage 17 notificationsNameTheStoredUe.respected, courseOfMessage 18 scpKeepsTheCorrelation.respected, courseOfMessage 19 seppMayRemoveTheCorrelation.respected]

def correlationMessageSubject : Subject where
  title := "5G services: messages about encodings, late requests and correlation"
  members := [⟨optionsAnswerNamesTheEncodings.watch⟩, ⟨unsupportedEncodingIsRefused.watch⟩, ⟨successMayNameTheEncodings.watch⟩, ⟨requestMayNameTheEncodings.watch⟩, ⟨requestMayTellItsTimeout.watch⟩,
    ⟨resentRequestHasNewTimes.watch⟩, ⟨relayMayKeepTheTimes.watch⟩, ⟨relayKeepsTheTimeout.watch⟩, ⟨upstreamRequestMayHaveTimes.watch⟩, ⟨upstreamTimeIsShorter.watch⟩, ⟨ueMayBeNamed.watch⟩,
    ⟨oneIdentifierOfEachType.watch⟩, ⟨supiIsPreferred.watch⟩, ⟨responseMayNameTheSameUe.watch⟩, ⟨successMayNameTheUe.watch⟩, ⟨errorDoesNotNameTheUe.watch⟩, ⟨notificationsNameTheStoredUe.watch⟩,
    ⟨scpKeepsTheCorrelation.watch⟩, ⟨seppMayRemoveTheCorrelation.watch⟩]
  scenario := correlationMessageScenario
  together := Or.inr (by decide +kernel)

def peerMessageScenario : List Event := List.flatten
  [courseOfMessage 1 messagesNameTheirNfs.respected, courseOfMessage 2 responseSwapsThePeers.respected, courseOfMessage 3 newInstanceIsTold.respected, courseOfMessage 4 relaysNameTheScps.respected,
   courseOfMessage 5 relayErrorNamesTheRelay.respected]

def peerMessageSubject : Subject where
  title := "5G services: messages about NF peer information"
  members := [⟨messagesNameTheirNfs.watch⟩, ⟨responseSwapsThePeers.watch⟩, ⟨newInstanceIsTold.watch⟩, ⟨relaysNameTheScps.watch⟩, ⟨relayErrorNamesTheRelay.watch⟩]
  scenario := peerMessageScenario
  together := Or.inr (by decide +kernel)

def correlationDecisionScenario : List Event := List.flatten
  [courseOf 1 optionsMayBeAsked.respected, courseOf 2 acceptEncodingMayTeach.respected, courseOf 3 notifEncodingMayTeach.respected, courseOf 4 clocksAreSynchronized.respected,
   courseOf 5 lateDetectionMayBeUsed.respected, courseOf 6 lateDetectionNeedsThePolicy.respected, courseOf 7 timeoutIsChecked.respected, courseOf 8 timeoutMayBeCheckedAgain.respected,
   courseOf 9 lateRequestMayBeRefused.respected, courseOf 10 upstreamResourcesAreReleased.respected, courseOf 11 ueIdentifierIsStored.respected, courseOf 12 ueIdentifierRespectsSecurity.respected,
   courseOf 13 identifiersMayBeForbidden.respected, courseOf 14 scpCopiesTheCorrelation.respected]

def correlationDecisionSubject : Subject where
  title := "5G services: decisions about encodings, late requests and correlation"
  members := [⟨optionsMayBeAsked.watch⟩, ⟨acceptEncodingMayTeach.watch⟩, ⟨notifEncodingMayTeach.watch⟩, ⟨clocksAreSynchronized.watch⟩, ⟨lateDetectionMayBeUsed.watch⟩,
    ⟨lateDetectionNeedsThePolicy.watch⟩, ⟨timeoutIsChecked.watch⟩, ⟨timeoutMayBeCheckedAgain.watch⟩, ⟨lateRequestMayBeRefused.watch⟩, ⟨upstreamResourcesAreReleased.watch⟩,
    ⟨ueIdentifierIsStored.watch⟩, ⟨ueIdentifierRespectsSecurity.watch⟩, ⟨identifiersMayBeForbidden.watch⟩, ⟨scpCopiesTheCorrelation.watch⟩]
  scenario := correlationDecisionScenario
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
