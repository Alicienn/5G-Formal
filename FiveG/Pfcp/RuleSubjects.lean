import FiveG.Pfcp.RuleScenarios

/-! The rules of the packet forwarding model, of policy and charging control and of Ethernet traffic, by subject: what a system must respect together. -/
namespace FiveG.Pfcp

/-- What the CP function provisions for the detection of packets: PDRs, Traffic Endpoints, filters, and QERs that several sessions share. -/
def packetDetectionRules : Subject where
  title := "Provisioning PDRs, Traffic Endpoints and SDF filters"
  members := [⟨sessionMayCorrespondTo.watch⟩, ⟨pdrHasItsPdi.watch⟩, ⟨pdrHasOneFar.watch⟩, ⟨pdrIdentifiesItsSession.watch⟩,
    ⟨pdrMayHave.watch⟩, ⟨pdrOptionsNeedTheirCondition.watch⟩, ⟨rulesStayInTheirSession.watch⟩, ⟨ruleIdsAreUnique.watch⟩,
    ⟨noTwoPdrsWithTheSameMatch.watch⟩, ⟨pdrsMayShareMatchFields.watch⟩, ⟨sessionsDoNotOverlap.watch⟩, ⟨theseSessionsMayOverlap.watch⟩,
    ⟨wildcardPdrMayCatchTheRest.watch⟩, ⟨correlatedQersAreTheSame.watch⟩, ⟨correlationCoversAllPdrs.watch⟩, ⟨correlationIsForAnApn.watch⟩,
    ⟨correlationMayComeBeforeAMove.watch⟩, ⟨pdiOptimizationShouldBeSupported.watch⟩, ⟨endpointNeedsTheOptimization.watch⟩, ⟨trafficEndpointMayHave.watch⟩, ⟨endpointParametersAreNotRepeated.watch⟩,
    ⟨trafficEndpointMayBeUpdated.watch⟩, ⟨returnedFteidIsStored.watch⟩, ⟨endpointShouldBeConfirmedFirst.watch⟩, ⟨flowDescriptionIsCopied.watch⟩,
    ⟨filterFromTheCpFunctionNamesItsEnds.watch⟩, ⟨macAddressesAreSetAsDownlink.watch⟩, ⟨bidirectionalFilterIsDefinedOnce.watch⟩, ⟨filterMayBeNamedByItsId.watch⟩]
  scenario := provisioningScenario
  together := Or.inr (by decide +kernel)

/-- How the UP function finds the session and the PDR of a packet, and applies filters and PFDs. -/
def packetLookup : Subject where
  title := "Finding the PDR of a packet"
  members := [⟨highestPrecedenceIsTaken.watch⟩, ⟨lookupGoesOnOnlyForReplication.watch⟩, ⟨wildcardPdrComesLast.watch⟩, ⟨packetMatchesEveryField.watch⟩,
    ⟨ruleIdsAreKeptApart.watch⟩, ⟨translationComesBeforeTheFar.watch⟩, ⟨filterIsSwappedForTheUplink.watch⟩, ⟨sharedFilterServesAllItsPdrs.watch⟩,
    ⟨applicationIsDetectedByItsPfds.watch⟩]
  scenario := lookupScenario
  together := Or.inr (by decide +kernel)

/-- What the CP function provisions to have the usage measured and reported. -/
def usageReportingRules : Subject where
  title := "Provisioning URRs"
  members := [⟨usageIsMeasuredByUrrs.watch⟩, ⟨urrGivesItsTriggers.watch⟩, ⟨urrMayHave.watch⟩, ⟨urrOptionsNeedTheirCondition.watch⟩,
    ⟨limitsMayHaveTheirTriggers.watch⟩, ⟨envelopeHasItsTrigger.watch⟩, ⟨envelopeMayHoldMoreThanTime.watch⟩, ⟨chargingMayBePaused.watch⟩,
    ⟨pauseFlagsNeedTheFeature.watch⟩, ⟨usageMayBeQueried.watch⟩, ⟨unlimitedReportsNeedANullLength.watch⟩, ⟨inactiveUrrMayBeResumed.watch⟩,
    ⟨creditPoolHasItsUrr.watch⟩, ⟨creditPoolMayReportAtItsLimits.watch⟩, ⟨poolLimitIsTheWeightedSum.watch⟩, ⟨linkedReportHasTriggerAndUrr.watch⟩,
    ⟨severalUrrsMayBeLinked.watch⟩, ⟨endMarkerMayNeedTwoPdrs.watch⟩, ⟨endMarkerIsAskedInACreateUrr.watch⟩, ⟨bufferedDataIsSentAfterTheMarker.watch⟩]
  scenario := usageScenario
  together := Or.inr (by decide +kernel)

/-- How the UP function measures the usage, when it reports it, and what follows for the quotas and the counts. -/
def usageMeasured : Subject where
  title := "Measuring usage and enforcing quotas"
  members := [⟨limitIsReportedByItsTrigger.watch⟩, ⟨withoutQuotaForwardingStops.watch⟩, ⟨newQuotaReleasesTheBuffer.watch⟩, ⟨newLimitCountsWhatIsMeasured.watch⟩,
    ⟨thresholdIsResetAtTheMonitoringTime.watch⟩, ⟨thresholdsApplyAfterEnforcement.watch⟩, ⟨timeMeteringStarts.watch⟩, ⟨reportsComeSoonAfterTheMonitoringTime.watch⟩, ⟨timeIsMeteredByItsMechanism.watch⟩,
    ⟨usageIsReportedWhenThereIsACause.watch⟩, ⟨reportNamesItsTrigger.watch⟩, ⟨endMarkerIsDiscarded.watch⟩, ⟨reportStartsTheCountAgain.watch⟩,
    ⟨reportIsTakenFromTheQuota.watch⟩, ⟨reportingGoesOn.watch⟩, ⟨urrIsStoppedKeptOrStored.watch⟩, ⟨queryUsesTheOldDefinition.watch⟩,
    ⟨numberOfReportsIsNotExceeded.watch⟩, ⟨poolUsageIsTheWeightedSum.watch⟩, ⟨poolLimitsAreEnforced.watch⟩, ⟨redundantPacketsAreCountedOnce.watch⟩]
  scenario := measuringScenario
  together := Or.inr (by decide +kernel)

/-- What the usage reports hold, how they are numbered, and what becomes of those that a deletion leaves. -/
def usageReportsSent : Subject where
  title := "Usage reports in the messages"
  members := [⟨reportsAreNumbered.watch⟩, ⟨reportHasATrigger.watch⟩, ⟨volumeHasAllItsCounters.watch⟩, ⟨eventReportsHaveNoMeasurement.watch⟩,
    ⟨queryReferenceComesBack.watch⟩, ⟨usageIsDividedByTheMonitoringTime.watch⟩, ⟨severalUsagesBeforeMayBeReported.watch⟩, ⟨usageIsReportedOnBothSidesOfEnforcement.watch⟩,
    ⟨usageMayLeadToAModification.watch⟩, ⟨additionalReportsAreAnnounced.watch⟩, ⟨totalOfReportsIsTold.watch⟩, ⟨moreReportsMayBeMarked.watch⟩,
    ⟨lastReportIsNotMarkedAsFollowed.watch⟩, ⟨sessionWaitsForItsReports.watch⟩, ⟨unansweredReportsAreTold.watch⟩, ⟨cpShouldWaitForUnansweredReports.watch⟩,
    ⟨additionalReportsMayBeSupported.watch⟩, ⟨partialSuccessIsAnnounced.watch⟩, ⟨quotaIsWithoutRedundantTraffic.watch⟩]
  scenario := usageReportScenario
  together := Or.inr (by decide +kernel)

/-- One FAR forwards the uplink and eliminates the redundant packets of the two tunnels that its PDR detects. -/
def eliminationSubject : Subject where
  title := "Elimination of redundant packets"
  members := [⟨actionsHaveTheirParameters.watch⟩, ⟨eliminationHasItsDetection.watch⟩]
  scenario := eliminationScenario
  together := Or.inr (by decide +kernel)

/-- FARs and BARs, the downlink data that they buffer and announce, and rules that cannot be applied. -/
def forwardingAndBuffering : Subject where
  title := "Forwarding, buffering and accepting a request in part"
  members := [⟨actionsHaveTheirParameters.watch⟩, ⟨parametersMayStay.watch⟩, ⟨farMayAsk.watch⟩, ⟨farOptionsNeedTheirFeature.watch⟩,
    ⟨actionsMayBeCombined.watch⟩, ⟨farsMayDiffer.watch⟩, ⟨headerShouldBeEnriched.watch⟩, ⟨packetsAreTreatedAsTheFarSays.watch⟩,
    ⟨firstPacketIsNotified.watch⟩, ⟨downlinkReportNamesItsPdrs.watch⟩, ⟨packetSizesAreReported.watch⟩, ⟨oneServiceInformationForEachPdr.watch⟩, ⟨sizesAreReportedForEachFlow.watch⟩, ⟨serviceInformationFollowsItsPdr.watch⟩, ⟨pagingPolicyCopiesTheDscp.watch⟩, ⟨barMayHave.watch⟩,
    ⟨barOptionsNeedTheirCondition.watch⟩, ⟨atMostOneBar.watch⟩, ⟨barMayServeAllFars.watch⟩, ⟨notificationWaitsForTheDelay.watch⟩,
    ⟨excessPacketsAreDiscarded.watch⟩, ⟨bufferingEnds.watch⟩, ⟨cpMayKeepTheBufferingTime.watch⟩, ⟨partialAnswerNamesTheRules.watch⟩, ⟨failureIsRefusedWithoutTheFeature.watch⟩,
    ⟨failedRulesAreFound.watch⟩]
  scenario := forwardingModelScenario
  together := Or.inr (by decide +kernel)

/-- QERs, MARs and SRRs, and what the two functions do with them. -/
def qosAndSteering : Subject where
  title := "QoS, Reflective QoS, multi-access and session reporting rules"
  members := [⟨qosNeedsAQer.watch⟩, ⟨qerMayAsk.watch⟩, ⟨qerOptionsNeedTheirCondition.watch⟩, ⟨reflectiveQosHasItsIndication.watch⟩,
    ⟨reflectiveQosMayBeVerified.watch⟩, ⟨reflectiveQosIsStopped.watch⟩, ⟨verificationEndsAfterReflectiveQos.watch⟩, ⟨bothGatewaysAreSupported.watch⟩,
    ⟨oneSessionMayServeBothGateways.watch⟩, ⟨atsssNeedsTheMar.watch⟩, ⟨multiAccessPdrHasOneMar.watch⟩, ⟨marSaysHowToSteer.watch⟩,
    ⟨marMayHave.watch⟩, ⟨marOptionsNeedTheirCondition.watch⟩, ⟨severalMarsMayBeProvisioned.watch⟩, ⟨marsMayShareFars.watch⟩,
    ⟨eachFunctionalityHasItsPdr.watch⟩, ⟨trafficIsDistributedByTheMar.watch⟩, ⟨upfMayChooseItsPercentages.watch⟩, ⟨weightsAreDefaultPercentages.watch⟩, ⟨ueMayTellItsSplit.watch⟩,
    ⟨srrMayAsk.watch⟩, ⟨srrNamesItsEvents.watch⟩, ⟨srrSaysWhereReportsGo.watch⟩, ⟨srrMayBeModified.watch⟩,
    ⟨eventsMayBeStopped.watch⟩, ⟨stoppedEventsAreNotReported.watch⟩, ⟨eventIsReportedToTheCpFunction.watch⟩]
  scenario := steeringScenario
  together := Or.inr (by decide +kernel)

/-- What a PCC rule becomes in PDRs, FARs, QERs and URRs, and how the UP function enforces it. -/
def policyControl : Subject where
  title := "Service data flows: detection, gate, QoS, marking, redirection and steering"
  members := [⟨unmatchedPacketsShouldBeDropped.watch⟩, ⟨unmatchedPacketsAreDropped.watch⟩, ⟨serviceIsDetectedByThePdi.watch⟩, ⟨downlinkIsMappedByItsFar.watch⟩,
    ⟨uplinkBindingIsVerified.watch⟩, ⟨gatingNeedsAGateStatus.watch⟩, ⟨closedGateDiscards.watch⟩, ⟨oneQerServesTheWholeAggregate.watch⟩,
    ⟨qerMayServeBothDirections.watch⟩, ⟨rateOfTheDirectionIsEnforced.watch⟩, ⟨precedenceFollowsThePccRule.watch⟩, ⟨downlinkMarkingHasItsQer.watch⟩,
    ⟨downlinkMarkingMayBeStopped.watch⟩, ⟨downlinkIsMarkedWhileAsked.watch⟩, ⟨dscpIsInTheInnerHeader.watch⟩, ⟨markedTrafficIsFoundByItsDscp.watch⟩,
    ⟨keyHasItsUrrOnAllItsPdrs.watch⟩, ⟨eachKeyHasAUrr.watch⟩, ⟨redirectionHasItsFar.watch⟩, ⟨otherRedirectionMayGoToCore.watch⟩,
    ⟨redirectionIsEnforced.watch⟩, ⟨steeringHasItsFar.watch⟩, ⟨steeringIsEnforced.watch⟩, ⟨serviceLanTrafficHasItsSource.watch⟩]
  scenario := policyScenario
  together := Or.inr (by decide +kernel)

/-- Pre-defined PCC rules, quotas, the reporting of applications, the marking of the transport level, and PDRs with an activation time. -/
def chargingAndPredefinedRules : Subject where
  title := "Pre-defined rules, charging, application reporting and deferred rules"
  members := [⟨predefinedPccRuleMayBeEnforced.watch⟩, ⟨predefinedMayBeNamedByTheirIds.watch⟩, ⟨predefinedIdsAreNotProvisioned.watch⟩, ⟨twoActivationsAreMergedOrRefused.watch⟩,
    ⟨predefinedRulesAreEnforced.watch⟩, ⟨predefinedReportsAreHandled.watch⟩, ⟨reportMayHaveAPredefinedUrr.watch⟩, ⟨namedRulesAreTurnedOffByName.watch⟩,
    ⟨numberedRulesMayBeRemoved.watch⟩, ⟨chargingRequirementsAreKept.watch⟩, ⟨quotaIsProvisioned.watch⟩, ⟨finalQuotaRedirects.watch⟩,
    ⟨httpPacketShouldBeKept.watch⟩, ⟨tariffChangeMayUseTheMonitoringTime.watch⟩, ⟨applicationReportingHasItsTriggers.watch⟩, ⟨applicationMayWaitForItsQuota.watch⟩,
    ⟨quotaActionFollowsTheSdfHandling.watch⟩, ⟨unsolicitedReportingHasNoUeAddress.watch⟩, ⟨unsolicitedReportingMayHaveItsSession.watch⟩, ⟨applicationReportSaysWhatWasDetected.watch⟩,
    ⟨transportMarkingIsInTheFar.watch⟩, ⟨transportMarkingMayChange.watch⟩, ⟨farMayAskForMarking.watch⟩, ⟨importanceMarkingNeedsItsFeatures.watch⟩,
    ⟨transportIsMarked.watch⟩, ⟨incomingMarkingMayBeReused.watch⟩, ⟨incomingMarkingNeedsTheAnchor.watch⟩, ⟨deferredRuleHasItsTimes.watch⟩,
    ⟨deferredTimesNeedTheFeature.watch⟩, ⟨pdrIsActiveByItsTimes.watch⟩, ⟨inactivePdrIsKeptButNotUsed.watch⟩]
  scenario := ruleUseScenario
  together := Or.inr (by decide +kernel)

/-- The packet rates of a serving PLMN, of small data and of an APN, and the QoS differentiation in an untrusted access. -/
def packetRateControl : Subject where
  title := "Packet rate control and IPsec child SAs"
  members := [⟨packetRateMayHave.watch⟩, ⟨packetRateHasItsQer.watch⟩, ⟨bothRatesMayBeControlled.watch⟩, ⟨packetsBeyondTheRateWait.watch⟩,
    ⟨rateStatusComesFirst.watch⟩, ⟨rateStatusIsReportedAtRelease.watch⟩, ⟨rateControlFollowsTheMove.watch⟩, ⟨rateStatusIsQueriedAtTheMove.watch⟩,
    ⟨interworkingTunnelsAreNotLimited.watch⟩, ⟨childSaHasItsPdr.watch⟩, ⟨childSaMayBeAnApplication.watch⟩, ⟨childSaMayHaveItsQer.watch⟩,
    ⟨childSaMayBeReportedAtItsStart.watch⟩, ⟨childSaMayBeMarked.watch⟩]
  scenario := rateScenario
  together := Or.inr (by decide +kernel)

/-- Ethernet filters, address resolution, MAC addresses, VLAN tags and the relocation of the anchor. -/
def ethernetTraffic : Subject where
  title := "Ethernet PDU sessions"
  members := [⟨ethernetSessionSaysItsType.watch⟩, ⟨ethernetFilterMayMatch.watch⟩, ⟨ipFilterNeedsItsEthertype.watch⟩, ⟨sessionInformationMatchesItsTraffic.watch⟩,
    ⟨tagMatchesItsSpecifiedFields.watch⟩, ⟨anchorMayBeAskedForMore.watch⟩, ⟨addressResolutionHasItsRules.watch⟩, ⟨addressResolutionGoesWhereAsked.watch⟩,
    ⟨smfAnswersWhatItRedirected.watch⟩, ⟨macReportingHasItsUrr.watch⟩, ⟨absentAddressesMayBeReported.watch⟩, ⟨ethernetTimerGoesWithTheTrigger.watch⟩,
    ⟨macAddressesAreReported.watch⟩, ⟨addressesMayBeHandedOver.watch⟩, ⟨handedOverAddressesNeedTheFeature.watch⟩, ⟨handedOverAddressesAreAssociated.watch⟩,
    ⟨switchesMayBeUpdated.watch⟩, ⟨onlyAllowedTagsPass.watch⟩, ⟨allowedTagsAreInTheFilters.watch⟩, ⟨vlanHandlingHasItsRules.watch⟩,
    ⟨handledAndAllowedTagsGoTogether.watch⟩]
  scenario := ethernetScenario
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
