import FiveG.Pfcp.ServiceScenarios

/-! The rules of the services of 5.20 to 5.31 that hold together, each group with one course of events. -/
namespace FiveG.Pfcp

/-- MA PDU sessions and their tunnels. -/
def steeringRules : Subject where
  title := "PFCP: MA PDU sessions and their tunnels"
  members := [
    ⟨accessesMayBeCombined.watch⟩, ⟨combinationNeedsTheUe.watch⟩, ⟨nonThreeGppAccessMayBeOfAnyKind.watch⟩, ⟨eachFlowHasOneFunctionality.watch⟩, ⟨proxyMaySpeakWithTheUe.watch⟩, ⟨anchorSupportsTheSteering.watch⟩,
    ⟨steeringFitsTheSession.watch⟩, ⟨eachAccessHasItsTunnel.watch⟩, ⟨tunnelFitsItsCore.watch⟩, ⟨dedicatedBearersMayHaveTheirTunnels.watch⟩, ⟨marLeadsToTheBearerOfItsFlow.watch⟩, ⟨flowsOfOneBearerMayShareTheFar.watch⟩]
  scenario := steeringCourse
  together := Or.inr (by decide +kernel)

/-- Steering functionalities and multipath proxies. -/
def proxiesRules : Subject where
  title := "PFCP: Steering functionalities and multipath proxies"
  members := [
    ⟨neededSteeringIsActivated.watch⟩, ⟨mpquicNeedsItsFeature.watch⟩, ⟨steeringMayBeCombined.watch⟩, ⟨atsssControlMayBeUpdated.watch⟩, ⟨atsssParametersAreReturned.watch⟩, ⟨uplinkPdrSaysMultipath.watch⟩,
    ⟨multipathTrafficGoesThroughTheProxy.watch⟩, ⟨proxyStoresItsEntry.watch⟩, ⟨routableAddressMayBeUsed.watch⟩, ⟨multipathTrafficMayBeDetected.watch⟩, ⟨proxyTypeSaysWhatItServes.watch⟩, ⟨proxyAddressesMayBeCommon.watch⟩,
    ⟨dualStackGetsBothFamilies.watch⟩, ⟨ethernetShouldGetBothFamilies.watch⟩, ⟨mpquicProxyRelays.watch⟩]
  scenario := proxiesCourse
  together := Or.inr (by decide +kernel)

/-- Access performance and access availability. -/
def performanceRules : Subject where
  title := "PFCP: Access performance and access availability"
  members := [
    ⟨pmfControlSaysWhatToMeasure.watch⟩, ⟨rttWithoutPmfShouldBeAsked.watch⟩, ⟨pmfAddressesAreReturned.watch⟩, ⟨otherGbrTrafficHasNoMar.watch⟩, ⟨accessChangeIsReported.watch⟩, ⟨marFollowsTheAccesses.watch⟩,
    ⟨transientLossIsNotified.watch⟩, ⟨returnShouldBeNotified.watch⟩, ⟨removedAccessGetsNoTraffic.watch⟩, ⟨lostAccessShouldGetNoTraffic.watch⟩, ⟨pmfProceduresMayBeStarted.watch⟩, ⟨pmfProceduresComeFromTheRightSide.watch⟩,
    ⟨pmfpUsesItsFlow.watch⟩, ⟨pmfpMessagesAreHandled.watch⟩, ⟨splitOfTheUeMayBeApplied.watch⟩, ⟨splitOfTheUeNeedsItsMode.watch⟩, ⟨originalSplitIsKept.watch⟩, ⟨duplicationMayBeSuspended.watch⟩,
    ⟨suspensionNeedsRedundantSteering.watch⟩]
  scenario := performanceCourse
  together := Or.inr (by decide +kernel)

/-- UPFs controlled by a set of SMFs. -/
def setsRules : Subject where
  title := "PFCP: UPFs controlled by a set of SMFs"
  members := [
    ⟨severalAssociationsAreSupported.watch⟩, ⟨oneAssociationMayBeSupported.watch⟩, ⟨oneAssociationStandsForTheSet.watch⟩, ⟨associationOfTheSetIsSingle.watch⟩, ⟨eachSmfNamesItsSet.watch⟩, ⟨eachSmfHasItsAssociation.watch⟩,
    ⟨alternativesMayBeGiven.watch⟩, ⟨fseidIsUniqueInTheSet.watch⟩, ⟨seidMayRepeatInTheSet.watch⟩, ⟨anySmfMayAsk.watch⟩, ⟨otherSmfIsAllowed.watch⟩, ⟨newSmfGivesItsNodeId.watch⟩, ⟨fseidMayBeUpdated.watch⟩]
  scenario := setsCourse
  together := Or.inr (by decide +kernel)

/-- From one SMF of a set to another. -/
def takeoverRules : Subject where
  title := "PFCP: From one SMF of a set to another"
  members := [
    ⟨upfTurnsToAnotherEntity.watch⟩, ⟨alternativeIsChosenInOrder.watch⟩, ⟨otherAlternativeMayBeUsed.watch⟩, ⟨oldFseidComesAlong.watch⟩, ⟨moveHasItsReportType.watch⟩, ⟨reasonOfTheMoveMayBeGiven.watch⟩,
    ⟨smfTakesTheSessionOver.watch⟩, ⟨requestMayGoToAnotherSmf.watch⟩, ⟨redirectionNamesTheNewEntity.watch⟩, ⟨newEntityGivesItsFseid.watch⟩, ⟨newEntityMayGiveItsTunnel.watch⟩, ⟨newTunnelIsUsed.watch⟩]
  scenario := takeoverCourse
  together := Or.inr (by decide +kernel)

/-- Restoration within a set of SMFs. -/
def restorationRules : Subject where
  title := "PFCP: Restoration within a set of SMFs"
  members := [
    ⟨heartbeatFailureStartsRestoration.watch⟩, ⟨sessionsMoveToTheSet.watch⟩, ⟨failedPeerLosesItsAssociation.watch⟩, ⟨setIdMayBeUpdated.watch⟩, ⟨newSetIdIsUsed.watch⟩, ⟨restorationIdMayBeGiven.watch⟩, ⟨oneGroupIdAtMost.watch⟩,
    ⟨groupIdIsStored.watch⟩, ⟨sessionsMayBeMovedTogether.watch⟩]
  scenario := restorationCourse
  together := Or.inr (by decide +kernel)

/-- 5G VN groups and IPTV. -/
def groupsRules : Subject where
  title := "PFCP: 5G VN groups and IPTV"
  members := [
    ⟨groupTrafficTakesTwoSteps.watch⟩, ⟨groupForwardingNeedsTheFeature.watch⟩, ⟨groupTrafficMayBeForwarded.watch⟩, ⟨learningIsAskedInThePdr.watch⟩, ⟨pinMayUseGroupCommunication.watch⟩, ⟨memberSessionKeepsTrafficApart.watch⟩,
    ⟨onlyGroupTrafficIsInternal.watch⟩, ⟨groupLevelSessionDoesNotUseN6.watch⟩, ⟨upfServesIptv.watch⟩, ⟨multicastRequestsAreControlled.watch⟩, ⟨multicastRequestsMayBeNarrowed.watch⟩, ⟨joinsMayBeReported.watch⟩,
    ⟨multicastDeliveryIsProvisioned.watch⟩, ⟨multicastMayHaveItsQos.watch⟩, ⟨replicationTreeFollowsTheUe.watch⟩, ⟨joinReportNamesTheFlow.watch⟩]
  scenario := groupsCourse
  together := Or.inr (by decide +kernel)

/-- Redundant transmission. -/
def redundancyRules : Subject where
  title := "PFCP: Redundant transmission"
  members := [
    ⟨uplinkGetsTwoTunnels.watch⟩, ⟨tunnelsMayUseTwoNetworkInstances.watch⟩, ⟨downlinkIsDuplicated.watch⟩, ⟨secondTunnelMayComeLater.watch⟩, ⟨secondTunnelIsRemoved.watch⟩, ⟨redundancyStops.watch⟩, ⟨copyFollowsTheParameters.watch⟩,
    ⟨upfMayBeSelectedForRedundantTransport.watch⟩]
  scenario := redundancyCourse
  together := Or.inr (by decide +kernel)

/-- Monitoring the delay of QoS flows. -/
def delaysRules : Subject where
  title := "PFCP: Monitoring the delay of QoS flows"
  members := [
    ⟨delayMonitoringIsControlled.watch⟩, ⟨delayMonitoringMayBeAsked.watch⟩, ⟨delayMonitoringNeedsTheFeature.watch⟩, ⟨monitoringPacketsAreMarked.watch⟩, ⟨delayIsReported.watch⟩, ⟨nextDelayReportMayFollow.watch⟩,
    ⟨nextDelayReportWaits.watch⟩, ⟨delayReportHasItsValues.watch⟩, ⟨delayReportsMayComeTogether.watch⟩]
  scenario := delaysCourse
  together := Or.inr (by decide +kernel)

/-- Monitoring the delay of GTP-U paths. -/
def pathsRules : Subject where
  title := "PFCP: Monitoring the delay of GTP-U paths"
  members := [
    ⟨pathMonitoringMayBeAsked.watch⟩, ⟨pathMonitoringIsDescribed.watch⟩, ⟨pathsAreMeasured.watch⟩, ⟨nextPathReportWaits.watch⟩, ⟨pathDelayIsHalfTheRoundTrip.watch⟩, ⟨pathReportIsANodeReport.watch⟩,
    ⟨pathBasedMonitoringIsAsked.watch⟩, ⟨delayMayBeMonitoredByPaths.watch⟩, ⟨transportDelaysAddUp.watch⟩]
  scenario := pathsCourse
  together := Or.inr (by decide +kernel)

/-- 5GS bridges and routers. -/
def bridgesRules : Subject where
  title := "PFCP: 5GS bridges and routers"
  members := [
    ⟨bridgeFeaturesAreNeeded.watch⟩, ⟨localSwitchingMayServeTsc.watch⟩, ⟨timeSensitiveSessionIsSetUp.watch⟩, ⟨nameOfTheNetworkMayBeGiven.watch⟩, ⟨bridgeInformationIsReturned.watch⟩, ⟨routerIdMayBeGiven.watch⟩,
    ⟨identitiesMayBeConfigured.watch⟩, ⟨managementHasItsContainers.watch⟩, ⟨managementMayUseAnySession.watch⟩, ⟨managementStaysWithItsNwTt.watch⟩, ⟨directReportingHasItsAddress.watch⟩, ⟨managementEventsGoWhereAsked.watch⟩]
  scenario := bridgesCourse
  together := Or.inr (by decide +kernel)

/-- Clock drift. -/
def clocksRules : Subject where
  title := "PFCP: Clock drift"
  members := [
    ⟨clockDriftMayBeAsked.watch⟩, ⟨clockDriftControlIsComplete.watch⟩, ⟨timeDomainsMayBeNamed.watch⟩, ⟨clockDriftIsReported.watch⟩, ⟨driftReportHasItsDomain.watch⟩, ⟨driftReportNamesItsNetwork.watch⟩]
  scenario := clocksCourse
  together := Or.inr (by decide +kernel)

/-- The TSN talker and listener of a UPF. -/
def talkersRules : Subject where
  title := "PFCP: The TSN talker and listener of a UPF"
  members := [
    ⟨talkerMayBeAddressed.watch⟩, ⟨talkerContainersAreSent.watch⟩, ⟨talkerContainersAreAnswered.watch⟩]
  scenario := talkersCourse
  together := Or.inr (by decide +kernel)

/-- IPUPS between PLMNs. -/
def bordersRules : Subject where
  title := "PFCP: IPUPS between PLMNs"
  members := [
    ⟨ipupsIsActivated.watch⟩, ⟨ipupsForwardsBetweenTunnels.watch⟩]
  scenario := bordersCourse
  together := Or.inr (by decide +kernel)

/-- Downlink data delivery status and Reliable Data Service. -/
def deliveryRules : Subject where
  title := "PFCP: Downlink data delivery status and Reliable Data Service"
  members := [
    ⟨deliveryStatusHasItsFlags.watch⟩, ⟨statusReportSaysWhy.watch⟩, ⟨reliableDataMayBeUsed.watch⟩, ⟨reliableDataNeedsBothSides.watch⟩, ⟨reliableDataShouldBeConfirmed.watch⟩, ⟨ueShouldBeToldOfReliableData.watch⟩]
  scenario := deliveryCourse
  together := Or.inr (by decide +kernel)

/-- Pause of Charging in the user plane. -/
def pausesRules : Subject where
  title := "PFCP: Pause of Charging in the user plane"
  members := [
    ⟨pauseMayBeNotified.watch⟩, ⟨pauseNotificationNeedsItsConditions.watch⟩, ⟨pauseIsPassedOnAndObeyed.watch⟩, ⟨newUrrStartsItsMeasurement.watch⟩, ⟨newUrrStaysInactive.watch⟩, ⟨measurementRunsWithoutInam.watch⟩, ⟨inactiveFlagIsIgnoredWithoutCiam.watch⟩,
    ⟨controlPlaneStillPauses.watch⟩]
  scenario := pausesCourse
  together := Or.inr (by decide +kernel)

/-- L2TP. -/
def l2tpRules : Subject where
  title := "PFCP: L2TP"
  members := [
    ⟨l2tpSessionIsAsked.watch⟩, ⟨l2tpParametersMayBeGiven.watch⟩, ⟨l2tpNeedsItsFeature.watch⟩, ⟨createdL2tpSessionIsReturned.watch⟩, ⟨serversOfTheLnsMayBeReturned.watch⟩, ⟨l2tpFailureMayBeNamed.watch⟩, ⟨l2tpMayBeAsked.watch⟩,
    ⟨l2tpTunnelMayBeShared.watch⟩, ⟨sharingNeedsTheSameParameters.watch⟩, ⟨upFunctionIsTheLac.watch⟩, ⟨l2tpSessionsEndTogether.watch⟩, ⟨emptyL2tpTunnelMayBeReleased.watch⟩, ⟨usedL2tpTunnelIsKept.watch⟩,
    ⟨endOfL2tpHasItsCause.watch⟩]
  scenario := l2tpCourse
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
