import FiveG.UserPlane.N4Parameters

/-! The rules of `N4Parameters.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4ParametersCourse1 : List Event := [
  planeSays 1 "smf" .activatesTrace [.upfSupportsTrace] true,
  planeSays 2 "smf" .deactivatesTrace [.traceActive] true,
  planeSays 3 "smf" .addsAccessTunnel [.maSession] true,
  planeSays 4 "smf" .asksAccessAvailability [.maSession] true,
  planeSays 5 "smf" .exchangesContainers [.bridgeSessionEstablished] true,
  planeSays 6 "smf" .activatesTrace [.upfWithoutTrace] false,
  planeSays 7 "smf" .startsSecondTrace [.traceActive] false,
  planeSays 8 "smf" .asksUpfForAddress [.pdrGiven] true,
  planeSays 9 "smf" .givesProtocolDescription [.unencryptedWithMarking] true,
  planeSays 10 "smf" .givesProtocolDescription [.encryptedTraffic] true,
  planeSays 11 "smf" .givesFarAndMar [.pdrGiven] false,
  planeSays 12 "smf" .givesExpeditedIndication [.sourceNotCore] false,
  planeSays 13 "smf" .matchesByProtocolDescription [.matchingPackets] false,
  planeSays 14 "smf" .matchesFqdnOnCiphered [.fqdnFilterGiven, .notPlainDnsQuery] false,
  planeSays 15 "smf" .givesPrefixLength [.asksIpv6Prefix] true,
  planeSays 16 "smf" .storesExtensionHeaders [.removesOuterHeader] true,
  planeSays 17 "smf" .addsStoredExtensionHeaders [.createsOuterHeader, .extensionKept] true,
  planeSays 18 "smf" .storesIncomingMarking [.removesOuterHeader, .deriveMarkingAsked] true,
  planeSays 19 "smf" .givesEpcOnlyQerFields [.noEpcInterworking] false,
  planeSays 20 "smf" .insertsPpiUplink [.uplinkPacket] false,
  planeSays 21 "upf" .stopsTimeMeasurement [.noPacketsForInactivityTime] true,
  planeSays 22 "upf" .addsTimestamps [.createsOuterHeader, .delayMonitoringEnabled] true,
  planeSays 23 "upf" .pairsEndMarkersWithNewTunnel [.endMarkersAskedInFar] true,
  planeSays 24 "upf" .proxiesAddressResolution [.proxyingRequested] true,
  planeSays 25 "upf" .appliesPolicyBeforeHeader [.policyAndOuterHeader] true,
  planeSays 26 "upf" .givesBufferingActionRule [.actionBuffer] true,
  planeSays 27 "upf" .givesHeaderValue [.replaceAction] true,
  planeSays 28 "smf" .givesSecondImportanceList [.importanceListInFar] false,
  planeSays 29 "smf" .sendsImportanceListToIsmf [.importanceListInFar, .farToIsmf] false,
  planeSays 30 "smf" .enrichesDownlink [.downlinkPacket] false,
  planeSays 31 "smf" .asksProxying [.notEthernet] false,
  planeSays 32 "smf" .givesThresholds [.priorityBased] true,
  planeSays 33 "smf" .givesThresholds [.fixedLoadBalancing] true,
  planeSays 34 "smf" .givesThresholds [.redundantMode] true,
  planeSays 35 "smf" .givesTransportMode [.marGiven] false,
  planeSays 36 "smf" .givesThresholds [.marGiven] false,
  planeSays 37 "smf" .givesRttAndLoss [.redundantMode] false,
  planeSays 38 "smf" .givesIndicatorAndThresholds [.marGiven] false,
  planeSays 39 "smf" .pairsLowLayerWithRedundant [.redundantMode] false,
  planeSays 40 "smf" .givesIndicatorElsewhere [.notLoadBalancing] false
]

def n4ParametersSubject1 : Subject where
  title := "23.501: N4 parameters"
  members := [⟨traceAndAccessOptions.watch⟩, ⟨traceIsBounded.watch⟩, ⟨pdrOptions.watch⟩, ⟨pdrContentIsBounded.watch⟩, ⟨headersAndMarkingsAreKept.watch⟩, ⟨qerFieldsAreBounded.watch⟩, ⟨inactivityStopsTimeMeasurement.watch⟩, ⟨farAdviceIsFollowed.watch⟩, ⟨farIsApplied.watch⟩, ⟨farContentIsBounded.watch⟩, ⟨marThresholdsMayBeGiven.watch⟩, ⟨marContentIsBounded.watch⟩]
  scenario := n4ParametersCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4ParametersCourse2 : List Event := [
  planeSays 1 "smf" .weightsSumToHundred [.marGiven, .loadBalancing] true,
  planeSays 2 "upf" .reportsSessionEvent [.srrQosMonitoring] true,
  planeSays 3 "upf" .reportsSessionEvent [.srrAccessAvailability] true,
  planeSays 4 "upf" .reportsSessionEvent [.srrN6Measurement] true,
  planeSays 5 "smf" .givesTargetInSrr [.srrQosMonitoring] true,
  planeSays 6 "smf" .givesDlPeriodicity [.srrN6Measurement] true,
  planeWrites 7 "upf" .bridgeParameters [.bridgeSessionEstablished] [(.ownNodeId, [285]), (.portsInUse, [5283])] [(.userPlaneNodeId, [285]), (.portNumber, [281])] true,
  planeWrites 8 "smf" .tracing [.activatingTrace] [] [(.traceRequirements, [315])] true,
  planeWrites 9 "smf" .sessionContext [.n4SessionSetUp] [(.givenRules, [289, 1289])] [(.keptRules, [289, 1289])] true,
  planeSays 10 "smf" .choosesResourcesByContext [.n4SessionSetUp] true,
  planeSays 11 "smf" .leavesValueToIsmf [.ruleOverN16a] true,
  planeWrites 12 "upf" .outgoingPacket [.qerHasQfi] [(.qfiOfQer, [317])] [(.qfi, [317])] true,
  planeWrites 13 "upf" .outgoingPacket [.qerHasPpi, .downlinkPacket] [(.ppiOfQer, [321])] [(.ppi, [321])] true,
  planeWrites 14 "upf" .outgoingPacket [.unmarkedPdu] [(.givenImportance, [325])] [(.setImportance, [325])] true,
  planeSays 15 "upf" .enforcesBitrates [.qerHasBitrates] true,
  planeSays 16 "upf" .sharesQosResources [.severalPdrsOneQer] true,
  planeSays 17 "upf" .restartsInactivityTimer [.inactivityTimeGiven, .packetSent] true,
  planeWrites 18 "smf" .forwardingAttributes [.farForwards] [(.headerCreationOfFar, [301]), (.markingOfFar, [303]), (.policyOfFar, [305]), (.instanceOfFar, [293]), (.endMarkerAttribute, [295]), (.enrichmentContainer, [297])] [(.interfaceOfFar, [299]), (.headerCreationOfFar, [301]), (.markingOfFar, [303]), (.policyOfFar, [305]), (.instanceOfFar, [293]), (.endMarkerAttribute, [295]), (.enrichmentContainer, [297])] true,
  planeWrites 19 "smf" .forwardingAttributes [.farDuplicates] [(.headerCreationOfFar, [301]), (.markingOfFar, [303]), (.policyOfFar, [305])] [(.interfaceOfFar, [299]), (.headerCreationOfFar, [301]), (.markingOfFar, [303]), (.policyOfFar, [305])] true,
  planeWrites 20 "smf" .headerActionParameters [.actionWithoutReference] [] [(.handlingAction, [307]), (.headerInformation, [309]), (.handlingCondition, [311]), (.handlingReporting, [313])] true
]

def n4ParametersSubject2 : Subject where
  title := "23.501: N4 parameters (2)"
  members := [⟨marWeightsAddUp.watch⟩, ⟨sessionEventsAreReported.watch⟩, ⟨srrOptions.watch⟩, ⟨bridgeSessionGetsItsPort.watch⟩, ⟨traceHasItsRequirements.watch⟩, ⟨contextHoldsTheRules.watch⟩, ⟨contextOptions.watch⟩, ⟨qerMarksThePacket.watch⟩, ⟨qerIsEnforced.watch⟩, ⟨inactivityTimerStartsAgain.watch⟩, ⟨farHasItsAttributes.watch⟩, ⟨headerActionIsWhole.watch⟩]
  scenario := n4ParametersCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4ParametersCourse3 : List Event := [
  planeSays 1 "upf" .addsMetadata [.metadataInFar] true,
  planeSays 2 "upf" .sendsFinalUsageReport [.urrRemoved] true,
  planeSays 3 "upf" .sendsFinalUsageReport [.urrNoLongerNamed] true,
  planeWrites 4 "smf" .n6MeasurementRule [.srrN6Measurement, .periodicityFromPcf] [(.pcfPeriodicity, [329])] [(.dlPeriodicity, [329])] true,
  planeWrites 5 "upf" .sessionReport [.srrEventDetected] [(.triggeringSrr, [339])] [(.srrId, [339])] true,
  planeWrites 6 "smf" .tscInformation [.pmicPresent] [] [(.nwttPort, [333])] true,
  planeSays 7 "smf" .notifiesTheAf [.srrEventDetected] true,
  planeSays 8 "smf" .givesTscTarget [.upfRedirectsTsc] true,
  planeSays 9 "smf" .reportsTscDirectly [.tscTargetGiven] true,
  planeSays 10 "smf" .givesTscTarget [.upfCannotRedirectTsc] false,
  planeSays 11 "smf" .reportsTscDirectly [.noTscTarget] false,
  planeWrites 12 "upf" .tscNotification [.tscTargetGiven] [(.tscTargetOfPcf, [335])] [(.tscTarget, [335])] true,
  planeSays 13 "upf" .namesPdrInUsageReport [.startStopTrigger] true,
  planeSays 14 "upf" .namesUrrInUsageReport [.otherUsageTrigger] true,
  planeSays 15 "upf" .namesPdrInUsageReport [.otherUsageTrigger] false,
  planeSays 16 "upf" .givesStartEndTimes [.startStopTrigger] false
]

def n4ParametersSubject3 : Subject where
  title := "23.501: N4 parameters (3)"
  members := [⟨metadataIsAdded.watch⟩, ⟨lastUsageIsReported.watch⟩, ⟨periodicityOfThePcfIsPassedOn.watch⟩, ⟨sessionReportNamesItsRule.watch⟩, ⟨tscInformationHasItsPort.watch⟩, ⟨directReportsMayBeUsed.watch⟩, ⟨directReportsNeedTheirTarget.watch⟩, ⟨directReportGoesToTheTarget.watch⟩, ⟨usageReportNamesTheRightRule.watch⟩, ⟨usageReportFieldsExcluded.watch⟩]
  scenario := n4ParametersCourse3
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
