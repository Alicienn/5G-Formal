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
  planeSays 28 "smf" .givesForwardOnlyAttributes [.actionNotForward] false,
  planeSays 29 "smf" .givesForwardOrDuplicateAttributes [.actionNeitherForwardNorDuplicate] false,
  planeSays 30 "smf" .givesSecondImportanceList [.importanceListInFar] false,
  planeSays 31 "smf" .sendsImportanceListToIsmf [.importanceListInFar, .farToIsmf] false,
  planeSays 32 "smf" .enrichesDownlink [.downlinkPacket] false,
  planeSays 33 "smf" .givesThresholds [.priorityBased] true,
  planeSays 34 "smf" .givesThresholds [.fixedLoadBalancing] true,
  planeSays 35 "smf" .givesThresholds [.redundantMode] true,
  planeSays 36 "smf" .givesTransportMode [.marGiven] false,
  planeSays 37 "smf" .givesThresholds [.marGiven] false,
  planeSays 38 "smf" .givesRttAndLoss [.redundantMode] false,
  planeSays 39 "smf" .givesIndicatorAndThresholds [.marGiven] false,
  planeSays 40 "smf" .pairsLowLayerWithRedundant [.redundantMode] false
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
  planeSays 7 "upf" .namesPdrInUsageReport [.startStopTrigger] true,
  planeSays 8 "upf" .namesUrrInUsageReport [.otherUsageTrigger] true,
  planeSays 9 "upf" .namesPdrInUsageReport [.otherUsageTrigger] false,
  planeSays 10 "upf" .givesStartEndTimes [.startStopTrigger] false
]

def n4ParametersSubject2 : Subject where
  title := "23.501: N4 parameters (2)"
  members := [⟨marWeightsAddUp.watch⟩, ⟨sessionEventsAreReported.watch⟩, ⟨srrOptions.watch⟩, ⟨usageReportNamesTheRightRule.watch⟩, ⟨usageReportFieldsExcluded.watch⟩]
  scenario := n4ParametersCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
