import FiveG.UserPlane.PlaneEvents

/-! The rules of the parameters of N4 session management, 23.501 5.8.5: trace, PDR, QER, URR, FAR, MAR, SRR and the Usage Report. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def traceAndAccessOptions.table : List (Line PlaneDeed PlaneCase) := [(.activatesTrace, [.upfSupportsTrace], [.traceActive]), (.deactivatesTrace, [.traceActive], []), (.addsAccessTunnel, [.maSession], []), (.asksAccessAvailability, [.maSession], []), (.exchangesContainers, [.bridgeSessionEstablished], [])]
/-- The SMF may activate a trace session in a UPF that said it supports Trace, and deactivate it; for an MA PDU session it may add the tunnel of another access through the MAR, and ask for the Access Availability report; after a bridge or router N4 session is established, the SMF and the UPF may exchange the transparent containers. -/
abbrev traceAndAccessOptions : Rule (Conduct PlaneDeed PlaneCase [.activatesTrace, .deactivatesTrace, .addsAccessTunnel, .asksAccessAvailability, .exchangesContainers]) where
  sources := [⟨"23.501", "5.8.5.1"⟩]
  strength := .may
  actors := ["SMF", "UPF"]
  applies x := x.called traceAndAccessOptions.table = true
  demands x := x.done = true
  respected := ⟨.activatesTrace, [.upfSupportsTrace], true⟩
  broken := ⟨.activatesTrace, [.upfSupportsTrace], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceAndAccessOptions.watch : Watch traceAndAccessOptions where read := planeConducts [.activatesTrace, .deactivatesTrace, .addsAccessTunnel, .asksAccessAvailability, .exchangesContainers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def traceIsBounded.table : List (Line PlaneDeed PlaneCase) := [(.activatesTrace, [.upfWithoutTrace], [.upfSupportsTrace]), (.startsSecondTrace, [.traceActive], [])]
/-- No trace session is activated in a UPF that did not say it supports Trace, nor a second one while one is active. -/
abbrev traceIsBounded : Rule (Conduct PlaneDeed PlaneCase [.activatesTrace, .startsSecondTrace]) where
  sources := [⟨"23.501", "5.8.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called traceIsBounded.table = true
  demands x := x.done = false
  respected := ⟨.activatesTrace, [.upfWithoutTrace], false⟩
  broken := ⟨.activatesTrace, [.upfWithoutTrace], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceIsBounded.watch : Watch traceIsBounded where read := planeConducts [.activatesTrace, .startsSecondTrace]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pdrOptions.table : List (Line PlaneDeed PlaneCase) := [(.asksUpfForAddress, [.pdrGiven], []), (.givesProtocolDescription, [.unencryptedWithMarking], []), (.givesProtocolDescription, [.encryptedTraffic], [])]
/-- In a PDR, the SMF may ask the UPF to allocate one IPv4 address or IPv6 prefix, and may give a Protocol Description, for unencrypted traffic to which a marking of PDU sets or data bursts applies, or for encrypted traffic. -/
abbrev pdrOptions : Rule (Conduct PlaneDeed PlaneCase [.asksUpfForAddress, .givesProtocolDescription]) where
  sources := [⟨"23.501", "5.8.5.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called pdrOptions.table = true
  demands x := x.done = true
  respected := ⟨.asksUpfForAddress, [.pdrGiven], true⟩
  broken := ⟨.asksUpfForAddress, [.pdrGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrOptions.watch : Watch pdrOptions where read := planeConducts [.asksUpfForAddress, .givesProtocolDescription]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pdrContentIsBounded.table : List (Line PlaneDeed PlaneCase) := [(.givesFarAndMar, [.pdrGiven], []), (.givesExpeditedIndication, [.sourceNotCore], []), (.matchesByProtocolDescription, [.matchingPackets], []), (.matchesFqdnOnCiphered, [.fqdnFilterGiven, .notPlainDnsQuery], [])]
/-- A PDR never has both a FAR ID and a MAR ID, nor an Expedited Transfer Indication unless its Source interface is core side; the UPF does not match packets by the Protocol Description, nor by an FQDN filter except on DNS queries in the clear. -/
abbrev pdrContentIsBounded : Rule (Conduct PlaneDeed PlaneCase [.givesFarAndMar, .givesExpeditedIndication, .matchesByProtocolDescription, .matchesFqdnOnCiphered]) where
  sources := [⟨"23.501", "5.8.5.3"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called pdrContentIsBounded.table = true
  demands x := x.done = false
  respected := ⟨.givesFarAndMar, [.pdrGiven], false⟩
  broken := ⟨.givesFarAndMar, [.pdrGiven], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrContentIsBounded.watch : Watch pdrContentIsBounded where read := planeConducts [.givesFarAndMar, .givesExpeditedIndication, .matchesByProtocolDescription, .matchesFqdnOnCiphered]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def headersAndMarkingsAreKept.table : List (Line PlaneDeed PlaneCase) := [(.givesPrefixLength, [.asksIpv6Prefix], []), (.storesExtensionHeaders, [.removesOuterHeader], []), (.addsStoredExtensionHeaders, [.createsOuterHeader, .extensionKept], []), (.storesIncomingMarking, [.removesOuterHeader, .deriveMarkingAsked], [])]
/-- When asking for an IPv6 prefix the SMF gives its length. The UPF keeps the extension headers of a packet whose outer header it removes, and adds them back when it creates the outer header; it keeps the incoming marking when asked to derive the outgoing one from it. -/
abbrev headersAndMarkingsAreKept : Rule (Conduct PlaneDeed PlaneCase [.givesPrefixLength, .storesExtensionHeaders, .addsStoredExtensionHeaders, .storesIncomingMarking]) where
  sources := [⟨"23.501", "5.8.5.3"⟩, ⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called headersAndMarkingsAreKept.table = true
  demands x := x.done = true
  respected := ⟨.givesPrefixLength, [.asksIpv6Prefix], true⟩
  broken := ⟨.givesPrefixLength, [.asksIpv6Prefix], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headersAndMarkingsAreKept.watch : Watch headersAndMarkingsAreKept where read := planeConducts [.givesPrefixLength, .storesExtensionHeaders, .addsStoredExtensionHeaders, .storesIncomingMarking]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def qerFieldsAreBounded.table : List (Line PlaneDeed PlaneCase) := [(.givesEpcOnlyQerFields, [.noEpcInterworking], []), (.insertsPpiUplink, [.uplinkPacket], [])]
/-- A QER that does not serve interworking with EPC has no correlation ID nor Packet rate, and the UPF puts no Paging Policy Indicator in uplink packets. -/
abbrev qerFieldsAreBounded : Rule (Conduct PlaneDeed PlaneCase [.givesEpcOnlyQerFields, .insertsPpiUplink]) where
  sources := [⟨"23.501", "5.8.5.4"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called qerFieldsAreBounded.table = true
  demands x := x.done = false
  respected := ⟨.givesEpcOnlyQerFields, [.noEpcInterworking], false⟩
  broken := ⟨.givesEpcOnlyQerFields, [.noEpcInterworking], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qerFieldsAreBounded.watch : Watch qerFieldsAreBounded where read := planeConducts [.givesEpcOnlyQerFields, .insertsPpiUplink]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def inactivityStopsTimeMeasurement.table : List (Line PlaneDeed PlaneCase) := [(.stopsTimeMeasurement, [.noPacketsForInactivityTime], [])]
/-- The time measurement of a URR stops when no packets came for its Inactivity detection time. -/
abbrev inactivityStopsTimeMeasurement : Rule (Conduct PlaneDeed PlaneCase [.stopsTimeMeasurement]) where
  sources := [⟨"23.501", "5.8.5.5"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called inactivityStopsTimeMeasurement.table = true
  demands x := x.done = true
  respected := ⟨.stopsTimeMeasurement, [.noPacketsForInactivityTime], true⟩
  broken := ⟨.stopsTimeMeasurement, [.noPacketsForInactivityTime], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityStopsTimeMeasurement.watch : Watch inactivityStopsTimeMeasurement where read := planeConducts [.stopsTimeMeasurement]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def farAdviceIsFollowed.table : List (Line PlaneDeed PlaneCase) := [(.addsTimestamps, [.createsOuterHeader, .delayMonitoringEnabled], []), (.pairsEndMarkersWithNewTunnel, [.endMarkersAskedInFar], [])]
/-- With QoS monitoring of packet delay, the UPF adds time stamps to the GTP-U header it creates; the SMF sends the parameter for end markers with the outer header creation of the new CN tunnel info. -/
abbrev farAdviceIsFollowed : Rule (Conduct PlaneDeed PlaneCase [.addsTimestamps, .pairsEndMarkersWithNewTunnel]) where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .should
  actors := ["UPF", "SMF"]
  applies x := x.called farAdviceIsFollowed.table = true
  demands x := x.done = true
  respected := ⟨.addsTimestamps, [.createsOuterHeader, .delayMonitoringEnabled], true⟩
  broken := ⟨.addsTimestamps, [.createsOuterHeader, .delayMonitoringEnabled], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farAdviceIsFollowed.watch : Watch farAdviceIsFollowed where read := planeConducts [.addsTimestamps, .pairsEndMarkersWithNewTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def farIsApplied.table : List (Line PlaneDeed PlaneCase) := [(.proxiesAddressResolution, [.proxyingRequested], []), (.appliesPolicyBeforeHeader, [.policyAndOuterHeader], []), (.givesBufferingActionRule, [.actionBuffer], []), (.givesHeaderValue, [.replaceAction], [])]
/-- The UPF proxies ARP or Neighbour Solicitation when the FAR asks, and enforces the Forwarding Policy before the outer header creation. A buffering FAR refers to a Buffering Action Rule, and a Replace header handling action comes with a Header Value. -/
abbrev farIsApplied : Rule (Conduct PlaneDeed PlaneCase [.proxiesAddressResolution, .appliesPolicyBeforeHeader, .givesBufferingActionRule, .givesHeaderValue]) where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["UPF", "SMF"]
  applies x := x.called farIsApplied.table = true
  demands x := x.done = true
  respected := ⟨.proxiesAddressResolution, [.proxyingRequested], true⟩
  broken := ⟨.proxiesAddressResolution, [.proxyingRequested], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farIsApplied.watch : Watch farIsApplied where read := planeConducts [.proxiesAddressResolution, .appliesPolicyBeforeHeader, .givesBufferingActionRule, .givesHeaderValue]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def farContentIsBounded.table : List (Line PlaneDeed PlaneCase) := [(.givesForwardOnlyAttributes, [.actionNotForward], []), (.givesForwardOrDuplicateAttributes, [.actionNeitherForwardNorDuplicate], []), (.givesSecondImportanceList, [.importanceListInFar], []), (.sendsImportanceListToIsmf, [.importanceListInFar, .farToIsmf], []), (.enrichesDownlink, [.downlinkPacket], [])]
/-- A FAR that does not forward has no Network instance, end marker parameter nor enrichment container; one that neither forwards nor duplicates has no Destination interface, Outer header creation, Transport level marking nor Forwarding policy; a FAR has never more than one list of values by importance, and this list does not go to the I-SMF over N16a; the enrichment container is not used downlink. -/
abbrev farContentIsBounded : Rule (Conduct PlaneDeed PlaneCase [.givesForwardOnlyAttributes, .givesForwardOrDuplicateAttributes, .givesSecondImportanceList, .sendsImportanceListToIsmf, .enrichesDownlink]) where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called farContentIsBounded.table = true
  demands x := x.done = false
  respected := ⟨.givesForwardOnlyAttributes, [.actionNotForward], false⟩
  broken := ⟨.givesForwardOnlyAttributes, [.actionNotForward], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farContentIsBounded.watch : Watch farContentIsBounded where read := planeConducts [.givesForwardOnlyAttributes, .givesForwardOrDuplicateAttributes, .givesSecondImportanceList, .sendsImportanceListToIsmf, .enrichesDownlink]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def marThresholdsMayBeGiven.table : List (Line PlaneDeed PlaneCase) := [(.givesThresholds, [.priorityBased], []), (.givesThresholds, [.fixedLoadBalancing], []), (.givesThresholds, [.redundantMode], [])]
/-- A MAR may have Threshold values with the Steering Mode Priority-based, Load Balancing with fixed split percentages, or Redundant. -/
abbrev marThresholdsMayBeGiven : Rule (Conduct PlaneDeed PlaneCase [.givesThresholds]) where
  sources := [⟨"23.501", "5.8.5.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called marThresholdsMayBeGiven.table = true
  demands x := x.done = true
  respected := ⟨.givesThresholds, [.priorityBased], true⟩
  broken := ⟨.givesThresholds, [.priorityBased], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marThresholdsMayBeGiven.watch : Watch marThresholdsMayBeGiven where read := planeConducts [.givesThresholds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def marContentIsBounded.table : List (Line PlaneDeed PlaneCase) := [(.givesTransportMode, [.marGiven], [.mpquicSteering]), (.givesThresholds, [.marGiven], [.priorityBased, .fixedLoadBalancing, .redundantMode]), (.givesRttAndLoss, [.redundantMode], []), (.givesIndicatorAndThresholds, [.marGiven], []), (.pairsLowLayerWithRedundant, [.redundantMode], [])]
/-- A MAR has no Transport Mode unless its functionality is MPQUIC-UDP, MPQUIC-IP or MPQUIC-E; no Threshold values with another Steering Mode than the three that allow them; not both a Maximum RTT and a Maximum Packet Loss Rate with Redundant; not a Steering Mode Indicator with Threshold values; not ATSSS-LL with Redundant. -/
abbrev marContentIsBounded : Rule (Conduct PlaneDeed PlaneCase [.givesTransportMode, .givesThresholds, .givesRttAndLoss, .givesIndicatorAndThresholds, .pairsLowLayerWithRedundant]) where
  sources := [⟨"23.501", "5.8.5.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called marContentIsBounded.table = true
  demands x := x.done = false
  respected := ⟨.givesTransportMode, [.marGiven], false⟩
  broken := ⟨.givesTransportMode, [.marGiven], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marContentIsBounded.watch : Watch marContentIsBounded where read := planeConducts [.givesTransportMode, .givesThresholds, .givesRttAndLoss, .givesIndicatorAndThresholds, .pairsLowLayerWithRedundant]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def marWeightsAddUp.table : List (Line PlaneDeed PlaneCase) := [(.weightsSumToHundred, [.marGiven, .loadBalancing], [])]
/-- With Load Balancing, the Weights of the FARs of a MAR add up to 100. -/
abbrev marWeightsAddUp : Rule (Conduct PlaneDeed PlaneCase [.weightsSumToHundred]) where
  sources := [⟨"23.501", "5.8.5.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called marWeightsAddUp.table = true
  demands x := x.done = true
  respected := ⟨.weightsSumToHundred, [.marGiven, .loadBalancing], true⟩
  broken := ⟨.weightsSumToHundred, [.marGiven, .loadBalancing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marWeightsAddUp.watch : Watch marWeightsAddUp where read := planeConducts [.weightsSumToHundred]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sessionEventsAreReported.table : List (Line PlaneDeed PlaneCase) := [(.reportsSessionEvent, [.srrQosMonitoring], []), (.reportsSessionEvent, [.srrAccessAvailability], []), (.reportsSessionEvent, [.srrN6Measurement], [])]
/-- The UPF detects and reports what the Session Reporting Rule asks for: QoS monitoring per QoS flow, changes of availability of an access of an MA PDU session, N6 traffic parameter measurements. -/
abbrev sessionEventsAreReported : Rule (Conduct PlaneDeed PlaneCase [.reportsSessionEvent]) where
  sources := [⟨"23.501", "5.8.5.11"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called sessionEventsAreReported.table = true
  demands x := x.done = true
  respected := ⟨.reportsSessionEvent, [.srrQosMonitoring], true⟩
  broken := ⟨.reportsSessionEvent, [.srrQosMonitoring], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionEventsAreReported.watch : Watch sessionEventsAreReported where read := planeConducts [.reportsSessionEvent]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def srrOptions.table : List (Line PlaneDeed PlaneCase) := [(.givesTargetInSrr, [.srrQosMonitoring], []), (.givesDlPeriodicity, [.srrN6Measurement], [])]
/-- The QoS monitoring control information may name a Notification Target Address, and the N6 measurement control information may give the DL Periodicity. -/
abbrev srrOptions : Rule (Conduct PlaneDeed PlaneCase [.givesTargetInSrr, .givesDlPeriodicity]) where
  sources := [⟨"23.501", "5.8.5.11"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called srrOptions.table = true
  demands x := x.done = true
  respected := ⟨.givesTargetInSrr, [.srrQosMonitoring], true⟩
  broken := ⟨.givesTargetInSrr, [.srrQosMonitoring], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srrOptions.watch : Watch srrOptions where read := planeConducts [.givesTargetInSrr, .givesDlPeriodicity]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def usageReportNamesTheRightRule.table : List (Line PlaneDeed PlaneCase) := [(.namesPdrInUsageReport, [.startStopTrigger], []), (.namesUrrInUsageReport, [.otherUsageTrigger], [])]
/-- For a start or stop of traffic detection the Usage Report names the PDR; for every other trigger it names the URR. -/
abbrev usageReportNamesTheRightRule : Rule (Conduct PlaneDeed PlaneCase [.namesPdrInUsageReport, .namesUrrInUsageReport]) where
  sources := [⟨"23.501", "5.8.5.7"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called usageReportNamesTheRightRule.table = true
  demands x := x.done = true
  respected := ⟨.namesPdrInUsageReport, [.startStopTrigger], true⟩
  broken := ⟨.namesPdrInUsageReport, [.startStopTrigger], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageReportNamesTheRightRule.watch : Watch usageReportNamesTheRightRule where read := planeConducts [.namesPdrInUsageReport, .namesUrrInUsageReport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def usageReportFieldsExcluded.table : List (Line PlaneDeed PlaneCase) := [(.namesPdrInUsageReport, [.otherUsageTrigger], [.startStopTrigger]), (.givesStartEndTimes, [.startStopTrigger], [])]
/-- A Usage Report names a PDR only for a start or stop of traffic detection, and then has no start time nor end time. -/
abbrev usageReportFieldsExcluded : Rule (Conduct PlaneDeed PlaneCase [.namesPdrInUsageReport, .givesStartEndTimes]) where
  sources := [⟨"23.501", "5.8.5.7"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called usageReportFieldsExcluded.table = true
  demands x := x.done = false
  respected := ⟨.namesPdrInUsageReport, [.otherUsageTrigger], false⟩
  broken := ⟨.namesPdrInUsageReport, [.otherUsageTrigger], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageReportFieldsExcluded.watch : Watch usageReportFieldsExcluded where read := planeConducts [.namesPdrInUsageReport, .givesStartEndTimes]

end FiveG.UserPlane
