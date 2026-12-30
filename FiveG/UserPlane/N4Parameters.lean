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
def farContentIsBounded.table : List (Line PlaneDeed PlaneCase) := [(.givesSecondImportanceList, [.importanceListInFar], []), (.sendsImportanceListToIsmf, [.importanceListInFar, .farToIsmf], []), (.enrichesDownlink, [.downlinkPacket], []), (.asksProxying, [.notEthernet], [])]
/-- A FAR has never more than one list of marking values by PDU Set Importance, and this list does not go to the I-SMF over N16a; the container for header enrichment is not used downlink; the request for proxying is only for Ethernet PDU sessions. -/
abbrev farContentIsBounded : Rule (Conduct PlaneDeed PlaneCase [.givesSecondImportanceList, .sendsImportanceListToIsmf, .enrichesDownlink, .asksProxying]) where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called farContentIsBounded.table = true
  demands x := x.done = false
  respected := ⟨.givesSecondImportanceList, [.importanceListInFar], false⟩
  broken := ⟨.givesSecondImportanceList, [.importanceListInFar], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farContentIsBounded.watch : Watch farContentIsBounded where read := planeConducts [.givesSecondImportanceList, .sendsImportanceListToIsmf, .enrichesDownlink, .asksProxying]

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
def marContentIsBounded.table : List (Line PlaneDeed PlaneCase) := [(.givesTransportMode, [.marGiven], [.mpquicSteering]), (.givesThresholds, [.marGiven], [.priorityBased, .fixedLoadBalancing, .redundantMode]), (.givesRttAndLoss, [.redundantMode], []), (.givesIndicatorAndThresholds, [.marGiven], []), (.pairsLowLayerWithRedundant, [.redundantMode], []), (.givesIndicatorElsewhere, [.notLoadBalancing], [])]
/-- A MAR has no Transport Mode unless its functionality is MPQUIC-UDP, MPQUIC-IP or MPQUIC-E; no Threshold values with another Steering Mode than the three that allow them; not both a Maximum RTT and a Maximum Packet Loss Rate with Redundant; a Steering Mode Indicator only with Load Balancing, and not with Threshold values; not ATSSS-LL with Redundant. -/
abbrev marContentIsBounded : Rule (Conduct PlaneDeed PlaneCase [.givesTransportMode, .givesThresholds, .givesRttAndLoss, .givesIndicatorAndThresholds, .pairsLowLayerWithRedundant, .givesIndicatorElsewhere]) where
  sources := [⟨"23.501", "5.8.5.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called marContentIsBounded.table = true
  demands x := x.done = false
  respected := ⟨.givesTransportMode, [.marGiven], false⟩
  broken := ⟨.givesTransportMode, [.marGiven], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marContentIsBounded.watch : Watch marContentIsBounded where read := planeConducts [.givesTransportMode, .givesThresholds, .givesRttAndLoss, .givesIndicatorAndThresholds, .pairsLowLayerWithRedundant, .givesIndicatorElsewhere]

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

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def bridgeSessionGetsItsPort.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.bridgeParameters, [.bridgeSessionEstablished], [], [.avoids .portNumber .portsInUse, .copies .userPlaneNodeId .ownNodeId])]
/-- When an N4 session for bridge or router management is established, the UPF allocates a port number of its own to the PDU session and gives it to the SMF with the user-plane node ID. -/
abbrev bridgeSessionGetsItsPort : Rule (Writing PlaneMessage PlaneItem PlaneCase [.bridgeParameters]) where
  sources := [⟨"23.501", "5.8.5.1"⟩, ⟨"23.501", "5.8.5.9"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called bridgeSessionGetsItsPort.table = true
  demands x := x.sent = true ∧ x.fits bridgeSessionGetsItsPort.table = true
  respected := ⟨.bridgeParameters, [.bridgeSessionEstablished], [(.ownNodeId, [285]), (.portsInUse, [5283])], [(.userPlaneNodeId, [285]), (.portNumber, [281])], true⟩
  broken := ⟨.bridgeParameters, [.bridgeSessionEstablished], [(.ownNodeId, [285]), (.portsInUse, [5283])], [(.userPlaneNodeId, [285]), (.portNumber, [5283])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bridgeSessionGetsItsPort.watch : Watch bridgeSessionGetsItsPort where read := planeWritings [.bridgeParameters]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def traceHasItsRequirements.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.tracing, [.activatingTrace], [], [.has .traceRequirements])]
/-- The SMF gives the Trace Requirements when it activates a trace session. -/
abbrev traceHasItsRequirements : Rule (Writing PlaneMessage PlaneItem PlaneCase [.tracing]) where
  sources := [⟨"23.501", "5.8.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called traceHasItsRequirements.table = true ∧ x.sent = true
  demands x := x.fits traceHasItsRequirements.table = true
  respected := ⟨.tracing, [.activatingTrace], [], [(.traceRequirements, [315])], true⟩
  broken := ⟨.tracing, [.activatingTrace], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceHasItsRequirements.watch : Watch traceHasItsRequirements where read := planeWritings [.tracing]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def contextHoldsTheRules.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.sessionContext, [.n4SessionSetUp], [], [.covers .keptRules .givenRules])]
/-- The SMF and the UPF each keep a context of the N4 session, with all the rules given for it. -/
abbrev contextHoldsTheRules : Rule (Writing PlaneMessage PlaneItem PlaneCase [.sessionContext]) where
  sources := [⟨"23.501", "5.8.5.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called contextHoldsTheRules.table = true
  demands x := x.sent = true ∧ x.fits contextHoldsTheRules.table = true
  respected := ⟨.sessionContext, [.n4SessionSetUp], [(.givenRules, [289, 1289])], [(.keptRules, [289, 1289])], true⟩
  broken := ⟨.sessionContext, [.n4SessionSetUp], [(.givenRules, [289, 1289])], [(.keptRules, [289, 1290])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHoldsTheRules.watch : Watch contextHoldsTheRules where read := planeWritings [.sessionContext]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def contextOptions.table : List (Line PlaneDeed PlaneCase) := [(.choosesResourcesByContext, [.n4SessionSetUp], []), (.leavesValueToIsmf, [.ruleOverN16a], [.notOverN16a])]
/-- The UPF may determine its internal resources with the parameters of the session context. In a rule sent over N16a, the SMF may leave the CN tunnel info of a PDR, or the Network instance, the Outer header creation or the Transport level marking of a FAR, to the I-SMF. -/
abbrev contextOptions : Rule (Conduct PlaneDeed PlaneCase [.choosesResourcesByContext, .leavesValueToIsmf]) where
  sources := [⟨"23.501", "5.8.5.2"⟩, ⟨"23.501", "5.8.5.3"⟩, ⟨"23.501", "5.8.5.6"⟩]
  strength := .may
  actors := ["SMF", "UPF"]
  applies x := x.called contextOptions.table = true
  demands x := x.done = true
  respected := ⟨.choosesResourcesByContext, [.n4SessionSetUp], true⟩
  broken := ⟨.choosesResourcesByContext, [.n4SessionSetUp], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextOptions.watch : Watch contextOptions where read := planeConducts [.choosesResourcesByContext, .leavesValueToIsmf]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def qerMarksThePacket.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.outgoingPacket, [.qerHasQfi], [], [.copies .qfi .qfiOfQer]), (.outgoingPacket, [.qerHasPpi, .downlinkPacket], [], [.copies .ppi .ppiOfQer]), (.outgoingPacket, [.unmarkedPdu], [], [.copies .setImportance .givenImportance])]
/-- The UPF writes the QFI of the QER in the tunnel header of the packets that it sends, and for the downlink the Paging Policy Indicator in the outer header. A PDU outside a PDU Set gets the importance that the QER gives for such PDUs. -/
abbrev qerMarksThePacket : Rule (Writing PlaneMessage PlaneItem PlaneCase [.outgoingPacket]) where
  sources := [⟨"23.501", "5.8.5.4"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called qerMarksThePacket.table = true ∧ x.sent = true
  demands x := x.fits qerMarksThePacket.table = true
  respected := ⟨.outgoingPacket, [.qerHasQfi], [(.qfiOfQer, [317])], [(.qfi, [317])], true⟩
  broken := ⟨.outgoingPacket, [.qerHasQfi], [(.qfiOfQer, [317])], [(.qfi, [318])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qerMarksThePacket.watch : Watch qerMarksThePacket where read := planeWritings [.outgoingPacket]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def qerIsEnforced.table : List (Line PlaneDeed PlaneCase) := [(.enforcesBitrates, [.qerHasBitrates], []), (.sharesQosResources, [.severalPdrsOneQer], [])]
/-- The UPF enforces the maximum and guaranteed bitrates of a QER over the Averaging window, for the traffic of all the PDRs that refer to it together. -/
abbrev qerIsEnforced : Rule (Conduct PlaneDeed PlaneCase [.enforcesBitrates, .sharesQosResources]) where
  sources := [⟨"23.501", "5.8.5.4"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called qerIsEnforced.table = true
  demands x := x.done = true
  respected := ⟨.enforcesBitrates, [.qerHasBitrates], true⟩
  broken := ⟨.enforcesBitrates, [.qerHasBitrates], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qerIsEnforced.watch : Watch qerIsEnforced where read := planeConducts [.enforcesBitrates, .sharesQosResources]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def inactivityTimerStartsAgain.table : List (Line PlaneDeed PlaneCase) := [(.restartsInactivityTimer, [.inactivityTimeGiven, .packetSent], [])]
/-- The timer for the Inactivity detection time starts again at the end of each packet transmitted. -/
abbrev inactivityTimerStartsAgain : Rule (Conduct PlaneDeed PlaneCase [.restartsInactivityTimer]) where
  sources := [⟨"23.501", "5.8.5.5"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called inactivityTimerStartsAgain.table = true
  demands x := x.done = true
  respected := ⟨.restartsInactivityTimer, [.inactivityTimeGiven, .packetSent], true⟩
  broken := ⟨.restartsInactivityTimer, [.inactivityTimeGiven, .packetSent], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityTimerStartsAgain.watch : Watch inactivityTimerStartsAgain where read := planeConducts [.restartsInactivityTimer]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def farHasItsAttributes.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.forwardingAttributes, [.farForwards], [], [.has .interfaceOfFar, .copies .headerCreationOfFar .headerCreationOfFar, .copies .markingOfFar .markingOfFar, .copies .policyOfFar .policyOfFar, .copies .instanceOfFar .instanceOfFar, .copies .endMarkerAttribute .endMarkerAttribute, .copies .enrichmentContainer .enrichmentContainer]), (.forwardingAttributes, [.farDuplicates], [], [.has .interfaceOfFar, .copies .headerCreationOfFar .headerCreationOfFar, .copies .markingOfFar .markingOfFar, .copies .policyOfFar .policyOfFar])]
/-- A FAR that forwards or duplicates has the Destination interface, and each of the attributes Outer header creation, Transport level marking and Forwarding policy that the treatment of its packets calls for; one that forwards has also the Network instance, the attribute on end markers and the container for header enrichment when it calls for them. The event gives, among the values that the SMF had to go by, those of the attributes that are called for: end markers are for a path that is switched, and header enrichment is for the uplink. A FAR with another action may keep such attributes: the table does not refuse them. -/
abbrev farHasItsAttributes : Rule (Writing PlaneMessage PlaneItem PlaneCase [.forwardingAttributes]) where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called farHasItsAttributes.table = true ∧ x.sent = true
  demands x := x.fits farHasItsAttributes.table = true
  respected := ⟨.forwardingAttributes, [.farForwards], [(.headerCreationOfFar, [301]), (.instanceOfFar, [293])], [(.interfaceOfFar, [299]), (.headerCreationOfFar, [301]), (.instanceOfFar, [293])], true⟩
  broken := ⟨.forwardingAttributes, [.farForwards], [(.headerCreationOfFar, [301]), (.instanceOfFar, [293])], [(.interfaceOfFar, [299]), (.headerCreationOfFar, [301])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farHasItsAttributes.watch : Watch farHasItsAttributes where read := planeWritings [.forwardingAttributes]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def headerActionIsWhole.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.headerActionParameters, [.actionWithoutReference], [], [.has .handlingAction, .has .headerInformation, .has .handlingCondition, .has .handlingReporting])]
/-- To request a header handling action that is not pre-configured, the SMF gives together the action, the Header Information, the condition and what is to be reported. -/
abbrev headerActionIsWhole : Rule (Writing PlaneMessage PlaneItem PlaneCase [.headerActionParameters]) where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called headerActionIsWhole.table = true ∧ x.sent = true
  demands x := x.fits headerActionIsWhole.table = true
  respected := ⟨.headerActionParameters, [.actionWithoutReference], [], [(.handlingAction, [307]), (.headerInformation, [309]), (.handlingCondition, [311]), (.handlingReporting, [313])], true⟩
  broken := ⟨.headerActionParameters, [.actionWithoutReference], [], [(.headerInformation, [309]), (.handlingCondition, [311]), (.handlingReporting, [313])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerActionIsWhole.watch : Watch headerActionIsWhole where read := planeWritings [.headerActionParameters]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def metadataIsAdded.table : List (Line PlaneDeed PlaneCase) := [(.addsMetadata, [.metadataInFar], [])]
/-- The UPF adds the Metadata of a FAR to the traffic for the service function chain. -/
abbrev metadataIsAdded : Rule (Conduct PlaneDeed PlaneCase [.addsMetadata]) where
  sources := [⟨"23.501", "5.8.5.6"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called metadataIsAdded.table = true
  demands x := x.done = true
  respected := ⟨.addsMetadata, [.metadataInFar], true⟩
  broken := ⟨.addsMetadata, [.metadataInFar], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metadataIsAdded.watch : Watch metadataIsAdded where read := planeConducts [.addsMetadata]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def lastUsageIsReported.table : List (Line PlaneDeed PlaneCase) := [(.sendsFinalUsageReport, [.urrRemoved], []), (.sendsFinalUsageReport, [.urrNoLongerNamed], [])]
/-- The UPF sends a final Usage Report for a URR that is removed, or to which no PDR of the N4 session refers any more. -/
abbrev lastUsageIsReported : Rule (Conduct PlaneDeed PlaneCase [.sendsFinalUsageReport]) where
  sources := [⟨"23.501", "5.8.5.7"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called lastUsageIsReported.table = true
  demands x := x.done = true
  respected := ⟨.sendsFinalUsageReport, [.urrRemoved], true⟩
  broken := ⟨.sendsFinalUsageReport, [.urrRemoved], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastUsageIsReported.watch : Watch lastUsageIsReported where read := planeConducts [.sendsFinalUsageReport]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def periodicityOfThePcfIsPassedOn.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.n6MeasurementRule, [.srrN6Measurement, .periodicityFromPcf], [], [.copies .dlPeriodicity .pcfPeriodicity])]
/-- The SMF passes the DL Periodicity that it got from the PCF on in the rule for the N6 traffic parameter measurement. -/
abbrev periodicityOfThePcfIsPassedOn : Rule (Writing PlaneMessage PlaneItem PlaneCase [.n6MeasurementRule]) where
  sources := [⟨"23.501", "5.8.5.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called periodicityOfThePcfIsPassedOn.table = true ∧ x.sent = true
  demands x := x.fits periodicityOfThePcfIsPassedOn.table = true
  respected := ⟨.n6MeasurementRule, [.srrN6Measurement, .periodicityFromPcf], [(.pcfPeriodicity, [329])], [(.dlPeriodicity, [329])], true⟩
  broken := ⟨.n6MeasurementRule, [.srrN6Measurement, .periodicityFromPcf], [(.pcfPeriodicity, [329])], [(.dlPeriodicity, [330])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicityOfThePcfIsPassedOn.watch : Watch periodicityOfThePcfIsPassedOn where read := planeWritings [.n6MeasurementRule]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def sessionReportNamesItsRule.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.sessionReport, [.srrEventDetected], [], [.copies .srrId .triggeringSrr])]
/-- The session report has the Rule ID of the Session Reporting Rule whose event was detected. -/
abbrev sessionReportNamesItsRule : Rule (Writing PlaneMessage PlaneItem PlaneCase [.sessionReport]) where
  sources := [⟨"23.501", "5.8.5.12"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called sessionReportNamesItsRule.table = true
  demands x := x.sent = true ∧ x.fits sessionReportNamesItsRule.table = true
  respected := ⟨.sessionReport, [.srrEventDetected], [(.triggeringSrr, [339])], [(.srrId, [339])], true⟩
  broken := ⟨.sessionReport, [.srrEventDetected], [(.triggeringSrr, [339])], [(.srrId, [340])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReportNamesItsRule.watch : Watch sessionReportNamesItsRule where read := planeWritings [.sessionReport]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def tscInformationHasItsPort.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.tscInformation, [.pmicPresent], [], [.has .nwttPort])]
/-- TSC Management Information with a Port Management Information Container has the NW-TT port number. -/
abbrev tscInformationHasItsPort : Rule (Writing PlaneMessage PlaneItem PlaneCase [.tscInformation]) where
  sources := [⟨"23.501", "5.8.5.14"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called tscInformationHasItsPort.table = true ∧ x.sent = true
  demands x := x.fits tscInformationHasItsPort.table = true
  respected := ⟨.tscInformation, [.pmicPresent], [], [(.nwttPort, [333])], true⟩
  broken := ⟨.tscInformation, [.pmicPresent], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscInformationHasItsPort.watch : Watch tscInformationHasItsPort where read := planeWritings [.tscInformation]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def directReportsMayBeUsed.table : List (Line PlaneDeed PlaneCase) := [(.notifiesTheAf, [.srrEventDetected], []), (.givesTscTarget, [.upfRedirectsTsc], [.upfCannotRedirectTsc]), (.reportsTscDirectly, [.tscTargetGiven], [.noTscTarget])]
/-- The UPF may notify the AF of the events of a Session Reporting Rule. If the UPF supports the direct reporting of TSC management events, the SMF may give it the notification target address of the PCF, and the UPF may then report to this target directly. -/
abbrev directReportsMayBeUsed : Rule (Conduct PlaneDeed PlaneCase [.notifiesTheAf, .givesTscTarget, .reportsTscDirectly]) where
  sources := [⟨"23.501", "5.8.5.12"⟩, ⟨"23.501", "5.8.5.14"⟩]
  strength := .may
  actors := ["SMF", "UPF"]
  applies x := x.called directReportsMayBeUsed.table = true
  demands x := x.done = true
  respected := ⟨.notifiesTheAf, [.srrEventDetected], true⟩
  broken := ⟨.notifiesTheAf, [.srrEventDetected], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReportsMayBeUsed.watch : Watch directReportsMayBeUsed where read := planeConducts [.notifiesTheAf, .givesTscTarget, .reportsTscDirectly]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def directReportsNeedTheirTarget.table : List (Line PlaneDeed PlaneCase) := [(.givesTscTarget, [.upfCannotRedirectTsc], [.upfRedirectsTsc]), (.reportsTscDirectly, [.noTscTarget], [.tscTargetGiven])]
/-- The SMF gives no such target address to a UPF without this support, and the UPF does not report directly without one. -/
abbrev directReportsNeedTheirTarget : Rule (Conduct PlaneDeed PlaneCase [.givesTscTarget, .reportsTscDirectly]) where
  sources := [⟨"23.501", "5.8.5.14"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called directReportsNeedTheirTarget.table = true
  demands x := x.done = false
  respected := ⟨.givesTscTarget, [.upfCannotRedirectTsc], false⟩
  broken := ⟨.givesTscTarget, [.upfCannotRedirectTsc], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReportsNeedTheirTarget.watch : Watch directReportsNeedTheirTarget where read := planeConducts [.givesTscTarget, .reportsTscDirectly]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def directReportGoesToTheTarget.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.tscNotification, [.tscTargetGiven], [], [.copies .tscTarget .tscTargetOfPcf])]
/-- A direct report of TSC management information goes to the target address given. -/
abbrev directReportGoesToTheTarget : Rule (Writing PlaneMessage PlaneItem PlaneCase [.tscNotification]) where
  sources := [⟨"23.501", "5.8.5.14"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called directReportGoesToTheTarget.table = true ∧ x.sent = true
  demands x := x.fits directReportGoesToTheTarget.table = true
  respected := ⟨.tscNotification, [.tscTargetGiven], [(.tscTargetOfPcf, [335])], [(.tscTarget, [335])], true⟩
  broken := ⟨.tscNotification, [.tscTargetGiven], [(.tscTargetOfPcf, [335])], [(.tscTarget, [336])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReportGoesToTheTarget.watch : Watch directReportGoesToTheTarget where read := planeWritings [.tscNotification]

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
