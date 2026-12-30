import FiveG.UserPlane.PlaneEvents

/-! The rules of 23.501 5.8.2.3 to 5.8.2.10, 5.8.2.14 and 5.8.2.19: CN Tunnel Info, detection, forwarding, Ethernet forwarding by MAC address, end markers, tunnels, buffering and IPUPS. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfAsksForTunnelInfo.table : List (Line PlaneDeed PlaneCase) := [(.asksTunnelAllocation, [.tunnelInfoNeeded], []), (.asksTunnelRelease, [.sessionReleased], []), (.asksTunnelRelease, [.upfLeavesThePath], [])]
/-- The SMF asks the UPF over N4 to allocate CN Tunnel Info when new tunnel info is needed, and to release it when the PDU session is released or the UPF leaves the path. -/
abbrev smfAsksForTunnelInfo : Rule (Conduct PlaneDeed PlaneCase [.asksTunnelAllocation, .asksTunnelRelease]) where
  sources := [⟨"23.501", "5.8.2.3.1"⟩, ⟨"23.501", "5.8.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfAsksForTunnelInfo.table = true
  demands x := x.done = true
  respected := ⟨.asksTunnelAllocation, [.tunnelInfoNeeded], true⟩
  broken := ⟨.asksTunnelAllocation, [.tunnelInfoNeeded], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAsksForTunnelInfo.watch : Watch smfAsksForTunnelInfo where read := planeConducts [.asksTunnelAllocation, .asksTunnelRelease]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfManagesTunnelSpace.table : List (Line PlaneDeed PlaneCase) := [(.managesTunnelSpace, [.servesSessions], [])]
/-- The UPF manages the space of its CN Tunnel Info. -/
abbrev upfManagesTunnelSpace : Rule (Conduct PlaneDeed PlaneCase [.managesTunnelSpace]) where
  sources := [⟨"23.501", "5.8.2.3.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfManagesTunnelSpace.table = true
  demands x := x.done = true
  respected := ⟨.managesTunnelSpace, [.servesSessions], true⟩
  broken := ⟨.managesTunnelSpace, [.servesSessions], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfManagesTunnelSpace.watch : Watch upfManagesTunnelSpace where read := planeConducts [.managesTunnelSpace]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def matchedPacketIsTreated.table : List (Line PlaneDeed PlaneCase) := [(.treatsByThePdr, [.packetMatchesPdr], [])]
/-- A packet that matches the detection information of a PDR is treated as the rest of the PDR says. -/
abbrev matchedPacketIsTreated : Rule (Conduct PlaneDeed PlaneCase [.treatsByThePdr]) where
  sources := [⟨"23.501", "5.8.2.4.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.called matchedPacketIsTreated.table = true
  demands x := x.done = true
  respected := ⟨.treatsByThePdr, [.packetMatchesPdr], true⟩
  broken := ⟨.treatsByThePdr, [.packetMatchesPdr], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchedPacketIsTreated.watch : Watch matchedPacketIsTreated where read := planeConducts [.treatsByThePdr]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayAskMacForwarding.table : List (Line PlaneDeed PlaneCase) := [(.asksMacForwarding, [.ethernetAnchor], []), (.asksMacReports, [], []), (.setsEthernetSessionInformation, [.forEachSessionOfInstance], []), (.givesMacForwardingRules, [.unicastTraffic, .macsReported], [])]
/-- For an Ethernet PDU session, the SMF may ask the PSA UPF to route by detected MAC addresses, may ask to be notified of the source MAC addresses of the UE, and may for that put the Ethernet PDU Session Information in a downlink PDR of each session of the network instance, or for unicast give rules for the MAC addresses reported. -/
abbrev smfMayAskMacForwarding : Rule (Conduct PlaneDeed PlaneCase [.asksMacForwarding, .asksMacReports, .setsEthernetSessionInformation, .givesMacForwardingRules]) where
  sources := [⟨"23.501", "5.8.2.5.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayAskMacForwarding.table = true
  demands x := x.done = true
  respected := ⟨.asksMacForwarding, [.ethernetAnchor], true⟩
  broken := ⟨.asksMacForwarding, [.ethernetAnchor], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayAskMacForwarding.watch : Watch smfMayAskMacForwarding where read := planeConducts [.asksMacForwarding, .asksMacReports, .setsEthernetSessionInformation, .givesMacForwardingRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def groupFramesShouldBeFlooded.table : List (Line PlaneDeed PlaneCase) := [(.floodsToSessionsOfInstance, [.macForwardingAsked, .groupDestinationFromN6], []), (.floodsToN6AndOtherSessions, [.macForwardingAsked, .groupDestinationFromSession], []), (.floodsUnknownDestination, [.macForwardingAsked, .unknownUnicastDestination], [])]
/-- With MAC forwarding asked, the UPF sends a broadcast or multicast frame from N6 to every session of the network instance, one from a session to N6 and to every other session of the same instance, and a unicast frame to an unknown destination to every session of the instance and to N6. -/
abbrev groupFramesShouldBeFlooded : Rule (Conduct PlaneDeed PlaneCase [.floodsToSessionsOfInstance, .floodsToN6AndOtherSessions, .floodsUnknownDestination]) where
  sources := [⟨"23.501", "5.8.2.5.3"⟩]
  strength := .should
  actors := ["UPF"]
  applies x := x.called groupFramesShouldBeFlooded.table = true
  demands x := x.done = true
  respected := ⟨.floodsToSessionsOfInstance, [.macForwardingAsked, .groupDestinationFromN6], true⟩
  broken := ⟨.floodsToSessionsOfInstance, [.macForwardingAsked, .groupDestinationFromN6], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupFramesShouldBeFlooded.watch : Watch groupFramesShouldBeFlooded where read := planeConducts [.floodsToSessionsOfInstance, .floodsToN6AndOtherSessions, .floodsUnknownDestination]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def framesDoNotGoBack.table : List (Line PlaneDeed PlaneCase) := [(.repeatsOnTheIncomingPort, [.floodsAFrame], []), (.crossesVlans, [.macForwardingAsked, .taggedWithVlan, .vlanNotRemoved], [])]
/-- When it floods a frame the UPF does not copy it on the session or interface where it came, and never towards another VLAN ID than the frame's unless told to remove VLAN IDs. -/
abbrev framesDoNotGoBack : Rule (Conduct PlaneDeed PlaneCase [.repeatsOnTheIncomingPort, .crossesVlans]) where
  sources := [⟨"23.501", "5.8.2.5.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called framesDoNotGoBack.table = true
  demands x := x.done = false
  respected := ⟨.repeatsOnTheIncomingPort, [.floodsAFrame], false⟩
  broken := ⟨.repeatsOnTheIncomingPort, [.floodsAFrame], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def framesDoNotGoBack.watch : Watch framesDoNotGoBack where read := planeConducts [.repeatsOnTheIncomingPort, .crossesVlans]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def loopingFrameIsDropped.table : List (Line PlaneDeed PlaneCase) := [(.dropsTheFrame, [.macForwardingAsked, .destinationIsIncomingPort], []), (.followsTheResolutionRequest, [.resolutionTraffic, .smfAskedCacheOrRedirect], [])]
/-- A frame whose destination is on the session or N6 interface where it came is dropped; ARP and Neighbour Solicitation traffic follows what the SMF asked, cache answer or redirection, before the MAC forwarding. -/
abbrev loopingFrameIsDropped : Rule (Conduct PlaneDeed PlaneCase [.dropsTheFrame, .followsTheResolutionRequest]) where
  sources := [⟨"23.501", "5.8.2.5.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called loopingFrameIsDropped.table = true
  demands x := x.done = true
  respected := ⟨.dropsTheFrame, [.macForwardingAsked, .destinationIsIncomingPort], true⟩
  broken := ⟨.dropsTheFrame, [.macForwardingAsked, .destinationIsIncomingPort], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loopingFrameIsDropped.watch : Watch loopingFrameIsDropped where read := planeConducts [.dropsTheFrame, .followsTheResolutionRequest]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfBuildsEndMarkersOnRequest.table : List (Line PlaneDeed PlaneCase) := [(.sendsEndMarkersAfterLastPdu, [.endMarkersAsked, .oldN3Path], []), (.sendsEndMarkersAfterLastPdu, [.endMarkersAsked, .oldN9Path], []), (.relaysEndMarkers, [.endMarkersOnN9], [])]
/-- Asked to send end markers, the UPF builds them and sends one on each tunnel of the old path after its last PDU; the source UPF passes those that come over N9 on, on each N3 tunnel towards the source NG-RAN. -/
abbrev upfBuildsEndMarkersOnRequest : Rule (Conduct PlaneDeed PlaneCase [.sendsEndMarkersAfterLastPdu, .relaysEndMarkers]) where
  sources := [⟨"23.501", "5.8.2.9.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfBuildsEndMarkersOnRequest.table = true
  demands x := x.done = true
  respected := ⟨.sendsEndMarkersAfterLastPdu, [.endMarkersAsked, .oldN3Path], true⟩
  broken := ⟨.sendsEndMarkersAfterLastPdu, [.endMarkersAsked, .oldN3Path], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfBuildsEndMarkersOnRequest.watch : Watch upfBuildsEndMarkersOnRequest where read := planeConducts [.sendsEndMarkersAfterLastPdu, .relaysEndMarkers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def tunnelIsReplacedAfterTheLastPdu.table : List (Line PlaneDeed PlaneCase) := [(.replacesTunnelAfterLastPdu, [.pathSwitchAsked, .oldN3Path], []), (.replacesTunnelAfterLastPdu, [.pathSwitchAsked, .oldN9Path], []), (.acknowledgesPathSwitch, [.pathSwitchAsked, .oldN3Path], []), (.acknowledgesPathSwitch, [.pathSwitchAsked, .oldN9Path], [])]
/-- When the SMF builds the end markers, the UPF asked to switch the path, the PSA UPF for N9, replaces the old tunnel info after the last PDU on the old path, and answers that the path is switched. -/
abbrev tunnelIsReplacedAfterTheLastPdu : Rule (Conduct PlaneDeed PlaneCase [.replacesTunnelAfterLastPdu, .acknowledgesPathSwitch]) where
  sources := [⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["UPF", "PSA UPF"]
  applies x := x.called tunnelIsReplacedAfterTheLastPdu.table = true
  demands x := x.done = true
  respected := ⟨.replacesTunnelAfterLastPdu, [.pathSwitchAsked, .oldN3Path], true⟩
  broken := ⟨.replacesTunnelAfterLastPdu, [.pathSwitchAsked, .oldN3Path], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelIsReplacedAfterTheLastPdu.watch : Watch tunnelIsReplacedAfterTheLastPdu where read := planeConducts [.replacesTunnelAfterLastPdu, .acknowledgesPathSwitch]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sessionsAreTunnelled.table : List (Line PlaneDeed PlaneCase) := [(.tunnelsPerSession, [.servesSessions], [])]
/-- The 5GC supports a tunnel per PDU session on N3 and on N9. -/
abbrev sessionsAreTunnelled : Rule (Conduct PlaneDeed PlaneCase [.tunnelsPerSession]) where
  sources := [⟨"23.501", "5.8.2.10"⟩]
  strength := .must
  actors := ["5GC", "SMF", "UPF"]
  applies x := x.called sessionsAreTunnelled.table = true
  demands x := x.done = true
  respected := ⟨.tunnelsPerSession, [.servesSessions], true⟩
  broken := ⟨.tunnelsPerSession, [.servesSessions], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsAreTunnelled.watch : Watch sessionsAreTunnelled where read := planeConducts [.tunnelsPerSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def intermediateUpfMayChange.table : List (Line PlaneDeed PlaneCase) := [(.releasesTheN3Upf, [.upConnectionDeactivated], []), (.keepsTheIntermediateUpf, [.upConnectionDeactivated, .ueLeftIntermediateArea], []), (.removesInterUpfTunnel, [.upConnectionDeactivated, .ueLeftIntermediateArea], []), (.reallocatesInterUpfTunnel, [.upConnectionDeactivated, .ueLeftIntermediateArea], [])]
/-- With the UP connection deactivated, the SMF may release the UPF terminating N3; when the UE leaves the service area of the intermediate UPF, it may keep it, remove the tunnel between the UPFs, or reallocate it. -/
abbrev intermediateUpfMayChange : Rule (Conduct PlaneDeed PlaneCase [.releasesTheN3Upf, .keepsTheIntermediateUpf, .removesInterUpfTunnel, .reallocatesInterUpfTunnel]) where
  sources := [⟨"23.501", "5.8.2.10"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called intermediateUpfMayChange.table = true
  demands x := x.done = true
  respected := ⟨.releasesTheN3Upf, [.upConnectionDeactivated], true⟩
  broken := ⟨.releasesTheN3Upf, [.upConnectionDeactivated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateUpfMayChange.watch : Watch intermediateUpfMayChange where read := planeConducts [.releasesTheN3Upf, .keepsTheIntermediateUpf, .removesInterUpfTunnel, .reallocatesInterUpfTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfStartsBuffering.table : List (Line PlaneDeed PlaneCase) := [(.asksToBuffer, [.bufferingInUpfDecided], []), (.asksArrivalReport, [.sdfBufferedWithDiscardReport], []), (.checksFirstForTheFlow, [.sdfReportReceived], []), (.appliesDownlinkNotification, [.sdfReportReceived, .firstReportForFlow], []), (.decidesWhoCountsTheBuffer, [.bufferingInUpfDecided], [])]
/-- Having decided to buffer in the UPF, the SMF tells it to start; asking a service data flow to be buffered with a report of the first discard, it also asks for the report of the first arrival; it checks whether a report for a service data flow is the first for the QoS flow, and if so goes on as 5.4.3.1 says. It decides whether the UPF or the SMF handles the buffering timers or the amount of data. -/
abbrev smfStartsBuffering : Rule (Conduct PlaneDeed PlaneCase [.asksToBuffer, .asksArrivalReport, .checksFirstForTheFlow, .appliesDownlinkNotification, .decidesWhoCountsTheBuffer]) where
  sources := [⟨"23.501", "5.8.2.19.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfStartsBuffering.table = true
  demands x := x.done = true
  respected := ⟨.asksToBuffer, [.bufferingInUpfDecided], true⟩
  broken := ⟨.asksToBuffer, [.bufferingInUpfDecided], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfStartsBuffering.watch : Watch smfStartsBuffering where read := planeConducts [.asksToBuffer, .asksArrivalReport, .checksFirstForTheFlow, .appliesDownlinkNotification, .decidesWhoCountsTheBuffer]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfReportsBufferingEvents.table : List (Line PlaneDeed PlaneCase) := [(.reportsFirstArrival, [.bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked], []), (.reportsFirstArrival, [.bufferingReactivated, .firstDownlinkArrives, .arrivalReportAsked], [.noArrivalReportAsked]), (.reportsFirstDiscard, [.bufferingStarted, .firstDiscardInPeriod, .discardReportAsked], []), (.flushesUplinkFirst, [.uplinkBufferingStopped], [])]
/-- Once buffering, the UPF set up to report informs the SMF of the first downlink packet, again so after the buffering was ended and activated anew, and of the first buffered packet discarded in the period because of the time or amount configured; when the uplink buffering stops it forwards all buffered uplink packets before new ones. -/
abbrev upfReportsBufferingEvents : Rule (Conduct PlaneDeed PlaneCase [.reportsFirstArrival, .reportsFirstDiscard, .flushesUplinkFirst]) where
  sources := [⟨"23.501", "5.8.2.19.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfReportsBufferingEvents.table = true
  demands x := x.done = true
  respected := ⟨.reportsFirstArrival, [.bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked], true⟩
  broken := ⟨.reportsFirstArrival, [.bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfReportsBufferingEvents.watch : Watch upfReportsBufferingEvents where read := planeConducts [.reportsFirstArrival, .reportsFirstDiscard, .flushesUplinkFirst]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfReportsOnlyWhenAsked.table : List (Line PlaneDeed PlaneCase) := [(.reportsFirstArrival, [.bufferingStarted, .firstDownlinkArrives, .noArrivalReportAsked], []), (.reportsFirstDiscard, [.bufferingStarted, .firstDiscardInPeriod, .noDiscardReportAsked], [])]
/-- A UPF that is not set up to report the first arrival, or the first discard, does not inform the SMF of it. -/
abbrev upfReportsOnlyWhenAsked : Rule (Conduct PlaneDeed PlaneCase [.reportsFirstArrival, .reportsFirstDiscard]) where
  sources := [⟨"23.501", "5.8.2.19.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfReportsOnlyWhenAsked.table = true
  demands x := x.done = false
  respected := ⟨.reportsFirstArrival, [.bufferingStarted, .firstDownlinkArrives, .noArrivalReportAsked], false⟩
  broken := ⟨.reportsFirstArrival, [.bufferingStarted, .firstDownlinkArrives, .noArrivalReportAsked], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfReportsOnlyWhenAsked.watch : Watch upfReportsOnlyWhenAsked where read := planeConducts [.reportsFirstArrival, .reportsFirstDiscard]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayTuneBuffering.table : List (Line PlaneDeed PlaneCase) := [(.asksDataSize, [.arrivalReported], []), (.stopsBuffering, [.longDeactivation], []), (.controlsUplinkBuffering, [.applicationOfPccRule], [])]
/-- The SMF may ask for the size of the downlink data with the first arrival, may stop the buffering after a long deactivation, and may start or stop the buffering of the uplink packets of an application of the PCC rule. -/
abbrev smfMayTuneBuffering : Rule (Conduct PlaneDeed PlaneCase [.asksDataSize, .stopsBuffering, .controlsUplinkBuffering]) where
  sources := [⟨"23.501", "5.8.2.19.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayTuneBuffering.table = true
  demands x := x.done = true
  respected := ⟨.asksDataSize, [.arrivalReported], true⟩
  broken := ⟨.asksDataSize, [.arrivalReported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayTuneBuffering.watch : Watch smfMayTuneBuffering where read := planeConducts [.asksDataSize, .stopsBuffering, .controlsUplinkBuffering]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfBuffersItself.table : List (Line PlaneDeed PlaneCase) := [(.asksDownlinkToSmf, [.bufferingInSmfDecided], []), (.sendsBufferedToUpf, [.upConnectionActivated, .bufferedStillValid], [])]
/-- Having decided to buffer in the SMF, it tells the UPF to forward the downlink packets to it; when the UP connection is activated it sends the UPF the packets whose buffering time has not run out. -/
abbrev smfBuffersItself : Rule (Conduct PlaneDeed PlaneCase [.asksDownlinkToSmf, .sendsBufferedToUpf]) where
  sources := [⟨"23.501", "5.8.2.19.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfBuffersItself.table = true
  demands x := x.done = true
  respected := ⟨.asksDownlinkToSmf, [.bufferingInSmfDecided], true⟩
  broken := ⟨.asksDownlinkToSmf, [.bufferingInSmfDecided], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfBuffersItself.watch : Watch smfBuffersItself where read := planeConducts [.asksDownlinkToSmf, .sendsBufferedToUpf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def expiredPacketsStay.table : List (Line PlaneDeed PlaneCase) := [(.sendsBufferedToUpf, [.upConnectionActivated, .bufferedExpired], [.bufferedStillValid])]
/-- The SMF does not send the UPF packets whose buffering time has run out. -/
abbrev expiredPacketsStay : Rule (Conduct PlaneDeed PlaneCase [.sendsBufferedToUpf]) where
  sources := [⟨"23.501", "5.8.2.19.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called expiredPacketsStay.table = true
  demands x := x.done = false
  respected := ⟨.sendsBufferedToUpf, [.upConnectionActivated, .bufferedExpired], false⟩
  broken := ⟨.sendsBufferedToUpf, [.upConnectionActivated, .bufferedExpired], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredPacketsStay.watch : Watch expiredPacketsStay where read := planeConducts [.sendsBufferedToUpf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def unstructuredFlowsAreNotDetected.table : List (Line PlaneDeed PlaneCase) := [(.detectsUnstructuredFlows, [.unstructuredSession], [])]
/-- For a PDU session of the Unstructured type, the UPF detects no QoS flows for QoS enforcement. -/
abbrev unstructuredFlowsAreNotDetected : Rule (Conduct PlaneDeed PlaneCase [.detectsUnstructuredFlows]) where
  sources := [⟨"23.501", "5.8.2.4.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called unstructuredFlowsAreNotDetected.table = true
  demands x := x.done = false
  respected := ⟨.detectsUnstructuredFlows, [.unstructuredSession], false⟩
  broken := ⟨.detectsUnstructuredFlows, [.unstructuredSession], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unstructuredFlowsAreNotDetected.watch : Watch unstructuredFlowsAreNotDetected where read := planeConducts [.detectsUnstructuredFlows]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def rulesSayWhatToDetectAndDo.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.detectionRule, [.pdrGiven], [], [.has .detectionInformation]), (.forwardingRule, [.pdrGiven], [], [.has .operation]), (.forwardingRule, [.pdrGiven, .farForwards], [], [.has .target])]
/-- The SMF gives the UPF the detection information of each PDR, and for its traffic a FAR with the operation and, when it forwards, the target. -/
abbrev rulesSayWhatToDetectAndDo : Rule (Writing PlaneMessage PlaneItem PlaneCase [.detectionRule, .forwardingRule]) where
  sources := [⟨"23.501", "5.8.2.4.1"⟩, ⟨"23.501", "5.8.2.4.2"⟩, ⟨"23.501", "5.8.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called rulesSayWhatToDetectAndDo.table = true
  demands x := x.sent = true ∧ x.fits rulesSayWhatToDetectAndDo.table = true
  respected := ⟨.detectionRule, [.pdrGiven], [], [(.detectionInformation, [57])], true⟩
  broken := ⟨.detectionRule, [.pdrGiven], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesSayWhatToDetectAndDo.watch : Watch rulesSayWhatToDetectAndDo where read := planeWritings [.detectionRule, .forwardingRule]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def macAddressesAreLearnt.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.macEntry, [.macForwardingAsked, .frameFromN6], [], [.copies .macAddress .sourceMac, .copies .port .incomingPort]), (.macEntry, [.macForwardingAsked, .frameFromSession], [], [.copies .macAddress .sourceMac, .copies .port .incomingPort])]
/-- With MAC forwarding asked, the UPF learns the source MAC address of each downlink frame on N6 and each uplink frame on a PDU session, with the interface or session where it came. -/
abbrev macAddressesAreLearnt : Rule (Writing PlaneMessage PlaneItem PlaneCase [.macEntry]) where
  sources := [⟨"23.501", "5.8.2.5.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called macAddressesAreLearnt.table = true
  demands x := x.sent = true ∧ x.fits macAddressesAreLearnt.table = true
  respected := ⟨.macEntry, [.macForwardingAsked, .frameFromN6], [(.sourceMac, [63]), (.incomingPort, [67])], [(.macAddress, [63]), (.port, [67])], true⟩
  broken := ⟨.macEntry, [.macForwardingAsked, .frameFromN6], [(.sourceMac, [63]), (.incomingPort, [67])], [(.macAddress, [64]), (.port, [67])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macAddressesAreLearnt.watch : Watch macAddressesAreLearnt where read := planeWritings [.macEntry]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def framesGoWhereTheMacIs.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.forwardedFrame, [.macForwardingAsked, .knownUnicastDestination], [.destinationIsIncomingPort], [.copies .port .learntPort])]
/-- With MAC forwarding asked, a unicast frame to a MAC address that was learnt goes to the PDU session or N6 interface where this was, unless it came from there. -/
abbrev framesGoWhereTheMacIs : Rule (Writing PlaneMessage PlaneItem PlaneCase [.forwardedFrame]) where
  sources := [⟨"23.501", "5.8.2.5.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called framesGoWhereTheMacIs.table = true
  demands x := x.sent = true ∧ x.fits framesGoWhereTheMacIs.table = true
  respected := ⟨.forwardedFrame, [.macForwardingAsked, .knownUnicastDestination], [(.learntPort, [67])], [(.port, [67])], true⟩
  broken := ⟨.forwardedFrame, [.macForwardingAsked, .knownUnicastDestination], [(.learntPort, [67])], [(.port, [68])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def framesGoWhereTheMacIs.watch : Watch framesGoWhereTheMacIs where read := planeWritings [.forwardedFrame]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def macAddressesAreForgotten.table : List (Line PlaneDeed PlaneCase) := [(.keepsOldMacAssociation, [.macUnseenForTheTime], []), (.keepsOldMacAssociation, [.macSeenElsewhere], [])]
/-- A MAC address is no longer associated with a PDU session or interface when it was not seen there as a source for the pre-defined time, or was seen under another one. -/
abbrev macAddressesAreForgotten : Rule (Conduct PlaneDeed PlaneCase [.keepsOldMacAssociation]) where
  sources := [⟨"23.501", "5.8.2.5.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called macAddressesAreForgotten.table = true
  demands x := x.done = false
  respected := ⟨.keepsOldMacAssociation, [.macUnseenForTheTime], false⟩
  broken := ⟨.keepsOldMacAssociation, [.macUnseenForTheTime], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macAddressesAreForgotten.watch : Watch macAddressesAreForgotten where read := planeConducts [.keepsOldMacAssociation]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def pathSwitchHasTheNewTunnel.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.pathSwitchRequest, [.handoverWithoutUpfChange, .upfBuildsMarkers], [], [.copies .sessionId .sessionIdOfUe, .copies .remoteTunnel .newAnTunnel, .has .endMarkerMark]), (.pathSwitchRequest, [.handoverWithoutUpfChange, .smfBuildsMarkers], [], [.copies .sessionId .sessionIdOfUe, .copies .remoteTunnel .newAnTunnel]), (.pathSwitchRequest, [.handoverWithN3UpfChange, .upfBuildsMarkers], [], [.copies .sessionId .sessionIdOfUe, .copies .remoteTunnel .newCnTunnel, .has .endMarkerMark]), (.pathSwitchRequest, [.handoverWithN3UpfChange, .smfBuildsMarkers], [], [.copies .sessionId .sessionIdOfUe, .copies .remoteTunnel .newCnTunnel])]
/-- In a handover that keeps the UPF, the SMF sends it the new AN Tunnel Info; in one that changes the UPF terminating N3, it sends the UPF behind it, on N9, the new CN Tunnel Info. When the UPF builds the end markers, the request also asks for them. -/
abbrev pathSwitchHasTheNewTunnel : Rule (Writing PlaneMessage PlaneItem PlaneCase [.pathSwitchRequest]) where
  sources := [⟨"23.501", "5.8.2.9.1"⟩, ⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pathSwitchHasTheNewTunnel.table = true
  demands x := x.sent = true ∧ x.fits pathSwitchHasTheNewTunnel.table = true
  respected := ⟨.pathSwitchRequest, [.handoverWithoutUpfChange, .upfBuildsMarkers], [(.sessionIdOfUe, [73]), (.newAnTunnel, [77])], [(.sessionId, [73]), (.remoteTunnel, [77]), (.endMarkerMark, [1])], true⟩
  broken := ⟨.pathSwitchRequest, [.handoverWithoutUpfChange, .upfBuildsMarkers], [(.sessionIdOfUe, [73]), (.newAnTunnel, [77])], [(.sessionId, [74]), (.remoteTunnel, [77]), (.endMarkerMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchHasTheNewTunnel.watch : Watch pathSwitchHasTheNewTunnel where read := planeWritings [.pathSwitchRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newTunnelIsTheOneGiven.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.newPath, [.pathSwitchAsked], [], [.copies .remoteTunnel .givenTunnel]), (.newPath, [.endMarkersAsked], [], [.copies .remoteTunnel .givenTunnel])]
/-- After the switch, the UPF sends to the tunnel that the SMF gave. -/
abbrev newTunnelIsTheOneGiven : Rule (Writing PlaneMessage PlaneItem PlaneCase [.newPath]) where
  sources := [⟨"23.501", "5.8.2.9.1"⟩, ⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["UPF", "PSA UPF"]
  applies x := x.called newTunnelIsTheOneGiven.table = true ∧ x.sent = true
  demands x := x.fits newTunnelIsTheOneGiven.table = true
  respected := ⟨.newPath, [.pathSwitchAsked], [(.givenTunnel, [77])], [(.remoteTunnel, [77])], true⟩
  broken := ⟨.newPath, [.pathSwitchAsked], [(.givenTunnel, [77])], [(.remoteTunnel, [78])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTunnelIsTheOneGiven.watch : Watch newTunnelIsTheOneGiven where read := planeWritings [.newPath]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def eachOldTunnelGetsAMarker.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.endMarkerSet, [.endMarkersAsked], [], [.covers .markedTunnels .oldTunnels])]
/-- The end markers go on every GTP-U tunnel of the old path. -/
abbrev eachOldTunnelGetsAMarker : Rule (Writing PlaneMessage PlaneItem PlaneCase [.endMarkerSet]) where
  sources := [⟨"23.501", "5.8.2.9.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called eachOldTunnelGetsAMarker.table = true
  demands x := x.sent = true ∧ x.fits eachOldTunnelGetsAMarker.table = true
  respected := ⟨.endMarkerSet, [.endMarkersAsked], [(.oldTunnels, [87, 1087])], [(.markedTunnels, [87, 1087])], true⟩
  broken := ⟨.endMarkerSet, [.endMarkersAsked], [(.oldTunnels, [87, 1087])], [(.markedTunnels, [87, 1088])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachOldTunnelGetsAMarker.watch : Watch eachOldTunnelGetsAMarker where read := planeWritings [.endMarkerSet]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfSendsItsEndMarkers.table : List (Line PlaneDeed PlaneCase) := [(.buildsEndMarkers, [.smfBuildsMarkers, .pathSwitchDone], [])]
/-- When the SMF builds the end markers, it sends them to the UPF once the path is switched. -/
abbrev smfSendsItsEndMarkers : Rule (Conduct PlaneDeed PlaneCase [.buildsEndMarkers]) where
  sources := [⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfSendsItsEndMarkers.table = true
  demands x := x.done = true
  respected := ⟨.buildsEndMarkers, [.smfBuildsMarkers, .pathSwitchDone], true⟩
  broken := ⟨.buildsEndMarkers, [.smfBuildsMarkers, .pathSwitchDone], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfSendsItsEndMarkers.watch : Watch smfSendsItsEndMarkers where read := planeConducts [.buildsEndMarkers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMarkersReachTheOldPath.table : List (Line PlaneDeed PlaneCase) := [(.forwardsMarkersToTheOldPath, [.markersOfTheSmf, .oldN3Path], []), (.forwardsMarkersToTheOldPath, [.markersOfTheSmf, .oldN9Path], [])]
/-- The UPF forwards the end markers of the SMF to the source NG-RAN, and the PSA UPF to the source UPF. -/
abbrev smfMarkersReachTheOldPath : Rule (Conduct PlaneDeed PlaneCase [.forwardsMarkersToTheOldPath]) where
  sources := [⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["UPF", "PSA UPF"]
  applies x := x.called smfMarkersReachTheOldPath.table = true
  demands x := x.done = true
  respected := ⟨.forwardsMarkersToTheOldPath, [.markersOfTheSmf, .oldN3Path], true⟩
  broken := ⟨.forwardsMarkersToTheOldPath, [.markersOfTheSmf, .oldN3Path], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMarkersReachTheOldPath.watch : Watch smfMarkersReachTheOldPath where read := planeConducts [.forwardsMarkersToTheOldPath]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def tunnelsOutliveIdle.table : List (Line PlaneDeed PlaneCase) := [(.releasesTunnelsAtIdle, [.severalUpfs, .ueEntersIdle], [])]
/-- The tunnels between the UPFs of a PDU session are not released because the UE enters CM-IDLE. -/
abbrev tunnelsOutliveIdle : Rule (Conduct PlaneDeed PlaneCase [.releasesTunnelsAtIdle]) where
  sources := [⟨"23.501", "5.8.2.10"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called tunnelsOutliveIdle.table = true
  demands x := x.done = false
  respected := ⟨.releasesTunnelsAtIdle, [.severalUpfs, .ueEntersIdle], false⟩
  broken := ⟨.releasesTunnelsAtIdle, [.severalUpfs, .ueEntersIdle], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelsOutliveIdle.watch : Watch tunnelsOutliveIdle where read := planeConducts [.releasesTunnelsAtIdle]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oneUpfBuffers.table : List (Line PlaneDeed PlaneCase) := [(.buffersDownlink, [.bufferingInUpfDecided, .upConnectionDeactivated, .n3UpfReleased, .connectedToTheReleased], []), (.buffersDownlink, [.bufferingInUpfDecided, .upConnectionDeactivated, .n3UpfKept, .terminatesN3], []), (.passesToTheBufferingUpf, [.mtTrafficAtAnchor, .otherUpfBuffers], [])]
/-- With buffering in the UPF and the UP connection deactivated, the UPF terminating N3 buffers the downlink packets, or, when it was released, the UPF that was connected to it. The PSA UPF forwards them over N9 to the one that buffers. -/
abbrev oneUpfBuffers : Rule (Conduct PlaneDeed PlaneCase [.buffersDownlink, .passesToTheBufferingUpf]) where
  sources := [⟨"23.501", "5.8.2.10"⟩]
  strength := .must
  actors := ["UPF", "PSA UPF"]
  applies x := x.called oneUpfBuffers.table = true
  demands x := x.done = true
  respected := ⟨.buffersDownlink, [.bufferingInUpfDecided, .upConnectionDeactivated, .n3UpfReleased, .connectedToTheReleased], true⟩
  broken := ⟨.buffersDownlink, [.bufferingInUpfDecided, .upConnectionDeactivated, .n3UpfReleased, .connectedToTheReleased], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneUpfBuffers.watch : Watch oneUpfBuffers where read := planeConducts [.buffersDownlink, .passesToTheBufferingUpf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def bufferedPacketsMoveToTheNewUpf.table : List (Line PlaneDeed PlaneCase) := [(.establishesForwardingTunnel, [.activatedByDownlinkData, .newN3Upf], []), (.transfersBufferedPackets, [.activatedByDownlinkData, .newN3Upf, .holdsBufferedPackets], [])]
/-- When downlink data activates the UP connection and a new UPF terminates N3, a data forwarding tunnel is established to it from the UPF with buffered packets, which sends them through it. -/
abbrev bufferedPacketsMoveToTheNewUpf : Rule (Conduct PlaneDeed PlaneCase [.establishesForwardingTunnel, .transfersBufferedPackets]) where
  sources := [⟨"23.501", "5.8.2.10"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called bufferedPacketsMoveToTheNewUpf.table = true
  demands x := x.done = true
  respected := ⟨.establishesForwardingTunnel, [.activatedByDownlinkData, .newN3Upf], true⟩
  broken := ⟨.establishesForwardingTunnel, [.activatedByDownlinkData, .newN3Upf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferedPacketsMoveToTheNewUpf.watch : Watch bufferedPacketsMoveToTheNewUpf where read := planeConducts [.establishesForwardingTunnel, .transfersBufferedPackets]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfSupportsBuffering.table : List (Line PlaneDeed PlaneCase) := [(.supportsBuffering, [.servesSessions], [])]
/-- Every UPF supports the buffering of downlink packets. -/
abbrev upfSupportsBuffering : Rule (Conduct PlaneDeed PlaneCase [.supportsBuffering]) where
  sources := [⟨"23.501", "5.8.2.19.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfSupportsBuffering.table = true
  demands x := x.done = true
  respected := ⟨.supportsBuffering, [.servesSessions], true⟩
  broken := ⟨.supportsBuffering, [.servesSessions], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfSupportsBuffering.watch : Watch upfSupportsBuffering where read := planeConducts [.supportsBuffering]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayBuffer.table : List (Line PlaneDeed PlaneCase) := [(.supportsBuffering, [], []), (.choosesSmfBuffering, [.upConnectionDeactivated, .smfWithBuffering], [])]
/-- The SMF may support buffering, and may then activate it in the SMF instead of the UPF when the UP connection is deactivated. -/
abbrev smfMayBuffer : Rule (Conduct PlaneDeed PlaneCase [.supportsBuffering, .choosesSmfBuffering]) where
  sources := [⟨"23.501", "5.8.2.19.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayBuffer.table = true
  demands x := x.done = true
  respected := ⟨.supportsBuffering, [], true⟩
  broken := ⟨.supportsBuffering, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayBuffer.watch : Watch smfMayBuffer where read := planeConducts [.supportsBuffering, .choosesSmfBuffering]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfBuffersOnlyIfItCan.table : List (Line PlaneDeed PlaneCase) := [(.choosesSmfBuffering, [.smfWithoutBuffering], [.smfWithBuffering])]
/-- An SMF without the buffering capability does not activate buffering in the SMF. -/
abbrev smfBuffersOnlyIfItCan : Rule (Conduct PlaneDeed PlaneCase [.choosesSmfBuffering]) where
  sources := [⟨"23.501", "5.8.2.19.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfBuffersOnlyIfItCan.table = true
  demands x := x.done = false
  respected := ⟨.choosesSmfBuffering, [.smfWithoutBuffering], false⟩
  broken := ⟨.choosesSmfBuffering, [.smfWithoutBuffering], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfBuffersOnlyIfItCan.watch : Watch smfBuffersOnlyIfItCan where read := planeConducts [.choosesSmfBuffering]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def onlyTheFirstPacketIsReported.table : List (Line PlaneDeed PlaneCase) := [(.reportsLaterArrival, [.bufferingStarted, .arrivalAlreadyReported], []), (.reportsLaterDiscard, [.bufferingStarted, .discardAlreadyReported], [])]
/-- The UPF reports neither the arrival of later downlink packets until the buffering is activated again, nor later discarded ones in the same period. -/
abbrev onlyTheFirstPacketIsReported : Rule (Conduct PlaneDeed PlaneCase [.reportsLaterArrival, .reportsLaterDiscard]) where
  sources := [⟨"23.501", "5.8.2.19.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called onlyTheFirstPacketIsReported.table = true
  demands x := x.done = false
  respected := ⟨.reportsLaterArrival, [.bufferingStarted, .arrivalAlreadyReported], false⟩
  broken := ⟨.reportsLaterArrival, [.bufferingStarted, .arrivalAlreadyReported], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheFirstPacketIsReported.watch : Watch onlyTheFirstPacketIsReported where read := planeConducts [.reportsLaterArrival, .reportsLaterDiscard]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def bufferIsEmptiedAtActivation.table : List (Line PlaneDeed PlaneCase) := [(.tellsTheNewBufferingState, [.upConnectionActivated, .upfWasBuffering], []), (.forwardsBufferedToTheRan, [.upConnectionActivated, .holdsBufferedPackets], [.newN3Upf]), (.forwardsBufferedToTheRan, [.upConnectionActivated, .smfBufferedArrives], [])]
/-- When the UP connection is activated, the SMF tells the UPF of the change of the buffering state, and the UPF forwards to the (R)AN the packets that it buffered, or that come from the buffer of the SMF. -/
abbrev bufferIsEmptiedAtActivation : Rule (Conduct PlaneDeed PlaneCase [.tellsTheNewBufferingState, .forwardsBufferedToTheRan]) where
  sources := [⟨"23.501", "5.8.2.19.2"⟩, ⟨"23.501", "5.8.2.19.3"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called bufferIsEmptiedAtActivation.table = true
  demands x := x.done = true
  respected := ⟨.tellsTheNewBufferingState, [.upConnectionActivated, .upfWasBuffering], true⟩
  broken := ⟨.tellsTheNewBufferingState, [.upConnectionActivated, .upfWasBuffering], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferIsEmptiedAtActivation.watch : Watch bufferIsEmptiedAtActivation where read := planeConducts [.tellsTheNewBufferingState, .forwardsBufferedToTheRan]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ipupsForwardsOnlyValidPackets.table : List (Line PlaneDeed PlaneCase) := [(.forwardsN9Packet, [.packetOfNoActiveSession], []), (.forwardsN9Packet, [.packetMalformed], [])]
/-- A UPF with IPUPS does not forward a GTP-U packet received over N9 that belongs to no active PDU session or that is malformed. -/
abbrev ipupsForwardsOnlyValidPackets : Rule (Conduct PlaneDeed PlaneCase [.forwardsN9Packet]) where
  sources := [⟨"23.501", "5.8.2.14"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called ipupsForwardsOnlyValidPackets.table = true
  demands x := x.done = false
  respected := ⟨.forwardsN9Packet, [.packetOfNoActiveSession], false⟩
  broken := ⟨.forwardsN9Packet, [.packetOfNoActiveSession], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipupsForwardsOnlyValidPackets.watch : Watch ipupsForwardsOnlyValidPackets where read := planeConducts [.forwardsN9Packet]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfForwardingFunctions.table : List (Line PlaneDeed PlaneCase) := [(.supportsTunnelHandling, [], []), (.supportsSmfForwarding, [], []), (.supportsDnRequestContainer, [], []), (.supportsLocalSteering, [], []), (.supportsVnGroupForwarding, [], []), (.supportsEasdfForwarding, [], [])]
/-- The UPF provides these forwarding functions: N3 and N9 tunnel handling; traffic to and from the SMF; the SM PDU DN Request Container to the DN-AAA server; traffic steering by local policy; the N4 rules of a 5G VN group; traffic to and from the EASDF. -/
abbrev upfForwardingFunctions : Rule (Conduct PlaneDeed PlaneCase [.supportsTunnelHandling, .supportsSmfForwarding, .supportsDnRequestContainer, .supportsLocalSteering, .supportsVnGroupForwarding, .supportsEasdfForwarding]) where
  sources := [⟨"23.501", "5.8.2.5.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfForwardingFunctions.table = true
  demands x := x.done = true
  respected := ⟨.supportsTunnelHandling, [], true⟩
  broken := ⟨.supportsTunnelHandling, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfForwardingFunctions.watch : Watch upfForwardingFunctions where read := planeConducts [.supportsTunnelHandling, .supportsSmfForwarding, .supportsDnRequestContainer, .supportsLocalSteering, .supportsVnGroupForwarding, .supportsEasdfForwarding]

end FiveG.UserPlane
