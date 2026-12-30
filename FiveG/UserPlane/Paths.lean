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
def upfBuildsEndMarkersOnRequest.table : List (Line PlaneDeed PlaneCase) := [(.switchesN3WithMarkers, [.handoverWithoutUpfChange, .upfBuildsMarkers], []), (.switchesN9WithMarkers, [.handoverWithN3UpfChange, .upfBuildsMarkers], []), (.sendsEndMarkersAfterLastPdu, [.endMarkersAsked, .oldN3Path], []), (.sendsEndMarkersAfterLastPdu, [.endMarkersAsked, .oldN9Path], []), (.relaysEndMarkers, [.endMarkersOnN9], [])]
/-- When the UPF builds the end markers: in a handover keeping the UPF, the SMF sends the new AN Tunnel Info and asks for end markers; when the UPF terminating N3 changes, the SMF asks the UPF with the N9 towards it to switch with the new CN Tunnel Info and send end markers. Asked, the UPF sends end markers on each tunnel of the old path after its last PDU, and the source UPF passes those from N9 on each N3 tunnel towards the source NG-RAN. -/
abbrev upfBuildsEndMarkersOnRequest : Rule (Conduct PlaneDeed PlaneCase [.switchesN3WithMarkers, .switchesN9WithMarkers, .sendsEndMarkersAfterLastPdu, .relaysEndMarkers]) where
  sources := [⟨"23.501", "5.8.2.9.1"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called upfBuildsEndMarkersOnRequest.table = true
  demands x := x.done = true
  respected := ⟨.switchesN3WithMarkers, [.handoverWithoutUpfChange, .upfBuildsMarkers], true⟩
  broken := ⟨.switchesN3WithMarkers, [.handoverWithoutUpfChange, .upfBuildsMarkers], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfBuildsEndMarkersOnRequest.watch : Watch upfBuildsEndMarkersOnRequest where read := planeConducts [.switchesN3WithMarkers, .switchesN9WithMarkers, .sendsEndMarkersAfterLastPdu, .relaysEndMarkers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfBuildsEndMarkersAfterSwitch.table : List (Line PlaneDeed PlaneCase) := [(.switchesN3Path, [.handoverWithoutUpfChange, .smfBuildsMarkers], []), (.switchesN9Path, [.handoverWithN3UpfChange, .smfBuildsMarkers], []), (.replacesTunnelAfterLastPdu, [.pathSwitchAsked, .oldN3Path], []), (.replacesTunnelAfterLastPdu, [.pathSwitchAsked, .oldN9Path], [])]
/-- When the SMF builds the end markers: in a handover keeping the UPF, the SMF sends the new AN Tunnel Info; with a change of UPF, it sends the PSA UPF the new CN Tunnel Info. The UPF asked to switch replaces the old tunnel info after the last PDU on the old path, and answers. -/
abbrev smfBuildsEndMarkersAfterSwitch : Rule (Conduct PlaneDeed PlaneCase [.switchesN3Path, .switchesN9Path, .replacesTunnelAfterLastPdu]) where
  sources := [⟨"23.501", "5.8.2.9.2"⟩]
  strength := .must
  actors := ["SMF", "UPF", "PSA UPF"]
  applies x := x.called smfBuildsEndMarkersAfterSwitch.table = true
  demands x := x.done = true
  respected := ⟨.switchesN3Path, [.handoverWithoutUpfChange, .smfBuildsMarkers], true⟩
  broken := ⟨.switchesN3Path, [.handoverWithoutUpfChange, .smfBuildsMarkers], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfBuildsEndMarkersAfterSwitch.watch : Watch smfBuildsEndMarkersAfterSwitch where read := planeConducts [.switchesN3Path, .switchesN9Path, .replacesTunnelAfterLastPdu]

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
def smfStartsBuffering.table : List (Line PlaneDeed PlaneCase) := [(.asksToBuffer, [.bufferingInUpfDecided], []), (.asksArrivalReport, [.sdfBufferedWithDiscardReport], []), (.checksFirstForTheFlow, [.sdfReportReceived], []), (.appliesDownlinkNotification, [.sdfReportReceived, .firstReportForFlow], [])]
/-- Having decided to buffer in the UPF, the SMF tells it to start; asking a service data flow to be buffered with a report of the first discard, it also asks for the report of the first arrival; it checks whether a report for a service data flow is the first for the QoS flow, and if so goes on as 5.4.3.1 says. -/
abbrev smfStartsBuffering : Rule (Conduct PlaneDeed PlaneCase [.asksToBuffer, .asksArrivalReport, .checksFirstForTheFlow, .appliesDownlinkNotification]) where
  sources := [⟨"23.501", "5.8.2.19.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfStartsBuffering.table = true
  demands x := x.done = true
  respected := ⟨.asksToBuffer, [.bufferingInUpfDecided], true⟩
  broken := ⟨.asksToBuffer, [.bufferingInUpfDecided], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfStartsBuffering.watch : Watch smfStartsBuffering where read := planeConducts [.asksToBuffer, .asksArrivalReport, .checksFirstForTheFlow, .appliesDownlinkNotification]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfReportsBufferingEvents.table : List (Line PlaneDeed PlaneCase) := [(.reportsFirstArrival, [.bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked], []), (.reportsFirstDiscard, [.bufferingStarted, .firstDiscardInPeriod, .discardReportAsked], []), (.flushesUplinkFirst, [.uplinkBufferingStopped], [])]
/-- Once buffering, the UPF set up to report informs the SMF of the first downlink packet, and of the first buffered packet discarded in the period because of the time or amount configured; when the uplink buffering stops it forwards all buffered uplink packets before new ones. -/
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
