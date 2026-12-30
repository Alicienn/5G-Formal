import FiveG.UserPlane.Paths

/-! The rules of `Paths.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathsCourse1 : List Event := [
  planeSays 1 "smf" .asksTunnelAllocation [.tunnelInfoNeeded] true,
  planeSays 2 "smf" .asksTunnelRelease [.sessionReleased] true,
  planeSays 3 "smf" .asksTunnelRelease [.upfLeavesThePath] true,
  planeSays 4 "upf" .managesTunnelSpace [.servesSessions] true,
  planeSays 5 "upf" .treatsByThePdr [.packetMatchesPdr] true,
  planeSays 6 "smf" .asksMacForwarding [.ethernetAnchor] true,
  planeSays 7 "smf" .asksMacReports [] true,
  planeSays 8 "smf" .setsEthernetSessionInformation [.forEachSessionOfInstance] true,
  planeSays 9 "smf" .givesMacForwardingRules [.unicastTraffic, .macsReported] true,
  planeSays 10 "upf" .floodsToSessionsOfInstance [.macForwardingAsked, .groupDestinationFromN6] true,
  planeSays 11 "upf" .floodsToN6AndOtherSessions [.macForwardingAsked, .groupDestinationFromSession] true,
  planeSays 12 "upf" .floodsUnknownDestination [.macForwardingAsked, .unknownUnicastDestination] true,
  planeSays 13 "upf" .repeatsOnTheIncomingPort [.floodsAFrame] false,
  planeSays 14 "upf" .crossesVlans [.macForwardingAsked, .taggedWithVlan, .vlanNotRemoved] false,
  planeSays 15 "upf" .dropsTheFrame [.macForwardingAsked, .destinationIsIncomingPort] true,
  planeSays 16 "upf" .followsTheResolutionRequest [.resolutionTraffic, .smfAskedCacheOrRedirect] true,
  planeSays 17 "smf" .switchesN3WithMarkers [.handoverWithoutUpfChange, .upfBuildsMarkers] true,
  planeSays 18 "smf" .switchesN9WithMarkers [.handoverWithN3UpfChange, .upfBuildsMarkers] true,
  planeSays 19 "smf" .sendsEndMarkersAfterLastPdu [.endMarkersAsked, .oldN3Path] true,
  planeSays 20 "smf" .sendsEndMarkersAfterLastPdu [.endMarkersAsked, .oldN9Path] true,
  planeSays 21 "smf" .relaysEndMarkers [.endMarkersOnN9] true,
  planeSays 22 "smf" .switchesN3Path [.handoverWithoutUpfChange, .smfBuildsMarkers] true,
  planeSays 23 "smf" .switchesN9Path [.handoverWithN3UpfChange, .smfBuildsMarkers] true,
  planeSays 24 "smf" .replacesTunnelAfterLastPdu [.pathSwitchAsked, .oldN3Path] true,
  planeSays 25 "smf" .replacesTunnelAfterLastPdu [.pathSwitchAsked, .oldN9Path] true,
  planeSays 26 "5gc" .tunnelsPerSession [.servesSessions] true,
  planeSays 27 "smf" .releasesTheN3Upf [.upConnectionDeactivated] true,
  planeSays 28 "smf" .keepsTheIntermediateUpf [.upConnectionDeactivated, .ueLeftIntermediateArea] true,
  planeSays 29 "smf" .removesInterUpfTunnel [.upConnectionDeactivated, .ueLeftIntermediateArea] true,
  planeSays 30 "smf" .reallocatesInterUpfTunnel [.upConnectionDeactivated, .ueLeftIntermediateArea] true,
  planeSays 31 "smf" .asksToBuffer [.bufferingInUpfDecided] true,
  planeSays 32 "smf" .asksArrivalReport [.sdfBufferedWithDiscardReport] true,
  planeSays 33 "smf" .checksFirstForTheFlow [.sdfReportReceived] true,
  planeSays 34 "smf" .appliesDownlinkNotification [.sdfReportReceived, .firstReportForFlow] true
]

def pathsSubject1 : Subject where
  title := "23.501: tunnels, end markers and buffering"
  members := [⟨smfAsksForTunnelInfo.watch⟩, ⟨upfManagesTunnelSpace.watch⟩, ⟨matchedPacketIsTreated.watch⟩, ⟨smfMayAskMacForwarding.watch⟩, ⟨groupFramesShouldBeFlooded.watch⟩, ⟨framesDoNotGoBack.watch⟩, ⟨loopingFrameIsDropped.watch⟩, ⟨upfBuildsEndMarkersOnRequest.watch⟩, ⟨smfBuildsEndMarkersAfterSwitch.watch⟩, ⟨sessionsAreTunnelled.watch⟩, ⟨intermediateUpfMayChange.watch⟩, ⟨smfStartsBuffering.watch⟩]
  scenario := pathsCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathsCourse2 : List Event := [
  planeSays 1 "upf" .reportsFirstArrival [.bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked] true,
  planeSays 2 "upf" .reportsFirstDiscard [.bufferingStarted, .firstDiscardInPeriod, .discardReportAsked] true,
  planeSays 3 "upf" .flushesUplinkFirst [.uplinkBufferingStopped] true,
  planeSays 4 "upf" .reportsFirstArrival [.bufferingStarted, .firstDownlinkArrives, .noArrivalReportAsked] false,
  planeSays 5 "upf" .reportsFirstDiscard [.bufferingStarted, .firstDiscardInPeriod, .noDiscardReportAsked] false,
  planeSays 6 "smf" .asksDataSize [.arrivalReported] true,
  planeSays 7 "smf" .stopsBuffering [.longDeactivation] true,
  planeSays 8 "smf" .controlsUplinkBuffering [.applicationOfPccRule] true,
  planeSays 9 "smf" .asksDownlinkToSmf [.bufferingInSmfDecided] true,
  planeSays 10 "smf" .sendsBufferedToUpf [.upConnectionActivated, .bufferedStillValid] true,
  planeSays 11 "smf" .sendsBufferedToUpf [.upConnectionActivated, .bufferedExpired] false,
  planeSays 12 "upf" .forwardsN9Packet [.packetOfNoActiveSession] false,
  planeSays 13 "upf" .forwardsN9Packet [.packetMalformed] false,
  planeSays 14 "upf" .supportsTunnelHandling [] true,
  planeSays 15 "upf" .supportsSmfForwarding [] true,
  planeSays 16 "upf" .supportsDnRequestContainer [] true,
  planeSays 17 "upf" .supportsLocalSteering [] true,
  planeSays 18 "upf" .supportsVnGroupForwarding [] true,
  planeSays 19 "upf" .supportsEasdfForwarding [] true
]

def pathsSubject2 : Subject where
  title := "23.501: tunnels, end markers and buffering (2)"
  members := [⟨upfReportsBufferingEvents.watch⟩, ⟨upfReportsOnlyWhenAsked.watch⟩, ⟨smfMayTuneBuffering.watch⟩, ⟨smfBuffersItself.watch⟩, ⟨expiredPacketsStay.watch⟩, ⟨ipupsForwardsOnlyValidPackets.watch⟩, ⟨upfForwardingFunctions.watch⟩]
  scenario := pathsCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
