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
  planeSays 17 "upf" .sendsEndMarkersAfterLastPdu [.endMarkersAsked, .oldN3Path] true,
  planeSays 18 "upf" .sendsEndMarkersAfterLastPdu [.endMarkersAsked, .oldN9Path] true,
  planeSays 19 "upf" .relaysEndMarkers [.endMarkersOnN9] true,
  planeSays 20 "upf" .replacesTunnelAfterLastPdu [.pathSwitchAsked, .oldN3Path] true,
  planeSays 21 "upf" .replacesTunnelAfterLastPdu [.pathSwitchAsked, .oldN9Path] true,
  planeSays 22 "upf" .acknowledgesPathSwitch [.pathSwitchAsked, .oldN3Path] true,
  planeSays 23 "upf" .acknowledgesPathSwitch [.pathSwitchAsked, .oldN9Path] true,
  planeSays 24 "5gc" .tunnelsPerSession [.servesSessions] true,
  planeSays 25 "smf" .releasesTheN3Upf [.upConnectionDeactivated] true,
  planeSays 26 "smf" .keepsTheIntermediateUpf [.upConnectionDeactivated, .ueLeftIntermediateArea] true,
  planeSays 27 "smf" .removesInterUpfTunnel [.upConnectionDeactivated, .ueLeftIntermediateArea] true,
  planeSays 28 "smf" .reallocatesInterUpfTunnel [.upConnectionDeactivated, .ueLeftIntermediateArea] true,
  planeSays 29 "smf" .asksToBuffer [.bufferingInUpfDecided] true,
  planeSays 30 "smf" .asksArrivalReport [.sdfBufferedWithDiscardReport] true,
  planeSays 31 "smf" .checksFirstForTheFlow [.sdfReportReceived] true,
  planeSays 32 "smf" .appliesDownlinkNotification [.sdfReportReceived, .firstReportForFlow] true,
  planeSays 33 "smf" .decidesWhoCountsTheBuffer [.bufferingInUpfDecided] true
]

def pathsSubject1 : Subject where
  title := "23.501: tunnels, end markers and buffering"
  members := [⟨smfAsksForTunnelInfo.watch⟩, ⟨upfManagesTunnelSpace.watch⟩, ⟨matchedPacketIsTreated.watch⟩, ⟨smfMayAskMacForwarding.watch⟩, ⟨groupFramesShouldBeFlooded.watch⟩, ⟨framesDoNotGoBack.watch⟩, ⟨loopingFrameIsDropped.watch⟩, ⟨upfBuildsEndMarkersOnRequest.watch⟩, ⟨tunnelIsReplacedAfterTheLastPdu.watch⟩, ⟨sessionsAreTunnelled.watch⟩, ⟨intermediateUpfMayChange.watch⟩, ⟨smfStartsBuffering.watch⟩]
  scenario := pathsCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathsCourse2 : List Event := [
  planeSays 1 "upf" .reportsFirstArrival [.bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked] true,
  planeSays 2 "upf" .reportsFirstArrival [.bufferingReactivated, .firstDownlinkArrives, .arrivalReportAsked] true,
  planeSays 3 "upf" .reportsFirstDiscard [.bufferingStarted, .firstDiscardInPeriod, .discardReportAsked] true,
  planeSays 4 "upf" .flushesUplinkFirst [.uplinkBufferingStopped] true,
  planeSays 5 "upf" .reportsFirstArrival [.bufferingStarted, .firstDownlinkArrives, .noArrivalReportAsked] false,
  planeSays 6 "upf" .reportsFirstDiscard [.bufferingStarted, .firstDiscardInPeriod, .noDiscardReportAsked] false,
  planeSays 7 "smf" .asksDataSize [.arrivalReported] true,
  planeSays 8 "smf" .stopsBuffering [.longDeactivation] true,
  planeSays 9 "smf" .controlsUplinkBuffering [.applicationOfPccRule] true,
  planeSays 10 "smf" .asksDownlinkToSmf [.bufferingInSmfDecided] true,
  planeSays 11 "smf" .sendsBufferedToUpf [.upConnectionActivated, .bufferedStillValid] true,
  planeSays 12 "smf" .sendsBufferedToUpf [.upConnectionActivated, .bufferedExpired] false,
  planeSays 13 "upf" .detectsUnstructuredFlows [.unstructuredSession] false,
  planeWrites 14 "smf" .detectionRule [.pdrGiven] [] [(.detectionInformation, [57])] true,
  planeWrites 15 "smf" .forwardingRule [.pdrGiven] [] [(.operation, [59])] true,
  planeWrites 16 "smf" .forwardingRule [.pdrGiven, .farForwards] [] [(.operation, [59]), (.target, [61])] true,
  planeWrites 17 "upf" .macEntry [.macForwardingAsked, .frameFromN6] [(.sourceMac, [63]), (.incomingPort, [67])] [(.macAddress, [63]), (.port, [67])] true,
  planeWrites 18 "upf" .macEntry [.macForwardingAsked, .frameFromSession] [(.sourceMac, [63]), (.incomingPort, [67])] [(.macAddress, [63]), (.port, [67])] true,
  planeWrites 19 "upf" .forwardedFrame [.macForwardingAsked, .knownUnicastDestination] [(.learntPort, [67])] [(.port, [67])] true,
  planeSays 20 "upf" .keepsOldMacAssociation [.macUnseenForTheTime] false,
  planeSays 21 "upf" .keepsOldMacAssociation [.macSeenElsewhere] false,
  planeWrites 22 "smf" .pathSwitchRequest [.handoverWithoutUpfChange, .upfBuildsMarkers] [(.sessionIdOfUe, [73]), (.newAnTunnel, [77])] [(.sessionId, [73]), (.remoteTunnel, [77]), (.endMarkerMark, [1])] true,
  planeWrites 23 "smf" .pathSwitchRequest [.handoverWithoutUpfChange, .smfBuildsMarkers] [(.sessionIdOfUe, [73]), (.newAnTunnel, [77])] [(.sessionId, [73]), (.remoteTunnel, [77])] true,
  planeWrites 24 "smf" .pathSwitchRequest [.handoverWithN3UpfChange, .upfBuildsMarkers] [(.sessionIdOfUe, [73]), (.newCnTunnel, [77])] [(.sessionId, [73]), (.remoteTunnel, [77]), (.endMarkerMark, [1])] true,
  planeWrites 25 "smf" .pathSwitchRequest [.handoverWithN3UpfChange, .smfBuildsMarkers] [(.sessionIdOfUe, [73]), (.newCnTunnel, [77])] [(.sessionId, [73]), (.remoteTunnel, [77])] true,
  planeWrites 26 "upf" .newPath [.pathSwitchAsked] [(.givenTunnel, [77])] [(.remoteTunnel, [77])] true,
  planeWrites 27 "upf" .newPath [.endMarkersAsked] [(.givenTunnel, [77])] [(.remoteTunnel, [77])] true
]

def pathsSubject2 : Subject where
  title := "23.501: tunnels, end markers and buffering (2)"
  members := [⟨upfReportsBufferingEvents.watch⟩, ⟨upfReportsOnlyWhenAsked.watch⟩, ⟨smfMayTuneBuffering.watch⟩, ⟨smfBuffersItself.watch⟩, ⟨expiredPacketsStay.watch⟩, ⟨unstructuredFlowsAreNotDetected.watch⟩, ⟨rulesSayWhatToDetectAndDo.watch⟩, ⟨macAddressesAreLearnt.watch⟩, ⟨framesGoWhereTheMacIs.watch⟩, ⟨macAddressesAreForgotten.watch⟩, ⟨pathSwitchHasTheNewTunnel.watch⟩, ⟨newTunnelIsTheOneGiven.watch⟩]
  scenario := pathsCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathsCourse3 : List Event := [
  planeWrites 1 "upf" .endMarkerSet [.endMarkersAsked] [(.oldTunnels, [87, 1087])] [(.markedTunnels, [87, 1087])] true,
  planeSays 2 "smf" .buildsEndMarkers [.smfBuildsMarkers, .pathSwitchDone] true,
  planeSays 3 "upf" .forwardsMarkersToTheOldPath [.markersOfTheSmf, .oldN3Path] true,
  planeSays 4 "upf" .forwardsMarkersToTheOldPath [.markersOfTheSmf, .oldN9Path] true,
  planeSays 5 "smf" .releasesTunnelsAtIdle [.severalUpfs, .ueEntersIdle] false,
  planeSays 6 "upf" .buffersDownlink [.bufferingInUpfDecided, .upConnectionDeactivated, .n3UpfReleased, .connectedToTheReleased] true,
  planeSays 7 "upf" .buffersDownlink [.bufferingInUpfDecided, .upConnectionDeactivated, .n3UpfKept, .terminatesN3] true,
  planeSays 8 "upf" .passesToTheBufferingUpf [.mtTrafficAtAnchor, .otherUpfBuffers] true,
  planeSays 9 "smf" .establishesForwardingTunnel [.activatedByDownlinkData, .newN3Upf] true,
  planeSays 10 "smf" .transfersBufferedPackets [.activatedByDownlinkData, .newN3Upf, .holdsBufferedPackets] true,
  planeSays 11 "upf" .supportsBuffering [.servesSessions] true,
  planeSays 12 "smf" .supportsBuffering [] true,
  planeSays 13 "smf" .choosesSmfBuffering [.upConnectionDeactivated, .smfWithBuffering] true,
  planeSays 14 "smf" .choosesSmfBuffering [.smfWithoutBuffering] false,
  planeSays 15 "upf" .reportsLaterArrival [.bufferingStarted, .arrivalAlreadyReported] false,
  planeSays 16 "upf" .reportsLaterDiscard [.bufferingStarted, .discardAlreadyReported] false,
  planeSays 17 "smf" .tellsTheNewBufferingState [.upConnectionActivated, .upfWasBuffering] true,
  planeSays 18 "smf" .forwardsBufferedToTheRan [.upConnectionActivated, .holdsBufferedPackets] true,
  planeSays 19 "smf" .forwardsBufferedToTheRan [.upConnectionActivated, .smfBufferedArrives] true,
  planeSays 20 "upf" .forwardsN9Packet [.packetOfNoActiveSession] false,
  planeSays 21 "upf" .forwardsN9Packet [.packetMalformed] false
]

def pathsSubject3 : Subject where
  title := "23.501: tunnels, end markers and buffering (3)"
  members := [⟨eachOldTunnelGetsAMarker.watch⟩, ⟨smfSendsItsEndMarkers.watch⟩, ⟨smfMarkersReachTheOldPath.watch⟩, ⟨tunnelsOutliveIdle.watch⟩, ⟨oneUpfBuffers.watch⟩, ⟨bufferedPacketsMoveToTheNewUpf.watch⟩, ⟨upfSupportsBuffering.watch⟩, ⟨smfMayBuffer.watch⟩, ⟨smfBuffersOnlyIfItCan.watch⟩, ⟨onlyTheFirstPacketIsReported.watch⟩, ⟨bufferIsEmptiedAtActivation.watch⟩, ⟨ipupsForwardsOnlyValidPackets.watch⟩]
  scenario := pathsCourse3
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathsCourse4 : List Event := [
  planeSays 1 "upf" .supportsTunnelHandling [] true,
  planeSays 2 "upf" .supportsSmfForwarding [] true,
  planeSays 3 "upf" .supportsDnRequestContainer [] true,
  planeSays 4 "upf" .supportsLocalSteering [] true,
  planeSays 5 "upf" .supportsVnGroupForwarding [] true,
  planeSays 6 "upf" .supportsEasdfForwarding [] true
]

def pathsSubject4 : Subject where
  title := "23.501: tunnels, end markers and buffering (4)"
  members := [⟨upfForwardingFunctions.watch⟩]
  scenario := pathsCourse4
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
