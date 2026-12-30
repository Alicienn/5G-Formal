import FiveG.UserPlane.VnGroups

/-! The rules of `VnGroups.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def vnGroupsCourse1 : List Event := [
  planeSays 1 "smf" .mixesForwardingMethods [.vnGroup] true,
  planeSays 2 "smf" .connectsAcrossSmfSets [.acrossSmfSets] true,
  planeSays 3 "smf" .setsEthernetInfoOnInternalPdr [.groupOnOnePsaOrNoN19] true,
  planeSays 4 "smf" .updatesGroupRulesForMovedUe [.psaChangedSameAddress] true,
  planeSays 5 "smf" .sendsUnknownToN6 [.unknownDestinationRuleGiven] true,
  planeSays 6 "smf" .dropsUnknown [.unknownDestinationRuleGiven, .n6ForwardingNotApplied] true,
  planeSays 7 "smf" .givesUnknownDestinationRules [.vnGroup] true,
  planeSays 8 "upf" .spreadsBroadcastToLocalMembers [.replicationByPdrs, .broadcastFromN19OrN6] true,
  planeSays 9 "upf" .spreadsBroadcastFromUe [.replicationByPdrs, .broadcastFromUe] true,
  planeSays 10 "upf" .tagsBroadcastWithIngress [.replicationByPdrs, .broadcastFromN19OrN6] true,
  planeSays 11 "upf" .processesACopy [.broadcastPdrMatches, .skipNotMatched] true,
  planeSays 12 "upf" .returnsBroadcastToSource [.replicationByPdrs, .broadcastFromUe] false,
  planeSays 13 "upf" .processesACopy [.broadcastPdrMatches, .skipMatched] false,
  planeSays 14 "smf" .installsMulticastRules [.multicastByPdrs] true,
  planeSays 15 "smf" .installsIgmpDetection [.multicastByPdrs] true,
  planeSays 16 "smf" .adjustsMulticastPdrs [.multicastByPdrs, .joinOrLeaveReported] true,
  planeSays 17 "smf" .coordinatesForwarding [.vnGroup, .oneSmfServes] true,
  planeSays 18 "smf" .avoidsForwardingLoops [.macsGivenInPdrs] true,
  planeSays 19 "smf" .reactsToTopology [.macsGivenInPdrs, .topologyChanges] true,
  planeWrites 20 "smf" .groupSessions [.severalPsas, .n19Forwarding] [(.involvedUpfs, [179, 1179])] [(.upfs, [179, 1179])] true,
  planeSays 21 "smf" .setsEthernetInfoOnInternalPdr [.groupOverN19] false,
  planeWrites 22 "smf" .internalPdr [.severalVnGroups, .internalInterfaceRules] [(.groupInstance, [187])] [(.networkInstance, [187])] true,
  planeWrites 23 "smf" .internalFar [.severalVnGroups, .internalInterfaceRules] [(.groupInstance, [187])] [(.networkInstance, [187])] true,
  planeWrites 24 "smf" .memberUplinkPdr [.vnMember] [(.sessionFteid, [195])] [(.sourceInterface, [0]), (.cnTunnelInfo, [195])] true,
  planeWrites 25 "smf" .memberUplinkFar [.vnMember] [] [(.destinationInterface, [5])] true,
  planeWrites 26 "smf" .memberDownlinkPdr [.vnMember] [(.memberAddresses, [209])] [(.sourceInterface, [4]), (.destinationAddress, [209])] true,
  planeWrites 27 "smf" .memberDownlinkFar [.vnMember] [(.sessionPeerTunnel, [201])] [(.destinationInterface, [0]), (.headerCreation, [201])] true,
  planeWrites 28 "smf" .n19InPdr [.n19Forwarding] [(.n19Fteid, [195])] [(.sourceInterface, [1]), (.cnTunnelInfo, [195])] true,
  planeWrites 29 "smf" .n19InFar [.n19Forwarding] [] [(.destinationInterface, [5])] true,
  planeWrites 30 "smf" .n19OutPdr [.n19Forwarding] [(.peerAddresses, [209, 1209])] [(.sourceInterface, [4]), (.destinationAddress, [209, 1209])] true,
  planeWrites 31 "smf" .n19OutFar [.n19Forwarding] [(.n19PeerTunnel, [201])] [(.destinationInterface, [1]), (.headerCreation, [201])] true,
  planeWrites 32 "smf" .n6InPdr [.memberViaN6] [(.memberAddresses, [211])] [(.sourceInterface, [1]), (.sourceAddress, [211])] true,
  planeWrites 33 "smf" .n6InFar [.memberViaN6] [] [(.destinationInterface, [5])] true,
  planeWrites 34 "smf" .n6OutPdr [.memberOrDeviceViaN6] [(.reachedAddresses, [209])] [(.sourceInterface, [4]), (.destinationAddress, [209])] true,
  planeWrites 35 "smf" .n6OutFar [.memberOrDeviceViaN6] [] [(.destinationInterface, [1])] true,
  planeWrites 36 "smf" .unknownPdr [.unknownDestinationRuleGiven] [(.otherPrecedences, [223])] [(.sourceInterface, [4]), (.precedence, [1223]), (.matchAllMark, [1])] true
]

def vnGroupsSubject1 : Subject where
  title := "23.501: 5G VN groups"
  members := [⟨groupForwardingMayBeMixed.watch⟩, ⟨groupRulesFollowTheirUes.watch⟩, ⟨unknownDestinationsMayBeCaught.watch⟩, ⟨broadcastIsReplicated.watch⟩, ⟨broadcastDoesNotLoop.watch⟩, ⟨multicastRulesAreGiven.watch⟩, ⟨smfCoordinatesTheGroup.watch⟩, ⟨groupHasASessionOnEachUpf.watch⟩, ⟨learningDoesNotGoOverN19.watch⟩, ⟨groupsAreKeptApart.watch⟩, ⟨unicastRulesAreGiven.watch⟩, ⟨unknownDestinationsComeLast.watch⟩]
  scenario := vnGroupsCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def vnGroupsCourse2 : List Event := [
  planeSays 1 "smf" .keepsUeAddress [.psaChanged, .noN6Forwarding] true,
  planeSays 2 "smf" .configuresTargetAnchor [.psaChanged] true,
  planeWrites 3 "smf" .deletedPdrs [.psaChanged, .n19Forwarding] [(.involvedButSource, [179, 1179])] [(.upfs, [179, 1179])] true,
  planeWrites 4 "smf" .movedPdrs [.psaChanged, .n19Forwarding] [(.involvedButTarget, [179, 1179]), (.targetN19Tunnel, [201])] [(.upfs, [179, 1179]), (.headerCreation, [201])] true,
  planeSays 5 "smf" .addsNewPdrBeforeDeletion [.psaChanged, .n19Forwarding, .oldPdrStillThere] false,
  planeSays 6 "smf" .instructsUpfReplication [.vnGroup] true,
  planeSays 7 "smf" .receivesAnyMulticast [.vnMember] true,
  planeSays 8 "smf" .sendsPimToSession [.ipMulticastManaged, .sourceSpecific] true,
  planeWrites 9 "upf" .replicatedMulticast [.ipMulticastManaged, .multicastArrives] [(.subscribedTo, [229, 1229])] [(.copiesTo, [229, 1229])] true,
  planeSays 10 "upf" .sendsPimToSomeSession [.ipMulticastManaged, .notSourceSpecific] false,
  planeSays 11 "smf" .meshesTheUpfs [.replicationByPdrs, .n19Used] true,
  planeSays 12 "upf" .forwardsUnknownSource [.replicationByPdrs, .sourceUnknown] false,
  planeSays 13 "upf" .usesSecondN6 [.replicationByPdrs] false,
  planeWrites 14 "smf" .memberBroadcastPdr [.replicationByPdrs, .vnMember] [(.broadcastAddress, [209]), (.memberAddresses, [233])] [(.sourceInterface, [4]), (.destinationAddress, [209]), (.skipInformation, [233]), (.carryOnMark, [1])] true,
  planeWrites 15 "smf" .memberBroadcastFar [.replicationByPdrs, .vnMember] [(.sessionPeerTunnel, [201])] [(.destinationInterface, [0]), (.headerCreation, [201])] true,
  planeWrites 16 "smf" .n19BroadcastInPdr [.replicationByPdrs, .n19Forwarding] [(.broadcastAddress, [209]), (.n19Fteid, [195])] [(.sourceInterface, [1]), (.destinationAddress, [209]), (.cnTunnelInfo, [195])] true,
  planeWrites 17 "smf" .n19BroadcastInFar [.replicationByPdrs, .n19Forwarding] [(.n19Indication, [241])] [(.destinationInterface, [5]), (.headerIndication, [241])] true,
  planeWrites 18 "smf" .n19BroadcastOutPdr [.replicationByPdrs, .n19Forwarding] [(.broadcastAddress, [209]), (.n19Indication, [233])] [(.sourceInterface, [4]), (.destinationAddress, [209]), (.skipInformation, [233]), (.carryOnMark, [1])] true,
  planeWrites 19 "smf" .n19BroadcastOutFar [.replicationByPdrs, .n19Forwarding] [(.n19PeerTunnel, [201])] [(.destinationInterface, [1]), (.headerCreation, [201]), (.duplicationMark, [1])] true,
  planeWrites 20 "smf" .n6BroadcastInPdr [.replicationByPdrs, .n6ForwardingApplied] [(.broadcastAddress, [209])] [(.sourceInterface, [1]), (.destinationAddress, [209])] true,
  planeWrites 21 "smf" .n6BroadcastInFar [.replicationByPdrs, .n6ForwardingApplied] [(.n6Indication, [241])] [(.destinationInterface, [5]), (.headerIndication, [241])] true,
  planeWrites 22 "smf" .n6BroadcastOutPdr [.replicationByPdrs, .n6ForwardingApplied] [(.broadcastAddress, [209]), (.n6Indication, [233])] [(.sourceInterface, [4]), (.destinationAddress, [209]), (.skipInformation, [233])] true,
  planeWrites 23 "smf" .n6BroadcastOutFar [.replicationByPdrs, .n6ForwardingApplied] [] [(.destinationInterface, [1])] true,
  planeWrites 24 "smf" .multicastPdr [.multicastByPdrs] [(.multicastAddress, [209])] [(.destinationAddress, [209])] true,
  planeWrites 25 "smf" .multicastSignallingUrr [.multicastByPdrs] [] [(.multicastTriggerMark, [1])] true
]

def vnGroupsSubject2 : Subject where
  title := "23.501: 5G VN groups (2)"
  members := [⟨addressStaysWithTheUe.watch⟩, ⟨n19RulesFollowTheUe.watch⟩, ⟨oldRuleGoesFirst.watch⟩, ⟨upfReplicationMayBeUsed.watch⟩, ⟨multicastReachesItsSubscribers.watch⟩, ⟨pimNeedsASource.watch⟩, ⟨replicationNeedsAFullMesh.watch⟩, ⟨replicationHasItsLimits.watch⟩, ⟨broadcastRulesAreGiven.watch⟩, ⟨multicastRulesHaveTheirAddress.watch⟩]
  scenario := vnGroupsCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
