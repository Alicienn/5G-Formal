import FiveG.UserPlane.PlaneEvents

/-! The rules of 23.501 5.8.2.13: forwarding of the traffic of 5G VN groups, unicast and broadcast or multicast by replication. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def groupForwardingMayBeMixed.table : List (Line PlaneDeed PlaneCase) := [(.mixesForwardingMethods, [.vnGroup], []), (.connectsAcrossSmfSets, [.acrossSmfSets], []), (.setsEthernetInfoOnInternalPdr, [.groupOnOnePsaOrNoN19], [])]
/-- The SMF may have the UPFs forward the traffic of a 5G VN group in different ways; some UPFs of an SMF set may be configured with N6 or N19 connectivity to serve groups across SMF sets; the SMF may rely on MAC learning in the UPF with the Ethernet PDU Session Information on the internal PDR when the group is on one PSA or on PSAs not linked by N19. -/
abbrev groupForwardingMayBeMixed : Rule (Conduct PlaneDeed PlaneCase [.mixesForwardingMethods, .connectsAcrossSmfSets, .setsEthernetInfoOnInternalPdr]) where
  sources := [⟨"23.501", "5.8.2.13.0"⟩]
  strength := .may
  actors := ["SMF", "operator"]
  applies x := x.called groupForwardingMayBeMixed.table = true
  demands x := x.done = true
  respected := ⟨.mixesForwardingMethods, [.vnGroup], true⟩
  broken := ⟨.mixesForwardingMethods, [.vnGroup], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupForwardingMayBeMixed.watch : Watch groupForwardingMayBeMixed where read := planeConducts [.mixesForwardingMethods, .connectsAcrossSmfSets, .setsEthernetInfoOnInternalPdr]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def groupRulesFollowTheirUes.table : List (Line PlaneDeed PlaneCase) := [(.updatesGroupRulesForMovedUe, [.psaChangedSameAddress], []), (.sendsUnknownToN6, [.unknownDestinationRuleGiven], [.n6ForwardingNotApplied]), (.dropsUnknown, [.unknownDestinationRuleGiven, .n6ForwardingNotApplied], [])]
/-- The SMF updates the group-level rules for a UE whose PSA changed and whose address stayed; when it gives rules for unknown destinations, their FAR goes to N6, or drops when its configuration says that N6 forwarding is not applied. -/
abbrev groupRulesFollowTheirUes : Rule (Conduct PlaneDeed PlaneCase [.updatesGroupRulesForMovedUe, .sendsUnknownToN6, .dropsUnknown]) where
  sources := [⟨"23.501", "5.8.2.13.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called groupRulesFollowTheirUes.table = true
  demands x := x.done = true
  respected := ⟨.updatesGroupRulesForMovedUe, [.psaChangedSameAddress], true⟩
  broken := ⟨.updatesGroupRulesForMovedUe, [.psaChangedSameAddress], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupRulesFollowTheirUes.watch : Watch groupRulesFollowTheirUes where read := planeConducts [.updatesGroupRulesForMovedUe, .sendsUnknownToN6, .dropsUnknown]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def unknownDestinationsMayBeCaught.table : List (Line PlaneDeed PlaneCase) := [(.givesUnknownDestinationRules, [.vnGroup], [])]
/-- The SMF may give the group-level session a PDR of lowest precedence that matches all on the internal interface. -/
abbrev unknownDestinationsMayBeCaught : Rule (Conduct PlaneDeed PlaneCase [.givesUnknownDestinationRules]) where
  sources := [⟨"23.501", "5.8.2.13.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called unknownDestinationsMayBeCaught.table = true
  demands x := x.done = true
  respected := ⟨.givesUnknownDestinationRules, [.vnGroup], true⟩
  broken := ⟨.givesUnknownDestinationRules, [.vnGroup], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownDestinationsMayBeCaught.watch : Watch unknownDestinationsMayBeCaught where read := planeConducts [.givesUnknownDestinationRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def broadcastIsReplicated.table : List (Line PlaneDeed PlaneCase) := [(.spreadsBroadcastToLocalMembers, [.replicationByPdrs, .broadcastFromN19OrN6], []), (.spreadsBroadcastFromUe, [.replicationByPdrs, .broadcastFromUe], []), (.tagsBroadcastWithIngress, [.replicationByPdrs, .broadcastFromN19OrN6], []), (.processesACopy, [.broadcastPdrMatches, .skipNotMatched], [.skipMatched])]
/-- With replication by PDRs, the UPF gives a broadcast from N19 or N6 to all the members connected to it, and one from a UE to the other local members, to the members on other UPFs over N19 or N6 and to the DN over N6, handing those from N19 or N6 to the internal interface with their indication. A matching broadcast PDR has a copy processed when the packet misses the skip information. -/
abbrev broadcastIsReplicated : Rule (Conduct PlaneDeed PlaneCase [.spreadsBroadcastToLocalMembers, .spreadsBroadcastFromUe, .tagsBroadcastWithIngress, .processesACopy]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩, ⟨"23.501", "5.8.5.3"⟩]
  strength := .must
  actors := ["UPF", "SMF"]
  applies x := x.called broadcastIsReplicated.table = true
  demands x := x.done = true
  respected := ⟨.spreadsBroadcastToLocalMembers, [.replicationByPdrs, .broadcastFromN19OrN6], true⟩
  broken := ⟨.spreadsBroadcastToLocalMembers, [.replicationByPdrs, .broadcastFromN19OrN6], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastIsReplicated.watch : Watch broadcastIsReplicated where read := planeConducts [.spreadsBroadcastToLocalMembers, .spreadsBroadcastFromUe, .tagsBroadcastWithIngress, .processesACopy]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def broadcastDoesNotLoop.table : List (Line PlaneDeed PlaneCase) := [(.returnsBroadcastToSource, [.replicationByPdrs, .broadcastFromUe], []), (.processesACopy, [.broadcastPdrMatches, .skipMatched], [.skipNotMatched])]
/-- The UPF does not return a broadcast to the UE that sent it, and does not copy nor process a packet that matches the skip information. -/
abbrev broadcastDoesNotLoop : Rule (Conduct PlaneDeed PlaneCase [.returnsBroadcastToSource, .processesACopy]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩, ⟨"23.501", "5.8.5.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called broadcastDoesNotLoop.table = true
  demands x := x.done = false
  respected := ⟨.returnsBroadcastToSource, [.replicationByPdrs, .broadcastFromUe], false⟩
  broken := ⟨.returnsBroadcastToSource, [.replicationByPdrs, .broadcastFromUe], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastDoesNotLoop.watch : Watch broadcastDoesNotLoop where read := planeConducts [.returnsBroadcastToSource, .processesACopy]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def multicastRulesAreGiven.table : List (Line PlaneDeed PlaneCase) := [(.installsMulticastRules, [.multicastByPdrs], []), (.installsIgmpDetection, [.multicastByPdrs], []), (.adjustsMulticastPdrs, [.multicastByPdrs, .joinOrLeaveReported], [])]
/-- For multicast with replication by PDRs, the SMF installs the PDRs for the multicast address, and only for the members of the group, adds the detection of IGMP or MLD with its URR, and changes the multicast PDRs on each join or leave reported. -/
abbrev multicastRulesAreGiven : Rule (Conduct PlaneDeed PlaneCase [.installsMulticastRules, .installsIgmpDetection, .adjustsMulticastPdrs]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called multicastRulesAreGiven.table = true
  demands x := x.done = true
  respected := ⟨.installsMulticastRules, [.multicastByPdrs], true⟩
  broken := ⟨.installsMulticastRules, [.multicastByPdrs], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRulesAreGiven.watch : Watch multicastRulesAreGiven where read := planeConducts [.installsMulticastRules, .installsIgmpDetection, .adjustsMulticastPdrs]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfCoordinatesTheGroup.table : List (Line PlaneDeed PlaneCase) := [(.coordinatesForwarding, [.vnGroup, .oneSmfServes], []), (.avoidsForwardingLoops, [.macsGivenInPdrs], []), (.reactsToTopology, [.macsGivenInPdrs, .topologyChanges], [])]
/-- A single SMF of the group coordinates its forwarding methods. An SMF that gives the MAC addresses reported in downlink PDRs sets the rules of the UPFs without forwarding loops, and reacts to changes of the topology. -/
abbrev smfCoordinatesTheGroup : Rule (Conduct PlaneDeed PlaneCase [.coordinatesForwarding, .avoidsForwardingLoops, .reactsToTopology]) where
  sources := [⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfCoordinatesTheGroup.table = true
  demands x := x.done = true
  respected := ⟨.coordinatesForwarding, [.vnGroup, .oneSmfServes], true⟩
  broken := ⟨.coordinatesForwarding, [.vnGroup, .oneSmfServes], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfCoordinatesTheGroup.watch : Watch smfCoordinatesTheGroup where read := planeConducts [.coordinatesForwarding, .avoidsForwardingLoops, .reactsToTopology]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def groupHasASessionOnEachUpf.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.groupSessions, [.severalPsas, .n19Forwarding], [], [.covers .upfs .involvedUpfs])]
/-- With members on different PSA UPFs and N19-based forwarding, the SMF creates a group-level N4 session with each UPF involved. -/
abbrev groupHasASessionOnEachUpf : Rule (Writing PlaneMessage PlaneItem PlaneCase [.groupSessions]) where
  sources := [⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called groupHasASessionOnEachUpf.table = true
  demands x := x.sent = true ∧ x.fits groupHasASessionOnEachUpf.table = true
  respected := ⟨.groupSessions, [.severalPsas, .n19Forwarding], [(.involvedUpfs, [179, 1179])], [(.upfs, [179, 1179])], true⟩
  broken := ⟨.groupSessions, [.severalPsas, .n19Forwarding], [(.involvedUpfs, [179, 1179])], [(.upfs, [179, 1180])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupHasASessionOnEachUpf.watch : Watch groupHasASessionOnEachUpf where read := planeWritings [.groupSessions]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def learningDoesNotGoOverN19.table : List (Line PlaneDeed PlaneCase) := [(.setsEthernetInfoOnInternalPdr, [.groupOverN19], [.groupOnOnePsaOrNoN19])]
/-- The SMF does not rely on MAC learning in the UPF, by the Ethernet PDU Session Information on the internal interface, for a group whose PSAs are linked by N19. -/
abbrev learningDoesNotGoOverN19 : Rule (Conduct PlaneDeed PlaneCase [.setsEthernetInfoOnInternalPdr]) where
  sources := [⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called learningDoesNotGoOverN19.table = true
  demands x := x.done = false
  respected := ⟨.setsEthernetInfoOnInternalPdr, [.groupOverN19], false⟩
  broken := ⟨.setsEthernetInfoOnInternalPdr, [.groupOverN19], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def learningDoesNotGoOverN19.watch : Watch learningDoesNotGoOverN19 where read := planeConducts [.setsEthernetInfoOnInternalPdr]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def groupsAreKeptApart.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.internalPdr, [.severalVnGroups, .internalInterfaceRules], [], [.copies .networkInstance .groupInstance]), (.internalFar, [.severalVnGroups, .internalInterfaceRules], [], [.copies .networkInstance .groupInstance])]
/-- With more than one 5G VN group in the PLMN, the FARs and PDRs of the internal interface have the Network Instance that represents their group. -/
abbrev groupsAreKeptApart : Rule (Writing PlaneMessage PlaneItem PlaneCase [.internalPdr, .internalFar]) where
  sources := [⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called groupsAreKeptApart.table = true ∧ x.sent = true
  demands x := x.fits groupsAreKeptApart.table = true
  respected := ⟨.internalPdr, [.severalVnGroups, .internalInterfaceRules], [(.groupInstance, [187])], [(.networkInstance, [187])], true⟩
  broken := ⟨.internalPdr, [.severalVnGroups, .internalInterfaceRules], [(.groupInstance, [187])], [(.networkInstance, [188])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupsAreKeptApart.watch : Watch groupsAreKeptApart where read := planeWritings [.internalPdr, .internalFar]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def unicastRulesAreGiven.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.memberUplinkPdr, [.vnMember], [], [.equals .sourceInterface [0], .copies .cnTunnelInfo .sessionFteid]), (.memberUplinkFar, [.vnMember], [], [.equals .destinationInterface [5]]), (.memberDownlinkPdr, [.vnMember], [], [.equals .sourceInterface [4], .copies .destinationAddress .memberAddresses]), (.memberDownlinkFar, [.vnMember], [], [.equals .destinationInterface [0], .copies .headerCreation .sessionPeerTunnel]), (.n19InPdr, [.n19Forwarding], [], [.equals .sourceInterface [1], .copies .cnTunnelInfo .n19Fteid]), (.n19InFar, [.n19Forwarding], [], [.equals .destinationInterface [5]]), (.n19OutPdr, [.n19Forwarding], [], [.equals .sourceInterface [4], .covers .destinationAddress .peerAddresses]), (.n19OutFar, [.n19Forwarding], [], [.equals .destinationInterface [1], .copies .headerCreation .n19PeerTunnel]), (.n6InPdr, [.memberViaN6], [], [.equals .sourceInterface [1], .copies .sourceAddress .memberAddresses]), (.n6InFar, [.memberViaN6], [], [.equals .destinationInterface [5]]), (.n6OutPdr, [.memberOrDeviceViaN6], [], [.equals .sourceInterface [4], .copies .destinationAddress .reachedAddresses]), (.n6OutFar, [.memberOrDeviceViaN6], [], [.equals .destinationInterface [1]])]
/-- For unicast in a 5G VN, the packets from a member, from an N19 tunnel and from a member through N6 are detected by their tunnel or source address and go to the internal interface; those on the internal interface are detected by their destination address and go to the tunnel of the member, to the N19 tunnel of the peer UPF, or to N6. -/
abbrev unicastRulesAreGiven : Rule (Writing PlaneMessage PlaneItem PlaneCase [.memberUplinkPdr, .memberUplinkFar, .memberDownlinkPdr, .memberDownlinkFar, .n19InPdr, .n19InFar, .n19OutPdr, .n19OutFar, .n6InPdr, .n6InFar, .n6OutPdr, .n6OutFar]) where
  sources := [⟨"23.501", "5.8.2.13.1"⟩, ⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called unicastRulesAreGiven.table = true
  demands x := x.sent = true ∧ x.fits unicastRulesAreGiven.table = true
  respected := ⟨.memberUplinkPdr, [.vnMember], [(.sessionFteid, [195])], [(.sourceInterface, [0]), (.cnTunnelInfo, [195])], true⟩
  broken := ⟨.memberUplinkPdr, [.vnMember], [(.sessionFteid, [195])], [(.sourceInterface, [1]), (.cnTunnelInfo, [195])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unicastRulesAreGiven.watch : Watch unicastRulesAreGiven where read := planeWritings [.memberUplinkPdr, .memberUplinkFar, .memberDownlinkPdr, .memberDownlinkFar, .n19InPdr, .n19InFar, .n19OutPdr, .n19OutFar, .n6InPdr, .n6InFar, .n6OutPdr, .n6OutFar]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def unknownDestinationsComeLast.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.unknownPdr, [.unknownDestinationRuleGiven], [], [.equals .sourceInterface [4], .has .matchAllMark, .has .precedence])]
/-- The PDR has a Precedence value above those of all the others, and so the lowest precedence. -/
def Writing.comesLast {kinds : List PlaneMessage} (x : Writing PlaneMessage PlaneItem PlaneCase kinds) : Bool :=
  ((x.holds.lookup .precedence).getD []).all fun p => ((x.given.lookup .otherPrecedences).getD []).all (· < p)
/-- The PDR for unknown destinations is on the internal interface, matches everything and has the lowest precedence, that is, a Precedence value greater than that of any other PDR: a lower value would have it matched before the others, and it would take their traffic. -/
abbrev unknownDestinationsComeLast : Rule (Writing PlaneMessage PlaneItem PlaneCase [.unknownPdr]) where
  sources := [⟨"23.501", "5.8.2.13.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called unknownDestinationsComeLast.table = true ∧ x.sent = true
  demands x := x.fits unknownDestinationsComeLast.table = true ∧ x.comesLast = true
  respected := ⟨.unknownPdr, [.unknownDestinationRuleGiven], [(.otherPrecedences, [100, 223])], [(.sourceInterface, [4]), (.precedence, [1223]), (.matchAllMark, [1])], true⟩
  broken := ⟨.unknownPdr, [.unknownDestinationRuleGiven], [(.otherPrecedences, [100, 223])], [(.sourceInterface, [4]), (.precedence, [1]), (.matchAllMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownDestinationsComeLast.watch : Watch unknownDestinationsComeLast where read := planeWritings [.unknownPdr]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def addressStaysWithTheUe.table : List (Line PlaneDeed PlaneCase) := [(.keepsUeAddress, [.psaChanged, .noN6Forwarding], []), (.configuresTargetAnchor, [.psaChanged], [])]
/-- When the PSA UPF of a UE of the group changes, its address stays if N6-based forwarding is not used, and the SMF gives its N4 session on the target PSA UPF the rules for the traffic to it. -/
abbrev addressStaysWithTheUe : Rule (Conduct PlaneDeed PlaneCase [.keepsUeAddress, .configuresTargetAnchor]) where
  sources := [⟨"23.501", "5.8.2.13.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called addressStaysWithTheUe.table = true
  demands x := x.done = true
  respected := ⟨.keepsUeAddress, [.psaChanged, .noN6Forwarding], true⟩
  broken := ⟨.keepsUeAddress, [.psaChanged, .noN6Forwarding], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressStaysWithTheUe.watch : Watch addressStaysWithTheUe where read := planeConducts [.keepsUeAddress, .configuresTargetAnchor]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def n19RulesFollowTheUe.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.deletedPdrs, [.psaChanged, .n19Forwarding], [], [.covers .upfs .involvedButSource]), (.movedPdrs, [.psaChanged, .n19Forwarding], [], [.covers .upfs .involvedButTarget, .copies .headerCreation .targetN19Tunnel])]
/-- With N19-based forwarding, the SMF deletes the PDR for the traffic towards this UE from the group-level sessions of all UPFs involved but the source PSA UPF, and then adds or updates it, with the N19 tunnel of the target PSA UPF, in those of all but the target one. -/
abbrev n19RulesFollowTheUe : Rule (Writing PlaneMessage PlaneItem PlaneCase [.deletedPdrs, .movedPdrs]) where
  sources := [⟨"23.501", "5.8.2.13.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called n19RulesFollowTheUe.table = true
  demands x := x.sent = true ∧ x.fits n19RulesFollowTheUe.table = true
  respected := ⟨.deletedPdrs, [.psaChanged, .n19Forwarding], [(.involvedButSource, [179, 1179])], [(.upfs, [179, 1179])], true⟩
  broken := ⟨.deletedPdrs, [.psaChanged, .n19Forwarding], [(.involvedButSource, [179, 1179])], [(.upfs, [179, 1180])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n19RulesFollowTheUe.watch : Watch n19RulesFollowTheUe where read := planeWritings [.deletedPdrs, .movedPdrs]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oldRuleGoesFirst.table : List (Line PlaneDeed PlaneCase) := [(.addsNewPdrBeforeDeletion, [.psaChanged, .n19Forwarding, .oldPdrStillThere], [])]
/-- In the group-level session of a UPF the new PDR for this UE does not come before the old one is deleted. -/
abbrev oldRuleGoesFirst : Rule (Conduct PlaneDeed PlaneCase [.addsNewPdrBeforeDeletion]) where
  sources := [⟨"23.501", "5.8.2.13.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called oldRuleGoesFirst.table = true
  demands x := x.done = false
  respected := ⟨.addsNewPdrBeforeDeletion, [.psaChanged, .n19Forwarding, .oldPdrStillThere], false⟩
  broken := ⟨.addsNewPdrBeforeDeletion, [.psaChanged, .n19Forwarding, .oldPdrStillThere], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldRuleGoesFirst.watch : Watch oldRuleGoesFirst where read := planeConducts [.addsNewPdrBeforeDeletion]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfReplicationMayBeUsed.table : List (Line PlaneDeed PlaneCase) := [(.instructsUpfReplication, [.vnGroup], []), (.receivesAnyMulticast, [.vnMember], []), (.sendsPimToSession, [.ipMulticastManaged, .sourceSpecific], [])]
/-- The SMF may have the UPF replicate traffic of the group by its internal functions. The members may receive any multicast traffic of the DNN and S-NSSAI of the group. For Source Specific Multicast the UPF may send PIM signalling towards the PDU session with the source address. -/
abbrev upfReplicationMayBeUsed : Rule (Conduct PlaneDeed PlaneCase [.instructsUpfReplication, .receivesAnyMulticast, .sendsPimToSession]) where
  sources := [⟨"23.501", "5.8.2.13.3.1"⟩]
  strength := .may
  actors := ["SMF", "UPF", "UE"]
  applies x := x.called upfReplicationMayBeUsed.table = true
  demands x := x.done = true
  respected := ⟨.instructsUpfReplication, [.vnGroup], true⟩
  broken := ⟨.instructsUpfReplication, [.vnGroup], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfReplicationMayBeUsed.watch : Watch upfReplicationMayBeUsed where read := planeConducts [.instructsUpfReplication, .receivesAnyMulticast, .sendsPimToSession]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def multicastReachesItsSubscribers.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.replicatedMulticast, [.ipMulticastManaged, .multicastArrives], [], [.covers .copiesTo .subscribedTo])]
/-- The UPF that manages the IP multicast traffic sends a copy of what comes from a PDU session or N6 to all the other PDU sessions and the N6 interface that subscribed to the group. -/
abbrev multicastReachesItsSubscribers : Rule (Writing PlaneMessage PlaneItem PlaneCase [.replicatedMulticast]) where
  sources := [⟨"23.501", "5.8.2.13.3.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called multicastReachesItsSubscribers.table = true
  demands x := x.sent = true ∧ x.fits multicastReachesItsSubscribers.table = true
  respected := ⟨.replicatedMulticast, [.ipMulticastManaged, .multicastArrives], [(.subscribedTo, [229, 1229])], [(.copiesTo, [229, 1229])], true⟩
  broken := ⟨.replicatedMulticast, [.ipMulticastManaged, .multicastArrives], [(.subscribedTo, [229, 1229])], [(.copiesTo, [229, 1230])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastReachesItsSubscribers.watch : Watch multicastReachesItsSubscribers where read := planeWritings [.replicatedMulticast]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pimNeedsASource.table : List (Line PlaneDeed PlaneCase) := [(.sendsPimToSomeSession, [.ipMulticastManaged, .notSourceSpecific], [])]
/-- Without Source Specific Multicast, no PIM signalling goes towards a PDU session. -/
abbrev pimNeedsASource : Rule (Conduct PlaneDeed PlaneCase [.sendsPimToSomeSession]) where
  sources := [⟨"23.501", "5.8.2.13.3.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called pimNeedsASource.table = true
  demands x := x.done = false
  respected := ⟨.sendsPimToSomeSession, [.ipMulticastManaged, .notSourceSpecific], false⟩
  broken := ⟨.sendsPimToSomeSession, [.ipMulticastManaged, .notSourceSpecific], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pimNeedsASource.watch : Watch pimNeedsASource where read := planeConducts [.sendsPimToSomeSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def replicationNeedsAFullMesh.table : List (Line PlaneDeed PlaneCase) := [(.meshesTheUpfs, [.replicationByPdrs, .n19Used], [])]
/-- With replication by PDRs over N19, the N19 tunnels between the UPFs of each SMF set of the group form a full mesh. -/
abbrev replicationNeedsAFullMesh : Rule (Conduct PlaneDeed PlaneCase [.meshesTheUpfs]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called replicationNeedsAFullMesh.table = true
  demands x := x.done = true
  respected := ⟨.meshesTheUpfs, [.replicationByPdrs, .n19Used], true⟩
  broken := ⟨.meshesTheUpfs, [.replicationByPdrs, .n19Used], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replicationNeedsAFullMesh.watch : Watch replicationNeedsAFullMesh where read := planeConducts [.meshesTheUpfs]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def replicationHasItsLimits.table : List (Line PlaneDeed PlaneCase) := [(.forwardsUnknownSource, [.replicationByPdrs, .sourceUnknown], []), (.usesSecondN6, [.replicationByPdrs], [])]
/-- With replication by PDRs, the UPF forwards no broadcast or multicast packet whose source address is unknown, and has one N6 interface instance towards the data network at most. -/
abbrev replicationHasItsLimits : Rule (Conduct PlaneDeed PlaneCase [.forwardsUnknownSource, .usesSecondN6]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called replicationHasItsLimits.table = true
  demands x := x.done = false
  respected := ⟨.forwardsUnknownSource, [.replicationByPdrs, .sourceUnknown], false⟩
  broken := ⟨.forwardsUnknownSource, [.replicationByPdrs, .sourceUnknown], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replicationHasItsLimits.watch : Watch replicationHasItsLimits where read := planeConducts [.forwardsUnknownSource, .usesSecondN6]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def broadcastRulesAreGiven.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.memberBroadcastPdr, [.replicationByPdrs, .vnMember], [], [.equals .sourceInterface [4], .copies .destinationAddress .broadcastAddress, .copies .skipInformation .memberAddresses, .has .carryOnMark]), (.memberBroadcastFar, [.replicationByPdrs, .vnMember], [], [.equals .destinationInterface [0], .copies .headerCreation .sessionPeerTunnel]), (.n19BroadcastInPdr, [.replicationByPdrs, .n19Forwarding], [], [.equals .sourceInterface [1], .copies .destinationAddress .broadcastAddress, .copies .cnTunnelInfo .n19Fteid]), (.n19BroadcastInFar, [.replicationByPdrs, .n19Forwarding], [], [.equals .destinationInterface [5], .copies .headerIndication .n19Indication]), (.n19BroadcastOutPdr, [.replicationByPdrs, .n19Forwarding], [], [.equals .sourceInterface [4], .copies .destinationAddress .broadcastAddress, .copies .skipInformation .n19Indication, .has .carryOnMark]), (.n19BroadcastOutFar, [.replicationByPdrs, .n19Forwarding], [], [.equals .destinationInterface [1], .copies .headerCreation .n19PeerTunnel, .has .duplicationMark]), (.n6BroadcastInPdr, [.replicationByPdrs, .n6ForwardingApplied], [], [.equals .sourceInterface [1], .copies .destinationAddress .broadcastAddress]), (.n6BroadcastInFar, [.replicationByPdrs, .n6ForwardingApplied], [], [.equals .destinationInterface [5], .copies .headerIndication .n6Indication]), (.n6BroadcastOutPdr, [.replicationByPdrs, .n6ForwardingApplied], [], [.equals .sourceInterface [4], .copies .destinationAddress .broadcastAddress, .copies .skipInformation .n6Indication]), (.n6BroadcastOutFar, [.replicationByPdrs, .n6ForwardingApplied], [], [.equals .destinationInterface [1]])]
/-- With replication by PDRs, the broadcast packets on the internal interface are detected for each member, for the other UPFs and for N6, with the addresses of the member, the N19 indication or the N6 indication to skip; the first two carry on the matching. Those from N19 and N6 go to the internal interface with their indication. For the other UPFs, the FAR duplicates. -/
abbrev broadcastRulesAreGiven : Rule (Writing PlaneMessage PlaneItem PlaneCase [.memberBroadcastPdr, .memberBroadcastFar, .n19BroadcastInPdr, .n19BroadcastInFar, .n19BroadcastOutPdr, .n19BroadcastOutFar, .n6BroadcastInPdr, .n6BroadcastInFar, .n6BroadcastOutPdr, .n6BroadcastOutFar]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called broadcastRulesAreGiven.table = true
  demands x := x.sent = true ∧ x.fits broadcastRulesAreGiven.table = true
  respected := ⟨.memberBroadcastPdr, [.replicationByPdrs, .vnMember], [(.broadcastAddress, [209]), (.memberAddresses, [233])], [(.sourceInterface, [4]), (.destinationAddress, [209]), (.skipInformation, [233]), (.carryOnMark, [1])], true⟩
  broken := ⟨.memberBroadcastPdr, [.replicationByPdrs, .vnMember], [(.broadcastAddress, [209]), (.memberAddresses, [233])], [(.sourceInterface, [5]), (.destinationAddress, [209]), (.skipInformation, [233]), (.carryOnMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastRulesAreGiven.watch : Watch broadcastRulesAreGiven where read := planeWritings [.memberBroadcastPdr, .memberBroadcastFar, .n19BroadcastInPdr, .n19BroadcastInFar, .n19BroadcastOutPdr, .n19BroadcastOutFar, .n6BroadcastInPdr, .n6BroadcastInFar, .n6BroadcastOutPdr, .n6BroadcastOutFar]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def multicastRulesHaveTheirAddress.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.multicastPdr, [.multicastByPdrs], [], [.copies .destinationAddress .multicastAddress]), (.multicastSignallingUrr, [.multicastByPdrs], [], [.has .multicastTriggerMark])]
/-- For multicast, the PDRs have the multicast address in the place of the broadcast one, and the URR for the IGMP or MLD signalling has the reporting trigger for it. -/
abbrev multicastRulesHaveTheirAddress : Rule (Writing PlaneMessage PlaneItem PlaneCase [.multicastPdr, .multicastSignallingUrr]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called multicastRulesHaveTheirAddress.table = true
  demands x := x.sent = true ∧ x.fits multicastRulesHaveTheirAddress.table = true
  respected := ⟨.multicastPdr, [.multicastByPdrs], [(.multicastAddress, [209])], [(.destinationAddress, [209])], true⟩
  broken := ⟨.multicastPdr, [.multicastByPdrs], [(.multicastAddress, [209])], [(.destinationAddress, [210])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRulesHaveTheirAddress.watch : Watch multicastRulesHaveTheirAddress where read := planeWritings [.multicastPdr, .multicastSignallingUrr]

end FiveG.UserPlane
