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
def groupsAreKeptApart.table : List (Line PlaneDeed PlaneCase) := [(.marksInternalRulesWithGroup, [.severalVnGroups], [])]
/-- With more than one 5G VN group in the PLMN, the internal FARs and PDRs carry the Network Instance of their group. -/
abbrev groupsAreKeptApart : Rule (Conduct PlaneDeed PlaneCase [.marksInternalRulesWithGroup]) where
  sources := [⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called groupsAreKeptApart.table = true
  demands x := x.done = true
  respected := ⟨.marksInternalRulesWithGroup, [.severalVnGroups], true⟩
  broken := ⟨.marksInternalRulesWithGroup, [.severalVnGroups], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupsAreKeptApart.watch : Watch groupsAreKeptApart where read := planeConducts [.marksInternalRulesWithGroup]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def unicastRulesAreGiven.table : List (Line PlaneDeed PlaneCase) := [(.givesMemberUplinkRules, [.vnMember], []), (.givesMemberDownlinkRules, [.vnMember], []), (.givesN19IngressRules, [.n19Forwarding], []), (.givesN19EgressRules, [.n19Forwarding], []), (.givesN6IngressRules, [.memberViaN6], []), (.givesN6EgressRules, [.memberOrDeviceViaN6], []), (.updatesGroupRulesForMovedUe, [.psaChangedSameAddress], []), (.sendsUnknownToN6, [.unknownDestinationRuleGiven], [.n6ForwardingNotApplied]), (.dropsUnknown, [.unknownDestinationRuleGiven, .n6ForwardingNotApplied], [])]
/-- For unicast in a 5G VN, the SMF gives each member's session its uplink and downlink rules; with N19 forwarding, the group-level session gets rules for each N19 tunnel in and out; it gets rules for members connected through N6 and for members or devices reached through N6; the SMF updates the group-level rules for a UE whose PSA changed and whose address stayed; when it gives rules for unknown destinations, their FAR goes to N6, or drops when its configuration says that N6 forwarding is not applied. -/
abbrev unicastRulesAreGiven : Rule (Conduct PlaneDeed PlaneCase [.givesMemberUplinkRules, .givesMemberDownlinkRules, .givesN19IngressRules, .givesN19EgressRules, .givesN6IngressRules, .givesN6EgressRules, .updatesGroupRulesForMovedUe, .sendsUnknownToN6, .dropsUnknown]) where
  sources := [⟨"23.501", "5.8.2.13.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called unicastRulesAreGiven.table = true
  demands x := x.done = true
  respected := ⟨.givesMemberUplinkRules, [.vnMember], true⟩
  broken := ⟨.givesMemberUplinkRules, [.vnMember], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unicastRulesAreGiven.watch : Watch unicastRulesAreGiven where read := planeConducts [.givesMemberUplinkRules, .givesMemberDownlinkRules, .givesN19IngressRules, .givesN19EgressRules, .givesN6IngressRules, .givesN6EgressRules, .updatesGroupRulesForMovedUe, .sendsUnknownToN6, .dropsUnknown]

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
def broadcastRulesAreGiven.table : List (Line PlaneDeed PlaneCase) := [(.givesBroadcastRules, [.replicationByPdrs], []), (.givesMemberBroadcastRules, [.replicationByPdrs], []), (.givesN19BroadcastIngressRules, [.replicationByPdrs, .n19Forwarding], []), (.givesN19BroadcastEgressRules, [.replicationByPdrs, .n19Forwarding], []), (.givesN6BroadcastIngressRules, [.replicationByPdrs], []), (.givesN6BroadcastEgressRules, [.replicationByPdrs], []), (.installsMulticastRules, [.multicastByPdrs], []), (.installsIgmpDetection, [.multicastByPdrs], []), (.adjustsMulticastPdrs, [.multicastByPdrs, .joinOrLeaveReported], [])]
/-- With replication by PDRs, the SMF gives the broadcast PDRs of the internal interface, the broadcast rules of each member, of each N19 tunnel in and out, and of N6 in and out. For multicast it installs them for the multicast address and only for the members of the group, adds the detection of IGMP or MLD with its URR, and changes the multicast PDRs on each join or leave reported. -/
abbrev broadcastRulesAreGiven : Rule (Conduct PlaneDeed PlaneCase [.givesBroadcastRules, .givesMemberBroadcastRules, .givesN19BroadcastIngressRules, .givesN19BroadcastEgressRules, .givesN6BroadcastIngressRules, .givesN6BroadcastEgressRules, .installsMulticastRules, .installsIgmpDetection, .adjustsMulticastPdrs]) where
  sources := [⟨"23.501", "5.8.2.13.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called broadcastRulesAreGiven.table = true
  demands x := x.done = true
  respected := ⟨.givesBroadcastRules, [.replicationByPdrs], true⟩
  broken := ⟨.givesBroadcastRules, [.replicationByPdrs], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastRulesAreGiven.watch : Watch broadcastRulesAreGiven where read := planeConducts [.givesBroadcastRules, .givesMemberBroadcastRules, .givesN19BroadcastIngressRules, .givesN19BroadcastEgressRules, .givesN6BroadcastIngressRules, .givesN6BroadcastEgressRules, .installsMulticastRules, .installsIgmpDetection, .adjustsMulticastPdrs]

end FiveG.UserPlane
