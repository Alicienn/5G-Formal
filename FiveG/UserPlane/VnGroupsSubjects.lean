import FiveG.UserPlane.VnGroups

/-! The rules of `VnGroups.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def vnGroupsCourse1 : List Event := [
  planeSays 1 "smf" .mixesForwardingMethods [.vnGroup] true,
  planeSays 2 "smf" .connectsAcrossSmfSets [.acrossSmfSets] true,
  planeSays 3 "smf" .setsEthernetInfoOnInternalPdr [.groupOnOnePsaOrNoN19] true,
  planeSays 4 "smf" .marksInternalRulesWithGroup [.severalVnGroups] true,
  planeSays 5 "smf" .givesMemberUplinkRules [.vnMember] true,
  planeSays 6 "smf" .givesMemberDownlinkRules [.vnMember] true,
  planeSays 7 "smf" .givesN19IngressRules [.n19Forwarding] true,
  planeSays 8 "smf" .givesN19EgressRules [.n19Forwarding] true,
  planeSays 9 "smf" .givesN6IngressRules [.memberViaN6] true,
  planeSays 10 "smf" .givesN6EgressRules [.memberOrDeviceViaN6] true,
  planeSays 11 "smf" .updatesGroupRulesForMovedUe [.psaChangedSameAddress] true,
  planeSays 12 "smf" .sendsUnknownToN6 [.unknownDestinationRuleGiven] true,
  planeSays 13 "smf" .dropsUnknown [.unknownDestinationRuleGiven, .n6ForwardingNotApplied] true,
  planeSays 14 "smf" .givesUnknownDestinationRules [.vnGroup] true,
  planeSays 15 "upf" .spreadsBroadcastToLocalMembers [.replicationByPdrs, .broadcastFromN19OrN6] true,
  planeSays 16 "upf" .spreadsBroadcastFromUe [.replicationByPdrs, .broadcastFromUe] true,
  planeSays 17 "upf" .tagsBroadcastWithIngress [.replicationByPdrs, .broadcastFromN19OrN6] true,
  planeSays 18 "upf" .processesACopy [.broadcastPdrMatches, .skipNotMatched] true,
  planeSays 19 "upf" .returnsBroadcastToSource [.replicationByPdrs, .broadcastFromUe] false,
  planeSays 20 "upf" .processesACopy [.broadcastPdrMatches, .skipMatched] false,
  planeSays 21 "smf" .givesBroadcastRules [.replicationByPdrs] true,
  planeSays 22 "smf" .givesMemberBroadcastRules [.replicationByPdrs] true,
  planeSays 23 "smf" .givesN19BroadcastIngressRules [.replicationByPdrs, .n19Forwarding] true,
  planeSays 24 "smf" .givesN19BroadcastEgressRules [.replicationByPdrs, .n19Forwarding] true,
  planeSays 25 "smf" .givesN6BroadcastIngressRules [.replicationByPdrs] true,
  planeSays 26 "smf" .givesN6BroadcastEgressRules [.replicationByPdrs] true,
  planeSays 27 "smf" .installsMulticastRules [.multicastByPdrs] true,
  planeSays 28 "smf" .installsIgmpDetection [.multicastByPdrs] true,
  planeSays 29 "smf" .adjustsMulticastPdrs [.multicastByPdrs, .joinOrLeaveReported] true
]

def vnGroupsSubject1 : Subject where
  title := "23.501: 5G VN groups"
  members := [⟨groupForwardingMayBeMixed.watch⟩, ⟨groupsAreKeptApart.watch⟩, ⟨unicastRulesAreGiven.watch⟩, ⟨unknownDestinationsMayBeCaught.watch⟩, ⟨broadcastIsReplicated.watch⟩, ⟨broadcastDoesNotLoop.watch⟩, ⟨broadcastRulesAreGiven.watch⟩]
  scenario := vnGroupsCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
