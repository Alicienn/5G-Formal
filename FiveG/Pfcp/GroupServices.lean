import FiveG.Pfcp.ServiceReading

/-! 5G VN group communication and IPTV (5.23, 5.25). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5G VN groups and IPTV -/

/-- Traffic within a 5G VN group is forwarded in two steps. The packets from a member go to the internal interface of the UPF: Destination Interface "5G VN Internal". A PDR with the Source Interface "5G VN Internal" detects them there and forwards them to the member they are for. With more than one group, or more than one PIN, both rules have the Network Instance of the group. -/
abbrev groupTrafficTakesTwoSteps : Rule (AimSeen [.groupMember]) where
  sources := [⟨"29.244", "5.23.1"⟩, ⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids.length = 2 ∧ ((x.pdr 0).bind fun p => (farsOf x.after p).head?).any (fun f => destinationOf f == some 5 && (x.value.isEmpty || (forwardingOf f).first 22 == some x.value)) = true ∧ (x.pdr 1).any (fun p => sideOf p == some 4 && (x.value.isEmpty || (detection x.after p).first 22 == some x.value) && !(farsOf x.after p).isEmpty) = true
  respected := { aim := .groupMember, ids := [1, 2], value := [103], message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 1, 97]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [4] ++ ie 22 [103]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [5] ++ ie 22 [103])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  broken := { aim := .groupMember, ids := [1, 2], value := [103], message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 1, 97]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [4]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [5])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupTrafficTakesTwoSteps.watch : Watch groupTrafficTakesTwoSteps where read := observe (aimsSeen [.groupMember])

/-- The request creates or updates a PDR or a FAR for the interface "5G VN Internal". -/
def usesTheInternalInterface (l : Elements) : Bool := (rulesBy (·.create) l ++ rulesBy (·.update) l).any fun r => r.kind == 1 && sideOf r == some 4 || r.kind == 3 && (destinationOf r == some 5 || ((r.elements.inside 11).first 42).map lowBits == some 5)
/-- The SMF has a UPF forward traffic over the interface "5G VN Internal" only if the UPF announced GCOM. -/
abbrev groupForwardingNeedsTheFeature : Rule (Asked 5231) where
  sources := [⟨"29.244", "5.23.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.allows .groupCommunication = true
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 128], asked := [(3, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0] ++ group 4 [ie 42 [5]])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 1], asked := [(3, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0] ++ group 4 [ie 42 [5]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupForwardingNeedsTheFeature.watch : Watch groupForwardingNeedsTheFeature where read := observe (asked 5231 usesTheInternalInterface)

/-- Each deed with the circumstances that call for it. -/
def groupTrafficMayBeForwardedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.forwardsGroupUnicast, [[.groupForwardingAnnounced]]), (.forwardsGroupBroadcast, [[.groupForwardingAnnounced]]), (.correlatesTheGroupSessions, [[.groupForwardingAnnounced, .overN19]]), (.givesTheMacAddresses, [[.groupForwardingAnnounced, .ethernetGroupUnicast]]), (.reliesOnMacLearning, [[.groupForwardingAnnounced, .ethernetGroupUnicast]])]
/-- The SMF may have a UPF that announced GCOM forward unicast traffic, broadcast traffic or both within a 5G VN group. For N19-based forwarding, it may correlate the PDU sessions of the members to generate the rules of the group-level session; for Ethernet unicast traffic, it may give the MAC addresses in the downlink PDRs, or rely on the UPF to learn them. -/
abbrev groupTrafficMayBeForwarded : Rule (Service [.forwardsGroupUnicast, .forwardsGroupBroadcast, .correlatesTheGroupSessions, .givesTheMacAddresses, .reliesOnMacLearning]) where
  sources := [⟨"29.244", "5.23.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor groupTrafficMayBeForwardedCases = true
  demands x := x.done = true
  respected := ⟨.forwardsGroupUnicast, [.groupForwardingAnnounced], true⟩
  broken := ⟨.forwardsGroupUnicast, [.groupForwardingAnnounced], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupTrafficMayBeForwarded.watch : Watch groupTrafficMayBeForwarded where read := observe (services [.forwardsGroupUnicast, .forwardsGroupBroadcast, .correlatesTheGroupSessions, .givesTheMacAddresses, .reliesOnMacLearning])

/-- To rely on the UPF to learn MAC addresses, the SMF sets the indication of the Ethernet PDU Session Information in the downlink PDR of the interface "5G VN Internal". -/
abbrev learningIsAskedInThePdr : Rule (AimSeen [.learnsMacsOfTheGroup]) where
  sources := [⟨"29.244", "5.23.1"⟩, ⟨"23.501", "5.8.2.13.0"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => sideOf p == some 4 && (detection x.after p).bit 142 1) = true
  respected := { aim := .learnsMacsOfTheGroup, ids := [1], message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(2, ie 20 [4] ++ ie 142 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .learnsMacsOfTheGroup, ids := [1], message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 1, 97]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [4]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [5])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def learningIsAskedInThePdr.watch : Watch learningIsAskedInThePdr where read := observe (aimsSeen [.learnsMacsOfTheGroup])

/-- Each deed with the circumstances that call for it. -/
def pinMayUseGroupCommunicationCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.usesTheGroupForAPin, [[.severalPegcs]]), (.switchesPinTrafficLocally, [[.pegcsOnOneUpf]]), (.forwardsPinTrafficOverN6, [[.pinToTheDn]])]
/-- 5G VN group communication may serve a PIN with more than one PEGC: local switching for its indirect communication when several of its PDU sessions, from different PEGCs, are on the same UPF, and N6-based forwarding for its communication with the DN. -/
abbrev pinMayUseGroupCommunication : Rule (Service [.usesTheGroupForAPin, .switchesPinTrafficLocally, .forwardsPinTrafficOverN6]) where
  sources := [⟨"29.244", "5.23.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor pinMayUseGroupCommunicationCases = true
  demands x := x.done = true
  respected := ⟨.usesTheGroupForAPin, [.severalPegcs], true⟩
  broken := ⟨.usesTheGroupForAPin, [.severalPegcs], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pinMayUseGroupCommunication.watch : Watch pinMayUseGroupCommunication where read := observe (services [.usesTheGroupForAPin, .switchesPinTrafficLocally, .forwardsPinTrafficOverN6])

/-- PDR `n` of those concerned detects packets from this source interface, and its FAR sends them to one of these destination interfaces. -/
def AimSeen.leads {l : List ServiceAim} (x : AimSeen l) (n source : Nat) (destinations : List Nat) : Bool := (x.pdr n).any fun p => sideOf p == some source && (farsOf x.after p).any fun f => destinations.any fun d => destinationOf f == some d
/-- "ip from any to assigned", after the words "permit out ": every packet. -/
def everyPacket : Octets := "ip from any to assigned".toList.map (·.toNat.toUInt8)
/-- The PDR has no filter, or only one that every packet matches. -/
def matchesAll (l : Elements) : Bool := !l.has 24 && !l.has 132 && (l.contents 23).all fun o => (o.drop 4).drop 11 == everyPacket
/-- Every other PDR of the session for the same source interface has a precedence with a lower value, which goes first. -/
def comesLast (rules : List SessionRule) (p : SessionRule) : Bool := (pdrsIn rules).all fun q => q.id == p.id || sideOf q != sideOf p || number ((q.elements.first 29).getD []) < number ((p.elements.first 29).getD [])
/-- For each PFCP session of a UE in a 5G VN group without N6-based forwarding, the SMF gives different PDRs: uplink, one that filters the traffic of the group by the addresses of its UEs, or multicast or broadcast addresses, and sends it to the interface "5G VN Internal", and one that matches all the rest, comes last in the order of precedence, and sends it to the DN; downlink, one for the traffic from this internal interface and one for the traffic from the DN, both towards the UE. -/
abbrev memberSessionKeepsTrafficApart : Rule (AimSeen [.memberWithoutN6]) where
  sources := [⟨"29.244", "5.23.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids.length = 4 ∧ twice x.ids = false ∧ (x.leads 0 0 [5] && x.leads 1 0 [1, 2] && x.leads 2 4 [0] && (x.leads 3 1 [0] || x.leads 3 2 [0])) = true ∧ (x.pdr 0).any (fun p => describesTraffic (detection x.after p)) = true ∧ (x.pdr 1).any (fun p => matchesAll (detection x.after p) && comesLast x.after p) = true
  respected := { aim := .memberWithoutN6, ids := [1, 2, 3, 4], message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(29, [0, 0, 0, 5]), (2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 1, 97]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(29, [0, 0, 0, 255]), (2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 2])]⟩, ⟨1, 3, [(29, [0, 0, 0, 5]), (2, ie 20 [4]), (108, [0, 0, 0, 3])]⟩, ⟨1, 4, [(29, [0, 0, 0, 5]), (2, ie 20 [1]), (108, [0, 0, 0, 3])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [5])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3])]⟩] }
  broken := { aim := .memberWithoutN6, ids := [1, 2, 3, 4], message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(29, [0, 0, 0, 5]), (2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 1, 97]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(29, [0, 0, 0, 1]), (2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 2])]⟩, ⟨1, 3, [(29, [0, 0, 0, 5]), (2, ie 20 [4]), (108, [0, 0, 0, 3])]⟩, ⟨1, 4, [(29, [0, 0, 0, 5]), (2, ie 20 [1]), (108, [0, 0, 0, 3])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [5])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def memberSessionKeepsTrafficApart.watch : Watch memberSessionKeepsTrafficApart where read := observe (aimsSeen [.memberWithoutN6])

/-- When the 5G VN group communication is among the UEs only, the DN has no part in it, and the UPF handles only the traffic between these UEs over the interface "5G VN Internal". -/
abbrev onlyGroupTrafficIsInternal : Rule (Service [.handlesOtherTrafficInternally]) where
  sources := [⟨"29.244", "5.23.2"⟩]
  strength := .must
  actors := ["UPF", "UP function", "SMF"]
  applies x := x.calledFor [(.handlesOtherTrafficInternally, [[.groupOfUesOnly]])] = true
  demands x := x.done = false
  respected := ⟨.handlesOtherTrafficInternally, [.groupOfUesOnly], false⟩
  broken := ⟨.handlesOtherTrafficInternally, [.groupOfUesOnly], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyGroupTrafficIsInternal.watch : Watch onlyGroupTrafficIsInternal where read := observe (services [.handlesOtherTrafficInternally])

/-- With N19-based forwarding, the group-level N4 session has no rule that sends traffic of the group to N6: none of its FARs leads to the core or the N6-LAN without the outer header of a tunnel. -/
abbrev groupLevelSessionDoesNotUseN6 : Rule (AimSeen [.groupLevelSession]) where
  sources := [⟨"29.244", "5.23.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := ∀ f ∈ x.after, f.kind = 3 → destinationOf f ∈ [some 1, some 2] → (forwardingOf f).has 84 = true
  respected := { aim := .groupLevelSession, message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(2, ie 20 [4]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [5])]⟩] }
  broken := { aim := .groupLevelSession, message := .sessionEstablishmentRequest, up := [0, 0, 128], after := [⟨1, 1, [(2, ie 20 [4]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [5])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupLevelSessionDoesNotUseN6.watch : Watch groupLevelSessionDoesNotUseN6 where read := observe (aimsSeen [.groupLevelSession])

/-- Each deed with the circumstances that call for it. -/
def upfServesIptvCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.terminatesIgmpAndMld, [[.iptvSupported]]), (.actsAsAMulticastRouter, [[.iptvSupported]]), (.replicatesToTheMembers, [[.iptvSupported, .sessionJoined]]), (.notifiesJoinsAndLeaves, [[.iptvSupported, .joinReportsAsked]])]
/-- A UPF that supports IPTV terminates and manages the IGMP and MLD messages of the UE, acts as a multicast router, replicates the IP multicast traffic from N6 over each PDU session that has joined the group and has a downlink PDR for it, and notifies the SMF of the joins and leaves if it asked for that. -/
abbrev upfServesIptv : Rule (Service [.terminatesIgmpAndMld, .actsAsAMulticastRouter, .replicatesToTheMembers, .notifiesJoinsAndLeaves]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor upfServesIptvCases = true
  demands x := x.done = true
  respected := ⟨.terminatesIgmpAndMld, [.iptvSupported], true⟩
  broken := ⟨.terminatesIgmpAndMld, [.iptvSupported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfServesIptv.watch : Watch upfServesIptv where read := observe (services [.terminatesIgmpAndMld, .actsAsAMulticastRouter, .replicatesToTheMembers, .notifiesJoinsAndLeaves])

/-- The Flow Description of an SDF Filter names the IP protocol number 2: after the flags and the length, "permit out 2 ". -/
def isIgmp (filter : Octets) : Bool := ((filter.drop 4).drop 11).take 2 == [50, 32]
/-- For the uplink control traffic of IPTV, the SMF provisions a PDR that identifies IGMP, by an SDF filter for the IP protocol number 2 or by a pre-defined PDR, or MLD, by a pre-defined PDR, with a FAR that has IPMA to accept the requests to join the groups or IPMD to deny them. -/
abbrev multicastRequestsAreControlled : Rule (AimSeen [.multicastControl]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (p.elements.has 106 || x.value.head? == some 1 && ((detection x.after p).contents 23).any isIgmp) && (farsOf x.after p).any fun f => acts f 1 6 == (x.value.getD 1 0 == 1) && acts f 1 7 == (x.value.getD 1 0 == 0)) = true
  respected := { aim := .multicastControl, ids := [1], value := [1, 1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [32, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩] }
  broken := { aim := .multicastControl, ids := [1], value := [1, 1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [64, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRequestsAreControlled.watch : Watch multicastRequestsAreControlled where read := observe (aimsSeen [.multicastControl])

/-- This PDR may name the IP multicast groups that it is for, with IP Multicast Addressing Info; without it, the PDR is for any group. -/
abbrev multicastRequestsMayBeNarrowed : Rule (AimSeen [.multicastControl]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (p.elements.inside 188).has 191) = true
  respected := { aim := .multicastControl, ids := [1], value := [1, 1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [32, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩] }
  broken := { aim := .multicastControl, ids := [1], value := [2, 0], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [0]), (106, [109, 108, 100]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [64, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRequestsMayBeNarrowed.watch : Watch multicastRequestsMayBeNarrowed where read := observe (aimsSeen [.multicastControl])

/-- The SMF may associate with this uplink PDR a URR with the reporting trigger "IP multicast join/leave". -/
abbrev joinsMayBeReported : Rule (AimSeen [.multicastControl]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (urrsOf x.after p).any fun u => armed u.elements 2 7) = true
  respected := { aim := .multicastControl, ids := [1], value := [1, 1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [32, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩] }
  broken := { aim := .multicastControl, ids := [1], value := [2, 0], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [0]), (106, [109, 108, 100]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [64, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinsMayBeReported.watch : Watch joinsMayBeReported where read := observe (aimsSeen [.multicastControl])

/-- For the downlink IP multicast traffic, the SMF provisions a PDR with IP Multicast Addressing Info, which gives addresses, ranges of them, or any address, and a FAR that buffers the packets, or forwards them with an outer header for the N3 or N9 tunnel of the PDU session. -/
abbrev multicastDeliveryIsProvisioned : Rule (AimSeen [.multicastDelivery]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => ((detection x.after p).inside 188).has 191 && (farsOf x.after p).any fun f => acts f 1 3 || acts f 1 2 && (forwardingOf f).has 84) = true
  respected := { aim := .multicastDelivery, ids := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [1] ++ group 188 [ie 191 [8]]), (108, [0, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { aim := .multicastDelivery, ids := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [1] ++ group 188 [ie 191 [8]]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDeliveryIsProvisioned.watch : Watch multicastDeliveryIsProvisioned where read := observe (aimsSeen [.multicastDelivery])

/-- A QER may be associated with this PDR for the QoS of the replicated traffic. -/
abbrev multicastMayHaveItsQos : Rule (AimSeen [.multicastDelivery]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => !(qersOf x.after p).isEmpty) = true
  respected := { aim := .multicastDelivery, ids := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [1] ++ group 188 [ie 191 [8]]), (108, [0, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { aim := .multicastDelivery, ids := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 16], after := [⟨1, 1, [(2, ie 20 [1] ++ group 188 [ie 191 [8]]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMayHaveItsQos.watch : Watch multicastMayHaveItsQos where read := observe (aimsSeen [.multicastDelivery])

/-- Each deed with the circumstances that call for it. -/
def replicationTreeFollowsTheUeCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.addsTheSessionToTheTree, [[.joinAccepted]]), (.removesTheSessionFromTheTree, [[.leaveRequested]])]
/-- The UPF adds the PDU session to the downlink replication tree of an IP multicast flow when it accepts the request of the UE to join it, and takes it out when the UE asks to leave. -/
abbrev replicationTreeFollowsTheUe : Rule (Service [.addsTheSessionToTheTree, .removesTheSessionFromTheTree]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor replicationTreeFollowsTheUeCases = true
  demands x := x.done = true
  respected := ⟨.addsTheSessionToTheTree, [.joinAccepted], true⟩
  broken := ⟨.addsTheSessionToTheTree, [.joinAccepted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replicationTreeFollowsTheUe.watch : Watch replicationTreeFollowsTheUe where read := observe (services [.addsTheSessionToTheTree, .removesTheSessionFromTheTree])

/-- The report has the IP multicast address of the downlink flow and, if it is available, the source specific address. -/
abbrev joinReportNamesTheFlow : Rule (AimSeen [.joinReport]) where
  sources := [⟨"29.244", "5.25"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := (x.request.contents 80).any (fun r => ((elementsOf r).contents (if x.ids = [1] then 189 else 190)).any fun j => ((elementsOf j).contents 191).any (fun a => a.drop 1 == x.value.take 4) && (x.value.length ≤ 4 || ((elementsOf j).contents 192).any fun a => a.drop 1 == x.value.drop 4)) = true
  respected := { aim := .joinReport, ids := [1], value := [239, 0, 0, 1, 10, 0, 0, 7], message := .sessionReportRequest, request := [(39, [2]), (80, ie 81 [0, 0, 0, 1] ++ ie 104 [0, 0, 0, 0] ++ ie 63 [0, 64, 0] ++ group 189 [ie 191 [2, 239, 0, 0, 1], ie 192 [2, 10, 0, 0, 7]])], before := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [32, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [32, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩] }
  broken := { aim := .joinReport, ids := [1], value := [239, 0, 0, 1, 10, 0, 0, 7], message := .sessionReportRequest, request := [(39, [2]), (80, group 189 [ie 191 [2, 239, 0, 0, 1]])], before := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [32, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5] ++ ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]), (95, [0]), (188, ie 191 [2, 239, 0, 0, 1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [32, 0])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 64, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinReportNamesTheFlow.watch : Watch joinReportNamesTheFlow where read := observe (aimsSeen [.joinReport])

end FiveG.Pfcp
