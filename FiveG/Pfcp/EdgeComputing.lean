import FiveG.Pfcp.FeatureReading

/-! Buffering of uplink packets and edge computing: 29.244 5.32 and 5.33.1 to 5.33.7. The measurement of the N6 delay, 5.33.8, is in `N6Delay.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5.32 Buffering of uplink packets -/

/-- What the rule below is about, and when. -/
def uplinkWaitsForQuota.table : List (RuleDeed × List Circumstance) := [(.buffersTheUplink, [.quotaActionAnnounced, .quotaFarBuffers, .zeroQuota]), (.buffersTheUplink, [.quotaActionAnnounced, .quotaFarBuffers, .quotaExhausted]), (.buffersTheCountGiven, [.packetCountGiven])]
/-- A UP function that announced QUOAC, and whose FAR for Quota Action buffers the traffic, buffers the uplink packets when the quota given is zero or is used up. With UDBC and a Suggested Buffering Packets Count, it buffers this number of packets of both directions, until the CP function instructs it anew. -/
abbrev uplinkWaitsForQuota : Rule (Handling [.buffersTheUplink, .buffersTheCountGiven]) where
  sources := [⟨"29.244", "5.32.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.due uplinkWaitsForQuota.table = true
  demands x := x.done = true
  respected := ⟨.buffersTheUplink, [.quotaActionAnnounced, .quotaFarBuffers, .zeroQuota], true⟩
  broken := ⟨.buffersTheCountGiven, [.packetCountGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkWaitsForQuota.watch : Watch uplinkWaitsForQuota where read := observe (handlings [.buffersTheUplink, .buffersTheCountGiven])

/-- For uplink packets to be buffered during the relocation of an edge application server, the SMF sets BUFF in the FAR of their PDRs; when the relocation has been performed, it sets FORW. -/
abbrev relocationBuffersThenForwards : Rule (GoalSeen [.relocationBuffering, .relocationDone]) where
  sources := [⟨"29.244", "5.32.3"⟩, ⟨"29.244", "5.33.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachUplink (fun p => (farsOf x.after p).any fun f => acts f 1 (if x.goal = .relocationBuffering then 3 else 2)) = true
  respected := wished .relocationBuffering [1] [] [pdr 1 9 [fromSide 0] [farId 1], far 1 4]
  broken := wished .relocationDone [1] [] [pdr 1 9 [fromSide 0] [farId 1], far 1 4]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relocationBuffersThenForwards.watch : Watch relocationBuffersThenForwards where read := observe (goalsSeen [.relocationBuffering, .relocationDone])

/-! ## 5.33.3, 5.33.6 Addresses and ports replaced -/

/-- For edge relocation with the replacement of addresses and ports, the FAR of the uplink has an IP Address and Port Number Replacement with the destination, the target server; the FAR of the downlink has one with the source, the source server. -/
abbrev serverAddressesAreReplaced : Rule (GoalSeen [.targetServer, .sourceServer]) where
  sources := [⟨"29.244", "5.33.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := if x.goal = .targetServer then x.eachUplink (fun p => (farsOf x.after p).any fun f => replaces f [1, 2, 3] x.value) = true else x.eachDownlink (fun p => (farsOf x.after p).any fun f => replaces f [4, 5, 6] x.value) = true
  respected := wished .targetServer [1] [10, 9, 0, 1] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, ie 293 [1, 10, 9, 0, 1]]]]
  broken := wished .sourceServer [1] [10, 9, 0, 1] [pdr 1 9 [fromSide 1] [farId 1], far 1 2 [group 4 [towards 0, ie 293 [1, 10, 9, 0, 1]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverAddressesAreReplaced.watch : Watch serverAddressesAreReplaced where read := observe (goalsSeen [.targetServer, .sourceServer])

/-- For the discovery of edge servers with a V-EASDF by replacement of addresses, the uplink PDR has DNS Query Filters, and its FAR forwards the queries with the address or port of the V-EASDF as destination; the downlink PDR has DNS Response Filters, and its FAR replaces the source by the DNS server of the home network. -/
abbrev visitedDnsIsRedirected : Rule (GoalSeen [.visitedResolver, .homeResolver]) where
  sources := [⟨"29.244", "5.33.6"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := if x.goal = .visitedResolver then x.eachUplink (fun p => (detection x.after p).has 294 && (farsOf x.after p).any fun f => acts f 1 2 && replaces f [1, 2, 3] x.value) = true else x.eachDownlink (fun p => (detection x.after p).has 294 && (farsOf x.after p).any fun f => replaces f [4, 5, 6] x.value) = true
  respected := wished .visitedResolver [1] [10, 9, 0, 5] [pdr 1 9 [fromSide 0, ie 294 [1, 97]] [farId 1], far 1 2 [group 4 [towards 1, ie 293 [1, 10, 9, 0, 5]]]]
  broken := wished .visitedResolver [1] [10, 9, 0, 5] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, ie 293 [1, 10, 9, 0, 5]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedDnsIsRedirected.watch : Watch visitedDnsIsRedirected where read := observe (goalsSeen [.visitedResolver, .homeResolver])

/-- A UPF that supports the replacement of addresses and ports does what the IP Address and Port Number Replacement of the FAR says. -/
abbrev addressesAreReplacedAsAsked : Rule (Handling [.replacesTheAddresses]) where
  sources := [⟨"29.244", "5.33.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .replacementAsked ∈ x.known
  demands x := x.done = true
  respected := ⟨.replacesTheAddresses, [.replacementAsked], true⟩
  broken := ⟨.replacesTheAddresses, [.replacementAsked], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressesAreReplacedAsAsked.watch : Watch addressesAreReplacedAsAsked where read := observe (handlings [.replacesTheAddresses])

/-! ## 5.33.4 Local DNS servers -/

/-- When a local DNS server handles the DNS messages, uplink PDRs with their FARs route the traffic for the local network to the local PSA. When the queries for some names alone go there, the PDR of the uplink classifier, and the one of the local PSA, has DNS Query Filters or activates a pre-defined PDR for them; and the FAR of the local PSA reaches the DNS server through a tunnel, with an Outer Header Creation, or by the replacement of the destination. -/
abbrev localDnsTrafficIsRouted : Rule (GoalSeen [.localTrafficToTheAnchor, .dnsToTheAnchor, .dnsToTheLocalServer]) where
  sources := [⟨"29.244", "5.33.4"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachUplink (fun p => (x.goal = .localTrafficToTheAnchor || (detection x.after p).has 294 || p.elements.has 106) && (farsOf x.after p).any fun f => acts f 1 2 && (x.goal != .dnsToTheLocalServer || (forwardingOf f).has 84 || changesTheDestination f)) = true
  respected := wished .dnsToTheLocalServer [1] [] [pdr 1 9 [fromSide 0, ie 294 [1, 97]] [farId 1], far 1 2 [group 4 [towards 1, headerTo 3]]]
  broken := wished .dnsToTheLocalServer [1] [] [pdr 1 9 [fromSide 0, ie 294 [1, 97]] [farId 1], far 1 2 [group 4 [towards 1]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localDnsTrafficIsRouted.watch : Watch localDnsTrafficIsRouted where read := observe (goalsSeen [.localTrafficToTheAnchor, .dnsToTheAnchor, .dnsToTheLocalServer])

/-! ## 5.33.7 Terminals with the same private address -/

/-- To tell terminals with the same private address apart by tunnels over N6, the V-SMF puts an N6 Routing Information in the Forwarding Parameters of the uplink FAR, from the UPF to the V-EASDF, and the reverse one in the downlink PDRs or in their Traffic Endpoint. -/
abbrev dnsTakesTheN6Tunnel : Rule (GoalSeen [.dnsIntoN6Tunnel, .dnsFromN6Tunnel]) where
  sources := [⟨"29.244", "5.33.7"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := if x.goal = .dnsIntoN6Tunnel then x.eachUplink (fun p => (farsOf x.after p).any fun f => acts f 1 2 && ((forwardingOf f).first 351).any fun o => o.drop 1 == x.value) = true else x.eachDownlink (fun p => ((detection x.after p).first 351).any fun o => o.drop 1 == x.value) = true
  respected := wished .dnsIntoN6Tunnel [1] [10, 9, 1, 1, 10, 9, 1, 2] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, ie 351 [9, 10, 9, 1, 1, 10, 9, 1, 2]]]]
  broken := wished .dnsFromN6Tunnel [1] [10, 9, 1, 2, 10, 9, 1, 1] [pdr 1 9 [fromSide 1, ie 351 [9, 10, 9, 1, 1, 10, 9, 1, 2]] [farId 1], far 1 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsTakesTheN6Tunnel.watch : Watch dnsTakesTheN6Tunnel where read := observe (goalsSeen [.dnsIntoN6Tunnel, .dnsFromN6Tunnel])

/-- To tell terminals with the same private address apart by mapped N6 IP addresses, the V-SMF asks for one with the bit CHV4 of the Mapped N6 IP Address in the downlink PDR or Traffic Endpoint, whose FAR replaces the destination by the private address; the uplink FAR has the flag UMN6RS, to replace the source by the mapped address. -/
abbrev dnsTakesTheMappedAddress : Rule (GoalSeen [.mappedDownlink, .mappedUplink]) where
  sources := [⟨"29.244", "5.33.7"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := if x.goal = .mappedDownlink then x.eachDownlink (fun p => (detection x.after p).bit 350 1 && (farsOf x.after p).any fun f => replaces f [1] x.value) = true else x.eachUplink (fun p => (farsOf x.after p).any fun f => (forwardingOf f).bit 293 7) = true
  respected := wished .mappedDownlink [1] [10, 45, 0, 2] [pdr 1 9 [fromSide 1, ie 350 [1]] [farId 1], far 1 2 [group 4 [towards 0, ie 293 [1, 10, 45, 0, 2]]]]
  broken := wished .mappedUplink [1] [] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, ie 293 [1, 10, 45, 0, 2]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsTakesTheMappedAddress.watch : Watch dnsTakesTheMappedAddress where read := observe (goalsSeen [.mappedDownlink, .mappedUplink])

/-- The V-SMF may have the same mapped N6 IP address allocated to several downlink PDRs of a session: those that one request creates, those that one request updates, or those with the same Traffic Endpoint. -/
abbrev pdrsMayShareAMappedAddress : Rule (GoalSeen [.oneMappedAddress]) where
  sources := [⟨"29.244", "5.33.7"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := 2 ≤ x.ids.length ∧ x.eachDownlink (fun p => (detection x.after p).bit 350 1) = true ∧ (x.ids.all (fun i => (rulesBy (·.create) x.request).any fun r => r.kind == 1 && r.id == i) = true ∨ x.ids.all (fun i => (rulesBy (·.update) x.request).any fun r => r.kind == 1 && r.id == i) = true ∨ x.ids.all (fun i => (x.pdrOf i).any fun p => (p.elements.inside 2).has 131 && ((p.elements.inside 2).first 131 == (((x.pdr 0).map fun q => q.elements.inside 2).bind (·.first 131)))) = true)
  respected := wished .oneMappedAddress [1, 2] [] [pdr 1 9 [fromSide 1, ie 350 [1]] [farId 1], pdr 2 8 [fromSide 1, ie 350 [1]] [farId 1], far 1 2]
  broken := wished .oneMappedAddress [1, 2] [] [pdr 1 9 [fromSide 1, ie 350 [1]] [farId 1], far 1 2] (some [pdr 2 8 [fromSide 1, ie 350 [1]] [farId 1]])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrsMayShareAMappedAddress.watch : Watch pdrsMayShareAMappedAddress where read := observe (goalsSeen [.oneMappedAddress])

/-- HR-SBO PDU sessions whose IP addresses overlap use distinct N6 tunnels. -/
abbrev overlappingSessionsHaveTheirTunnel : Rule (Handling [.sharesTheN6Tunnel]) where
  sources := [⟨"29.244", "5.33.7"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := .overlappingAddresses ∈ x.known
  demands x := x.done = false
  respected := ⟨.sharesTheN6Tunnel, [.overlappingAddresses], false⟩
  broken := ⟨.sharesTheN6Tunnel, [.overlappingAddresses], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overlappingSessionsHaveTheirTunnel.watch : Watch overlappingSessionsHaveTheirTunnel where read := observe (handlings [.sharesTheN6Tunnel])

/-- For IP in IP or UDP/IP tunnelling, the V-SMF may select the ends of the N6 tunnel from the profiles of the V-EASDF and the V-UPF. -/
abbrev tunnelMayComeFromTheProfile : Rule (Handling [.takesTheTunnelFromTheProfile]) where
  sources := [⟨"29.244", "5.33.7"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := .encapsulatingN6Tunnel ∈ x.known
  demands x := x.done = true
  respected := ⟨.takesTheTunnelFromTheProfile, [.encapsulatingN6Tunnel], true⟩
  broken := ⟨.takesTheTunnelFromTheProfile, [.encapsulatingN6Tunnel], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelMayComeFromTheProfile.watch : Watch tunnelMayComeFromTheProfile where read := observe (handlings [.takesTheTunnelFromTheProfile])

/-- What the rule below is about, and when. -/
def visitedUpfTellsTerminalsApart.table : List (RuleDeed × List Circumstance) := [(.matchesTheTunnelFirst, [.n6TunnelProvisioned]), (.assignsAMappedAddress, [.mappingAsked]), (.replacesByTheMapping, [.mappingAsked])]
/-- With an N6 tunnel, the visited UPF matches a downlink packet first with the tunnel, then with the address of the terminal. When a mapped N6 IP address was asked for, it assigns one and replaces the addresses of the DNS traffic in both directions. -/
abbrev visitedUpfTellsTerminalsApart : Rule (Handling [.matchesTheTunnelFirst, .assignsAMappedAddress, .replacesByTheMapping]) where
  sources := [⟨"29.244", "5.33.7"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due visitedUpfTellsTerminalsApart.table = true
  demands x := x.done = true
  respected := ⟨.matchesTheTunnelFirst, [.n6TunnelProvisioned], true⟩
  broken := ⟨.replacesByTheMapping, [.mappingAsked], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpfTellsTerminalsApart.watch : Watch visitedUpfTellsTerminalsApart where read := observe (handlings [.matchesTheTunnelFirst, .assignsAMappedAddress, .replacesByTheMapping])

end FiveG.Pfcp
