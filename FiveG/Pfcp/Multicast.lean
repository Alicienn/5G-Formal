import FiveG.Pfcp.FeatureReading

/-! MBS sessions between an MB-SMF and an MB-UPF: 29.244 5.34.2. The delivery to PDU sessions, 5.34.3, is in `MulticastSessions.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- The FARs of these PDRs have the MBS flags of this delivery, FSSM and MBSU, with their parameters, or else drop the packets. -/
def GoalSeen.mbsActionsFit {goals : List RuleGoal} (x : GoalSeen goals) : Bool := x.eachFar fun f =>
  acts f 2 4 == x.wishes 2 && acts f 2 5 == x.wishes 3 && (!x.wishes 2 || f.elements.has 301) && (!x.wishes 3 || f.elements.has 302) && (x.wishes 2 || x.wishes 3 || acts f 1 1) && !((x.wishes 2 || x.wishes 3) && (acts f 1 1 || acts f 1 3))

/-! ## 5.34.2.2 Instructing the MB-UPF -/

/-- For a new MBS session, the MB-SMF sends a PFCP Session Establishment Request whose MBS Session N4mb Control Information has the MBS Session Identifier; the Area Session ID for a location dependent service; JMBSSM when multicast transport is used over N6mb; and PLLSSM when it is used over N3mb or N19mb, but not in the restoration after a restart of the MB-UPF. -/
abbrev mbsSessionIsIdentified : Rule (GoalSeen [.mbsDelivery]) where
  sources := [⟨"29.244", "5.34.2.1A"⟩, ⟨"29.244", "5.34.2.2"⟩, ⟨"29.244", "7.5.2.1"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = true ∧ (x.request.inside 300).has 305 = true ∧ (x.request.inside 300).has 314 = x.wishes 4 ∧ (x.request.inside 300).bit 307 2 = x.wishes 1 ∧ (x.request.inside 300).bit 307 1 = (x.wishes 2 && !x.wishes 5)
  respected := wished .mbsDelivery [1] [2] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  broken := wished .mbsDelivery [1] [18] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSessionIsIdentified.watch : Watch mbsSessionIsIdentified where read := observe (goalsSeen [.mbsDelivery])

/-- The downlink PDR of each MBS QoS flow, or its Traffic Endpoint, has the IP Multicast Addressing Info when multicast transport is used over N6mb; otherwise a Local Ingress Tunnel with CHOOSE, for a tunnel of the MB-UPF. -/
abbrev mbsDataHasItsEntry : Rule (GoalSeen [.mbsDelivery]) where
  sources := [⟨"29.244", "5.34.2.2"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := x.eachDownlink (fun p => let d := detection x.after p; if x.wishes 1 then d.has 188 && !d.has 308 else d.bit 308 3 && !d.has 188) = true
  respected := wished .mbsDelivery [1] [2] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  broken := wished .mbsDelivery [1] [1] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsDataHasItsEntry.watch : Watch mbsDataHasItsEntry where read := observe (goalsSeen [.mbsDelivery])

/-- Each of these PDRs has a QER with the QFI of the MBS QoS flow and with IQFISN, so that the MB-UPF inserts the QFI and the DL MBS QFI Sequence Number. -/
abbrev mbsFlowIsMarked : Rule (GoalSeen [.mbsDelivery]) where
  sources := [⟨"29.244", "5.34.2.2"⟩, ⟨"29.244", "7.5.2.5"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := x.eachQer (fun q => q.has 124 && q.bit 319 1) = true
  respected := wished .mbsDelivery [1] [2] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  broken := wished .mbsDelivery [1] [2] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5]]] (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsFlowIsMarked.watch : Watch mbsFlowIsMarked where read := observe (goalsSeen [.mbsDelivery])

/-- The Apply Action of the FAR has FSSM, with MBS Multicast Parameters, for multicast transport over N3mb or N19mb; MBSU, with Add MBS Unicast Parameters, for unicast transport towards tunnels that are known; both when both are used; and DROP as long as only unicast transport is used and no tunnel is known. When tunnels become known, or the MBS session is activated again, a PFCP Session Modification Request changes the FAR so. -/
abbrev mbsDataIsForwarded : Rule (GoalSeen [.mbsDelivery, .mbsForwarding]) where
  sources := [⟨"29.244", "5.34.2.1A"⟩, ⟨"29.244", "5.34.2.2"⟩, ⟨"29.244", "5.34.2.4"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := x.mbsActionsFit = true
  respected := wished .mbsDelivery [1] [2] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  broken := wished .mbsForwarding [1] [4] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], far 1 1, qer 1 [ie 124 [5], ie 319 [1]]] (some [group 10 [farId 1, ie 44 [0, 16]]]) (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsDataIsForwarded.watch : Watch mbsDataIsForwarded where read := observe (goalsSeen [.mbsDelivery, .mbsForwarding])

/-- With multicast transport, the MB-SMF may set JMBSSM and PLLSSM in the MBS Session N4mb Control Information, and FSSM in a FAR; with unicast transport towards known tunnels, it may set MBSU in a FAR. The FAR may come at the establishment or in a modification of the PFCP session. -/
abbrev mbsFlagsMayBeSet : Rule (GoalSeen [.mbsDelivery, .mbsForwarding]) where
  sources := [⟨"29.244", "5.34.2.1A"⟩, ⟨"29.244", "7.5.2.1"⟩]
  strength := .may
  actors := ["MB-SMF", "CP function"]
  applies x := x.wishes 1 = true ∨ x.wishes 2 = true ∨ x.wishes 3 = true
  demands x := (x.wishes 1 = true ∧ (x.request.inside 300).bit 307 2 = true) ∨ (x.wishes 2 = true ∧ ((x.request.inside 300).bit 307 1 = true ∨ x.eachFar (acts · 2 4) = true)) ∨ (x.wishes 3 = true ∧ x.eachFar (acts · 2 5) = true)
  respected := wished .mbsDelivery [1] [2] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  broken := wished .mbsForwarding [1] [4] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], far 1 1, qer 1 [ie 124 [5], ie 319 [1]]] (some []) (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsFlagsMayBeSet.watch : Watch mbsFlagsMayBeSet where read := observe (goalsSeen [.mbsDelivery, .mbsForwarding])

/-- What the rule below is about, and when. -/
def mbSmfEstablishesSessions.table : List (RuleDeed × List Circumstance) := [(.takesAnMbUpf, [.mbsSessionAsked]), (.keepsASessionForEachArea, [.locationDependent])]
/-- On a request to create an MBS session, the MB-SMF selects an MB-UPF and establishes a PFCP session with it for the MBS session; for a location dependent service, one for each MBS session and area. -/
abbrev mbSmfEstablishesSessions : Rule (Handling [.takesAnMbUpf, .keepsASessionForEachArea]) where
  sources := [⟨"29.244", "5.34.2.1"⟩, ⟨"29.244", "5.34.2.2"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies x := x.due mbSmfEstablishesSessions.table = true
  demands x := x.done = true
  respected := ⟨.takesAnMbUpf, [.mbsSessionAsked], true⟩
  broken := ⟨.keepsASessionForEachArea, [.locationDependent], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfEstablishesSessions.watch : Watch mbSmfEstablishesSessions where read := observe (handlings [.takesAnMbUpf, .keepsASessionForEachArea])

/-- The SDF Filters of a PDR with a Local Ingress Tunnel are about the IP layer inside the unicast tunnel. -/
abbrev mbsFiltersAreForTheInnerLayer : Rule (Handling [.filtersTheInnerLayer]) where
  sources := [⟨"29.244", "5.34.2.2"⟩]
  strength := .must
  actors := ["CP function", "UP function", "MB-SMF", "MB-UPF"]
  applies x := .tunnelledOverN6mb ∈ x.known
  demands x := x.done = true
  respected := ⟨.filtersTheInnerLayer, [.tunnelledOverN6mb], true⟩
  broken := ⟨.filtersTheInnerLayer, [.tunnelledOverN6mb], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsFiltersAreForTheInnerLayer.watch : Watch mbsFiltersAreForTheInnerLayer where read := observe (handlings [.filtersTheInnerLayer])

/-- What the rule below is about, and when. -/
def mbUpfDelivers.table : List (RuleDeed × List Circumstance) := [(.joinsTheSourceTree, [.joinAsked]), (.assignsOneIngressTunnel, [.ingressTunnelAsked]), (.sendsToTheLowLayerAddress, [.lowLayerDelivery]), (.replicatesToTheTunnels, [.unicastDelivery])]
/-- The MB-UPF joins the multicast tree of the source when JMBSSM asks for it, assigns a single ingress tunnel for all the MBS QoS flows, forwards with its low layer multicast address and C-TEID when FSSM is set, and replicates the data to the tunnels given when MBSU is set. -/
abbrev mbUpfDelivers : Rule (Handling [.joinsTheSourceTree, .assignsOneIngressTunnel, .sendsToTheLowLayerAddress, .replicatesToTheTunnels]) where
  sources := [⟨"29.244", "5.34.2.1A"⟩, ⟨"29.244", "5.34.2.2"⟩]
  strength := .must
  actors := ["MB-UPF", "UP function"]
  applies x := x.due mbUpfDelivers.table = true
  demands x := x.done = true
  respected := ⟨.joinsTheSourceTree, [.joinAsked], true⟩
  broken := ⟨.replicatesToTheTunnels, [.unicastDelivery], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbUpfDelivers.watch : Watch mbUpfDelivers where read := observe (handlings [.joinsTheSourceTree, .assignsOneIngressTunnel, .sendsToTheLowLayerAddress, .replicatesToTheTunnels])

/-- In its response, the MB-UPF returns the ingress tunnel that it allocated, in a Created PDR or Created Traffic Endpoint, and, when PLLSSM asks for it, the low layer multicast address. -/
abbrev mbUpfReturnsItsAddresses : Rule SessionAccepted where
  sources := [⟨"29.244", "5.34.2.1A"⟩, ⟨"29.244", "5.34.2.2"⟩]
  strength := .must
  actors := ["MB-UPF", "UP function"]
  applies x := (askedInPdrs x.request 308).any (bitOf · 1 3) = true ∨ (x.request.inside 300).bit 307 1 = true
  demands x := ((askedInPdrs x.request 308).any (bitOf · 1 3) = true → x.answer.within [8, 128] 308 ≠ []) ∧ ((x.request.inside 300).bit 307 1 = true → (x.answer.inside 303).has 306 = true)
  respected := { request := elementsOf ([group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] : List Octets).flatten, answer := elementsOf (causeIs 1 ++ group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]] ++ group 303 [ie 306 [1]]) }
  broken := { request := elementsOf ([group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] : List Octets).flatten, answer := elementsOf (causeIs 1 ++ group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbUpfReturnsItsAddresses.watch : Watch mbUpfReturnsItsAddresses where read := observe sessionsAccepted



/-! ## 5.34.2.3, 5.34.2.4 Activity of an MBS session -/

/-- The MB-SMF may have the inactivity of an MBS session reported, with a User Plane Inactivity Timer, and its activity, with NOCP in the FAR. -/
abbrev mbsActivityMayBeWatched : Rule (GoalSeen [.mbsActivityWatched]) where
  sources := [⟨"29.244", "5.34.2.3"⟩]
  strength := .may
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := if x.value = [1] then x.request.has 117 = true else x.eachFar (fun f => acts f 1 4) = true
  respected := wished .mbsActivityWatched [1] [1] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]], ie 117 [0, 0, 0, 60]] (on := [.n4mb])
  broken := wished .mbsActivityWatched [1] [1] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsActivityMayBeWatched.watch : Watch mbsActivityMayBeWatched where read := observe (goalsSeen [.mbsActivityWatched])

/-- To deactivate a multicast MBS session, the MB-SMF changes the FAR in a PFCP Session Modification Request, from FSSM and MBSU to BUFF with NOCP when a report of downlink data is to trigger the activation, and to DROP or to BUFF when the AF asked for the deactivation. -/
abbrev mbsDeactivationStopsForwarding : Rule (GoalSeen [.mbsDeactivated]) where
  sources := [⟨"29.244", "5.34.2.4"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.eachFar (fun f => !acts f 2 4 && !acts f 2 5 && !acts f 1 2 && if x.value == [1] then acts f 1 3 && acts f 1 4 else (acts f 1 1 != acts f 1 3) && !acts f 1 4) = true
  respected := wished .mbsDeactivated [1] [1] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some [group 10 [farId 1, ie 44 [12, 0]]]) (on := [.n4mb])
  broken := wished .mbsDeactivated [1] [2] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some [group 10 [farId 1, ie 44 [12, 0]]]) (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsDeactivationStopsForwarding.watch : Watch mbsDeactivationStopsForwarding where read := observe (goalsSeen [.mbsDeactivated])

/-- At the deactivation, an MB-SMF that stores the tunnels may have the MB-UPF delete them all, with DETEID. -/
abbrev mbsTunnelsMayBeDeleted : Rule (GoalSeen [.mbsTunnelsDropped]) where
  sources := [⟨"29.244", "5.34.2.4"⟩, ⟨"29.244", "7.5.4.1"⟩]
  strength := .may
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := x.request.bit 49 6 = true
  respected := wished .mbsTunnelsDropped [] [] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some [group 10 [farId 1, ie 44 [1, 0]], ie 49 [32]]) (on := [.n4mb])
  broken := wished .mbsTunnelsDropped [] [] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some [group 10 [farId 1, ie 44 [1, 0]]]) (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsTunnelsMayBeDeleted.watch : Watch mbsTunnelsMayBeDeleted where read := observe (goalsSeen [.mbsTunnelsDropped])

/-- When a multicast MBS session with unicast transport is activated again after the MB-UPF deleted the tunnels, the MB-SMF provisions them all again, with Add MBS Unicast Parameters. -/
abbrev deletedTunnelsAreGivenAgain : Rule (GoalSeen [.mbsForwarding]) where
  sources := [⟨"29.244", "5.34.2.4"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies x := x.wishes 3 = true ∧ x.wishes 6 = true
  demands x := x.ids.all (fun i => ((x.pdrOf i).map (farsOf x.after ·)).any fun l => l.any fun f => (rulesBy (·.update) x.request).any fun u => u.kind == 3 && u.id == f.id && u.elements.has 302) = true
  respected := wished .mbsForwarding [1] [36] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 314 [0, 1], ie 307 [2]], pdr 1 9 [fromSide 1, ie 188 [2, 232, 0, 0, 1]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 16], group 302 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some [group 10 [farId 1, ie 44 [0, 16], group 302 [ie 84 [1]]]]) (on := [.n4mb])
  broken := wished .mbsForwarding [1] [36] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 314 [0, 1], ie 307 [2]], pdr 1 9 [fromSide 1, ie 188 [2, 232, 0, 0, 1]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 16], group 302 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some [group 10 [farId 1, ie 44 [0, 16]]]) (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletedTunnelsAreGivenAgain.watch : Watch deletedTunnelsAreGivenAgain where read := observe (goalsSeen [.mbsForwarding])

/-- When the MBS session is activated, the MB-SMF may provision or update the User Plane Inactivity Timer, if a report of inactivity is to trigger the deactivation. -/
abbrev activationMaySetTheTimer : Rule (GoalSeen [.mbsInactivityTriggers]) where
  sources := [⟨"29.244", "5.34.2.4"⟩]
  strength := .may
  actors := ["MB-SMF", "CP function"]
  applies _ := True
  demands x := x.request.has 117 = true
  respected := wished .mbsInactivityTriggers [] [] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some [ie 117 [0, 0, 0, 60]]) (on := [.n4mb])
  broken := wished .mbsInactivityTriggers [] [] [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]] (some []) (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationMaySetTheTimer.watch : Watch activationMaySetTheTimer where read := observe (goalsSeen [.mbsInactivityTriggers])

/-- What the rule below is about, and when. -/
def mbUpfKeepsOrDropsTheTunnels.table : List (RuleDeed × List Circumstance) := [(.dropsTheMbsTunnels, [.tunnelsToDelete]), (.keepsTheMbsTunnels, [.tunnelsToKeep])]
/-- At the deactivation, the MB-UPF deletes all the unicast tunnels if DETEID is set, and keeps them otherwise. -/
abbrev mbUpfKeepsOrDropsTheTunnels : Rule (Handling [.dropsTheMbsTunnels, .keepsTheMbsTunnels]) where
  sources := [⟨"29.244", "5.34.2.4"⟩, ⟨"29.244", "8.2.31"⟩]
  strength := .must
  actors := ["MB-UPF", "UP function"]
  applies x := x.due mbUpfKeepsOrDropsTheTunnels.table = true
  demands x := x.done = true
  respected := ⟨.dropsTheMbsTunnels, [.tunnelsToDelete], true⟩
  broken := ⟨.keepsTheMbsTunnels, [.tunnelsToKeep], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbUpfKeepsOrDropsTheTunnels.watch : Watch mbUpfKeepsOrDropsTheTunnels where read := observe (handlings [.dropsTheMbsTunnels, .keepsTheMbsTunnels])

/-! ## 5.34.2.5, 5.34.3.4 Charging -/

/-- For MBS charging, the MB-SMF, and the SMF for the PDRs that receive MBS data from an MB-UPF, provisions URRs that measure the volume, neither the time nor events, and that have no volume, time or event quota. -/
abbrev mbsUsageIsVolumeOnly : Rule (GoalSeen [.mbsUsage]) where
  sources := [⟨"29.244", "5.34.2.5"⟩, ⟨"29.244", "5.34.3.4"⟩]
  strength := .must
  actors := ["MB-SMF", "SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => !(urrsOf x.after p).isEmpty && (urrsOf x.after p).all fun u => measures u.elements 2 && !measures u.elements 1 && !measures u.elements 3 && ![73, 74, 148].any u.elements.has) = true
  respected := wished .mbsUsage [1] [] [pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, urrId 1], far 1 1, urr 1 2 [2, 0, 0]] (on := [.n4mb])
  broken := wished .mbsUsage [1] [] [pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, urrId 1], far 1 1, urr 1 2 [2, 0, 0] [ie 73 (volume 9)]] (on := [.n4mb])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsUsageIsVolumeOnly.watch : Watch mbsUsageIsVolumeOnly where read := observe (goalsSeen [.mbsUsage])

/-- An SMF that supports MBS charging may have the UPF measure and report the volume of the multicast MBS data sent to a PDU session, with URRs for the PDRs that receive them. -/
abbrev multicastUsageMayBeMeasured : Rule (GoalSeen [.multicastUsage]) where
  sources := [⟨"29.244", "5.34.3.4"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachUrr (measures · 2) = true
  respected := wished .multicastUsage [1] [] [pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1, urrId 1], far 1 2, urr 1 2 [2, 0, 0]]
  broken := wished .multicastUsage [1] [] [pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastUsageMayBeMeasured.watch : Watch multicastUsageMayBeMeasured where read := observe (goalsSeen [.multicastUsage])

/-- An MB-SMF with MBS charging supports the charging of MBS sessions. -/
abbrev mbSmfSupportsSessionCharging : Rule (Handling [.supportsSessionCharging]) where
  sources := [⟨"29.244", "5.34.2.5"⟩]
  strength := .must
  actors := ["MB-SMF", "CP function"]
  applies x := .mbsChargingSupported ∈ x.known
  demands x := x.done = true
  respected := ⟨.supportsSessionCharging, [.mbsChargingSupported], true⟩
  broken := ⟨.supportsSessionCharging, [.mbsChargingSupported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfSupportsSessionCharging.watch : Watch mbSmfSupportsSessionCharging where read := observe (handlings [.supportsSessionCharging])

end FiveG.Pfcp
