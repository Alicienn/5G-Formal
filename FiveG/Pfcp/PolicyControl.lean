import FiveG.Pfcp.DetectionRules
import FiveG.Pfcp.UsageReports
import FiveG.Pfcp.UsageRules

/-! Policy and charging control: service detection and bearer or QoS flow binding, gating, QoS control, marking, usage monitoring, traffic redirection and steering (29.244 5.4.2 to 5.4.8, 5.4.12). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Service detection and binding -/

/-- The elements that describe a service data flow or an application: SDF Filter, Application ID, Ethernet Packet Filter. -/
def describesTraffic (l : Elements) : Bool := l.any fun e => [23, 24, 132].contains e.1

/-- Service detection is controlled by configuring the PDI of PDRs so that it matches the intended service data flows or application. -/
abbrev serviceIsDetectedByThePdi : Rule (GoalSeen [.serviceDetection]) where
  sources := [⟨"29.244", "5.4.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => describesTraffic (detection x.after p)) = true
  respected := { goal := .serviceDetection, ids := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1])]⟩] }
  broken := { goal := .serviceDetection, ids := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceIsDetectedByThePdi.watch : Watch serviceIsDetectedByThePdi where read := observe (goalsSeen [.serviceDetection])

/-- The F-TEID downstream that is wanted; in 5GC, it comes after the QFI. -/
def GoalSeen.tunnel {goals : List RuleGoal} (x : GoalSeen goals) : Octets := if x.goal == .flowMapping then x.value.drop 1 else x.value

/-- Downlink traffic is mapped to a bearer in EPC, and to a QoS flow in 5GC, by FARs associated with the downlink PDRs that forward the packets to the bearer or GTP-U tunnel downstream; in 5GC, also by QERs with the QFI of the QoS flow. -/
abbrev downlinkIsMappedByItsFar : Rule (GoalSeen [.bearerMapping, .flowMapping]) where
  sources := [⟨"29.244", "5.4.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachFar (fun f => acts f 1 2 && ((forwardingOf f).first 84).any fun o => o.drop 2 == x.tunnel) = true ∧ (x.goal = .flowMapping → x.eachQer (fun q => q.first 124 == some (x.value.take 1)) = true)
  respected := { goal := .flowMapping, ids := [1], value := [5, 0, 0, 0, 9, 10, 0, 0, 1], after := [⟨1, 1, [(108, [0, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 9, 10, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (124, [5])]⟩] }
  broken := { goal := .bearerMapping, ids := [1], value := [0, 0, 0, 9, 10, 0, 0, 1], on := [.sxb], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 8, 10, 0, 0, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkIsMappedByItsFar.watch : Watch downlinkIsMappedByItsFar where read := observe (goalsSeen [.bearerMapping, .flowMapping])

/-- Uplink bearer binding, in EPC, and uplink QoS flow binding, in 5GC, are verified by uplink PDRs whose Packet Detection Information has the local F-TEID, the UE IP address, SDF filters or the Application ID, and in 5GC the QFI of the QoS flow. -/
abbrev uplinkBindingIsVerified : Rule (GoalSeen [.bearerVerified, .flowVerified]) where
  sources := [⟨"29.244", "5.4.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => sideOf p == some 0 && let d := detection x.after p; d.has 21 && d.has 93 && (d.has 23 || d.has 24) && (x.goal != .flowVerified || (d.contents 124).contains x.value)) = true
  respected := { goal := .flowVerified, ids := [1], value := [5], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [1, 0, 0, 0, 1, 10, 0, 0, 2] ++ ie 93 [2, 10, 45, 0, 2] ++ ie 24 [97] ++ ie 124 [5])]⟩] }
  broken := { goal := .flowVerified, ids := [1], value := [5], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [1, 0, 0, 0, 1, 10, 0, 0, 2] ++ ie 93 [2, 10, 45, 0, 2] ++ ie 24 [97])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkBindingIsVerified.watch : Watch uplinkBindingIsVerified where read := observe (goalsSeen [.bearerVerified, .flowVerified])

/-! ## Gating -/

/-- The CP function controls gating with a QER, associated to the PDRs for the traffic, that has the Gate Status wanted. -/
abbrev gatingNeedsAGateStatus : Rule (GoalSeen [.gating]) where
  sources := [⟨"29.244", "5.4.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachQer (fun q => q.first 25 == some x.value) = true
  respected := { goal := .gating, ids := [1], value := [5], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [5])]⟩] }
  broken := { goal := .gating, ids := [1], value := [5], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatingNeedsAGateStatus.watch : Watch gatingNeedsAGateStatus where read := observe (goalsSeen [.gating])

/-- Whether traffic is uplink, by the Source Interface of the PDR and the Destination Interface of the FAR: from Access uplink, to Access downlink; from Core or SGi-LAN downlink, to them uplink. `none`: they do not tell, or do not agree. -/
def isUplink (source : Nat) (destination : Option Nat) : Option Bool :=
  if source = 0 then (if destination = some 0 then none else some true)
  else if destination = some 0 then some false
  else if source = 3 then (if destination = some 1 ∨ destination = some 2 then some true else none)
  else if source = 1 ∧ destination ≠ some 1 ∧ destination ≠ some 2 then some false else none
def gatesUsed (s : PfcpStep) : List GateUsed := match s.happens with
  | .acts _ (.usesGate x) => [x]
  | _ => []
/-- The gate for this direction is closed: the uplink gate is in bits 3 and 4 of the Gate Status, the downlink one in bits 1 and 2; 0 is open. -/
def gateClosed (uplink : Bool) (gate : Octets) : Bool := if uplink then bitOf gate 1 3 || bitOf gate 1 4 else bitOf gate 1 1 || bitOf gate 1 2

/-- The UP function tells uplink from downlink by the Source Interface of the PDR or the Destination Interface of the FAR, and applies the gate for this direction. It discards the packets of a PDR if at least one of its QERs has this gate closed; when it is open, the packets are allowed to be forwarded. -/
abbrev closedGateDiscards : Rule GateUsed where
  sources := [⟨"29.244", "5.4.3"⟩, ⟨"23.501", "5.8.5.4"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := (isUplink x.source x.destination).isSome = true
  demands x := ∀ u ∈ isUplink x.source x.destination, x.discarded = x.gates.any (gateClosed u)
  respected := ⟨0, some 1, [[0], [4]], true⟩
  broken := ⟨1, some 0, [[0], [1]], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def closedGateDiscards.watch : Watch closedGateDiscards where read := observe gatesUsed

/-! ## QoS control -/

/-- The PDRs to which one QER is to be associated: all those of the session, or the ones concerned. -/
def GoalSeen.together {goals : List RuleGoal} (x : GoalSeen goals) : List SessionRule := if x.goal == .sessionQos then pdrsIn x.after else x.ids.filterMap (ruleWith x.after 1)

/-- For QoS enforcement at the level of the session, the CP function creates a QER and associates it to all the PDRs of the session. For a service data flow, an application, or an aggregate of service data flows with the same GBR QCI or QFI, it associates the QER to all the PDRs that belong to them. -/
abbrev oneQerServesTheWholeAggregate : Rule (GoalSeen [.sessionQos, .sharedQos]) where
  sources := [⟨"29.244", "5.4.4"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.together ≠ [] ∧ x.ids.all (fun i => (ruleWith x.after 1 i).isSome) = true ∧ ∃ q ∈ x.after, q.kind = 7 ∧ ∀ p ∈ x.together, (p.elements.contents 109).any (number · == q.id) = true
  respected := { goal := .sessionQos, ids := [1, 2], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨1, 2, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { goal := .sharedQos, ids := [1, 2], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨1, 2, []⟩, ⟨7, 1, [(25, [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneQerServesTheWholeAggregate.watch : Watch oneQerServesTheWholeAggregate where read := observe (goalsSeen [.sessionQos, .sharedQos])

/-- The same QER may be associated to uplink and downlink PDRs. -/
abbrev qerMayServeBothDirections : Rule SessionAsked where
  sources := [⟨"29.244", "5.4.4"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.after.any (·.kind == 7) = true
  demands x := someTwo (fun a b => sideOf a != sideOf b && (a.elements.contents 109).any (b.elements.contents 109).contains) (pdrsIn x.after) = true
  respected := { after := [⟨1, 1, [(2, ie 20 [0]), (109, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { after := [⟨1, 1, [(2, ie 20 [0]), (109, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qerMayServeBothDirections.watch : Watch qerMayServeBothDirections where read := observe sessionsAsked

def ratesUsed (s : PfcpStep) : List RateUsed := match s.happens with
  | .acts _ (.usesRate x) => [x]
  | _ => []

/-- The UP function tells uplink from downlink by the Source Interface of the PDR or the Destination Interface of the FAR, and enforces the QoS for this direction. -/
abbrev rateOfTheDirectionIsEnforced : Rule RateUsed where
  sources := [⟨"29.244", "5.4.4"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := (isUplink x.source x.destination).isSome = true
  demands x := ∀ u ∈ isUplink x.source x.destination, x.enforced = if u then x.uplink else x.downlink
  respected := ⟨0, some 1, 100, 200, 100⟩
  broken := ⟨1, some 0, 100, 200, 100⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateOfTheDirectionIsEnforced.watch : Watch rateOfTheDirectionIsEnforced where read := observe ratesUsed

def precedencesMapped (s : PfcpStep) : List PrecedencesMapped := match s.happens with
  | .acts _ (.mapsPrecedences x) => [x]
  | _ => []

/-- The CP function maps the precedence of a PCC rule to the precedence of the PDRs for its service data flows, so that their order is the same. -/
abbrev precedenceFollowsThePccRule : Rule PrecedencesMapped where
  sources := [⟨"29.244", "5.4.4"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := ∀ a ∈ x.pairs, ∀ b ∈ x.pairs, a.getD 0 0 < b.getD 0 0 → a.getD 1 0 < b.getD 1 0
  respected := ⟨[[1, 100], [2, 200]]⟩
  broken := ⟨[[1, 200], [2, 100]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceFollowsThePccRule.watch : Watch precedenceFollowsThePccRule where read := observe precedencesMapped

/-! ## Marking of downlink flows -/

/-- The TDF-C has downlink application traffic marked with a DSCP, and the PGW-C downlink traffic with a Service Class Indicator, by a QER associated to the PDR for this traffic, with the ToS or Traffic Class, or the Service Class Indicator, in the DL Flow Level Marking. -/
abbrev downlinkMarkingHasItsQer : Rule (GoalSeen [.applicationMarking, .serviceClassMarking]) where
  sources := [⟨"29.244", "5.4.5"⟩, ⟨"29.244", "5.4.12"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.eachQer (fun q => q.bit 97 (if x.goal == .applicationMarking then 1 else 2) && (q.first 97).any fun o => ((o.drop (if x.goal == .serviceClassMarking && bitOf o 1 1 then 3 else 1)).take 2) == x.value) = true
  respected := { goal := .applicationMarking, ids := [1], value := [40, 252], on := [.sxc], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (97, [1, 40, 252])]⟩] }
  broken := { goal := .serviceClassMarking, ids := [1], value := [1, 7], on := [.sxb], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (97, [1, 40, 252])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkMarkingHasItsQer.watch : Watch downlinkMarkingHasItsQer where read := observe (goalsSeen [.applicationMarking, .serviceClassMarking])

/-- The TDF-C and the PGW-C may stop this marking during the PFCP session, by removing the QER, or the DL Flow Level Marking from it. -/
abbrev downlinkMarkingMayBeStopped : Rule (GoalSeen [.noFlowMarking]) where
  sources := [⟨"29.244", "5.4.5"⟩, ⟨"29.244", "5.4.12"⟩]
  strength := .may
  actors := ["CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ ∀ i ∈ x.ids, ∀ p ∈ ruleWith x.after 1 i, ∀ q ∈ qersOf x.after p, q.elements.has 97 = false
  respected := { goal := .noFlowMarking, ids := [1], on := [.sxc], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { goal := .noFlowMarking, ids := [1], on := [.sxc], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (97, [1, 40, 252])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkMarkingMayBeStopped.watch : Watch downlinkMarkingMayBeStopped where read := observe (goalsSeen [.noFlowMarking])

/-- The TDF-U marks the downlink application traffic with the DSCP, and the PGW-U sends the downlink packets with the GTP-U Service Class Indicator Extension Header, as long as this marking is provisioned, and stop when it is removed. -/
abbrev downlinkIsMarkedWhileAsked : Rule (Handling [.marksTheDscp, .addsTheServiceClass]) where
  sources := [⟨"29.244", "5.4.5"⟩, ⟨"29.244", "5.4.12"⟩]
  strength := .must
  actors := ["UP function", "PGW-U", "TDF-U"]
  applies _ := True
  demands x := x.done = true ↔ .markingProvisioned ∈ x.known
  respected := ⟨.marksTheDscp, [.markingProvisioned], true⟩
  broken := ⟨.addsTheServiceClass, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkIsMarkedWhileAsked.watch : Watch downlinkIsMarkedWhileAsked where read := observe (handlings [.marksTheDscp, .addsTheServiceClass])

/-- When a tunnelling protocol is used between the TDF-U and the PGW-U, the DSCP for the detection of the service data flow is in the inner IP header. -/
abbrev dscpIsInTheInnerHeader : Rule (Handling [.marksTheInnerHeader]) where
  sources := [⟨"29.244", "5.4.5"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := .tunnelled ∈ x.known
  demands x := x.done = true
  respected := ⟨.marksTheInnerHeader, [.tunnelled], true⟩
  broken := ⟨.marksTheInnerHeader, [.tunnelled], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dscpIsInTheInnerHeader.watch : Watch dscpIsInTheInnerHeader where read := observe (handlings [.marksTheInnerHeader])

/-- The ToS or Traffic Class, with its mask, of an SDF Filter. -/
def filterTos (o : Octets) : Option Octets := if !bitOf o 1 2 then none else some (((o.drop 2).drop (if bitOf o 1 1 then 2 + number ((o.drop 2).take 2) else 0)).take 2)

/-- For policy and charging control in the downlink of an application that the TDF detects, the PGW-C configures a PDR whose PDI has an SDF Filter with the DSCP of this application. -/
abbrev markedTrafficIsFoundByItsDscp : Rule (GoalSeen [.markedTraffic]) where
  sources := [⟨"29.244", "5.4.5"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => ((detection x.after p).contents 23).any fun o => filterTos o == some x.value) = true
  respected := { goal := .markedTraffic, ids := [1], value := [40, 252], on := [.sxb], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 23 [2, 0, 40, 252])]⟩] }
  broken := { goal := .markedTraffic, ids := [1], value := [40, 252], on := [.sxb], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 23 [2, 0, 41, 252])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markedTrafficIsFoundByItsDscp.watch : Watch markedTrafficIsFoundByItsDscp where read := observe (goalsSeen [.markedTraffic])

/-! ## Usage by key -/

/-- For usage monitoring and for charging, the CP function creates a URR for the monitoring key or charging key, and associates it to all the PDRs whose usage counts for this key: those of the session, possibly without the PDRs of service data flows or applications that are excluded, or those of a bearer, of an individual or a group of service data flows or applications. -/
abbrev keyHasItsUrrOnAllItsPdrs : Rule (GoalSeen [.usagePerKey]) where
  sources := [⟨"29.244", "5.4.6"⟩, ⟨"29.244", "5.4.10"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => (urrsOf x.after p).any fun u => u.id == number x.value) = true
  respected := { goal := .usagePerKey, ids := [1, 2], value := [0, 0, 0, 1], after := [⟨1, 1, [(81, [0, 0, 0, 1])]⟩, ⟨1, 2, [(81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2])]⟩] }
  broken := { goal := .usagePerKey, ids := [1, 2], value := [0, 0, 0, 1], after := [⟨1, 1, [(81, [0, 0, 0, 1])]⟩, ⟨1, 2, []⟩, ⟨6, 1, [(62, [2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyHasItsUrrOnAllItsPdrs.watch : Watch keyHasItsUrrOnAllItsPdrs where read := observe (goalsSeen [.usagePerKey])

def keysMeasured (s : PfcpStep) : List KeysMeasured := match s.happens with
  | .acts _ (.measuresKeys x) => [x]
  | _ => []

/-- The CP function creates a URR for each monitoring key and for each charging key, taken alone, with a Service ID, or with a sponsor and the provider of its application: no URR serves two of them. -/
abbrev eachKeyHasAUrr : Rule KeysMeasured where
  sources := [⟨"29.244", "5.4.6"⟩, ⟨"29.244", "5.4.10"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := ∀ a ∈ x.keys, ∀ b ∈ x.keys, a.getD 1 0 = b.getD 1 0 → a.getD 0 0 = b.getD 0 0
  respected := ⟨[[1, 1], [2, 2]]⟩
  broken := ⟨[[1, 1], [2, 1]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachKeyHasAUrr.watch : Watch eachKeyHasAUrr where read := observe keysMeasured

/-! ## Traffic redirection -/

/-- To have traffic redirected, the CP function associates a FAR to its PDRs. For a redirect destination that the CP function provides, the FAR has the Redirect Information; for HTTP traffic, the address type is URL and the Destination Interface is Access. For a destination that is preconfigured in the UP function, it has the Forwarding Policy with the identifier of the policy to apply. -/
abbrev redirectionHasItsFar : Rule (GoalSeen [.httpRedirection, .otherRedirection, .configuredRedirection]) where
  sources := [⟨"29.244", "5.4.7"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachFar (fun f => let p := forwardingOf f; if x.goal == .configuredRedirection then p.first 41 == some x.value else p.has 38 && (x.goal != .httpRedirection || (p.first 38).any (lowBits · == 2) && destinationOf f == some 0)) = true
  respected := { goal := .httpRedirection, ids := [1], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 38 [2, 0, 1, 97])]⟩] }
  broken := { goal := .httpRedirection, ids := [1], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 38 [2, 0, 1, 97])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionHasItsFar.watch : Watch redirectionHasItsFar where read := observe (goalsSeen [.httpRedirection, .otherRedirection, .configuredRedirection])

/-- For other types of traffic redirection than the one of HTTP, the Destination Interface of the FAR may be Core. -/
abbrev otherRedirectionMayGoToCore : Rule (GoalSeen [.otherRedirection]) where
  sources := [⟨"29.244", "5.4.7"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachFar (fun f => destinationOf f == some 1) = true
  respected := { goal := .otherRedirection, ids := [1], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 38 [0, 0, 1, 97])]⟩] }
  broken := { goal := .otherRedirection, ids := [1], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [2] ++ ie 38 [0, 0, 1, 97])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRedirectionMayGoToCore.watch : Watch otherRedirectionMayGoToCore where read := observe (goalsSeen [.otherRedirection])

/-- The UP function enforces the traffic redirection, and a redirect destination that the CP function gives prevails over one that is preconfigured. If traffic that the UP function can support may be subject to redirection, it supports the enforcement. -/
abbrev redirectionIsEnforced : Rule (Handling [.enforcesTheRedirection, .takesTheGivenDestination, .supportsTheRedirection]) where
  sources := [⟨"29.244", "5.4.7"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.deed = .supportsTheRedirection → .redirectionNeeded ∈ x.known
  demands x := x.done = true
  respected := ⟨.supportsTheRedirection, [.redirectionNeeded], true⟩
  broken := ⟨.takesTheGivenDestination, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionIsEnforced.watch : Watch redirectionIsEnforced where read := observe (handlings [.enforcesTheRedirection, .takesTheGivenDestination, .supportsTheRedirection])

/-! ## Traffic steering -/

/-- The destination address of an outer IP or UDP/IP header, without GTP-U, that a FAR adds: the first octets after the description. -/
def addsHeaderTo (far : SessionRule) (address : Octets) : Bool := ((forwardingOf far).first 84).any fun o => [3, 4, 5, 6].any (bitOf o 1) && !bitOf o 1 1 && !bitOf o 1 2 && (o.drop 2).take address.length == address

/-- To steer traffic towards SGi-LAN, N6-LAN or N6, the CP function associates to its PDRs a FAR with a Forwarding Policy whose identifier is the Traffic Steering Policy Identifier, or, over N4 only, a FAR with an Outer Header Creation that has the destination IP address. -/
abbrev steeringHasItsFar : Rule (GoalSeen [.steeringByPolicy, .steeringByAddress]) where
  sources := [⟨"29.244", "5.4.8"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachFar (fun f => if x.goal == .steeringByPolicy then ((forwardingOf f).first 41).any fun o => o.drop 1 == x.value else addsHeaderTo f x.value) = true ∧ (x.goal = .steeringByAddress → x.epc = false)
  respected := { goal := .steeringByAddress, ids := [1], value := [10, 9, 0, 1], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 84 [16, 0, 10, 9, 0, 1])]⟩] }
  broken := { goal := .steeringByPolicy, ids := [1], value := [97, 98], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [2] ++ ie 41 [2, 97, 99])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringHasItsFar.watch : Watch steeringHasItsFar where read := observe (goalsSeen [.steeringByPolicy, .steeringByAddress])

/-- The UP function does what is necessary to enforce the forwarding policy to which the CP function refers, and tells the packets that come from the (S)Gi-LAN or N6-LAN by its local configuration. -/
abbrev steeringIsEnforced : Rule (Handling [.enforcesThePolicy, .tellsTheServiceLanTraffic]) where
  sources := [⟨"29.244", "5.4.8"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.enforcesThePolicy, [], true⟩
  broken := ⟨.tellsTheServiceLanTraffic, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringIsEnforced.watch : Watch steeringIsEnforced where read := observe (handlings [.enforcesThePolicy, .tellsTheServiceLanTraffic])

/-- The CP function controls the traffic that the UP function receives from the (S)Gi-LAN or N6-LAN with PDRs whose Source Interface is SGi-LAN/N6-LAN. -/
abbrev serviceLanTrafficHasItsSource : Rule (GoalSeen [.fromServiceLan]) where
  sources := [⟨"29.244", "5.4.8"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => sideOf p == some 2) = true
  respected := { goal := .fromServiceLan, ids := [1], after := [⟨1, 1, [(2, ie 20 [2])]⟩] }
  broken := { goal := .fromServiceLan, ids := [1], after := [⟨1, 1, [(2, ie 20 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceLanTrafficHasItsSource.watch : Watch serviceLanTrafficHasItsSource where read := observe (goalsSeen [.fromServiceLan])

end FiveG.Pfcp
