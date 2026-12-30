import FiveG.Pfcp.RuleScenarios

/-! How the rules of the clauses 5.32 to 5.43 of 29.244 read what a CP function wants, and how their examples are written. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Reading -/

/-- The table has a row for this deed whose circumstances are all known. -/
def Handling.due {deeds : List RuleDeed} (x : Handling deeds) (table : List (RuleDeed × List Circumstance)) : Bool := table.any fun t => t.1 == x.deed && t.2.all x.known.contains
/-- There are PDRs concerned, all for the uplink, or all for the downlink, and each satisfies `f`. -/
def GoalSeen.eachUplink {goals : List RuleGoal} (x : GoalSeen goals) (f : SessionRule → Bool) : Bool := x.eachPdr fun p => sideOf p == some 0 && f p
def GoalSeen.eachDownlink {goals : List RuleGoal} (x : GoalSeen goals) (f : SessionRule → Bool) : Bool := x.eachPdr fun p => (sideOf p == some 1 || sideOf p == some 2) && f p
/-- The PDR with this ID. -/
def GoalSeen.pdrOf {goals : List RuleGoal} (x : GoalSeen goals) (id : Nat) : Option SessionRule := ruleWith x.after 1 id
/-- An IP Address and Port Number Replacement of the FAR has one of these flags, and gives this address, port or both. -/
def replaces (far : SessionRule) (flags : List Nat) (value : Octets) : Bool := !value.isEmpty && ((forwardingOf far).contents 293).any fun o => flags.any (bitOf o 1) && value.length < o.length && o.drop (o.length - value.length) == value
/-- It gives an IP address or a port as the destination. -/
def changesTheDestination (far : SessionRule) : Bool := ((forwardingOf far).contents 293).any fun o => [1, 2, 3].any (bitOf o 1)
/-- The octets TOS or Traffic Class that the SDF Filters of a PDR detect. -/
def filterTosIn (rules : List SessionRule) (pdr : SessionRule) : Octets := ((detection rules pdr).contents 23).filterMap fun o => (filterTos o).bind (·.head?)
/-- Whether a bit of the first octet of the value is set. -/
def GoalSeen.wishes {goals : List RuleGoal} (x : GoalSeen goals) (b : Nat) : Bool := bitOf x.value 1 b
/-- The control information of this type in the SRRs that the session has after the request. -/
def GoalSeen.controls {goals : List RuleGoal} (x : GoalSeen goals) (type : Nat) : List Elements := (x.after.filter (·.kind == 212)).flatMap fun r => (r.elements.contents type).map elementsOf
/-- Each of these QoS flows is named by a control information of this type that satisfies `f`. -/
def GoalSeen.eachFlow {goals : List RuleGoal} (x : GoalSeen goals) (type : Nat) (f : Elements → Bool) : Bool := !x.ids.isEmpty && x.ids.all fun i => (x.controls type).any fun c => (c.contents 124).any (fun q => number q == i) && f c
/-- The features of the UP function of which one is needed for this; `[]`: none in the clauses 5.33 to 5.39. -/
def RequestOption.needs : RequestOption → List UpFeature
  | .n6Tunnel => [.n6Tunnels]
  | .mappedAddress => [.mappedAddresses]
  | .dscpToPpi => [.pagingPolicyControl]
  | .l4sMark => [.l4sMarking]
  | .pduSetMark => [.pduSets]
  | .burstEndMark => [.jitterMeasurement]
  | .n6Jitter => [.jitterMeasurement]
  | .burstSizeMark => [.dynamicTraffic]
  | .nextBurstMark => [.dynamicTraffic]
  | .expeditedTransfer => [.dynamicTraffic]
  | .mediaFlows => [.multiplexedMedia]
  | .moqControl => [.moqRelay]
  | .proxyConnection => [.connectUdp, .udpOption]
  | .mediaInUdpOption => [.udpOption]
  | .packetDelay => [.qosFlowMonitoring]
  | .congestion => [.congestionMonitoring]
  | .dataRate => [.rateMonitoring]
  | .availableBitrate => [.bitrateMonitoring]
  | .directReports => [.directReporting]
  | .multicastData => [.multicastDelivery]
  | .mbsUsage => [.mbsCharging]
  | .ppiMapping => [.pagingPolicyControl]
  | .ppiFlows => [.pagingPolicyControl]
  | _ => []

/-- A response of a UP function that accepts a request to establish or modify a session, with this request.
From: 29.244 5.34.2.2, 29.244 5.34.3.2, 29.244 5.38.7.2 -/
structure SessionAccepted where
  request : Elements
  answer : Elements
deriving DecidableEq
def sessionsAccepted (s : PfcpStep) : List SessionAccepted := match s.happens with
  | .passes m (some q) => if (m.message.is .sessionEstablishmentResponse || m.message.is .sessionModificationResponse) && m.message.cause == some 1 then [⟨q.message.all, m.message.all⟩] else []
  | _ => []
/-- The elements of this type in the elements of these types. -/
def Elements.within (l : Elements) (outside : List Nat) (type : Nat) : List Octets := outside.flatMap fun t => (l.contents t).flatMap fun o => (elementsOf o).contents type
/-- What is asked for in the PDI of the PDRs that a request creates, and in its Traffic Endpoints. -/
def askedInPdrs (request : Elements) (type : Nat) : List Octets := ((request.contents 1).flatMap fun o => ((elementsOf o).inside 2).contents type) ++ request.within [127] type

/-! ## Writing examples -/

/-- A CP function has asked for these rules when it established the session, and then for `later`, if this is there, in a modification; with that it wants this. -/
def wished {goals : List RuleGoal} (goal : RuleGoal) (ids : List Nat) (value : Octets) (first : List Octets) (later : Option (List Octets) := none) (on : List Interface := [.n4]) (up : Octets := allUpFeatures) : GoalSeen goals :=
  let created := elementsOf first.flatten; let old := rulesAfter [] created
  match later with
  | none => ⟨goal, ids, value, true, on, up, created, [], old⟩
  | some l => let changes := elementsOf l.flatten; ⟨goal, ids, value, false, on, up, changes, old, rulesAfter old changes⟩
/-- The same for something optional in the request. -/
def offered {options : List RequestOption} (option : RequestOption) (first : List Octets) (later : Option (List Octets) := none) (on : List Interface := [.n4]) (up : Octets := allUpFeatures) : RequestOptionTaken options :=
  let created := elementsOf first.flatten; let old := rulesAfter [] created
  let x : SessionAsked := match later with
    | none => ⟨true, on, some up, created, [], old⟩
    | some l => let changes := elementsOf l.flatten; ⟨false, on, some up, changes, old, rulesAfter old changes⟩
  ⟨option, option.taken x, x⟩

end FiveG.Pfcp
