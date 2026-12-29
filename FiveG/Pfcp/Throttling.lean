import FiveG.Pfcp.ControlInformation

/-! What an overload changes in the messages: throttling, and message priority (29.244 6.2.4.2, 6.2.4.4, 6.2.4.5). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## The overloaded UP function -/

/-- A UP function that has overload control, when it has had time to signal its state. `overloaded`: it is in overload. `requested`: the last reduction that it asked for.
From: 29.244 6.2.4.4.2.1 -/
structure ReductionRequest where
  overloaded : Bool
  requested : Option Nat
deriving DecidableEq
def reductionRequests (s : PfcpStep) : List ReductionRequest := match s.happens with
  | .acts n .settled => let x := s.before.node n
    if x.config.any (fun c => c.side == .up && c.overloadControl) then x.overload.toList.map fun o => ⟨o == .present, (x.generated.get? (informationKey .overload [])).map (·.metric)⟩ else []
  | _ => []

/-- An overloaded UP function asks its peers to reduce the requests that they send, with an Overload Reduction Metric that is not 0. -/
abbrev overloadedAsksForReduction : Rule ReductionRequest where
  sources := [⟨"29.244", "6.2.4.4.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.overloaded = true
  demands x := ∃ m ∈ x.requested, 0 < m
  respected := ⟨true, some 30⟩
  broken := ⟨true, some 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadedAsksForReduction.watch : Watch overloadedAsksForReduction where read := observe reductionRequests

/-- Whether an overloaded UP function adjusts periodically the reduction that it asks for.
From: 29.244 6.2.4.4.2.1 -/
structure ReductionAdjusted where
  overloaded : Bool
  periodically : Bool
deriving DecidableEq
def reductionsAdjusted (s : PfcpStep) : List ReductionAdjusted := match s.happens with
  | .acts n (.adjustsReduction b) => (s.before.node n).overload.toList.map fun o => ⟨o == .present, b⟩
  | _ => []

/-- The overloaded UP function should adjust periodically the reduction that it asks for. -/
abbrev reductionIsAdjusted : Rule ReductionAdjusted where
  sources := [⟨"29.244", "6.2.4.4.2.1"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := x.overloaded = true
  demands x := x.periodically = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reductionIsAdjusted.watch : Watch reductionIsAdjusted where read := observe reductionsAdjusted

/-! ## The CP function that throttles -/

/-- What a CP function did over some time in which one Overload Reduction Metric of a peer was in force. `wouldSend`: the messages that it would have sent to the peer. `notSent`: those of them that it did not send.
From: 29.244 6.2.4.4.1, 29.244 6.2.4.4.2.1 -/
structure ReductionApplied where
  metric : Nat
  wouldSend : Nat
  notSent : Nat
deriving DecidableEq
def reductionsApplied (s : PfcpStep) : List ReductionApplied := match s.happens with
  | .acts n (.reduces p a b) => ((s.before.toldBy p n).held.get? (informationKey .overload [])).toList.filterMap fun h => if h.validAt s.time then some ⟨h.information.metric, a, b⟩ else none
  | _ => []

/-- The CP function reduces the number of requests that it sends by the percentage that the peer asks for: as near as whole messages allow. -/
abbrev reducesAsRequested : Rule ReductionApplied where
  sources := [⟨"29.244", "6.2.4.4.1"⟩, ⟨"29.244", "6.2.4.4.2.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := 0 < x.metric
  demands x := 100 * x.notSent < x.metric * x.wouldSend + 100 ∧ x.metric * x.wouldSend < 100 * x.notSent + 100
  respected := ⟨10, 50, 5⟩
  broken := ⟨10, 50, 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reducesAsRequested.watch : Watch reducesAsRequested where read := observe reductionsApplied

/-- Whether a CP function that throttles uses the algorithm Loss. `overloadControl`: it supports overload control.
From: 29.244 6.2.4.4.1 -/
structure AlgorithmUsed where
  overloadControl : Bool
  loss : Bool
deriving DecidableEq
def algorithmsUsed (s : PfcpStep) : List AlgorithmUsed := match s.happens with
  | .acts n (.throttlesWithLoss b) => (s.before.node n).config.toList.map fun c => ⟨c.overloadControl, b⟩
  | _ => []

/-- A CP function that supports overload control throttles messages with the algorithm Loss. -/
abbrev lossIsUsed : Rule AlgorithmUsed where
  sources := [⟨"29.244", "6.2.4.4.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.overloadControl = true
  demands x := x.loss = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossIsUsed.watch : Watch lossIsUsed where read := observe algorithmsUsed

def throttledMessages (s : PfcpStep) : List ThrottledMessage := match s.happens with
  | .acts _ (.throttles x) => [x]
  | _ => []

/-- Message throttling applies to requests, and not to responses. -/
abbrev onlyRequestsAreThrottled : Rule ThrottledMessage where
  sources := [⟨"29.244", "6.2.4.4.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.request = true
  respected := { }
  broken := { request := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyRequestsAreThrottled.watch : Watch onlyRequestsAreThrottled where read := observe throttledMessages

/-- A request that is throttled goes to an alternate destination, if possible, or fails and is treated as if the UP function had rejected it. -/
abbrev throttledRequestsAreRedirectedOrFail : Rule ThrottledMessage where
  sources := [⟨"29.244", "6.2.4.4.2.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.request = true
  demands x := x.fate = .redirected ∧ x.alternative = true ∨ x.fate = .failedAsRejected
  respected := { }
  broken := { fate := .neither }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def throttledRequestsAreRedirectedOrFail.watch : Watch throttledRequestsAreRedirectedOrFail where read := observe throttledMessages

/-- Where the requirements and the policy that apply make priority traffic and emergencies the last to be throttled, their requests are throttled only if the reduction cannot be achieved without that. -/
abbrev priorityTrafficIsLast : Rule ThrottledMessage where
  sources := [⟨"29.244", "6.2.4.5.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.request = true ∧ x.related ∈ [.priority, .emergency] ∧ x.sparedByPolicy = true
  demands x := x.reachableWithout = false
  respected := { related := .emergency, reachableWithout := false }
  broken := { related := .emergency, reachableWithout := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityTrafficIsLast.watch : Watch priorityTrafficIsLast where read := observe throttledMessages

/-- For other types of sessions, messages of low priority should be considered for throttling before the others. -/
abbrev lowPriorityIsFirst : Rule ThrottledMessage where
  sources := [⟨"29.244", "6.2.4.5.1"⟩]
  strength := .should
  actors := ["CP function"]
  applies x := x.related = .other
  demands x := x.lowerPriorityKept = false
  respected := { }
  broken := { lowerPriorityKept := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowPriorityIsFirst.watch : Watch lowPriorityIsFirst where read := observe throttledMessages

/-- From what a node derives the relative priority of a message.
From: 29.244 6.2.4.5.1 -/
structure PriorityDerived where
  source : PrioritySource
  used : Bool
deriving DecidableEq
def prioritiesDerived (s : PfcpStep) : List PriorityDerived := match s.happens with
  | .acts _ (.derivesPriority x) => [⟨x, true⟩]
  | _ => []

/-- The relative priority of a message may be derived from that of its procedure, or from session parameters such as APN, QCI, ARP and Low Access Priority Indicator. -/
abbrev priorityMayBeDerivedFrom : Rule PriorityDerived where
  sources := [⟨"29.244", "6.2.4.5.1"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.source ∈ [.procedure, .apn, .qci, .arp, .lowAccessPriority]
  demands x := x.used = true
  respected := ⟨.arp, true⟩
  broken := ⟨.arp, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityMayBeDerivedFrom.watch : Watch priorityMayBeDerivedFrom where read := observe prioritiesDerived

/-- Whether overload control leaves room for a preferential treatment of some traffic.
From: 29.244 6.2.4.2 -/
structure TrafficSpared where
  traffic : Traffic
  preferential : Bool
deriving DecidableEq
def trafficSpared (s : PfcpStep) : List TrafficSpared := match s.happens with
  | .acts _ (.spares t b) => [⟨t, b⟩]
  | _ => []

/-- Overload control should continue to allow a preferential treatment of priority users (eMPS) and of emergency services. -/
abbrev priorityUsersKeepTheirTreatment : Rule TrafficSpared where
  sources := [⟨"29.244", "6.2.4.2"⟩]
  strength := .should
  actors := ["CP function", "UP function"]
  applies x := x.traffic ∈ [.priority, .emergency]
  demands x := x.preferential = true
  respected := ⟨.priority, true⟩
  broken := ⟨.priority, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityUsersKeepTheirTreatment.watch : Watch priorityUsersKeepTheirTreatment where read := observe trafficSpared

/-! ## The priority of messages -/

/-- Whether an overloaded node ranks the messages that come in, and on what basis; `none`: it does not.
From: 29.244 6.2.4.5.1, 29.244 6.2.4.5.2 -/
structure IncomingRanked where
  overloaded : Bool
  basis : Option IncomingBasis
deriving DecidableEq
def incomingRanked (s : PfcpStep) : List IncomingRanked := match s.happens with
  | .acts n (.prioritizes b) => (s.before.node n).overload.toList.map fun o => ⟨o == .present, some b⟩
  | _ => []

/-- An overloaded node may apply the schemes of message prioritization to incoming initial messages, or rank incoming messages by the priority in their PFCP header. -/
abbrev overloadedMayRankIncoming : Rule IncomingRanked where
  sources := [⟨"29.244", "6.2.4.5.1"⟩, ⟨"29.244", "6.2.4.5.2"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.overloaded = true
  demands x := x.basis ∈ [some .schemesForInitialMessages, some .headerPriority]
  respected := ⟨true, some .headerPriority⟩
  broken := ⟨true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadedMayRankIncoming.watch : Watch overloadedMayRankIncoming where read := observe incomingRanked

/-- A message that a node sends. `policy`: the operator wants the message priority to be used. `request`: the priority in the request, when the message is a response. `priority`: its own.
From: 29.244 6.2.4.5.2 -/
structure PrioritySent where
  policy : Option Bool := none
  isResponse : Bool := false
  request : Option Nat := none
  priority : Option Nat
deriving DecidableEq
/-- The priority in the header of a session related message; `none` when the MP flag is 0. -/
def Message.priority (m : Message) : Option Nat := if m.sFlag && m.mpFlag then some m.priorityBits else none
def prioritiesSent (s : PfcpStep) : List PrioritySent := match s.happens with
  | .passes m q => if m.message.sessionRelated then [⟨(s.before.node m.source).config.bind (·.headerPriority), q.isSome, q.bind (·.message.priority), m.message.priority⟩] else []
  | _ => []

/-- A PFCP entity sets the message priority or not according to the policy of the operator. -/
abbrev priorityIsUsedByPolicy : Rule PrioritySent where
  sources := [⟨"29.244", "6.2.4.5.2"⟩]
  strength := .must
  actors := ["PFCP entity", "CP function", "UP function"]
  applies x := x.policy.isSome = true
  demands x := x.policy = some x.priority.isSome
  respected := { policy := some true, isResponse := true, request := some 2, priority := some 2 }
  broken := { policy := some false, priority := some 2 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Node related messages have no priority in their header (7.2.2.2). -/
def priorityIsUsedByPolicy.watch : Watch priorityIsUsedByPolicy where read := observe prioritiesSent

/-- Where message priority is used, a response should have the priority of its request. -/
abbrev responseHasThePriorityOfItsRequest : Rule PrioritySent where
  sources := [⟨"29.244", "6.2.4.5.2"⟩]
  strength := .should
  actors := ["PFCP entity", "CP function", "UP function"]
  applies x := x.policy = some true ∧ x.isResponse = true ∧ x.request.isSome = true
  demands x := x.priority = x.request
  respected := { policy := some true, isResponse := true, request := some 2, priority := some 2 }
  broken := { policy := some true, isResponse := true, request := some 2, priority := some 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseHasThePriorityOfItsRequest.watch : Watch responseHasThePriorityOfItsRequest where read := observe prioritiesSent

/-- The Message Priority values that a node determines for two messages; 0 is the highest priority.
From: 29.244 6.2.4.5.2, 29.244 7.2.2.4.1 -/
structure MessagesRanked where
  policy : Bool
  traffic : Traffic
  priority : Nat
  otherTraffic : Traffic
  otherPriority : Nat
deriving DecidableEq
def usesPriority (s : PfcpStep) (n : String) : Bool := ((s.before.node n).config.bind (·.headerPriority)).getD false
def messagesRanked (s : PfcpStep) : List MessagesRanked := match s.happens with
  | .acts n (.ranks t p t' p') => [⟨usesPriority s n, t, p, t', p'⟩]
  | _ => []

/-- Where message priority is used, a request for priority traffic or an emergency gets a higher priority than the message of another session. -/
abbrev priorityTrafficRanksHighest : Rule MessagesRanked where
  sources := [⟨"29.244", "6.2.4.5.1"⟩, ⟨"29.244", "6.2.4.5.2"⟩]
  strength := .must
  actors := ["PFCP entity", "CP function", "UP function"]
  applies x := x.policy = true ∧ x.traffic ∈ [.priority, .emergency] ∧ x.otherTraffic = .other
  demands x := x.priority < x.otherPriority
  respected := ⟨true, .emergency, 0, .other, 5⟩
  broken := ⟨true, .emergency, 5, .other, 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityTrafficRanksHighest.watch : Watch priorityTrafficRanksHighest where read := observe messagesRanked

/-- A message that affects several bearers: their ARP priority levels, 1 for the highest, and the one from which the priority is determined.
From: 29.244 6.2.4.5.2 -/
structure BearersRanked where
  policy : Bool
  levels : List Nat
  considered : Nat
deriving DecidableEq
def bearersRanked (s : PfcpStep) : List BearersRanked := match s.happens with
  | .acts n (.ranksByBearer l u) => [⟨usesPriority s n, l, u⟩]
  | _ => []

/-- Where message priority is used, the priority of a message that affects several bearers should be determined from the highest priority ARP among them. -/
abbrev highestBearerCounts : Rule BearersRanked where
  sources := [⟨"29.244", "6.2.4.5.2"⟩]
  strength := .should
  actors := ["PFCP entity", "CP function", "UP function"]
  applies x := x.policy = true ∧ 2 ≤ x.levels.length
  demands x := x.considered ∈ x.levels ∧ ∀ l ∈ x.levels, x.considered ≤ l
  respected := ⟨true, [9, 2, 5], 2⟩
  broken := ⟨true, [9, 2, 5], 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def highestBearerCounts.watch : Watch highestBearerCounts where read := observe bearersRanked

/-- An incoming message without priority in its header, and the priority under which the receiver treats it. `ofRequest`: for a response, the priority sent in the request.
From: 29.244 6.2.4.5.2 -/
structure PriorityApplied where
  policy : Bool
  isRequest : Bool
  ofRequest : Option Nat := none
  default : Nat
  applied : Nat
deriving DecidableEq
def prioritiesApplied (s : PfcpStep) : List PriorityApplied := match s.happens with
  | .acts n (.appliesPriority p d) => (lastReceivedBy s n).toList.filterMap fun m => if m.message.priority.isSome || !m.message.sessionRelated then none else
      some ⟨usesPriority s n, m.message.responseKind.isSome, ((lastSentBy s n).filter fun q => goesBack ⟨0, q.source, q.target, q.message, []⟩ ⟨0, m.source, m.target, m.message, []⟩).bind (·.message.priority), d, p⟩
  | _ => []

/-- Where message priority is used, a request that comes without priority is treated under a default priority. -/
abbrev requestWithoutPriorityGetsTheDefault : Rule PriorityApplied where
  sources := [⟨"29.244", "6.2.4.5.2"⟩]
  strength := .must
  actors := ["PFCP entity", "CP function", "UP function"]
  applies x := x.policy = true ∧ x.isRequest = true
  demands x := x.applied = x.default
  respected := ⟨true, true, none, 8, 8⟩
  broken := ⟨true, true, none, 8, 3⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestWithoutPriorityGetsTheDefault.watch : Watch requestWithoutPriorityGetsTheDefault where read := observe prioritiesApplied

/-- A response that comes without priority should be treated under the priority sent in its request. -/
abbrev responseWithoutPriorityGetsItsRequests : Rule PriorityApplied where
  sources := [⟨"29.244", "6.2.4.5.2"⟩]
  strength := .should
  actors := ["PFCP entity", "CP function", "UP function"]
  applies x := x.policy = true ∧ x.isRequest = false ∧ x.ofRequest.isSome = true
  demands x := x.ofRequest = some x.applied
  respected := ⟨true, false, some 2, 8, 2⟩
  broken := ⟨true, false, some 2, 8, 8⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseWithoutPriorityGetsItsRequests.watch : Watch responseWithoutPriorityGetsItsRequests where read := observe prioritiesApplied

/-- Whether all the CP functions and UP functions of a network support the message priority in the same way.
From: 29.244 6.2.4.5.2 -/
structure PriorityInNetwork where
  policy : Bool
  everywhere : Bool
deriving DecidableEq
def prioritiesInNetwork (s : PfcpStep) : List PriorityInNetwork := match s.happens with
  | .acts n (.supportsPriority b) => [⟨usesPriority s n, b⟩]
  | _ => []

/-- Where message priority is used, it should be supported homogeneously across the CP functions and UP functions of the network. -/
abbrev priorityIsSupportedEverywhere : Rule PriorityInNetwork where
  sources := [⟨"29.244", "6.2.4.5.2"⟩]
  strength := .should
  actors := ["CP function", "UP function"]
  applies x := x.policy = true
  demands x := x.everywhere = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityIsSupportedEverywhere.watch : Watch priorityIsSupportedEverywhere where read := observe prioritiesInNetwork

end FiveG.Pfcp
