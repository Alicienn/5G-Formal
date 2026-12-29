import FiveG.Pfcp.ControlInformation

/-! The PFDs that a CP function provisions in a UP function (29.244 6.2.5). Its messages are in `NodeTables.lean`, its responses in `NodeExchanges.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## The request -/

/-- The PFDs of an Application ID in a list; `[]` when it has none. -/
def pfdsOf (l : List PfdSet) (application : Octets) : List Octets := (l.filter (·.application == application)).flatMap (·.pfds)
def applicationsIn (l : List PfdSet) : List Octets := l.map (·.application)
/-- The Application ID's PFDs of a PFD Management Request. -/
def Message.pfdSets (m : Message) : List PfdSet := (m.all.contents 58).map fun o => let l := elementsOf o; ⟨(l.first 24).getD [], l.contents 59⟩

/-- The PFDs that a CP function has to provision, and those that its request has.
From: 29.244 6.2.5.2 -/
structure PfdRequest where
  wanted : List PfdSet
  sent : List PfdSet
deriving DecidableEq
def pfdRequests (s : PfcpStep) : List PfdRequest := match s.happens with
  | .passes m _ => if m.message.is .pfdManagementRequest then (s.before.node m.source).wanted.toList.map fun w => ⟨w, m.message.pfdSets⟩ else []
  | _ => []

/-- The PFD Management Request has, for each Application ID, the full set of PFDs to provision. -/
abbrev requestHasTheFullSet : Rule PfdRequest where
  sources := [⟨"29.244", "6.2.5.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := ∀ a ∈ applicationsIn x.wanted ++ applicationsIn x.sent, a ∈ applicationsIn x.sent ∧ pfdsOf x.sent a = pfdsOf x.wanted a
  respected := ⟨[⟨[1], [[7], [8]]⟩], [⟨[1], [[7], [8]]⟩]⟩
  broken := ⟨[⟨[1], [[7], [8]]⟩], [⟨[1], [[7]]⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasTheFullSet.watch : Watch requestHasTheFullSet where read := observe pfdRequests

/-- Whether a UP function supports the PFD Management procedure, and whether it sets the PFDM flag in its UP Function Features.
From: 29.244 6.2.5.1 -/
structure PfdFeature where
  supported : Bool
  announced : Bool
deriving DecidableEq
def pfdFeatures (s : PfcpStep) : List PfdFeature := match s.happens with
  | .passes m _ => if s.before.side m.source m.target != some .up || !(m.message.is .associationSetupRequest || m.message.is .associationSetupResponse && m.message.accepts) then [] else
    ((s.before.node m.source).supportSaid .pfdManagement).toList.map fun b => ⟨b, upHas ((m.message.element 43).getD []) .pfdManagement⟩
  | _ => []

/-- A UP function that supports the procedure sets the PFDM flag; one that does not leaves it at 0. -/
abbrev pfdManagementIsAnnounced : Rule PfdFeature where
  sources := [⟨"29.244", "6.2.5.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.announced = x.supported
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdManagementIsAnnounced.watch : Watch pfdManagementIsAnnounced where read := observe pfdFeatures

/-! ## What the UP function does with it -/

/-- What becomes of the PFDs in a UP function that received a PFD Management Request. `partialAcceptance`: both functions announced the PAPFD feature. `done`: all that the request asks for could be done. `partPossible`: it could be done for a part. `before`, `after`: the PFDs that the UP function has.
`cause`, `offending`: what its response says.
From: 29.244 6.2.5.3, 29.244 7.4.3.1 -/
structure PfdUpdate where
  partialAcceptance : Bool := false
  partPossible : Bool := false
  before : List PfdSet := []
  request : List PfdSet := []
  done : Bool
  after : Option (List PfdSet) := none
  cause : Option Nat := none
  offending : Option Nat := none
deriving DecidableEq
def pfdUpdateOf (s : PfcpNet) (q : Travelling) : List PfdUpdate :=
  let n := s.node q.target
  if !q.message.is .pfdManagementRequest then [] else
  let both := (s.cpAnnounces q.source q.target .partialPfdAcceptance).getD false && (s.upAnnounces q.source q.target .partialPfdAcceptance).getD false
  n.handled.toList.map fun d => { partialAcceptance := both, partPossible := n.couldAcceptPart, before := n.pfds, request := q.message.pfdSets, done := d }
def pfdUpdates (s : PfcpStep) : List PfdUpdate := match s.happens with
  | .acts n (.holdsPfds l) => (lastReceivedBy s n).toList.flatMap fun q => (pfdUpdateOf s.before q).map ({ · with after := some l })
  | .passes m (some q) => (pfdUpdateOf s.before q).map ({ · with cause := m.message.cause, offending := (m.message.element 40).map number })
  | _ => []

/-- The UP function deletes the PFDs that it had for the Application IDs of the request, and stores those that the request gives for them. A request without any Application ID's PFDs deletes all. The PFDs of the other Application IDs stay. -/
abbrev pfdsAreReplaced : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.1"⟩, ⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "7.4.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.done = true ∧ x.after.isSome = true
  demands x :=
    ∃ l ∈ x.after, ∀ a ∈ applicationsIn x.before ++ applicationsIn x.request ++ applicationsIn l, pfdsOf l a = if x.request = [] then [] else if a ∈ applicationsIn x.request then pfdsOf x.request a else pfdsOf x.before a
  respected := { before := [⟨[1], [[7]]⟩, ⟨[2], [[8]]⟩], request := [⟨[1], [[9]]⟩], done := true, after := some [⟨[1], [[9]]⟩, ⟨[2], [[8]]⟩] }
  broken := { before := [⟨[1], [[7]]⟩, ⟨[2], [[8]]⟩], request := [⟨[1], [[9]]⟩], done := true, after := some [⟨[1], [[7], [9]]⟩, ⟨[2], [[8]]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsAreReplaced.watch : Watch pfdsAreReplaced where read := observe pfdUpdates

/-- When some PFDs could not be stored or applied, and one of the two functions does not support the PAPFD feature, the response has an error cause and an Offending IE for the Application ID's PFDs, 58. -/
abbrev failedPfdsAreRefused : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.done = false ∧ x.partialAcceptance = false ∧ x.cause.isSome = true
  demands x := (∃ c ∈ x.cause, rejecting c = true) ∧ x.offending = some 58
  respected := { request := [⟨[1], [[9]]⟩], done := false, cause := some 69, offending := some 58 }
  broken := { request := [⟨[1], [[9]]⟩], done := false, cause := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPfdsAreRefused.watch : Watch failedPfdsAreRefused where read := observe pfdUpdates

/-- The UP function then discards all that it received, as if there had been no request. -/
abbrev refusedPfdsAreDiscarded : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.done = false ∧ x.partialAcceptance = false ∧ x.after.isSome = true
  demands x := ∃ l ∈ x.after, ∀ a ∈ applicationsIn x.before ++ applicationsIn x.request ++ applicationsIn l, pfdsOf l a = pfdsOf x.before a
  respected := { before := [⟨[1], [[7]]⟩], request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, after := some [⟨[1], [[7]]⟩] }
  broken := { before := [⟨[1], [[7]]⟩], request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, after := some [⟨[1], [[9]]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedPfdsAreDiscarded.watch : Watch refusedPfdsAreDiscarded where read := observe pfdUpdates

/-- When both functions support the PAPFD feature, the UP function should accept the request partially, if possible, with the cause "Request partially accepted", 3. -/
abbrev pfdsShouldBeAcceptedInPart : Rule PfdUpdate where
  sources := [⟨"29.244", "6.2.5.3"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := x.done = false ∧ x.partialAcceptance = true ∧ x.partPossible = true ∧ x.cause.isSome = true
  demands x := x.cause = some 3
  respected := { partialAcceptance := true, partPossible := true, request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, cause := some 3 }
  broken := { partialAcceptance := true, partPossible := true, request := [⟨[1], [[9]]⟩, ⟨[2], [[0]]⟩], done := false, cause := some 69 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsShouldBeAcceptedInPart.watch : Watch pfdsShouldBeAcceptedInPart where read := observe pfdUpdates

/-- PFDs of an Application ID, and a session of the UP function that provisioned them.
From: 29.244 6.2.5.1 -/
structure PfdScope where
  provisionedBy : String
  sessionControlledBy : String
  applied : Bool
deriving DecidableEq
def pfdScopes (s : PfcpStep) : List PfdScope := match s.happens with
  | .acts _ (.appliesPfds a b c) => [⟨a, b, c⟩]
  | _ => []

/-- The PFDs provisioned apply to all the PFCP sessions of the UP function, whichever CP function controls them. -/
abbrev pfdsApplyToAllSessions : Rule PfdScope where
  sources := [⟨"29.244", "6.2.5.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.applied = true
  respected := ⟨"smf", "smf2", true⟩
  broken := ⟨"smf", "smf2", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsApplyToAllSessions.watch : Watch pfdsApplyToAllSessions where read := observe pfdScopes

/-- A PFD that detected the traffic of an application of a session was removed or modified. `startReported`: the UP function had reported the start of the application. `stops`: because of that, the application or its instance stops, or can no longer be detected.
From: 29.244 6.2.5.3 -/
structure DetectionLost where
  startReported : Bool
  stops : Bool
  stopReported : Bool
deriving DecidableEq
def detectionsLost (s : PfcpStep) : List DetectionLost := match s.happens with
  | .acts n (.reportsStop b) => (s.before.node n).lostPfd.toList.map fun (a, c) => ⟨a, c, b⟩
  | _ => []

/-- The UP function reports the stop of the application, or of its instance, to the CP function if it had reported the start. -/
abbrev lostApplicationIsReported : Rule DetectionLost where
  sources := [⟨"29.244", "6.2.5.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.startReported = true ∧ x.stops = true
  demands x := x.stopReported = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostApplicationIsReported.watch : Watch lostApplicationIsReported where read := observe detectionsLost

end FiveG.Pfcp
