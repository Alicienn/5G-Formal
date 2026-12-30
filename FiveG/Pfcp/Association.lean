import FiveG.Pfcp.ControlInformation

/-! PFCP associations: setting one up, what each side stores, and what an update changes (29.244 6.2.6, 6.2.7, 7.4.4). How an association ends is in `AssociationRelease.lean`; the content of the messages in `NodeTables.lean`, the responses in `NodeExchanges.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## Before the setup -/

/-- A node that sends an Association Setup Request, and whether it retrieved an IP address of its peer for that.
From: 29.244 6.2.6.2.1, 29.244 6.2.6.3.1 -/
structure SetupStarted where
  side : Side
  addressRetrieved : Bool
deriving DecidableEq
def setupsStarted (s : PfcpStep) : List SetupStarted := match s.happens with
  | .passes m _ => if !m.message.is .associationSetupRequest then [] else match s.before.side m.source m.target, (s.before.node m.source).lookedUp.find? (·.1 == m.target) with
    | some side, some (_, b) => [⟨side, b⟩]
    | _, _ => []
  | _ => []

/-- The function that sets up an association first retrieves an IP address of its peer: the CP function as 5.8.1 says, the UP function for instance from its configuration. -/
abbrev peerAddressIsRetrieved : Rule SetupStarted where
  sources := [⟨"29.244", "6.2.6.2.1"⟩, ⟨"29.244", "6.2.6.3.1"⟩, ⟨"29.244", "5.8.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.addressRetrieved = true
  respected := ⟨.cp, true⟩
  broken := ⟨.cp, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peerAddressIsRetrieved.watch : Watch peerAddressIsRetrieved where read := observe setupsStarted

/-- How a CP function determines which of Sxa, Sxb, Sxc and combined Sxa/Sxb a UP function supports.
From: 29.244 6.2.6.2.1, 29.244 6.2.6.3.2 -/
structure InterfacesLearnt where
  way : LearningWay
deriving DecidableEq
def interfacesLearnt (s : PfcpStep) : List InterfacesLearnt := match s.happens with
  | .acts _ (.learnsInterfaces w) => [⟨w⟩]
  | _ => []

/-- It determines it by local configuration, or by DNS. -/
abbrev interfacesAreConfiguredOrLookedUp : Rule InterfacesLearnt where
  sources := [⟨"29.244", "6.2.6.2.1"⟩, ⟨"29.244", "6.2.6.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.way ∈ [.localConfiguration, .dns]
  respected := ⟨.localConfiguration⟩
  broken := ⟨.otherwise⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interfacesAreConfiguredOrLookedUp.watch : Watch interfacesAreConfiguredOrLookedUp where read := observe interfacesLearnt

/-- A CP function with which a UP function is configured to set up an association, once the UP function has had time for it. `set`: there is an association, or the UP function has asked for one.
From: 29.244 6.2.6.3.1 -/
structure ConfiguredSetup where
  cpFunction : String
  set : Bool
deriving DecidableEq
def configuredSetups (s : PfcpStep) : List ConfiguredSetup := match s.happens with
  | .acts n .settled => match (s.before.node n).config with
    | some c => if c.side = .up then c.setsUpWith.map fun p => ⟨p, s.before.associated n p || s.before.waiting.toList.any fun (_, _, q) => q.source == n && q.target == p && q.message.is .associationSetupRequest⟩ else []
    | none => []
  | _ => []

/-- A UP function establishes an association with each CP function of the set with which it is configured to do so. -/
abbrev upSetsUpWithItsCpFunctions : Rule ConfiguredSetup where
  sources := [⟨"29.244", "6.2.6.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.set = true
  respected := ⟨"smf", true⟩
  broken := ⟨"smf", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upSetsUpWithItsCpFunctions.watch : Watch upSetsUpWithItsCpFunctions where read := observe configuredSetups

/-- A session related request that a CP function sends to a UP function. `associated`: an Association Setup Response with a successful cause has passed between them, in either direction, and the association still exists.
From: 29.244 6.2.6.2.1, 29.244 6.2.6.3.2 -/
structure SessionSignalling where
  associated : Bool
deriving DecidableEq
def sessionSignallings (s : PfcpStep) : List SessionSignalling := match s.happens with
  | .passes m _ => if !(m.message.sessionRelated && m.message.responseKind.isSome && s.before.side m.source m.target == some .cp) then [] else
    let known := (s.before.node m.source).config.isSome || s.before.associated m.source m.target || (s.before.toldBy m.source m.target).nodeId.isSome || (s.before.toldBy m.target m.source).nodeId.isSome
    if known then [⟨s.before.associated m.source m.target⟩] else []
  | _ => []

/-- The CP function starts session related procedures towards a UP function only after the successful Association Setup Response, received or sent. So it sets up the association before the first session. -/
abbrev sessionsComeAfterTheAssociation : Rule SessionSignalling where
  sources := [⟨"29.244", "6.2.6.2.1"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "5.8.1"⟩, ⟨"23.502", "4.4.3.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.associated = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Without a configuration, only once a message of the association has passed. -/
def sessionsComeAfterTheAssociation.watch : Watch sessionsComeAfterTheAssociation where read := observe sessionSignallings

/-! ## The response to a setup -/

/-- The identifier under which a node stores a new association, and the Node ID that its peer gave.
From: 29.244 6.2.6.2.2, 29.244 6.2.6.3.2 -/
structure IdentifierStored where
  peerNodeId : Octets
  stored : Octets
deriving DecidableEq
def identifiersStored (s : PfcpStep) : List IdentifierStored := match s.happens with
  | .acts n (.storesIdentifier p o) => (s.before.toldBy p n).nodeId.toList.map fun i => ⟨i, o⟩
  | _ => []

/-- A node that accepts an association stores the Node ID of the other function as the identifier of the association. -/
abbrev nodeIdIdentifiesTheAssociation : Rule IdentifierStored where
  sources := [⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.stored = x.peerNodeId
  respected := ⟨[0, 10, 0, 0, 1], [0, 10, 0, 0, 1]⟩
  broken := ⟨[0, 10, 0, 0, 1], [0, 10, 0, 0, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeIdIdentifiesTheAssociation.watch : Watch nodeIdIdentifiesTheAssociation where read := observe identifiersStored

/-- An Association Setup Request with the Node ID of an association that the UP function already has. `retention`: the addresses in its PFCP Session Retention Information, `[]` when it gives none; `none`: it has no such IE.
`complete`: it has its mandatory elements. `cause`: the one of the response. `sessions`: those of the old association, each with the IP address of its CP PFCP entity. `kept`: the ones that remain.
From: 29.244 6.2.6.2.2, 29.244 7.4.4.1.1 -/
structure SetupRepeated where
  retention : Option (List Octets) := none
  complete : Bool := true
  cause : Option Nat := none
  sessions : List (Nat × Octets) := []
  kept : Option (List Nat) := none
deriving DecidableEq
/-- The IPv4 and IPv6 addresses in an element that starts with the flags V6 (bit 1) and V4 (bit 2). -/
def addressesIn (o : Octets) : List Octets := (if bitOf o 1 2 then [(o.drop 1).take 4] else []) ++ (if bitOf o 1 1 then [(o.drop (if bitOf o 1 2 then 5 else 1)).take 16] else [])
def setupRepeatedOf (s : PfcpNet) (q : Travelling) : List SetupRepeated :=
  if !(q.message.is .associationSetupRequest && s.side q.target q.source == some .up && (s.node q.target).associatedThen) then [] else
  [{ retention := (q.message.element 183).map fun o => ((elementsOf o).contents 185).flatMap addressesIn
     complete := (missingMandatory q.message).isNone
     sessions := ((s.node q.target).sessionsWith q.source).map fun x => (x.id, x.cpAddress) }]
def setupsRepeated (s : PfcpStep) : List SetupRepeated := match s.happens with
  | .passes m (some q) => if m.message.cause.isNone then [] else (setupRepeatedOf s.before q).map ({ · with cause := m.message.cause })
  | .acts n (.sessionsHeld p l) => ((lastReceivedBy s n).filter (·.source == p)).toList.flatMap fun q => (setupRepeatedOf s.before q).map ({ · with kept := some l })
  | _ => []

/-- The UP function proceeds with the new association when it already has one for the Node ID, whatever the Recovery Time Stamp: it does not refuse it for that. -/
abbrev secondSetupReplacesTheFirst : Rule SetupRepeated where
  sources := [⟨"29.244", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.complete = true ∧ x.cause.isSome = true
  demands x := ∃ c ∈ x.cause, accepting c = true
  respected := { cause := some 1 }
  broken := { cause := some 64 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondSetupReplacesTheFirst.watch : Watch secondSetupReplacesTheFirst where read := observe setupsRepeated

/-- The sessions of the old association remain if the request has a PFCP Session Retention Information: those of the CP PFCP entities whose addresses it gives, or all if it gives none. Otherwise they are deleted. -/
abbrev sessionsAreRetainedOnRequest : Rule SetupRepeated where
  sources := [⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.kept.isSome = true
  demands x := ∃ k ∈ x.kept, ∀ s ∈ x.sessions, s.1 ∈ k ↔ ∃ r ∈ x.retention, r = [] ∨ s.2 ∈ r
  respected := { retention := some [[10, 0, 0, 1]], sessions := [(1, [10, 0, 0, 1]), (2, [10, 0, 0, 9])], kept := some [1] }
  broken := { retention := some [[10, 0, 0, 1]], sessions := [(1, [10, 0, 0, 1]), (2, [10, 0, 0, 9])], kept := some [1, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsAreRetainedOnRequest.watch : Watch sessionsAreRetainedOnRequest where read := observe setupsRepeated

/-- The flags of the association messages. `sessionsRetained`: PSREI. `ipupsInRequest`, `ipupsInResponse`: UUPSI in the request and in the response to set up an association. `releasePreparation`: PARPS.
From: 29.244 7.4.4.1.1, 29.244 7.4.4.2, 29.244 7.4.4.3 -/
inductive AssociationFlag where
  | sessionsRetained
  | ipupsInRequest
  | ipupsInResponse
  | releasePreparation
deriving DecidableEq
/-- A flag in a message that could have it. `condition`: what the flag says is true, and the flag is defined over this reference point; for PARPS, both functions support the EPFAR feature. `raised`: the flag is 1.
From: 29.244 6.2.6.2.2, 29.244 6.2.6.3.1, 29.244 6.2.7.2.1 -/
structure FlagRaised where
  flag : AssociationFlag
  condition : Bool
  raised : Bool
deriving DecidableEq
def bothReleaseWell (s : PfcpNet) (a b : String) (now : Elements := []) : Option Bool := match s.cpAnnounces a b .enhancedRelease now, s.upAnnounces a b .enhancedRelease now with
  | some x, some y => some (x && y)
  | _, _ => none
def flagsRaised (s : PfcpStep) : List FlagRaised := match s.happens with
  | .passes m _ =>
    let n := s.before.node m.source; let l := m.message.all; let isUp := s.before.side m.source m.target == some .up
    let on := s.before.interfaces m.source m.target; let ipups := if !isUp then none else if on.contains .n4 then n.knows .ipups else if on.isEmpty then none else some false
    if m.message.is .associationSetupRequest then ipups.toList.map fun b => ⟨.ipupsInRequest, b, l.bit 259 1⟩
    else if m.message.is .associationSetupResponse && m.message.accepts then (ipups.toList.map fun b => ⟨.ipupsInResponse, b, l.bit 184 2⟩)
      ++ (if isUp then (n.knows .sessionsRetained).toList.map fun b => ⟨.sessionsRetained, b, l.bit 184 1⟩ else [])
    else if m.message.is .associationUpdateRequest then (bothReleaseWell s.before m.source m.target l).toList.map fun b => ⟨.releasePreparation, b, l.bit 162 1⟩
    else []
  | _ => []

/-- The UP function sets PSREI to 1 when the sessions that the CP function asked to retain have been retained, and UUPSI, over N4, when the UPF is configured to be used for IPUPS; not otherwise. -/
abbrev flagsSayWhatIsTrue : Rule FlagRaised where
  sources := [⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.1"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "5.27"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.flag ≠ .releasePreparation
  demands x := x.raised = x.condition
  respected := ⟨.ipupsInRequest, true, true⟩
  broken := ⟨.ipupsInRequest, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsSayWhatIsTrue.watch : Watch flagsSayWhatIsTrue where read := observe flagsRaised

/-- When both functions support the EPFAR feature, either may set PARPS to 1 in an Association Update Request, to say that the association is to be released and that all non-zero usage reports are to be reported. -/
abbrev releaseMayBePrepared : Rule FlagRaised where
  sources := [⟨"29.244", "6.2.7.2.1"⟩, ⟨"29.244", "6.2.7.3.1"⟩, ⟨"29.244", "7.4.4.3"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.flag = .releasePreparation ∧ x.condition = true
  demands x := x.raised = true
  respected := ⟨.releasePreparation, true, true⟩
  broken := ⟨.releasePreparation, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseMayBePrepared.watch : Watch releaseMayBePrepared where read := observe flagsRaised

/-- PARPS is not set to 1 when one of the two functions does not support the EPFAR feature. -/
abbrev preparationNeedsBothFunctions : Rule FlagRaised where
  sources := [⟨"29.244", "6.2.7.2.1"⟩, ⟨"29.244", "6.2.7.3.1"⟩, ⟨"29.244", "7.4.4.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.flag = .releasePreparation ∧ x.raised = true
  demands x := x.condition = true
  respected := ⟨.releasePreparation, true, true⟩
  broken := ⟨.releasePreparation, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationNeedsBothFunctions.watch : Watch preparationNeedsBothFunctions where read := observe flagsRaised

/-! ## What an update replaces -/

/-- The elements of one IE type that a node received in a message of an association update, and those that it holds for its peer after that. `receiver`: which function it is.
From: 29.244 6.2.7.2.2, 29.244 6.2.7.3.2, 29.244 7.4.4.3 -/
structure StoredReplaced where
  carriedBy : MessageKind
  receiver : Side
  type : Nat
  received : List Octets
  held : List Octets
deriving DecidableEq
/-- The IE types that replace what was stored. In a request, for the UP function: CP Function Features 89, Clock Drift Control Information 203, GTP-U Path QoS Control Information 238; for the CP function: UP Function Features 43, UE IP address Pool Information 233, N6 Delay Measurement Protocols 354, Operator Configurable UPF Capability 359, Packet Inspection functionality 360. In a response, for the CP function: 354 and 359. -/
def replacingTypes : MessageKind → Side → List Nat
  | .associationUpdateRequest, .up => [89, 203, 238]
  | .associationUpdateRequest, .cp => [43, 233, 354, 359, 360]
  | .associationUpdateResponse, .cp => [354, 359]
  | _, _ => []
def storedReplaced (s : PfcpStep) : List StoredReplaced := match s.happens with
  | .acts n (.holdsElement p t l) => match (lastReceivedBy s n).filter (·.source == p) with
    | some m => match m.message.kind?, s.before.side n p with
      | some k, some side => [⟨k, side, t, m.message.all.contents t, l⟩]
      | _, _ => []
    | none => []
  | _ => []

/-- What an association update brings replaces what the receiver had stored of the same kind: the features of its peer, the control information for clock drift and for the QoS of GTP-U paths, the pools of UE IP addresses, the N6 delay measurement protocols, the capabilities. A null length has a rule of its own. -/
abbrev updateReplacesWhatWasStored : Rule StoredReplaced where
  sources := [⟨"29.244", "6.2.7.2.2"⟩, ⟨"29.244", "6.2.7.3.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.4"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies x := x.type ∈ replacingTypes x.carriedBy x.receiver ∧ x.received ≠ [] ∧ x.received ≠ [[]]
  demands x := x.held = x.received
  respected := ⟨.associationUpdateRequest, .cp, 359, [[1], [2]], [[1], [2]]⟩
  broken := ⟨.associationUpdateRequest, .cp, 359, [[1], [2]], [[7], [1], [2]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateReplacesWhatWasStored.watch : Watch updateReplacesWhatWasStored where read := observe storedReplaced

/-- Measurements that a CP function asked for with control information of this IE type, whose last instance in an Association Update Request had a null length. `goesOn`: the UPF still does them.
From: 29.244 7.4.4.3 -/
structure MeasurementStopped where
  controlType : Nat
  goesOn : Bool
deriving DecidableEq
def stopped (s : PfcpNet) (cp up : String) (type : Nat) : Bool := (s.toldBy cp up).controls.get? type == some [[]]
def measurementsStopped (s : PfcpStep) : List MeasurementStopped := match s.happens with
  | .acts n (.measures t b) => match (lastReceivedBy s n).map (·.source) with
    | some p => if stopped s.before p n t then [⟨t, b⟩] else []
    | none => []
  | .passes m _ => if !m.message.is .nodeReportRequest then [] else [(205, 203), (239, 238), (356, 355)].filterMap fun (report, control) =>
      if !(m.message.all.contents report).isEmpty && stopped s.before m.target m.source control then some ⟨control, true⟩ else none
  | _ => []

/-- With a null length, a Clock Drift Control Information (203) stops clock drift reporting, a GTP-U Path QoS Control Information (238) the QoS monitoring of GTP-U paths, an N6 Delay Measurement Control Information (355) all the N6 delay measurements. -/
abbrev nullLengthStopsTheMeasurements : Rule MeasurementStopped where
  sources := [⟨"29.244", "7.4.4.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.controlType ∈ [203, 238, 355]
  demands x := x.goesOn = false
  respected := ⟨203, false⟩
  broken := ⟨203, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullLengthStopsTheMeasurements.watch : Watch nullLengthStopsTheMeasurements where read := observe measurementsStopped

end FiveG.Pfcp
