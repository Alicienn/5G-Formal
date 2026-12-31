import FiveG.Pfcp.Delivery
import FiveG.Pfcp.Transport
import FiveG.Pfcp.ForwardingRules
import FiveG.Pfcp.ElementLayouts
import FiveG.Pfcp.SessionScenarios

/-! What single clauses of 29.244 ask besides, found when their rules were read again: the address of a session, the headers that match fields stand for, the treatment of joins and of MBS data, the whole of the control information, numbers of responses, the types of grouped elements, and notes under the tables of 7.5. What the messages show is read in them; the rest is said by acts of a vocabulary of their own, which change no state: each says by itself all that it is judged on. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## What a node says -/

/-- What a node says that it did.
From: 29.244 4.3.2, 29.244 5.2.1, 29.244 6.2.3.3.1, 29.244 6.2.4.3.1, 29.244 7.2.3.3, 29.244 7.5, 29.244 8.2.250 -/
inductive ClauseNote where
  /-- The IP address at which the node expects the Requests of an established PFCP session changes. `modifying`: this is done in a PFCP Session Modification procedure; `takenOver`: it is done by an accepted PFCP Session Report Response, with which another SMF of the set gives its F-SEID. -/
  | changesItsAddress (modifying : Bool) (takenOver : Bool)
  /-- The UP function compares a match field of a PDI with a packet that came through a GTP-U tunnel. `type`: the IE type of the field; `outer`, `inner`: it compares it with fields of the outer, of the inner packet header. -/
  | comparesAField (type : Nat) (outer : Bool) (inner : Bool)
  /-- The UP function gives its Load or Overload Control Information in a message. `inForce`: the numbers by which it knows the parameters of its node level information that are in force; `changed`: those of them that changed since the last time; `carried`: those that the message carries. -/
  | givesItsControlInformation (control : Control) (inForce : List Nat) (changed : List Nat) (carried : List Nat)
  /-- A sender puts two grouped elements of one sort at the same level of a message. `samePurpose`: they serve the same purpose; `first`, `second`: their IE types. -/
  | writesTwoGroups (samePurpose : Bool) (first : Nat) (second : Nat)
  /-- Two grouped elements get their IE types, at whatever levels of messages they are sent. `sameContent`: they have the same content, by their definitions; `first`, `second`: their IE types. -/
  | namesTwoGroups (sameContent : Bool) (first : Nat) (second : Nat)
  /-- The CP function writes the UE IP address Pool Identities of a PDR. `families`: for each, in the order in which they are encoded, 4 for a pool of IPv4 addresses, 6 for one of IPv6 addresses. -/
  | namesItsPools (families : List Nat)
  /-- The SGW-C changes the F-TEID of a Traffic Endpoint with an Update Traffic Endpoint. `indicated`: it has received the Change F-TEID support Indication over S11 or S4. -/
  | changesAnEndpointFteid (indicated : Bool)
  /-- The SMF learns that the UE deregistered from one of the two accesses of an MA PDU session. `provisioned`: the forwarding over this access had been provisioned in the MAR; `sent`: the content of the Update Access Forwarding Action Information for this access in the Update MAR that the SMF then sends; `none`: it sends none. -/
  | leavesAnAccess (provisioned : Bool) (sent : Option Octets)
  /-- The SMF provisions a PDR, or activates a predefined one, that needs the logic for deep packet inspection of the UPF. `announced`: the content of the Packet Inspection functionality that the UPF sent. -/
  | needsDeepInspection (announced : Octets)
  /-- Downlink packets of a PFCP session are in extended buffering in the UP function. `byCp`: the CP function handles the DL Data Buffer Expiration Time; `expired`: this time expires; `dropAsked`: the CP function sends a PFCP Session Modification Request with DROBU set to 1; `applied`: the Apply Action that the FARs for these packets have after it. -/
  | buffersForLong (byCp : Bool) (expired : Bool) (dropAsked : Bool) (applied : Octets)
  /-- The CP function deactivates both the trace and the UE level measurement of a PFCP session. `request`: the elements of its PFCP Session Modification Request. -/
  | stopsBothTraces (request : Octets)
deriving DecidableEq
instance : Said ClauseNote where
  words
    | .changesItsAddress .. => "PFCP single clause: changes the address of a session"
    | .comparesAField .. => "PFCP single clause: compares a match field"
    | .givesItsControlInformation .. => "PFCP single clause: gives its control information"
    | .writesTwoGroups .. => "PFCP single clause: writes two grouped elements"
    | .namesTwoGroups .. => "PFCP single clause: gives types to two grouped elements"
    | .namesItsPools .. => "PFCP single clause: names its address pools"
    | .changesAnEndpointFteid .. => "PFCP single clause: changes the F-TEID of an endpoint"
    | .leavesAnAccess .. => "PFCP single clause: learns that the UE left an access"
    | .needsDeepInspection .. => "PFCP single clause: provisions a rule with deep inspection"
    | .buffersForLong .. => "PFCP single clause: has packets in extended buffering"
    | .stopsBothTraces .. => "PFCP single clause: stops the trace and the measurement"
  data
    | .changesItsAddress a0 a1 => join [pack a0, pack a1]
    | .comparesAField a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .givesItsControlInformation a0 a1 a2 a3 => join [pack a0, pack a1, pack a2, pack a3]
    | .writesTwoGroups a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .namesTwoGroups a0 a1 a2 => join [pack a0, pack a1, pack a2]
    | .namesItsPools a0 => join [pack a0]
    | .changesAnEndpointFteid a0 => join [pack a0]
    | .leavesAnAccess a0 a1 => join [pack a0, pack a1]
    | .needsDeepInspection a0 => join [pack a0]
    | .buffersForLong a0 a1 a2 a3 => join [pack a0, pack a1, pack a2, pack a3]
    | .stopsBothTraces a0 => join [pack a0]
  ofWords w o := let l := partsOf o; match w with
    | "PFCP single clause: changes the address of a session" => some (.changesItsAddress (part l 0) (part l 1))
    | "PFCP single clause: compares a match field" => some (.comparesAField (part l 0) (part l 1) (part l 2))
    | "PFCP single clause: gives its control information" => some (.givesItsControlInformation (part l 0) (part l 1) (part l 2) (part l 3))
    | "PFCP single clause: writes two grouped elements" => some (.writesTwoGroups (part l 0) (part l 1) (part l 2))
    | "PFCP single clause: gives types to two grouped elements" => some (.namesTwoGroups (part l 0) (part l 1) (part l 2))
    | "PFCP single clause: names its address pools" => some (.namesItsPools (part l 0))
    | "PFCP single clause: changes the F-TEID of an endpoint" => some (.changesAnEndpointFteid (part l 0))
    | "PFCP single clause: learns that the UE left an access" => some (.leavesAnAccess (part l 0) (part l 1))
    | "PFCP single clause: provisions a rule with deep inspection" => some (.needsDeepInspection (part l 0))
    | "PFCP single clause: has packets in extended buffering" => some (.buffersForLong (part l 0) (part l 1) (part l 2) (part l 3))
    | "PFCP single clause: stops the trace and the measurement" => some (.stopsBothTraces (part l 0))
    | _ => none
/-- What `f` finds in each of these acts, with the number of the event. -/
def observeClause {α : Type} (f : ClauseNote → List α) (es : List Event) : List (Nat × α) := es.flatMap fun
  | .inside n _ _ what data => match (_root_.FiveG.Gtpu.Said.ofWords what data : Option ClauseNote) with
    | some a => (f a).map (n, ·)
    | none => []
  | .packet _ => []

/-! ## General description and procedures -/

/-- A change of the IP address at which a node expects the Requests of an established PFCP session. The fields are those of `ClauseNote.changesItsAddress`.
From: 29.244 4.3.2, 29.244 7.5.9.1 -/
structure AddressChanged where
  modifying : Bool
  takenOver : Bool := false
deriving DecidableEq
/-- Once a PFCP session is established, the CP and UP functions change the IP address at which they expect its Requests only in a PFCP Session Modification procedure. The clause names this occasion only; the table of 7.5.9.1 gives another one, which is left out here: an SMF of the set that takes the session over gives its F-SEID in the response to a report. -/
abbrev addressChangesInAModification : Rule AddressChanged where
  sources := [⟨"29.244", "4.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.takenOver = false
  demands x := x.modifying = true
  respected := ⟨true, false⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressChangesInAModification.watch : Watch addressChangesInAModification where read := observeClause fun
  | .changesItsAddress m t => [(⟨m, t⟩ : AddressChanged)]
  | _ => []

/-- A match field of a PDI compared with a packet that came through a tunnel. The fields are those of `ClauseNote.comparesAField`.
From: 29.244 5.2.1 -/
structure FieldPlaced where
  type : Nat
  outer : Bool
  inner : Bool
deriving DecidableEq
/-- A match field of the PDI stands for fields of the outer packet header, of the inner one, or of both. The two examples of the text are held to their place: a Local F-TEID (21) is compared with the outer header, an SDF Filter (23) with the inner one. Of the others it only asks that there be such a header field; the Source Interface and its type, the Network Instance, the Application ID, the Traffic Endpoint ID and the Ethernet PDU Session Information are not header fields themselves, and are left out. -/
abbrev matchFieldsStandForHeaders : Rule FieldPlaced where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.type ∉ [20, 22, 24, 131, 142, 160]
  demands x := (x.outer = true ∨ x.inner = true) ∧ (x.type = 21 → x.outer = true) ∧ (x.type = 23 → x.inner = true)
  respected := ⟨21, true, false⟩
  broken := ⟨21, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchFieldsStandForHeaders.watch : Watch matchFieldsStandForHeaders where read := observeClause fun
  | .comparesAField t a b => [(⟨t, a, b⟩ : FieldPlaced)]
  | _ => []

/-- Requests of a UE to join an IP multicast group are accepted when the Apply Action has IPMA set to 1, and denied when it has IPMD set to 1. -/
abbrev joinsAreTreatedAsAsked : Rule PacketTreated where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := bitOf x.asked 1 6 = true ∨ bitOf x.asked 1 7 = true
  demands x := (.acceptsJoin ∈ x.treatments ↔ bitOf x.asked 1 6 = true) ∧ (.deniesJoin ∈ x.treatments ↔ bitOf x.asked 1 7 = true)
  respected := { asked := [32, 0], treatments := [.acceptsJoin] }
  broken := { asked := [64, 0], treatments := [.acceptsJoin] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinsAreTreatedAsAsked.watch : Watch joinsAreTreatedAsAsked where read := observe packetsTreated

/-- MBS session data is forwarded to a low layer source specific multicast address when the Apply Action has FSSM set to 1, and replicated to the GTP-U peers when it has MBSU set to 1; with both, both are done. -/
abbrev mbsDataGoesAsAsked : Rule PacketTreated where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := bitOf x.asked 2 4 = true ∨ bitOf x.asked 2 5 = true
  demands x := (.multicasts ∈ x.treatments ↔ bitOf x.asked 2 4 = true) ∧ (.replicates ∈ x.treatments ↔ bitOf x.asked 2 5 = true)
  respected := { asked := [0, 24], treatments := [.multicasts, .replicates] }
  broken := { asked := [0, 24], treatments := [.multicasts] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsDataGoesAsAsked.watch : Watch mbsDataGoesAsAsked where read := observe packetsTreated

/-- When the Apply Action asks to notify the CP function (NOCP), the UP function tells it of the arrival of a downlink packet: in EPC the first one for the FAR, in 5GC the first one for each QoS flow of the FAR. The time while a DL Buffering Duration runs is left to `firstPacketIsNotified`, and so are the packets of which nothing is told. -/
abbrev arrivalIsNotifiedWhenAsked : Rule DownlinkArrival where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.flag = .nocp ∧ x.durationRuns = false ∧ (if x.epc then x.firstOfFar else x.firstOfFlow) = true
  demands x := x.notified = true
  respected := { flag := .nocp, firstOfFar := false, firstOfFlow := true, firstOfService := true, notified := true }
  broken := { flag := .nocp, firstOfFar := false, firstOfFlow := true, firstOfService := true, notified := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def arrivalIsNotifiedWhenAsked.watch : Watch arrivalIsNotifiedWhenAsked where read := observe downlinkArrivals

/-- Load or Overload Control Information given in a message. The fields are those of `ClauseNote.givesItsControlInformation`.
From: 29.244 6.2.3.3.1, 29.244 6.2.4.3.1 -/
structure ControlGiven where
  control : Control
  inForce : List Nat
  changed : List Nat := []
  carried : List Nat
deriving DecidableEq
/-- Whenever the UP function gives Load or Overload Control Information, the first time and later, it gives all of its node level information, even if only some of it changed. -/
abbrev controlInformationIsWhole : Rule ControlGiven where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.control = .load ∨ x.control = .overload
  demands x := ∀ p ∈ x.inForce, p ∈ x.carried
  respected := ⟨.load, [1, 2], [2], [1, 2]⟩
  broken := ⟨.load, [1, 2], [2], [2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlInformationIsWhole.watch : Watch controlInformationIsWhole where read := observeClause fun
  | .givesItsControlInformation c f h g => [(⟨c, f, h, g⟩ : ControlGiven)]
  | _ => []

/-- A response, and the last request from the node to which it goes, among those that it can answer: the one with its sequence number, if there is any.
From: 29.244 6.4 -/
structure ResponseNumbered where
  response : Message
  request : Message
deriving DecidableEq
/-- The requests seen: `byNumber` by their direction and number, `latest` by their direction and kind of response. -/
def responsesNumbered (es : List Event) : List (Nat × ResponseNumbered) :=
  let kindKey (from_ to : String) (kind : Nat) : Nat := both (oneWay from_ to) kind
  let step := fun (s : Std.TreeMap Nat Message × Std.TreeMap Nat Message × List (Nat × ResponseNumbered)) (m : Travelling) =>
    let (byNumber, latest, out) := s
    match m.message.responseKind with
    | some k => (byNumber.insert (requestKey m) m.message, latest.insert (kindKey m.source m.target k.value) m.message, out)
    | none =>
      let same : Option Message := (byNumber.get? (answerKey m)).filter fun (q : Message) => (Message.responseKind q).any fun (k : MessageKind) => k.value == m.message.typeValue
      match same.or (latest.get? (kindKey m.target m.source m.message.typeValue)) with
      | some q => (byNumber, latest, (m.number, ⟨m.message, q⟩) :: out)
      | none => s
  ((es.flatMap fun | .packet p => travelling p | _ => []).foldl step (∅, ∅, [])).2.2.reverse

/-- A response has the sequence number of its request, copied from there. A response whose number no request of its peer had is compared with the last request that it could answer; without such a request, for example because it came before the course, nothing is said of it. -/
abbrev responseHasTheNumberOfItsRequest : Rule ResponseNumbered where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.response.sequenceNumber = x.request.sequenceNumber
  respected := ⟨nodeMessage .heartbeatResponse 5 [], nodeMessage .heartbeatRequest 5 []⟩
  broken := ⟨nodeMessage .heartbeatResponse 6 [], nodeMessage .heartbeatRequest 5 []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseHasTheNumberOfItsRequest.watch : Watch responseHasTheNumberOfItsRequest where read := responsesNumbered

/-- A response for which no request waits should be discarded. The clause on unexpected messages makes this a duty: see `unexpectedResponseIsDiscarded`. -/
abbrev strayResponseShouldBeDiscarded : Rule (Handling [.discardsTheResponse]) where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .should
  actors := ["CP function", "UP function"]
  applies x := .noSuchRequest ∈ x.known
  demands x := x.done = true
  respected := ⟨.discardsTheResponse, [.noSuchRequest], true⟩
  broken := ⟨.discardsTheResponse, [.noSuchRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strayResponseShouldBeDiscarded.watch : Watch strayResponseShouldBeDiscarded where read := observe (handlings [.discardsTheResponse])

/-- A response that is not expected, such as one for which no request waits, is discarded. -/
abbrev unexpectedResponseIsDiscarded : Rule (Handling [.discardsTheResponse]) where
  sources := [⟨"29.244", "7.6.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := .noSuchRequest ∈ x.known
  demands x := x.done = true
  respected := ⟨.discardsTheResponse, [.noSuchRequest], true⟩
  broken := ⟨.discardsTheResponse, [.noSuchRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unexpectedResponseIsDiscarded.watch : Watch unexpectedResponseIsDiscarded where read := observe (handlings [.discardsTheResponse])

/-! ## Elements of messages -/

/-- Two grouped elements of one sort at the same level of a message. The fields are those of `ClauseNote.writesTwoGroups`.
From: 29.244 7.2.3.3 -/
structure GroupsWritten where
  samePurpose : Bool
  first : Nat
  second : Nat
deriving DecidableEq
/-- Two grouped elements of one sort at the same level of a message have the same IE type when they serve the same purpose, as a list, and different IE types when they serve different ones. -/
abbrev groupTypesFollowTheirPurpose : Rule GroupsWritten where
  sources := [⟨"29.244", "7.2.3.3"⟩]
  strength := .must
  actors := ["sender"]
  applies _ := True
  demands x := x.first = x.second ↔ x.samePurpose = true
  respected := ⟨true, 1, 1⟩
  broken := ⟨false, 1, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupTypesFollowTheirPurpose.watch : Watch groupTypesFollowTheirPurpose where read := observeClause fun
  | .writesTwoGroups p a b => [(⟨p, a, b⟩ : GroupsWritten)]
  | _ => []

/-- The IE types that two grouped elements get. The fields are those of `ClauseNote.namesTwoGroups`.
From: 29.244 7.2.3.3 -/
structure GroupsNamed where
  sameContent : Bool
  first : Nat
  second : Nat
deriving DecidableEq
/-- Grouped elements with different contents should not get the same IE type, even at different levels of the messages. -/
abbrev otherContentShouldHaveItsType : Rule GroupsNamed where
  sources := [⟨"29.244", "7.2.3.3"⟩]
  strength := .should
  actors := ["sender"]
  applies x := x.sameContent = false
  demands x := x.first ≠ x.second
  respected := ⟨false, 175, 176⟩
  broken := ⟨false, 175, 175⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherContentShouldHaveItsType.watch : Watch otherContentShouldHaveItsType where read := observeClause fun
  | .namesTwoGroups c a b => [(⟨c, a, b⟩ : GroupsNamed)]
  | _ => []

/-- The families of the UE IP address Pool Identities of a PDR, 4 or 6, in the order in which they are encoded.
From: 29.244 7.5.2.2 -/
structure PoolsNamed where
  families : List Nat
deriving DecidableEq
/-- When a PDR names one pool for the IPv4 address and another for the IPv6 address, the IPv4 pool is encoded first. -/
abbrev ipv4PoolComesFirst : Rule PoolsNamed where
  sources := [⟨"29.244", "7.5.2.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := 4 ∈ x.families ∧ 6 ∈ x.families
  demands x := x.families = [4, 6]
  respected := ⟨[4, 6]⟩
  broken := ⟨[6, 4]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipv4PoolComesFirst.watch : Watch ipv4PoolComesFirst where read := observeClause fun
  | .namesItsPools l => [(⟨l⟩ : PoolsNamed)]
  | _ => []

/-- A PDR that names a Traffic Endpoint: the elements of its PDI, and those of the endpoint.
From: 29.244 7.5.2.7 -/
structure EndpointUsed where
  pdi : Elements
  endpoint : Elements
deriving DecidableEq
/-- The PDRs of a session after each request, with each Traffic Endpoint (127) that their PDI names (131). -/
def endpointsUsed (s : PfcpStep) : List EndpointUsed := (sessionsAsked s).flatMap fun x => (pdrsIn x.after).flatMap fun p =>
  let pdi := p.elements.inside 2
  (pdi.contents 131).filterMap fun o => (ruleWith x.after 127 (number o)).map fun e => ⟨pdi, e.elements⟩
/-- When a Traffic Endpoint has the Source Interface Type (160), the PDRs that use this endpoint do not have it. -/
abbrev interfaceTypeIsGivenOnce : Rule EndpointUsed where
  sources := [⟨"29.244", "7.5.2.7"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.endpoint.has 160 = true
  demands x := x.pdi.has 160 = false
  respected := ⟨[(20, [1]), (131, [1])], [(160, [11])]⟩
  broken := ⟨[(20, [1]), (131, [1]), (160, [11])], [(160, [11])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interfaceTypeIsGivenOnce.watch : Watch interfaceTypeIsGivenOnce where read := observe endpointsUsed

/-- The elements of a Traffic Parameter Measurement Control Information.
From: 29.244 7.5.2.9 -/
structure TrafficMeasured where
  elements : Elements
deriving DecidableEq
/-- Those (323) in the SRRs that a request creates (212) or updates (213). One with a null length takes the measurement away. -/
def trafficMeasured (s : PfcpStep) : List TrafficMeasured := match s.happens with
  | .passes m _ => if isRequest m.message then ((m.message.all.within [212, 213] 323).filter (· != [])).map fun o => ⟨elementsOf o⟩ else []
  | _ => []
/-- A Traffic Parameter Measurement Control Information has a Measurement Period (64) or a Traffic Parameter Threshold (325). That one of them is missing when the other is there is not asked. -/
abbrev trafficMeasurementHasAPeriodOrAThreshold : Rule TrafficMeasured where
  sources := [⟨"29.244", "7.5.2.9"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.elements.has 64 = true ∨ x.elements.has 325 = true
  respected := ⟨[(124, [5]), (328, [4]), (64, [0, 0, 0, 9])]⟩
  broken := ⟨[(124, [5]), (328, [4])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficMeasurementHasAPeriodOrAThreshold.watch : Watch trafficMeasurementHasAPeriodOrAThreshold where read := observe trafficMeasured

/-! ## Changing a session -/

/-- Downlink packets in extended buffering in the UP function. The fields are those of `ClauseNote.buffersForLong`.
From: 29.244 7.5.4.1 -/
structure LongBuffering where
  byCp : Bool
  expired : Bool
  dropAsked : Bool
  applied : Octets := []
deriving DecidableEq
/-- While the UP function buffers downlink packets for an extended time and the CP function itself handles their expiration time, the CP function may ask for these packets to be dropped, with DROBU. When this time expires it has to: see `expiredBufferIsDropped`. -/
abbrev longBufferingMayBeDropped : Rule LongBuffering where
  sources := [⟨"29.244", "7.5.4.1"⟩]
  strength := .may
  actors := ["CP function"]
  applies x := x.byCp = true
  demands x := x.dropAsked = true
  respected := ⟨true, false, true, [12, 0]⟩
  broken := ⟨true, false, false, [12, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longBufferingMayBeDropped.watch : Watch longBufferingMayBeDropped where read := observeClause fun
  | .buffersForLong c e d a => [(⟨c, e, d, a⟩ : LongBuffering)]
  | _ => []

/-- When the CP function itself handles the DL Data Buffer Expiration Time and this time expires, it sends a PFCP Session Modification Request with DROBU, to drop the packets buffered, after which the Apply Action of the FARs asks to buffer the next downlink packets (BUFF) and to notify their arrival (NOCP). 5.2.4.3 only allows the request to drop: this difference is in the list of problems. -/
abbrev expiredBufferIsDropped : Rule LongBuffering where
  sources := [⟨"29.244", "7.5.4.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.byCp = true ∧ x.expired = true
  demands x := x.dropAsked = true ∧ bitOf x.applied 1 3 = true ∧ bitOf x.applied 1 4 = true
  respected := ⟨true, true, true, [12, 0]⟩
  broken := ⟨true, true, false, [12, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredBufferIsDropped.watch : Watch expiredBufferIsDropped where read := observeClause fun
  | .buffersForLong c e d a => [(⟨c, e, d, a⟩ : LongBuffering)]
  | _ => []

/-- The elements of a PFCP Session Modification Request that asks for immediate usage reports.
From: 29.244 7.5.4.1
Differs: FiveG.Pfcp.TracesStopped, which is a request that stops the trace and the measurement -/
structure UsageQueried where
  request : Elements
deriving DecidableEq
/-- The requests with the flag QAURR (bit 3 of element 49), or with a Query URR (77). -/
def usageQueried (s : PfcpStep) : List UsageQueried := match s.happens with
  | .passes m _ => if !m.message.is .sessionModificationRequest then [] else let l := m.message.all; if l.bit 49 3 || l.has 77 then [⟨l⟩] else []
  | _ => []
/-- A PFCP Session Modification Request asks for the usage of all the URRs with QAURR, or of some with Query URR, not both. -/
abbrev allUrrsOrSomeAreQueried : Rule UsageQueried where
  sources := [⟨"29.244", "7.5.4.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := ¬(x.request.bit 49 3 = true ∧ x.request.has 77 = true)
  respected := ⟨[(49, [4])]⟩
  broken := ⟨[(49, [4]), (77, [0, 81, 0, 4, 0, 0, 0, 1])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allUrrsOrSomeAreQueried.watch : Watch allUrrsOrSomeAreQueried where read := observe usageQueried

/-- The elements of the request that deactivates both the trace and the UE level measurement.
From: 29.244 7.5.4.1 -/
structure TracesStopped where
  request : Elements
deriving DecidableEq
/-- To deactivate both the trace and the UE level measurement, the CP function sends a Trace Information (152) with a null length, and no UE Level Measurements Configuration (353). -/
abbrev bothTracesStopWithOneElement : Rule TracesStopped where
  sources := [⟨"29.244", "7.5.4.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.request.first 152 = some [] ∧ x.request.has 353 = false
  respected := ⟨[(152, [])]⟩
  broken := ⟨[(152, []), (353, [])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothTracesStopWithOneElement.watch : Watch bothTracesStopWithOneElement where read := observeClause fun
  | .stopsBothTraces r => [(⟨elementsOf r⟩ : TracesStopped)]
  | _ => []

/-- A session related message that a UP function sends after the CP function changed the CP F-SEID of the session. Both are given by one number for the name of the CP function and the SEID.
From: 29.244 7.5.4.1, 29.244 7.5.9.1 -/
structure SentAfterTheChange where
  current : Nat
  used : Nat
deriving DecidableEq
/-- What is remembered to find them: `replaced`, for each F-SEID of a CP function that was given up, the one that took its place; `current`, those that took a place; `out`, the messages found, the latest first.
From: none, it is how a course is read -/
structure SeidChanges where
  replaced : Std.TreeMap Nat Nat := ∅
  current : Std.TreeMap Nat Unit := ∅
  out : List (Nat × SentAfterTheChange) := []
def SeidChanges.change (s : SeidChanges) (old new : Nat) : SeidChanges := if old == new then s else { s with replaced := (s.replaced.erase new).insert old new, current := (s.current.erase old).insert new () }
/-- The Session Report Requests that a UP function sends after a change, those sent again left out. The change is an accepted Session Modification Request with a CP F-SEID (57), or an accepted Session Report Response with one, which can come from another SMF. A new session may take a SEID that was given up. -/
def sentAfterTheChange (es : List Event) : List (Nat × SentAfterTheChange) :=
  ((pfcpSteps es).foldl (fun (s : SeidChanges) x => match x.happens with
    | .passes m q =>
      if m.message.is .sessionReportRequest then
        if (x.before.waiting.get? (requestKey m)).isSome then s else
        let used := contentKey m.target (m.message.seid.getD 0)
        match s.replaced.get? used with
        | some new => { s with out := (x.number, ⟨new, used⟩) :: s.out }
        | none => if (s.current.get? used).isSome then { s with out := (x.number, ⟨used, used⟩) :: s.out } else s
      else if m.message.is .sessionEstablishmentRequest then { s with replaced := s.replaced.erase (contentKey m.source (m.message.fseid.getD 0)) }
      else if !m.message.accepts then s
      else if m.message.is .sessionModificationResponse then match q with
        | some q => match q.message.fseid, m.message.seid, x.before.contentFor q with
          | some new, _, some c => s.change (contentKey q.source c.cpSeid) (contentKey q.source new)
          | _, _, _ => s
        | none => s
      else if m.message.is .sessionReportResponse then match q with
        | some q => match m.message.fseid with
          | some new => s.change (contentKey q.target (q.message.seid.getD 0)) (contentKey m.source new)
          | none => s
        | none => s
      else s
    | _ => s) {}).out.reverse
/-- Once the CP function has changed the CP F-SEID of a PFCP session, in a modification or in its response to a report, the UP function sends the next session related messages to the new F-SEID. A request sent again keeps the one that it had. -/
abbrev newCpFseidIsUsed : Rule SentAfterTheChange where
  sources := [⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.9.1"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.used = x.current
  respected := ⟨7, 7⟩
  broken := ⟨7, 8⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newCpFseidIsUsed.watch : Watch newCpFseidIsUsed where read := sentAfterTheChange

/-- The SGW-C changes the F-TEID of a Traffic Endpoint. `indicated`: it has received the Change F-TEID support Indication over S11 or S4.
From: 29.244 7.5.4.13 -/
structure EndpointFteidChanged where
  indicated : Bool
deriving DecidableEq
/-- The SGW-C changes the F-TEID of a Traffic Endpoint only if it has received the Change F-TEID support Indication. -/
abbrev endpointFteidNeedsTheIndication : Rule EndpointFteidChanged where
  sources := [⟨"29.244", "7.5.4.13"⟩]
  strength := .must
  actors := ["SGW-C", "CP function"]
  applies _ := True
  demands x := x.indicated = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endpointFteidNeedsTheIndication.watch : Watch endpointFteidNeedsTheIndication where read := observeClause fun
  | .changesAnEndpointFteid b => [(⟨b⟩ : EndpointFteidChanged)]
  | _ => []

/-- The UE deregistered from an access of an MA PDU session. The fields are those of `ClauseNote.leavesAnAccess`.
From: 29.244 7.5.4.16 -/
structure AccessLeft where
  provisioned : Bool
  sent : Option Octets
deriving DecidableEq
/-- When the UE deregisters from an access whose forwarding had been provisioned, the SMF removes it: the Update MAR has the Update Access Forwarding Action Information of this access with a null length. -/
abbrev accessForwardingIsTakenAway : Rule AccessLeft where
  sources := [⟨"29.244", "7.5.4.16"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.provisioned = true
  demands x := x.sent = some []
  respected := ⟨true, some []⟩
  broken := ⟨true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessForwardingIsTakenAway.watch : Watch accessForwardingIsTakenAway where read := observeClause fun
  | .leavesAnAccess p s => [(⟨p, s⟩ : AccessLeft)]
  | _ => []

/-! ## Values of elements -/

/-- The content of an Apply Action that a message carries.
From: 29.244 8.2.26 -/
structure ActionFlags where
  content : Octets
deriving DecidableEq
/-- The Apply Actions (44) in a message, those in a FAR included. -/
def actionFlags (s : PfcpStep) : List ActionFlags := (elementsSeen s).filterMap fun e => if e.type == 44 then some ⟨e.content⟩ else none
/-- In an Apply Action, EDRT is set together with FORW, and DDPN together with DROP or BUFF. The clause only says that they may be set in these cases, without the word that it has for NOCP, BDPN and DFRT; but the clauses that say how to ask for these two actions, 5.24.2.4 and 5.2.3.1 with 5.28.1, know no other combination. -/
abbrev redundancyAndDiscardFlagsHaveTheirAction : Rule ActionFlags where
  sources := [⟨"29.244", "8.2.26"⟩]
  strength := .must
  actors := ["CP function", "sender"]
  applies x := bitOf x.content 2 1 = true ∨ bitOf x.content 2 3 = true
  demands x := (bitOf x.content 2 1 = true → bitOf x.content 1 2 = true) ∧ (bitOf x.content 2 3 = true → bitOf x.content 1 1 = true ∨ bitOf x.content 1 3 = true)
  respected := ⟨[4, 4]⟩
  broken := ⟨[1, 1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyAndDiscardFlagsHaveTheirAction.watch : Watch redundancyAndDiscardFlagsHaveTheirAction where read := observe actionFlags

/-- A PDR that needs deep packet inspection is provisioned or activated. `announced`: the content of the Packet Inspection functionality that the UPF sent.
From: 29.244 8.2.250 -/
structure InspectionNeeded where
  announced : Octets
deriving DecidableEq
/-- The SMF provisions or activates a PDR that needs the deep packet inspection of the UPF only if the UPF, in the Packet Inspection functionality that it sent, set DPID to 1. A UPF that sends no such element may have the capability all the same, and is left out. -/
abbrev deepInspectionNeedsTheCapability : Rule InspectionNeeded where
  sources := [⟨"29.244", "8.2.250"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.announced ≠ []
  demands x := bitOf x.announced 1 3 = true
  respected := ⟨[4]⟩
  broken := ⟨[3]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deepInspectionNeedsTheCapability.watch : Watch deepInspectionNeedsTheCapability where read := observeClause fun
  | .needsDeepInspection a => [(⟨a⟩ : InspectionNeeded)]
  | _ => []

/-- In an Apply Action, DUPL is set together with DROP, FORW, BUFF or NOCP, and not with IPMA, IPMD, FSSM or MBSU. The clause only says with which flags it may be set; but as it allows only one of the actions at a time, no combination with these four others is left. -/
abbrev duplicationHasItsAction : Rule ActionFlags where
  sources := [⟨"29.244", "8.2.26"⟩]
  strength := .must
  actors := ["CP function", "sender"]
  applies x := bitOf x.content 1 5 = true
  demands x := (bitOf x.content 1 1 = true ∨ bitOf x.content 1 2 = true ∨ bitOf x.content 1 3 = true ∨ bitOf x.content 1 4 = true) ∧ bitOf x.content 1 6 = false ∧ bitOf x.content 1 7 = false ∧ bitOf x.content 2 4 = false ∧ bitOf x.content 2 5 = false
  respected := ⟨[18, 0]⟩
  broken := ⟨[48, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationHasItsAction.watch : Watch duplicationHasItsAction where read := observe actionFlags

/-! ## What a node says besides -/

/-- What a node says that it did, for the rules below. A vocabulary apart from `ClauseNote`, so that the rules on that one keep their meaning.
Differs: FiveG.Pfcp.ClauseNote, which has other acts
From: 29.244 6.4, 29.244 7.5.2.2 -/
inductive ClauseDetail where
  /-- The node retransmits a PFCP message. `source`, `target`: the IP address and UDP port from which and to which it sent the message first; `sourceAgain`, `targetAgain`: those of the retransmission. -/
  | sendsARequestAgain (source : Endpoint) (target : Endpoint) (sourceAgain : Endpoint) (targetAgain : Endpoint)
  /-- The UP function receives a request that replaces a predefined FAR, activated by the name of a predefined rule, with another predefined FAR, by the FAR ID of this one. `supported`: the UP function can overwrite the first in this way; `accepted`: it accepts the request. -/
  | isToldToReplaceAFar (supported : Bool) (accepted : Bool)
deriving DecidableEq
instance : Said ClauseDetail where
  words
    | .sendsARequestAgain .. => "PFCP single clause detail: sends a message again"
    | .isToldToReplaceAFar .. => "PFCP single clause detail: is told to replace a predefined FAR"
  data
    | .sendsARequestAgain a0 a1 a2 a3 => join [pack a0, pack a1, pack a2, pack a3]
    | .isToldToReplaceAFar a0 a1 => join [pack a0, pack a1]
  ofWords w o := let l := partsOf o; match w with
    | "PFCP single clause detail: sends a message again" => some (.sendsARequestAgain (part l 0) (part l 1) (part l 2) (part l 3))
    | "PFCP single clause detail: is told to replace a predefined FAR" => some (.isToldToReplaceAFar (part l 0) (part l 1))
    | _ => none
/-- What `f` finds in each of these acts, with the number of the event. -/
def observeClauseDetails {α : Type} (f : ClauseDetail → List α) (es : List Event) : List (Nat × α) := es.flatMap fun
  | .inside n _ _ what data => match (_root_.FiveG.Gtpu.Said.ofWords what data : Option ClauseDetail) with
    | some a => (f a).map (n, ·)
    | none => []
  | .packet _ => []

/-- The addresses and ports of a PFCP message and of its retransmission. The fields are those of `ClauseDetail.sendsARequestAgain`.
From: 29.244 6.4 -/
structure MessageRepeated where
  source : Endpoint
  target : Endpoint
  sourceAgain : Endpoint
  targetAgain : Endpoint
deriving DecidableEq
/-- A retransmitted PFCP message has the source and destination IP addresses and UDP ports of the one sent first. That its content is the same is in `retransmissionIsTheSame`. -/
abbrev retransmissionKeepsItsAddresses : Rule MessageRepeated where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.sourceAgain = x.source ∧ x.targetAgain = x.target
  respected := ⟨⟨[10, 0, 0, 1], 8805⟩, ⟨[10, 0, 0, 2], 8805⟩, ⟨[10, 0, 0, 1], 8805⟩, ⟨[10, 0, 0, 2], 8805⟩⟩
  broken := ⟨⟨[10, 0, 0, 1], 8805⟩, ⟨[10, 0, 0, 2], 8805⟩, ⟨[10, 0, 0, 1], 8806⟩, ⟨[10, 0, 0, 2], 8805⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionKeepsItsAddresses.watch : Watch retransmissionKeepsItsAddresses where read := observeClauseDetails fun
  | .sendsARequestAgain a b c d => [(⟨a, b, c, d⟩ : MessageRepeated)]
  | _ => []

/-- A request to replace an activated predefined FAR with another predefined one. The fields are those of `ClauseDetail.isToldToReplaceAFar`.
From: 29.244 7.5.2.2 -/
structure FarReplaced where
  supported : Bool
  accepted : Bool
deriving DecidableEq
/-- A UP function that cannot overwrite a predefined FAR, activated by the name of a predefined rule, with another predefined FAR rejects a request that asks for it. -/
abbrev replacementUnsupportedIsRejected : Rule FarReplaced where
  sources := [⟨"29.244", "7.5.2.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.supported = false
  demands x := x.accepted = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacementUnsupportedIsRejected.watch : Watch replacementUnsupportedIsRejected where read := observeClauseDetails fun
  | .isToldToReplaceAFar s a => [(⟨s, a⟩ : FarReplaced)]
  | _ => []

/-! ## The subjects -/

def clauseSays (node : String) (a : ClauseNote) (n : Nat) : Event := FiveG.Gtpu.say n (n * 1000) node a
def clauseDetails (node : String) (a : ClauseDetail) (n : Nat) : Event := FiveG.Gtpu.say n (n * 1000) node a

/-- Each rule of the general description and the procedures meets each of its cases once. -/
def singleClauseCourse1 : List Event := course (pair "smf" "upf" .n4 1 ++ [
  clauseSays "smf" (.changesItsAddress true false), clauseSays "smf-2" (.changesItsAddress false true),
  clauseSays "upf" (.comparesAField 21 true false), clauseSays "upf" (.comparesAField 23 false true), clauseSays "upf" (.comparesAField 93 false true),
  does "upf" (.treatsPacket { asked := [32, 0], treatments := [.acceptsJoin] }), does "upf" (.treatsPacket { asked := [64, 0], treatments := [.deniesJoin] }),
  does "upf" (.treatsPacket { asked := [0, 8], treatments := [.multicasts] }), does "upf" (.treatsPacket { asked := [0, 24], treatments := [.multicasts, .replicates] }),
  does "upf" (.seesArrival { flag := .nocp, firstOfFar := true, firstOfFlow := true, firstOfService := true, notified := true }),
  clauseSays "upf" (.givesItsControlInformation .load [1, 2] [2] [1, 2]), clauseSays "upf" (.givesItsControlInformation .overload [1, 2, 3] [] [1, 2, 3]),
  does "upf" (.handles .discardsTheResponse [.noSuchRequest] true),
  clauseSays "smf" (.writesTwoGroups true 1 1), clauseSays "smf" (.writesTwoGroups false 4 5), clauseSays "smf" (.namesTwoGroups false 175 176),
  goes "smf" "upf" (nodeMessage .heartbeatRequest 5 [ie 96 (octets 4 1)]), goes "upf" "smf" (nodeMessage .heartbeatResponse 5 [ie 96 (octets 4 1)])])

def singleClauseSubject1 : Subject where
  title := "PFCP: what single clauses on the procedures ask besides"
  members := [⟨addressChangesInAModification.watch⟩, ⟨matchFieldsStandForHeaders.watch⟩, ⟨joinsAreTreatedAsAsked.watch⟩, ⟨mbsDataGoesAsAsked.watch⟩, ⟨arrivalIsNotifiedWhenAsked.watch⟩, ⟨controlInformationIsWhole.watch⟩,
    ⟨responseHasTheNumberOfItsRequest.watch⟩, ⟨strayResponseShouldBeDiscarded.watch⟩, ⟨unexpectedResponseIsDiscarded.watch⟩, ⟨groupTypesFollowTheirPurpose.watch⟩, ⟨otherContentShouldHaveItsType.watch⟩]
  scenario := singleClauseCourse1
  together := Or.inr (by decide +kernel)

/-- A session whose PDR uses a Traffic Endpoint, with an SRR that measures a traffic parameter; two queries of usage; a modification that gives a new CP F-SEID, and a report to it; then a report to which another SMF answers, and the next one, which goes to that SMF. -/
def singleClauseCourse2 : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 7 [group 127 [ie 131 [1], fromAddress 1, ie 160 [11]], group 1 [pdrId 1, ie 29 [0, 0, 0, 9], group 2 [fromSide 1, ie 131 [1]], farId 1], far 1 4, group 3 [farId 2, ie 44 [4, 4]], group 3 [farId 3, ie 44 [2, 1]], group 3 [farId 4, ie 44 [18, 0]],
    group 212 [ie 215 [1], group 323 [ie 124 [5], ie 328 [4], ie 64 (octets 4 9)]]], established 1 7 9,
  modify 2 9 [ie 49 [4]], modified 2 7, modify 3 9 [group 77 [urrId 1]], modified 3 7,
  modify 4 9 [seidIs 17 1], modified 4 17, report 1 17 [ie 39 [1], group 83 [pdrId 1]], reported 1 9,
  report 2 17 [ie 39 [1], group 83 [pdrId 1]], goes "smf-2" "upf" (sessionMessage .sessionReportResponse 9 2 [causeIs 1, seidIs 27 3]), reported 2 9,
  clauseSays "smf" (.namesItsPools [4, 6]), clauseSays "sgw-c" (.changesAnEndpointFteid true), clauseSays "smf" (.leavesAnAccess true (some [])), clauseSays "smf" (.needsDeepInspection [4]),
  clauseSays "smf" (.buffersForLong true false true [12, 0]), clauseSays "smf" (.buffersForLong true true true [12, 0]), clauseSays "smf" (.stopsBothTraces (ie 152 [])),
  clauseDetails "smf" (.sendsARequestAgain ⟨[10, 0, 0, 1], 8805⟩ ⟨[10, 0, 0, 2], 8805⟩ ⟨[10, 0, 0, 1], 8805⟩ ⟨[10, 0, 0, 2], 8805⟩), clauseDetails "upf" (.isToldToReplaceAFar false false)])

def singleClauseSubject2 : Subject where
  title := "PFCP: what notes and single clauses on the elements ask besides"
  members := [⟨ipv4PoolComesFirst.watch⟩, ⟨interfaceTypeIsGivenOnce.watch⟩, ⟨trafficMeasurementHasAPeriodOrAThreshold.watch⟩, ⟨longBufferingMayBeDropped.watch⟩, ⟨expiredBufferIsDropped.watch⟩, ⟨allUrrsOrSomeAreQueried.watch⟩,
    ⟨bothTracesStopWithOneElement.watch⟩, ⟨newCpFseidIsUsed.watch⟩, ⟨endpointFteidNeedsTheIndication.watch⟩, ⟨accessForwardingIsTakenAway.watch⟩, ⟨redundancyAndDiscardFlagsHaveTheirAction.watch⟩, ⟨deepInspectionNeedsTheCapability.watch⟩,
    ⟨duplicationHasItsAction.watch⟩, ⟨retransmissionKeepsItsAddresses.watch⟩, ⟨replacementUnsupportedIsRejected.watch⟩]
  scenario := singleClauseCourse2
  together := Or.inr (by decide +kernel)

/-! ## Pairs -/

/-- Packets to be forwarded and duplicated, of which the redundant copies are to be eliminated. -/
def duplication_redundancy : Agree duplicationHasItsAction redundancyAndDiscardFlagsHaveTheirAction := ⟨⟨[18, 1]⟩, by decide +kernel⟩
/-- No Apply Action that 8.2.26 allows asks for joins and for MBS data at once; if one did, the UP function could still do both. -/
def joins_mbs : Agree joinsAreTreatedAsAsked mbsDataGoesAsAsked := ⟨{ asked := [32, 24], treatments := [.acceptsJoin, .multicasts, .replicates] }, by decide +kernel⟩

end FiveG.Pfcp
