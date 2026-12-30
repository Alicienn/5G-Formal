import FiveG.Pfcp.NodeElements

/-! Who starts the PFCP procedures and over which reference points, which response each request gets, and what its cause says (29.244 6.2.2, 6.2.5 to 6.2.9, 6.3, 7.4). What a request does to a PFCP session is in `SessionProcedures.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## Requests and responses -/

/-- A request that a node received, and what it sent back. `supportedVersion`: the node supports the PFCP version in its header. `answer`: `none` when nothing came back.
From: 29.244 6.2.2.2, 29.244 6.2.6.2.2 -/
structure RequestFate where
  request : MessageKind
  supportedVersion : Bool := true
  answer : Option MessageKind
deriving DecidableEq
/-- The requests of 6.3 and 7.4. -/
def answeredRequests : List MessageKind := [.sessionEstablishmentRequest, .sessionModificationRequest, .sessionDeletionRequest, .sessionReportRequest, .heartbeatRequest, .pfdManagementRequest, .associationSetupRequest, .associationUpdateRequest, .associationReleaseRequest, .nodeReportRequest, .sessionSetDeletionRequest, .sessionSetModificationRequest]
def MessageKind.response (k : MessageKind) : Option MessageKind := (exchanges.find? (·.1 = k)).map (·.2)
/-- The header is whole, and the elements fill the message. A Heartbeat Request also has its Recovery Time Stamp: 7.6.6 asks for no response without it. -/
def Message.wellFormed (m : Message) : Bool :=
  let o := (m.field .elements).getD []
  m.octets.length == m.lengthField + 4 && elementsFit o.length o && (!m.is .heartbeatRequest || (m.element 96).isSome)
def supportsVersion (n : PfcpNode) (v : Nat) : Bool := v == 1 || n.config.any fun c => c.highestVersion == v
def requestFates (s : PfcpStep) : List RequestFate :=
  let fate (q : Travelling) (a : Option MessageKind) : List RequestFate := if !q.message.wellFormed then [] else
    q.message.kind?.toList.map fun k => ⟨k, supportsVersion (s.before.node q.target) q.message.version, a⟩
  match s.happens with
  | .passes m (some q) => fate q m.message.kind?
  | .passes m none => if m.message.is .versionNotSupportedResponse then ((s.before.node m.source).lastReceived.toList.filter fun q => q.source == m.target && q.message.responseKind.isSome).flatMap fun q => fate q (some .versionNotSupportedResponse) else []
  | .unanswered q => fate q none
  | _ => []

/-- Each request gets the response that corresponds to it. A Heartbeat Request gets it at any time, even from an unknown peer. -/
abbrev requestsAreAnswered : Rule RequestFate where
  sources := [⟨"29.244", "6.2.2.2"⟩, ⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "6.2.7.2.2"⟩, ⟨"29.244", "6.2.7.3.2"⟩, ⟨"29.244", "6.2.8.3"⟩, ⟨"29.244", "6.2.9.3"⟩, ⟨"29.244", "7.4.5.2.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.2"⟩, ⟨"29.244", "6.3.2.3"⟩, ⟨"29.244", "6.3.3.3"⟩, ⟨"29.244", "6.3.4.3"⟩, ⟨"29.244", "6.3.5.3"⟩, ⟨"29.244", "6.4"⟩, ⟨"23.502", "4.4.1.2"⟩, ⟨"23.502", "4.4.1.3"⟩, ⟨"23.502", "4.4.1.4"⟩, ⟨"23.502", "4.4.2.2"⟩, ⟨"23.502", "4.4.3.1"⟩, ⟨"23.502", "4.4.3.4"⟩, ⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.request ∈ answeredRequests ∧ x.supportedVersion = true
  demands x := x.answer = x.request.response
  respected := ⟨.heartbeatRequest, true, some .heartbeatResponse⟩
  broken := ⟨.heartbeatRequest, true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- A request without response is judged when its receiver has had its time, or, in a capture, when it sends something else more than ten seconds later. -/
def requestsAreAnswered.watch : Watch requestsAreAnswered where read := observe requestFates

/-- A request with a PFCP version that the receiver does not support gets a PFCP Version Not Supported Response. -/
abbrev unsupportedVersionIsAnswered : Rule RequestFate where
  sources := [⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "7.6.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.supportedVersion = false
  demands x := x.answer = some .versionNotSupportedResponse
  respected := ⟨.associationSetupRequest, false, some .versionNotSupportedResponse⟩
  broken := ⟨.associationSetupRequest, false, some .associationSetupResponse⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedVersionIsAnswered.watch : Watch unsupportedVersionIsAnswered where read := observe requestFates

/-- A response, with the request that it answers.
From: 29.244 6.2.2.3 -/
structure ResponseOccasion where
  response : MessageKind
  request : Option MessageKind
deriving DecidableEq
def responseOccasions (s : PfcpStep) : List ResponseOccasion := match s.happens with
  | .passes m q => if (s.before.node m.target).lastSent.isNone then [] else m.message.kind?.toList.map fun k => ⟨k, q.bind (·.message.kind?)⟩
  | _ => []

/-- A Heartbeat Response, and the responses to a Node Report, a Session Set Deletion and a Session Set Modification Request, are sent as the reply to such a request. -/
abbrev responsesFollowRequests : Rule ResponseOccasion where
  sources := [⟨"29.244", "6.2.2.3"⟩, ⟨"29.244", "7.4.5.2.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.response ∈ [.heartbeatResponse, .nodeReportResponse, .sessionSetDeletionResponse, .sessionSetModificationResponse]
  demands x := ∃ q ∈ x.request, q.response = some x.response
  respected := ⟨.heartbeatResponse, some .heartbeatRequest⟩
  broken := ⟨.heartbeatResponse, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responsesFollowRequests.watch : Watch responsesFollowRequests where read := observe responseOccasions

/-! ## Who sends what, and where -/

/-- A message, the function that sends it, and the reference points between the two nodes.
From: 29.244 7.4.5.1.1, 29.244 7.4.6.1, 29.244 7.4.7.1 -/
structure MessageRoute where
  kind : MessageKind
  sender : Side
  interfaces : List Interface
deriving DecidableEq
/-- The functions that send a message, and the reference points on which they do, when not all do on all. -/
def MessageKind.route : MessageKind → Option (List Side × List Interface)
  | .pfdManagementRequest => some ([.cp], [.sxb, .sxc, .n4])
  | .pfdManagementResponse => some ([.up], [.sxb, .sxc, .n4])
  | .associationReleaseRequest => some ([.cp], allInterfaces)
  | .associationReleaseResponse => some ([.up], allInterfaces)
  | .nodeReportRequest => some ([.up], allInterfaces)
  | .nodeReportResponse => some ([.cp], allInterfaces)
  | .sessionSetDeletionRequest | .sessionSetDeletionResponse => some ([.cp, .up], [.sxa, .sxb, .n4])
  | .sessionSetModificationRequest => some ([.cp], [.sxb, .n4])
  | .sessionSetModificationResponse => some ([.up], [.sxb, .n4])
  | .sessionEstablishmentRequest | .sessionModificationRequest | .sessionDeletionRequest | .sessionReportResponse => some ([.cp], allInterfaces)
  | .sessionEstablishmentResponse | .sessionModificationResponse | .sessionDeletionResponse | .sessionReportRequest => some ([.up], allInterfaces)
  | _ => none
def messageRoutes (s : PfcpStep) : List MessageRoute := match s.happens with
  | .passes m _ => match m.message.kind?, s.before.side m.source m.target with
    | some k, some side => [⟨k, side, s.before.interfaces m.source m.target⟩]
    | _, _ => []
  | _ => []

/-- These messages are sent by the function that the text names, over a reference point for which it defines them. -/
abbrev messagesGoTheirWay : Rule MessageRoute where
  sources := [⟨"29.244", "6.2.5.2"⟩, ⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "6.2.8.1"⟩, ⟨"29.244", "6.2.8.3"⟩, ⟨"29.244", "6.2.9.2"⟩, ⟨"29.244", "6.2.9.3"⟩, ⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.5.2.1"⟩, ⟨"29.244", "7.4.6.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "7.4.7.2"⟩, ⟨"29.244", "6.3.2.2"⟩, ⟨"29.244", "6.3.2.3"⟩, ⟨"29.244", "6.3.3.2"⟩, ⟨"29.244", "6.3.3.3"⟩, ⟨"29.244", "6.3.4.2"⟩, ⟨"29.244", "6.3.4.3"⟩, ⟨"29.244", "6.3.5.1"⟩, ⟨"29.244", "6.3.5.2"⟩, ⟨"29.244", "6.3.5.3"⟩, ⟨"29.244", "7.5.2.1"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.8.1"⟩, ⟨"29.244", "7.5.9.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.kind.route.isSome = true ∧ x.interfaces ≠ []
  demands x := ∃ r ∈ x.kind.route, x.sender ∈ r.1 ∧ ∃ i ∈ x.interfaces, i ∈ r.2
  respected := ⟨.nodeReportRequest, .up, [.n4]⟩
  broken := ⟨.nodeReportRequest, .cp, [.n4]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesGoTheirWay.watch : Watch messagesGoTheirWay where read := observe messageRoutes

/-- Whether a function starts a procedure with this request.
From: 29.244 6.2.6.1, 29.244 6.2.7.1, 29.244 6.2.8.1 -/
structure ProcedureStart where
  side : Side
  request : MessageKind
  starts : Bool
deriving DecidableEq
/-- The procedures that the text lets a function start. -/
def mayStart : List (Side × MessageKind) :=
  [(.cp, .heartbeatRequest), (.up, .heartbeatRequest), (.cp, .pfdManagementRequest), (.cp, .associationSetupRequest), (.up, .associationSetupRequest),
   (.cp, .associationUpdateRequest), (.up, .associationUpdateRequest), (.cp, .associationReleaseRequest),
   (.cp, .sessionEstablishmentRequest)]
def procedureStarts (s : PfcpStep) : List ProcedureStart := match s.happens with
  | .passes m _ => match m.message.kind?, s.before.side m.source m.target with
    | some k, some side => if m.message.responseKind.isSome then [⟨side, k, true⟩] else []
    | _, _ => []
  | _ => []

/-- Either function may send Heartbeat Requests, set up an association and update it; the CP function may provision PFDs, release the association, and establish PFCP sessions. -/
abbrev mayStartProcedures : Rule ProcedureStart where
  sources := [⟨"29.244", "6.2.2.2"⟩, ⟨"29.244", "6.2.5.1"⟩, ⟨"29.244", "6.2.6.1"⟩, ⟨"29.244", "6.2.7.1"⟩, ⟨"29.244", "6.2.8.1"⟩, ⟨"29.244", "5.8.2"⟩, ⟨"29.244", "5.2.1A.4"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := (x.side, x.request) ∈ mayStart
  demands x := x.starts = true
  respected := ⟨.up, .associationSetupRequest, true⟩
  broken := ⟨.up, .associationSetupRequest, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartProcedures.watch : Watch mayStartProcedures where read := observe procedureStarts

/-- PFCP entities that belong to the same function. `associated`: the function has an association with the peer node to which the target belongs. `probes`: the entity sends a Heartbeat Request to it.
From: 29.244 6.2.2.2 -/
structure EntityProbe where
  severalEntities : Bool
  associated : Bool
  probes : Bool
deriving DecidableEq
/-- The names configured with the same Node ID: the PFCP entities of the same function. -/
def PfcpNet.entitiesWith (s : PfcpNet) (n : String) : List String := match (s.node n).config with
  | some c => s.nodes.toList.filterMap fun (_, x) => if x.config.any fun d => d.nodeId == c.nodeId then some x.name else none
  | none => [n]
def entityProbes (s : PfcpStep) : List EntityProbe := match s.happens with
  | .passes m _ =>
    let a := s.before.entitiesWith m.source; let b := s.before.entitiesWith m.target
    [⟨1 < a.length || 1 < b.length, a.any fun x => b.any fun y => s.before.associated x y, m.message.is .heartbeatRequest⟩]
  | _ => []

/-- When several PFCP entities belong to one function, each may send Heartbeat Requests to each PFCP entity of a peer node with which there is an association. -/
abbrev everyEntityMayProbe : Rule EntityProbe where
  sources := [⟨"29.244", "6.2.2.2"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.severalEntities = true ∧ x.associated = true
  demands x := x.probes = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyEntityMayProbe.watch : Watch everyEntityMayProbe where read := observe entityProbes

/-- Why a node started a procedure, and the request that it sent.
From: 29.244 6.2.6.1, 29.244 6.2.7.1, 29.244 6.2.8.1, 29.244 6.2.9.1 -/
structure PurposeServed where
  purpose : Purpose
  request : Option MessageKind
deriving DecidableEq
/-- The request that starts the procedure for this purpose. -/
def Purpose.request : Purpose → MessageKind
  | .setUpAssociation => .associationSetupRequest
  | .modifyAssociation => .associationUpdateRequest
  | .endAssociation => .associationReleaseRequest
  | .reportNodeInformation => .nodeReportRequest
  | .deleteSessionsOfPartialFailure => .sessionSetDeletionRequest
  | .moveSessionReports => .sessionSetModificationRequest
  | .provisionPfds => .pfdManagementRequest
  | .establishSession => .sessionEstablishmentRequest
  | .modifySession | .requestEndMarkers => .sessionModificationRequest
  | .deleteSession => .sessionDeletionRequest
  | .reportSession => .sessionReportRequest
def purposesServed (s : PfcpStep) : List PurposeServed := match s.happens with
  | .acts n (.sentFor p) => [⟨p, (s.before.node n).lastSent.bind (·.message.kind?)⟩]
  | _ => []

/-- An association is set up, modified and terminated with its procedure; what is not related to one session is reported with the Node Report; the sessions affected by a partial failure are deleted with the Session Set Deletion; their reports are moved with the Session Set Modification; PFDs are provisioned with the PFD Management.
A PFCP session is set up, modified and deleted with the procedure of that name; End Marker packets are asked for with the Session Modification; what is related to one session is reported with the Session Report. -/
abbrev eachPurposeHasItsProcedure : Rule PurposeServed where
  sources := [⟨"29.244", "6.2.5.2"⟩, ⟨"29.244", "6.2.6.1"⟩, ⟨"29.244", "6.2.7.1"⟩, ⟨"29.244", "6.2.8.1"⟩, ⟨"29.244", "6.2.9.1"⟩, ⟨"29.244", "6.2.9.2"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.6.1"⟩, ⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "5.3.2"⟩, ⟨"29.244", "6.3.2.1"⟩, ⟨"29.244", "6.3.2.2"⟩, ⟨"29.244", "6.3.3.1"⟩, ⟨"29.244", "6.3.3.2"⟩, ⟨"29.244", "6.3.4.1"⟩, ⟨"29.244", "6.3.4.2"⟩, ⟨"29.244", "6.3.5.1"⟩, ⟨"29.244", "6.3.5.2"⟩, ⟨"23.502", "4.4.1.2"⟩, ⟨"23.502", "4.4.1.3"⟩, ⟨"23.502", "4.4.1.4"⟩, ⟨"23.502", "4.4.2.2"⟩, ⟨"23.502", "4.4.3.2"⟩, ⟨"23.502", "4.4.3.3"⟩, ⟨"23.502", "4.4.3.4"⟩, ⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.request = some x.purpose.request
  respected := ⟨.endAssociation, some .associationReleaseRequest⟩
  broken := ⟨.endAssociation, some .associationUpdateRequest⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachPurposeHasItsProcedure.watch : Watch eachPurposeHasItsProcedure where read := observe purposesServed

/-! ## What the cause says -/

/-- The cause of a response. `done`: the node has done all that the request asks for; `none`: not known. `nodeKnown`: the Node ID in the request is one that it knows.
From: 29.244 6.2.6.2.2, 29.244 6.2.7.2.2, 29.244 6.2.9.3 -/
structure CauseGiven where
  request : MessageKind
  done : Option Bool := none
  nodeKnown : Option Bool := none
  cause : Nat
deriving DecidableEq
/-- The values of the Cause for an acceptance, and for a rejection. -/
def accepting (cause : Nat) : Bool := 1 ≤ cause && cause ≤ 63
def rejecting (cause : Nat) : Bool := 64 ≤ cause && cause ≤ 255
def causesGiven (s : PfcpStep) : List CauseGiven := match s.happens with
  | .passes m (some q) => match q.message.kind?, m.message.cause with
    | some k, some c =>
      let known := match q.message.element 60 with
        | none => none
        | some id => if s.before.associated m.source m.target then (s.before.toldBy m.target m.source).nodeId.map (· == id) else if (s.before.node m.source).config.isSome then some false else none
      [⟨k, (s.before.node m.source).handled, if q.message.is .associationUpdateRequest then known else none, c⟩]
    | _, _ => []
  | _ => []

/-- The cause is a successful one when the node has done what the request asks for, and an error cause otherwise. For PFDs, node reports and session reports, and for the establishment and the modification of a session, the successful cause is "success", 1. When PFDs fail, or a session is not established or modified as asked, other rules say the cause. -/
abbrev causeTellsTheOutcome : Rule CauseGiven where
  sources := [⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "6.2.7.2.2"⟩, ⟨"29.244", "6.2.7.3.2"⟩, ⟨"29.244", "6.2.9.3"⟩, ⟨"29.244", "6.3.2.3"⟩, ⟨"29.244", "6.3.3.3"⟩, ⟨"29.244", "6.3.4.3"⟩, ⟨"29.244", "6.3.5.3"⟩, ⟨"29.244", "8.2.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x :=
    x.done.isSome = true ∧ (x.request ∈ [.associationSetupRequest, .associationUpdateRequest, .nodeReportRequest, .sessionReportRequest]
      ∨ x.request ∈ [.pfdManagementRequest, .sessionEstablishmentRequest, .sessionModificationRequest, .sessionDeletionRequest] ∧ x.done = some true)
  demands x :=
    if x.done = some true then (if x.request ∈ [.pfdManagementRequest, .nodeReportRequest, .sessionReportRequest, .sessionEstablishmentRequest, .sessionModificationRequest] then x.cause = 1 else accepting x.cause = true) else rejecting x.cause = true
  respected := { request := .associationUpdateRequest, done := some false, nodeKnown := some false, cause := 72 }
  broken := { request := .associationUpdateRequest, done := some false, cause := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeTellsTheOutcome.watch : Watch causeTellsTheOutcome where read := observe causesGiven

/-- An Association Update Request with a Node ID that the receiver does not know gets an error cause. -/
abbrev unknownNodeIsRefused : Rule CauseGiven where
  sources := [⟨"29.244", "6.2.7.2.2"⟩, ⟨"29.244", "6.2.7.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.request = .associationUpdateRequest ∧ x.nodeKnown = some false
  demands x := rejecting x.cause = true
  respected := { request := .associationUpdateRequest, done := some false, nodeKnown := some false, cause := 72 }
  broken := { request := .associationUpdateRequest, nodeKnown := some false, cause := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownNodeIsRefused.watch : Watch unknownNodeIsRefused where read := observe causesGiven

/-- The UP function answers an Association Release Request with a successful cause. -/
abbrev releaseIsAlwaysAccepted : Rule CauseGiven where
  sources := [⟨"29.244", "6.2.8.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.request = .associationReleaseRequest
  demands x := accepting x.cause = true
  respected := { request := .associationReleaseRequest, cause := 1 }
  broken := { request := .associationReleaseRequest, cause := 77 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIsAlwaysAccepted.watch : Watch releaseIsAlwaysAccepted where read := observe causesGiven

/-- What a node makes of the response to its request.
From: 29.244 6.2.5.2, 29.244 6.2.9.2, 29.244 6.3.2.2, 29.244 6.3.5.2 -/
structure ResponseTaken where
  request : MessageKind
  cause : Nat
  /-- It considers that what it asked for is done. -/
  believesDone : Option Bool := none
  /-- It goes on as 5.42 says for PFDs, or 5.2.9 for a session. -/
  asPartial : Option Bool := none
  /-- It continues with the procedure that made it send the request. -/
  goesOn : Option Bool := none
  /-- The CP function announced the PSUCC feature. -/
  partialAnnounced : Bool := false
deriving DecidableEq
def responsesTaken (s : PfcpStep) : List ResponseTaken :=
  let of (n : String) (d p g : Option Bool) : List ResponseTaken := ((s.before.node n).lastReceived.bind fun m => match exchanges.find? (·.2.value = m.message.typeValue), m.message.cause with
    | some e, some c => some { request := e.1, cause := c, believesDone := d, asPartial := p, goesOn := g, partialAnnounced := (s.before.cpAnnounces m.source n .partialSuccess).getD false }
    | _, _ => none).toList
  match s.happens with
  | .acts n (.believesDone b) => of n (some b) none none
  | .acts n (.treatsAsPartial b) => of n none (some b) none
  | .acts n (.did .goesOn b) => of n none none (some b)
  | _ => []

/-- After a response with the cause "success", the CP function considers the PFDs provisioned as requested, and the UP function considers the information of its node report or session report delivered. -/
abbrev successMeansDone : Rule ResponseTaken where
  sources := [⟨"29.244", "6.2.5.2"⟩, ⟨"29.244", "6.2.9.2"⟩, ⟨"29.244", "6.3.5.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.request ∈ [.pfdManagementRequest, .nodeReportRequest, .sessionReportRequest] ∧ x.cause = 1 ∧ x.believesDone.isSome = true
  demands x := x.believesDone = some true
  respected := { request := .nodeReportRequest, cause := 1, believesDone := some true }
  broken := { request := .nodeReportRequest, cause := 1, believesDone := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successMeansDone.watch : Watch successMeansDone where read := observe responsesTaken

/-- After a response with the cause "success" to its request to establish, modify or delete a PFCP session, the CP function continues with the procedure that made it send the request. -/
abbrev successLetsTheProcedureGoOn : Rule ResponseTaken where
  sources := [⟨"29.244", "6.3.2.2"⟩, ⟨"29.244", "6.3.3.2"⟩, ⟨"29.244", "6.3.4.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.request ∈ [.sessionEstablishmentRequest, .sessionModificationRequest, .sessionDeletionRequest] ∧ x.cause = 1 ∧ x.goesOn.isSome = true
  demands x := x.goesOn = some true
  respected := { request := .sessionDeletionRequest, cause := 1, goesOn := some true }
  broken := { request := .sessionDeletionRequest, cause := 1, goesOn := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successLetsTheProcedureGoOn.watch : Watch successLetsTheProcedureGoOn where read := observe responsesTaken

/-- After a response with the cause "Request partially accepted", 3, the CP function behaves as 5.42 says for PFDs, and as 5.2.9 says for the establishment or the modification of a session if it had announced the PSUCC feature. -/
abbrev partialSuccessHasItsClause : Rule ResponseTaken where
  sources := [⟨"29.244", "6.2.5.2"⟩, ⟨"29.244", "6.3.2.2"⟩, ⟨"29.244", "6.3.3.2"⟩, ⟨"29.244", "5.2.9"⟩, ⟨"29.244", "5.42"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := (x.request = .pfdManagementRequest ∨ x.request ∈ [.sessionEstablishmentRequest, .sessionModificationRequest] ∧ x.partialAnnounced = true) ∧ x.cause = 3 ∧ x.asPartial.isSome = true
  demands x := x.asPartial = some true
  respected := { request := .pfdManagementRequest, cause := 3, asPartial := some true }
  broken := { request := .pfdManagementRequest, cause := 3, asPartial := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialSuccessHasItsClause.watch : Watch partialSuccessHasItsClause where read := observe responsesTaken

/-! ## PFCP Version Not Supported Response -/

/-- A PFCP Version Not Supported Response. `afterHeader`: the octets that follow the header. `highest`: the highest version that the sender supports, if it is known.
From: 29.244 7.4.4.7 -/
structure VersionRefusal where
  version : Nat
  highest : Option Nat := none
  afterHeader : Octets := []
deriving DecidableEq
def versionRefusals (s : PfcpStep) : List VersionRefusal := match s.happens with
  | .passes m _ => if m.message.is .versionNotSupportedResponse then [⟨m.message.version, (s.before.node m.source).config.map (·.highestVersion), (m.message.field .elements).getD []⟩] else []
  | _ => []

/-- A PFCP Version Not Supported Response contains only the PFCP header. -/
abbrev versionRefusalIsOnlyAHeader : Rule VersionRefusal where
  sources := [⟨"29.244", "7.4.4.7"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.afterHeader = []
  respected := { version := 1, highest := some 1 }
  broken := { version := 1, afterHeader := [0, 19, 0, 1, 64] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def versionRefusalIsOnlyAHeader.watch : Watch versionRefusalIsOnlyAHeader where read := observe versionRefusals

/-- The version in its header is the highest that the sender supports. -/
abbrev versionRefusalTellsTheHighest : Rule VersionRefusal where
  sources := [⟨"29.244", "7.4.4.7"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.highest.isSome = true
  demands x := x.highest = some x.version
  respected := { version := 1, highest := some 1 }
  broken := { version := 1, highest := some 2 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def versionRefusalTellsTheHighest.watch : Watch versionRefusalTellsTheHighest where read := observe versionRefusals

end FiveG.Pfcp
