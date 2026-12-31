import FiveG.Pfcp.AssociationRelease
import FiveG.Pfcp.DataForwarding

/-! What an established PFCP association means for both functions: Node IDs, addresses, duties, vendor-specific elements, Error Indications, user plane paths, suspended connections, and the Enhanced PFCP Association Release (29.244 5.8 to 5.10A, 5.12, 5.18). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## One association for a pair, a Node ID for a function -/

/-- A PFCP association that has just been set up, seen from one of its functions. `samePeer`: how many other associations it has with the same peer function, known by its Node ID, at another address. `otherPeers`: how many with other functions.
From: 29.244 5.8.1 -/
structure AssociationCount where
  samePeer : Nat
  otherPeers : Nat
deriving DecidableEq
def associationCounts (s : PfcpStep) : List AssociationCount := match s.happens with
  | .passes r (some q) => if !(r.message.is .associationSetupResponse && r.message.accepts) then [] else
    let of (me peer : String) (id : Option Octets) : AssociationCount :=
      let others := s.before.nodes.toList.filterMap fun (_, p) => if p.name != peer && p.name != me && s.before.associated me p.name then some (s.before.toldBy p.name me).nodeId else none
      ⟨(others.filter fun o => o.isSome && o == id).length, (others.filter fun o => o.isSome && o != id).length⟩
    [of r.target r.source (r.message.element 60), of q.target q.source (q.message.element 60)]
  | _ => []

/-- Only one PFCP association is set up between a CP function and a UP function, even if they have several IP addresses. -/
abbrev oneAssociationForAPair : Rule AssociationCount where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.samePeer = 0
  respected := ⟨0, 1⟩
  broken := ⟨1, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneAssociationForAPair.watch : Watch oneAssociationForAPair where read := observe associationCounts

/--  -/
abbrev severalPeersMayBeAssociated : Rule AssociationCount where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := 1 ≤ x.otherPeers
  respected := ⟨0, 1⟩
  broken := ⟨0, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalPeersMayBeAssociated.watch : Watch severalPeersMayBeAssociated where read := observe associationCounts

/-- The Node ID in a PFCP node related message; its type is 0 for an IPv4 address, 1 for an IPv6 address, 2 for an FQDN. `kind`: the message. `agreed`: the one that the sender gave when the association was set up, if it exists. `several`: whether the sender exposes more than one IP address for the signalling of the association, when known.
From: 29.244 5.8.1 -/
structure NodeIdSent where
  kind : MessageKind
  nodeId : Octets
  agreed : Option Octets := none
  several : Option Bool := none
deriving DecidableEq
def nodeIdsSent (s : PfcpStep) : List NodeIdSent := match s.happens with
  | .passes m _ => match m.message.element 60, m.message.kind? with
    | some o, some k => if m.message.nodeRelated then [⟨k, o, if s.before.associated m.source m.target then (s.before.toldBy m.source m.target).nodeId else none, (s.before.node m.source).knows .exposesSeveralAddresses⟩] else []
    | _, _ => []
  | _ => []

/-- The Node ID that identifies a CP function or a UP function is an FQDN or an IP address, either IPv4 or IPv6. -/
abbrev nodeIdIsANameOrAnAddress : Rule NodeIdSent where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := lowBits x.nodeId ∈ [0, 1, 2]
  respected := ⟨.associationUpdateRequest, [2, 3, 117, 112, 102], some [2, 3, 117, 112, 102], some true⟩
  broken := ⟨.associationUpdateRequest, [3, 1], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeIdIsANameOrAnAddress.watch : Watch nodeIdIsANameOrAnAddress where read := observe nodeIdsSent

/--  -/
abbrev severalAddressesNeedAName : Rule NodeIdSent where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.several = some true
  demands x := lowBits x.nodeId = 2
  respected := ⟨.associationUpdateRequest, [2, 3, 117, 112, 102], some [2, 3, 117, 112, 102], some true⟩
  broken := ⟨.associationUpdateRequest, [0, 10, 0, 0, 2], some [0, 10, 0, 0, 2], some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalAddressesNeedAName.watch : Watch severalAddressesNeedAName where read := observe nodeIdsSent

/-- Until the association is released, a function uses in all its node related messages, other than Heartbeat messages, the Node ID that it gave when the association was set up. -/
abbrev nodeIdStaysTheSame : Rule NodeIdSent where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.agreed.isSome = true ∧ x.kind ∉ [.heartbeatRequest, .heartbeatResponse, .associationSetupRequest, .associationSetupResponse]
  demands x := x.agreed = some x.nodeId
  respected := ⟨.associationUpdateRequest, [2, 3, 117, 112, 102], some [2, 3, 117, 112, 102], some true⟩
  broken := ⟨.associationUpdateRequest, [0, 10, 0, 0, 3], some [0, 10, 0, 0, 2], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeIdStaysTheSame.watch : Watch nodeIdStaysTheSame where read := observe nodeIdsSent

/-- An F-SEID that a node received, whose IP address is not the one of the Node ID of its peer. `refused`: the node refuses it for that.
From: 29.244 5.8.1 -/
structure OtherSeidAddress where
  refused : Bool
deriving DecidableEq
def otherSeidAddresses (s : PfcpStep) : List OtherSeidAddress := match s.happens with
  | .acts n (.did .refusesAddress b) => match (s.before.node n).lastReceived with
    | some m => match m.message.element 57, (s.before.toldBy m.source n).nodeId with
      | some f, some id => if addressIn f != id.drop 1 then [⟨b⟩] else []
      | _, _ => []
    | none => []
  | _ => []
where addressIn (f : Octets) : Octets := (f.drop 9).take (if bitOf f 1 2 then 4 else 16)

/--  -/
abbrev newSeidAddressIsAccepted : Rule OtherSeidAddress where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.refused = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSeidAddressIsAccepted.watch : Watch newSeidAddressIsAccepted where read := observe otherSeidAddresses

/-- The IP address to which a node sent a message of an association. `found`: those of the peer that it found when it looked it up.
From: 29.244 5.8.1 -/
structure AddressUsed where
  kind : MessageKind
  found : List Octets
  used : Octets
deriving DecidableEq
def addressesUsed (s : PfcpStep) : List AddressUsed := match s.happens with
  | .acts n (.sendsTo a) => match (s.before.node n).lastSent with
    | some m => match (s.before.node n).foundAt.find? (·.1 == m.target), m.message.kind? with
      | some (_, l), some k => [⟨k, l, a⟩]
      | _, _ => []
    | none => []
  | _ => []

/-- The function that sets up the association sends its Association Setup Request to one of the IP addresses of the peer that it found, any one. -/
abbrev setupGoesToAnAddressFound : Rule AddressUsed where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.kind = .associationSetupRequest
  demands x := x.used ∈ x.found
  respected := ⟨.associationSetupRequest, [[10, 0, 0, 2], [10, 0, 0, 3]], [10, 0, 0, 3]⟩
  broken := ⟨.associationSetupRequest, [[10, 0, 0, 2], [10, 0, 0, 3]], [10, 0, 0, 9]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupGoesToAnAddressFound.watch : Watch setupGoesToAnAddressFound where read := observe addressesUsed

/-- Once the association is established, any IP address of the peer that was found may be used for later node related messages and PFCP Session Establishment Requests. -/
abbrev anyAddressFoundMayServeLater : Rule AddressUsed where
  sources := [⟨"29.244", "5.8.1"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.kind ≠ .associationSetupRequest ∧ (x.kind.value ≤ 49 ∨ x.kind = .sessionEstablishmentRequest)
  demands x := x.used ∈ x.found
  respected := ⟨.sessionEstablishmentRequest, [[10, 0, 0, 2], [10, 0, 0, 3]], [10, 0, 0, 2]⟩
  broken := ⟨.sessionEstablishmentRequest, [[10, 0, 0, 2], [10, 0, 0, 3]], [10, 0, 0, 9]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anyAddressFoundMayServeLater.watch : Watch anyAddressFoundMayServeLater where read := observe addressesUsed

/-! ## Duties -/

/-- What a function owes its peer while they have an association.
From: 29.244 5.8.2 -/
inductive Duty where
  | nodeParameters
  | features
  | heartbeat
  | loadInformation
  | overloadInformation
  | gracefulShutdown
  | failure
deriving DecidableEq
/-- One of these duties, when the function has had time for it. `needed`: for `nodeParameters`, the CP function has PFDs to provision; for `features`, the function supports some; `heartbeat` is always needed; for `loadInformation`, both functions support load control and the UP function knows its load; for `overloadInformation`, both support overload control and it is overloaded; for `gracefulShutdown`, it will shut down within a graceful period; for `failure`, it fails, and it is possible to say so. `done`: the peer was told, or probed.
From: 29.244 5.8.2 -/
structure AssociationDuty where
  side : Side
  duty : Duty
  needed : Bool
  done : Bool
deriving DecidableEq
/-- That there are PFDs to provision is judged only for a CP function with one association: the course does not say for which one they are. -/
def associationDuties (s : PfcpStep) : List AssociationDuty := match s.happens with
  | .acts n .settled =>
    let me := s.before.node n
    let alone := (s.before.nodes.toList.filter fun (_, p) => p.name != n && s.before.associated n p.name).length == 1
    s.before.nodes.toList.flatMap fun (_, p) => if p.name == n || !s.before.associated n p.name then [] else
      let t := s.before.toldBy n p.name
      let sent (k : MessageKind) := t.kinds.contains k.value
      let config (f : PfcpConfig → Bool) := me.config.any f
      let common (side : Side) : List AssociationDuty := [⟨side, .features, config fun c => c.features.any (· != 0), config fun c => t.features == some c.features⟩]
      match s.before.side n p.name with
      | some .cp => ⟨.cp, .nodeParameters, alone && me.knows .pfdToProvision == some true, sent .pfdManagementRequest⟩ :: common .cp
      | some .up => common .up ++ [
          ⟨.up, .loadInformation, config (·.loadControl) && s.before.cpAnnounces n p.name .loadControl == some true && (me.value .load).isSome, (t.sent.get? 0).isSome⟩,
          ⟨.up, .overloadInformation, config (·.overloadControl) && s.before.cpAnnounces n p.name .overloadControl == some true && me.overload == some .present, (t.sent.get? 1).isSome⟩,
          ⟨.up, .gracefulShutdown, me.knows .shutsDown == some true, (s.before.release n p.name).any fun r => r.asked && r.period.isSome⟩]
      | none => []
  | .passes m _ => if m.message.is .heartbeatRequest && s.before.associated m.source m.target then ((s.before.side m.source m.target).map (⟨·, .heartbeat, true, true⟩)).toList else []
  | .acts n (.did .checksPeer b) => ((s.before.node n).config.map (⟨·.side, .heartbeat, true, b⟩)).toList
  | .acts n (.did .tellsFailure b) => [⟨.up, .failure, (s.before.node n).knows .outOfService == some true, b⟩]
  | _ => []
def dutiesOf : Side → List Duty
  | .cp => [.nodeParameters, .features, .heartbeat]
  | .up => [.features, .heartbeat, .loadInformation, .overloadInformation, .gracefulShutdown, .failure]

/-- While an association is established, the CP function provisions the parameters that apply to all PFCP sessions, if any, such as PFDs. The UP function tells its load control and overload control information, if both functions support it, that it will shut down within a graceful period, and, when possible, that it fails and becomes out of service. Each function tells the features that it supports, and checks with the Heartbeat procedure that the other one responds. -/
abbrev associationBringsDuties : Rule AssociationDuty where
  sources := [⟨"29.244", "5.8.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.duty ∈ dutiesOf x.side ∧ x.needed = true
  demands x := x.done = true
  respected := ⟨.up, .heartbeat, true, true⟩
  broken := ⟨.up, .heartbeat, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associationBringsDuties.watch : Watch associationBringsDuties where read := observe associationDuties

/-- The CP function does not try to establish PFCP sessions on a UP function that has said that it will shut down gracefully. -/
abbrev noNewSessionOnAFunctionThatShutsDown : Rule GracefulTime where
  sources := [⟨"29.244", "5.8.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.createsSession = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNewSessionOnAFunctionThatShutsDown.watch : Watch noNewSessionOnAFunctionThatShutsDown where read := observe gracefulTimes

/-- The answer to a PFCP session related request. `associated`: the two functions have an association.
From: 29.244 5.8.2, 29.244 5.8.3 -/
structure SessionRequestAnswered where
  associated : Bool
  cause : Nat
deriving DecidableEq
/-- Without a configuration, whether there is an association is only known once a message of one has passed. -/
def sessionRequestsAnswered (s : PfcpStep) : List SessionRequestAnswered := match s.happens with
  | .passes r (some q) => match r.message.cause with
    | some c =>
      let a := s.before.associated q.source q.target
      let known := (s.before.node q.source).config.isSome || (s.before.node q.target).config.isSome || a || (s.before.toldBy q.source q.target).nodeId.isSome || (s.before.toldBy q.target q.source).nodeId.isSome
      if q.message.sessionRelated && known then [⟨a, c⟩] else []
    | none => []
  | _ => []

/--  -/
abbrev noSessionWithoutAssociation : Rule SessionRequestAnswered where
  sources := [⟨"29.244", "5.8.3"⟩, ⟨"29.244", "8.2.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.associated = false
  demands x := x.cause = 72
  respected := ⟨false, 72⟩
  broken := ⟨false, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSessionWithoutAssociation.watch : Watch noSessionWithoutAssociation where read := observe sessionRequestsAnswered

/-- With an association, the UP function accepts the PFCP session related messages of the CP function, unless another reason prevents it: it does not reject them for want of an association. -/
abbrev sessionRequestsAreTakenInAnAssociation : Rule SessionRequestAnswered where
  sources := [⟨"29.244", "5.8.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.associated = true
  demands x := x.cause ≠ 72
  respected := ⟨true, 1⟩
  broken := ⟨true, 72⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRequestsAreTakenInAnAssociation.watch : Watch sessionRequestsAreTakenInAnAssociation where read := observe sessionRequestsAnswered

/-! ## Vendor-specific elements -/

/-- The vendor-specific elements of a message, those with an IE type from 32768. `direct`: at the level of the message; `embedded`: in a grouped element.
From: 29.244 5.9 -/
structure VendorElements where
  direct : Nat
  embedded : Nat
deriving DecidableEq
def isVendorSpecific (e : Nat × Octets) : Bool := 32768 ≤ e.1
/-- The grouped elements of a message, node related or session related, in which this looks. -/
def groupsWithVendorElements : List Nat := groupTypes ++ ruleKinds.flatMap (fun k => [k.create, k.update]) ++ [2, 4, 5, 8, 11, 78, 79, 80, 83, 99, 105, 128, 256]
def vendorElements (s : PfcpStep) : List VendorElements := match s.happens with
  | .passes m _ => let l := m.message.all; [⟨(l.filter isVendorSpecific).length, (l.flatMap fun e => if groupsWithVendorElements.contains e.1 then (elementsOf e.2).filter isVendorSpecific else []).length⟩]
  | _ => []

/-- Vendor-specific elements may be sent with any PFCP message, directly in the message or in a grouped element. -/
abbrev vendorElementsMayBeSent : Rule VendorElements where
  sources := [⟨"29.244", "5.9"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := 1 ≤ x.direct ∨ 1 ≤ x.embedded
  respected := ⟨1, 0⟩
  broken := ⟨0, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vendorElementsMayBeSent.watch : Watch vendorElementsMayBeSent where read := observe vendorElements

/-- What a node does with a vendor-specific element that it does not recognize. `asOptional`: it handles it as an unknown optional element.
From: 29.244 5.9 -/
structure UnknownVendorElement where
  asOptional : Bool
deriving DecidableEq
def unknownVendorElements (s : PfcpStep) : List UnknownVendorElement := match s.happens with
  | .acts _ (.did .ignoresVendorElement b) => [⟨b⟩]
  | _ => []

/--  -/
abbrev unknownVendorElementIsOptional : Rule UnknownVendorElement where
  sources := [⟨"29.244", "5.9"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.asOptional = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownVendorElementIsOptional.watch : Watch unknownVendorElementIsOptional where read := observe unknownVendorElements

/-! ## Error Indications and user plane paths -/

/-- What the CP function does in EPC after an Error Indication Report, with the next request for the session. `loss`: what it has to delete. `request`: the kind of its request. `buffers`: a FAR has the BUFF flag; `removesPdr`, `removesFar`: the request removes a PDR, a FAR.
From: 29.244 5.10 -/
structure ErrorIndicationAnswer where
  loss : BearerLoss
  request : MessageKind
  buffers : Bool := false
  removesPdr : Bool := false
  removesFar : Bool := false
deriving DecidableEq
def errorIndicationAnswers (s : PfcpStep) : List ErrorIndicationAnswer := match s.happens with
  | .passes m _ => match (s.before.node m.source).lost with
    | some x =>
      let l := m.message.all
      let has (k : MessageKind) := m.message.is k
      if has .sessionModificationRequest || has .sessionDeletionRequest then
        [⟨x, if has .sessionDeletionRequest then .sessionDeletionRequest else .sessionModificationRequest, (l.contents 10).any fun o => ((elementsOf o).first 44).any fun a => bitOf a 1 3, !(l.contents 15).isEmpty, !(l.contents 16).isEmpty⟩]
      else []
    | none => []
  | _ => []

/-- After an Error Indication Report in EPC, the CP function modifies the PFCP session to make the UP function buffer the downlink packets; when it has to delete a bearer, it modifies the session to delete the PDR and the FAR; when it has to delete the PDN connection, it deletes the session. -/
abbrev errorIndicationIsActedOn : Rule ErrorIndicationAnswer where
  sources := [⟨"29.244", "5.10"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := (x.loss = .nothing → x.request = .sessionModificationRequest ∧ x.buffers = true) ∧ (x.loss = .bearer → x.request = .sessionModificationRequest ∧ x.removesPdr = true ∧ x.removesFar = true) ∧
        (x.loss = .pdnConnection → x.request = .sessionDeletionRequest)
  respected := ⟨.bearer, .sessionModificationRequest, false, true, true⟩
  broken := ⟨.bearer, .sessionModificationRequest, true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationIsActedOn.watch : Watch errorIndicationIsActedOn where read := observe errorIndicationAnswers

/-- A CP function has received an Error Indication Report, or a User Plane Path Failure Report or Recovery Report. `followed`: it proceeds as the clause on restoration says.
From: 29.244 5.10, 29.244 5.10A -/
structure RestorationCase where
  followed : Bool
deriving DecidableEq
def restorationCases (s : PfcpStep) : List RestorationCase := match s.happens with
  | .acts n (.did .followsRestoration b) => match (s.before.node n).lastReceived with
    | some m =>
      let l := m.message.all
      if m.message.is .sessionReportRequest && !(l.contents 99).isEmpty || m.message.is .nodeReportRequest && !(l.contents 102 ++ l.contents 187).isEmpty then [⟨b⟩] else []
    | none => []
  | _ => []

/-- After an Error Indication Report, the CP function proceeds as 21.7 and 21.8 of TS 23.007 say in EPC, and the SMF as 5.3 of TS 23.527 says in 5GC. After a User Plane Path Failure Report or Recovery Report, it proceeds as 20.3 of TS 23.007 or 5.4 of TS 23.527 says. -/
abbrev reportsLeadToRestoration : Rule RestorationCase where
  sources := [⟨"29.244", "5.10"⟩, ⟨"29.244", "5.10A"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.followed = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsLeadToRestoration.watch : Watch reportsLeadToRestoration where read := observe restorationCases

/-- A user plane path whose failure or recovery the UP function detected. `peer`: the IP address of the remote GTP-U peer. `sent`: the UP function sent a PFCP Node Report Request with a report of this kind about this peer.
From: 29.244 5.10A -/
structure PathReportOwed where
  recovered : Bool
  peer : Octets
  sent : Bool
deriving DecidableEq
def pathReportsOwed (s : PfcpStep) : List PathReportOwed := match s.happens with
  | .passes m _ => if !m.message.is .nodeReportRequest then [] else
    let l := m.message.all
    (s.before.node m.source).pathsOwed.filterMap fun (b, p) => if (pathPeers l b).contains p then some ⟨b, p, true⟩ else none
  | .acts n .settled => (s.before.node n).pathsOwed.map fun (b, p) => ⟨b, p, false⟩
  | _ => []

/-- When the UP function detects that a user plane path has failed or has recovered, it sends a PFCP Node Report with a User Plane Path Failure Report, or a User Plane Path Recovery Report, that has the IP address of the remote GTP-U peer. -/
abbrev pathChangesAreReported : Rule PathReportOwed where
  sources := [⟨"29.244", "5.10A"⟩, ⟨"23.527", "5.4"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.sent = true
  respected := ⟨false, [10, 0, 0, 7], true⟩
  broken := ⟨false, [10, 0, 0, 7], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathChangesAreReported.watch : Watch pathChangesAreReported where read := observe pathReportsOwed

/-! ## Suspended PDN connections -/

/-- The PFCP Session Modification Request after a Suspend Notification, or after the request to resume. `drops`, `forwards`: for each FAR of the session, the DROP and FORW flags as the request leaves them. `closed`: for each QER, whether its gates are closed in both directions; `opened`: open in both.
From: 29.244 5.12 -/
structure SuspensionHandled where
  suspended : Bool
  drops : List Bool := []
  forwards : List Bool := []
  closed : List Bool := []
  opened : List Bool := []
deriving DecidableEq
def suspensionsHandled (s : PfcpStep) : List SuspensionHandled := match s.happens with
  | .passes m _ => if !m.message.is .sessionModificationRequest then [] else match (s.before.node m.source).suspended, s.before.contentFor m with
    | some b, some c =>
      let rules := rulesAfter c.rules m.message.all
      let actions := (rules.filter (·.kind == 3)).map fun r => (r.elements.first 44).getD []
      let gates := (rules.filter (·.kind == 7)).map fun r => ((r.elements.first 25).map fun o => (o.getD 0 0).toNat % 16)
      let shut (g : Nat) := g % 4 != 0 && g / 4 != 0
      [⟨b, actions.map (bitOf · 1 1), actions.map (bitOf · 1 2), gates.map (·.any shut), gates.map (·.any (· == 0))⟩]
    | _, _ => []
  | _ => []
def allTrue (l : List Bool) : Bool := !l.isEmpty && l.all id

/-- After a Suspend Notification, the PGW-C asks the PGW-U to discard the packets of the PDN connection: with the DROP flag in the FARs of the PFCP session, or with the gates of its QERs closed. -/
abbrev suspendedPacketsAreDiscarded : Rule SuspensionHandled where
  sources := [⟨"29.244", "5.12"⟩]
  strength := .should
  actors := ["PGW-C", "CP function"]
  applies x := x.suspended = true
  demands x := allTrue x.drops = true ∨ allTrue x.closed = true
  respected := ⟨true, [true, true], [false, false], [], []⟩
  broken := ⟨true, [false, true], [true, false], [], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedPacketsAreDiscarded.watch : Watch suspendedPacketsAreDiscarded where read := observe suspensionsHandled

/-- When the PDN connection is to be resumed, and nothing else forbids it, the PGW-C lets the PGW-U forward the packets again: with the FORW flag in the FARs of the PFCP session, or with the gates of its QERs open. -/
abbrev resumedPacketsAreForwarded : Rule SuspensionHandled where
  sources := [⟨"29.244", "5.12"⟩]
  strength := .should
  actors := ["PGW-C", "CP function"]
  applies x := x.suspended = false
  demands x := allTrue x.forwards = true ∨ allTrue x.opened = true
  respected := ⟨false, [false, false], [true, true], [], []⟩
  broken := ⟨false, [true, true], [false, false], [], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumedPacketsAreForwarded.watch : Watch resumedPacketsAreForwarded where read := observe suspensionsHandled

/-! ## The Enhanced PFCP Association Release -/

/-- An association that a function has determined to release, or whose release it prepares. `bothSupport`: both functions announced EPFAR. `determined`: it was determined, and the association is being released, or time has passed. `inTheSet`: the MPAS feature is used by the SMFs of an SMF set, and another association remains between the UPF and an SMF of the set. `prepared`: an Association Update Request with PARPS was sent.
From: 29.244 5.18.1 -/
structure ReleaseDetermined where
  bothSupport : Bool
  determined : Bool
  inTheSet : Bool := false
  prepared : Bool
deriving DecidableEq
/-- When a node says that it had time enough, this is judged only if it has one association: the course does not say which one it determined to release. -/
def releasesDetermined (s : PfcpStep) : List ReleaseDetermined :=
  let of (n p : String) (prepared : Bool) : List ReleaseDetermined := match bothReleaseWell s.before n p with
    | some b =>
      let x := s.before.node n
      [⟨b, x.knows .releaseDetermined == some true, (s.before.cpAnnounces n p .smfSetAssociations).getD false && (s.before.upAnnounces n p .smfSetAssociations).getD false && (x.knows .otherSmfOfSetAssociated).getD false, prepared⟩]
    | none => []
  match s.happens with
  | .passes m _ =>
    if m.message.is .associationUpdateRequest && m.message.all.bit 162 1 then of m.source m.target true
    else if m.message.is .associationReleaseRequest then of m.source m.target ((s.before.release m.source m.target).any (·.prepared.isSome)) else []
  | .acts n .settled => if (s.before.node n).knows .releaseDetermined != some true then [] else
    match (s.before.nodes.toList.map (·.2.name)).filter fun p => p != n && s.before.associated n p with
    | [p] => of n p ((s.before.release n p).any (·.prepared.isSome))
    | _ => []
  | _ => []

/-- When both functions support the Enhanced PFCP Association Release and one determines that the association is to be released, it sends an Association Update Request with the PARPS flag. In an SMF set with the MPAS feature, this holds for the last association with the UPF only. -/
abbrev releaseIsPreparedByBoth : Rule ReleaseDetermined where
  sources := [⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.bothSupport = true ∧ x.determined = true ∧ x.inTheSet = false
  demands x := x.prepared = true
  respected := ⟨true, true, false, true⟩
  broken := ⟨true, true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIsPreparedByBoth.watch : Watch releaseIsPreparedByBoth where read := observe releasesDetermined

/-- The SMFs of an SMF set that use the MPAS feature do not use the Enhanced PFCP Association Release, unless the association is the last one between the UPF and any SMF of the set. -/
abbrev noEnhancedReleaseWithinASet : Rule ReleaseDetermined where
  sources := [⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.inTheSet = true
  demands x := x.prepared = false
  respected := ⟨true, true, true, false⟩
  broken := ⟨true, true, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEnhancedReleaseWithinASet.watch : Watch noEnhancedReleaseWithinASet where read := observe releasesDetermined

/-- A session related request of a CP function after PARPS was sent or received.
From: 29.244 5.18.1
Differs: FiveG.Pfcp.GracefulTime, the time after a period was announced, which ends with it -/
structure PreparedTime where
  createsSession : Bool
deriving DecidableEq
def preparedTimes (s : PfcpStep) : List PreparedTime := match s.happens with
  | .passes m _ => if m.message.sessionRelated && m.message.responseKind.isSome && s.before.side m.source m.target == some .cp && (s.before.release m.source m.target).any (·.prepared.isSome)
    then [⟨m.message.is .sessionEstablishmentRequest⟩] else []
  | _ => []

/-- After it has received or sent PARPS, the CP function stops establishing PFCP sessions in the UP function. -/
abbrev noNewSessionAfterThePreparation : Rule PreparedTime where
  sources := [⟨"29.244", "5.18.1"⟩]
  strength := .should
  actors := ["CP function"]
  applies _ := True
  demands x := x.createsSession = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNewSessionAfterThePreparation.watch : Watch noNewSessionAfterThePreparation where read := observe preparedTimes

/-- The answer to an Association Update Request with PARPS, or with URSS.
From: 29.244 5.18.1 -/
structure PreparationAnswered where
  cause : Nat
deriving DecidableEq
def preparationsAnswered (s : PfcpStep) : List PreparationAnswered := match s.happens with
  | .passes r (some q) => if q.message.is .associationUpdateRequest && (q.message.all.bit 162 1 || q.message.all.bit 111 2) then r.message.cause.toList.map (⟨·⟩) else []
  | _ => []

/-- The function that receives PARPS, and the CP function that receives URSS, send an Association Update Response with a successful cause. -/
abbrev preparationIsAccepted : Rule PreparationAnswered where
  sources := [⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := 1 ≤ x.cause ∧ x.cause ≤ 63
  respected := ⟨1⟩
  broken := ⟨64⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationIsAccepted.watch : Watch preparationIsAccepted where read := observe preparationsAnswered

/-- A PFCP Session Report Request for a session that the UP function deletes by itself. `usage`, `noUsage`: the bits USAR and UISR of the Report Type. `byUp`: all its Usage Reports have the trigger TEBUR. `deleted`: PSDBU is 1.
From: 29.244 5.18.1, 29.244 5.18.2 -/
structure LastReport where
  usage : Bool
  noUsage : Bool := false
  byUp : Bool := true
  deleted : Bool
deriving DecidableEq
/-- A PFCP session that the UP function has deleted by itself, and the reports that it sent for that, in order. `usageLeft`: it had a non-zero usage report for it.
From: 29.244 5.18.1, 29.244 5.18.2 -/
structure SessionEndedByUp where
  usageLeft : Bool
  reports : List LastReport
deriving DecidableEq
def readLastReport (l : Elements) : LastReport :=
  ⟨l.bit 39 2, l.bit 39 7, (l.contents 80).all fun o => ((elementsOf o).first 63).any fun t => bitOf t 3 2, l.bit 161 1⟩
def sessionsEndedByUp (s : PfcpStep) : List SessionEndedByUp :=
  let of (n : String) (id : Nat) : List SessionEndedByUp := match (s.before.node n).ending.get? id, (s.before.node n).sessions.get? id with
    | some l, some y => if (bothReleaseWell s.before n y.peer).getD true then [⟨y.usageLeft, (l.map readLastReport).reverse⟩] else []
    | _, _ => []
  match s.happens with
  | .acts n (.sessionGone id) => of n id
  | .acts n .settled => (s.before.node n).ending.toList.flatMap fun e => of n e.1
  | _ => []

/--  -/
abbrev endOfASessionIsReported : Rule SessionEndedByUp where
  sources := [⟨"29.244", "5.18.1"⟩, ⟨"29.244", "5.18.2"⟩, ⟨"29.244", "5.31.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.reports ≠ [] ∧ ∀ r ∈ x.reports, if x.usageLeft = true then r.usage = true else r.noUsage = true ∧ r.usage = false
  respected := ⟨true, [⟨true, false, true, false⟩, ⟨true, false, true, true⟩]⟩
  broken := ⟨false, [⟨true, false, true, true⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfASessionIsReported.watch : Watch endOfASessionIsReported where read := observe sessionsEndedByUp

/-- The usage reports in these requests have the Usage Report Trigger TEBUR. -/
abbrev lastUsageIsTerminatedByUp : Rule SessionEndedByUp where
  sources := [⟨"29.244", "5.18.1"⟩, ⟨"29.244", "5.18.2"⟩, ⟨"29.244", "8.2.41"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := ∃ r ∈ x.reports, r.usage = true
  demands x := ∀ r ∈ x.reports, r.usage = true → r.byUp = true
  respected := ⟨true, [⟨true, false, true, false⟩, ⟨true, false, true, true⟩]⟩
  broken := ⟨true, [⟨true, false, false, true⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastUsageIsTerminatedByUp.watch : Watch lastUsageIsTerminatedByUp where read := observe sessionsEndedByUp

/-- The last PFCP Session Report Request for the session, and no earlier one, has PSDBU at 1. -/
abbrev lastReportSaysThatTheSessionIsDeleted : Rule SessionEndedByUp where
  sources := [⟨"29.244", "5.18.1"⟩, ⟨"29.244", "5.18.2"⟩, ⟨"29.244", "7.5.8.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.reports ≠ []
  demands x := ∃ r ∈ x.reports.getLast?, r.deleted = true ∧ ∀ e ∈ x.reports.dropLast, e.deleted = false
  respected := ⟨true, [⟨true, false, true, false⟩, ⟨true, false, true, true⟩]⟩
  broken := ⟨true, [⟨true, false, true, true⟩, ⟨true, false, true, true⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastReportSaysThatTheSessionIsDeleted.watch : Watch lastReportSaysThatTheSessionIsDeleted where read := observe sessionsEndedByUp

end FiveG.Pfcp
