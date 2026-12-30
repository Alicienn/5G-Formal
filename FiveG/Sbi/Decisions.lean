import FiveG.Sbi.Statuses
import FiveG.Sbi.Connections

/-! How the rules on the general functionalities (29.500 clauses 4 and 6) see what a node does: a decision with the circumstances in which it is taken, a message looked at for one of its elements, and a feature that is supported. Each choice, and each element, has a type of its own, so that the rules about the same thing are compared with each other. -/
namespace FiveG.Sbi
open FiveG.Gtpu (say)

/-! ## Decisions -/

/-- Whether these circumstances say that this one holds: `none` if they do not speak of it. -/
def saysOf (l : List (SbiCondition × Bool)) (c : SbiCondition) : Option Bool := (l.find? (·.1 == c)).map (·.2)

/-- A node does something, or does not (`done`). `kind`, `nfType`: what the node is. `status`, `cause`: those of the response of the exchange that gives the occasion; 0 and `none` if there is none.
From: 29.500 4.1, 29.500 6.1, 29.500 6.2, 29.500 6.3, 29.500 6.4, 29.500 6.5, 29.500 6.6, 29.500 6.7, 29.500 6.8, 29.500 6.9, 29.500 6.11, 29.500 6.13 -/
structure Decided (choice : SbiChoice) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  status : Nat := 0
  cause : Option String := none
  circumstances : List (SbiCondition × Bool) := []
  done : Bool
deriving DecidableEq
/-- The circumstance is known to hold. -/
def Decided.is {c : SbiChoice} (x : Decided c) (k : SbiCondition) : Bool := saysOf x.circumstances k == some true
/-- The circumstance is known not to hold. -/
def Decided.isNot {c : SbiChoice} (x : Decided c) (k : SbiCondition) : Bool := saysOf x.circumstances k == some false

/-- The decisions on this choice. -/
def decided (choice : SbiChoice) : List Event → List (Nat × Decided choice) := inActs fun s a => match a with
  | .chooses e c l b => if c != choice then [] else
    let r := (s.exchange? e).bind (·.response)
    [{ kind := s.config.kind, nfType := s.config.nfType, status := (r.map (·.status)).getD 0, cause := r.bind causeOf, circumstances := l, done := b }]
  | _ => []

/-! ## Messages looked at for one element -/

/-- An earlier request that a client sends again, and what came back.
From: 29.500 6.7.3, 29.500 6.11.2.2 -/
structure EarlierRequest where
  headers : List (String × String)
  status : Nat := 0
  answer : List (String × String) := []
deriving DecidableEq

/-- A message looked at for one of its elements: the header of this name, or another thing that the name says. `repeats`: the request of which it is a retry.
From: 29.500 6.1, 29.500 6.2, 29.500 6.4, 29.500 6.6, 29.500 6.7, 29.500 6.8, 29.500 6.9, 29.500 6.11, 29.500 6.13 -/
structure About (element : String) where
  sent : SbiSent
  repeats : Option EarlierRequest := none
deriving DecidableEq

/-- What the sender of a message knows of its circumstances. -/
def circumstancesIn (facts : List SbiFact) : List (SbiCondition × Bool) := facts.filterMap fun | .holds c b => some (c, b) | _ => none
def earlier (s : SbiStep) (facts : List SbiFact) : Option EarlierRequest := facts.findSome? fun
  | .retryOf e => (s.exchange? e).map fun x => { headers := x.request.headers, status := (x.response.map (·.status)).getD 0, answer := (x.response.map (·.headers)).getD [] }
  | _ => none
/-- The messages sent, looked at for this element. -/
def about (element : String) : List Event → List (Nat × About element) := observe fun s => match s.message? with
  | some x => [{ sent := x, repeats := if x.isRequest then earlier s x.facts else none }]
  | none => []

namespace About
def is {h : String} (x : About h) (k : SbiCondition) : Bool := saysOf (circumstancesIn x.sent.facts) k == some true
def isNot {h : String} (x : About h) (k : SbiCondition) : Bool := saysOf (circumstancesIn x.sent.facts) k == some false
def kind {h : String} (x : About h) : SbiNodeKind := x.sent.sender.kind
def nfType {h : String} (x : About h) : String := x.sent.sender.nfType
/-- The value of the header of this name in the message; in the message received that it carries on; in the request that it answers. -/
def value {h : String} (x : About h) : Option String := x.sent.header h
def received {h : String} (x : About h) : Option String := x.sent.receivedHeader h
def asked {h : String} (x : About h) : Option String := if x.sent.isRequest then none else headerIn x.sent.request.headers h
/-- What its sender knows of a thing. -/
def known {h : String} (x : About h) (thing : String) : List String := x.sent.knows thing
def cause {h : String} (x : About h) : Option String := x.sent.response.bind causeOf
end About

/-! ## Features -/

/-- A node supports a feature, or does not.
From: 29.500 4.3.1, 29.500 6.3.3.1, 29.500 6.4.3.1, 29.500 6.10.10.1 -/
structure FeatureTold where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  feature : SbiFeature
  supported : Bool
deriving DecidableEq
def featuresTold : List Event → List (Nat × FeatureTold) := inActs fun s a => match a with | .supports f b => [⟨s.config.kind, s.config.nfType, f, b⟩] | _ => []

/-- The features that have to be supported, and by which nodes. -/
def requiredFeatures : List (SbiFeature × List SbiNodeKind) := [
  (.serviceRegistration, [.nf]), (.serviceDiscovery, [.nf]), (.serviceAuthorization, [.nf]), (.interServiceCommunication, [.nf]), (.tls, [.nf]), (.json, [.nf]),
  (.telescopicFqdns, [.sepp]), (.targetApiRootTowardsOtherPlmn, [.sepp]), (.subscribeNotify, [.nf]), (.statusCodeOverloadControl, [.nf]), (.uriVersioning, [.nf]), (.clientCredentialsGrant, [.nf]),
  (.n32CapabilityNegotiation, [.sepp]), (.n32ParameterExchange, [.sepp]), (.n32JoseForwarding, [.sepp]), (.messagePriorityHeader, [.nf, .scp, .sepp, .httpProxy]),
  (.differingApiRoot, [.nf]), (.indirectWithoutDelegatedDiscovery, [.scp]), (.reselectionWithoutBinding, [.scp]), (.indirectAuthorization, [.nf, .scp]),
  (.tcpTransport, [.nf, .scp, .sepp, .httpProxy]), (.multipartRelated, [.nf]), (.plmnRelationships, [.sepp])]
/-- The features that are optional, and for which nodes. -/
def optionalFeatures : List (SbiFeature × List SbiNodeKind) := [
  (.streamPriority, [.nf, .scp, .sepp, .httpProxy]), (.loadControlHeader, [.nf, .scp, .sepp]), (.overloadControlHeader, [.nf, .scp, .sepp]), (.loadControlBySlice, [.nf]), (.overloadControlBySlice, [.nf]),
  (.gzipInRequests, [.nf]), (.gzipInResponses, [.nf]), (.lateRequestDetection, [.nf, .scp, .sepp]), (.ueCorrelation, [.nf, .scp, .sepp]), (.peerCorrelation, [.nf, .scp, .sepp]),
  (.indirectCommunication, [.nf]), (.forwardingDepthControl, [.nf, .scp]), (.loopDetectionByVia, [.scp])]
def FeatureTold.isIn (x : FeatureTold) (l : List (SbiFeature × List SbiNodeKind)) : Bool := l.any fun (f, kinds) => f == x.feature && kinds.contains x.kind

/-- The nodes support the features that the service based architecture requires from them (`requiredFeatures`): TCP as the transport of HTTP/2 at every node; at an NF, the four mechanisms of the NF service framework, TLS, JSON, multipart/related messages with a 3GPP subtype and Content-ID references, Subscribe-Notify, overload control by status codes, versions in URIs, OAuth 2.0 with client credentials and 3gpp-Sbi-Message-Priority; at a SEPP, both solutions for TLS with the NFs, the N32 procedures, and a configured knowledge of its relationships with other PLMNs; with indirect communication, another apiRoot in the response than in the request, the authorization of service access and, at an SCP, communication without delegated discovery and the reselection of the target without binding. -/
abbrev requiredFeaturesAreSupported : Rule FeatureTold where
  sources := [⟨"29.500", "4.3.1"⟩, ⟨"29.500", "5.1"⟩, ⟨"29.500", "5.3"⟩, ⟨"29.500", "5.4"⟩, ⟨"29.500", "6.14.1"⟩, ⟨"29.500", "6.1.4.3.1"⟩, ⟨"29.500", "6.2.1"⟩, ⟨"29.500", "6.4.2.1"⟩, ⟨"29.500", "6.6.2"⟩, ⟨"29.500", "6.7.3"⟩, ⟨"29.500", "6.7.4.2"⟩, ⟨"29.500", "6.8.1"⟩, ⟨"29.500", "6.10.4"⟩, ⟨"29.500", "6.10.5.1"⟩, ⟨"29.500", "6.10.11.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.isIn requiredFeatures = true
  demands x := x.supported = true
  respected := { kind := .sepp, feature := .telescopicFqdns, supported := true }
  broken := { feature := .tls, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredFeaturesAreSupported.watch : Watch requiredFeaturesAreSupported where read := featuresTold

/-- These features are optional (`optionalFeatures`): stream priority, load and overload control with their headers, and by S-NSSAI and DNN at an SMF, gzip coding, the handling of late requests, the correlation of messages, indirect communication, and, against loops through SCPs, the control of the forwarding depth and the detection of loops with the Via header. -/
abbrev optionalFeaturesMayBeSupported : Rule FeatureTold where
  sources := [⟨"29.500", "6.3.3.1"⟩, ⟨"29.500", "6.3.3.4.4.2.2"⟩, ⟨"29.500", "6.4.3.1"⟩, ⟨"29.500", "6.4.3.4.5.2.2"⟩, ⟨"29.500", "6.8.1"⟩, ⟨"29.500", "6.9.2.1"⟩, ⟨"29.500", "6.9.2.2"⟩, ⟨"29.500", "6.11.1"⟩, ⟨"29.500", "6.13.1"⟩, ⟨"29.500", "6.10.1"⟩, ⟨"29.500", "6.10.10.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.isIn optionalFeatures = true ∧ (x.feature ∈ [.loadControlBySlice, .overloadControlBySlice] → x.nfType = "SMF")
  demands x := x.supported = true
  respected := { feature := .loadControlHeader, supported := true }
  broken := { nfType := "SMF", feature := .loadControlBySlice, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalFeaturesMayBeSupported.watch : Watch optionalFeaturesMayBeSupported where read := featuresTold

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, takes this decision. -/
def courseOf {c : SbiChoice} (i : Nat) (x : Decided c) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }) ::
  (if x.status == 0 then [] else
    [asks (n + 1) (n + 1) "Peer" "Other" i { method := "GET", path := [], query := none, headers := [], body := [] },
     answers (n + 2) (n + 2) "Other" "Peer" i { status := x.status, headers := [], body := match x.cause with | some c => ascii ("{\"cause\":\"" ++ c ++ "\"}") | none => [] }]) ++
  [say (n + 3) (n + 3) node (SbiAct.chooses (if x.status == 0 then 0 else i) c x.circumstances x.done)]

/-- The course in which a node, the `i`th, sends this message. The nodes around it are not judged. -/
def courseOfMessage {h : String} (i : Nat) (x : About h) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 10 * i; let y := x.sent
  [say n n node (SbiAct.configured y.sender)] ++ (match y.next with | some c => [say (n + 1) (n + 1) next (SbiAct.configured { c with judged := false })] | none => []) ++
  (match x.repeats with
    | some e => [asks (n + 2) (n + 2) "Peer" "Other" (n + 2) { y.request with headers := e.headers }, answers (n + 3) (n + 3) "Other" "Peer" (n + 2) { status := e.status, headers := e.answer, body := [] }]
    | none => []) ++
  match y.response with
  | none => (match y.carried with | some l => [asks (n + 4) (n + 4) "Peer" node n { y.request with headers := l }] | none => []) ++
    [asks (n + 6) (n + 6) node next (n + 1) y.request (y.facts ++ if x.repeats.isSome then [.retryOf (n + 2)] else []) (y.carried.map fun _ => n)]
  | some r => [asks (n + 4) (n + 4) next node n y.request y.asked] ++
    (match y.carried with | some l => [asks (n + 5) (n + 5) "Peer" "Other" (n + 1) y.request, answers (n + 6) (n + 6) "Other" "Peer" (n + 1) { status := r.status, headers := l, body := [] }] | none => []) ++
    y.found.map (fun f => say (n + 7) (n + 7) node (SbiAct.finds n f)) ++ [answers (n + 8) (n + 8) node next n r y.facts (y.carried.map fun _ => n + 1)]

end FiveG.Sbi
