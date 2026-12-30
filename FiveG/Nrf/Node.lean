import FiveG.Nrf.Events
import FiveG.Sbi.Abnf
import FiveG.Sbi.Node

/-! What is remembered of a course of events around an NRF, how the course is cut into situations, and how the rules read the messages of the NRF services (29.510).
What HTTP itself needs is remembered as `FiveG/Sbi/Node.lean` says. No rule demands that a node agrees with this file. -/
namespace FiveG.Nrf
open FiveG.Gtpu (say)
open FiveG.Sbi

/-! ## The requests of the NRF services -/

/-- How an operation is asked for: its method, the name of its API in the URI (empty for the endpoints that stand right after scheme and authority), and the path after the version; `"*"` is a segment that the client fills in. A notification has no path of its own: it goes to a callback URI.
From: 29.510 5.1, 29.510 6.1.3.1, 29.510 6.2.3.1 -/
structure NrfRow where
  op : NrfOp
  method : String
  api : String := ""
  path : List String := []

def nrfRows : List NrfRow := [
  ⟨.putProfile, "PUT", "nnrf-nfm", ["nf-instances", "*"]⟩, ⟨.updateProfile, "PATCH", "nnrf-nfm", ["nf-instances", "*"]⟩, ⟨.heartBeat, "PATCH", "nnrf-nfm", ["nf-instances", "*"]⟩, ⟨.deregister, "DELETE", "nnrf-nfm", ["nf-instances", "*"]⟩,
  ⟨.putSharedData, "PUT", "nnrf-nfm", ["shared-data", "*"]⟩, ⟨.updateSharedData, "PATCH", "nnrf-nfm", ["shared-data", "*"]⟩, ⟨.deregisterSharedData, "DELETE", "nnrf-nfm", ["shared-data", "*"]⟩,
  ⟨.subscribe, "POST", "nnrf-nfm", ["subscriptions"]⟩, ⟨.updateSubscription, "PATCH", "nnrf-nfm", ["subscriptions", "*"]⟩, ⟨.unsubscribe, "DELETE", "nnrf-nfm", ["subscriptions", "*"]⟩, ⟨.notifyStatus, "POST", "", []⟩,
  ⟨.listInstances, "GET", "nnrf-nfm", ["nf-instances"]⟩, ⟨.checkCapabilities, "OPTIONS", "nnrf-nfm", ["nf-instances"]⟩, ⟨.retrieveProfile, "GET", "nnrf-nfm", ["nf-instances", "*"]⟩,
  ⟨.retrieveSharedData, "GET", "nnrf-nfm", ["shared-data", "*"]⟩, ⟨.retrieveSharedDataList, "GET", "nnrf-nfm", ["shared-data"]⟩,
  ⟨.discover, "GET", "nnrf-disc", ["nf-instances"]⟩, ⟨.getRoutingInfo, "GET", "nnrf-disc", ["scp-domain-routing-info"]⟩, ⟨.subscribeRoutingInfo, "POST", "nnrf-disc", ["scp-domain-routing-info-subs"]⟩,
  ⟨.notifyRoutingInfo, "POST", "", []⟩, ⟨.unsubscribeRoutingInfo, "DELETE", "nnrf-disc", ["scp-domain-routing-info-subs", "*"]⟩,
  ⟨.getToken, "POST", "", ["oauth2", "token"]⟩, ⟨.retrieveKey, "POST", "", ["oauth2", "retrieve-key"]⟩, ⟨.bootstrap, "GET", "", ["bootstrapping"]⟩]

/-- What comes after this segment; `none` if it is not there. -/
def afterSegment (name : String) : List String → Option (List String)
  | [] => none
  | s :: r => if s == name then some r else afterSegment name r
/-- The path is the one of the table, a filled segment for each `"*"`. -/
def fitsPath : (pattern path : List String) → Bool
  | [], [] => true
  | p :: ps, s :: ss => (if p == "*" then s != "" else p == s) && fitsPath ps ss
  | _, _ => false
def isVersion (s : String) : Bool := match s.toList with | 'v' :: c :: _ => c.isDigit | _ => false
/-- The path of a request is the one of this row: behind the API name and a version, or right after the authority. -/
def NrfRow.hasPath (w : NrfRow) (path : List String) : Bool :=
  if w.api == "" then !w.path.isEmpty && fitsPath w.path path else match afterSegment w.api path with
    | some (v :: r) => isVersion v && fitsPath w.path r
    | _ => false
def NrfOp.row (o : NrfOp) : NrfRow := (nrfRows.find? (·.op == o)).getD ⟨o, "", "", []⟩

/-! ## Reading JSON -/

/-- An operation of a JSON Patch document: `op`, `path` and the new value. -/
def patchItems (j : Json) : List (String × String × Json) := j.items.filterMap fun i => match i.values "op", i.values "path" with
  | [.string o], [.string p] => some (o, p, (i.values "value").headD .null)
  | _, _ => none
/-- A JSON Patch document: a list of one operation or more, each to add, to remove or to replace. -/
def isPatch (j : Json) : Bool := !j.items.isEmpty && j.items.length == (patchItems j).length && (patchItems j).all fun (o, _, _) => ["add", "remove", "replace"].contains o
def startsWithText (s start : String) : Bool := s.toList.take start.toList.length == start.toList
/-- The last segment of a path, or of a JSON pointer. -/
def lastSegment (s : String) : String := (Http.pieces '/' s.toList []).getLast?.getD ""
/-- The patch tells the status, and besides it nothing but loads: the form of a heart-beat. -/
def isHeartBeatPatch (j : Json) : Bool :=
  let l := patchItems j
  l.any (fun (o, p, v) => o == "replace" && p == "/nfStatus" && Json.isOneOf ["REGISTERED", "UNDISCOVERABLE"] v) && l.all fun (_, p, _) => p == "/nfStatus" || ["load", "loadTimeStamp"].contains (lastSegment p)
/-- All the objects in a value, itself included. `fuel` bounds the depth. -/
def objectsIn : (fuel : Nat) → Json → List Json
  | 0, _ => []
  | _ + 1, .null | _ + 1, .bool _ | _ + 1, .integer _ | _ + 1, .decimal _ | _ + 1, .string _ => []
  | fuel + 1, .array l => l.flatMap (objectsIn fuel)
  | fuel + 1, .object l => .object l :: l.flatMap fun (_, v) => objectsIn fuel v
/-- All the texts in a value, the names of the members not included. -/
def textsIn : (fuel : Nat) → Json → List String
  | 0, _ => []
  | _ + 1, .null | _ + 1, .bool _ | _ + 1, .integer _ | _ + 1, .decimal _ => []
  | _ + 1, .string s => [s]
  | fuel + 1, .array l => l.flatMap (textsIn fuel)
  | fuel + 1, .object l => l.flatMap fun (_, v) => textsIn fuel v
/-- The names of the members of all the objects in a value. -/
def namesIn (j : Json) : List String := (objectsIn 32 j).flatMap fun | .object l => l.map (·.1) | _ => []
def isTrue (j : Json) (name : String) : Bool := match j.values name with | [.bool true] => true | _ => false
def textAt (j : Json) (name : String) : Option String := ((j.values name).filterMap Json.string?).head?
/-- The values of an array, or of a map. -/
def elementsAt (j : Json) (name : String) : List Json := (j.values name).flatMap fun | .array l => l | .object l => l.map (·.2) | _ => []

/-- The operation of a request on the NRF. A PATCH of a profile is a heart-beat when it has the form of one. -/
def nrfOpOf (r : Http.Request) (facts : List SbiFact) : Option NrfOp :=
  match callbackOf facts with
  | some (c, _) => if c == "Nnrf_NFManagement_NFStatusNotify" then some .notifyStatus else none
  | none => match (nrfRows.find? fun w => w.method == r.method && w.hasPath r.path).map (·.op) with
    | some NrfOp.updateProfile => some (if isHeartBeatPatch r.json then .heartBeat else .updateProfile)
    | o => o

/-! ## What is remembered -/

/-- What the nodes know of the NRF procedures beside the messages. `told`: for a node and an exchange, the circumstances; `intents`: for an exchange, the operation that its client means; `sequels`: for an exchange, the earlier one that it goes on from.
From: none, a view of a course of events -/
structure NrfMemory where
  told : Std.TreeMap Nat (List (NrfCondition × Bool)) := ∅
  intents : Std.TreeMap Nat NrfOp := ∅
  sequels : Std.TreeMap Nat Nat := ∅

def NrfMemory.toldTo (m : NrfMemory) (node : String) (e : Nat) : List (NrfCondition × Bool) := (m.told.get? (textKey [node] e)).getD []
/-- What is said later of a circumstance replaces what was said before. -/
def NrfMemory.acted (m : NrfMemory) (node : String) : NrfAct → NrfMemory
  | .knows e l => { m with told := m.told.insert (textKey [node] e) (l ++ (m.toldTo node e).filter fun (c, _) => !l.any (·.1 == c)) }
  | .intends e o => { m with intents := m.intents.insert e o }
  | .goesOnFrom e before => { m with sequels := m.sequels.insert e before }
  | .chooses .. | .invokes .. => m

/-- One thing that one node does: a step of `FiveG/Sbi/Node.lean`, or an act of the vocabulary of the NRF, with what is remembered before it.
From: none, how a course of events is cut into pieces -/
structure NrfStep where
  number : Nat
  config : SbiNode
  node : String
  memory : NrfMemory
  event : SbiStep ⊕ NrfAct

def NrfAct.of : Event → Option (Nat × String × NrfAct)
  | .inside n _ node words o => (NrfAct.ofWords words o).map (n, node, ·)
  | .packet _ => none

/-- The steps of the nodes that are judged, in order. -/
def nrfSteps (es : List Event) : List NrfStep :=
  (es.foldl (fun (done, s, m) e => match SbiEvent.of e with
    | some (n, t, node, ev) =>
      let see (s : SbiState) (ev : SbiEvent) : List NrfStep := match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inl ⟨n, t, node, c, s, ev⟩⟩ :: done else done | none => done
      match ev with
      | .act a => (done, s.acted t node a, m)
      | .message peer x => (see s ev, s.sent t node peer x, m)
      | .plain peer x => match s.number n node peer x with
        | some (e, s) => let x : SbiMessage := { exchange := e, message := x }; (see s (.message peer x), s.sent t node peer x, m)
        | none => (done, s, m)
    | none => match NrfAct.of e with
      | some (n, node, a) => (match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inr a⟩ :: done else done | none => done, s, m.acted node a)
      | none => (done, s, m)) (([] : List NrfStep), ({} : SbiState), ({} : NrfMemory))).1.reverse

/-! ## Decisions -/

/-- Whether these circumstances say that this one holds: `none` if they do not speak of it. -/
def nrfSays (l : List (NrfCondition × Bool)) (c : NrfCondition) : Option Bool := (l.find? (·.1 == c)).map (·.2)

/-- A node does something, or does not (`done`). `about`: the thing concerned, as the choice says.
From: 29.510 5.2, 29.510 5.3, 29.510 5.4, 29.510 5.5, 29.510 D -/
structure NrfDecided (choice : NrfChoice) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  about : String := ""
  told : List (NrfCondition × Bool) := []
  done : Bool
deriving DecidableEq
def NrfDecided.is {c : NrfChoice} (x : NrfDecided c) (k : NrfCondition) : Bool := nrfSays x.told k == some true
def NrfDecided.isNot {c : NrfChoice} (x : NrfDecided c) (k : NrfCondition) : Bool := nrfSays x.told k == some false
/-- The node is an NRF. -/
def NrfDecided.byNrf {c : NrfChoice} (x : NrfDecided c) : Bool := x.nfType == "NRF"

/-- The decisions on this choice. What the node knows of the exchange that gives the occasion counts with what the decision itself says. -/
def nrfDecided (choice : NrfChoice) (es : List Event) : List (Nat × NrfDecided choice) := (nrfSteps es).filterMap fun s => match s.event with
  | .inr (.chooses e c about l b) => if c != choice then none else some (s.number, { kind := s.config.kind, nfType := s.config.nfType, about := about, told := l ++ s.memory.toldTo s.node e, done := b })
  | _ => none

/-- A node uses an operation of the NRF, or does not (`done`). `about`: the kind of instances concerned, `"NF"`, `"SCP"`, `"SEPP"` or `"NRF"`, or `"shared data"`.
From: 29.510 5.2.2.1, 29.510 5.3.2.1 -/
structure NrfInvoked (aspect : String) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  op : NrfOp
  about : String := "NF"
  told : List (NrfCondition × Bool) := []
  done : Bool
deriving DecidableEq
def NrfInvoked.is {a : String} (x : NrfInvoked a) (k : NrfCondition) : Bool := nrfSays x.told k == some true
def NrfInvoked.isNot {a : String} (x : NrfInvoked a) (k : NrfCondition) : Bool := nrfSays x.told k == some false
/-- The uses of operations that nodes make or renounce, looked at in one aspect. -/
def nrfInvoked (aspect : String) (es : List Event) : List (Nat × NrfInvoked aspect) := (nrfSteps es).filterMap fun s => match s.event with
  | .inr (.invokes o about l b) => some (s.number, { kind := s.config.kind, nfType := s.config.nfType, op := o, about := about, told := l, done := b })
  | _ => none

/-! ## Messages -/

/-- Another exchange that a message has to do with: its request, and its response once it came.
From: 29.510 5.2.2.5.4, 29.510 5.2.2.5.6 -/
structure NrfTurn where
  request : Http.Request
  response : Option Http.Response := none
deriving DecidableEq

/-- A message of the NRF services, looked at in one aspect. `sent`: the message, as for all services. `intent`: the operation that the client means, when it is said. `told`: what the sender knows of the circumstances. `relays`: the exchange with the message that the sender carries on, when it does.
`follows`: the earlier exchange that this one goes on from: the one that created the subscription, or the one that was redirected.
From: 29.510 5.2.2, 29.510 5.3.2, 29.510 5.4.2, 29.510 5.5.2 -/
structure NrfSent (aspect : String) where
  sent : SbiSent
  intent : Option NrfOp := none
  told : List (NrfCondition × Bool) := []
  relays : Option NrfTurn := none
  follows : Option NrfTurn := none
deriving DecidableEq

def nrfTurn (x : SbiExchange) : NrfTurn := ⟨x.request, x.response⟩
/-- The messages sent, looked at in this aspect. -/
def nrfMessages (aspect : String) (es : List Event) : List (Nat × NrfSent aspect) := (nrfSteps es).filterMap fun s => match s.event with
  | .inl x => match x.event with
    | .message _ m => x.message?.map fun y => (s.number, {
        sent := y, intent := s.memory.intents.get? m.exchange, told := s.memory.toldTo s.node m.exchange, relays := (m.relays.bind x.exchange?).map nrfTurn
        follows := ((s.memory.sequels.get? m.exchange).bind x.exchange?).map nrfTurn })
    | _ => none
  | _ => none

namespace NrfSent
def is {a : String} (x : NrfSent a) (k : NrfCondition) : Bool := nrfSays x.told k == some true
def isNot {a : String} (x : NrfSent a) (k : NrfCondition) : Bool := nrfSays x.told k == some false
def isRequest {a : String} (x : NrfSent a) : Bool := x.sent.isRequest
def byNrf {a : String} (x : NrfSent a) : Bool := x.sent.sender.nfType == "NRF"
def request {a : String} (x : NrfSent a) : Http.Request := x.sent.request
def status {a : String} (x : NrfSent a) : Nat := x.sent.status
/-- The JSON value in the body of the message. -/
def json {a : String} (x : NrfSent a) : Json := (Json.read x.sent.body).getD .null
def known {a : String} (x : NrfSent a) (thing : String) : List String := x.sent.knows thing
def header {a : String} (x : NrfSent a) (name : String) : Option String := x.sent.header name
/-- The operation of the request, or of the request that is answered: what its client means, otherwise what the request itself shows. -/
def op {a : String} (x : NrfSent a) : Option NrfOp := match x.intent with | some o => some o | none => nrfOpOf x.request x.sent.asked
def opIn {a : String} (x : NrfSent a) (l : List NrfOp) : Bool := match x.op with | some o => l.contains o | none => false
/-- It asks for one of these operations. -/
def asksFor {a : String} (x : NrfSent a) (l : List NrfOp) : Bool := x.isRequest && x.opIn l
/-- It answers one of these operations. -/
def answersTo {a : String} (x : NrfSent a) (l : List NrfOp) : Bool := !x.isRequest && x.opIn l
def succeeds {a : String} (x : NrfSent a) : Bool := 200 ≤ x.status && x.status < 300
def isError {a : String} (x : NrfSent a) : Bool := x.sent.isError
/-- The parameters of the query, percent-decoded. -/
def query {a : String} (x : NrfSent a) : List (String × String) := match x.request.query with
  | some q => (Http.pieces '&' q.toList []).map fun p => (percentDecode (String.ofList (p.toList.takeWhile (· != '='))), percentDecode (String.ofList ((p.toList.dropWhile (· != '=')).drop 1)))
  | none => []
def asked {a : String} (x : NrfSent a) (name : String) : List String := (x.query.filter (·.1 == name)).map (·.2)
/-- The resource that the last segment of the request URI names. -/
def resource {a : String} (x : NrfSent a) : String := x.request.path.getLast?.getD ""
/-- The body is a JSON object with details of the problem, of the type that errors have. -/
def hasProblemDetails {a : String} (x : NrfSent a) : Bool := Http.mediaType x.sent.headers == some "application/problem+json" && x.json.isObject
end NrfSent

/-! ## Networks and subscription identities -/

/-- MCC, MNC and, for an SNPN, NID of a network written `"123-45"` or `"123-45-000007ed9d5"`. -/
def networkParts (network : String) : String × String × Option String := match Http.pieces '-' network.toList [] with
  | [mcc, mnc] => (mcc, mnc, none)
  | mcc :: mnc :: nid :: _ => (mcc, mnc, some nid)
  | _ => (network, "", none)
/-- What stands before the original identity of a subscription that was created in this network, in the identity given to a consumer of another one.
From: 29.510 5.2.2.5.3 -/
def subscriptionPrefix (network : String) : String := match networkParts network with
  | (mcc, mnc, none) => mcc ++ mnc ++ "-"
  | (mcc, mnc, some nid) => mcc ++ mnc ++ "-x3Lf57A:nid=" ++ nid ++ ":"
/-- The value names this network: an object with its MCC and MNC, and its NID if it is an SNPN. -/
def namesNetwork (j : Json) (network : String) : Bool := match networkParts network with
  | (mcc, mnc, nid) => (objectsIn 8 j).any fun o => textAt o "mcc" == some mcc && textAt o "mnc" == some mnc && match nid with | some n => (textsIn 8 j).contains n | none => true

/-! ## Examples -/

def nrfInstance : String := "4947a69a-f61b-4bc1-b9da-47c9c5d14b67"
def anNrf : SbiNode := { nfType := "NRF", instanceId := nrfInstance, fqdn := "nrf1.example.com", network := "123-45" }
def nrfTwo : SbiNode := { nfType := "NRF", instanceId := "4947a69a-f61b-4bc1-b9da-47c9c5d14b68", fqdn := "nrf2.example.com", network := "123-45" }
/-- The NRF of another PLMN. -/
def homeNrf : SbiNode := { nfType := "NRF", instanceId := "4947a69a-f61b-4bc1-b9da-47c9c5d14b69", fqdn := "nrf.example.org", network := "999-01" }
def aConsumer : SbiNode := { nfType := "AMF", instanceId := "54804518-4191-46b3-955c-ac631f953ed8", fqdn := "amf1.example.com", network := "123-45" }
def nrfScp : SbiNode := { kind := .scp, nfType := "SCP", instanceId := "54804518-4191-46b3-955c-ac631f953ed7", fqdn := "scp1.example.com", network := "123-45" }

/-- An NF instance ID, or the ID of shared data; the ID of a subscription. -/
def sampleId : String := "4947a69a-f61b-4bc1-b9da-47c9c5d14b64"
/-- The path of a request for this operation, with this text for the segment that the client fills in. -/
def nrfPath (o : NrfOp) (id : String) : List String := (if o.row.api == "" then [] else [o.row.api, "v1"]) ++ o.row.path.map fun s => if s == "*" then id else s
def sampleIdOf : NrfOp → String | .updateSubscription | .unsubscribe | .unsubscribeRoutingInfo => "2a58bf47" | _ => sampleId
/-- A request for this operation. A notification goes to `/notify/7` of its consumer. -/
def nrfRequest (o : NrfOp) (body : String := "") (query : Option String := none) (headers : List (String × String) := []) (id : String := sampleIdOf o) (to : SbiNode := anNrf) : Http.Request :=
  { method := o.row.method, path := if o.row.path.isEmpty then ["notify", "7"] else nrfPath o id, query := query, body := ascii body
    headers := ("host", to.fqdn) :: (if body == "" then [] else [("content-type", if o.row.method == "PATCH" then "application/json-patch+json" else if o == .getToken then "application/x-www-form-urlencoded" else "application/json")]) ++ headers }
/-- The message with which `sender` asks `to` for this operation. -/
def nrfAsk (o : NrfOp) (body : String := "") (query : Option String := none) (headers : List (String × String) := []) (facts : List SbiFact := []) (id : String := sampleIdOf o) (sender : SbiNode := aConsumer) (to : SbiNode := anNrf) : SbiSent :=
  { sender := sender, next := some to, request := nrfRequest o body query headers id to, asked := facts, facts := facts }
def nrfResponse (status : Nat) (body : String := "") (headers : List (String × String) := []) : Http.Response :=
  { status := status, headers := (if body == "" then [] else [("content-type", if status < 400 then "application/json" else "application/problem+json")]) ++ headers, body := ascii body }
/-- The message with which `sender` answers `to`, which asked for this operation. -/
def nrfReply (o : NrfOp) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (sender : SbiNode := anNrf) (to : SbiNode := aConsumer) (request : Http.Request := nrfRequest o (to := sender)) : SbiSent :=
  { sender := sender, next := some to, request := request, response := some (nrfResponse status body headers), facts := facts }

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, takes this decision. -/
def nrfCourseOf {c : NrfChoice} (i : Nat) (x : NrfDecided c) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }), say (n + 1) (n + 1) node (NrfAct.chooses 0 c x.about x.told x.done)]
/-- The course in which a node, the `i`th, uses this operation, or does not. -/
def nrfCourseOfUse {a : String} (i : Nat) (x : NrfInvoked a) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }), say (n + 1) (n + 1) node (NrfAct.invokes x.op x.about x.told x.done)]
/-- The course in which a node, the `i`th, sends this message. The nodes around it are not judged. -/
def nrfCourseOfMessage {a : String} (i : Nat) (x : NrfSent a) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 20 * i; let y := x.sent
  let turn (e : Nat) (t : NrfTurn) : List Event := asks e e "Peer" "Other" e t.request :: (match t.response with | some r => [answers (e + 1) (e + 1) "Other" "Peer" e r] | none => [])
  [say n n node (SbiAct.configured y.sender)] ++ (match y.next with | some c => [say (n + 1) (n + 1) next (SbiAct.configured { c with judged := false })] | none => []) ++
  (match x.relays with | some t => turn (n + 2) t | none => []) ++ (match x.follows with | some t => turn (n + 4) t ++ [say (n + 6) (n + 6) node (NrfAct.goesOnFrom n (n + 4))] | none => []) ++
  (match x.intent with | some o => [say (n + 7) (n + 7) node (NrfAct.intends n o)] | none => []) ++ (if x.told.isEmpty then [] else [say (n + 8) (n + 8) node (NrfAct.knows n x.told)]) ++
  match y.response with
  | none => [asks (n + 10) (n + 10) node next n y.request y.facts (x.relays.map fun _ => n + 2)]
  | some r => [asks (n + 9) (n + 9) next node n y.request y.asked, answers (n + 10) (n + 10) node next n r y.facts (x.relays.map fun _ => n + 2)]

end FiveG.Nrf
