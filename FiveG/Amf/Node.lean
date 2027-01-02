import FiveG.Nrf.Answers
import FiveG.SmPolicy.Node
import FiveG.Amf.Events

/-! What is remembered of a course of events around an AMF, how the course is cut into situations, and how the rules read the messages and the values of a service of the AMF (29.518 6).
Each service has its tables in an `AmfService`: this file is the same for all of them. What HTTP itself needs is remembered as `FiveG/Sbi/Node.lean` says. No rule demands that a node agrees with this file. -/
namespace FiveG.Amf
open FiveG.Gtpu (say)
open FiveG.Sbi
open FiveG.Nrf (NrfTurn afterSegment fitsPath isVersion multipartParts rootJson)
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook formAmong messageOf)

/-! ## The requests of a service -/

/-- How an operation is asked for: its method, and the path of its resource behind the name and the version of the API, where `"*"` is an identity. A notification goes to the URI that its receiver gave, so that it has no path; `callbacks`: its names in the header 3gpp-Sbi-Callback, behind the name of the API; `shows`: an attribute that tells it from another notification with the same name.
From: 29.518 6.1.3.1, 29.518 6.1.5.1, 29.500 B -/
structure AmfRow where
  op : String
  method : String
  path : List String := []
  callbacks : List String := []
  shows : String := ""
/-- The types of the body of a message: `status` is 0 for the request; `optional`: the message may come without a body.
From: 29.518 6.1.3, 29.518 6.1.5 -/
structure AmfBody where
  op : String
  status : Nat
  forms : List CommonForm
  optional : Bool := false
/-- A service of the AMF. `api`: the name in the URI; `callbackApi`: the name before that of a notification; `book`: its data types; `places`: what a message says of the values in it: from its operation, its status, or 0 for a request, the JSON value of the request, and its own one.
From: 29.518 6.1.1, 29.518 6.1.3.1 -/
structure AmfService where
  api : String
  callbackApi : String
  rows : List AmfRow
  bodies : List AmfBody
  book : TypeBook
  places : (op : String) → (status : Nat) → (asked own : Json) → List (String × Bool) := fun _ _ _ _ => []
def AmfRow.isNotification (w : AmfRow) : Bool := !w.callbacks.isEmpty
namespace AmfService
def row (s : AmfService) (op : String) : AmfRow := (s.rows.find? (·.op == op)).getD ⟨op, "", [], [], ""⟩
/-- The path is the one of this row, behind the API name and any version. -/
def hasPath (s : AmfService) (w : AmfRow) (path : List String) : Bool := match afterSegment s.api path with
  | some (v :: r) => isVersion v && fitsPath w.path r
  | _ => false
/-- The operation that a request shows: by its method and its path, or, for a callback of this service, by the name of the callback, whose letters may be capitals or not. -/
def opOf (s : AmfService) (r : Http.Request) (facts : List SbiFact) : Option String := match callbackOf facts with
  | some (c, _) => let l := s.rows.filter fun w => w.callbacks.any fun n => sameText c (s.callbackApi ++ "_" ++ n)
    ((l.find? fun w => w.shows == "" || (rootJson r.headers r.body).has w.shows).orElse fun _ => l.head?).map (·.op)
  | none => (s.rows.find? fun w => !w.isNotification && w.method == r.method && s.hasPath w r.path).map (·.op)
def formsOf (s : AmfService) (op : String) (status : Nat) : List CommonForm := ((s.bodies.find? fun b => b.op == op && b.status == status).map (·.forms)).getD []
end AmfService

/-! ## What is remembered -/

/-- What the nodes know of their exchanges beside the messages. `told`: for a node and an exchange, the circumstances; `said`: the values announced for the next message, each with its place, its type, its circumstances and what is known of it; `intents`: for an exchange, the operation that its client means; `sequels`: for an exchange, the one on which it rests.
From: none, a view of a course of events
Differs: FiveG.SmPolicy.PolicyMemory, whose operations are those of the session policies -/
structure AmfMemory where
  told : Std.TreeMap Nat (List (String × Bool)) := ∅
  said : Std.TreeMap Nat (List (String × String × List (String × Bool) × List (String × String))) := ∅
  intents : Std.TreeMap Nat String := ∅
  sequels : Std.TreeMap Nat Nat := ∅
def AmfMemory.toldTo (m : AmfMemory) (node : String) (e : Nat) : List (String × Bool) := (m.told.get? (textKey [node] e)).getD []
def AmfMemory.saidBy (m : AmfMemory) (node : String) (e : Nat) : List (String × String × List (String × Bool) × List (String × String)) := (m.said.get? (textKey [node] e)).getD []
/-- What is said later of a circumstance replaces what was said before. -/
def AmfMemory.acted (m : AmfMemory) (node : String) : AmfAct → AmfMemory
  | .knows e l => { m with told := m.told.insert (textKey [node] e) (l ++ (m.toldTo node e).filter fun (c, _) => !l.any (·.1 == c)) }
  | .intends e o => { m with intents := m.intents.insert e o }
  | .goesOnFrom e before => { m with sequels := m.sequels.insert e before }
  | .does .. => m

/-- One thing that one node does: a step of `FiveG/Sbi/Node.lean`, or an act of the vocabulary of the AMF, with what is remembered before it.
From: none, how a course of events is cut into pieces
Differs: FiveG.SmPolicy.PolicyStep, whose memory and acts are those of the session policies -/
structure AmfStep where
  number : Nat
  config : SbiNode
  node : String
  memory : AmfMemory
  event : SbiStep ⊕ AmfAct

def AmfAct.of : Event → Option (Nat × String × AmfAct)
  | .inside n _ node words o => (AmfAct.ofWords words o).map (n, node, ·)
  | .packet _ => none

/-- The steps of the nodes that are judged, in order. -/
def amfSteps (es : List Event) : List AmfStep :=
  (es.foldl (fun (done, s, m) e => match SbiEvent.of e with
    | some (n, t, node, ev) =>
      let see (s : SbiState) (ev : SbiEvent) : List AmfStep := match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inl ⟨n, t, node, c, s, ev⟩⟩ :: done else done | none => done
      let after (x : Nat) : AmfMemory := { m with said := m.said.erase (textKey [node] x) }
      match ev with
      | .act a => (done, s.acted t node a, m)
      | .message peer x => (see s ev, s.sent t node peer x, after x.exchange)
      | .plain peer x => match s.number n node peer x with
        | some (e, s) => let x : SbiMessage := { exchange := e, message := x }; (see s (.message peer x), s.sent t node peer x, after e)
        | none => (done, s, m)
    | none => match AmfAct.of e with
      | some (n, node, a) => (match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inr a⟩ :: done else done | none => done, s, m.acted node a)
      | none => match SmPolicy.announcedIn e with
        | some (node, x, p, t, c, k) => (done, s, { m with said := m.said.insert (textKey [node] x) (m.saidBy node x ++ [(p, t, c, k)]) })
        | none => (done, s, m)) (([] : List AmfStep), ({} : SbiState), ({} : AmfMemory))).1.reverse

/-! ## Deeds -/

/-- A node does something, or does not (`done`). `about`: the thing concerned; `told`: the circumstances, and whether each holds; `known`: what it uses or what comes out.
From: 29.518 4.1, 29.518 6.1
Differs: FiveG.SmPolicy.PolicyDeed, which is read from the acts of the nodes around a PCF -/
structure AmfDeed (aspect : String) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  deed : String
  about : String := ""
  told : List (String × Bool) := []
  known : List (String × String) := []
  done : Bool
deriving DecidableEq
namespace AmfDeed
def holds {a : String} (x : AmfDeed a) (case : List String) : Bool := allHold x.told case
def knows {a : String} (x : AmfDeed a) (name : String) : List String := givenFor x.known name
def isNf {a : String} (x : AmfDeed a) : Bool := x.kind == .nf
def isAmf {a : String} (x : AmfDeed a) : Bool := x.isNf && x.nfType == "AMF"
/-- The table has the deed, for circumstances that hold. -/
def isDue {a : String} (x : AmfDeed a) (l : List CommonDuty) : Bool := l.any fun d => d.deed == x.deed && d.cases.any x.holds
end AmfDeed
/-- The deeds of the nodes that are judged. What the node knows of the exchange that gives the occasion counts with what the deed itself says. -/
def amfDeeds (aspect : String) (es : List Event) : List (Nat × AmfDeed aspect) := (amfSteps es).filterMap fun s => match s.event with
  | .inr (.does e d about l k b) => some (s.number, { kind := s.config.kind, nfType := s.config.nfType, deed := d, about := about, told := l ++ s.memory.toldTo s.node e, known := k, done := b })
  | _ => none

/-! ## Messages -/

/-- A message of a service of the AMF, looked at in one aspect. `sent`: the message, as for all services. `intent`: the operation that the client means, when it is said. `told`: what the sender knows of the circumstances. `follows`: the exchange on which this one rests, such as the one that created the subscription.
From: 29.518 6.1.3, 29.518 6.1.5
Differs: FiveG.SmPolicy.PolicySent, whose intent is an operation of the session policies -/
structure AmfSent (aspect : String) where
  sent : SbiSent
  intent : Option String := none
  told : List (String × Bool) := []
  follows : Option NrfTurn := none
deriving DecidableEq

/-- The messages sent, looked at in this aspect. -/
def amfMessages (aspect : String) (es : List Event) : List (Nat × AmfSent aspect) := (amfSteps es).filterMap fun s => match s.event with
  | .inl x => match x.event with
    | .message _ m => x.message?.map fun y => (s.number, {
        sent := y, intent := s.memory.intents.get? m.exchange, told := s.memory.toldTo s.node m.exchange, follows := ((s.memory.sequels.get? m.exchange).bind x.exchange?).map Nrf.nrfTurn })
    | _ => none
  | _ => none

namespace AmfSent
def is {a : String} (x : AmfSent a) (c : String) : Bool := x.told.contains (c, true)
def isNot {a : String} (x : AmfSent a) (c : String) : Bool := x.told.contains (c, false)
def isRequest {a : String} (x : AmfSent a) : Bool := x.sent.isRequest
/-- The sender is a network function, neither an SCP nor a SEPP. -/
def byNf {a : String} (x : AmfSent a) : Bool := x.sent.sender.kind == .nf
def byAmf {a : String} (x : AmfSent a) : Bool := x.byNf && x.sent.sender.nfType == "AMF"
def request {a : String} (x : AmfSent a) : Http.Request := x.sent.request
def status {a : String} (x : AmfSent a) : Nat := x.sent.status
/-- The JSON value of the message: its body, or the first part of a multipart body. -/
def json {a : String} (x : AmfSent a) : Json := rootJson x.sent.headers x.sent.body
/-- The JSON value of the request, also of the request that is answered. -/
def askedJson {a : String} (x : AmfSent a) : Json := rootJson x.request.headers x.request.body
/-- The parts of a multipart body, the first one included: the headers of each, and its content. -/
def parts {a : String} (x : AmfSent a) : List (List (String × String) × List Char) := multipartParts x.sent.headers x.sent.body
def isMultipart {a : String} (x : AmfSent a) : Bool := Http.mediaType x.sent.headers == some "multipart/related"
def known {a : String} (x : AmfSent a) (thing : String) : List String := x.sent.knows thing
def header {a : String} (x : AmfSent a) (name : String) : Option String := x.sent.header name
def succeeds {a : String} (x : AmfSent a) : Bool := 200 ≤ x.status && x.status < 300
/-- The operation of the request, or of the request that is answered: what its client means, otherwise what the request itself shows. -/
def opFrom {a : String} (s : AmfService) (x : AmfSent a) : Option String := match x.intent with | some o => some o | none => s.opOf x.request x.sent.asked
end AmfSent

/-! ## Values in messages -/

/-- The values of the types of the service in a message: those in the JSON value of a message of the service, whose type the operation tells, and those that the sender announced. The circumstances of the exchange hold for each of them, and those of an announced value for it alone. -/
def valuesOfMessage (s : AmfService) (aspect : String) (m : AmfMemory) (node : String) (e : Nat) (y : SbiSent) : List (CommonValue aspect) :=
  let told := m.toldTo node e
  let op := match m.intents.get? e with | some o => some o | none => s.opOf y.request y.asked
  let inBody := match op with
    | none => []
    | some o => match s.formsOf o y.status, rootJson y.headers y.body with
      | [], _ | _, .null => []
      | l, j => match formAmong s.book l j with
        | some f => (s.book.valuesIn 24 f j).map fun (t, v) => { type := t, value := v, told := s.places o y.status (rootJson y.request.headers y.request.body) j ++ told }
        | none => []
  inBody ++ (m.saidBy node e).flatMap fun (place, t0, c, k) => (valuesAt (messageOf y) place t0).flatMap fun j => (s.book.valuesIn 24 (.ofType t0) j).zipIdx.map fun ((t, v), i) =>
    let itself := i == 0 || (i == 1 && (s.book.nullableOf t0).isSome)
    { type := t, value := v, told := (if itself then c else []) ++ told, known := if itself then k else [] }
/-- The values of the types of the service in the messages of the nodes that are judged. -/
def valuesInService (s : AmfService) (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := (amfSteps es).flatMap fun w => match w.event with
  | .inl x => match x.event with
    | .message _ m => match x.message? with | some y => (valuesOfMessage s aspect w.memory w.node m.exchange y).map (w.number, ·) | none => []
    | _ => []
  | _ => []

/-! ## Questions to a value and to the rows of a list of types

They are those of `FiveG/SmPolicy/Node.lean`, with two more: a row that is called for in some cases and allowed in others is out of place only when none of them is there, and a row may be recommended. -/

/-- The row is shut out: one of its `barred` conditions is so; or its table lets it be given in certain cases only, and none of them is there, nor a case that calls for it. -/
def isShutOut {a : String} (x : CommonValue a) (r : CommonAttribute) : Bool := (r.barred.any fun (c, b) => SmPolicy.isSo x.value x.told c == some b) ||
  (!r.offered.isEmpty && (r.offered ++ r.needed ++ r.wanted).all (SmPolicy.caseFails x.value x.told))
def shutOutIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (SmPolicy.rowsIn l x.type).filter (isShutOut x)
/-- The attributes that the text recommends in the circumstances, and that no case demands. -/
def wantedIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (SmPolicy.rowsIn l x.type).filter fun r => r.wanted.any (SmPolicy.holdsIn x) && !r.needed.any (SmPolicy.holdsIn x)
/-- The attributes that are there or not as the sender likes: presence O without a case of its own, or a case that the text leaves open. -/
def openIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (SmPolicy.rowsIn l x.type).filter fun r =>
  r.optional && r.offered.isEmpty && !r.needed.any (SmPolicy.holdsIn x) && !r.wanted.any (SmPolicy.holdsIn x) && !isShutOut x r

/-! ## Examples -/

def anAmf : SbiNode := { nfType := "AMF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14a01", fqdn := "amf1.example.com", network := "123-45" }
/-- A network function that uses the AMF, here an SMF. -/
def aConsumer : SbiNode := { nfType := "SMF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14a02", fqdn := "smf1.example.com", network := "123-45" }

/-- An answer. Its body is JSON, or Problem Details for an error, unless the headers say another media type. -/
def amfResponse (status : Nat) (body : String) (headers : List (String × String)) : Http.Response :=
  { status := status, headers := (if body == "" || headers.any (·.1 == "content-type") then [] else [("content-type", if status < 400 then "application/json" else "application/problem+json")]) ++ headers, body := ascii body }

namespace AmfService
/-- The path of a request for this operation, with this identity where the row has one. A notification goes to `/notify/7` of the consumer. -/
def pathFor (s : AmfService) (op : String) (ids : List String) : List String := let w := s.row op
  if w.isNotification then ["notify", "7"] else [s.api, "v1"] ++ (w.path.foldl (fun (done, ids) p => if p == "*" then (done ++ [ids.headD "x"], ids.drop 1) else (done ++ [p], ids)) (([] : List String), ids)).1
def requestFor (s : AmfService) (op : String) (ids : List String) (body : String) (headers : List (String × String)) : Http.Request :=
  { method := (s.row op).method, path := s.pathFor op ids, query := none, body := ascii body,
    headers := ("host", (if (s.row op).isNotification then aConsumer else anAmf).fqdn) :: (if body == "" || headers.any (·.1 == "content-type") then [] else [("content-type", "application/json")]) ++ headers }
/-- The facts that a notification has beside those given. -/
def factsFor (s : AmfService) (op : String) (facts : List SbiFact) : List SbiFact := match (s.row op).callbacks with | c :: _ => .callback (s.callbackApi ++ "_" ++ c) 1 :: facts | [] => facts
/-- The message that asks for this operation: of the consumer to the AMF, or of the AMF to the consumer for a notification. -/
def askFor (s : AmfService) (op : String) (ids : List String) (body : String) (headers : List (String × String)) (facts : List SbiFact) : SbiSent :=
  let (a, b) := if (s.row op).isNotification then (anAmf, aConsumer) else (aConsumer, anAmf)
  { sender := a, next := some b, request := s.requestFor op ids body headers, asked := s.factsFor op facts, facts := s.factsFor op facts }
/-- The message that answers the request for this operation. -/
def answerFor (s : AmfService) (op : String) (ids : List String) (status : Nat) (body : String) (headers : List (String × String)) (facts : List SbiFact) (asked : String) : SbiSent :=
  let (a, b) := if (s.row op).isNotification then (aConsumer, anAmf) else (anAmf, aConsumer)
  { sender := a, next := some b, request := s.requestFor op ids asked [], asked := s.factsFor op [], response := some (amfResponse status body headers), facts := facts }
end AmfService

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, does this. -/
def courseOfAmfDeed {a : String} (i : Nat) (x : AmfDeed a) : List Event :=
  let node := "Node " ++ toString i; let n := 20 * i
  [say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }), say (n + 1) (n + 1) node (AmfAct.does 0 x.deed x.about x.told x.known x.done)]
/-- The course in which a node, the `i`th, sends this message. The nodes around it are not judged. -/
def courseOfAmfMessage {a : String} (i : Nat) (x : AmfSent a) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 20 * i; let y := x.sent
  let turn (e : Nat) (t : NrfTurn) : List Event := asks e e "Peer" "Other" e t.request :: (match t.response with | some r => [answers (e + 1) (e + 1) "Other" "Peer" e r] | none => [])
  [say n n node (SbiAct.configured y.sender)] ++ (match y.next with | some c => [say (n + 1) (n + 1) next (SbiAct.configured { c with judged := false })] | none => []) ++
  (match x.follows with | some t => turn (n + 4) t ++ [say (n + 6) (n + 6) node (AmfAct.goesOnFrom n (n + 4))] | none => []) ++
  (match x.intent with | some o => [say (n + 7) (n + 7) node (AmfAct.intends n o)] | none => []) ++ (if x.told.isEmpty then [] else [say (n + 8) (n + 8) node (AmfAct.knows n x.told)]) ++
  match y.response with
  | none => [asks (n + 10) (n + 10) node next n y.request y.facts]
  | some r => [asks (n + 9) (n + 9) next node n y.request y.asked, answers (n + 10) (n + 10) node next n r y.facts]

end FiveG.Amf
