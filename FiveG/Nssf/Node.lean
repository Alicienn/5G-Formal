import FiveG.Nrf.Node
import FiveG.Nssf.Events

/-! What is remembered of a course of events around an NSSF, how the course is cut into situations, and how the rules read the messages of the NSSF services (29.531).
What HTTP itself needs is remembered as `FiveG/Sbi/Node.lean` says. No rule demands that a node agrees with this file. -/
namespace FiveG.Nssf
open FiveG.Gtpu (say)
open FiveG.Sbi
open FiveG.Nrf (NrfTurn afterSegment fitsPath isVersion objectsIn textsIn textAt elementsAt isTrue patchItems startsWithText lastSegment aConsumer nrfScp)

/-! ## The requests of the NSSF services -/

/-- How an operation is asked for: its method, the name and the version of its API in the URI, and the path after them; `"*"` is a segment that the client fills in. A notification has no path of its own: it goes to a callback URI.
From: 29.531 6.1.1, 29.531 6.1.3.1, 29.531 6.2.1, 29.531 6.2.3.1 -/
structure NssfRow where
  op : NssfOp
  method : String
  api : String := ""
  version : String := ""
  path : List String := []

def nssfRows : List NssfRow := [
  ⟨.getSliceInformation, "GET", "nnssf-nsselection", "v2", ["network-slice-information"]⟩,
  ⟨.putAvailability, "PUT", "nnssf-nssaiavailability", "v1", ["nssai-availability", "*"]⟩, ⟨.patchAvailability, "PATCH", "nnssf-nssaiavailability", "v1", ["nssai-availability", "*"]⟩,
  ⟨.deleteAvailability, "DELETE", "nnssf-nssaiavailability", "v1", ["nssai-availability", "*"]⟩, ⟨.subscribeToEvents, "POST", "nnssf-nssaiavailability", "v1", ["nssai-availability", "subscriptions"]⟩,
  ⟨.patchSubscription, "PATCH", "nnssf-nssaiavailability", "v1", ["nssai-availability", "subscriptions", "*"]⟩, ⟨.deleteSubscription, "DELETE", "nnssf-nssaiavailability", "v1", ["nssai-availability", "subscriptions", "*"]⟩,
  ⟨.askOptions, "OPTIONS", "nnssf-nssaiavailability", "v1", ["nssai-availability"]⟩, ⟨.notifyEvents, "POST", "", "", []⟩]
def NssfOp.row (o : NssfOp) : NssfRow := (nssfRows.find? (·.op == o)).getD ⟨o, "", "", "", []⟩
/-- The path of a request is the one of this row, behind the API name and any version. -/
def NssfRow.hasPath (w : NssfRow) (path : List String) : Bool := match afterSegment w.api path with
  | some (v :: r) => isVersion v && fitsPath w.path r
  | _ => false
/-- The operation that a request shows by its method and its path, or by the callback that it is. -/
def nssfOpOf (r : Http.Request) (facts : List SbiFact) : Option NssfOp := match callbackOf facts with
  | some (c, _) => if c == "Nnssf_NSSAIAvailability_Notification" then some .notifyEvents else none
  | none => (nssfRows.find? fun w => w.api != "" && w.method == r.method && w.hasPath r.path).map (·.op)

/-! ## What is remembered -/

/-- What the nodes know of the NSSF procedures beside the messages. `told`: for a node and an exchange, the circumstances; `intents`: for an exchange, the operation that its client means; `sequels`: for an exchange, the one that created the subscription concerned.
From: none, a view of a course of events -/
structure NssfMemory where
  told : Std.TreeMap Nat (List (NssfCondition × Bool)) := ∅
  intents : Std.TreeMap Nat NssfOp := ∅
  sequels : Std.TreeMap Nat Nat := ∅
def NssfMemory.toldTo (m : NssfMemory) (node : String) (e : Nat) : List (NssfCondition × Bool) := (m.told.get? (textKey [node] e)).getD []
/-- What is said later of a circumstance replaces what was said before. -/
def NssfMemory.acted (m : NssfMemory) (node : String) : NssfAct → NssfMemory
  | .knows e l => { m with told := m.told.insert (textKey [node] e) (l ++ (m.toldTo node e).filter fun (c, _) => !l.any (·.1 == c)) }
  | .intends e o => { m with intents := m.intents.insert e o }
  | .goesOnFrom e before => { m with sequels := m.sequels.insert e before }
  | .chooses .. => m

/-- One thing that one node does: a step of `FiveG/Sbi/Node.lean`, or an act of the vocabulary of the NSSF, with what is remembered before it.
From: none, how a course of events is cut into pieces -/
structure NssfStep where
  number : Nat
  config : SbiNode
  node : String
  memory : NssfMemory
  event : SbiStep ⊕ NssfAct

def NssfAct.of : Event → Option (Nat × String × NssfAct)
  | .inside n _ node words o => (NssfAct.ofWords words o).map (n, node, ·)
  | .packet _ => none

/-- The steps of the nodes that are judged, in order. -/
def nssfSteps (es : List Event) : List NssfStep :=
  (es.foldl (fun (done, s, m) e => match SbiEvent.of e with
    | some (n, t, node, ev) =>
      let see (s : SbiState) (ev : SbiEvent) : List NssfStep := match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inl ⟨n, t, node, c, s, ev⟩⟩ :: done else done | none => done
      match ev with
      | .act a => (done, s.acted t node a, m)
      | .message peer x => (see s ev, s.sent t node peer x, m)
      | .plain peer x => match s.number n node peer x with
        | some (e, s) => let x : SbiMessage := { exchange := e, message := x }; (see s (.message peer x), s.sent t node peer x, m)
        | none => (done, s, m)
    | none => match NssfAct.of e with
      | some (n, node, a) => (match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inr a⟩ :: done else done | none => done, s, m.acted node a)
      | none => (done, s, m)) (([] : List NssfStep), ({} : SbiState), ({} : NssfMemory))).1.reverse

/-! ## Decisions -/

/-- Whether these circumstances say that this one holds: `none` if they do not speak of it. -/
def nssfSays (l : List (NssfCondition × Bool)) (c : NssfCondition) : Option Bool := (l.find? (·.1 == c)).map (·.2)

/-- A node does something, or does not (`done`). `about`: the thing concerned, as the choice says.
From: 29.531 5, 29.531 6 -/
structure NssfDecided (choice : NssfChoice) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  about : String := ""
  told : List (NssfCondition × Bool) := []
  done : Bool
deriving DecidableEq
def NssfDecided.is {c : NssfChoice} (x : NssfDecided c) (k : NssfCondition) : Bool := nssfSays x.told k == some true
def NssfDecided.isNot {c : NssfChoice} (x : NssfDecided c) (k : NssfCondition) : Bool := nssfSays x.told k == some false
/-- The node is an NSSF. -/
def NssfDecided.byNssf {c : NssfChoice} (x : NssfDecided c) : Bool := x.kind == .nf && x.nfType == "NSSF"

/-- The decisions on this choice. What the node knows of the exchange that gives the occasion counts with what the decision itself says. -/
def nssfDecided (choice : NssfChoice) (es : List Event) : List (Nat × NssfDecided choice) := (nssfSteps es).filterMap fun s => match s.event with
  | .inr (.chooses e c about l b) => if c != choice then none else some (s.number, { kind := s.config.kind, nfType := s.config.nfType, about := about, told := l ++ s.memory.toldTo s.node e, done := b })
  | _ => none

/-! ## Messages -/

/-- A message of the NSSF services, looked at in one aspect. `sent`: the message, as for all services. `intent`: the operation that the client means, when it is said. `told`: what the sender knows of the circumstances. `relays`: the exchange with the message that the sender carries on, when it does. `follows`: the exchange that created the subscription concerned.
From: 29.531 5.2.2, 29.531 5.3.2 -/
structure NssfSent (aspect : String) where
  sent : SbiSent
  intent : Option NssfOp := none
  told : List (NssfCondition × Bool) := []
  relays : Option NrfTurn := none
  follows : Option NrfTurn := none
deriving DecidableEq

/-- The messages sent, looked at in this aspect. -/
def nssfMessages (aspect : String) (es : List Event) : List (Nat × NssfSent aspect) := (nssfSteps es).filterMap fun s => match s.event with
  | .inl x => match x.event with
    | .message _ m => x.message?.map fun y => (s.number, {
        sent := y, intent := s.memory.intents.get? m.exchange, told := s.memory.toldTo s.node m.exchange, relays := (m.relays.bind x.exchange?).map Nrf.nrfTurn
        follows := ((s.memory.sequels.get? m.exchange).bind x.exchange?).map Nrf.nrfTurn })
    | _ => none
  | _ => none

/-- The parameters of the query of a request, percent-decoded. -/
def queryOf (r : Http.Request) : List (String × String) := match r.query with
  | some q => (Http.pieces '&' q.toList []).map fun p => (percentDecode (String.ofList (p.toList.takeWhile (· != '='))), percentDecode (String.ofList ((p.toList.dropWhile (· != '=')).drop 1)))
  | none => []
/-- The query of a request as one JSON object: the value of a parameter is the JSON value that it writes, or a string if it writes none. -/
def queryJson (r : Http.Request) : Json := .object ((queryOf r).map fun (n, v) => (n, if ["nf-type", "nf-id", "supported-features"].contains n then .string v else (Json.read (ascii v)).getD (.string v)))

namespace NssfSent
def is {a : String} (x : NssfSent a) (k : NssfCondition) : Bool := nssfSays x.told k == some true
def isNot {a : String} (x : NssfSent a) (k : NssfCondition) : Bool := nssfSays x.told k == some false
def isRequest {a : String} (x : NssfSent a) : Bool := x.sent.isRequest
def byNssf {a : String} (x : NssfSent a) : Bool := x.sent.sender.kind == .nf && x.sent.sender.nfType == "NSSF"
/-- The sender is a network function, neither an SCP nor a SEPP. -/
def byNf {a : String} (x : NssfSent a) : Bool := x.sent.sender.kind == .nf
def request {a : String} (x : NssfSent a) : Http.Request := x.sent.request
def status {a : String} (x : NssfSent a) : Nat := x.sent.status
/-- The JSON value in the body of the message. -/
def json {a : String} (x : NssfSent a) : Json := (Json.read x.sent.body).getD .null
/-- The JSON value in the body of the request, also of the request that is answered. -/
def askedJson {a : String} (x : NssfSent a) : Json := x.request.json
/-- The parameters of the query of the request, also of the request that is answered. -/
def query {a : String} (x : NssfSent a) : Json := queryJson x.request
def known {a : String} (x : NssfSent a) (thing : String) : List String := x.sent.knows thing
def header {a : String} (x : NssfSent a) (name : String) : Option String := x.sent.header name
/-- The operation of the request, or of the request that is answered: what its client means, otherwise what the request itself shows. -/
def op {a : String} (x : NssfSent a) : Option NssfOp := match x.intent with | some o => some o | none => nssfOpOf x.request x.sent.asked
def opIn {a : String} (x : NssfSent a) (l : List NssfOp) : Bool := match x.op with | some o => l.contains o | none => false
/-- It asks for one of these operations. -/
def asksFor {a : String} (x : NssfSent a) (l : List NssfOp) : Bool := x.isRequest && x.opIn l
/-- It answers one of these operations. -/
def answersTo {a : String} (x : NssfSent a) (l : List NssfOp) : Bool := !x.isRequest && x.opIn l
def succeeds {a : String} (x : NssfSent a) : Bool := 200 ≤ x.status && x.status < 300
/-- It is a successful answer to one of these operations. -/
def grants {a : String} (x : NssfSent a) (l : List NssfOp) : Bool := x.answersTo l && x.succeeds
end NssfSent

/-! ## Reading the data types -/

/-- An S-NSSAI as the key of a map: its SST in decimal digits, then "-" and its SD if there is one. -/
def snssaiKey (j : Json) : String := match j.values "sst" with
  | [.integer n] => toString n.toNat ++ match textAt j "sd" with | some d => "-" ++ String.ofList (Http.lower d.toList) | none => ""
  | _ => ""
/-- The S-NSSAIs in the array under this name. -/
def snssaisAt (j : Json) (name : String) : List String := (elementsAt j name).map snssaiKey
/-- The objects under this name: the value itself, or the elements of the array. -/
def objectsAt (j : Json) (name : String) : List Json := (j.values name).flatMap fun | .array l => l | v => [v]
/-- The names of the members of the object under this name: the keys of a map. -/
def keysAt (j : Json) (name : String) : List String := (j.values name).flatMap fun | .object l => l.map (·.1) | _ => []
def isFalse (j : Json) (name : String) : Bool := match j.values name with | [.bool false] => true | _ => false
/-- The attribute is there with an empty array. -/
def isEmptyList (j : Json) (name : String) : Bool := match j.values name with | [.array []] => true | _ => false
/-- The parameter with the slice information that a registration, a PDU session or a UE configuration update asks for. -/
def sliceRequest (query : Json) (name : String) : Json := (query.values name).headD .null
/-- Both lists have the same elements, in any order. -/
def sameSet (a b : List String) : Bool := a.all (fun t => b.any (sameText t)) && b.all fun t => a.any (sameText t)
/-- The event types to which a creation of a subscription asks to subscribe. -/
def eventsOf (creation : Json) : List String := (textAt creation "event").toList ++ (elementsAt creation "additionalEvents").filterMap Json.string?

/-! ## Examples -/

def anNssf : SbiNode := { nfType := "NSSF", instanceId := "5a1b2c3d-1111-4bc1-b9da-47c9c5d14b01", fqdn := "nssf1.example.com", network := "123-45" }
/-- The NSSF of the home PLMN. -/
def homeNssf : SbiNode := { nfType := "NSSF", instanceId := "5a1b2c3d-1111-4bc1-b9da-47c9c5d14b02", fqdn := "nssf.example.org", network := "999-01" }

/-- A text percent-encoded for a query: letters, digits and `-._~` stay. -/
def percentEncode (s : String) : String := String.ofList (s.toList.flatMap fun c =>
  let digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 55 + n)
  if isLetter c || c.isDigit || ['-', '.', '_', '~'].contains c then [c] else ['%', digit (c.toNat / 16), digit (c.toNat % 16)])
/-- A query with these parameters after those that identify the consumer. -/
def nssfQuery (parameters : List (String × String)) (consumer : SbiNode := aConsumer) : String :=
  ([("nf-type", consumer.nfType), ("nf-id", consumer.instanceId)] ++ parameters).foldl (fun s (n, v) => (if s == "" then "" else s ++ "&") ++ n ++ "=" ++ percentEncode v) ""

/-- The path of a request for this operation, with this text for the segment that the client fills in. -/
def nssfPath (o : NssfOp) (id : String) : List String := [o.row.api, o.row.version] ++ o.row.path.map fun s => if s == "*" then id else s
def nssfIdOf (o : NssfOp) (sender : SbiNode) : String := if o == .patchSubscription || o == .deleteSubscription then "sub-7" else sender.instanceId
/-- A request for this operation. A notification goes to `/notify/7` of its consumer. -/
def nssfRequest (o : NssfOp) (body : String := "") (query : Option String := none) (headers : List (String × String) := []) (sender : SbiNode := aConsumer) (to : SbiNode := anNssf) : Http.Request :=
  { method := o.row.method, path := if o == .notifyEvents then ["notify", "7"] else nssfPath o (nssfIdOf o sender), query := query, body := ascii body
    headers := ("host", to.fqdn) :: (if body == "" then [] else [("content-type", if o.row.method == "PATCH" then "application/json-patch+json" else "application/json")]) ++ headers }
/-- The message with which `sender` asks `to` for this operation. -/
def nssfAsk (o : NssfOp) (body : String := "") (query : Option String := none) (headers : List (String × String) := []) (facts : List SbiFact := []) (sender : SbiNode := aConsumer) (to : SbiNode := anNssf) : SbiSent :=
  { sender := sender, next := some to, request := nssfRequest o body query headers sender to, asked := facts, facts := facts }
/-- The GET request with these parameters. -/
def sliceAsk (parameters : List (String × String)) (facts : List SbiFact := []) (sender : SbiNode := aConsumer) (to : SbiNode := anNssf) : SbiSent :=
  nssfAsk .getSliceInformation "" (some (nssfQuery parameters sender)) [] facts sender to
/-- The message with which the NSSF notifies the consumer. -/
def nssfNotice (body : String) (facts : List SbiFact := []) (sender : SbiNode := anNssf) (to : SbiNode := aConsumer) : SbiSent :=
  nssfAsk .notifyEvents body none [] (.callback "Nnssf_NSSAIAvailability_Notification" 1 :: facts) sender to
def nssfResponse (status : Nat) (body : String := "") (headers : List (String × String) := []) : Http.Response :=
  { status := status, headers := (if body == "" then [] else [("content-type", if status < 300 then "application/json" else "application/problem+json")]) ++ headers, body := ascii body }
/-- The message with which `sender` answers `to`, which sent this request. -/
def nssfAnswer (request : SbiSent) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (sender : SbiNode := anNssf) (to : SbiNode := aConsumer) : SbiSent :=
  { sender := sender, next := some to, request := request.request, asked := request.facts, response := some (nssfResponse status body headers), facts := facts }
/-- The exchange that created a subscription, with this body in the request and this identity in the answer. -/
def nssfCreation (body : String) (id : String := "sub-7") : NrfTurn :=
  ⟨nssfRequest .subscribeToEvents body, some (nssfResponse 201 ("{\"subscriptionId\":\"" ++ id ++ "\"}") [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/" ++ id)])⟩

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, takes this decision. -/
def nssfCourseOf {c : NssfChoice} (i : Nat) (x : NssfDecided c) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }), say (n + 1) (n + 1) node (NssfAct.chooses 0 c x.about x.told x.done)]
/-- The course in which a node, the `i`th, sends this message. The nodes around it are not judged. -/
def nssfCourseOfMessage {a : String} (i : Nat) (x : NssfSent a) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 20 * i; let y := x.sent
  let turn (e : Nat) (t : NrfTurn) : List Event := asks e e "Peer" "Other" e t.request :: (match t.response with | some r => [answers (e + 1) (e + 1) "Other" "Peer" e r] | none => [])
  [say n n node (SbiAct.configured y.sender)] ++ (match y.next with | some c => [say (n + 1) (n + 1) next (SbiAct.configured { c with judged := false })] | none => []) ++
  (match x.relays with | some t => turn (n + 2) t | none => []) ++ (match x.follows with | some t => turn (n + 4) t ++ [say (n + 6) (n + 6) node (NssfAct.goesOnFrom n (n + 4))] | none => []) ++
  (match x.intent with | some o => [say (n + 7) (n + 7) node (NssfAct.intends n o)] | none => []) ++ (if x.told.isEmpty then [] else [say (n + 8) (n + 8) node (NssfAct.knows n x.told)]) ++
  match y.response with
  | none => [asks (n + 10) (n + 10) node next n y.request y.facts (x.relays.map fun _ => n + 2)]
  | some r => [asks (n + 9) (n + 9) next node n y.request y.asked, answers (n + 10) (n + 10) node next n r y.facts (x.relays.map fun _ => n + 2)]

end FiveG.Nssf
