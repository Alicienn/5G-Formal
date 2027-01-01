import FiveG.Nrf.Node
import FiveG.Nssf.Node
import FiveG.Ausf.Events

/-! What is remembered of a course of events around an AUSF, how the course is cut into situations, and how the rules read the messages of the AUSF services (29.509).
What HTTP itself needs is remembered as `FiveG/Sbi/Node.lean` says. No rule demands that a node agrees with this file. -/
namespace FiveG.Ausf
open FiveG.Gtpu (say)
open FiveG.Sbi
open FiveG.Nrf (NrfTurn afterSegment fitsPath isVersion textAt elementsAt isTrue aConsumer)

/-! ## The requests of the AUSF services -/

/-- How an operation is asked for: its method, the name and the version of its API in the URI, and the path after them; `"*"` is a segment that the client fills in.
From: 29.509 6.1.3.1, 29.509 6.2.3.1, 29.509 6.3.3.1
Differs: FiveG.Nssf.NssfRow, the operations of another service -/
structure AusfRow where
  op : AusfOp
  method : String
  api : String
  version : String
  path : List String

def ausfRows : List AusfRow := [
  ⟨.authenticate, "POST", "nausf-auth", "v1", ["ue-authentications"]⟩, ⟨.deregister, "POST", "nausf-auth", "v1", ["ue-authentications", "deregister"]⟩,
  ⟨.confirmAka, "PUT", "nausf-auth", "v1", ["ue-authentications", "*", "5g-aka-confirmation"]⟩, ⟨.removeAkaResult, "DELETE", "nausf-auth", "v1", ["ue-authentications", "*", "5g-aka-confirmation"]⟩,
  ⟨.continueEap, "POST", "nausf-auth", "v1", ["ue-authentications", "*", "eap-session"]⟩, ⟨.removeEapResult, "DELETE", "nausf-auth", "v1", ["ue-authentications", "*", "eap-session"]⟩,
  ⟨.authenticateRg, "POST", "nausf-auth", "v1", ["rg-authentications"]⟩, ⟨.authenticateProse, "POST", "nausf-auth", "v1", ["prose-authentications"]⟩,
  ⟨.continueProse, "POST", "nausf-auth", "v1", ["prose-authentications", "*", "prose-auth"]⟩, ⟨.removeProseResult, "DELETE", "nausf-auth", "v1", ["prose-authentications", "*", "prose-auth"]⟩,
  ⟨.protectSor, "POST", "nausf-sorprotection", "v1", ["*", "ue-sor"]⟩, ⟨.protectUpu, "POST", "nausf-upuprotection", "v1", ["*", "ue-upu"]⟩]
def AusfOp.row (o : AusfOp) : AusfRow := (ausfRows.find? (·.op == o)).getD ⟨o, "", "", "", []⟩
/-- A path without the empty segment that a final slash leaves. -/
def withoutEndSlash (path : List String) : List String := if path.getLast? == some "" then path.dropLast else path
/-- The path of a request is the one of this row, behind the API name and any version. -/
def AusfRow.hasPath (w : AusfRow) (path : List String) : Bool := match afterSegment w.api path with
  | some (v :: r) => isVersion v && fitsPath w.path (withoutEndSlash r)
  | _ => false
/-- The operation that a request shows by its method and its path. -/
def ausfOpOf (r : Http.Request) : Option AusfOp := (ausfRows.find? fun w => w.method == r.method && w.hasPath r.path).map (·.op)

/-! ## What is remembered -/

/-- What the nodes know of the AUSF procedures beside the messages. `told`: for a node and an exchange, the circumstances; `intents`: for an exchange, the operation that its client means; `sequels`: for an exchange, the earlier one from which it goes on.
From: none, a view of a course of events
Differs: FiveG.Nssf.NssfMemory, the memory of another service -/
structure AusfMemory where
  told : Std.TreeMap Nat (List (AusfCondition × Bool)) := ∅
  intents : Std.TreeMap Nat AusfOp := ∅
  sequels : Std.TreeMap Nat Nat := ∅
def AusfMemory.toldTo (m : AusfMemory) (node : String) (e : Nat) : List (AusfCondition × Bool) := (m.told.get? (textKey [node] e)).getD []
/-- What is said later of a circumstance replaces what was said before. -/
def AusfMemory.acted (m : AusfMemory) (node : String) : AusfAct → AusfMemory
  | .knows e l => { m with told := m.told.insert (textKey [node] e) (l ++ (m.toldTo node e).filter fun (c, _) => !l.any (·.1 == c)) }
  | .intends e o => { m with intents := m.intents.insert e o }
  | .goesOnFrom e before => { m with sequels := m.sequels.insert e before }
  | .chooses .. => m

/-- One thing that one node does: a step of `FiveG/Sbi/Node.lean`, or an act of the vocabulary of the AUSF, with what is remembered before it.
From: none, how a course of events is cut into pieces
Differs: FiveG.Nssf.NssfStep, the steps of another service -/
structure AusfStep where
  number : Nat
  config : SbiNode
  node : String
  memory : AusfMemory
  event : SbiStep ⊕ AusfAct

def AusfAct.of : Event → Option (Nat × String × AusfAct)
  | .inside n _ node words o => (AusfAct.ofWords words o).map (n, node, ·)
  | .packet _ => none

/-- The steps of the nodes that are judged, in order. -/
def ausfSteps (es : List Event) : List AusfStep :=
  (es.foldl (fun (done, s, m) e => match SbiEvent.of e with
    | some (n, t, node, ev) =>
      let see (s : SbiState) (ev : SbiEvent) : List AusfStep := match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inl ⟨n, t, node, c, s, ev⟩⟩ :: done else done | none => done
      match ev with
      | .act a => (done, s.acted t node a, m)
      | .message peer x => (see s ev, s.sent t node peer x, m)
      | .plain peer x => match s.number n node peer x with
        | some (e, s) => let x : SbiMessage := { exchange := e, message := x }; (see s (.message peer x), s.sent t node peer x, m)
        | none => (done, s, m)
    | none => match AusfAct.of e with
      | some (n, node, a) => (match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inr a⟩ :: done else done | none => done, s, m.acted node a)
      | none => (done, s, m)) (([] : List AusfStep), ({} : SbiState), ({} : AusfMemory))).1.reverse

/-! ## Decisions -/

/-- Whether these circumstances say that this one holds: `none` if they do not speak of it. -/
def ausfSays (l : List (AusfCondition × Bool)) (c : AusfCondition) : Option Bool := (l.find? (·.1 == c)).map (·.2)

/-- A node does something, or does not (`done`). `about`: the thing concerned, as the choice says.
From: 29.509 5, 29.509 6
Differs: FiveG.Nssf.NssfDecided, the decisions of another service -/
structure AusfDecided (choice : AusfChoice) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  about : String := ""
  told : List (AusfCondition × Bool) := []
  done : Bool
deriving DecidableEq
def AusfDecided.is {c : AusfChoice} (x : AusfDecided c) (k : AusfCondition) : Bool := ausfSays x.told k == some true
def AusfDecided.isNot {c : AusfChoice} (x : AusfDecided c) (k : AusfCondition) : Bool := ausfSays x.told k == some false
/-- The node is an AUSF. -/
def AusfDecided.byAusf {c : AusfChoice} (x : AusfDecided c) : Bool := x.kind == .nf && x.nfType == "AUSF"

/-- The decisions on this choice. What the node knows of the exchange that gives the occasion counts with what the decision itself says. -/
def ausfDecided (choice : AusfChoice) (es : List Event) : List (Nat × AusfDecided choice) := (ausfSteps es).filterMap fun s => match s.event with
  | .inr (.chooses e c about l b) => if c != choice then none else some (s.number, { kind := s.config.kind, nfType := s.config.nfType, about := about, told := l ++ s.memory.toldTo s.node e, done := b })
  | _ => none

/-! ## Messages -/

/-- A message of the AUSF services, looked at in one aspect. `sent`: the message, as for all services. `intent`: the operation that the client means, when it is said. `told`: what the sender knows of the circumstances. `follows`: the earlier exchange from which the request goes on.
From: 29.509 5, 29.509 6.1.3, 29.509 6.2.3, 29.509 6.3.3
Differs: FiveG.Nssf.NssfSent, the messages of another service -/
structure AusfSent (aspect : String) where
  sent : SbiSent
  intent : Option AusfOp := none
  told : List (AusfCondition × Bool) := []
  follows : Option NrfTurn := none
deriving DecidableEq

/-- The messages sent, looked at in this aspect. -/
def ausfMessages (aspect : String) (es : List Event) : List (Nat × AusfSent aspect) := (ausfSteps es).filterMap fun s => match s.event with
  | .inl x => match x.event with
    | .message _ m => x.message?.map fun y => (s.number, {
        sent := y, intent := s.memory.intents.get? m.exchange, told := s.memory.toldTo s.node m.exchange
        follows := ((s.memory.sequels.get? m.exchange).bind x.exchange?).map Nrf.nrfTurn })
    | _ => none
  | _ => none

namespace AusfSent
def is {a : String} (x : AusfSent a) (k : AusfCondition) : Bool := ausfSays x.told k == some true
def isNot {a : String} (x : AusfSent a) (k : AusfCondition) : Bool := ausfSays x.told k == some false
def isRequest {a : String} (x : AusfSent a) : Bool := x.sent.isRequest
def byAusf {a : String} (x : AusfSent a) : Bool := x.sent.sender.kind == .nf && x.sent.sender.nfType == "AUSF"
/-- The sender is a network function, neither an SCP nor a SEPP. -/
def byNf {a : String} (x : AusfSent a) : Bool := x.sent.sender.kind == .nf
def request {a : String} (x : AusfSent a) : Http.Request := x.sent.request
def status {a : String} (x : AusfSent a) : Nat := x.sent.status
/-- The JSON value in the body of the message. -/
def json {a : String} (x : AusfSent a) : Json := (Json.read x.sent.body).getD .null
/-- The JSON value in the body of the request, also of the request that is answered. -/
def askedJson {a : String} (x : AusfSent a) : Json := x.request.json
def known {a : String} (x : AusfSent a) (thing : String) : List String := x.sent.knows thing
def header {a : String} (x : AusfSent a) (name : String) : Option String := x.sent.header name
/-- The operation of the request, or of the request that is answered: what its client means, otherwise what the request itself shows. -/
def op {a : String} (x : AusfSent a) : Option AusfOp := match x.intent with | some o => some o | none => ausfOpOf x.request
def opIn {a : String} (x : AusfSent a) (l : List AusfOp) : Bool := match x.op with | some o => l.contains o | none => false
/-- It asks for one of these operations. -/
def asksFor {a : String} (x : AusfSent a) (l : List AusfOp) : Bool := x.isRequest && x.opIn l
/-- It answers one of these operations. -/
def answersTo {a : String} (x : AusfSent a) (l : List AusfOp) : Bool := !x.isRequest && x.opIn l
def succeeds {a : String} (x : AusfSent a) : Bool := 200 ≤ x.status && x.status < 300
/-- It is an answer of the AUSF with this status code to one of these operations. -/
def givesStatus {a : String} (x : AusfSent a) (l : List AusfOp) (status : Nat) : Bool := x.answersTo l && x.byAusf && x.status == status
end AusfSent

/-! ## Reading the data -/

/-- The value of a character in the base64 alphabet of RFC 4648, with `+` and `/`. -/
def base64Value (c : Char) : Nat :=
  if 'A' ≤ c && c ≤ 'Z' then c.toNat - 65 else if 'a' ≤ c && c ≤ 'z' then c.toNat - 71 else if c.isDigit then c.toNat + 4 else if c == '+' then 62 else 63
/-- The first six octets that a text in base64 writes: enough for the head of an EAP packet. -/
def headOctets (s : String) : List Nat := match s.toList with
  | a :: b :: c :: d :: e :: f :: g :: h :: _ =>
    let n := ((base64Value a * 64 + base64Value b) * 64 + base64Value c) * 64 + base64Value d; let m := ((base64Value e * 64 + base64Value f) * 64 + base64Value g) * 64 + base64Value h
    [n / 65536, n / 256 % 256, n % 256, m / 65536, m / 256 % 256, m % 256]
  | _ => []
/-- The head of the EAP packet in the attribute `eapPayload`, or in the value itself: code, identifier, two octets of length, type and subtype. -/
def eapHead (j : Json) : List Nat := match j with
  | .string s => headOctets s
  | _ => match textAt j "eapPayload" with | some s => headOctets s | none => []
/-- The EAP packet is one of EAP-AKA' with this code, 1 for a request and 2 for a response, and this subtype, 1 for the challenge and 12 for a notification. -/
def isAkaPrime (head : List Nat) (code subtype : Nat) : Bool := head.length == 6 && head[0]? == some code && head[4]? == some 50 && head[5]? == some subtype
/-- The EAP packet is a Success, code 3, or a Failure, code 4. -/
def endsEap (head : List Nat) : Bool := head[0]? == some 3 || head[0]? == some 4
/-- The value of `href` of the link with this name in `_links`. -/
def hrefOf (j : Json) (name : String) : Option String := ((j.values "_links").flatMap fun
  | .object l => l.filterMap fun (k, v) => if k == name then (match v with | .array (w :: _) => textAt w "href" | w => textAt w "href") else none
  | _ => []).head?
/-- The value is the boolean `b`. -/
def flagIs (v : Json) (b : Bool) : Bool := match v with | .bool c => c == b | _ => false
def isNull (j : Json) (name : String) : Bool := match j.values name with | [.null] => true | _ => false
/-- The path of a URI. -/
def pathOf (uri : String) : Option (List String) := (Http.Uri.read uri).map (·.path)
/-! ## Examples -/

def anAusf : SbiNode := { nfType := "AUSF", instanceId := "7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01", fqdn := "ausf1.example.com", network := "123-45" }
/-- A UDM as consumer of the AUSF. -/
def ausfUdm : SbiNode := { nfType := "UDM", instanceId := "7c1d2e3f-2222-4bc1-b9da-47c9c5d14b03", fqdn := "udm1.example.com", network := "123-45" }
def anNswof : SbiNode := { nfType := "NSWOF", instanceId := "7c1d2e3f-2222-4bc1-b9da-47c9c5d14b04", fqdn := "nswof1.example.com", network := "123-45" }
/-- The consumer of an operation in the examples: the UDM for Deregister and the protections, the AMF otherwise. -/
def consumerOf (o : AusfOp) : SbiNode := if [AusfOp.deregister, .protectSor, .protectUpu].contains o then ausfUdm else aConsumer

/-- The path of a request for this operation, with this text for the segment that the client fills in. -/
def ausfPath (o : AusfOp) (id : String) : List String := [o.row.api, o.row.version] ++ o.row.path.map fun s => if s == "*" then id else s
def ausfIdOf (o : AusfOp) : String := if [AusfOp.protectSor, .protectUpu].contains o then "imsi-123450000000001" else "ctx-7"
/-- A request for this operation. -/
def ausfRequest (o : AusfOp) (body : String := "") (headers : List (String × String) := []) (to : SbiNode := anAusf) : Http.Request :=
  { method := o.row.method, path := ausfPath o (ausfIdOf o), body := ascii body, headers := ("host", to.fqdn) :: (if body == "" then [] else [("content-type", "application/json")]) ++ headers }
/-- The message with which the consumer asks `to` for this operation. -/
def ausfAsk (o : AusfOp) (body : String := "") (facts : List SbiFact := []) (headers : List (String × String) := []) (sender : SbiNode := consumerOf o) (to : SbiNode := anAusf) : SbiSent :=
  { sender := sender, next := some to, request := ausfRequest o body headers to, asked := facts, facts := facts }
/-- The media type of an answer with this body: Problem Details for an error, the hypermedia format for a body with links, JSON otherwise. -/
def typeOfAnswer (status : Nat) (body : String) : String :=
  if 400 ≤ status then "application/problem+json" else if ((Json.read (ascii body)).getD .null).has "_links" then "application/3gppHal+json" else "application/json"
def ausfResponse (status : Nat) (body : String := "") (headers : List (String × String) := []) : Http.Response :=
  { status := status, headers := (if body == "" then [] else [("content-type", typeOfAnswer status body)]) ++ headers, body := ascii body }
/-- The message with which `sender` answers the client of this request. -/
def ausfAnswer (request : SbiSent) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (sender : SbiNode := anAusf) : SbiSent :=
  { sender := sender, next := some request.sender, request := request.request, asked := request.facts, response := some (ausfResponse status body headers), facts := facts }
/-- An earlier exchange: this request, and this answer of the AUSF. -/
def ausfTurn (o : AusfOp) (body : String) (status : Nat) (answer : String) (headers : List (String × String) := []) : NrfTurn :=
  ⟨ausfRequest o body, some (ausfResponse status answer headers)⟩

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, takes this decision. -/
def ausfCourseOf {c : AusfChoice} (i : Nat) (x : AusfDecided c) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }), say (n + 1) (n + 1) node (AusfAct.chooses 0 c x.about x.told x.done)]
/-- The course in which a node, the `i`th, sends this message. The nodes around it are not judged. -/
def ausfCourseOfMessage {a : String} (i : Nat) (x : AusfSent a) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 20 * i; let y := x.sent
  let turn (e : Nat) (t : NrfTurn) : List Event := asks e e "Peer" "Other" e t.request :: (match t.response with | some r => [answers (e + 1) (e + 1) "Other" "Peer" e r] | none => [])
  [say n n node (SbiAct.configured y.sender)] ++ (match y.next with | some c => [say (n + 1) (n + 1) next (SbiAct.configured { c with judged := false })] | none => []) ++
  (match x.follows with | some t => turn (n + 4) t ++ [say (n + 6) (n + 6) node (AusfAct.goesOnFrom n (n + 4))] | none => []) ++
  (match x.intent with | some o => [say (n + 7) (n + 7) node (AusfAct.intends n o)] | none => []) ++ (if x.told.isEmpty then [] else [say (n + 8) (n + 8) node (AusfAct.knows n x.told)]) ++
  match y.response with
  | none => [asks (n + 10) (n + 10) node next n y.request y.facts]
  | some r => [asks (n + 9) (n + 9) next node n y.request y.asked, answers (n + 10) (n + 10) node next n r y.facts]

end FiveG.Ausf
