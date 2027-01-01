import FiveG.Nssf.Node
import FiveG.Eir.Events

/-! What is remembered of a course of events around a 5G-EIR, how the course is cut into situations, and how the rules read the messages of its service (29.511).
What HTTP itself needs is remembered as `FiveG/Sbi/Node.lean` says. No rule demands that a node agrees with this file. -/
namespace FiveG.Eir
open FiveG.Gtpu (say)
open FiveG.Sbi
open FiveG.Nrf (afterSegment isVersion textAt aConsumer)

/-! ## The request of the service -/

def eirApi : String := "n5g-eir-eic"
/-- The path of a request, behind the name of the API and its version, when it has the name of the API. -/
def eirPathAfterApi (path : List String) : Option (List String) := afterSegment eirApi path
/-- The request is the check of a PEI: a GET on `equipment-status` behind the name of the API and a version. -/
def isCheck (r : Http.Request) : Bool := r.method == "GET" && match eirPathAfterApi r.path with
  | some (v :: r) => isVersion v && (r == ["equipment-status"] || r == ["equipment-status", ""])
  | _ => false

/-! ## What is remembered -/

/-- What the nodes know of the checks of a PEI beside the messages: for a node and an exchange, the circumstances.
From: none, a view of a course of events
Differs: FiveG.Nssf.NssfMemory, the memory of another service -/
structure EirMemory where
  told : Std.TreeMap Nat (List (EirCondition × Bool)) := ∅
def EirMemory.toldTo (m : EirMemory) (node : String) (e : Nat) : List (EirCondition × Bool) := (m.told.get? (textKey [node] e)).getD []
/-- What is said later of a circumstance replaces what was said before. -/
def EirMemory.acted (m : EirMemory) (node : String) : EirAct → EirMemory
  | .knows e l => { m with told := m.told.insert (textKey [node] e) (l ++ (m.toldTo node e).filter fun (c, _) => !l.any (·.1 == c)) }
  | .chooses .. => m

/-- One thing that one node does: a step of `FiveG/Sbi/Node.lean`, or an act of the vocabulary of the 5G-EIR, with what is remembered before it.
From: none, how a course of events is cut into pieces
Differs: FiveG.Nssf.NssfStep, the steps of another service -/
structure EirStep where
  number : Nat
  config : SbiNode
  node : String
  memory : EirMemory
  event : SbiStep ⊕ EirAct

def EirAct.of : Event → Option (Nat × String × EirAct)
  | .inside n _ node words o => (EirAct.ofWords words o).map (n, node, ·)
  | .packet _ => none

/-- The steps of the nodes that are judged, in order. -/
def eirSteps (es : List Event) : List EirStep :=
  (es.foldl (fun (done, s, m) e => match SbiEvent.of e with
    | some (n, t, node, ev) =>
      let see (s : SbiState) (ev : SbiEvent) : List EirStep := match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inl ⟨n, t, node, c, s, ev⟩⟩ :: done else done | none => done
      match ev with
      | .act a => (done, s.acted t node a, m)
      | .message peer x => (see s ev, s.sent t node peer x, m)
      | .plain peer x => match s.number n node peer x with
        | some (e, s) => let x : SbiMessage := { exchange := e, message := x }; (see s (.message peer x), s.sent t node peer x, m)
        | none => (done, s, m)
    | none => match EirAct.of e with
      | some (n, node, a) => (match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inr a⟩ :: done else done | none => done, s, m.acted node a)
      | none => (done, s, m)) (([] : List EirStep), ({} : SbiState), ({} : EirMemory))).1.reverse

/-! ## Decisions -/

def eirSays (l : List (EirCondition × Bool)) (c : EirCondition) : Option Bool := (l.find? (·.1 == c)).map (·.2)

/-- A node does something, or does not (`done`). `about`: the thing concerned, as the choice says.
From: 29.511 5, 29.511 6
Differs: FiveG.Nssf.NssfDecided, the decisions of another service -/
structure EirDecided (choice : EirChoice) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  about : String := ""
  told : List (EirCondition × Bool) := []
  done : Bool
deriving DecidableEq
def EirDecided.is {c : EirChoice} (x : EirDecided c) (k : EirCondition) : Bool := eirSays x.told k == some true
def EirDecided.isNot {c : EirChoice} (x : EirDecided c) (k : EirCondition) : Bool := eirSays x.told k == some false
/-- The node is a 5G-EIR. -/
def EirDecided.byEir {c : EirChoice} (x : EirDecided c) : Bool := x.kind == .nf && x.nfType == "5G_EIR"

/-- The decisions on this choice. What the node knows of the exchange that gives the occasion counts with what the decision itself says. -/
def eirDecided (choice : EirChoice) (es : List Event) : List (Nat × EirDecided choice) := (eirSteps es).filterMap fun s => match s.event with
  | .inr (.chooses e c about l b) => if c != choice then none else some (s.number, { kind := s.config.kind, nfType := s.config.nfType, about := about, told := l ++ s.memory.toldTo s.node e, done := b })
  | _ => none

/-! ## Messages -/

/-- A message of the service of the 5G-EIR, looked at in one aspect. `sent`: the message, as for all services. `told`: what the sender knows of the circumstances.
From: 29.511 5.2.2.2, 29.511 6.1.3
Differs: FiveG.Nssf.NssfSent, the messages of another service -/
structure EirSent (aspect : String) where
  sent : SbiSent
  told : List (EirCondition × Bool) := []
deriving DecidableEq

/-- The messages sent, looked at in this aspect. -/
def eirMessages (aspect : String) (es : List Event) : List (Nat × EirSent aspect) := (eirSteps es).filterMap fun s => match s.event with
  | .inl x => match x.event with
    | .message _ m => x.message?.map fun y => (s.number, { sent := y, told := s.memory.toldTo s.node m.exchange })
    | _ => none
  | _ => none

namespace EirSent
def is {a : String} (x : EirSent a) (k : EirCondition) : Bool := eirSays x.told k == some true
def isNot {a : String} (x : EirSent a) (k : EirCondition) : Bool := eirSays x.told k == some false
def isRequest {a : String} (x : EirSent a) : Bool := x.sent.isRequest
def byEir {a : String} (x : EirSent a) : Bool := x.sent.sender.kind == .nf && x.sent.sender.nfType == "5G_EIR"
def byNf {a : String} (x : EirSent a) : Bool := x.sent.sender.kind == .nf
def request {a : String} (x : EirSent a) : Http.Request := x.sent.request
def status {a : String} (x : EirSent a) : Nat := x.sent.status
def json {a : String} (x : EirSent a) : Json := (Json.read x.sent.body).getD .null
def known {a : String} (x : EirSent a) (thing : String) : List String := x.sent.knows thing
def header {a : String} (x : EirSent a) (name : String) : Option String := x.sent.header name
/-- The parameters of the query of the request, also of the request that is answered. -/
def query {a : String} (x : EirSent a) : List (String × String) := Nssf.queryOf x.request
/-- The values of a parameter of the query. -/
def parameter {a : String} (x : EirSent a) (name : String) : List String := x.query.filterMap fun (n, v) => if n == name then some v else none
/-- The message is of the API of the 5G-EIR: its request has the name of the API in its path. -/
def ofApi {a : String} (x : EirSent a) : Bool := (eirPathAfterApi x.request.path).isSome
/-- It is the check of a PEI, or an answer to it. -/
def isOfCheck {a : String} (x : EirSent a) : Bool := isCheck x.request
def asksCheck {a : String} (x : EirSent a) : Bool := x.isRequest && x.isOfCheck
/-- It is an answer of the 5G-EIR to the check of a PEI. -/
def answersCheck {a : String} (x : EirSent a) : Bool := !x.isRequest && x.isOfCheck && x.byEir
end EirSent

/-! ## Examples -/

def anEir : SbiNode := { nfType := "5G_EIR", instanceId := "7c1d2e3f-3333-4bc1-b9da-47c9c5d14b01", fqdn := "eir1.example.com", network := "123-45" }
def samplePei : String := "imei-490154203237518"
/-- The check of a PEI with these parameters of the query, as they are written. -/
def eirRequest (query : String := "pei=" ++ samplePei) (headers : List (String × String) := []) (to : SbiNode := anEir) : Http.Request :=
  { method := "GET", path := [eirApi, "v1", "equipment-status"], query := some query, headers := ("host", to.fqdn) :: headers }
def eirAsk (query : String := "pei=" ++ samplePei) (facts : List SbiFact := []) (headers : List (String × String) := []) (sender : SbiNode := aConsumer) (to : SbiNode := anEir) : SbiSent :=
  { sender := sender, next := some to, request := eirRequest query headers to, asked := facts, facts := facts }
def eirResponse (status : Nat) (body : String := "") (headers : List (String × String) := []) : Http.Response :=
  { status := status, headers := (if body == "" then [] else [("content-type", if 400 ≤ status then "application/problem+json" else "application/json")]) ++ headers, body := ascii body }
/-- The message with which `sender` answers the client of this request. -/
def eirAnswer (request : SbiSent) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (sender : SbiNode := anEir) : SbiSent :=
  { sender := sender, next := some request.sender, request := request.request, asked := request.facts, response := some (eirResponse status body headers), facts := facts }

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, takes this decision. -/
def eirCourseOf {c : EirChoice} (i : Nat) (x : EirDecided c) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }), say (n + 1) (n + 1) node (EirAct.chooses 0 c x.about x.told x.done)]
/-- The course in which a node, the `i`th, sends this message. The nodes around it are not judged. -/
def eirCourseOfMessage {a : String} (i : Nat) (x : EirSent a) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 20 * i; let y := x.sent
  [say n n node (SbiAct.configured y.sender)] ++ (match y.next with | some c => [say (n + 1) (n + 1) next (SbiAct.configured { c with judged := false })] | none => []) ++
  (if x.told.isEmpty then [] else [say (n + 8) (n + 8) node (EirAct.knows n x.told)]) ++
  match y.response with
  | none => [asks (n + 10) (n + 10) node next n y.request y.facts]
  | some r => [asks (n + 9) (n + 9) next node n y.request y.asked, answers (n + 10) (n + 10) node next n r y.facts]

end FiveG.Eir
