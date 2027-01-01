import FiveG.Nrf.Node
import FiveG.CommonData.Node
import FiveG.SmPolicy.Conditions
import FiveG.SmPolicy.Events

/-! What is remembered of a course of events around a PCF, how the course is cut into situations, and how the rules read the messages and the values of the session management policy control service (29.512).
What HTTP itself needs is remembered as `FiveG/Sbi/Node.lean` says. No rule demands that a node agrees with this file. -/
namespace FiveG.SmPolicy
open FiveG.Gtpu (say)
open FiveG.Sbi
open FiveG.Nrf (NrfTurn afterSegment fitsPath isVersion)
open FiveG.CommonData

/-! ## The requests of the service -/

/-- How an operation is asked for: its method, and the path of its resource behind the name and the version of the API, where `"*"` is the identity of the policy. A notification goes to the URI that the SMF gave, with one more segment behind it: `tail`.
From: 29.512 5.1, 29.512 5.3.1, 29.512 5.5.1 -/
structure PolicyRow where
  op : PolicyOp
  method : String
  path : List String := []
  tail : String := ""
def policyApi : String := "npcf-smpolicycontrol"
def policyRows : List PolicyRow := [
  ⟨.create, "POST", ["sm-policies"], ""⟩, ⟨.read, "GET", ["sm-policies", "*"], ""⟩, ⟨.update, "POST", ["sm-policies", "*", "update"], ""⟩, ⟨.delete, "POST", ["sm-policies", "*", "delete"], ""⟩,
  ⟨.notifyUpdate, "POST", [], "update"⟩, ⟨.notifyTermination, "POST", [], "terminate"⟩]
def PolicyOp.row (o : PolicyOp) : PolicyRow := (policyRows.find? (·.op == o)).getD ⟨o, "", [], ""⟩
def PolicyOp.isNotification (o : PolicyOp) : Bool := o.row.tail != ""
/-- The path is the one of this row, behind the API name and any version. -/
def PolicyRow.hasPath (w : PolicyRow) (path : List String) : Bool := match afterSegment policyApi path with
  | some (v :: r) => isVersion v && fitsPath w.path r
  | _ => false
/-- The operation that a request shows: by its method and its path, or, for a callback of this service, by the last segment of its path. -/
def policyOpOf (r : Http.Request) (facts : List SbiFact) : Option PolicyOp := match callbackOf facts with
  | some (c, _) => if c == "Npcf_SMPolicyControl_UpdateNotify" then (policyRows.find? fun w => w.tail != "" && r.path.getLast? == some w.tail).map (·.op) else none
  | none => (policyRows.find? fun w => w.tail == "" && w.method == r.method && w.hasPath r.path).map (·.op)

/-- The type of the body of a message: `status` is 0 for the request.
From: 29.512 5.3.2.3.1, 29.512 5.3.3.3.1, 29.512 5.3.3.4.2.2, 29.512 5.3.3.4.3.2, 29.512 5.5.2.2, 29.512 5.5.3.2 -/
structure PolicyBody where
  op : PolicyOp
  status : Nat
  forms : List CommonForm
def policyBodies : List PolicyBody := [
  ⟨.create, 0, [one "SmPolicyContextData"]⟩, ⟨.create, 201, [one "SmPolicyDecision"]⟩, ⟨.read, 200, [one "SmPolicyControl"]⟩, ⟨.update, 0, [one "SmPolicyUpdateContextData"]⟩, ⟨.update, 200, [one "SmPolicyDecision"]⟩,
  ⟨.delete, 0, [one "SmPolicyDeleteData"]⟩, ⟨.notifyUpdate, 0, [one "SmPolicyNotification"]⟩, ⟨.notifyUpdate, 200, [one "UeCampingRep", many "PartialSuccessReport", many "PolicyDecisionFailureCode"]⟩,
  ⟨.notifyUpdate, 400, [one "ErrorReport"]⟩, ⟨.notifyTermination, 0, [one "TerminationNotification"]⟩]
def formsOfBody (o : PolicyOp) (status : Nat) : List CommonForm := ((policyBodies.find? fun b => b.op == o && b.status == status).map (·.forms)).getD []

/-! ## Circumstances -/

/-- Where a value stands: what each message of the service says of itself. -/
def placeTold (o : PolicyOp) (isRequest : Bool) : List (String × Bool) := [(inCreation, o == .create && isRequest), (inCreationAnswer, o == .create && !isRequest), (inUpdate, o == .update && isRequest),
  (inUpdateAnswer, o == .update && !isRequest), (inDeletion, o == .delete && isRequest), (inReading, o == .read && !isRequest), (inNotice, o == .notifyUpdate && isRequest)]

/-! ## What is remembered -/

/-- What the nodes know of the policy associations beside the messages. `told`: for a node and an exchange, the circumstances; `said`: the values announced for the next message, each with its place, its type, its circumstances and what is known of it; `intents`: for an exchange, the operation that its client means; `sequels`: for an exchange, the one that created the policy association.
From: none, a view of a course of events -/
structure PolicyMemory where
  told : Std.TreeMap Nat (List (String × Bool)) := ∅
  said : Std.TreeMap Nat (List (String × String × List (String × Bool) × List (String × String))) := ∅
  intents : Std.TreeMap Nat PolicyOp := ∅
  sequels : Std.TreeMap Nat Nat := ∅
def PolicyMemory.toldTo (m : PolicyMemory) (node : String) (e : Nat) : List (String × Bool) := (m.told.get? (textKey [node] e)).getD []
def PolicyMemory.saidBy (m : PolicyMemory) (node : String) (e : Nat) : List (String × String × List (String × Bool) × List (String × String)) := (m.said.get? (textKey [node] e)).getD []
/-- What is said later of a circumstance replaces what was said before. -/
def PolicyMemory.acted (m : PolicyMemory) (node : String) : PolicyAct → PolicyMemory
  | .knows e l => { m with told := m.told.insert (textKey [node] e) (l ++ (m.toldTo node e).filter fun (c, _) => !l.any (·.1 == c)) }
  | .intends e o => { m with intents := m.intents.insert e o }
  | .goesOnFrom e before => { m with sequels := m.sequels.insert e before }
  | .does .. => m

/-- One thing that one node does: a step of `FiveG/Sbi/Node.lean`, or an act of the vocabulary of policies, with what is remembered before it.
From: none, how a course of events is cut into pieces -/
structure PolicyStep where
  number : Nat
  config : SbiNode
  node : String
  memory : PolicyMemory
  event : SbiStep ⊕ PolicyAct

def PolicyAct.of : Event → Option (Nat × String × PolicyAct)
  | .inside n _ node words o => (PolicyAct.ofWords words o).map (n, node, ·)
  | .packet _ => none
/-- An announced value, and the exchange. -/
def announcedIn : Event → Option (String × Nat × String × String × List (String × Bool) × List (String × String))
  | .inside _ _ node words o => match CommonAct.ofWords words o with | some (.carriesValue x p t c k) => some (node, x, p, t, c, k) | _ => none
  | .packet _ => none

/-- The steps of the nodes that are judged, in order. -/
def policySteps (es : List Event) : List PolicyStep :=
  (es.foldl (fun (done, s, m) e => match SbiEvent.of e with
    | some (n, t, node, ev) =>
      let see (s : SbiState) (ev : SbiEvent) : List PolicyStep := match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inl ⟨n, t, node, c, s, ev⟩⟩ :: done else done | none => done
      let after (x : Nat) : PolicyMemory := { m with said := m.said.erase (textKey [node] x) }
      match ev with
      | .act a => (done, s.acted t node a, m)
      | .message peer x => (see s ev, s.sent t node peer x, after x.exchange)
      | .plain peer x => match s.number n node peer x with
        | some (e, s) => let x : SbiMessage := { exchange := e, message := x }; (see s (.message peer x), s.sent t node peer x, after e)
        | none => (done, s, m)
    | none => match PolicyAct.of e with
      | some (n, node, a) => (match s.node? node with | some c => if c.judged then ⟨n, c, node, m, .inr a⟩ :: done else done | none => done, s, m.acted node a)
      | none => match announcedIn e with
        | some (node, x, p, t, c, k) => (done, s, { m with said := m.said.insert (textKey [node] x) (m.saidBy node x ++ [(p, t, c, k)]) })
        | none => (done, s, m)) (([] : List PolicyStep), ({} : SbiState), ({} : PolicyMemory))).1.reverse

/-! ## Deeds -/

/-- A node does something, or does not (`done`). `about`: the thing concerned; `told`: the circumstances, and whether each holds; `known`: what it uses or what comes out.
From: 29.512 4.1, 29.512 5 -/
structure PolicyDeed (aspect : String) where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  deed : String
  about : String := ""
  told : List (String × Bool) := []
  known : List (String × String) := []
  done : Bool
deriving DecidableEq
namespace PolicyDeed
def holds {a : String} (x : PolicyDeed a) (case : List String) : Bool := allHold x.told case
def knows {a : String} (x : PolicyDeed a) (name : String) : List String := givenFor x.known name
def isNf {a : String} (x : PolicyDeed a) (types : List String) : Bool := x.kind == .nf && types.contains x.nfType
/-- The table has the deed, for circumstances that hold. -/
def isDue {a : String} (x : PolicyDeed a) (l : List CommonDuty) : Bool := l.any fun d => d.deed == x.deed && d.cases.any x.holds
end PolicyDeed
/-- The deeds of the nodes that are judged. What the node knows of the exchange that gives the occasion counts with what the deed itself says. -/
def policyDeeds (aspect : String) (es : List Event) : List (Nat × PolicyDeed aspect) := (policySteps es).filterMap fun s => match s.event with
  | .inr (.does e d about l k b) => some (s.number, { kind := s.config.kind, nfType := s.config.nfType, deed := d, about := about, told := l ++ s.memory.toldTo s.node e, known := k, done := b })
  | _ => none

/-! ## Messages -/

/-- A message of the session policy service, looked at in one aspect. `sent`: the message, as for all services. `intent`: the operation that the client means, when it is said. `told`: what the sender knows of the circumstances. `follows`: the exchange that created the policy association concerned.
From: 29.512 5.3, 29.512 5.5 -/
structure PolicySent (aspect : String) where
  sent : SbiSent
  intent : Option PolicyOp := none
  told : List (String × Bool) := []
  follows : Option NrfTurn := none
deriving DecidableEq

/-- The messages sent, looked at in this aspect. -/
def policyMessages (aspect : String) (es : List Event) : List (Nat × PolicySent aspect) := (policySteps es).filterMap fun s => match s.event with
  | .inl x => match x.event with
    | .message _ m => x.message?.map fun y => (s.number, {
        sent := y, intent := s.memory.intents.get? m.exchange, told := s.memory.toldTo s.node m.exchange, follows := ((s.memory.sequels.get? m.exchange).bind x.exchange?).map Nrf.nrfTurn })
    | _ => none
  | _ => none

namespace PolicySent
def is {a : String} (x : PolicySent a) (c : String) : Bool := x.told.contains (c, true)
def isNot {a : String} (x : PolicySent a) (c : String) : Bool := x.told.contains (c, false)
def isRequest {a : String} (x : PolicySent a) : Bool := x.sent.isRequest
/-- The sender is a network function, neither an SCP nor a SEPP. -/
def byNf {a : String} (x : PolicySent a) : Bool := x.sent.sender.kind == .nf
def byPcf {a : String} (x : PolicySent a) : Bool := x.byNf && x.sent.sender.nfType == "PCF"
def request {a : String} (x : PolicySent a) : Http.Request := x.sent.request
def status {a : String} (x : PolicySent a) : Nat := x.sent.status
/-- The JSON value in the body of the message. -/
def json {a : String} (x : PolicySent a) : Json := (Json.read x.sent.body).getD .null
/-- The JSON value in the body of the request, also of the request that is answered. -/
def askedJson {a : String} (x : PolicySent a) : Json := x.request.json
def known {a : String} (x : PolicySent a) (thing : String) : List String := x.sent.knows thing
def header {a : String} (x : PolicySent a) (name : String) : Option String := x.sent.header name
/-- The operation of the request, or of the request that is answered: what its client means, otherwise what the request itself shows. -/
def op {a : String} (x : PolicySent a) : Option PolicyOp := match x.intent with | some o => some o | none => policyOpOf x.request x.sent.asked
def opIn {a : String} (x : PolicySent a) (l : List PolicyOp) : Bool := match x.op with | some o => l.contains o | none => false
/-- It asks for one of these operations. -/
def asksFor {a : String} (x : PolicySent a) (l : List PolicyOp) : Bool := x.isRequest && x.opIn l
/-- It answers one of these operations. -/
def answersTo {a : String} (x : PolicySent a) (l : List PolicyOp) : Bool := !x.isRequest && x.opIn l
def succeeds {a : String} (x : PolicySent a) : Bool := 200 ≤ x.status && x.status < 300
/-- It is a successful answer to one of these operations. -/
def grants {a : String} (x : PolicySent a) (l : List PolicyOp) : Bool := x.answersTo l && x.succeeds
end PolicySent

/-! ## Values in messages -/

/-- A message, as `FiveG/CommonData/Node.lean` takes values out of it. -/
def messageOf (x : SbiSent) : Http.Message := match x.response with | some r => .response r | none => .request x.request
/-- The first of these forms that the value has, otherwise the first one. -/
def formAmong (b : TypeBook) (l : List CommonForm) (j : Json) : Option CommonForm := match l.find? fun f => b.fitsIn 24 f j with | some f => some f | none => l.head?

/-- The values of the types of the book in a message: those in the body of a message of this service, whose type the operation tells, and those that the sender announced. The circumstances of the exchange hold for each of them, and those of an announced value for it alone. -/
def valuesOfMessage (b : TypeBook) (aspect : String) (m : PolicyMemory) (node : String) (e : Nat) (y : SbiSent) : List (CommonValue aspect) :=
  let told := m.toldTo node e
  let op := match m.intents.get? e with | some o => some o | none => policyOpOf y.request y.asked
  let inBody := match op with
    | none => []
    | some o => match formsOfBody o y.status, Json.read y.body with
      | [], _ | _, none => []
      | l, some j => match formAmong b l j with
        | some f => (b.valuesIn 24 f j).map fun (t, v) => { type := t, value := v, told := placeTold o y.isRequest ++ told }
        | none => []
  inBody ++ (m.saidBy node e).flatMap fun (place, t0, c, k) => (valuesAt (messageOf y) place t0).flatMap fun j => (b.valuesIn 24 (.ofType t0) j).zipIdx.map fun ((t, v), i) =>
    let itself := i == 0 || (i == 1 && (b.nullableOf t0).isSome)
    { type := t, value := v, told := (if itself then c else []) ++ told, known := if itself then k else [] }
/-- The values of the types of the book in the messages of the nodes that are judged. -/
def valuesInMessages (b : TypeBook) (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := (policySteps es).flatMap fun s => match s.event with
  | .inl x => match x.event with
    | .message _ m => match x.message? with | some y => (valuesOfMessage b aspect s.memory s.node m.exchange y).map (s.number, ·) | none => []
    | _ => []
  | _ => []

/-! ## Questions to a value and to the rows of a list of types

They are those of `FiveG/CommonData/Node.lean`, over the rows of the list that the rule gives. -/

/-- The case is there for this value: what the value shows, and what its sender told. -/
def holdsIn {a : String} (x : CommonValue a) (case : List String) : Bool := caseHolds x.value x.told case
/-- The attributes that the circumstances call for. -/
def neededIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (rowsIn l x.type).filter fun r => r.needed.any (holdsIn x)
/-- The row is shut out: one of its `barred` conditions is so, or no case of `offered` is there. -/
def isBarred {a : String} (x : CommonValue a) (r : CommonAttribute) : Bool := (r.barred.any fun (c, b) => isSo x.value x.told c == some b) || (!r.offered.isEmpty && r.offered.all (caseFails x.value x.told))
def barredIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (rowsIn l x.type).filter (isBarred x)
/-- The attributes with a case of their own, in this case. -/
def offeredIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (rowsIn l x.type).filter fun r => r.offered.any (holdsIn x) && !r.needed.any (holdsIn x)
/-- The attributes that are there or not as the sender likes. -/
def freeIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (rowsIn l x.type).filter fun r => r.optional && r.offered.isEmpty && !r.needed.any (holdsIn x) && !isBarred x r
/-- The attributes that are there and of which the sender knows what they have to give. -/
def knownIn {a : String} (l : List CommonType) (x : CommonValue a) : List CommonAttribute := (rowsIn l x.type).filter fun r => x.value.has r.name && !(x.knows r.says).isEmpty
def givesAttribute {a : String} (x : CommonValue a) (name : String) : Bool := (givenOnly x.value).has name

/-! ## Bonds and meanings -/

/-- The bonds of its type whose case is there. -/
def bondsFor {a : String} (l : List PolicyBond) (x : CommonValue a) : List PolicyBond := l.filter fun b => b.type == x.type && holdsIn x b.case
/-- The bond holds. What is null does not count as given, except for an object that has to have at least one of its attributes. -/
def bondHolds {a : String} (x : CommonValue a) (b : PolicyBond) : Bool := match b.bond with | .someOf l => hasOneOf x.value l | k => k.holds (givenOnly x.value)
/-- The rows of this table for the meanings that the sender wants to give. -/
def meantIn {a : String} (l : List PolicyMeaning) (x : CommonValue a) : List PolicyMeaning := l.filter fun m => m.type == x.type && (x.knows (meaningOf m.field)).contains m.says
/-- For each meaning that the sender wants to give, the value is one that has it. -/
def saysWhatIsWanted {a : String} (l : List PolicyMeaning) (x : CommonValue a) : Bool := (meantIn l x).all fun m => l.any fun n =>
  n.type == m.type && n.field == m.field && n.says == m.says && n.written == x.text n.field && !(n.first && n.written == "" && x.told.contains (suppliedBefore n.field, true))
/-- The rows of this table for the value that was received. An absent attribute that was supplied before has none. -/
def meaningsRead {a : String} (l : List PolicyMeaning) (x : CommonConclusion a) : List PolicyMeaning := l.filter fun m =>
  m.type == x.type && m.field == x.field && m.written == textIn x.value m.field && (!m.first || m.written != "" || x.beside.contains (suppliedBefore m.field, "false"))

/-! ## Examples -/

def aPcf : SbiNode := { nfType := "PCF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14b01", fqdn := "pcf1.example.com", network := "123-45" }
def anSmf : SbiNode := { nfType := "SMF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02", fqdn := "smf1.example.com", network := "123-45" }
/-- The path of a request for this operation, on the policy `p7`. A notification goes to `/notify/7` of the SMF, with its own segment behind. -/
def policyPath (o : PolicyOp) : List String := if o.isNotification then ["notify", "7", o.row.tail] else [policyApi, "v1"] ++ o.row.path.map fun s => if s == "*" then "p7" else s
def policyRequest (o : PolicyOp) (body : String := "") (headers : List (String × String) := []) (to : SbiNode := if o.isNotification then anSmf else aPcf) : Http.Request :=
  { method := o.row.method, path := policyPath o, query := none, body := ascii body, headers := ("host", to.fqdn) :: (if body == "" then [] else [("content-type", "application/json")]) ++ headers }
/-- The facts that a notification has beside those given. -/
def policyFacts (o : PolicyOp) (facts : List SbiFact) : List SbiFact := if o.isNotification then .callback "Npcf_SMPolicyControl_UpdateNotify" 1 :: facts else facts
/-- The message that asks for this operation: of the SMF to the PCF, or of the PCF to the SMF for a notification. -/
def policyAsk (o : PolicyOp) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) : SbiSent :=
  { sender := if o.isNotification then aPcf else anSmf, next := some (if o.isNotification then anSmf else aPcf), request := policyRequest o body headers, asked := policyFacts o facts, facts := policyFacts o facts }
/-- The message that answers the request for this operation. -/
def policyAnswer (o : PolicyOp) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (asked : String := "") : SbiSent :=
  { sender := if o.isNotification then anSmf else aPcf, next := some (if o.isNotification then aPcf else anSmf), request := policyRequest o asked, asked := policyFacts o [], response := some (Nrf.nrfResponse status body headers), facts := facts }
/-- The exchange that created the policy `p7`. -/
def policyCreation (body : String := "{}") (answer : String := "{}") : NrfTurn :=
  ⟨policyRequest .create body, some (Nrf.nrfResponse 201 answer [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")])⟩

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, does this. -/
def courseOfPolicyDeed {a : String} (i : Nat) (x : PolicyDeed a) : List Event :=
  let node := "Node " ++ toString i; let n := 20 * i
  [say n n node (SbiAct.configured { kind := x.kind, nfType := x.nfType }), say (n + 1) (n + 1) node (PolicyAct.does 0 x.deed x.about x.told x.known x.done)]
/-- The course in which a node, the `i`th, sends this message. The nodes around it are not judged. -/
def courseOfPolicyMessage {a : String} (i : Nat) (x : PolicySent a) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 20 * i; let y := x.sent
  let turn (e : Nat) (t : NrfTurn) : List Event := asks e e "Peer" "Other" e t.request :: (match t.response with | some r => [answers (e + 1) (e + 1) "Other" "Peer" e r] | none => [])
  [say n n node (SbiAct.configured y.sender)] ++ (match y.next with | some c => [say (n + 1) (n + 1) next (SbiAct.configured { c with judged := false })] | none => []) ++
  (match x.follows with | some t => turn (n + 4) t ++ [say (n + 6) (n + 6) node (PolicyAct.goesOnFrom n (n + 4))] | none => []) ++
  (match x.intent with | some o => [say (n + 7) (n + 7) node (PolicyAct.intends n o)] | none => []) ++ (if x.told.isEmpty then [] else [say (n + 8) (n + 8) node (PolicyAct.knows n x.told)]) ++
  match y.response with
  | none => [asks (n + 10) (n + 10) node next n y.request y.facts]
  | some r => [asks (n + 9) (n + 9) next node n y.request y.asked, answers (n + 10) (n + 10) node next n r y.facts]
/-- The course in which a node, the `i`th, sends this value in the body of a request, as `courseOfValue` of the common types, and the one in which it takes this from a value: with numbers that leave room. -/
def courseOfPolicyValue {a : String} (i : Nat) (x : CommonValue a) : List Event := courseOfValue (2 * i) x
def courseOfPolicyConclusion {a : String} (i : Nat) (x : CommonConclusion a) : List Event := courseOfConclusion (2 * i) x

end FiveG.SmPolicy
