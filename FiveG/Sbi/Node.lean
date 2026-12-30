import Std.Data.TreeMap
import FiveG.Sbi.Events
import FiveG.Sbi.Headers

/-! What is remembered of a course of events on the service based interfaces, and how the course is cut into steps. The watches need it to know the situation in which a node acts.
No rule demands that a node agrees with this file. -/
namespace FiveG.Sbi

/-! ## What is remembered -/

/-- A request between two nodes and its final response. `facts`: what its sender knew, with what the relayed request says of the same request. `first`: the exchange of the first request of the row that this one repeats, itself if it repeats none. `findings`: what a node found in it.
From: 29.500 5.2.6, 29.500 5.2.8 -/
structure SbiExchange where
  client : String
  server : String
  time : Nat
  request : Http.Request
  facts : List SbiFact
  relays : Option Nat
  first : Nat
  findings : List (String × SbiFinding) := []
  response : Option Http.Response := none
  responseFacts : List SbiFact := []
  /-- When the final response was sent, in microseconds. -/
  responseTime : Nat := 0
  /-- The status code of the last response, final or not. -/
  lastStatus : Nat := 0

/-- An HTTP/2 connection, as one node sees it.
From: 29.500 5.2.6 -/
structure SbiLink where
  peer : String
  exhausted : Bool := false
  lastPing : Option Nat := none
  /-- A GOAWAY frame with NO_ERROR was sent or received on it: it is being shut down gracefully. -/
  graceful : Bool := false

/-- Something that a node still has to do: open another connection to this peer, acknowledge a PING of this connection, send the request of this exchange again.
From: 29.500 5.2.6, 29.500 5.2.8 -/
inductive SbiDue where
  | connection (peer : String)
  | acknowledgement (connection : Nat)
  | retry (exchange : Nat)
deriving DecidableEq

/-- All the nodes and what passed between them. A key is the number of an exchange, or a number made of the texts and numbers that identify the thing.
From: none, a view of a course of events -/
structure SbiState where
  nodes : Std.TreeMap Nat SbiNode := ∅
  exchanges : Std.TreeMap Nat SbiExchange := ∅
  links : Std.TreeMap Nat SbiLink := ∅
  /-- For a node and a peer, how many connections have streams left. -/
  usable : Std.TreeMap Nat Nat := ∅
  /-- For a client and an idempotency key, the first exchange that had it. -/
  keys : Std.TreeMap Nat Nat := ∅
  /-- For the first exchange of a row, how many times its request was sent again. -/
  retries : Std.TreeMap Nat Nat := ∅
  /-- For a client, the targets that failed, each with the service that failed in it, or an empty text for the whole NF. The list stays when it becomes empty. -/
  failed : Std.TreeMap Nat (List (String × String)) := ∅
  groups : Std.TreeMap Nat Unit := ∅
  limits : Std.TreeMap Nat (Option Nat) := ∅
  due : Std.TreeMap Nat (List SbiDue) := ∅
  /-- For a client and a server, the exchanges without number of a real capture that wait for their response, the oldest first. -/
  waiting : Std.TreeMap Nat (List Nat) := ∅

/-- A number that identifies these texts and this number. -/
def textKey (texts : List String) (n : Nat := 0) : Nat := texts.foldl (fun k s => s.toList.foldl (fun k c => k * 2 ^ 21 + (c.toNat + 1)) (k * 2 ^ 21)) 1 * 2 ^ 64 + n

/-! ## Messages as they are judged -/

/-- What a request is about does not change when it is relayed. -/
def SbiFact.staysWhenRelayed : SbiFact → Bool
  | .communication _ | .callback .. | .eventNotification | .createsSubscription | .givesCallback _ | .forSubscription _ => true
  | _ => false

/-- The values that these facts give to a thing. -/
def truths (facts : List SbiFact) (thing : String) : List String := facts.filterMap fun | .known t v => if t == thing then some v else none | _ => none
def routeOf (facts : List SbiFact) : Option SbiRoute := facts.findSome? fun | .communication r => some r | _ => none
/-- It goes through an SCP. -/
def isIndirect (facts : List SbiFact) : Bool := routeOf facts == some .indirect || routeOf facts == some .delegated
def callbackOf (facts : List SbiFact) : Option (String × Nat) := facts.findSome? fun | .callback o v => some (o, v) | _ => none
def isCallback (facts : List SbiFact) : Bool := (callbackOf facts).isSome

/-- A message that a node sends. `sender`; `next`: the node that it goes to, when it is described. `request`, `asked`: the request, and what its sender knew. `response`: the response that is sent; `none` when it is the request that is sent. `facts`: what the sender of the message knew.
`carried`: the headers of the message that it carries on, when the node relays it. `found`: what the node found in the request that it answers or carries on.
From: none, it gathers what the events say of one message -/
structure SbiSent where
  sender : SbiNode
  next : Option SbiNode := none
  request : Http.Request
  asked : List SbiFact := []
  response : Option Http.Response := none
  facts : List SbiFact := []
  carried : Option (List (String × String)) := none
  found : List SbiFinding := []
deriving DecidableEq

namespace SbiSent
def isRequest (x : SbiSent) : Bool := x.response.isNone
def headers (x : SbiSent) : List (String × String) := match x.response with | some r => r.headers | none => x.request.headers
def body (x : SbiSent) : List UInt8 := match x.response with | some r => r.body | none => x.request.body
def status (x : SbiSent) : Nat := match x.response with | some r => r.status | none => 0
/-- The node does not carry on the message of another one. -/
def originates (x : SbiSent) : Bool := x.carried.isNone
def isError (x : SbiSent) : Bool := 400 ≤ x.status && x.status < 600
def knows (x : SbiSent) (thing : String) : List String := truths x.facts thing
def nextIs (x : SbiSent) (k : SbiNodeKind) : Bool := x.next.any (·.kind == k)
end SbiSent

/-- All the values of a header, in one text as RFC 9110 5.3 combines them. -/
def headerIn (headers : List (String × String)) (name : String) : Option String := match (headers.filter (·.1 == name)).map (·.2) with
  | [] => none
  | v :: r => some (r.foldl (fun a b => a ++ ", " ++ b) v)
def SbiSent.header (x : SbiSent) (name : String) : Option String := headerIn x.headers name
def SbiSent.hasHeader (x : SbiSent) (name : String) : Bool := x.headers.any (·.1 == name)
/-- The parameters of all the elements of a header. -/
def parametersIn (headers : List (String × String)) (name : String) : List Parameter := match headerIn headers name with | some v => (elementsOf v).flatten | none => []
def SbiSent.parameters (x : SbiSent) (name : String) : List Parameter := parametersIn x.headers name

/-- The cause of an error or a redirection, from its JSON body. -/
def causeOf (r : Http.Response) : Option String := match r.json.values "cause" with | [.string c] => some c | _ => none

/-! ## Steps -/

/-- What an event says: an act of a node, or a message that it sends to `peer`. `plain`: a message of a real capture, without exchange number.
From: none, a view of the events of a capture -/
inductive SbiEvent where
  | act (a : SbiAct)
  | message (peer : String) (m : SbiMessage)
  | plain (peer : String) (m : Http.Message)

def SbiEvent.of : Event → Option (Nat × Nat × String × SbiEvent)
  | .inside n t node words o => (SbiAct.ofWords words o).map (n, t, node, .act ·)
  | .packet p =>
    if p.proto == "sbi" then some (p.number, p.time, p.src, .message p.dst (FiveG.Gtpu.unpack p.data))
    else if p.proto == "http" then (Http.Message.read (p.plain.getD p.data)).map (p.number, p.time, p.src, .plain p.dst ·) else none

namespace SbiState

def node? (s : SbiState) (name : String) : Option SbiNode := s.nodes.get? (textKey [name])
def dueAt (s : SbiState) (node : String) : List SbiDue := (s.due.get? (textKey [node])).getD []
def owes (s : SbiState) (node : String) (d : SbiDue) : SbiState := { s with due := s.due.insert (textKey [node]) (s.dueAt node ++ [d]) }
def paid (s : SbiState) (node : String) (d : SbiDue) : SbiState := { s with due := s.due.insert (textKey [node]) ((s.dueAt node).erase d) }
def link? (s : SbiState) (node : String) (c : Nat) : Option SbiLink := s.links.get? (textKey [node] c)
def withLink (s : SbiState) (node : String) (c : Nat) (f : SbiLink → SbiLink) : SbiState := { s with links := s.links.modify (textKey [node] c) f }
def usableTo (s : SbiState) (node peer : String) : Nat := (s.usable.get? (textKey [node, peer])).getD 0
def countUsable (s : SbiState) (node peer : String) (f : Nat → Nat) : SbiState := { s with usable := s.usable.insert (textKey [node, peer]) (f (s.usableTo node peer)) }

def dropLink (s : SbiState) (node : String) (c : Nat) : SbiState := match s.link? node c with
  | some l => { (if l.exhausted then s else s.countUsable node l.peer (· - 1)) with links := s.links.erase (textKey [node] c) }
  | none => s

/-- The number that a message of a real capture receives, and the state after that. -/
def number (s : SbiState) (n : Nat) (sender peer : String) : Http.Message → Option (Nat × SbiState)
  | .request _ => let e := 2 ^ 63 + n; let k := textKey [sender, peer]; some (e, { s with waiting := s.waiting.insert k ((s.waiting.get? k).getD [] ++ [e]) })
  | .response r => let k := textKey [peer, sender]; match (s.waiting.get? k).getD [] with
    | e :: rest => some (e, if r.status < 200 then s else { s with waiting := s.waiting.insert k rest })
    | [] => none

def idempotencyKey (headers : List (String × String)) : Option String := (valuesOf (parametersIn headers "3gpp-sbi-request-info") "idempotency-key").head?

/-- Who a request is meant for: the NF instance if the client knows it, otherwise the authority of the URI. -/
def targetOf (r : Http.Request) (facts : List SbiFact) : String := (truths facts "target instance").headD r.uri.authority

/-- The service instance that a request is meant for, or the service if the client does not know its instance. -/
def serviceTargetOf (r : Http.Request) (facts : List SbiFact) : String := (truths facts "target service instance").headD (r.path.headD "")
def failuresFor (s : SbiState) (client : String) : Option (List (String × String)) := s.failed.get? (textKey [client])
def addFailure (s : SbiState) (client target service : String) : SbiState := { s with failed := s.failed.insert (textKey [client]) ((target, service) :: ((s.failuresFor client).getD []).filter (· != (target, service))) }
/-- The target failed for this client, or its service did, and is not available again. -/
def hasFailed (s : SbiState) (client : String) (r : Http.Request) (facts : List SbiFact) : Bool := ((s.failuresFor client).getD []).any fun (t, v) => t == targetOf r facts && (v == "" || v == serviceTargetOf r facts)

def sent (s : SbiState) (time : Nat) (sender peer : String) (m : SbiMessage) : SbiState := match m.message with
  | .request r =>
    let inherited := match m.relays.bind s.exchanges.get? with | some e => e.facts.filter (·.staysWhenRelayed) | none => []
    let again := m.facts.findSome? fun | .retryOf e => some e | _ => none
    let first := match again with | some e => ((s.exchanges.get? e).map (·.first)).getD e | none => m.exchange
    let s := match again with | some e => { s.paid sender (.retry e) with retries := s.retries.insert first ((s.retries.get? first).getD 0 + 1) } | none => s
    let s := match idempotencyKey r.headers with | some k => { s with keys := s.keys.insertIfNew (textKey [sender, k]) first } | none => s
    { s with exchanges := s.exchanges.insert m.exchange { client := sender, server := peer, time := time, request := r, facts := m.facts ++ inherited, relays := m.relays, first := first } }
  | .response r => if r.status < 200 then { s with exchanges := s.exchanges.modify m.exchange ({ · with lastStatus := r.status }) } else match s.exchanges.get? m.exchange with
    | none => s
    | some e =>
      let s := { s with exchanges := s.exchanges.insert m.exchange { e with response := some r, responseFacts := m.facts, responseTime := time, lastStatus := r.status } }
      if r.status != 500 then s else match causeOf r with
        | some "NF_FAILOVER" => s.addFailure e.client (targetOf e.request e.facts) ""
        | some "NF_SERVICE_FAILOVER" => s.addFailure e.client (targetOf e.request e.facts) (serviceTargetOf e.request e.facts)
        | _ => s

def acted (s : SbiState) (time : Nat) (node : String) : SbiAct → SbiState
  | .configured n => { s with nodes := s.nodes.insert (textKey [node]) n }
  | .settled => { s with due := s.due.erase (textKey [node]) }
  | .connects c peer _ => let s := (s.dropLink node c).paid node (.connection peer); { s.countUsable node peer (· + 1) with links := s.links.insert (textKey [node] c) { peer := peer } }
  | .streamsExhausted c => match s.link? node c with
    | some l => if l.exhausted then s else ((s.withLink node c fun l => { l with exhausted := true }).countUsable node l.peer (· - 1)).owes node (.connection l.peer)
    | none => s
  | .closes c _ => s.dropLink node c
  | .shutsDownGracefully c e => if e == 0 then s.withLink node c fun l => { l with graceful := true } else s
  | .receivesShutdown c => s.withLink node c fun l => { l with graceful := true }
  | .sendsPing c => s.withLink node c fun l => { l with lastPing := some time }
  | .receivesPing c => s.owes node (.acknowledgement c)
  | .acknowledgesPing c => s.paid node (.acknowledgement c)
  | .finds e f => { s with exchanges := s.exchanges.modify e fun x => { x with findings := x.findings ++ [(node, f)] } }
  | .notProcessed e => s.owes node (.retry e)
  | .availableAgain t => { s with failed := s.failed.modify (textKey [node]) (·.filter (·.1 != t)) }
  | .allocatesGroup g => { s with groups := s.groups.insert (textKey [g]) () }
  | .limitsRetries n => { s with limits := s.limits.insert (textKey [node]) n }
  | _ => s

end SbiState

/-- One thing that one node does. `config`: what the node is. `before`: what is remembered before it.
From: none, how a course of events is cut into pieces -/
structure SbiStep where
  number : Nat
  time : Nat
  node : String
  config : SbiNode
  before : SbiState
  event : SbiEvent

/-- The steps of the nodes that are judged, in order. -/
def sbiSteps (es : List Event) : List SbiStep :=
  (es.foldl (fun (done, s) e => match SbiEvent.of e with
    | none => (done, s)
    | some (n, t, node, ev) =>
      let see (s : SbiState) (ev : SbiEvent) : List SbiStep := match s.node? node with | some c => if c.judged then ⟨n, t, node, c, s, ev⟩ :: done else done | none => done
      match ev with
      | .act a => (see s ev, s.acted t node a)
      | .message peer m => (see s ev, s.sent t node peer m)
      | .plain peer m => match s.number n node peer m with
        | some (e, s) => let m : SbiMessage := { exchange := e, message := m }; (see s (.message peer m), s.sent t node peer m)
        | none => (done, s)) (([] : List SbiStep), ({} : SbiState))).1.reverse

/-- The situations that `f` finds in each step, with the number of the event. All watches of the service based interfaces are written with it. -/
def observe {α : Type} (f : SbiStep → List α) (es : List Event) : List (Nat × α) := (sbiSteps es).flatMap fun s => (f s).map (s.number, ·)

/-! ## Questions to a step -/

def SbiStep.act? (s : SbiStep) : Option SbiAct := match s.event with | .act a => some a | _ => none
def SbiStep.exchange? (s : SbiStep) (e : Nat) : Option SbiExchange := s.before.exchanges.get? e
/-- What this node found in an exchange. -/
def SbiStep.found (s : SbiStep) (e : Option Nat) : List SbiFinding := match e.bind s.exchange? with | some x => x.findings.filterMap fun (n, f) => if n == s.node then some f else none | none => []

/-- The message that the node sends in this step. An interim response is not one. -/
def SbiStep.message? (s : SbiStep) : Option SbiSent := match s.event with
  | .message peer m =>
    let from_ := m.relays.bind s.exchange?
    match m.message with
    | .request r =>
      let inherited := match from_ with | some e => e.facts.filter (·.staysWhenRelayed) | none => []
      some { sender := s.config, next := s.before.node? peer, request := r, asked := m.facts ++ inherited, facts := m.facts ++ inherited, carried := from_.map (·.request.headers), found := s.found m.relays }
    | .response r => if r.status < 200 then none else (s.exchange? m.exchange).map fun e =>
      { sender := s.config, next := s.before.node? peer, request := e.request, asked := e.facts, response := some r, facts := m.facts, carried := (from_.bind (·.response)).map (·.headers), found := s.found (some m.exchange) }
  | _ => none

/-- The situations that `f` finds in each message sent. -/
def inMessages {α : Type} (f : SbiSent → List α) : List Event → List (Nat × α) := observe fun s => match s.message? with | some x => f x | none => []
/-- The situations that `f` finds in each act, with the exchange that it names. -/
def inActs {α : Type} (f : SbiStep → SbiAct → List α) : List Event → List (Nat × α) := observe fun s => match s.act? with | some a => f s a | none => []

end FiveG.Sbi
