import Std.Data.TreeMap
import FiveG.Gtpu.Message

/-! What a node remembers after a course of events, and how the course is cut into steps. The watches need it to know the situation in which the node acts.
No rule demands that a node agrees with this file. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets)

/-- What a node still has to send. `forwarded`: a T-PDU that an old SGSN had kept.
From: none, it gathers what 29.281 5.2.1, 7.2.2, 7.3.1, 7.3.2, 11 and 13.4 ask to send -/
inductive DueKind where
  | echoResponse
  | errorIndication
  | supportedHeaders
  | endMarker
  | retransmission
  | forwarded
deriving DecidableEq

/-- Something that a node still has to send. `trigger`: the datagram that asks for it. `tunnel`: the one on which it has to go. `tpdu`: what it has to carry. `required`: otherwise the node may send it, and nobody misses it.
From: none, it gathers what 29.281 5.2.1, 7.2.2, 7.3.1, 7.3.2, 11 and 13.4 ask to send -/
structure Due where
  kind : DueKind
  trigger : Option Datagram := none
  tunnel : Option Tunnel := none
  tpdu : Octets := []
  required : Bool := true
deriving DecidableEq

/-- Why no G-PDU follows on a tunnel. `last`: the last one that needed to be sent has been sent, or an End Marker Indication was received. `switched`: an E-RAB modification gives another end. `flows`: QoS flows were transferred to or from a secondary RAN node.
From: 29.281 7.3.2 -/
inductive EndReason where
  | last
  | switched
  | flows
deriving DecidableEq

/-- An Echo Request sent. `attempts`: how many times.
From: 29.281 11 -/
structure SentRequest where
  datagram : Datagram
  attempts : Nat := 1
  answered : Bool := false

/-- The Echo Requests sent on a path, without the retransmissions. `used`: for each sequence number, how many requests there were when it was used last. `last`: the time of the last request.
From: 29.281 4.3.1, 29.281 7.2.1 -/
structure PathMemory where
  count : Nat := 0
  used : Std.TreeMap Nat Nat := ∅
  last : Option Nat := none

/-- What passed on a tunnel. `sent`, `delivered`: the last sequence number of a G-PDU sent, of a T-PDU delivered. `ended`: no G-PDU is to follow. `markerSent`, `markerReceived`: an End Marker. `set`: for each QoS flow, the last PDU Set sent and its number. `origins`: the addresses and ports from which G-PDUs were sent, each as a key.
From: 29.281 4.3.1, 29.281 7.3.2 -/
structure StreamMemory where
  sent : Option Nat := none
  delivered : Option Nat := none
  ended : Option EndReason := none
  markerSent : Bool := false
  markerReceived : Bool := false
  set : Std.TreeMap Nat (Nat × Nat) := ∅
  origins : Std.TreeMap Nat Unit := ∅

/-- What a peer said that it supports. `tries`: how many messages it was sent since then with an extension header that it does not support and must understand.
From: 29.281 7.2.3 -/
structure PeerHeaders where
  types : List Nat
  tries : Nat := 0

/-- The last Echo Request of a peer that was answered, and the answer.
From: 29.281 11 -/
structure AnsweredRequest where
  request : Octets
  response : Octets

/-- A node that speaks GTP-U, as the events tell it. Maps have as key a number made of what identifies the thing, by `keyOf`.
From: 29.281 4.3 -/
structure GtpuNode where
  config : NodeConfig := { kind := .other }
  startTime : Option Nat := none
  tunnels : Std.TreeMap Nat Tunnel := ∅
  here : Std.TreeMap Nat (List Nat) := ∅
  there : Std.TreeMap Nat (List Nat) := ∅
  peers : Std.TreeMap Nat PeerFacts := ∅
  requests : Std.TreeMap Nat SentRequest := ∅
  /-- For each address, port and sequence number of a request that waits for its response, its key in `requests`. -/
  waiting : Std.TreeMap Nat Nat := ∅
  paths : Std.TreeMap Nat PathMemory := ∅
  due : Std.TreeMap Nat (List Due) := ∅
  answers : Std.TreeMap Nat AnsweredRequest := ∅
  streams : Std.TreeMap Nat StreamMemory := ∅
  refusals : Std.TreeMap Nat PeerHeaders := ∅
  treatments : Std.TreeMap Nat Nat := ∅
  /-- The QFI sequence numbers received, with their session and flow; the time stamps received, with their flow. -/
  numbersSeen : Std.TreeMap Nat Unit := ∅
  stampsSeen : Std.TreeMap Nat Unit := ∅
  moved : Std.TreeMap Nat Nat := ∅
  /-- For each address and Sequence Number, the type of the last signalling message sent. -/
  lastTypes : Std.TreeMap Nat Nat := ∅

def keyOf (l : List Nat) : Nat := l.foldl (fun k n => k * 2 ^ 136 + n) 1
def addressKey (a : Octets) : Nat := a.length * 2 ^ 128 + valueOf a

/-- An address of the multicast range of RFC 4607: 232/8 for IPv4, FF3x::/32 for IPv6. -/
def sourceSpecific (a : Octets) : Bool := (a.length == 4 && a.headD 0 == 232) || (a.length == 16 && a.headD 0 == 0xff && (a.getD 1 0) / 16 == 3 && a.getD 2 0 == 0 && a.getD 3 0 == 0)
/-- Any IP multicast address. -/
def isMulticast (a : Octets) : Bool := (a.length == 4 && a.headD 0 / 16 == 14) || (a.length == 16 && a.headD 0 == 0xff)

/-! ## Tunnels -/

def GtpuNode.stream (s : GtpuNode) (tunnel : Nat) : StreamMemory := (s.streams.get? tunnel).getD {}
def GtpuNode.withStream (s : GtpuNode) (tunnel : Nat) (f : StreamMemory → StreamMemory) : GtpuNode := { s with streams := s.streams.insert tunnel (f (s.stream tunnel)) }

def endKey (e : TunnelEnd) : Nat := keyOf [addressKey e.address, e.teid]
def withId (m : Std.TreeMap Nat (List Nat)) (e : Option TunnelEnd) (id : Nat) : Std.TreeMap Nat (List Nat) := match e with | some e => m.insert (endKey e) (id :: (m.get? (endKey e)).getD []) | none => m
def withoutId (m : Std.TreeMap Nat (List Nat)) (e : Option TunnelEnd) (id : Nat) : Std.TreeMap Nat (List Nat) := match e with | some e => m.insert (endKey e) (((m.get? (endKey e)).getD []).filter (· != id)) | none => m

def dueKey (k : DueKind) (n : Nat) : Nat := keyOf [match k with | .echoResponse => 1 | .errorIndication => 2 | .supportedHeaders => 3 | .endMarker => 4 | .retransmission => 5 | .forwarded => 6, n]
def GtpuNode.owes (s : GtpuNode) (key : Nat) (d : Due) : GtpuNode := { s with due := s.due.insert key (d :: (s.due.get? key).getD []) }

def GtpuNode.forget (s : GtpuNode) (t : Tunnel) : GtpuNode := { s with tunnels := s.tunnels.erase t.id, here := withoutId s.here t.here t.id, there := withoutId s.there t.there t.id }
def GtpuNode.setTunnel (s : GtpuNode) (t : Tunnel) : GtpuNode :=
  let s' := match s.tunnels.get? t.id with
    | some old => let m := s.stream t.id
      let m := if old.there = t.there then m else { m with ended := none, markerSent := false }
      let m := if old.here = t.here then m else { m with markerReceived := false }
      { s.forget old with streams := s.streams.insert t.id m }
    | none => s
  { s' with tunnels := s'.tunnels.insert t.id t, here := withId s'.here t.here t.id, there := withId s'.there t.there t.id }
def GtpuNode.release (s : GtpuNode) (id : Nat) : GtpuNode := match s.tunnels.get? id with
  | some t => { s.forget t with streams := s.streams.erase id, due := (s.due.erase (dueKey .endMarker id)).erase (dueKey .forwarded id), moved := s.moved.erase id }
  | none => s

/-- The tunnel on which a datagram arrives. -/
def GtpuNode.tunnelOf (s : GtpuNode) (d : Datagram) (m : GtpMessage) : Option Tunnel := ((s.here.get? (endKey ⟨d.target, m.header.teid, 0⟩)).getD []).findSome? fun id => s.tunnels.get? id
/-- The tunnel on which a datagram leaves: the one of the cause if it goes there, otherwise any one with this end. -/
def GtpuNode.tunnelTo (s : GtpuNode) (d : Datagram) (m : GtpMessage) (cause : GtpuAct) : Option Tunnel :=
  let l := (s.there.get? (endKey ⟨d.target, m.header.teid, 0⟩)).getD []
  let asked := match cause with | .tpduFromAbove t .. | .emptyGpduDue t | .noMoreGpdus t | .flowsMoved t => l.find? (· == t) | _ => none
  (asked.or l.head?).bind fun id => s.tunnels.get? id

/-! ## Extension headers that a node does not know -/

/-- Bits 8 and 7 of an extension header type, and who must understand it when it does not know it: with 11 everybody, with 10 only the endpoint. For a G-PDU, a SGW takes 1100 0000 as not required. -/
def mustUnderstand (kind : GtpNodeKind) (endpoint gpdu : Bool) (type : Nat) : Bool := (type / 64 == 3 || (type / 64 == 2 && endpoint)) && !(kind == .sgw && gpdu && type == 0xc0)
/-- The types of the message that the node does not support and must understand. -/
def GtpuNode.notUnderstood (s : GtpuNode) (d : Datagram) (m : GtpMessage) : List Nat :=
  let endpoint := (s.tunnelOf d m).all (·.onward.isNone)
  (m.headers.map (·.type)).filter fun t => !s.config.extensions.contains t && mustUnderstand s.config.kind endpoint (m.type == gpduType) t

/-! ## What a datagram changes -/

/-- No tunnel of the node has this TEID at this address. Known only when all tunnels are written. -/
def GtpuNode.noContext (s : GtpuNode) (d : Datagram) (m : GtpMessage) : Bool := s.config.tunnelsWritten && (s.tunnelOf d m).isNone

def GtpuNode.received (s : GtpuNode) (d : Datagram) : GtpuNode := match d.message with
  | none => s
  | some m =>
    let multicast := isMulticast d.target
    let refused := !(s.notUnderstood d m).isEmpty && (m.type == echoRequestType || m.type == gpduType)
    let s := if refused then s.owes (dueKey .supportedHeaders (addressKey d.source)) { kind := .supportedHeaders, trigger := some d, required := !multicast } else s
    if m.type = 1 then s.owes (dueKey .echoResponse (m.sequence.getD 0)) { kind := .echoResponse, trigger := some d, required := !multicast && !refused }
    else if m.type = 2 then
      let key := keyOf [addressKey d.source, m.sequence.getD 0]
      match s.requests.get? key with
      | some r => { s with requests := s.requests.insert key { r with answered := true }, waiting := s.waiting.erase (keyOf [addressKey r.datagram.source, r.datagram.sourcePort, m.sequence.getD 0]) }
      | none => s
    else if m.type = 31 then { s with refusals := s.refusals.insert (addressKey d.source) { types := m.typeList.getD [] } }
    else if m.type = 254 then match s.tunnelOf d m with | some t => s.withStream t.id fun x => { x with markerReceived := true } | none => s
    else if m.type = 255 then
      let s := if s.noContext d m && m.header.teid != 0 then s.owes (dueKey .errorIndication m.header.teid) { kind := .errorIndication, trigger := some d, required := !multicast && !refused } else s
      let s := match (s.tunnelOf d m).bind fun t => s.moved.get? t.id with | some new => s.owes (dueKey .forwarded new) { kind := .forwarded, tunnel := s.tunnels.get? new, tpdu := m.body } | none => s
      match m.sessionFrame with
      | none => s
      | some f =>
        let place := match s.tunnelOf d m with | some t => (t.session.map (2 * ·)).getD (2 * t.id + 1) | none => 0
        let s := match (f.field .dlQfiSequenceNumber).or (f.field .ulQfiSequenceNumber) with | some n => { s with numbersSeen := s.numbersSeen.insert (keyOf [place, f.qfi, n]) () } | none => s
        match f.field .dlSendingTimeStamp with | some n => { s with stampsSeen := s.stampsSeen.insert (keyOf [f.qfi, n]) () } | none => s
    else s

/-- What the node had to send and sends with this datagram. If nothing fits, what the cause asks for, if it is of the same kind. -/
def GtpuNode.answered (s : GtpuNode) (cause : GtpuAct) (d : Datagram) (m : GtpMessage) : Option (Nat × Due) :=
  let of (k : DueKind) (key : Nat) : Option (Nat × Due) := let l := (s.due.get? key).getD []
    ((l.find? fun x => x.trigger.any fun t => t.source == d.target && (t.sourcePort == d.targetPort || k != .echoResponse)).or l.head?).map (key, ·)
  let caused (k : DueKind) (number : GtpMessage → Nat) := match cause with
    | .receives t => t.message.bind fun q => of k (dueKey k (number q))
    | _ => none
  if m.type = 2 then (of .echoResponse (dueKey .echoResponse (m.sequence.getD 0))).or (caused .echoResponse fun q => q.sequence.getD 0)
  else if m.type = 26 then (of .errorIndication (dueKey .errorIndication (m.teidDataI.getD 0))).or (caused .errorIndication (·.header.teid))
  else if m.type = 31 then (of .supportedHeaders (dueKey .supportedHeaders (addressKey d.target))).or (match cause with | .receives t => of .supportedHeaders (dueKey .supportedHeaders (addressKey t.source)) | _ => none)
  else if m.type = 1 then (((s.due.get? (dueKey .retransmission (keyOf [addressKey d.target, m.sequence.getD 0]))).getD []).head?).map (dueKey .retransmission (keyOf [addressKey d.target, m.sequence.getD 0]), ·)
  else match s.tunnelTo d m cause with
    | none => none
    | some t => if m.type = 254 then (((s.due.get? (dueKey .endMarker t.id)).getD []).head?).map (dueKey .endMarker t.id, ·)
      else if m.type = 255 then (((s.due.get? (dueKey .forwarded t.id)).getD []).find? (·.tpdu == m.body)).map (dueKey .forwarded t.id, ·) else none

/-- An Echo Request that repeats one that still waits for its response: same path, same sequence number. -/
def GtpuNode.repeats (s : GtpuNode) (d : Datagram) (m : GtpMessage) : Bool := (s.requests.get? (keyOf [addressKey d.target, m.sequence.getD 0])).any fun r => !r.answered && r.datagram.source == d.source

def GtpuNode.sent (s : GtpuNode) (time : Nat) (cause : GtpuAct) (d : Datagram) (about : Option FrameFacts) : GtpuNode := match d.message with
  | none => s
  | some m =>
    let s' := match s.answered cause d m with | some (key, x) => { s with due := s.due.insert key (((s.due.get? key).getD []).erase x) } | none => s
    let n := m.sequence.getD 0; let target := addressKey d.target
    let s' := if m.type = 255 then s' else { s' with lastTypes := s'.lastTypes.insert (keyOf [target, n]) m.type }
    if m.type = 1 then
      let key := keyOf [target, n]
      if s.repeats d m then { s' with requests := s'.requests.modify key fun r => { r with attempts := r.attempts + 1 } } else
      let path := keyOf [addressKey d.source, target]; let p := (s'.paths.get? path).getD {}
      { s' with requests := s'.requests.insert key { datagram := d }, waiting := s'.waiting.insert (keyOf [addressKey d.source, d.sourcePort, n]) key, paths := s'.paths.insert path { count := p.count + 1, used := p.used.insert n (p.count + 1), last := some time } }
    else if m.type = 2 then match s.answered cause d m with
      | some (_, x) => { s' with answers := s'.answers.insert (keyOf [target, d.targetPort]) ⟨((x.trigger.map (·.payload)).getD []), d.payload⟩ }
      | none => s'
    else match s.tunnelTo d m cause with
      | none => s'
      | some t =>
        if m.type = 254 then s'.withStream t.id fun x => { x with markerSent := true }
        else if m.type = 255 then
          let s' := s'.withStream t.id fun x => { x with sent := m.sequence.or x.sent, origins := (x.origins.insert (keyOf [addressKey d.source]) ()).insert (keyOf [addressKey d.source, d.sourcePort]) (), set := match m.setFrame, about.bind (·.pduSet) with | some f, some p => x.set.insert f.qfi (p.set, f.setNumber) | _, _ => x.set }
          let s' := match s'.refusals.get? target with
            | some r => if m.headers.any fun h => h.type / 128 == 1 && !r.types.contains h.type then { s' with refusals := s'.refusals.insert target { r with tries := r.tries + 1 } } else s'
            | none => s'
          match cause, m.header? 0x20 with
          | .tpduFromAbove _ _ { treatment := some x, .. }, some h => if s'.treatments.contains x then s' else { s' with treatments := s'.treatments.insert x (h.content.headD 0).toNat }
          | _, _ => s'
        else s'

/-! ## Steps -/

/-- No G-PDU is to follow on this tunnel: an End Marker is due. It is not missed where the text excludes it. -/
def GtpuNode.ends (s : GtpuNode) (id : Nat) (why : EndReason) : GtpuNode := match s.tunnels.get? id with
  | some t => (s.withStream id fun x => { x with ended := some why, markerSent := false }).owes (dueKey .endMarker id) { kind := .endMarker, tunnel := some t, required := t.interface != .n19 && !t.multicast }
  | none => s

/-- The sequence number of a T-PDU delivered: the one of the G-PDU that brought it, or the one that is notified. -/
def numberOf (cause : GtpuAct) (tpdu : Octets) (notified : Option Nat) : Option Nat := match cause with
  | .receives d | .resumes d => match d.message with | some m => if m.type == 255 && m.body == tpdu then m.sequence else notified | none => notified
  | _ => notified

def GtpuNode.effect (s : GtpuNode) (time : Nat) (cause : GtpuAct) (notes : List GtpuAct) : GtpuAct → GtpuNode
  | .configured c => { s with config := c, startTime := c.startTime.or s.startTime }
  | .restarted t => { config := s.config, startTime := t, peers := s.peers }
  | .peerIs p => { s with peers := s.peers.insert (addressKey p.address) p }
  | .tunnelSet t => s.setTunnel t
  | .tunnelReleased id => s.release id
  | .receives d => s.received d
  | .sends d | .relays d => s.sent time cause d (notes.findSome? fun | .frameIsAbout f => some f | _ => none)
  | .t3Expires target n => match s.requests.get? (keyOf [addressKey target, n]), s.config.attempts with
    | some r, some most => if !r.answered && r.attempts < most then s.owes (dueKey .retransmission (keyOf [addressKey target, n])) { kind := .retransmission, trigger := some r.datagram } else s
    | _, _ => s
  | .noMoreGpdus id => s.ends id .last
  | .flowsMoved id => s.ends id .flows
  | .bearersModified l => l.foldl (fun s g => if (s.tunnels.get? g.tunnel).any fun t => t.there != some g.given then s.ends g.tunnel .switched else s) s
  | .contextMoved old new stored => let s := { s with moved := s.moved.insert old new }; let t := s.tunnels.get? new
    { s with due := s.due.insert (dueKey .forwarded new) ((s.due.get? (dueKey .forwarded new)).getD [] ++ stored.map fun o => { kind := .forwarded, tunnel := t, tpdu := o }) }
  | .settled => { s with due := ∅ }
  | .delivers id o n => s.withStream id fun x => { x with delivered := (numberOf cause o n).or x.delivered }
  | _ => s

/-- One act of a node. `before`, `after`: what it remembers. `cause`: the last cause, this act itself if it is one, and `start`: the node before it.
`notes`: for a cause, all that the node does before the next one; for a datagram sent, what is written before the next one or the next cause; nothing for the others.
From: none, how a course of events is cut into pieces -/
structure GtpuStep where
  number : Nat
  time : Nat
  before : GtpuNode
  act : GtpuAct
  cause : GtpuAct
  start : GtpuNode
  notes : List GtpuAct
  after : GtpuNode

def GtpuAct.isSending : GtpuAct → Bool
  | .sends _ | .relays _ => true
  | _ => false

/-- Each act with its notes. -/
def withNotes (l : List (Nat × Nat × GtpuAct)) : List (Nat × Nat × GtpuAct × List GtpuAct) :=
  (l.reverse.foldl (fun (done, all, near) (n, t, a) =>
    if a.isCause then ((n, t, a, all) :: done, [], []) else if a.isSending then ((n, t, a, near) :: done, a :: all, []) else ((n, t, a, []) :: done, a :: all, a :: near)) ([], [], [])).1

/-- The steps, the last one first. -/
def stepsBackwards (l : List (Nat × Nat × GtpuAct × List GtpuAct)) : List GtpuStep :=
  (l.foldl (fun (done, s, cause, start) (n, t, a, notes) =>
    let (cause, start) := if a.isCause then (a, s) else (cause, start)
    let after := s.effect t cause notes a
    ((⟨n, t, s, a, cause, start, notes, after⟩ : GtpuStep) :: done, after, cause, start)) (([] : List GtpuStep), ({} : GtpuNode), GtpuAct.settled, ({} : GtpuNode))).1

/-- The nodes of a course of events: those that are said to be configured. -/
def gtpuNodes (es : List Event) : List String := (es.filterMap fun | .inside _ _ node words _ => if words == "GTP-U is configured" then some node else none | _ => none).eraseDups

/-- The situations that `f` finds in each step of each node, with the number of the event. All watches of GTP-U are written with it. -/
def observe {α : Type} (f : GtpuStep → List α) (es : List Event) : List (Nat × α) := (gtpuNodes es).flatMap fun node =>
  (stepsBackwards (withNotes (es.filterMap (GtpuAct.of node)))).reverse.flatMap fun s => (f s).map (s.number, ·)

/-! ## Questions to a step -/

/-- A message that leaves the node. `relayed`: it carries on the one that the cause brought. `tunnel`: the one on which it leaves. `answers`: what the node had to send and sends with it. `facts`: what is true of the packet.
From: none, it gathers what the events say of one datagram -/
structure SentNow where
  datagram : Datagram
  message : GtpMessage
  relayed : Bool
  tunnel : Option Tunnel
  answers : Option Due
  facts : FrameFacts

/-- What is sent, with a header of eight octets at least. -/
def GtpuStep.anySent (s : GtpuStep) : List SentNow :=
  let see (d : Datagram) (relayed : Bool) : List SentNow := match readMessage d.payload with
    | some m => [⟨d, m, relayed, s.before.tunnelTo d m s.cause, (s.before.answered s.cause d m).map (·.2), (s.notes.findSome? fun | .frameIsAbout f => some f | _ => none).getD {}⟩]
    | none => []
  match s.act with
  | .sends d => see d false
  | .relays d => see d true
  | _ => []
/-- The same, for messages of the version 1 of GTP only. -/
def GtpuStep.sent (s : GtpuStep) : List SentNow := s.anySent.filter fun x => x.message.header.version == 1 && x.message.header.protocolType == 1

/-- The message that a cause brings. `arrived`: it arrives now, it was not kept.
From: none, it gathers what the events say of one datagram -/
structure ReceivedNow where
  datagram : Datagram
  message : GtpMessage
  tunnel : Option Tunnel
  arrived : Bool
def received? (s : GtpuNode) (a : GtpuAct) : Option ReceivedNow := match a with
  | .receives d => d.message.map fun m => ⟨d, m, s.tunnelOf d m, true⟩
  | .resumes d => d.message.map fun m => ⟨d, m, s.tunnelOf d m, false⟩
  | _ => none
/-- The message that the last cause brought. -/
def GtpuStep.brought (s : GtpuStep) : Option ReceivedNow := received? s.start s.cause

/-- The tunnel that the cause designates for what is sent: the one of a T-PDU from above or of an End Marker, or the onward tunnel of a message relayed. -/
def GtpuStep.asked (s : GtpuStep) (x : SentNow) : Option Tunnel :=
  let id := if x.relayed then (s.brought.bind (·.tunnel)).bind (·.onward) else match s.cause with | .tpduFromAbove t .. | .emptyGpduDue t | .noMoreGpdus t | .flowsMoved t => some t | _ => none
  id.bind fun id => s.before.tunnels.get? id

/-- What was due and is no longer waited for. -/
def GtpuStep.missed (s : GtpuStep) (k : DueKind) : List Due := match s.act with
  | .settled => s.before.due.toList.flatMap fun (_, l) => l.filter fun x => x.kind == k && x.required
  | _ => []

end FiveG.Gtpu
