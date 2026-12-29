import Std.Data.TreeMap
import FiveG.Pfcp.Events

/-! What the nodes that speak PFCP remember after a course of events, and how the course is cut into steps. The watches of the node related procedures need it to know the situation in which a node acts.
No rule demands that a node agrees with this file. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## Reading elements -/

/-- Information elements in a row: the type and the content of each.
From: 29.244 8.1.1 -/
abbrev Elements := List (Nat × Octets)
/-- The elements of a message, or in the content of a grouped element. -/
def elementsOf (o : Octets) : Elements := elementsIn o.length o
def Message.all (m : Message) : Elements := elementsOf ((m.field .elements).getD [])
def Elements.contents (l : Elements) (type : Nat) : List Octets := l.filterMap fun e => if e.1 = type then some e.2 else none
def Elements.first (l : Elements) (type : Nat) : Option Octets := (l.contents type).head?
/-- Bit `b` of octet `octet` of a content, both counted from 1. -/
def bitOf (o : Octets) (octet b : Nat) : Bool := (o.getD (octet - 1) 0).toNat / 2 ^ (b - 1) % 2 == 1
def Elements.bit (l : Elements) (type b : Nat) : Bool := (l.first type).any fun o => bitOf o 1 b

/-- The kinds of messages, and the kind of one. -/
def allKinds : List MessageKind := exchanges.flatMap (fun x => [x.1, x.2]) ++ [.versionNotSupportedResponse]
def Message.kind? (m : Message) : Option MessageKind := allKinds.find? (·.value == m.typeValue)
def Message.is (m : Message) (k : MessageKind) : Bool := m.typeValue == k.value

/-- The period that a Timer or a Graceful Release Period says, in microseconds; `none`: infinite. -/
def periodOf (o : Octets) : Option Nat :=
  let x := (o.getD 0 0).toNat; let n := x % 32
  match x / 32 with
  | 0 => some (n * 2000000)
  | 2 => some (n * 600000000)
  | 3 => some (n * 3600000000)
  | 4 => some (n * 36000000000)
  | 7 => none
  | _ => some (n * 60000000)

/-- Features of a CP function, and of a UP function, that these clauses speak of.
From: 29.244 8.2.58
Also: CP Function Features -/
inductive CpFeature where
  | loadControl
  | overloadControl
  | enhancedRelease
  | smfSetSessions
  | smfSetAssociations
  | addressUsageReporting
  | partialPfdAcceptance
deriving DecidableEq
/-- The features of a UP function that these clauses speak of.
From: 29.244 8.2.25
Also: UP Function Features -/
inductive UpFeature where
  | pfdManagement
  | enhancedRelease
  | smfSetAssociations
  | sessionRestoration
  | perSliceResources
  | n6DelayMeasurement
  | partialPfdAcceptance
deriving DecidableEq
/-- LOAD, OVRL, EPFAR, SSET, MPAS, UIAUR, PAPFD: octet, counted from the first of the content, and bit. -/
def CpFeature.place : CpFeature → Nat × Nat
  | .loadControl => (1, 1) | .overloadControl => (1, 2) | .enhancedRelease => (1, 3) | .smfSetSessions => (1, 4)
  | .smfSetAssociations => (1, 6) | .addressUsageReporting => (1, 8) | .partialPfdAcceptance => (2, 3)
/-- PFDM, EPFAR, MPAS, RESPS, PSUPRM, UN6DM, PAPFD. -/
def UpFeature.place : UpFeature → Nat × Nat
  | .pfdManagement => (1, 6) | .enhancedRelease => (2, 8) | .smfSetAssociations => (4, 1) | .sessionRestoration => (6, 6)
  | .perSliceResources => (7, 3) | .n6DelayMeasurement => (10, 2) | .partialPfdAcceptance => (11, 7)
def cpHas (features : Octets) (f : CpFeature) : Bool := bitOf features f.place.1 f.place.2
def upHas (features : Octets) (f : UpFeature) : Bool := bitOf features f.place.1 f.place.2

/-! ## Control information -/

/-- The IE types: of the information itself, and in it of its sequence number, its metric and its validity. -/
def Control.element : Control → Nat | .load => 51 | .overload => 54 | .addressUsage => 267
def sequenceNumberType : Nat := 52
def metricType : Nat := 53
/-- Timer (Period of Validity) in an OCI, Validity Timer in a UE IP Address Usage Information. -/
def Control.validityType : Control → Option Nat | .load => none | .overload => some 55 | .addressUsage => some 269

/-- Control information as one IE says it. `validity`: how long it is valid, in microseconds; `none`: without limit. `rest`: all its elements but the sequence number. `forNode`: the AOCI flag is 1.
From: 29.244 6.2.3.3.2, 29.244 6.2.4.3.2, 29.244 7.4.4.3.1 -/
structure Information where
  number : Nat
  metric : Nat
  validity : Option Nat := none
  rest : Elements := []
  forNode : Bool := false
deriving DecidableEq
def readInformation (c : Control) (o : Octets) : Information :=
  let l := elementsOf o
  let validity := match c with
    | .load => none
    | .overload => (l.first 55).bind periodOf
    | .addressUsage => (l.first 269).map fun o => number (o.take 2) * 1000000
  ⟨number (((l.first sequenceNumberType).getD []).take 4), number (((l.first metricType).getD []).take 1), validity, l.filter (·.1 != sequenceNumberType), l.bit 110 1⟩
/-- Control information that a node has of its peer. `content`: the one of its IE. `since`: when it came, in microseconds.
From: 29.244 6.2.3.3.2.1, 29.244 6.2.4.3.2.2 -/
structure HeldInformation where
  information : Information
  content : Octets
  since : Nat
def HeldInformation.validAt (h : HeldInformation) (time : Nat) : Bool := h.information.validity.all fun v => time < h.since + v

/-! ## Memory -/

/-- A message on its way.
From: none, it is what an event says
Differs: FiveG.Pfcp.Passed, which has no time and knows what follows in the packet -/
structure Travelling where
  number : Nat
  time : Nat
  source : String
  target : String
  message : Message

/-- A release of the association under way, asked by the UP function or prepared by either side. `period`: the Graceful Release Period; `some none`: infinite. `usageSent`: the URSS flag was 1. `prepared`: which side set the PARPS flag. `finalUsageSent`: the UP function has set URSS since then.
From: 29.244 6.2.7.2.1, 29.244 6.2.7.3.1 -/
structure ReleaseUnderWay where
  since : Nat
  asked : Bool := false
  period : Option (Option Nat) := none
  usageSent : Bool := false
  prepared : Option Side := none
  expired : Bool := false

/-- What one node told another in the messages of their association, or in control information. `sent`: for each kind of control information, the last one sent. `held`: what the receiver has now. `controls`: the last control elements 203, 238 and 355. `drift`: for each time domain, the last clock drift report.
From: 29.244 7.4.4 -/
structure Told where
  features : Option Octets := none
  nodeId : Option Octets := none
  startTime : Option Nat := none
  numbersReset : Bool := false
  sent : Std.TreeMap Nat Information := ∅
  held : Std.TreeMap Nat HeldInformation := ∅
  /-- What the receiver had before the last control information, and whether its numbers had been reset. -/
  previous : Std.TreeMap Nat (Option HeldInformation × Bool) := ∅
  controls : Std.TreeMap Nat (List Octets) := ∅
  drift : Std.TreeMap Nat Elements := ∅

/-- What a node remembers for itself.
From: 29.244 6.2 -/
structure PfcpNode where
  name : String := ""
  config : Option PfcpConfig := none
  facts : Std.TreeMap Nat Bool := ∅
  computed : Std.TreeMap Nat Nat := ∅
  overload : Option Overload := none
  pfds : List PfdSet := []
  wanted : Option (List PfdSet) := none
  sessions : Std.TreeMap Nat SessionFacts := ∅
  /-- The number of a session, by its peer and one of its SEIDs. -/
  bySeid : Std.TreeMap Nat Nat := ∅
  /-- The sessions for which a report was sent since the release was prepared, and those whose deletion was asked for, with the time. -/
  reported : Std.TreeMap Nat Unit := ∅
  deletionAsked : Std.TreeMap Nat Nat := ∅
  handled : Option Bool := none
  couldAcceptPart : Bool := false
  lookedUp : List (String × Bool) := []
  supported : Std.TreeMap Nat Bool := ∅
  /-- The last control information that it generated, for any peer; whether its numbers start again. -/
  generated : Std.TreeMap Nat Information := ∅
  /-- The PFD in use that was lost last: the start was reported, the application stops. -/
  lostPfd : Option (Bool × Bool) := none
  /-- When the last message came, there was already an association with its sender. -/
  associatedThen : Bool := false
  /-- The contents of the PFCP Session Change Info received, the latest first. -/
  changes : List Elements := []
  lastSent : Option Travelling := none
  lastReceived : Option Travelling := none

/-- All the nodes of a course. Maps have as key a number made of what identifies the thing, by `keyOfName` and `both`.
From: none, it gathers what the course says of the nodes -/
structure PfcpNet where
  nodes : Std.TreeMap Nat PfcpNode := ∅
  told : Std.TreeMap Nat Told := ∅
  /-- The associations that exist, and their release under way. -/
  associations : Std.TreeMap Nat (Option ReleaseUnderWay) := ∅
  /-- The requests that wait for a response, by source, target and sequence number, and by order of sending. -/
  waiting : Std.TreeMap Nat (Nat × Travelling) := ∅
  order : Std.TreeMap Nat Nat := ∅
  requests : Nat := 0

def keyOfOctets (o : Octets) : Nat := o.foldl (fun n x => n * 256 + x.toNat) 1
def keyOfName (s : String) : Nat := s.toList.foldl (fun n c => n * 2 ^ 21 + c.toNat) 1
/-- One number for two, different for each pair. -/
def both (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b
def oneWay (a b : String) : Nat := both (keyOfName a) (keyOfName b)
def eitherWay (a b : String) : Nat := let x := keyOfName a; let y := keyOfName b; both (min x y) (max x y)

def PfcpNet.node (s : PfcpNet) (n : String) : PfcpNode := (s.nodes.get? (keyOfName n)).getD {}
def PfcpNet.withNode (s : PfcpNet) (n : String) (f : PfcpNode → PfcpNode) : PfcpNet := { s with nodes := s.nodes.insert (keyOfName n) { f (s.node n) with name := n } }
/-- What `a` told `b`. -/
def PfcpNet.toldBy (s : PfcpNet) (a b : String) : Told := (s.told.get? (oneWay a b)).getD {}
def PfcpNet.withTold (s : PfcpNet) (a b : String) (f : Told → Told) : PfcpNet := { s with told := s.told.insert (oneWay a b) (f (s.toldBy a b)) }
def PfcpNet.association (s : PfcpNet) (a b : String) : Option (Option ReleaseUnderWay) := s.associations.get? (eitherWay a b)
def PfcpNet.associated (s : PfcpNet) (a b : String) : Bool := (s.association a b).isSome
def PfcpNet.release (s : PfcpNet) (a b : String) : Option ReleaseUnderWay := (s.association a b).bind id
def PfcpNode.sessionsWith (n : PfcpNode) (peer : String) : List SessionFacts := n.sessions.toList.filterMap fun (_, x) => if x.peer == peer then some x else none

def seidKey (peer : String) (side : Side) (seid : Nat) : Nat := both (keyOfName peer) (2 * seid + if side = .cp then 0 else 1)
/-- The session with this peer to which the CP function, or the UP function, gave this SEID. -/
def PfcpNode.sessionWith (n : PfcpNode) (peer : String) (side : Side) (seid : Nat) : Option SessionFacts :=
  ((n.bySeid.get? (seidKey peer side seid)).bind n.sessions.get?).filter fun x => x.peer == peer && (if side = .cp then x.cpSeid else x.upSeid) == seid

def upNames : List String := ["upf", "mb-upf", "sgw-u", "pgw-u", "tdf-u"]
def Side.other : Side → Side | .cp => .up | .up => .cp
/-- Which function `a` is when it speaks with `b`: from a configuration, else from a name. -/
def PfcpNet.side (s : PfcpNet) (a b : String) : Option Side :=
  match (s.node a).config, (s.node b).config with
  | some c, _ => some c.side
  | none, some c => some c.side.other
  | none, none => if upNames.contains a then some .up else if upNames.contains b then some .cp else none
def PfcpNet.interfaces (s : PfcpNet) (a b : String) : List Interface :=
  match (s.node a).config, (s.node b).config with
  | some c, some d => c.interfaces.filter d.interfaces.contains
  | some c, none | none, some c => c.interfaces
  | none, none => (interfaceOf a b).toList
/-- The features that the CP function, or the UP function, of these two announced to the other; `none`: not known. `now`: the elements of the message of `a` that is being sent. -/
def PfcpNet.featuresOf (s : PfcpNet) (side : Side) (a b : String) (now : Elements := []) : Option Octets :=
  let type := match side with | .cp => 89 | .up => 43
  let (from', to) := if s.side a b == some side then (a, b) else (b, a)
  let known := (s.toldBy from' to).features
  if from' == a then (now.first type).or known else known
def PfcpNet.cpAnnounces (s : PfcpNet) (a b : String) (f : CpFeature) (now : Elements := []) : Option Bool := (s.featuresOf .cp a b now).map (cpHas · f)
def PfcpNet.upAnnounces (s : PfcpNet) (a b : String) (f : UpFeature) (now : Elements := []) : Option Bool := (s.featuresOf .up a b now).map (upHas · f)

/-! ## What a message changes -/

/-- The control information of these two nodes that is about the same thing: for UE IP addresses, the same network instance, pool and S-NSSAI. -/
def informationKey (c : Control) (o : Octets) : Nat :=
  match c with
  | .load => 0
  | .overload => 1
  | .addressUsage => let l := elementsOf o; 2 + both (keyOfOctets ((l.first 22).getD [])) (both (keyOfOctets ((l.first 177).getD [])) (keyOfOctets ((l.first 257).getD [])))
def controlsIn (l : Elements) : List (Control × Octets) := l.filterMap fun e => if e.1 = 51 then some (.load, e.2) else if e.1 = 54 then some (.overload, e.2) else if e.1 = 267 then some (.addressUsage, e.2) else none
/-- The numbers start again: the sender restarted, or the number went past its largest value. -/
def resetSince (t : Told) (old new : Nat) : Bool := t.numbersReset || old > new + 2 ^ 31

def PfcpNet.carries (s : PfcpNet) (x : Travelling) (l : Elements) : PfcpNet :=
  (controlsIn l).foldl (fun s (c, o) =>
    let i := readInformation c o; let k := informationKey c o
    s.withTold x.source x.target fun t =>
      let newer := match t.held.get? k with
        | some h => i.number > h.information.number || resetSince t h.information.number i.number || !h.validAt x.time
        | none => true
      { t with sent := t.sent.insert k i, held := if newer then t.held.insert k ⟨i, o, x.time⟩ else t.held
               previous := t.previous.insert k (t.held.get? k, (t.held.get? k).any fun h => resetSince t h.information.number i.number) }) s
    |> fun s => if (controlsIn l).isEmpty then s else
      (s.withTold x.source x.target fun t => { t with numbersReset := false }).withNode x.source fun n =>
        { n with generated := (controlsIn l).foldl (fun g (c, o) => g.insert (informationKey c o) (readInformation c o)) n.generated }

def requestKey (x : Travelling) : Nat := both (oneWay x.source x.target) (x.message.sequenceNumber.getD 0)
def answerKey (x : Travelling) : Nat := both (oneWay x.target x.source) (x.message.sequenceNumber.getD 0)
/-- The request that this message answers. -/
def PfcpNet.requestOf (s : PfcpNet) (x : Travelling) : Option Travelling :=
  match s.waiting.get? (answerKey x) with
  | some (_, q) => if q.message.responseKind.any (·.value == x.message.typeValue) then some q else none
  | none => none
/-- A request no longer waits. -/
def PfcpNet.noLonger (s : PfcpNet) (key : Nat) : PfcpNet :=
  match s.waiting.get? key with
  | some (n, _) => { s with waiting := s.waiting.erase key, order := s.order.erase n }
  | none => s
def PfcpNet.waitsFor (s : PfcpNet) (x : Travelling) : PfcpNet :=
  let key := requestKey x
  if (s.waiting.get? key).any fun q => q.2.message = x.message then s else
  let s := s.noLonger key
  { s with waiting := s.waiting.insert key (s.requests, x), order := s.order.insert s.requests key, requests := s.requests + 1 }

def PfcpNet.updates (s : PfcpNet) (x : Travelling) (l : Elements) : PfcpNet :=
  let prepares := l.bit 162 1
  if !(prepares || (l.first 111).isSome || (l.first 112).isSome) then s else
  match s.association x.source x.target with
  | none => s
  | some old =>
    let old := old.getD ⟨x.time, false, none, false, none, false⟩
    let up := s.side x.source x.target == some .up
    let new := { old with
      since := x.time
      asked := old.asked || (l.first 111).isSome || (l.first 112).isSome
      period := ((l.first 112).map periodOf).or old.period
      usageSent := (!prepares && old.usageSent) || l.bit 111 2
      prepared := if prepares then s.side x.source x.target else old.prepared }
    let s := { s with associations := s.associations.insert (eitherWay x.source x.target) (some new) }
    if prepares then s.withNode (if up then x.source else x.target) fun n => { n with reported := ∅ } else s

def PfcpNet.passed (s : PfcpNet) (x : Travelling) : PfcpNet :=
  let m := x.message; let l := m.all
  let s := (s.withNode x.source fun n => { n with lastSent := some x, lookedUp := if m.is .associationSetupRequest then n.lookedUp.filter (·.1 != x.target) else n.lookedUp }).withNode x.target
    fun n => { n with lastReceived := some x, handled := none, couldAcceptPart := false, associatedThen := s.associated x.source x.target }
  let answered := (s.requestOf x).isSome
  let s := if m.responseKind.isSome then s.waitsFor x else if answered || m.is .versionNotSupportedResponse then s.noLonger (answerKey x) else s
  let inAssociation := [5, 6, 7, 8].contains m.typeValue
  let s := if inAssociation then s.withTold x.source x.target fun t => { t with
      features := ((l.first 43).or (l.first 89)).or (if m.typeValue ≤ 6 then some [] else t.features)
      nodeId := if m.typeValue ≤ 6 then (l.first 60).or t.nodeId else t.nodeId.or (l.first 60)
      controls := [203, 238, 355].foldl (fun c k => if (l.contents k).isEmpty then c else c.insert k (l.contents k)) t.controls } else s
  let s := match l.first 96 with | some o => s.withTold x.source x.target fun t => { t with startTime := some (number o) } | none => s
  let s := s.carries x l
  if m.is .associationSetupResponse && m.accepts then { s with associations := s.associations.insert (eitherWay x.source x.target) none }
  else if m.is .associationReleaseResponse && m.accepts then { s with associations := s.associations.erase (eitherWay x.source x.target) }
  else if m.is .associationUpdateRequest then s.updates x l
  else if m.is .sessionReportRequest then s.withNode x.source fun n =>
    match m.seid.bind (n.sessionWith x.target .cp) with | some y => { n with reported := n.reported.insert y.id () } | none => n
  else if m.is .sessionDeletionRequest then s.withNode x.source fun n =>
    match m.seid.bind (n.sessionWith x.target .up) with | some y => { n with deletionAsked := n.deletionAsked.insert y.id x.time } | none => n
  else if m.is .sessionSetModificationRequest then s.withNode x.target fun n => { n with changes := (l.contents 290).map elementsOf ++ n.changes }
  else if m.is .nodeReportRequest then s.withTold x.source x.target fun t =>
    { t with drift := (l.contents 205).foldl (fun d o => let e := elementsOf o; d.insert (keyOfOctets ((e.first 206).getD [])) (e ++ (d.get? (keyOfOctets ((e.first 206).getD []))).getD [])) t.drift }
  else s

/-! ## What an act changes -/

def Fact.key (f : Fact) : Nat := keyOfOctets (pack f)
def Control.key (c : Control) : Nat := keyOfOctets (pack c)
def PfcpNode.knows (n : PfcpNode) (f : Fact) : Option Bool := n.facts.get? f.key
def PfcpNode.value (n : PfcpNode) (c : Control) : Option Nat := n.computed.get? c.key

/-- Forgets the associations of a node that starts again, and lets it start its numbers again. -/
def PfcpNet.startsAgain (s : PfcpNet) (n : String) : PfcpNet :=
  s.nodes.toList.foldl (fun s (_, p) => { s with associations := s.associations.erase (eitherWay n p.name) }.withTold n p.name fun t => { t with numbersReset := true, sent := ∅ }) s

def PfcpNet.does (s : PfcpNet) (time : Nat) (n : String) (a : PfcpAct) : PfcpNet := match a with
  | .configured c => s.withNode n fun x => { x with config := some c }
  | .restarted t => (s.withNode n fun x => { x with config := x.config.map ({ · with startTime := t }), sessions := ∅, pfds := [], computed := ∅, overload := none, generated := ∅, changes := [], reported := ∅, deletionAsked := ∅ }).startsAgain n
  | .associated p nodeId mine theirs =>
    let s := (s.withTold p n fun t => { t with features := some theirs, nodeId := some nodeId }).withTold n p fun t => { t with features := some mine }
    { s with associations := s.associations.insert (eitherWay n p) none }
  | .fact f b => s.withNode n fun x => { x with facts := x.facts.insert f.key b }
  | .sessionSet y => s.withNode n fun x => { x with sessions := x.sessions.insert y.id y, bySeid := (x.bySeid.insert (seidKey y.peer .cp y.cpSeid) y.id).insert (seidKey y.peer .up y.upSeid) y.id, reported := x.reported.erase y.id, deletionAsked := x.deletionAsked.erase y.id }
  | .sessionGone id => s.withNode n fun x => { x with sessions := x.sessions.erase id }
  | .computes c v => s.withNode n fun x => { x with computed := x.computed.insert c.key v }
  | .overloadIs o => s.withNode n fun x => { x with overload := some o }
  | .holdsPfds l => s.withNode n fun x => { x with pfds := l }
  | .wantsPfds l => s.withNode n fun x => { x with wanted := some l }
  | .handled b => s.withNode n fun x => { x with handled := some b }
  | .couldAcceptPart b => s.withNode n fun x => { x with couldAcceptPart := b }
  | .supports c b => s.withNode n fun x => { x with supported := x.supported.insert (keyOfOctets (pack c)) b }
  | .stopsDetecting a b => s.withNode n fun x => { x with lostPfd := some (a, b) }
  | .looksUp p b => s.withNode n fun x => { x with lookedUp := (p, b) :: x.lookedUp }
  | .releaseExpires p => match s.association n p with
    | some r => { s with associations := s.associations.insert (eitherWay n p) (some { r.getD ⟨time, false, none, false, none, false⟩ with expired := true }) }
    | none => s
  | .releasesLocally p true => { s with associations := s.associations.erase (eitherWay n p) }
  | _ => s

/-! ## Steps -/

/-- What happens in one step: a message passes, with the request that it answers; a node acts; or it is known that a request stays without response.
From: none, it is how a course is cut -/
inductive Happening where
  | passes (x : Travelling) (request : Option Travelling)
  | acts (node : String) (a : PfcpAct)
  | unanswered (request : Travelling)

/-- One step: what happens, and what was remembered before it.
From: none, it is how a course is cut -/
structure PfcpStep where
  number : Nat
  time : Nat
  happens : Happening
  before : PfcpNet

/-- Ten seconds, in microseconds: how long a capture waits for a response. -/
def patience : Nat := 10000000
/-- Among the oldest requests, those that waited too long when `x` passes: the node that sends `x` has not answered them, or a minute has passed. `fuel` bounds the search, `place` is where it starts. -/
def expireOld (x : Travelling) : Nat → Nat → PfcpNet → List PfcpStep → PfcpNet × List PfcpStep
  | 0, _, s, out => (s, out)
  | fuel + 1, place, s, out => match s.order.getEntryGE? place with
    | none => (s, out)
    | some (n, key) => match s.waiting.get? key with
      | none => (s, out)
      | some (_, q) =>
        if x.time < q.time + patience then (s, out)
        else if q.target == x.source then
          if (s.requestOf x).any (·.number == q.number) then (s, out) else expireOld x fuel (n + 1) (s.noLonger key) (⟨x.number, x.time, .unanswered q, s⟩ :: out)
        else if x.time < q.time + 6 * patience then expireOld x fuel (n + 1) s out
        else expireOld x fuel (n + 1) (s.noLonger key) (⟨q.number, x.time, .unanswered q, s⟩ :: out)
/-- All the requests that wait for a response of this node. -/
def expireAll (node : String) (number time : Nat) (s : PfcpNet) (out : List PfcpStep) : PfcpNet × List PfcpStep :=
  s.waiting.toList.foldl (fun (s, out) (key, (_, q)) => if q.target == node then (s.noLonger key, ⟨number, time, .unanswered q, s⟩ :: out) else (s, out)) (s, out)

def travelling (p : Packet) : List Travelling :=
  if p.proto == "pfcp" then (unbundle p.data.length p.data).map fun (os, _) => ⟨p.number, p.time, p.src, p.dst, cutByFlag os⟩ else []

/-- One event: what is remembered after it, and the steps so far, the latest first. -/
def advance (so : PfcpNet × List PfcpStep) (e : Event) : PfcpNet × List PfcpStep :=
  match e with
  | .packet p => (travelling p).foldl (fun (s, out) x =>
      let (s, out) := expireOld x 8 0 s out
      (s.passed x, ⟨x.number, x.time, .passes x (s.requestOf x), s⟩ :: out)) so
  | .inside n t node what data => match (_root_.FiveG.Gtpu.Said.ofWords what data : Option PfcpAct) with
    | none => so
    | some a =>
      let (s, out) := (so.1, ⟨n, t, .acts node a, so.1⟩ :: so.2)
      if a = .settled then expireAll node n t s out else (s.does t node a, out)

def pfcpSteps (es : List Event) : List PfcpStep := (es.foldl advance ({}, [])).2.reverse

/-- The situations that `f` finds in each step, with the number of the event. All watches of the node related procedures are written with it. -/
def observe {α : Type} (f : PfcpStep → List α) (es : List Event) : List (Nat × α) := (pfcpSteps es).flatMap fun s => (f s).map (s.number, ·)

end FiveG.Pfcp
