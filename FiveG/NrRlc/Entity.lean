import FiveG.NrRlc.Pdu

/-! What an RLC entity knows, as 38.322 prescribes it, after a course of events. The watches need it to know the situation in which the entity acts, whatever the course leaves unsaid.
No rule demands that an entity agrees with this file: rules state the text by themselves, on the values found here before and after an event.
What the course says about the inside of the entity always replaces what is computed here. -/
namespace FiveG.NrRlc

/-! ## Received segments -/

/-- Octets of one SDU, received in a UMD or AMD PDU: `first` is the place of the first of them in the SDU, from 0; `isLast` when they end the SDU.
From: 38.322 3.1, 38.322 6.2.3.5
Also: byte segment -/
structure ReceivedSegment where
  sn : Nat
  first : Nat
  data : Octets
  isLast : Bool
deriving DecidableEq

def ReceivedSegment.stop (s : ReceivedSegment) : Nat := s.first + s.data.length

/-- The octet `i` of the SDU `sn`, if one of these segments has it. -/
def octetOf (l : List ReceivedSegment) (sn i : Nat) : Option UInt8 := l.findSome? fun s => if s.sn = sn ∧ s.first ≤ i then s.data[i - s.first]? else none

/-- The number of octets of the SDU, known once its last segment is there. -/
def sizeOf_ (l : List ReceivedSegment) (sn : Nat) : Option Nat := (l.find? fun s => s.sn == sn && s.isLast).map (·.stop)

/-- All the bytes of the SDU are there. -/
def allReceived (l : List ReceivedSegment) (sn : Nat) : Bool := match sizeOf_ l sn with
  | some n => (List.range n).all fun i => (octetOf l sn i).isSome
  | none => false

/-- The SDU put together again, without the headers. -/
def reassembled (l : List ReceivedSegment) (sn : Nat) : Octets := (List.range ((sizeOf_ l sn).getD 0)).filterMap (octetOf l sn)

/-- Where the last of all the received segments of the SDU ends. -/
def endReceived (l : List ReceivedSegment) (sn : Nat) : Nat := (l.filter (·.sn == sn)).foldl (fun n s => max n s.stop) 0

/-- At least one byte segment of the SDU is missing before the last byte of all received segments of this SDU. -/
def missingBefore (l : List ReceivedSegment) (sn : Nat) : Bool := (List.range (endReceived l sn)).any fun i => (octetOf l sn i).isNone

/-- `high > low + 1`, or `high = low + 1` and at least one byte segment of the SDU `low` is missing before the last byte of all received segments of this SDU. `base` is the modulus base. -/
def waitsFor (m base low high : Nat) (l : List ReceivedSegment) : Bool :=
  decide (after m base high > after m base ((low + 1) % m)) || (high == (low + 1) % m && missingBefore l low)

/-! ## The receiving UM entity -/

/-- The state variables of a receiving UM RLC entity: RX_Next_Reassembly, RX_Next_Highest, RX_Timer_Trigger.
From: 38.322 7.1 -/
structure UmVariables where
  nextReassembly : Nat := 0
  nextHighest : Nat := 0
  timerTrigger : Nat := 0
deriving DecidableEq

/-- The lower edge of the reassembly window, which is also the modulus base: RX_Next_Highest - UM_Window_Size. -/
def UmVariables.base (v : UmVariables) (bits : Nat) : Nat := (v.nextHighest + 2 ^ bits - umWindowSize bits) % 2 ^ bits

/-- A SN falls within the reassembly window. -/
def UmVariables.window (v : UmVariables) (bits sn : Nat) : Bool := inside (2 ^ bits) (v.base bits) (umWindowSize bits) sn

/-- What a receiving UM RLC entity holds. `buffer`: the segments not reassembled yet. `delivered`: the SNs of the window whose SDU was reassembled and delivered.
`running`: t-Reassembly runs. `fresh`: no SN was received yet, when the variables have to start from the first one. `chosen`: the course says the initial RX_Next_Reassembly.
From: 38.322 5.2.2.2 -/
structure UmMemory where
  vars : UmVariables := {}
  buffer : List ReceivedSegment := []
  delivered : List Nat := []
  running : Bool := false
  fresh : Bool := false
  chosen : Bool := false
deriving DecidableEq

/-- t-Reassembly has to be stopped (38.322 5.2.2.2.3). -/
def umStops (bits trigger : Nat) (v : UmVariables) (buffer : List ReceivedSegment) : Bool :=
  let m := 2 ^ bits
  decide (after m (v.base bits) trigger ≤ after m (v.base bits) v.nextReassembly) || (!v.window bits trigger && trigger != v.nextHighest)
    || (v.nextHighest == (v.nextReassembly + 1) % m && !missingBefore buffer v.nextReassembly)

/-- t-Reassembly has to be started if it does not run (38.322 5.2.2.2.3 and 5.2.2.2.4). -/
def umStarts (bits : Nat) (v : UmVariables) (buffer : List ReceivedSegment) : Bool := waitsFor (2 ^ bits) (v.base bits) v.nextReassembly v.nextHighest buffer

/-- The timer and its trigger, once the variables are up to date. -/
def UmMemory.time (u : UmMemory) (bits : Nat) : UmMemory :=
  let on := u.running && !umStops bits u.vars.timerTrigger u.vars u.buffer
  if !on && umStarts bits u.vars u.buffer then { u with running := true, vars := { u.vars with timerTrigger := u.vars.nextHighest } } else { u with running := on }

/-- 38.322 5.2.2.2.3. -/
def UmMemory.place (u : UmMemory) (bits : Nat) (s : ReceivedSegment) : UmMemory :=
  let m := 2 ^ bits; let buffer := u.buffer ++ [s]; let v := u.vars
  if allReceived buffer s.sn then
    let done := s.sn :: u.delivered
    let v := if s.sn = v.nextReassembly then { v with nextReassembly := firstNot m done.contains done.length ((s.sn + 1) % m) } else v
    { u with buffer := buffer.filter (·.sn != s.sn), delivered := done, vars := v }.time bits
  else if v.window bits s.sn then { u with buffer := buffer }.time bits else
    let w := { v with nextHighest := (s.sn + 1) % m }; let done := u.delivered.filter (w.window bits)
    let w' := if w.window bits w.nextReassembly then w else { w with nextReassembly := firstNot m done.contains done.length (w.base bits) }
    { u with buffer := buffer.filter fun x => w.window bits x.sn, delivered := done, vars := w' }.time bits

/-- 38.322 5.2.2.2.4. -/
def UmMemory.expire (u : UmMemory) (bits : Nat) : UmMemory :=
  let m := 2 ^ bits; let v := { u.vars with nextReassembly := firstNot m u.delivered.contains u.delivered.length u.vars.timerTrigger }
  { u with vars := v, running := false, buffer := u.buffer.filter fun s => after m (v.base bits) v.nextReassembly ≤ after m (v.base bits) s.sn }.time bits

/-! ## The receiving side of an AM entity -/

/-- The state variables of the receiving side of an AM RLC entity: RX_Next, RX_Next_Highest, RX_Highest_Status, RX_Next_Status_Trigger, RX_Next_Discard_Trigger.
From: 38.322 7.1 -/
structure AmVariables where
  next : Nat := 0
  nextHighest : Nat := 0
  highestStatus : Nat := 0
  statusTrigger : Nat := 0
  discardTrigger : Nat := 0
deriving DecidableEq

/-- A SN falls within the receiving window. -/
def AmVariables.window (v : AmVariables) (bits sn : Nat) : Bool := inside (2 ^ bits) v.next (amWindowSize bits) sn

/-- What the receiving side of an AM RLC entity holds. `buffer`: what was received of the SDUs of the window, those already delivered included.
`reassembly`, `discard`, `prohibit`: t-Reassembly, t-RxDiscard, t-StatusProhibit run. `pending`: a STATUS report was triggered and not sent yet; `waited`: t-StatusProhibit ran since then.
`delayed`: the SNs of the polls for which triggering is delayed.
From: 38.322 5.2.3.2, 38.322 5.3.4 -/
structure AmMemory where
  vars : AmVariables := {}
  buffer : List ReceivedSegment := []
  reassembly : Bool := false
  discard : Bool := false
  prohibit : Bool := false
  pending : Bool := false
  waited : Bool := false
  delayed : List Nat := []
deriving DecidableEq

/-- A timer started for `trigger` has to be stopped: t-Reassembly with RX_Next_Status_Trigger, t-RxDiscard with RX_Next_Discard_Trigger (38.322 5.2.3.2.3). -/
def amStops (bits trigger : Nat) (v : AmVariables) (buffer : List ReceivedSegment) : Bool :=
  trigger == v.next || (trigger == (v.next + 1) % 2 ^ bits && !missingBefore buffer v.next)
    || (!v.window bits trigger && trigger != (v.next + amWindowSize bits) % 2 ^ bits)

/-- The same timer has to be started if it does not run (38.322 5.2.3.2.3 and 5.2.3.2.5). -/
def amStarts (bits : Nat) (v : AmVariables) (buffer : List ReceivedSegment) : Bool := waitsFor (2 ^ bits) v.next v.next v.nextHighest buffer

/-- `x < RX_Highest_Status or x >= RX_Next + AM_Window_Size`: a poll received with SN = x is answered without delay (38.322 5.3.4). -/
def pollDue (bits x : Nat) (v : AmVariables) : Bool := decide (after (2 ^ bits) v.next x < after (2 ^ bits) v.next v.highestStatus) || !v.window bits x

def AmMemory.trigger (r : AmMemory) : AmMemory := { r with pending := true, waited := r.waited || r.prohibit }

/-- The delayed polls whose time has come, and what has left the window. -/
def AmMemory.settle (r : AmMemory) (bits : Nat) : AmMemory :=
  let r := { r with buffer := r.buffer.filter fun s => r.vars.window bits s.sn }
  if r.delayed.any (pollDue bits · r.vars) then { r with delayed := r.delayed.filter fun x => !pollDue bits x r.vars }.trigger else r

/-- 38.322 5.2.3.2.3, without the timers. -/
def AmVariables.received (v : AmVariables) (bits x : Nat) (buffer : List ReceivedSegment) : AmVariables :=
  let m := 2 ^ bits; let v := if after m v.next x < after m v.next v.nextHighest then v else { v with nextHighest := (x + 1) % m }
  let next := firstNot m (allReceived buffer) buffer.length ((x + 1) % m)
  if !allReceived buffer x then v else { v with highestStatus := if x = v.highestStatus then next else v.highestStatus, next := if x = v.next then next else v.next }

/-- 38.322 5.2.3.2.3. -/
def AmMemory.place (r : AmMemory) (bits : Nat) (hasDiscard : Bool) (s : ReceivedSegment) : AmMemory :=
  let buffer := r.buffer ++ [s]; let v := r.vars.received bits s.sn buffer
  let on := r.reassembly && !amStops bits v.statusTrigger v buffer
  let off := r.discard && !amStops bits v.discardTrigger v buffer
  let go := amStarts bits v buffer
  let v := { v with statusTrigger := if !on && go then v.nextHighest else v.statusTrigger, discardTrigger := if hasDiscard && !off && go then v.nextHighest else v.discardTrigger }
  { r with buffer := buffer, reassembly := on || go, discard := hasDiscard && (off || go), vars := v }.settle bits

/-- 38.322 5.2.3.2.4, then the report that 5.3.4 asks for. -/
def AmMemory.expireReassembly (r : AmMemory) (bits : Nat) : AmMemory :=
  let m := 2 ^ bits; let v := { r.vars with highestStatus := firstNot m (allReceived r.buffer) r.buffer.length r.vars.statusTrigger }
  let go := waitsFor m v.next v.highestStatus v.nextHighest r.buffer
  ({ r with reassembly := go, vars := if go then { v with statusTrigger := v.nextHighest } else v }.settle bits).trigger

/-- 38.322 5.2.3.2.5, then the report that 5.3.4 asks for. -/
def AmMemory.expireDiscard (r : AmMemory) (bits : Nat) : AmMemory :=
  let m := 2 ^ bits; let v := { r.vars with next := firstNot m (allReceived r.buffer) r.buffer.length r.vars.discardTrigger }
  let v := if v.window bits v.highestStatus then v else { v with highestStatus := v.next }
  let r := { r with buffer := r.buffer.filter fun s => v.window bits s.sn }
  let go := amStarts bits v r.buffer
  ({ r with discard := go, vars := if go then { v with discardTrigger := v.nextHighest } else v }.settle bits).trigger

/-! ## Sending -/

/-- Octets of an SDU: from the first, up to but not including the second. -/
def inRanges (l : List (Nat × Nat)) (i : Nat) : Bool := l.any fun (a, b) => decide (a ≤ i ∧ i < b)
def octetsOf (l : List (Nat × Nat)) (size : Nat) : List Nat := (List.range size).filter (inRanges l)
def withoutRange (l : List (Nat × Nat)) (a b : Nat) : List (Nat × Nat) := (l.flatMap fun (x, y) => [(x, min y a), (max x b, y)]).filter fun (x, y) => x < y

/-- An RLC SDU that an entity has to send, or has sent. `sn`: only in AM. `sent`: the octets of each PDU submitted with something of it, in order. `again`: the octets considered for retransmission and not sent again yet.
`count`: RETX_COUNT, `none` before it was ever considered for retransmission. `acked`: positively acknowledged. `discardAsked`: upper layers have indicated to discard it, after something of it was submitted.
`thresholds`: the DSR-ReportingThresholds, from 1, of its DSR data indications.
From: 38.322 5.2.2.1, 38.322 5.2.3.1, 38.322 5.3.2 -/
structure OutgoingSdu where
  id : Nat
  sn : Nat := 0
  sdu : Octets
  critical : Bool := false
  thresholds : List Nat := []
  sent : List (Nat × Nat) := []
  again : List (Nat × Nat) := []
  count : Option Nat := none
  acked : Bool := false
  discardAsked : Bool := false
deriving DecidableEq

/-- Something of it was never submitted. -/
def OutgoingSdu.unsent (o : OutgoingSdu) : Bool := (List.range o.sdu.length).any fun i => !inRanges o.sent i

/-- Considers octets for retransmission, and keeps RETX_COUNT (38.322 5.3.2). -/
def OutgoingSdu.consider (o : OutgoingSdu) (l : List (Nat × Nat)) : OutgoingSdu :=
  if (octetsOf l o.sdu.length).all (inRanges o.again) then o else { o with again := o.again ++ l, count := some (match o.count with | none => 0 | some n => n + 1) }

/-- What an entity that sends holds. `highest`: the highest SN of the AMD PDUs submitted. `running`: t-PollRetransmit runs. `wanted`: a poll must be in the next AMD PDU because t-PollRetransmit has expired;
`timeMet`: because upper layers said that the condition for remaining-time-based polling is met. `former`: the SDUs that it had when it was last re-established or released.
`blindAcked`: only when its SDUs are not known, the SNs from TX_Next_Ack on that were positively acknowledged.
From: 38.322 5.2.2.1, 38.322 5.2.3.1, 38.322 5.3.3 -/
structure TxMemory where
  next : Nat := 0
  nextAck : Nat := 0
  highest : Option Nat := none
  pollSn : Nat := 0
  pduWithoutPoll : Nat := 0
  byteWithoutPoll : Nat := 0
  running : Bool := false
  wanted : Bool := false
  timeMet : Bool := false
  sdus : List OutgoingSdu := []
  former : List Octets := []
  blindAcked : List Nat := []
deriving DecidableEq

def TxMemory.change (t : TxMemory) (id : Nat) (f : OutgoingSdu → OutgoingSdu) : TxMemory := { t with sdus := t.sdus.map fun o => if o.id = id then f o else o }

/-- Its retransmission, and the transmission of what is left of it, are stopped (38.322 5.2.3.1.1). -/
def OutgoingSdu.stopped (o : OutgoingSdu) (c : EntityConfig) : Bool := c.stopReTxDiscardedSdu && o.discardAsked

/-- The SDUs with something that was never submitted: the transmission buffer, without what is stopped. -/
def TxMemory.waiting (t : TxMemory) (c : EntityConfig) : List OutgoingSdu := t.sdus.filter fun o => o.unsent && !o.stopped c
/-- The SDUs with something to submit again: the retransmission buffer, without what is stopped. -/
def TxMemory.repeating (t : TxMemory) (c : EntityConfig) : List OutgoingSdu := t.sdus.filter fun o => !o.again.isEmpty && !o.stopped c

/-- Upper layers ask to discard an SDU (38.322 5.4). When nothing of it was submitted it goes away, and in AM the SDUs after it take the SNs before theirs, so that no SN is skipped. -/
def TxMemory.drop (t : TxMemory) (c : EntityConfig) (id : Nat) : TxMemory :=
  match t.sdus.find? (·.id == id) with
  | none => t
  | some o =>
    if !o.sent.isEmpty then t.change id fun o => { o with discardAsked := true, again := if c.stopReTxDiscardedSdu then [] else o.again } else
    let m := 2 ^ c.sendBits; let later := (t.sdus.dropWhile (·.id != id)).drop 1; let before := t.sdus.takeWhile (·.id != id)
    if c.kind = .am ∧ later.all (·.sent.isEmpty) then { t with next := (t.next + m - 1) % m, sdus := before ++ later.map fun x => { x with sn := (x.sn + m - 1) % m } }
    else { t with sdus := before ++ later }

/-- What a PDU carries: octets of one SDU.
From: 38.322 3.1
Also: Data field element -/
structure CarriedOctets where
  id : Nat
  sn : Nat
  sdu : Octets
  first : Nat
  length : Nat
deriving DecidableEq

def CarriedOctets.isWhole (p : CarriedOctets) : Bool := p.first == 0 && p.length == p.sdu.length
def CarriedOctets.isLast (p : CarriedOctets) : Bool := p.first + p.length == p.sdu.length

/-- How many of the octets were never submitted before. -/
def newOctets (t : TxMemory) (p : CarriedOctets) : Nat := match t.sdus.find? (·.id == p.id) with
  | some o => ((List.range p.length).filter fun k => !inRanges o.sent (p.first + k)).length
  | none => 0

/-- The higher of two SNs submitted. All the SNs submitted at some time fit in half of the numbers, so the later one is at most half of them ahead.
TX_Next_Ack is no base for this: it goes past the highest SN submitted once all is acknowledged. -/
def higher (m : Nat) (old : Option Nat) (sn : Nat) : Nat := match old with
  | some h => if 0 < after m h sn ∧ after m h sn ≤ m / 2 then sn else h
  | none => sn

/-- The highest SN submitted, if it is not below TX_Next_Ack. -/
def highestFrom (m nextAck : Nat) (highest : Option Nat) : Option Nat := highest.filter fun h => after m nextAck h < m / 2

/-- An UMD or TMD PDU was submitted (38.322 5.2.2.1.1). -/
def TxMemory.submitUm (t : TxMemory) (bits : Nat) (p : CarriedOctets) : TxMemory :=
  let t := t.change p.id fun o => { o with sent := o.sent ++ [(p.first, p.first + p.length)] }
  if p.isLast && !p.isWhole then { t with next := (t.next + 1) % 2 ^ bits } else t

/-- An AMD PDU was submitted (38.322 5.3.3.2). Octets sent again that nothing had asked for are taken as considered for retransmission just before, with all that was sent of the SDU. -/
def TxMemory.submitAm (t : TxMemory) (bits sn : Nat) (p : Option CarriedOctets) (poll : Bool) : TxMemory :=
  let new := match p with | some p => newOctets t p | none => 0
  let t := match p with
    | none => t
    | some p => t.change p.id fun o =>
      let o := if new = 0 && o.again.isEmpty then o.consider o.sent else o
      { o with sent := o.sent ++ [(p.first, p.first + p.length)], again := withoutRange o.again p.first (p.first + p.length) }
  let high := higher (2 ^ bits) t.highest sn
  if poll then { t with highest := some high, pollSn := high, pduWithoutPoll := 0, byteWithoutPoll := 0, running := true, wanted := false, timeMet := false }
  else { t with highest := some high, pduWithoutPoll := if new = 0 then t.pduWithoutPoll else t.pduWithoutPoll + 1, byteWithoutPoll := t.byteWithoutPoll + new }

/-- What a STATUS PDU reports lost of an SDU. -/
def lostOctets (m : Nat) (nacks : List NackSet) (o : OutgoingSdu) : List (Nat × Nat) :=
  (nacks.filter (·.names m o.sn)).map fun n => let (a, b) := n.portion m o.sn; (a, min (b + 1) o.sdu.length)

/-- The STATUS PDU positively acknowledges the SDU: its SN is below ACK_SN, and no part of it is reported lost (38.322 6.2.3.10).
ACK_SN must be from TX_Next_Ack to TX_Next: another one is not about the SDUs of the window. -/
def acknowledges (m nextAck next ack : Nat) (nacks : List NackSet) (sn : Nat) : Bool :=
  decide (after m nextAck ack ≤ after m nextAck next ∧ after m nextAck sn < after m nextAck ack) && !nacks.any (·.names m sn)

/-- Whether an SDU with this SN is one that a negative acknowledgement can have retransmitted: TX_Next_Ack <= SN <= the highest SN submitted (38.322 5.3.2). -/
def wasSubmitted (m nextAck : Nat) (highest : Option Nat) (sn : Nat) : Bool := match highestFrom m nextAck highest with
  | some h => decide (after m nextAck sn ≤ after m nextAck h)
  | none => false

/-- A STATUS PDU was received (38.322 5.2.3.1.1, 5.3.2, 5.3.3.3). -/
def TxMemory.report (t : TxMemory) (c : EntityConfig) (ack : Nat) (nacks : List NackSet) : TxMemory :=
  let m := 2 ^ c.sendBits
  let sdus := t.sdus.map fun o =>
    if acknowledges m t.nextAck t.next ack nacks o.sn then { o with acked := true, again := [] } else
    let lost := lostOctets m nacks o
    if lost.isEmpty || o.acked || o.stopped c || !wasSubmitted m t.nextAck t.highest o.sn then o else o.consider lost
  let about := acknowledges m t.nextAck t.next ack nacks t.pollSn || nacks.any (·.names m t.pollSn)
  { t with sdus := sdus, running := t.running && !about, nextAck := match sdus.find? (!·.acked) with | some o => o.sn | none => t.next }

/-- The same when the SDUs are not known: TX_Next_Ack goes to the first SN that no STATUS PDU has positively acknowledged. -/
def TxMemory.reportBlind (t : TxMemory) (c : EntityConfig) (ack : Nat) (nacks : List NackSet) : TxMemory :=
  let m := 2 ^ c.sendBits; let r := t.report c ack nacks
  let now := ((List.range (after m t.nextAck ack)).map fun i => (t.nextAck + i) % m).filter (acknowledges m t.nextAck t.next ack nacks)
  let all := (t.blindAcked ++ now).eraseDups; let low := firstNot m all.contains all.length t.nextAck
  { r with nextAck := low, blindAcked := all.filter fun sn => after m low sn < m / 2 }

/-! ## An entity -/

/-- An RLC entity. `exists_`: it is established. `hidden`: nobody sees what passes between it and the upper layers. `room`: what is left of the transmission opportunity being used, in octets, if there is one.
From: 38.322 4.2.1 -/
structure Entity where
  config : EntityConfig := { kind := .am, channel := .other }
  exists_ : Bool := false
  hidden : Bool := false
  room : Option Nat := none
  tx : TxMemory := {}
  um : UmMemory := {}
  am : AmMemory := {}
deriving DecidableEq

/-- Nothing is known of what it has to send: the upper layers are unseen, and the course gives no SDU. -/
def Entity.blind (e : Entity) : Bool := e.hidden && e.tx.sdus.isEmpty && e.tx.former.isEmpty

/-- The variables of a receiving UM entity that start from the first SN received (38.322 7.1). -/
def EntityConfig.startsFromFirstSn (c : EntityConfig) : Bool := c.cast != .usual || c.channel == .mcch || c.channel == .mtch

/-- The entity just established or re-established. -/
def Entity.reset (e : Entity) (exists_ : Bool) : Entity :=
  { e with exists_ := exists_, tx := { former := e.tx.former ++ e.tx.sdus.map (·.sdu) }, um := { fresh := e.config.startsFromFirstSn }, am := {} }

/-- With the first SN, the variables that start from it get their values. The initial RX_Next_Reassembly of a multicast or broadcast entity is free, before RX_Next_Highest: unsaid, it is taken as the SN before. -/
def UmMemory.start (u : UmMemory) (c : EntityConfig) (sn : Option Nat) : UmMemory :=
  match u.fresh, sn with
  | true, some x =>
    let low := if c.cast != .usual then x else if u.chosen then u.vars.nextReassembly else (x + 2 ^ c.receiveBits - 1) % 2 ^ c.receiveBits
    { u with fresh := false, vars := { u.vars with nextReassembly := low, nextHighest := x } }
  | _, _ => u

/-- What the entity does with a received UMD or AMD PDU.
From: 38.322 5.2.2.2.1, 38.322 5.2.3.2.1 -/
inductive Fate where
  | delivered
  | discarded
  | placed
deriving DecidableEq

/-- What 38.322 5.2.2.2.2 prescribes for a UMD PDU with this SN. -/
def umFate (bits : Nat) (v : UmVariables) (sn : Option Nat) : Fate := match sn with
  | none => .delivered
  | some x => if after (2 ^ bits) (v.base bits) x < after (2 ^ bits) (v.base bits) v.nextReassembly && v.window bits x then .discarded else .placed

/-- All these byte segments of the SDU have been received before. -/
def receivedBefore (l : List ReceivedSegment) (s : ReceivedSegment) : Bool := (List.range s.data.length).all fun k => (octetOf l s.sn (s.first + k)).isSome

/-- What 38.322 5.2.3.2.2 prescribes for an AMD PDU. -/
def amFate (bits : Nat) (v : AmVariables) (l : List ReceivedSegment) (s : ReceivedSegment) : Fate := if !v.window bits s.sn || receivedBefore l s then .discarded else .placed

/-- The segment that a UMD or AMD PDU brings. -/
def DataHeader.segment (h : DataHeader) (pdu : Octets) : ReceivedSegment := ⟨h.sn.getD 0, h.so.getD 0, pdu.drop h.length, h.si == 0 || h.si == 2⟩

/-- What the entity is said to do with the PDU, or what is prescribed. -/
def fateSaid (notes : List Act) (prescribed : Fate) : Fate :=
  if notes.contains .discards then .discarded else if notes.contains .places then .placed else prescribed

/-- A valid PDU was received and is not a STATUS. -/
def Entity.data (e : Entity) (pdu : Octets) (notes : List Act) : Entity :=
  let bits := e.config.receiveBits
  if e.config.kind = .umReceiving then
    let h := umdHeader bits pdu; let u := e.um.start e.config h.sn
    if fateSaid notes (umFate bits u.vars h.sn) = .placed ∧ h.sn ≠ none then { e with um := u.place bits (h.segment pdu) } else { e with um := u }
  else
    let h := amdHeader bits pdu; let s := h.segment pdu; let r := e.am
    if fateSaid notes (amFate bits r.vars r.buffer s) = .placed then
      let r := r.place bits e.config.tRxDiscard s
      { e with am := if pollField pdu = 0 then r else if pollDue bits s.sn r.vars then r.trigger else { r with delayed := s.sn :: r.delayed } }
    else { e with am := if pollField pdu = 0 then r else r.trigger }

/-- A PDU was received. -/
def Entity.receive (e : Entity) (pdu : Octets) (notes : List Act) : Entity :=
  if e.config.kind = .tmTransmitting ∨ e.config.kind = .umTransmitting ∨ e.config.kind = .tmReceiving then e else
  let e := if e.config.kind = .umReceiving && e.config.cast != .usual && !e.exists_ && !invalidValues e.config pdu then e.reset true else e
  if !e.exists_ || reservedType e.config.kind pdu || invalidValues e.config pdu then e else
  if e.config.kind = .am ∧ dcField pdu = 0 then
    match readStatus e.config.sendBits pdu with
    | some s => { e with tx := if e.blind then e.tx.reportBlind e.config s.ack s.nacks else e.tx.report e.config s.ack s.nacks }
    | none => e
  else e.data pdu notes

def snOf (e : Entity) (pdu : Octets) : Nat := ((amdHeader e.config.sendBits pdu).sn).getD 0

/-- What a submitted PDU carries. When the course does not say it, an SDU whose octets, at the place that the header gives, are the Data field:
in AM the one with the SN of the PDU first, then any one, those with something new first. `none`: no SDU of the entity fits. -/
def Entity.carried (e : Entity) (pdu : Octets) (notes : List Act) : Option CarriedOctets :=
  let made (o : OutgoingSdu) (a n : Nat) : CarriedOctets := ⟨o.id, o.sn, o.sdu, a, n⟩
  match notes.findSome? fun | .carries id a n => some (id, a, n) | _ => none with
  | some (id, a, n) => (e.tx.sdus.find? (·.id == id)).map fun o => made o a n
  | none =>
    let h : DataHeader := match e.config.kind with
      | .am => amdHeader e.config.sendBits pdu
      | .umTransmitting => umdHeader e.config.sendBits pdu
      | _ => ⟨0, none, none, 0, 0⟩
    let data := pdu.drop h.length; let a := h.so.getD 0
    let fits (o : OutgoingSdu) : Bool := !data.isEmpty && (o.sdu.drop a).take data.length == data
    let exact (o : OutgoingSdu) : Bool := (h.si == 1 || h.si == 3) != (a + data.length == o.sdu.length)
    let fitting := (e.tx.sdus.filter fun o => fits o && !o.acked) ++ e.tx.sdus.filter fun o => fits o && o.acked
    let own := if e.config.kind = .am then fitting.filter (some ·.sn == h.sn) else []
    let new := fitting.filter fun o => o.unsent && !inRanges o.sent a
    ((own ++ new.filter exact ++ fitting.filter exact ++ new ++ fitting).head?).map fun o => made o a data.length

/-- A submitted PDU is a STATUS PDU: the course says so, or its D/C bit does and the course does not say that it carries an SDU. -/
def Entity.isStatus (e : Entity) (pdu : Octets) (notes : List Act) : Bool := e.config.kind == .am && (notes.contains .meantAsStatus || (dcField pdu == 0 && !notes.any fun | .carries .. => true | _ => false))

/-- What a cause, or a submission, does to the entity. `notes`: what is said after it. -/
def Entity.effect (e : Entity) (a : Act) (notes : List Act) : Entity :=
  let c := e.config; let bits := c.sendBits
  match a with
  | .configured c => if e.exists_ then { e with config := c } else { e with config := c, exists_ := !(c.kind == .umReceiving && c.cast != .usual), um := { fresh := c.startsFromFirstSn } }
  | .upperLayersUnseen => { e with hidden := true }
  | .establishmentAsked => e.reset true
  | .reestablishmentAsked => e.reset true
  | .releaseAsked => e.reset false
  | .sduFromAbove id sdu critical => { e with tx := { e.tx with sdus := e.tx.sdus ++ [{ id := id, sn := e.tx.next, sdu := sdu, critical := critical }], next := if c.kind = .am then (e.tx.next + 1) % 2 ^ bits else e.tx.next } }
  | .discardAsked id => { e with tx := e.tx.drop c id }
  | .retransmissionTimeMet id => { e with tx := e.tx.change id fun o => if o.sent.isEmpty || o.acked || o.stopped c then o else o.consider o.sent }
  | .pollingTimeMet _ => { e with tx := { e.tx with timeMet := true } }
  | .becomesCritical id => { e with tx := e.tx.change id fun o => { o with critical := true } }
  | .reportingThresholdMet id i => { e with tx := e.tx.change id fun o => { o with thresholds := o.thresholds ++ [i] } }
  | .retxCountResetAsked id => { e with tx := e.tx.change id fun o => { o with count := some 0 } }
  | .opportunity size => { e with room := some size }
  | .receives pdu => e.receive pdu notes
  | .expires .pollRetransmit => { e with tx := { e.tx with running := false, wanted := true } }
  | .expires .statusProhibit => { e with am := { e.am with prohibit := false } }
  | .expires .reassembly => if c.kind = .am then { e with am := e.am.expireReassembly c.receiveBits } else { e with um := e.um.expire c.receiveBits }
  | .expires .rxDiscard => { e with am := e.am.expireDiscard c.receiveBits }
  | .submits pdu =>
    if e.isStatus pdu notes then { e with am := { e.am with pending := false, waited := false, prohibit := true } } else
    if c.kind = .am then
      let t := e.tx.submitAm bits (snOf e pdu) (e.carried pdu notes) (pollField pdu == 1)
      { e with tx := if e.blind then { t with next := (t.highest.getD 0 + 1) % 2 ^ bits } else t } else
    match e.carried pdu notes with
    | some p => { e with tx := e.tx.submitUm bits p }
    | none => e
  | _ => e

def Entity.setTimer (e : Entity) (t : RlcTimer) (on : Bool) : Entity := match t with
  | .pollRetransmit => { e with tx := { e.tx with running := on } }
  | .reassembly => { e with um := { e.um with running := on }, am := { e.am with reassembly := on } }
  | .statusProhibit => { e with am := { e.am with prohibit := on } }
  | .rxDiscard => { e with am := { e.am with discard := on } }

def Entity.set (e : Entity) (q : Quantity) (n : Nat) : Entity :=
  let t := e.tx; let u := e.um; let r := e.am
  match q with
  | .txNextAck => { e with tx := { t with nextAck := n } }
  | .txNext => { e with tx := { t with next := n } }
  | .pollSn => { e with tx := { t with pollSn := n } }
  | .pduWithoutPoll => { e with tx := { t with pduWithoutPoll := n } }
  | .byteWithoutPoll => { e with tx := { t with byteWithoutPoll := n } }
  | .rxNext => { e with am := { r with vars := { r.vars with next := n } } }
  | .rxNextStatusTrigger => { e with am := { r with vars := { r.vars with statusTrigger := n } } }
  | .rxHighestStatus => { e with am := { r with vars := { r.vars with highestStatus := n } } }
  | .rxNextHighest => { e with um := { u with vars := { u.vars with nextHighest := n } }, am := { r with vars := { r.vars with nextHighest := n } } }
  | .rxNextDiscardTrigger => { e with am := { r with vars := { r.vars with discardTrigger := n } } }
  | .rxNextReassembly => { e with um := { u with vars := { u.vars with nextReassembly := n }, chosen := u.chosen || u.fresh } }
  | .rxTimerTrigger => { e with um := { u with vars := { u.vars with timerTrigger := n } } }

/-- What the course says of the inside replaces what was computed. -/
def Entity.heed (e : Entity) (a : Act) : Entity := match a with
  | .has q n => e.set q n
  | .initially q n => if e.um.fresh then e.set q n else e
  | .starts t => e.setTimer t true
  | .stops t => e.setTimer t false
  | .runs t b => e.setTimer t b
  | .exists_ b => { e with exists_ := b }
  | .retxCount id n => { e with tx := e.tx.change id fun o => { o with count := some n } }
  | .considers id a n => { e with tx := e.tx.change id fun o => o.consider [(a, a + n)] }
  | .considersNot id => { e with tx := e.tx.change id fun o => { o with again := [] } }
  | .triggersReport true => { e with am := e.am.trigger }
  | .keepsSegments sn false => { e with um := { e.um with buffer := e.um.buffer.filter (·.sn != sn) }, am := { e.am with buffer := e.am.buffer.filter (·.sn != sn) } }
  | .keepsSdu id false => { e with tx := { e.tx with sdus := e.tx.sdus.filter (·.id != id) } }
  | _ => e

/-! ## A course of events, one step at a time -/

/-- A cause, or a PDU submitted, with what is said after it, and the entity before and after.
From: none, how a course of events is cut into pieces -/
structure Beat where
  number : Nat
  before : Entity
  act : Act
  notes : List Act
  after : Entity
deriving DecidableEq

def Act.isAnchor (a : Act) : Bool := a.isCause || match a with | .submits _ => true | _ => false

/-- Each cause or submission with what follows it. What comes before the first of them is about nothing. -/
def grouped (l : List (Nat × Act)) : List (Nat × Act × List Act) :=
  (l.foldr (fun (n, a) (notes, done) => if a.isAnchor then ([], (n, a, notes) :: done) else (a :: notes, done)) ([], [])).2

def Entity.step (e : Entity) (a : Act) (notes : List Act) : Entity :=
  let e := { e with room := match a with | .submits p => e.room.map (· - p.length) | _ => none }
  let e' := notes.foldl Entity.heed (e.effect a notes)
  if notes.contains (.triggersReport false) then { e' with am := { e'.am with pending := e.am.pending, waited := e.am.waited } } else e'

def beatsFrom (e : Entity) : List (Nat × Act × List Act) → List Beat
  | [] => []
  | (n, a, notes) :: r => let e' := e.step a notes; ⟨n, e, a, notes, e'⟩ :: beatsFrom e' r

/-- Everything that happens to one entity. -/
def beatsOf (entity : String) (es : List Event) : List Beat := beatsFrom {} (grouped (es.filterMap (Act.of entity)))

/-- The entities of a course of events: those that are said to be configured. -/
def entitiesOf (es : List Event) : List String :=
  (es.filterMap fun | .inside _ _ node words _ => if words == "is configured" then some node else none | _ => none).eraseDups

/-- The situations that `f` finds in each beat, knowing the ones that come after it, with the number of the event of the beat. -/
def scan {α : Type} (f : Beat → List Beat → List α) : List Beat → List (Nat × α)
  | [] => []
  | b :: r => (f b r).map (b.number, ·) ++ scan f r

/-- The same for every entity of a course of events. All watches of NR RLC are written with it. -/
def look {α : Type} (f : Beat → List Beat → List α) (es : List Event) : List (Nat × α) := (entitiesOf es).flatMap fun e => scan f (beatsOf e es)

/-! ### Questions to a beat -/

/-- The value that the course gives to a variable after this beat. -/
def Beat.said (b : Beat) (q : Quantity) : Option Nat := (b.notes.filterMap fun | .has p n => if p = q then some n else none | _ => none).getLast?

/-- What the course says of a timer in one beat. `was`: it ran before. `stopped`: it was stopped. `started`: it was started or restarted.
From: 38.322 7.3 -/
structure TimerStory where
  was : Bool
  stopped : Bool := false
  started : Bool := false
deriving DecidableEq

/-- `none` when the course says nothing of it. `was`: whether the timer runs before the beat; one that just expired does not. -/
def Beat.timer (b : Beat) (t : RlcTimer) (was : Bool) : Option TimerStory :=
  let own := b.notes.filter fun | .starts s | .stops s | .runs s _ => s == t | _ => false
  if own.isEmpty then none else
  let runs := own.foldl (fun r a => match a with | .starts _ => true | .stops _ => false | .runs _ x => x | _ => r) was
  some ⟨was, own.contains (.stops t) || (was && !runs), own.contains (.starts t) || (!was && runs)⟩

/-- All that the course says of the timer is that it runs. If it ran before, it may have been restarted or not. -/
def Beat.onlyRuns (b : Beat) (t : RlcTimer) : Bool := b.notes.contains (.runs t true) && !b.notes.any fun a => a == .starts t || a == .stops t || a == .runs t false

/-- What is left in a reception buffer after the beat: what the entity keeps, or is said to keep. -/
def Beat.left (b : Beat) (old new : List ReceivedSegment) : List ReceivedSegment := old.filter fun s => new.contains s || b.notes.contains (.keepsSegments s.sn true)

/-- The SDUs delivered to upper layers in this beat. -/
def Beat.delivered (b : Beat) : List Octets := b.notes.filterMap fun | .delivers s => some s | _ => none

/-- The beats that follow, up to the next time the entity is established, re-established or released. -/
def sameLife (r : List Beat) : List Beat := r.takeWhile fun b => b.act != .establishmentAsked && b.act != .reestablishmentAsked && b.act != .releaseAsked

/-- The PDUs submitted under a transmission opportunity, which are the beats up to the next cause. -/
def underIt (r : List Beat) : List Beat := r.takeWhile fun b => !b.act.isCause

def Beat.pdu? (b : Beat) : Option Octets := match b.act with | .submits p => some p | _ => none
def Beat.sendsStatus (b : Beat) : Bool := match b.act with | .submits p => b.before.isStatus p b.notes | _ => false
/-- An AMD, UMD or TMD PDU submitted. -/
def Beat.dataPdu? (b : Beat) : Option Octets := match b.act with | .submits p => if b.before.isStatus p b.notes then none else some p | _ => none
def Beat.carried (b : Beat) : Option CarriedOctets := b.dataPdu?.bind (b.before.carried · b.notes)

/-- The only thing a watch does once the situations are found: a situation for each beat that gives one. -/
def one {α : Type} (f : Beat → Option α) (b : Beat) (_ : List Beat) : List α := (f b).toList

end FiveG.NrRlc
