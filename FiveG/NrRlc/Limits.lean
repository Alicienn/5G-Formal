import FiveG.NrRlc.Handling
import FiveG.NrRlc.Unacknowledged
import FiveG.NrRlc.AcknowledgedReceiving
import FiveG.NrRlc.AcknowledgedSending

/-! What an entity does only when 38.322 gives a reason for it: deliver, indicate, start and stop a timer, change a variable, forget what it has. -/
namespace FiveG.NrRlc

/-- The entity just after the event, if it does what 38.322 prescribes. What the course says about the place of a received PDU, or the content of a submitted one, is taken as it is. -/
def Beat.prescribed (b : Beat) : Entity := b.before.effect b.act b.notes b.as_

/-- The course starts, or the entity is established, re-established or released: other rules tell what happens then. -/
def Beat.setsUp (b : Beat) : Bool := b.newLife || match b.act with | .configured _ | .upperLayersUnseen => true | _ => false

/-! ## Delivery to upper layers -/

/-- An RLC SDU delivered to upper layers. `owed`: the RLC SDUs that the entity has reassembled from all their bytes since it was last established or re-established, or in TM received, and not delivered before.
From: 38.322 4.2.1.1.3, 38.322 4.2.1.2.3, 38.322 4.2.1.3.3 -/
structure DeliveredSdu where
  owed : List Octets
  sdu : Octets
deriving DecidableEq

def Beat.deliveredSdus (b : Beat) : List DeliveredSdu :=
  if b.delivered.isEmpty || b.before.config.kind == .tmTransmitting || b.before.config.kind == .umTransmitting then [] else
  let new := match b.act with | .receives p => b.before.completes p b.notes | _ => []
  let rec go (owed : List Octets) : List Octets → List DeliveredSdu
    | [] => []
    | s :: r => ⟨owed, s⟩ :: go (owed.erase s) r
  go (if b.newLife then [] else new ++ b.before.owed) b.delivered

/-- An entity delivers to upper layers only RLC SDUs that it has whole: reassembled from bytes that are all in its reception buffer, or the TMD PDU just received, and each one once.
Bytes never received do not count, nor those discarded: in a PDU outside of the window, at an expiry, at a re-establishment. -/
abbrev deliversOnlyWhole : Rule DeliveredSdu where
  sources := [⟨"38.322", "4.2.1.1.3"⟩, ⟨"38.322", "4.2.1.2.3"⟩, ⟨"38.322", "4.2.1.3.3"⟩, ⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.1.2"⟩]
  strength := .must
  actors := ["receiving TM RLC entity", "receiving UM RLC entity", "receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.sdu ∈ x.owed
  respected := ⟨[[1, 2, 3], [7]], [1, 2, 3]⟩
  broken := ⟨[[7]], [1, 2, 3]⟩
  respected_ok := by decide
  broken_ok := by decide
def deliversOnlyWhole.watch : Watch deliversOnlyWhole where read := look fun b _ => b.deliveredSdus

/-! ## Indications to upper layers -/

/-- An AM entity indicates to upper layers the successful delivery of an RLC SDU. `sn`: its SN, `none` when the entity has no such SDU. `acked`: it was positively acknowledged before. `nextAck`, `next`: TX_Next_Ack and TX_Next before.
`status`: ACK_SN and the sets of the STATUS PDU just received, if one was.
From: 38.322 5.2.3.1.1 -/
structure IndicatedSdu where
  snBits : Nat := 12
  sn : Option Nat
  acked : Bool
  nextAck : Nat
  next : Nat
  status : Option (Nat × List NackSet)
deriving DecidableEq

/-- No situation when the SDUs are not known, nor for an SDU given before the last re-establishment, of which nothing is known any more. -/
def Beat.indicatedSdus (b : Beat) : List IndicatedSdu :=
  let c := b.before.config; let t := b.before.tx; let m := 2 ^ c.sendBits
  if c.kind != .am || b.before.blind then [] else b.notes.filterMap fun
    | .indicatesDelivery id => match t.sdus.place id with
      | some p => some ⟨c.sendBits, some (t.sdus.snAt m t.next p), (t.sdus.at_ p).any (·.acked), t.nextAck, t.reach m, b.statusRead.map fun s => (s.ack, s.nacks)⟩
      | none => if b.before.hidden || !t.former.isEmpty then none else some ⟨c.sendBits, none, false, t.nextAck, t.reach m, none⟩
    | _ => none

/-- The entity indicates the successful delivery only of an RLC SDU for which it has a positive acknowledgement: by this STATUS PDU, or by an earlier one.
A STATUS PDU acknowledges no RLC SDU that it names with NACK_SN or a NACK range, wholly or in part, and none from ACK_SN on. -/
abbrev indicatesOnlyDelivered : Rule IndicatedSdu where
  sources := [⟨"38.322", "5.2.3.1.1"⟩, ⟨"38.322", "6.2.3.10"⟩, ⟨"38.322", "4.3.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.acked = true ∨ ∃ sn ∈ x.sn, ∃ s ∈ x.status, acknowledges (2 ^ x.snBits) x.nextAck x.next s.1 s.2 sn = true
  respected := { sn := some 6, acked := false, nextAck := 4, next := 8, status := some (7, [{ sn := 5 }]) }
  broken := { sn := some 5, acked := false, nextAck := 4, next := 8, status := some (7, [{ sn := 5 }]) }
  respected_ok := by decide
  broken_ok := by decide
def indicatesOnlyDelivered.watch : Watch indicatesOnlyDelivered where read := look fun b _ => b.indicatedSdus

/-- An AM entity indicates to upper layers that max retransmission has been reached. `threshold`: maxRetxThreshold. `highestCount`: the highest RETX_COUNT of its RLC SDUs, just before what it then does or after.
From: 38.322 5.3.2 -/
structure MaxRetxIndicated where
  threshold : Nat
  highestCount : Nat
deriving DecidableEq

/-- No situation when the SDUs are not known, nor when t-PollRetransmit expires and the course does not say which SDU is considered. -/
def Beat.maxRetxIndicated (b : Beat) : Option MaxRetxIndicated :=
  let c := b.before.config
  if !b.notes.contains .indicatesMaxRetransmission || c.kind != .am || b.before.blind || b.newLife then none else
  if b.act == .expires .pollRetransmit && !b.notes.any (fun | .considers .. => true | _ => false) then none else
  let highest (l : List OutgoingSdu) : Nat := l.foldl (fun n o => max n (o.count.getD 0)) 0
  some ⟨c.maxRetxThreshold, max (highest b.before.tx.sdus.toList) (highest b.after.tx.sdus.toList)⟩

/-- It indicates it only if the RETX_COUNT of an RLC SDU has reached maxRetxThreshold. -/
abbrev indicatesMaxRetxOnlyThen : Rule MaxRetxIndicated where
  sources := [⟨"38.322", "5.3.2"⟩, ⟨"38.322", "7.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.threshold ≤ x.highestCount
  respected := ⟨4, 4⟩
  broken := ⟨4, 3⟩
  respected_ok := by decide
  broken_ok := by decide
def indicatesMaxRetxOnlyThen.watch : Watch indicatesMaxRetxOnlyThen where read := look (one Beat.maxRetxIndicated)

/-! ## Timers -/

/-- What can make an entity start or stop a timer.
`acknowledgesPoll`: a STATUS PDU received has a positive or negative acknowledgement for the RLC SDU with SN = POLL_SN. `pollDone`: stopReTxDiscardedSDU is configured, and all RLC SDUs up to POLL_SN were positively acknowledged or indicated as discarded.
From: 38.322 5.2.2.2, 38.322 5.2.3.2, 38.322 5.3.3, 38.322 5.3.4 -/
inductive TimerOccasion where
  | pollSubmitted
  | statusSubmitted
  | pduPlaced
  | itExpired
  | acknowledgesPoll
  | pollDone
deriving DecidableEq

/-- An entity starts or stops one of its timers. `occasions`: all that holds then.
From: 38.322 7.3 -/
structure TimerChange where
  timer : RlcTimer
  started : Bool
  stopped : Bool
  occasions : List TimerOccasion
deriving DecidableEq

/-- All RLC SDUs up to POLL_SN were positively acknowledged or indicated as discarded. -/
def TxMemory.pollDone (t : TxMemory) (m : Nat) : Bool := match t.sdus.firstIn t.sdus.awaiting fun o => !o.discardAsked with
  | some p => decide (after m t.nextAck t.pollSn < after m t.nextAck (t.sdus.snAt m t.next p))
  | none => true

/-- A STATUS PDU is also about POLL_SN when this one is below TX_Next_Ack: it was positively acknowledged. -/
def Beat.timerOccasions (b : Beat) (t : RlcTimer) : List TimerOccasion :=
  let c := b.before.config; let s := b.before.tx; let m := 2 ^ c.sendBits
  let polls := c.kind = .am ∧ b.dataPdu?.any (pollField · == 1) = true
  let about := b.statusRead.any fun x => acknowledges m s.nextAck (s.reach m) x.ack x.nacks s.pollSn || x.nacks.any (·.names m s.pollSn) || m / 2 ≤ FiveG.NrRlc.after m s.nextAck s.pollSn
  (if polls then [.pollSubmitted] else []) ++ (if b.sendsStatus then [.statusSubmitted] else []) ++ (if b.placedUmd.isSome || b.placedAmd.isSome then [.pduPlaced] else [])
    ++ (if b.act = .expires t then [.itExpired] else []) ++ (if about then [.acknowledgesPoll] else []) ++ if c.stopReTxDiscardedSdu && (b.after.tx.pollDone m || s.pollDone m) then [.pollDone] else []

def Beat.timerChanges (b : Beat) : List TimerChange :=
  if b.setsUp then [] else RlcTimer.all.filterMap fun t => match b.timer t (b.running t) with
    | some s =>
      -- when its SDUs are not known, nothing tells whether all were acknowledged or discarded
      if !(s.started || s.stopped) || (t == .pollRetransmit && b.before.blind && b.before.config.stopReTxDiscardedSdu) then none else some ⟨t, s.started, s.stopped, b.timerOccasions t⟩
    | none => none

/-- A timer is started only where 38.322 says so: t-PollRetransmit when an AMD PDU with a poll is submitted; t-Reassembly and t-RxDiscard when a PDU is placed in the reception buffer, or again when they expire; t-StatusProhibit when a STATUS PDU is submitted. -/
abbrev timersStartOnOccasion : Rule TimerChange where
  sources := [⟨"38.322", "5.3.3.2"⟩, ⟨"38.322", "5.2.2.2.1"⟩, ⟨"38.322", "5.2.3.2.1"⟩, ⟨"38.322", "5.3.4"⟩, ⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["AM RLC entity", "receiving UM RLC entity"]
  applies x := x.started = true
  demands x := (x.timer = .pollRetransmit → .pollSubmitted ∈ x.occasions) ∧ (x.timer = .statusProhibit → .statusSubmitted ∈ x.occasions) ∧
    (x.timer = .reassembly ∨ x.timer = .rxDiscard → .pduPlaced ∈ x.occasions ∨ .itExpired ∈ x.occasions)
  respected := ⟨.pollRetransmit, true, false, [.pollSubmitted]⟩
  broken := ⟨.statusProhibit, true, false, [.pduPlaced]⟩
  respected_ok := by decide
  broken_ok := by decide
def timersStartOnOccasion.watch : Watch timersStartOnOccasion where read := look fun b _ => b.timerChanges

/-- While the entity is neither re-established nor released, a timer that runs is stopped only where 38.322 says so: t-PollRetransmit when a STATUS PDU acknowledges, positively or negatively, the RLC SDU with SN = POLL_SN,
or, with stopReTxDiscardedSDU, when all RLC SDUs up to POLL_SN were acknowledged or are to be discarded; t-Reassembly and t-RxDiscard when a PDU is placed in the reception buffer; t-StatusProhibit never. A timer that is restarted is not stopped. -/
abbrev timersStopOnOccasion : Rule TimerChange where
  sources := [⟨"38.322", "5.3.3.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩, ⟨"38.322", "5.2.3.2.1"⟩, ⟨"38.322", "5.3.4"⟩, ⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["AM RLC entity", "receiving UM RLC entity"]
  applies x := x.stopped = true ∧ .itExpired ∉ x.occasions ∧ (x.started = false ∨ x.timer = .reassembly ∨ x.timer = .rxDiscard)
  demands x := x.timer ≠ .statusProhibit ∧ (x.timer = .pollRetransmit → .acknowledgesPoll ∈ x.occasions ∨ .pollDone ∈ x.occasions) ∧
    (x.timer = .reassembly ∨ x.timer = .rxDiscard → .pduPlaced ∈ x.occasions)
  respected := ⟨.pollRetransmit, false, true, [.acknowledgesPoll]⟩
  broken := ⟨.pollRetransmit, false, true, []⟩
  respected_ok := by decide
  broken_ok := by decide
def timersStopOnOccasion.watch : Watch timersStopOnOccasion where read := look fun b _ => b.timerChanges

/-! ## Variables and counters -/

/-- The value of a variable or counter that a course gives after an event. `before`: its value before. `prescribed`: the one that the procedures of clause 5 give it because of this event; the same as `before` when none of them speaks of it.
From: 38.322 7.1, 38.322 5 -/
structure VariableAfter where
  quantity : Quantity
  before : Nat
  prescribed : Nat
  after_ : Nat
deriving DecidableEq

def Entity.value (e : Entity) (q : Quantity) : Nat :=
  let um := e.config.kind == .umReceiving
  match q with
  | .txNextAck => e.tx.nextAck
  | .txNext => e.tx.next
  | .pollSn => e.tx.pollSn
  | .pduWithoutPoll => e.tx.pduWithoutPoll
  | .byteWithoutPoll => e.tx.byteWithoutPoll
  | .rxNext => e.am.vars.next
  | .rxNextStatusTrigger => e.am.vars.statusTrigger
  | .rxHighestStatus => e.am.vars.highestStatus
  | .rxNextHighest => if um then e.um.vars.nextHighest else e.am.vars.nextHighest
  | .rxNextDiscardTrigger => e.am.vars.discardTrigger
  | .rxNextReassembly => e.um.vars.nextReassembly
  | .rxTimerTrigger => e.um.vars.timerTrigger

/-- Not for a value of before the entity has one: 38.322 gives no initial value to the variables of the timers, and leaves the one of RX_Next_Reassembly free for MCCH and MTCH. Nor for TX_Next when the SDUs are not known. -/
def Beat.variablesAfter (b : Beat) : List VariableAfter :=
  if b.setsUp || !b.before.exists_ then [] else Quantity.all.filterMap fun q => (b.said q).bind fun n =>
    let old := b.before.value q
    if (q = .txNext ∧ b.before.blind = true) ∨ (b.before.um.fresh = true ∧ b.before.config.kind = .umReceiving) ∨
      (q = .rxNextReassembly ∧ b.before.config.cast = .usual ∧ b.before.config.startsFromFirstSn = true ∧ b.before.um.chosen = false) ∨
      (old = 0 ∧ (q = .rxNextStatusTrigger ∨ q = .rxNextDiscardTrigger ∨ q = .rxTimerTrigger)) then none else some ⟨q, old, b.prescribed.value q, n⟩

/-- A state variable or a counter is updated only by the events for which 38.322 updates it: after any other, it holds the value that it had. -/
abbrev variablesKept : Rule VariableAfter where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["AM RLC entity", "UM RLC entity"]
  applies x := x.prescribed = x.before
  demands x := x.after_ = x.before
  respected := ⟨.txNextAck, 4, 4, 4⟩
  broken := ⟨.txNextAck, 4, 4, 5⟩
  respected_ok := by decide
  broken_ok := by decide
def variablesKept.watch : Watch variablesKept where read := look fun b _ => b.variablesAfter

/-- The RETX_COUNT of an RLC SDU that a course gives after an event. `before`: its value before. `prescribed`: the one that 5.3.2, or a reset asked by upper layers, gives it because of this event.
From: 38.322 5.3.2, 38.322 7.1 -/
structure CountAfter where
  before : Nat
  prescribed : Nat
  after_ : Nat
deriving DecidableEq

def Beat.countsAfter (b : Beat) : List CountAfter := if b.before.config.kind != .am || b.setsUp then [] else b.notes.filterMap fun
  | .retxCount id n => (b.before.tx.sdus.find id).bind fun o =>
    let said := b.notes.filterMap fun | .considers i a k => if i = id then some (a, a + k) else none | _ => none
    (b.prescribed.tx.sdus.find id).map fun p => ⟨o.count.getD 0, ((if said.isEmpty then p else p.consider said).count).getD 0, n⟩
  | _ => none

/-- RETX_COUNT is not incremented when what is considered for retransmission was pending for it already, nor by any event that has nothing considered for retransmission. -/
abbrev countKept : Rule CountAfter where
  sources := [⟨"38.322", "5.3.2"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.prescribed = x.before
  demands x := x.after_ = x.before
  respected := ⟨2, 2, 2⟩
  broken := ⟨2, 2, 3⟩
  respected_ok := by decide
  broken_ok := by decide
def countKept.watch : Watch countKept where read := look fun b _ => b.countsAfter

/-! ## What an entity has to keep -/

/-- What an entity that receives has, after an event, of an RLC SDU not whole yet, in its reception buffer. `toDiscard`: 38.322 has it discarded because of this event. `lost`: the entity finds that something of the SDU was lost. `kept`: it still has it.
From: 38.322 5.2.2.2, 38.322 5.2.3.2 -/
structure PartlyReceivedSdu where
  sn : Nat
  toDiscard : Bool
  lost : Bool
  kept : Bool
deriving DecidableEq

def Beat.partlyReceived (b : Beat) : List PartlyReceivedSdu :=
  let c := b.before.config
  if b.setsUp || (c.kind != .umReceiving && c.kind != .am) then [] else b.notes.filterMap fun
    | .keepsSegments sn k =>
      let old := if c.kind = .am then b.before.am.buffer else b.before.um.buffer
      let new := match b.placedAmd, b.placedUmd with | some x, _ => x.buffer | _, some x => x.buffer | _, _ => old
      let left := if c.kind = .am then b.prescribed.am.buffer else b.prescribed.um.buffer
      let gone := b.notes.any fun | .detectsLoss l => l.contains sn | _ => false
      if new.any (·.sn == sn) && !allReceived new sn then some ⟨sn, !left.any (·.sn == sn), gone, k⟩ else none
    | _ => none

/-- An entity keeps the segments placed in its reception buffer until their RLC SDU is reassembled, unless 38.322 has them discarded, or, in UM, something of the SDU was lost. -/
abbrev keepsPartlyReceived : Rule PartlyReceivedSdu where
  sources := [⟨"38.322", "5.2.2.2.1"⟩, ⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "4.2.1.2.3"⟩]
  strength := .must
  actors := ["receiving UM RLC entity", "receiving side of an AM RLC entity"]
  applies x := x.toDiscard = false ∧ x.lost = false
  demands x := x.kept = true
  respected := ⟨4, false, false, true⟩
  broken := ⟨4, false, false, false⟩
  respected_ok := by decide
  broken_ok := by decide
def keepsPartlyReceived.watch : Watch keepsPartlyReceived where read := look fun b _ => b.partlyReceived

/-- An RLC SDU given by upper layers, when a course says whether the entity still has it. `sentWhole`: all of it was submitted. `acked`: it was positively acknowledged. `discardAsked`: upper layers have indicated to discard it.
From: 38.322 4.2.1.1.2, 38.322 4.2.1.2.2, 38.322 4.2.1.3.2 -/
structure SduToSend where
  kind : EntityKind
  sentWhole : Bool
  acked : Bool
  discardAsked : Bool
  kept : Bool
deriving DecidableEq

def Beat.sdusToSend (b : Beat) : List SduToSend := if b.setsUp then [] else b.notes.filterMap fun
  | .keepsSdu id k => match b.prescribed.tx.sdus.find id, b.before.tx.sdus.find id with
    | some o, _ => some ⟨b.before.config.kind, !o.unsent, o.acked, o.discardAsked || b.act == .discardAsked id, k⟩
    | none, some o => some ⟨b.before.config.kind, !o.unsent, o.acked, true, k⟩
    | _, _ => none
  | _ => none

/-- An entity discards no RLC SDU that it still has to transmit, or in AM may have to retransmit, unless upper layers indicate it. -/
abbrev keepsSdusToSend : Rule SduToSend where
  sources := [⟨"38.322", "5.4"⟩, ⟨"38.322", "4.2.1.2.2"⟩, ⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := x.kind ≠ .tmTransmitting ∧ x.discardAsked = false ∧ x.acked = false ∧ (x.kind = .am ∨ x.sentWhole = false)
  demands x := x.kept = true
  respected := ⟨.am, true, false, false, true⟩
  broken := ⟨.am, true, false, false, false⟩
  respected_ok := by decide
  broken_ok := by decide
def keepsSdusToSend.watch : Watch keepsSdusToSend where read := look fun b _ => b.sdusToSend

end FiveG.NrRlc
