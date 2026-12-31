import FiveG.NrRlc.Limits
import FiveG.NrRlc.Transparent
import FiveG.NrRlc.Reporting

/-! What the conditions of 38.322 exclude: to cut an RLC SDU that fits, to consider for retransmission or to discard an RLC SDU that the condition leaves out, to report without a trigger, to reassemble in transparent mode.
`Limits.lean` has the same kind of rules for deliveries, indications, timers and variables.

No rule objects to a poll outside of the cases of 5.3.3.2: they say when a poll has to be there, and 5.3.3.1 lets an AM entity poll its peer to get a report, without a restriction (`mayPoll`, 38.322/23). -/
namespace FiveG.NrRlc

/-! ## Segmentation only when needed -/

/-- What an entity cuts, or not, when it makes a UMD or AMD PDU. `left`: the octets from the first one that the PDU carries to the end of what the entity has to send in one piece: the rest of the SDU for a first transmission, the rest of the SDU or segment to send again for a retransmission.
`header`: the length of the header that a PDU with all of `left` would have. `room`: the octets left in the transmission opportunity. `taken`: how many octets of `left` the PDU carries.
From: 38.322 4.2.1, 38.322 4.2.1.2.2, 38.322 4.2.1.3.2, 38.322 5.3.2 -/
structure CutChoice where
  kind : EntityKind
  isRepeat : Bool
  room : Nat
  header : Nat
  left : Nat
  taken : Nat
deriving DecidableEq

/-- The length of the header with this first octet, for a PDU that has all the SDU or not: an SDU that is whole has no SN in UM, and only what does not start the SDU has an SO. -/
def headerLength (c : EntityConfig) (first : Nat) (isWhole : Bool) : Nat :=
  let so := if first = 0 then 0 else 2
  if c.kind = .am then (if c.sendBits = 12 then 2 else 3) + so else if isWhole then 1 else (if c.sendBits = 6 then 1 else 2) + so

/-- For a retransmission, a piece ends where a PDU submitted before ended, or where what is considered for retransmission ends. For a first transmission, only at the end of the SDU, or before octets that went first. -/
def Beat.cutChoice (b : Beat) : Option CutChoice := match b.submittedData, b.carried, b.before.room with
  | some x, some p, some room =>
    let stop := p.first + p.length
    let ends : List Nat := match b.before.tx.sdus.find p.id with
      | some o => if x.isNew then o.sent.map (·.1) else o.sent.map (·.2) ++ o.again.map (·.2)
      | none => []
    let last := (ends.filter (stop ≤ ·)).foldl min p.sdu.length
    some ⟨x.kind, !x.isNew, room, headerLength b.before.config p.first (p.first == 0 && last == p.sdu.length), last - p.first, p.length⟩
  | _, _, _ => none

/-- An entity segments an RLC SDU only if needed: what fits in the transmission opportunity, header included, is not cut. -/
abbrev segmentsOnlyIfNeeded : Rule CutChoice where
  sources := [⟨"38.322", "4.2.1"⟩, ⟨"38.322", "4.2.1.2.2"⟩, ⟨"38.322", "4.2.1.3.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := (x.kind = .umTransmitting ∨ x.kind = .am) ∧ x.isRepeat = false ∧ x.header + x.left ≤ x.room
  demands x := x.taken = x.left
  respected := ⟨.umTransmitting, false, 21, 1, 20, 20⟩
  broken := ⟨.umTransmitting, false, 21, 1, 20, 8⟩
  respected_ok := by decide
  broken_ok := by decide
def segmentsOnlyIfNeeded.watch : Watch segmentsOnlyIfNeeded where read := look (one Beat.cutChoice)

/-- Nor does an AM entity segment an RLC SDU, or cut again a segment, that it sends again and that fits. -/
abbrev segmentsAgainOnlyIfNeeded : Rule CutChoice where
  sources := [⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.kind = .am ∧ x.isRepeat = true ∧ x.header + x.left ≤ x.room
  demands x := x.taken = x.left
  respected := ⟨.am, true, 22, 2, 20, 20⟩
  broken := ⟨.am, true, 22, 2, 20, 8⟩
  respected_ok := by decide
  broken_ok := by decide
def segmentsAgainOnlyIfNeeded.watch : Watch segmentsAgainOnlyIfNeeded where read := look (one Beat.cutChoice)

/-! ## Retransmission only of what the conditions name -/

/-- After this beat, an SDU can be considered for retransmission for a reason of its own. -/
def Beat.mayReconsider (b : Beat) : Bool := b.newLife || b.statusRead.isSome || match b.act with | .retransmissionTimeMet _ | .expires .pollRetransmit => true | _ => false

/-- The beats after a cause, up to the next that can have an SDU considered for retransmission. -/
def untilReconsidered (r : List Beat) : List Beat := r.takeWhile (!·.mayReconsider)

/-- The SDUs of which octets are submitted again although nothing had them pending for retransmission. -/
def repeatedUnasked (w : List Beat) : List Nat := w.filterMap fun x => x.carried.bind fun p =>
  if newOctets x.before.tx p == 0 && (x.before.tx.sdus.find p.id).any (fun o => (List.range p.length).all fun k => !inRanges o.again (p.first + k)) then some p.id else none

/-- A transmission opportunity ends with room for a segment. -/
def leavesRoom : List Beat → Bool
  | [] => false
  | x :: r => (match x.act with | .opportunity _ => decide (6 ≤ (((underIt r).getLast?.getD x).after.room).getD 0) | _ => false) || leavesRoom r

/-- Whether the entity considers an SDU for retransmission because of this very beat: the course says it, or shows the SDU sent again before any other reason can come.
It shows that it does not when it says so, or when an opportunity had room left and was not used for it. `none`: nothing shows it. -/
def consideredFor (id : Nat) (b : Beat) (r : List Beat) : Option Bool :=
  match b.notes.findSome? fun | .considers i .. => if i = id then some true else none | .considersNot i => if i = id then some false else none | _ => none with
  | some x => some x
  | none => let w := untilReconsidered r; if (repeatedUnasked w).contains id then some true else if leavesRoom w then some false else none

/-- All the SDUs that the sets of a STATUS PDU name, positively acknowledged before or not. -/
def nackedAny (b : Beat) (r : List Beat) : List NackedSdu := match b.statusRead with
  | some s =>
    let c := b.before.config; let t := b.before.tx; let m := 2 ^ c.sendBits
    let named := (s.nacks.flatMap fun n => (List.range (n.range.getD 1)).flatMap fun i => t.sdus.withSn m t.next ((n.sn + i) % m)).eraseDups
    named.filterMap fun p => (t.sdus.at_ p).bind fun o =>
      (consideredFor o.id b r).map fun x => ⟨c.sendBits, t.sdus.snAt m t.next p, t.nextAck, highestFrom m t.nextAck t.highest, c.stopReTxDiscardedSdu, o.discardAsked, x⟩
  | none => []

/-- A negative acknowledgement has nothing considered for retransmission when its SN is below TX_Next_Ack, or above the highest SN submitted. -/
abbrev nackOutsideIgnored : Rule NackedSdu where
  sources := [⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := ∀ h ∈ x.highest, after (2 ^ x.snBits) x.nextAck h < after (2 ^ x.snBits) x.nextAck x.sn
  demands x := x.considered = false
  respected := { sn := 7, nextAck := 4, highest := some 6, stopConfigured := false, discardAsked := false, considered := false }
  broken := { sn := 3, nextAck := 4, highest := some 6, stopConfigured := false, discardAsked := false, considered := true }
  respected_ok := by decide
  broken_ok := by decide
def nackOutsideIgnored.watch : Watch nackOutsideIgnored where read := look nackedAny

def timeMetAny (b : Beat) (r : List Beat) : List TimeMetSdu := match b.act with
  | .retransmissionTimeMet id => (b.before.tx.sdus.find id).toList.filterMap fun o => (consideredFor id b r).map fun x => ⟨!o.sent.isEmpty, o.acked, o.stopped b.before.config, x⟩
  | _ => []

/-- The indication of upper layers that the remaining time of an RLC SDU is short has nothing considered for retransmission when nothing of the SDU was submitted, or when it was positively acknowledged. -/
abbrev timeMetElseIgnored : Rule TimeMetSdu where
  sources := [⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.submitted = false ∨ x.acked = true
  demands x := x.considered = false
  respected := ⟨false, false, false, false⟩
  broken := ⟨true, true, false, true⟩
  respected_ok := by decide
  broken_ok := by decide
def timeMetElseIgnored.watch : Watch timeMetElseIgnored where read := look timeMetAny

/-- An expiry of t-PollRetransmit, where `considered` has only the SDUs considered because of it, and not those that were pending for retransmission already and are sent after it. -/
def pollExpiryAlone (b : Beat) (r : List Beat) : List PollExpiry := (pollExpiry b r).map fun x =>
  let t := b.before.tx; let w := untilReconsidered r
  let ids := (b.notes.filterMap fun | .considers i .. => some i | _ => none) ++ repeatedUnasked w
  let sns := ids.eraseDups.filterMap fun i => (t.sdus.place i).map (t.sdus.snAt (2 ^ b.before.config.sendBits) t.next)
  { x with considered := if sns ≠ [] then some sns else if leavesRoom w || b.notes.any (fun | .considersNot _ => true | _ => false) then some [] else none }

/-- At the expiry of t-PollRetransmit, the entity considers no RLC SDU for retransmission because of it while it has something new to transmit that the transmitting window lets go: its buffers are then not empty, and new data can be sent.
Without anything new to transmit, but with something to send again, the text can be read both ways (38.322/6), and the rule is silent. -/
abbrev pollExpiryElseConsidersNone : Rule PollExpiry where
  sources := [⟨"38.322", "5.3.3.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.waiting ≠ [] ∧ x.stalled = false ∧ x.considered ≠ none
  demands x := x.considered = some []
  respected := { nextAck := 4, waiting := [7], repeating := [], highestSubmitted := some 6, notAcked := [4], considered := some [], nextPoll := some true }
  broken := { nextAck := 4, waiting := [7], repeating := [], highestSubmitted := some 6, notAcked := [4, 6], considered := some [6], nextPoll := some true }
  respected_ok := by decide
  broken_ok := by decide
def pollExpiryElseConsidersNone.watch : Watch pollExpiryElseConsidersNone where read := look pollExpiryAlone

/-! ## Discard only of what was not submitted -/

/-- An RLC SDU of a UM or AM entity that upper layers indicate to discard. `submitted`: it, or a segment of it, was submitted before. `sentWhole`: all of it was. `acked`: it was positively acknowledged. `kept`: the entity does not discard it because of the indication.
From: 38.322 5.4 -/
structure DiscardIndication where
  kind : EntityKind
  submitted : Bool
  sentWhole : Bool
  acked : Bool
  kept : Bool
deriving DecidableEq

/-- The course says what became of the SDU; or it shows that it is kept, by a later PDU with something of it, or that it is not, when an SDU that came after it is transmitted while a part of it is still to be.
The last sign says nothing when stopReTxDiscardedSDU is configured, which stops the transmission of that part. -/
def discardIndications (b : Beat) (r : List Beat) : List DiscardIndication := match b.act with
  | .discardAsked id =>
    let c := b.before.config; let s := b.before.tx.sdus
    let said := b.notes.findSome? fun | .keepsSdu i x => if i = id then some x else none | _ => none
    (s.find id).toList.filterMap fun o =>
      let shown := inLife (fun x _ => x.carried.bind fun p => if p.id == id then some true else
        if o.unsent && !(c.kind == .am && c.stopReTxDiscardedSdu) && newOctets x.before.tx p != 0 && decide ((s.place id).getD 0 < (x.before.tx.sdus.place p.id).getD 0) then some false else none) r
      (said <|> shown).map fun k => ⟨c.kind, !o.sent.isEmpty, !o.unsent, o.acked, k⟩
  | _ => []

/-- An RLC SDU is not discarded on the indication of upper layers once it, or a segment of it, has been submitted. A UM entity that has submitted all of it, and an AM entity that has its positive acknowledgement, have no more use for it. -/
abbrev submittedNotDiscarded : Rule DiscardIndication where
  sources := [⟨"38.322", "5.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity", "transmitting UM RLC entity"]
  applies x := x.submitted = true ∧ ((x.kind = .am ∧ x.acked = false) ∨ (x.kind = .umTransmitting ∧ x.sentWhole = false))
  demands x := x.kept = true
  respected := ⟨.am, true, true, false, true⟩
  broken := ⟨.umTransmitting, true, false, false, false⟩
  respected_ok := by decide
  broken_ok := by decide
def submittedNotDiscarded.watch : Watch submittedNotDiscarded where read := look discardIndications

/-! ## A STATUS PDU only for a report that was triggered -/

/-- A STATUS PDU submitted by an AM entity. `triggered`: something has triggered a STATUS report since the STATUS PDU before it, or since the entity was established or re-established.
From: 38.322 5.3.4 -/
structure StatusOrigin where
  triggered : Bool
deriving DecidableEq

/-- `quiet`: since the last STATUS PDU, nothing has triggered a report for sure. The list of triggers of 5.3.4 is open, so this takes that nothing happened but opportunities, or that the course denies a trigger each time. -/
def Beat.staysQuiet (b : Beat) (quiet : Bool) : Bool :=
  if b.newLife || b.sendsStatus then true else match b.act with
  | .configured _ | .upperLayersUnseen | .opportunity _ | .submits _ => quiet
  | _ => quiet && b.notes.contains (.triggersReport false)

def statusOrigins (quiet : Bool) : List Beat → List (Nat × StatusOrigin)
  | [] => []
  | b :: r => (if !b.sendsStatus then [] else if b.before.am.pending then [(b.number, ⟨true⟩)] else if quiet then [(b.number, ⟨false⟩)] else []) ++ statusOrigins (b.staysQuiet quiet) r

/-- An AM entity submits a STATUS PDU only when a STATUS report has been triggered, whatever triggered it. One STATUS PDU answers all the triggers before it. -/
abbrev statusOnlyIfTriggered : Rule StatusOrigin where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.triggered = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide
  broken_ok := by decide
def statusOnlyIfTriggered.watch : Watch statusOnlyIfTriggered where read es := (entitiesOf es).flatMap fun e => statusOrigins true (beatsOf e es)

/-! ## Reassembly not in transparent mode -/

/-- An RLC SDU delivered to upper layers of which one PDU received is only a part. `part`: how many octets of the SDU this PDU has. `size`: how many the SDU has.
From: 38.322 4.4 -/
structure ReassembledSdu where
  kind : EntityKind
  part : Nat
  size : Nat
deriving DecidableEq

/-- In TM, the SDU is none of the PDUs received and not delivered yet, and has one of them inside. In UM and AM, it is longer than the Data field of the PDU just received. -/
def Beat.reassembledSdus (b : Beat) : List ReassembledSdu :=
  let c := b.before.config
  let got : List Octets := match b.act with
    | .receives p => if c.kind = .tmReceiving then p :: b.before.owed else if c.kind = .umReceiving then [p.drop (umdHeader c.receiveBits p).length] else if c.kind = .am ∧ dcField p = 1 then [p.drop (amdHeader c.receiveBits p).length] else []
    | _ => if c.kind = .tmReceiving then b.before.owed else []
  b.delivered.filterMap fun s => if got.contains s then none else (got.find? fun p => if c.kind = .tmReceiving then properPart p s else decide (p.length < s.length)).map fun p => ⟨c.kind, p.length, s.length⟩

/-- Reassembly of RLC SDUs is only for UM and AM: an entity that delivers an RLC SDU put together from more than one PDU is not a TM entity. -/
abbrev reassemblyNotInTm : Rule ReassembledSdu where
  sources := [⟨"38.322", "4.4"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := x.part < x.size
  demands x := x.kind = .umReceiving ∨ x.kind = .am
  respected := ⟨.umReceiving, 2, 5⟩
  broken := ⟨.tmReceiving, 2, 5⟩
  respected_ok := by decide
  broken_ok := by decide
def reassemblyNotInTm.watch : Watch reassemblyNotInTm where read := look fun b _ => b.reassembledSdus

/-! ## The watches object to real courses -/

example : segmentsOnlyIfNeeded.watch.judge (course 1 "e" [.configured { kind := .umTransmitting, channel := .dtch }, .sduFromAbove 1 [1, 2, 3], .opportunity 4, .submits (umdPdu 12 .firstSegment 0 0 [1, 2])]) = [(4, false)] := by decide +kernel
-- one octet less, and the SDU has to be cut
example : segmentsOnlyIfNeeded.watch.judge (course 1 "e" [.configured { kind := .umTransmitting, channel := .dtch }, .sduFromAbove 1 [1, 2, 3], .opportunity 3, .submits (umdPdu 12 .firstSegment 0 0 [1])]) = [] := by decide +kernel
/-- An RLC SDU sent whole, of which a STATUS PDU reports all lost, then what follows. -/
def lostSdu (acts : List Act) : List Event := course 1 "e" ([.configured { kind := .am, channel := .dtch }, .sduFromAbove 1 [1, 2, 3, 4], .opportunity 6, .submits (amdPdu 12 true .whole 0 0 [1, 2, 3, 4]), .receives (statusPdu 12 1 [{ sn := 0 }])] ++ acts)
example : segmentsAgainOnlyIfNeeded.watch.judge (lostSdu [.opportunity 6, .submits (amdPdu 12 true .firstSegment 0 0 [1, 2])]) = [(7, false)] := by decide +kernel
-- cut because it had to be; the rest then goes in one piece, or not
example : segmentsAgainOnlyIfNeeded.watch.judge (lostSdu [.opportunity 5, .submits (amdPdu 12 true .firstSegment 0 0 [1, 2]), .opportunity 9, .submits (amdPdu 12 true .lastSegment 0 2 [3, 4])]) = [(9, true)] := by decide +kernel
example : segmentsAgainOnlyIfNeeded.watch.judge (lostSdu [.opportunity 5, .submits (amdPdu 12 true .firstSegment 0 0 [1, 2]), .opportunity 9, .submits (amdPdu 12 true .middleSegment 0 2 [3])]) = [(9, false)] := by decide +kernel
/-- An RLC SDU positively acknowledged, then what follows. -/
def ackedSdu (acts : List Act) : List Event := course 1 "e" ([.configured { kind := .am, channel := .dtch }, .sduFromAbove 1 [1], .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]), .receives (statusPdu 12 1 []), .indicatesDelivery 1] ++ acts)
example : nackOutsideIgnored.watch.judge (ackedSdu [.receives (statusPdu 12 1 [{ sn := 0 }]), .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1])]) = [(7, false)] := by decide +kernel
example : nackOutsideIgnored.watch.judge (ackedSdu [.receives (statusPdu 12 1 [{ sn := 0 }]), .opportunity 9]) = [(7, true)] := by decide +kernel
example : timeMetElseIgnored.watch.judge (ackedSdu [.retransmissionTimeMet 1, .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1])]) = [(7, false)] := by decide +kernel
-- an SDU not submitted yet, then sent, lost and sent again for this reason: no fault
example : timeMetElseIgnored.watch.judge (course 1 "e" [.configured { kind := .am, channel := .dtch }, .sduFromAbove 1 [1], .retransmissionTimeMet 1, .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]), .receives (statusPdu 12 1 [{ sn := 0 }]),
  .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1])]) = [] := by decide +kernel
/-- Two RLC SDUs, the first one submitted with a poll, then what follows. -/
def halfSent (acts : List Act) : List Event := course 1 "e" ([.configured { kind := .am, channel := .dtch }, .sduFromAbove 1 [1], .sduFromAbove 2 [2], .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1])] ++ acts)
example : pollExpiryElseConsidersNone.watch.judge (halfSent [.expires .pollRetransmit, .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1])]) = [(6, false)] := by decide +kernel
-- what was pending before the expiry may go
example : pollExpiryElseConsidersNone.watch.judge (halfSent [.receives (statusPdu 12 0 [{ sn := 0 }]), .expires .pollRetransmit, .opportunity 9, .submits (amdPdu 12 true .whole 0 0 [1])]) = [(7, true)] := by decide +kernel
example : submittedNotDiscarded.watch.judge (course 1 "e" [.configured { kind := .umTransmitting, channel := .dtch }, .sduFromAbove 1 [1, 2, 3], .sduFromAbove 2 [4], .opportunity 3, .submits (umdPdu 12 .firstSegment 0 0 [1]), .discardAsked 1,
  .opportunity 9, .submits (umdPdu 12 .whole 0 0 [4])]) = [(6, false)] := by decide +kernel
example : statusOnlyIfTriggered.watch.judge (course 1 "e" [.configured { kind := .am, channel := .dtch }, .receives (amdPdu 12 true .whole 0 0 [1]), .delivers [1], .opportunity 9, .submits (statusPdu 12 1 []), .submits (statusPdu 12 1 [])]) = [(5, true), (6, false)] := by decide +kernel
example : reassemblyNotInTm.watch.judge (course 1 "e" [.configured { kind := .tmReceiving, channel := .ccch }, .receives [1, 2], .receives [3], .delivers [1, 2, 3]]) = [(3, false)] := by decide +kernel

end FiveG.NrRlc
