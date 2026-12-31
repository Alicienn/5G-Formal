import FiveG.NrRlc.Formats

/-! The transmitting side of an AM RLC entity (38.322 4.2.1.3.2, 5.2.3.1, 5.3.2, 5.3.3), and what it shares with a transmitting UM entity: transmission opportunities, segmentation and SDU discard (5.4). -/
namespace FiveG.NrRlc

/-! ## A transmission opportunity -/

/-- All that a UM or AM entity submits in one transmission opportunity. `size`: the total size of the RLC PDUs that the lower layer indicates. `lengths`: the length of each PDU submitted.
`reportDue`: a STATUS PDU was waiting for this opportunity. `status`, `new`, `repeated`: it submits a STATUS PDU, an AMD or UMD PDU with something never transmitted before, one with only what was transmitted before.
`repeatsLeft`: something that is considered for retransmission is still not submitted at the end, although a PDU with one octet of it fitted where something new was submitted.
From: 38.322 4.3.2, 38.322 5.2.3.1.1 -/
structure UsedOpportunity where
  kind : EntityKind
  size : Nat
  lengths : List Nat
  reportDue : Bool := false
  status : Bool := false
  new : Bool := false
  repeated : Bool := false
  repeatsLeft : Bool := false
deriving DecidableEq

def usedOpportunity (b : Beat) (r : List Beat) : List UsedOpportunity := match b.act with
  | .opportunity size =>
    let own := underIt r; let data := own.filterMap Beat.submittedData; let last := (own.getLast?.getD b).after
    if own.isEmpty then [] else
    [{ kind := b.before.config.kind, size := size, lengths := (own.filterMap Beat.pdu?).map (·.length), reportDue := b.before.am.pending && !b.before.am.prohibit, status := own.any Beat.sendsStatus,
       new := data.any (·.isNew), repeated := data.any fun x => x.carried != none && !x.isNew, repeatsLeft := !(last.tx.repeating b.before.config).isEmpty && own.any fun x => (x.submittedData.any (·.isNew)) && !(x.before.tx.repeating x.before.config).isEmpty && decide (x.before.config.sendBits / 6 + 3 ≤ x.before.room.getD 0) }]
  | _ => []

/-- The transmitting UM entity segments the RLC SDUs, if needed, so that the UMD PDUs with their headers fit within the total size indicated by the lower layer. -/
abbrev umFitsOpportunity : Rule UsedOpportunity where
  sources := [⟨"38.322", "4.2.1.2.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity"]
  applies x := x.kind = .umTransmitting
  demands x := x.lengths.sum ≤ x.size
  respected := { kind := .umTransmitting, size := 10, lengths := [4, 6], new := true }
  broken := { kind := .umTransmitting, size := 10, lengths := [4, 7], new := true }
  respected_ok := by decide
  broken_ok := by decide
def umFitsOpportunity.watch : Watch umFitsOpportunity where read := look usedOpportunity

/-- The same for an AM entity, for a first transmission and for a retransmission. -/
abbrev amFitsOpportunity : Rule UsedOpportunity where
  sources := [⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.kind = .am ∧ (x.new = true ∨ x.repeated = true)
  demands x := x.lengths.sum ≤ x.size
  respected := { kind := .am, size := 20, lengths := [3, 5, 6], reportDue := true, status := true, new := true, repeated := true }
  broken := { kind := .am, size := 10, lengths := [5, 6], new := true, repeated := true }
  respected_ok := by decide
  broken_ok := by decide
def amFitsOpportunity.watch : Watch amFitsOpportunity where read := look usedOpportunity

/-- RLC control PDUs have priority over AMD PDUs: when a STATUS PDU waits for the opportunity, no AMD PDU uses it without it. -/
abbrev controlBeforeData : Rule UsedOpportunity where
  sources := [⟨"38.322", "5.2.3.1.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.kind = .am ∧ x.reportDue = true ∧ (x.new = true ∨ x.repeated = true)
  demands x := x.status = true
  respected := { kind := .am, size := 20, lengths := [3, 5, 6], reportDue := true, status := true, new := true, repeated := true }
  broken := { kind := .am, size := 20, lengths := [5, 6], reportDue := true, new := true, repeated := true }
  respected_ok := by decide
  broken_ok := by decide
def controlBeforeData.watch : Watch controlBeforeData where read := look usedOpportunity

/-- AMD PDUs with previously transmitted RLC SDUs or segments have priority over those with new ones: nothing new is submitted while something to retransmit is left. -/
abbrev repeatedBeforeNew : Rule UsedOpportunity where
  sources := [⟨"38.322", "5.2.3.1.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.kind = .am ∧ x.new = true
  demands x := x.repeatsLeft = false
  respected := { kind := .am, size := 20, lengths := [3, 5, 6], reportDue := true, status := true, new := true, repeated := true }
  broken := { kind := .am, size := 20, lengths := [5], new := true, repeatsLeft := true }
  respected_ok := by decide
  broken_ok := by decide
def repeatedBeforeNew.watch : Watch repeatedBeforeNew where read := look usedOpportunity

/-! ## Segmentation -/

/-- A UMD or AMD PDU, and the unit from which it is made: what was left of the SDU for a first transmission, the SDU or segment of an earlier PDU for a retransmission.
`room`: the octets left in the transmission opportunity. `unit`: the number of octets of the unit. `header`: the length of the header of the PDU. `taken`: how many octets of the unit are in the PDU. `cuts`: how many times the unit had been cut before.
From: 38.322 4.2.1, 38.322 4.2.1.3.2 -/
structure MadePdu where
  kind : EntityKind
  isRepeat : Bool
  room : Nat
  unit : Nat
  header : Nat
  taken : Nat
  cuts : Nat
deriving DecidableEq

def Beat.madePdu (b : Beat) : Option MadePdu := match b.submittedData, b.carried, b.before.room with
  | some x, some p, some room =>
    let stop := p.first + p.length
    let earlier : List Nat := match b.before.tx.sdus.find p.id with | some o => (o.sent.filter fun (x : Nat × Nat) => decide (x.1 ≤ p.first ∧ stop ≤ x.2)).map fun (x : Nat × Nat) => x.2 - x.1 | none => []
    let sizes := earlier.eraseDups
    if x.isNew = false ∧ sizes = [] then none else
    let unit := if x.isNew then p.sdu.length - p.first else sizes.foldl min p.sdu.length
    some ⟨x.kind, !x.isNew, room, unit, x.header.length, p.length, if x.isNew then 0 else sizes.length - 1⟩
  | _, _, _ => none

/-- In UM and AM, an RLC SDU may be segmented and transported in two or more RLC PDUs, based on the notifications from the lower layer: here it does not fit in what is left. -/
abbrev maySegment : Rule MadePdu where
  sources := [⟨"38.322", "4.2.1"⟩]
  strength := .may
  actors := ["UM RLC entity", "AM RLC entity"]
  applies x := (x.kind = .umTransmitting ∨ x.kind = .am) ∧ x.isRepeat = false ∧ x.room < x.header + x.unit
  demands x := x.taken < x.unit
  respected := ⟨.am, false, 10, 20, 2, 8, 0⟩
  broken := ⟨.am, false, 10, 20, 2, 20, 0⟩
  respected_ok := by decide
  broken_ok := by decide
def maySegment.watch : Watch maySegment where read := look (one Beat.madePdu)

/-- When an RLC SDU or RLC SDU segment to be retransmitted does not fit, header included, within the size indicated, an AM entity can segment it, or re-segment it. -/
abbrev maySegmentAgain : Rule MadePdu where
  sources := [⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .may
  actors := ["AM RLC entity"]
  applies x := x.kind = .am ∧ x.isRepeat = true ∧ x.room < x.header + x.unit
  demands x := x.taken < x.unit
  respected := ⟨.am, true, 10, 20, 2, 8, 1⟩
  broken := ⟨.am, true, 10, 20, 2, 20, 1⟩
  respected_ok := by decide
  broken_ok := by decide
def maySegmentAgain.watch : Watch maySegmentAgain where read := look (one Beat.madePdu)


/-- The number of re-segmentations is not limited: a segment that comes from one or more earlier cuts, and that does not fit either, can be cut again. -/
abbrev resegmentationUnlimited : Rule MadePdu where
  sources := [⟨"38.322", "4.2.1.3.2"⟩]
  strength := .may
  actors := ["AM RLC entity"]
  applies x := x.kind = .am ∧ x.isRepeat = true ∧ 0 < x.cuts ∧ x.room < x.header + x.unit
  demands x := x.taken < x.unit
  respected := ⟨.am, true, 10, 20, 2, 8, 1⟩
  broken := ⟨.am, true, 10, 20, 2, 20, 1⟩
  respected_ok := by decide
  broken_ok := by decide
def resegmentationUnlimited.watch : Watch resegmentationUnlimited where read := look (one Beat.madePdu)

/-! ## An RLC SDU from the upper layer -/

/-- An RLC SDU that an AM entity receives from the upper layer. `next`, `nextAfter`: TX_Next before and after. `constructed`: the SN of the AMD PDU that it then constructs. `none`: the course does not say it.
From: 38.322 5.2.3.1.1 -/
structure AcceptedSdu where
  snBits : Nat
  next : Nat
  constructed : Option Nat
  nextAfter : Option Nat
deriving DecidableEq

def Beat.acceptedSdu (b : Beat) : Option AcceptedSdu := match b.act with
  | .sduFromAbove id .. =>
    if b.before.config.kind = .am then
      some ⟨b.before.config.sendBits, b.before.tx.next, (b.notes.findSome? fun | .constructs i p => if i = id then some p else none | _ => none).map (snOf b.before), b.said .txNext⟩
    else none
  | _ => none

/-- The entity associates with the SDU the SN TX_Next, and constructs an AMD PDU with this SN. -/
abbrev amConstructsWithNext : Rule AcceptedSdu where
  sources := [⟨"38.322", "5.2.3.1.1"⟩]
  strength := .must
  actors := ["AM RLC entity"]
  applies x := x.constructed ≠ none
  demands x := x.constructed = some x.next
  respected := ⟨12, 4095, some 4095, some 0⟩
  broken := ⟨12, 4095, some 0, some 0⟩
  respected_ok := by decide
  broken_ok := by decide
def amConstructsWithNext.watch : Watch amConstructsWithNext where read := look (one Beat.acceptedSdu)

/-- It increments TX_Next by one, for every SDU, modulo 4096 or 262144. -/
abbrev amIncrementsNext : Rule AcceptedSdu where
  sources := [⟨"38.322", "5.2.3.1.1"⟩, ⟨"38.322", "6.2.3.3"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["AM RLC entity"]
  applies x := x.nextAfter ≠ none
  demands x := x.nextAfter = some ((x.next + 1) % 2 ^ x.snBits)
  respected := ⟨12, 4095, some 4095, some 0⟩
  broken := ⟨12, 4095, some 4095, some 4096⟩
  respected_ok := by decide
  broken_ok := by decide
def amIncrementsNext.watch : Watch amIncrementsNext where read := look (one Beat.acceptedSdu)

/-! ## Submission of an AMD PDU, and polling (5.3.3) -/

/-- An AMD PDU submitted to the lower layer. `nextAck`: TX_Next_Ack. `poll`: its P field is 1. `requests`: whether the entity wants a STATUS report by it, when the course says it.
`new`: how many octets of its Data field were never transmitted before. `pduCount`, `byteCount`: PDU_WITHOUT_POLL and BYTE_WITHOUT_POLL before; `pduAfter`, `byteAfter`: after.
`waiting`, `repeating`: after this PDU, the SN of the first SDU of which something was never transmitted, and of the first with something to retransmit, `[]` if there is none; SDUs whose transmission and retransmission are stopped are in neither.
`timeMet`: since the last poll, upper layers have indicated that the condition for remaining-time-based polling is met. `highest`: the highest SN of the AMD PDUs submitted, this one included. `pollSn`: POLL_SN after. `timer`: t-PollRetransmit.
From: 38.322 5.3.3.2 -/
structure SubmittedAmd where
  snBits : Nat := 12
  sn : Nat
  nextAck : Nat := 0
  poll : Bool
  requests : Option Bool := none
  new : Nat
  pduCount : Nat := 0
  byteCount : Nat := 0
  pduAfter : Nat := 0
  byteAfter : Nat := 0
  pollPdu : Option Nat := none
  pollByte : Option Nat := none
  waiting : List Nat := []
  repeating : List Nat := []
  timeMet : Bool := false
  highest : Nat
  pollSn : Nat := 0
  timer : TimerStory := ⟨false, false, true⟩
deriving DecidableEq

def Beat.submittedAmd (b : Beat) : Option SubmittedAmd := match b.dataPdu? with
  | some p =>
    let c := b.before.config; let t := b.before.tx; let t' := b.after.tx
    if c.kind ≠ .am then none else
    let sn := snOf b.before p
    some { snBits := c.sendBits, sn := sn, nextAck := t.nextAck, poll := pollField p == 1, requests := b.notes.findSome? fun | .requestsReport x => some x | _ => none,
           new := match b.carried with | some x => newOctets t x | none => 0
           pduCount := t.pduWithoutPoll, byteCount := t.byteWithoutPoll, pduAfter := t'.pduWithoutPoll, byteAfter := t'.byteWithoutPoll, pollPdu := c.pollPdu, pollByte := c.pollByte,
           waiting := t'.waiting c, repeating := t'.repeating c, timeMet := t.timeMet, highest := higher (2 ^ c.sendBits) t.highest sn, pollSn := t'.pollSn,
           timer := (b.timer .pollRetransmit t.running).getD ⟨t.running, false, false⟩ }
  | none => none
def Beat.submittedAmdSaying (q : Quantity) (b : Beat) : Option SubmittedAmd := if (b.said q).isSome then b.submittedAmd else none
/-- For a timer that already ran, `runs` alone does not tell whether it was restarted. -/
def Beat.submittedAmdTimed (b : Beat) : Option SubmittedAmd := if (b.timer .pollRetransmit true).isSome && !(b.before.tx.running && b.onlyRuns .pollRetransmit) then b.submittedAmd else none
/-- Only when it is known what the entity has to send. -/
def Beat.submittedAmdKnown (b : Beat) : Option SubmittedAmd := if b.before.blind then none else b.submittedAmd

/-- No new RLC SDU can be transmitted, although some wait: the first of these is outside the transmitting window. -/
def SubmittedAmd.stalled (x : SubmittedAmd) : Bool := !x.waiting.isEmpty && x.waiting.all fun sn => !inside (2 ^ x.snBits) x.nextAck (amWindowSize x.snBits) sn

/-- No AMD PDU is submitted whose SN falls outside of the transmitting window, TX_Next_Ack <= SN < TX_Next_Ack + AM_Window_Size. -/
abbrev amInsideWindow : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.2.3.1.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := (x.sn + 2 ^ x.snBits - x.nextAck) % 2 ^ x.snBits < amWindowSize x.snBits
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 2048, nextAck := 0, poll := true, new := 3, highest := 2048 }
  respected_ok := by decide
  broken_ok := by decide
def amInsideWindow.watch : Watch amInsideWindow where read := look (one Beat.submittedAmd)

/-- An AM entity can poll its peer: it can ask for a STATUS report by any AMD PDU. -/
abbrev mayPoll : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.1"⟩]
  strength := .may
  actors := ["AM RLC entity", "transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.poll = true
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 1, poll := false, new := 3, highest := 1 }
  respected_ok := by decide
  broken_ok := by decide
def mayPoll.watch : Watch mayPoll where read := look (one Beat.submittedAmd)

/-- For each AMD PDU with something never transmitted before, PDU_WITHOUT_POLL is incremented by one; if the PDU includes a poll it is then set to 0. -/
abbrev countsPdus : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := 0 < x.new
  demands x := x.pduAfter = if x.poll = true then 0 else x.pduCount + 1
  respected := { sn := 5, poll := false, new := 3, pduCount := 1, byteCount := 10, pduAfter := 2, byteAfter := 13, pollPdu := some 4, waiting := [6], highest := 5 }
  broken := { sn := 5, poll := false, new := 3, pduCount := 1, byteCount := 10, pduAfter := 1, byteAfter := 13, pollPdu := some 4, waiting := [6], highest := 5 }
  respected_ok := by decide
  broken_ok := by decide
def countsPdus.watch : Watch countsPdus where read := look (one (·.submittedAmdSaying .pduWithoutPoll))

/-- BYTE_WITHOUT_POLL is incremented by every new byte of the Data field; if the PDU includes a poll it is then set to 0. -/
abbrev countsBytes : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := 0 < x.new
  demands x := x.byteAfter = if x.poll = true then 0 else x.byteCount + x.new
  respected := { sn := 5, poll := false, new := 3, pduCount := 1, byteCount := 10, pduAfter := 2, byteAfter := 13, pollPdu := some 4, waiting := [6], highest := 5 }
  broken := { sn := 5, poll := false, new := 3, pduCount := 1, byteCount := 10, pduAfter := 2, byteAfter := 11, pollPdu := some 4, waiting := [6], highest := 5 }
  respected_ok := by decide
  broken_ok := by decide
def countsBytes.watch : Watch countsBytes where read := look (one (·.submittedAmdSaying .byteWithoutPoll))

/-- If PDU_WITHOUT_POLL, incremented for this PDU, is at least pollPDU, the PDU includes a poll. -/
abbrev pollsAtPollPdu : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩, ⟨"38.322", "7.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := 0 < x.new ∧ ∃ n ∈ x.pollPdu, x.pduCount + 1 ≥ n
  demands x := x.poll = true
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 5, poll := false, new := 3, pduCount := 3, pduAfter := 4, byteAfter := 3, pollPdu := some 4, waiting := [6], highest := 5 }
  respected_ok := by decide
  broken_ok := by decide
def pollsAtPollPdu.watch : Watch pollsAtPollPdu where read := look (one Beat.submittedAmd)

/-- If BYTE_WITHOUT_POLL, with the new bytes of this PDU, is at least pollByte, the PDU includes a poll. -/
abbrev pollsAtPollByte : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩, ⟨"38.322", "7.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := 0 < x.new ∧ ∃ n ∈ x.pollByte, x.byteCount + x.new ≥ n
  demands x := x.poll = true
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 5, poll := false, new := 3, byteCount := 97, pduAfter := 1, byteAfter := 100, pollByte := some 100, waiting := [6], highest := 5 }
  respected_ok := by decide
  broken_ok := by decide
def pollsAtPollByte.watch : Watch pollsAtPollByte where read := look (one Beat.submittedAmd)

/-- An AMD PDU, new or not, includes a poll if the transmission buffer and the retransmission buffer become empty after it.
RLC SDUs and segments transmitted that await acknowledgements do not count, nor those of which the transmission or retransmission is stopped (5.2.3.1.1). -/
abbrev pollsWhenEmpty : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.waiting = [] ∧ x.repeating = []
  demands x := x.poll = true
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 5, poll := false, new := 3, pduAfter := 1, byteAfter := 3, highest := 5 }
  respected_ok := by decide
  broken_ok := by decide
def pollsWhenEmpty.watch : Watch pollsWhenEmpty where read := look (one Beat.submittedAmdKnown)

/-- Or if no new RLC SDU can be transmitted after it, because those that wait are outside the transmitting window. -/
abbrev pollsWhenStalled : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.stalled = true
  demands x := x.poll = true
  respected := { sn := 2047, poll := true, requests := some true, new := 3, waiting := [2048, 2049], timeMet := true, highest := 2047, pollSn := 2047 }
  broken := { sn := 2047, poll := false, new := 3, pduAfter := 1, byteAfter := 3, waiting := [2048, 2049], highest := 2047 }
  respected_ok := by decide
  broken_ok := by decide
def pollsWhenStalled.watch : Watch pollsWhenStalled where read := look (one Beat.submittedAmdKnown)

/-- Or if upper layers have indicated that the condition for remaining-time-based RLC polling is met for an RLC SDU. -/
abbrev pollsWhenTimeMet : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.timeMet = true
  demands x := x.poll = true
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 5, poll := false, new := 3, pduAfter := 1, byteAfter := 3, waiting := [6], timeMet := true, highest := 5 }
  respected_ok := by decide
  broken_ok := by decide
def pollsWhenTimeMet.watch : Watch pollsWhenTimeMet where read := look (one Beat.submittedAmd)

/-- To include a poll, that is to request a STATUS report, the P field is 1; it is 0 when none is requested. -/
abbrev pollFieldRequests : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩, ⟨"38.322", "6.2.3.7"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.requests ≠ none
  demands x := x.requests = some x.poll
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 5, poll := false, requests := some true, new := 3, pduAfter := 1, byteAfter := 3, waiting := [6], highest := 5 }
  respected_ok := by decide
  broken_ok := by decide
def pollFieldRequests.watch : Watch pollFieldRequests where read := look (one Beat.submittedAmd)

/-- With a poll, PDU_WITHOUT_POLL is set to 0. -/
abbrev pollResetsPdus : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.poll = true
  demands x := x.pduAfter = 0
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 1, poll := true, new := 3, pduCount := 3, pduAfter := 4, highest := 1, pollSn := 1 }
  respected_ok := by decide
  broken_ok := by decide
def pollResetsPdus.watch : Watch pollResetsPdus where read := look (one (·.submittedAmdSaying .pduWithoutPoll))

/-- And BYTE_WITHOUT_POLL is set to 0. -/
abbrev pollResetsBytes : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.poll = true
  demands x := x.byteAfter = 0
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 1, poll := true, new := 3, byteCount := 97, byteAfter := 100, highest := 1, pollSn := 1 }
  respected_ok := by decide
  broken_ok := by decide
def pollResetsBytes.watch : Watch pollResetsBytes where read := look (one (·.submittedAmdSaying .byteWithoutPoll))

/-- When an AMD PDU with a poll is submitted, POLL_SN is set to the highest SN of the AMD PDUs submitted to the lower layer. -/
abbrev pollRecordsSn : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.poll = true
  demands x := x.pollSn = x.highest
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 1, poll := true, new := 0, highest := 4, pollSn := 1 }
  respected_ok := by decide
  broken_ok := by decide
def pollRecordsSn.watch : Watch pollRecordsSn where read := look (one (·.submittedAmdSaying .pollSn))

/-- A state variable or a counter around an AMD PDU submitted without a poll, when the course says it: POLL_SN, PDU_WITHOUT_POLL or BYTE_WITHOUT_POLL. `new`: how many octets of its Data field were never transmitted before, when that is known.
From: 38.322 5.3.3.2, 38.322 7.1 -/
structure UnpolledAmd where
  new : Option Nat := none
  value : Nat
  valueAfter : Nat
deriving DecidableEq
def Beat.unpolledAmd (q : Quantity) (b : Beat) : Option UnpolledAmd := match b.dataPdu? with
  | some p =>
    let get (e : Entity) : Nat := match q with | .pduWithoutPoll => e.tx.pduWithoutPoll | .byteWithoutPoll => e.tx.byteWithoutPoll | _ => e.tx.pollSn
    if b.before.config.kind ≠ .am || pollField p == 1 || (b.said q).isNone then none else some ⟨b.carried.map (newOctets b.before.tx ·), get b.before, get b.after⟩
  | none => none

/-- POLL_SN is set when a poll is included, and at no other submission: an AMD PDU without a poll leaves it as it was. -/
abbrev pollSnOnlyWithPoll : Rule UnpolledAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.valueAfter = x.value
  respected := { value := 3, valueAfter := 3 }
  broken := { value := 3, valueAfter := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pollSnOnlyWithPoll.watch : Watch pollSnOnlyWithPoll where read := look (one (Beat.unpolledAmd .pollSn))

/-- PDU_WITHOUT_POLL counts the AMD PDUs that carry data never transmitted before (38.322/3): one without a poll that only retransmits leaves it as it was. -/
abbrev repeatKeepsPduCount : Rule UnpolledAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.new = some 0
  demands x := x.valueAfter = x.value
  respected := { new := some 0, value := 2, valueAfter := 2 }
  broken := { new := some 0, value := 2, valueAfter := 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatKeepsPduCount.watch : Watch repeatKeepsPduCount where read := look (one (Beat.unpolledAmd .pduWithoutPoll))

/-- BYTE_WITHOUT_POLL counts only the octets never transmitted before: a PDU without a poll that only retransmits leaves it as it was. -/
abbrev repeatKeepsByteCount : Rule UnpolledAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.new = some 0
  demands x := x.valueAfter = x.value
  respected := { new := some 0, value := 20, valueAfter := 20 }
  broken := { new := some 0, value := 20, valueAfter := 30 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatKeepsByteCount.watch : Watch repeatKeepsByteCount where read := look (one (Beat.unpolledAmd .byteWithoutPoll))

/-- And t-PollRetransmit is started if it does not run. -/
abbrev pollStartsTimer : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.poll = true ∧ x.timer.was = false
  demands x := x.timer.started = true
  respected := { sn := 1, nextAck := 4090, poll := true, requests := some true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, timeMet := true, highest := 1, pollSn := 1 }
  broken := { sn := 1, poll := true, new := 3, highest := 1, pollSn := 1, timer := ⟨false, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def pollStartsTimer.watch : Watch pollStartsTimer where read := look (one Beat.submittedAmdTimed)

/-- Or restarted if it runs. -/
abbrev pollRestartsTimer : Rule SubmittedAmd where
  sources := [⟨"38.322", "5.3.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.poll = true ∧ x.timer.was = true
  demands x := x.timer.started = true
  respected := { sn := 2047, poll := true, requests := some true, new := 3, waiting := [2048, 2049], timeMet := true, highest := 2047, pollSn := 2047, timer := ⟨true, false, true⟩ }
  broken := { sn := 1, poll := true, new := 3, highest := 1, pollSn := 1, timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def pollRestartsTimer.watch : Watch pollRestartsTimer where read := look (one Beat.submittedAmdTimed)

/-! ## What the peer reports (5.2.3.1.1, 5.3.3.3) -/

/-- An RLC SDU that awaits a positive acknowledgement.
From: 38.322 5.2.3.1.1 -/
structure AwaitingSdu where
  id : Nat
  sn : Nat
deriving DecidableEq

/-- A STATUS PDU, with no reserved or invalid value, received by the transmitting side of an AM entity. `nextAck`, `next`: TX_Next_Ack and TX_Next before; when so many SDUs wait that TX_Next may have made a whole turn, `next` is the end of the transmitting window. `ack`, `nacks`: what it says.
`awaiting`: the SDUs not positively acknowledged before it, in SN order: those below ACK_SN, the first one after, and those that the entity indicates. `indicated`: those of which the entity then indicates the successful delivery to upper layers. `nextAckAfter`: TX_Next_Ack after. `timer`: t-PollRetransmit.
From: 38.322 5.2.3.1.1, 38.322 5.3.3.3 -/
structure ReceivedStatus where
  snBits : Nat := 12
  nextAck : Nat
  next : Nat
  ack : Nat
  nacks : List NackSet
  awaiting : List AwaitingSdu
  indicated : List Nat
  nextAckAfter : Nat
  pollSn : Nat := 0
  timer : TimerStory := ⟨false, false, false⟩
deriving DecidableEq

/-- The STATUS PDU acknowledges the RLC SDU with this SN: it is below ACK_SN, which is from TX_Next_Ack to TX_Next, and no set of the PDU names it. -/
def ReceivedStatus.acks (x : ReceivedStatus) (sn : Nat) : Bool := acknowledges (2 ^ x.snBits) x.nextAck x.next x.ack x.nacks sn

/-- A valid STATUS PDU received, as read. -/
def Beat.statusRead (b : Beat) : Option StatusReading := match b.act with
  | .receives p => let c := b.before.config; if c.kind = .am ∧ b.before.exists_ = true ∧ dcField p = 0 ∧ reservedType c.kind p = false ∧ invalidValues c p = false then readStatus c.sendBits p else none
  | _ => none

def Beat.receivedStatus (b : Beat) : Option ReceivedStatus := b.statusRead.map fun s =>
  let t := b.before.tx
  let m := 2 ^ b.before.config.sendBits
  { snBits := b.before.config.sendBits, nextAck := t.nextAck, next := t.reach m, ack := s.ack, nacks := s.nacks
    awaiting := ((b.notes.filterMap fun | .indicatesDelivery id => (t.sdus.place id).filter t.sdus.awaiting.contains | _ => none).foldl (fun l p => if l.contains p then l else l.takeWhile (· < p) ++ p :: l.dropWhile (· < p)) (t.awaitingBelow m s.ack true)).filterMap fun p => (t.sdus.at_ p).map fun o => ⟨o.id, t.sdus.snAt m t.next p⟩,
    indicated := b.notes.filterMap fun | .indicatesDelivery id => some id | _ => none, nextAckAfter := b.after.tx.nextAck, pollSn := t.pollSn,
    timer := (b.timer .pollRetransmit t.running).getD ⟨t.running, false, false⟩ }
def Beat.receivedStatusSeen (b : Beat) : Option ReceivedStatus := if b.before.hidden = false then b.receivedStatus else none

/-- For each RLC SDU positively acknowledged, the entity indicates to the upper layers its successful delivery.
The STATUS PDU acknowledges all RLC SDUs below ACK_SN but those that it names with NACK_SN or a NACK range, wholly or in part. -/
abbrev indicatesDelivered : Rule ReceivedStatus where
  sources := [⟨"38.322", "5.2.3.1.1"⟩, ⟨"38.322", "4.3.1"⟩, ⟨"38.322", "6.2.3.10"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := ∃ s ∈ x.awaiting, x.acks s.sn = true
  demands x := ∀ s ∈ x.awaiting, x.acks s.sn = true → s.id ∈ x.indicated
  respected := { nextAck := 4, next := 8, ack := 7, nacks := [{ sn := 5 }], awaiting := [⟨40, 4⟩, ⟨50, 5⟩, ⟨60, 6⟩, ⟨70, 7⟩], indicated := [40, 60], nextAckAfter := 5, pollSn := 6, timer := ⟨true, true, false⟩ }
  broken := { nextAck := 4, next := 8, ack := 7, nacks := [{ sn := 5 }], awaiting := [⟨40, 4⟩, ⟨50, 5⟩, ⟨60, 6⟩, ⟨70, 7⟩], indicated := [40], nextAckAfter := 5 }
  respected_ok := by decide
  broken_ok := by decide
def indicatesDelivered.watch : Watch indicatesDelivered where read := look (one Beat.receivedStatusSeen)

/-- TX_Next_Ack becomes the smallest SN, from TX_Next_Ack to TX_Next, for which no positive acknowledgement has been received: TX_Next when all are acknowledged. -/
abbrev movesNextAck : Rule ReceivedStatus where
  sources := [⟨"38.322", "5.2.3.1.1"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := ∃ s ∈ x.awaiting, x.acks s.sn = true
  demands x := x.nextAckAfter = (((x.awaiting.filter fun s => !x.acks s.sn).head?).map (·.sn)).getD x.next
  respected := { nextAck := 4, next := 8, ack := 7, nacks := [{ sn := 5 }], awaiting := [⟨40, 4⟩, ⟨50, 5⟩, ⟨60, 6⟩, ⟨70, 7⟩], indicated := [40, 60], nextAckAfter := 5, pollSn := 6, timer := ⟨true, true, false⟩ }
  broken := { nextAck := 4, next := 8, ack := 7, nacks := [{ sn := 5 }], awaiting := [⟨40, 4⟩, ⟨50, 5⟩, ⟨60, 6⟩, ⟨70, 7⟩], indicated := [40, 60], nextAckAfter := 7 }
  respected_ok := by decide
  broken_ok := by decide
def movesNextAck.watch : Watch movesNextAck where read := look (one fun b => if (b.said .txNextAck).isSome then b.receivedStatus else none)

/-- If the STATUS report comprises a positive or negative acknowledgement for the RLC SDU with SN = POLL_SN, t-PollRetransmit, if it runs, is stopped and reset. -/
abbrev stopsPollRetransmit : Rule ReceivedStatus where
  sources := [⟨"38.322", "5.3.3.3"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.timer.was = true ∧ (x.acks x.pollSn = true ∨ ∃ n ∈ x.nacks, n.names (2 ^ x.snBits) x.pollSn = true)
  demands x := x.timer.stopped = true
  respected := { nextAck := 4, next := 8, ack := 7, nacks := [{ sn := 5 }], awaiting := [⟨40, 4⟩, ⟨50, 5⟩, ⟨60, 6⟩, ⟨70, 7⟩], indicated := [40, 60], nextAckAfter := 5, pollSn := 6, timer := ⟨true, true, false⟩ }
  broken := { nextAck := 4, next := 8, ack := 7, nacks := [{ sn := 5 }], awaiting := [⟨40, 4⟩, ⟨50, 5⟩, ⟨60, 6⟩, ⟨70, 7⟩], indicated := [40, 60], nextAckAfter := 5, pollSn := 5, timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def stopsPollRetransmit.watch : Watch stopsPollRetransmit where read := look (one fun b => if (b.timer .pollRetransmit true).isSome then b.receivedStatus else none)

/-! ## Retransmission (5.3.2) -/

/-- Whether the course shows that an SDU is considered for retransmission because of a beat: it says so, or something of the SDU is submitted again later.
It shows that it is not when it says so, or when an opportunity comes that has room left for a segment and is not used for it. `none`: nothing shows it. -/
def consideredLater (id : Nat) (b : Beat) (r : List Beat) : Option Bool :=
  match b.notes.findSome? fun | .considers i .. => if i = id then some true else none | .considersNot i => if i = id then some false else none | _ => none with
  | some x => some x
  | none =>
    -- `shown`: an opportunity has passed that had room left for a segment
    let rec go (shown : Bool) : List Beat → Option Bool
      | [] => if shown then some false else none
      | x :: r =>
        let live := !x.newLife && (x.before.tx.sdus.find id).any fun o => !o.acked && !o.stopped x.before.config
        if !live then (if shown then some false else none) else
        if x.carried.any fun p => p.id == id && newOctets x.before.tx p == 0 then some true else
        go (shown || match x.act with | .opportunity _ => decide (6 ≤ (((underIt r).getLast?.getD x).after.room).getD 0) | _ => false) r
    go false r

/-- An RLC SDU of which a STATUS PDU reports something lost, not yet positively acknowledged. `highest`: the highest SN of the AMD PDUs submitted, `none` if there is none from TX_Next_Ack on. `stopConfigured`: stopReTxDiscardedSDU is configured. `discardAsked`: upper layers have indicated to discard the SDU.
`considered`: the entity considers for retransmission what is reported lost.
From: 38.322 5.3.2 -/
structure NackedSdu where
  snBits : Nat := 12
  sn : Nat
  nextAck : Nat
  highest : Option Nat
  stopConfigured : Bool
  discardAsked : Bool
  considered : Bool
deriving DecidableEq

def nackedSdus (b : Beat) (r : List Beat) : List NackedSdu := match b.statusRead with
  | some s =>
    let c := b.before.config; let t := b.before.tx
    let m := 2 ^ c.sendBits
    ((t.named m s.nacks).filterMap fun p => (t.sdus.at_ p).map fun o => (o, t.sdus.snAt m t.next p)).filterMap fun (o, sn) =>
      (consideredLater o.id b r).map fun x => ⟨c.sendBits, sn, t.nextAck, highestFrom (2 ^ c.sendBits) t.nextAck t.highest, c.stopReTxDiscardedSdu, o.discardAsked, x⟩
  | none => []

/-- The RLC SDU or segment for which a negative acknowledgement was received is considered for retransmission, if TX_Next_Ack <= SN <= the highest SN submitted, and if stopReTxDiscardedSDU is not configured or no discard was indicated for the SDU. -/
abbrev considersNacked : Rule NackedSdu where
  sources := [⟨"38.322", "5.3.2"⟩, ⟨"38.322", "7.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := (∃ h ∈ x.highest, after (2 ^ x.snBits) x.nextAck x.sn ≤ after (2 ^ x.snBits) x.nextAck h) ∧ ((x.stopConfigured = true ∧ x.discardAsked = false) ∨ x.stopConfigured = false)
  demands x := x.considered = true
  respected := { sn := 5, nextAck := 4, highest := some 6, stopConfigured := true, discardAsked := false, considered := true }
  broken := { sn := 6, nextAck := 4, highest := some 6, stopConfigured := false, discardAsked := true, considered := false }
  respected_ok := by decide
  broken_ok := by decide
def considersNacked.watch : Watch considersNacked where read := look nackedSdus

/-- An RLC SDU for which upper layers indicate that the condition for remaining-time-based RLC retransmission has been met. `submitted`: it, or segments of it, have been submitted. `acked`: it was positively acknowledged.
`stopped`: stopReTxDiscardedSDU is configured and a discard was indicated for it.
From: 38.322 5.3.2 -/
structure TimeMetSdu where
  submitted : Bool
  acked : Bool
  stopped : Bool
  considered : Bool
deriving DecidableEq

def timeMetSdus (b : Beat) (r : List Beat) : List TimeMetSdu := match b.act with
  | .retransmissionTimeMet id => (b.before.tx.sdus.find id).toList.filterMap fun o => (consideredLater id b r).map fun x => ⟨!o.sent.isEmpty, o.acked, o.stopped b.before.config, x⟩
  | _ => []

/-- If the SDU or segments of it have been submitted but not positively acknowledged, they are considered for retransmission; but not an SDU whose retransmission is stopped (5.2.3.1.1). -/
abbrev considersWhenTimeMet : Rule TimeMetSdu where
  sources := [⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.submitted = true ∧ x.acked = false ∧ x.stopped = false
  demands x := x.considered = true
  respected := ⟨true, false, false, true⟩
  broken := ⟨true, false, false, false⟩
  respected_ok := by decide
  broken_ok := by decide
def considersWhenTimeMet.watch : Watch considersWhenTimeMet where read := look timeMetSdus

/-- An RLC SDU that is considered for retransmission, wholly or in part, because of one event. `count`: its RETX_COUNT before, `none` if it was never considered before. `pending`: all that is now considered was already pending for retransmission.
`after_`: RETX_COUNT after. `indicated`: the entity then indicates to upper layers that max retransmission has been reached.
From: 38.322 5.3.2
Also: RETX_COUNT -/
structure ConsideredSdu where
  threshold : Nat
  count : Option Nat
  pending : Bool
  after_ : Nat
  indicated : Bool
deriving DecidableEq

/-- `told`: only the SDUs whose RETX_COUNT the course gives. -/
def Beat.consideredSdus (told : Bool) (b : Beat) : List ConsideredSdu :=
  let c := b.before.config; let t := b.before.tx
  let m := 2 ^ c.sendBits; let sn (o : OutgoingSdu) : Nat := ((t.sdus.place o.id).map (t.sdus.snAt m t.next)).getD 0
  let concerned : List OutgoingSdu := match b.act, b.statusRead with
    | .receives _, some s => (t.named m s.nacks).filterMap t.sdus.at_
    | .retransmissionTimeMet id, _ => (t.sdus.find id).toList
    | .expires .pollRetransmit, _ => (b.notes.filterMap fun | .considers i .. => some i | _ => none).eraseDups.filterMap t.sdus.find
    | _, _ => []
  let asked (o : OutgoingSdu) : List (Nat × Nat) := match b.act, b.statusRead with
    | .receives _, some s => if o.acked || o.stopped c || !wasSubmitted m t.nextAck t.highest (sn o) then [] else lostOctets m s.nacks (sn o) o
    | .retransmissionTimeMet id, _ => if o.id = id && !o.acked && !o.stopped c then o.sent else []
    | .expires .pollRetransmit, _ => b.notes.filterMap fun | .considers i a n => if i = o.id then some (a, a + n) else none | _ => none
    | _, _ => []
  concerned.filterMap fun o =>
    let l := asked o; let said := b.notes.any fun | .retxCount i _ => i == o.id | _ => false
    if l.isEmpty || (told && !said) then none else
    let n := ((b.after.tx.sdus.find o.id).bind (·.count)).getD 0
    some ⟨c.maxRetxThreshold, o.count, (octetsOf l o.sdu.length).all (inRanges o.again), n, b.notes.contains .indicatesMaxRetransmission⟩

/-- When an RLC SDU, or a segment of it, is considered for retransmission for the first time, its RETX_COUNT is set to zero. -/
abbrev countStartsAtZero : Rule ConsideredSdu where
  sources := [⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.count = none
  demands x := x.after_ = 0
  respected := ⟨4, none, false, 0, false⟩
  broken := ⟨4, none, false, 1, false⟩
  respected_ok := by decide
  broken_ok := by decide
def countStartsAtZero.watch : Watch countStartsAtZero where read := look fun b _ => b.consideredSdus true

/-- Later, if it is not already pending for retransmission, RETX_COUNT is incremented; once, however many negative acknowledgements for it are in the same STATUS PDU. -/
abbrev countIncrements : Rule ConsideredSdu where
  sources := [⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.count ≠ none ∧ x.pending = false
  demands x := some x.after_ = x.count.map (· + 1)
  respected := ⟨4, some 3, false, 4, true⟩
  broken := ⟨4, some 1, false, 3, false⟩
  respected_ok := by decide
  broken_ok := by decide
def countIncrements.watch : Watch countIncrements where read := look fun b _ => b.consideredSdus true

/-- If RETX_COUNT = maxRetxThreshold, the entity indicates to upper layers that max retransmission has been reached. -/
abbrev indicatesMaxRetx : Rule ConsideredSdu where
  sources := [⟨"38.322", "5.3.2"⟩, ⟨"38.322", "7.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.after_ = x.threshold
  demands x := x.indicated = true
  respected := ⟨4, some 3, false, 4, true⟩
  broken := ⟨4, some 3, false, 4, false⟩
  respected_ok := by decide
  broken_ok := by decide
def indicatesMaxRetx.watch : Watch indicatesMaxRetx where read := look fun b _ => if b.before.hidden && !b.notes.contains .indicatesMaxRetransmission then [] else b.consideredSdus false

/-- Upper layers indicate to reset the RETX_COUNT of an RLC SDU. `after_`: its value afterwards.
From: 38.322 7.1 -/
structure CountReset where
  id : Nat
  after_ : Nat
deriving DecidableEq

def Beat.countReset (b : Beat) : Option CountReset := match b.act with
  | .retxCountResetAsked id => b.notes.findSome? fun | .retxCount i n => if i = id then some ⟨id, n⟩ else none | _ => none
  | _ => none

/-- RETX_COUNT is reset to zero for each RLC SDU when upper layers indicate it. -/
abbrev resetsCount : Rule CountReset where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.after_ = 0
  respected := ⟨1, 0⟩
  broken := ⟨1, 2⟩
  respected_ok := by decide
  broken_ok := by decide
def resetsCount.watch : Watch resetsCount where read := look (one Beat.countReset)

/-! ## Expiry of t-PollRetransmit (5.3.3.4) -/

/-- t-PollRetransmit expires. `waiting`: the SN of the first SDU of which something was never transmitted; `repeating`: of the first with something to retransmit; `[]` if there is none.
`highestSubmitted`: the highest SN among the SDUs submitted; `notAcked`: the SN of the first SDU not positively acknowledged and, among those of `considered`, of the others not positively acknowledged. SDUs whose transmission and retransmission are stopped are in none of these.
`considered`: the SNs that the entity then considers for retransmission, when the course shows it, or only the first that it shows. `nextPoll`: whether the next AMD PDU, if any, includes a poll. `stopped`: those of `considered` whose retransmission is stopped.
From: 38.322 5.3.3.4 -/
structure PollExpiry where
  snBits : Nat := 12
  nextAck : Nat
  waiting : List Nat
  repeating : List Nat
  highestSubmitted : Option Nat
  notAcked : List Nat
  considered : Option (List Nat)
  nextPoll : Option Bool
  stopped : List Nat := []
deriving DecidableEq

def PollExpiry.stalled (x : PollExpiry) : Bool := !x.waiting.isEmpty && x.waiting.all fun sn => !inside (2 ^ x.snBits) x.nextAck (amWindowSize x.snBits) sn

def pollExpiry (b : Beat) (r : List Beat) : List PollExpiry :=
  let c := b.before.config; let t := b.before.tx
  if b.act ≠ .expires .pollRetransmit ∨ c.kind ≠ .am then [] else
  let m := 2 ^ c.sendBits; let s := t.sdus; let sn (p : Nat) : Nat := s.snAt m t.next p
  -- the SDU, if any, that the course shows considered: said at once, or submitted again before the next STATUS PDU
  let said := b.notes.filterMap fun | .considers i .. => s.place i | _ => none
  let live (x : Beat) (id : Nat) : Bool := (x.before.tx.sdus.find id).any fun o => !o.acked && !o.stopped x.before.config
  let again := if said.any fun p => (s.at_ p).any fun o => !o.acked && !o.stopped c then none else inLife (fun x _ => if x.statusRead.isSome then some none else
    (x.carried.bind fun p => if newOctets x.before.tx p == 0 && live x p.id && !b.notes.contains (.considersNot p.id) then s.place p.id else none).map some) r
  let open_ (p : Nat) : Bool := (s.at_ p).any fun o => !o.acked && !o.stopped c
  let shown := said ++ (again.bind id).toList
  -- when there is none, whether it shows it of all those that could be
  let none_ := shown.isEmpty && ((s.firstIn s.awaiting fun o => !o.stopped c).isSome || b.notes.any fun | .considersNot i => (s.place i).isSome | _ => false) && !(s.firstIn s.awaiting fun o => !o.stopped c && consideredLater o.id b (r.takeWhile (·.statusRead.isNone)) != some false).isSome
  let highest := (List.range s.sentEnd).reverse.find? fun p => (s.at_ p).any fun o => !o.stopped c && !o.sent.isEmpty
  [{ snBits := c.sendBits, nextAck := t.nextAck, waiting := t.waiting c, repeating := t.repeating c, highestSubmitted := highest.map sn
     notAcked := ((s.firstIn s.awaiting fun o => !o.stopped c).toList ++ shown.filter open_).eraseDups.map sn
     considered := if shown ≠ [] then some (shown.map sn) else if none_ then some [] else none, nextPoll := inLife (fun x _ => if x.before.config.kind = .am then x.dataPdu?.map (pollField · == 1) else none) r
     stopped := (shown.filter fun p => (s.at_ p).any fun o => o.stopped c).map sn }]

/-- If the transmission buffer and the retransmission buffer are empty, or if no new RLC SDU or segment can be transmitted because those that wait are outside the transmitting window,
the entity considers for retransmission the RLC SDU with the highest SN among those submitted, or any RLC SDU not positively acknowledged. SDUs of which the retransmission is stopped (5.2.3.1.1) are left out everywhere. -/
abbrev pollExpiryConsiders : Rule PollExpiry where
  sources := [⟨"38.322", "5.3.3.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := ((x.waiting = [] ∧ x.repeating = []) ∨ x.stalled = true) ∧ (x.highestSubmitted ≠ none ∨ x.notAcked ≠ []) ∧ x.considered ≠ none
  demands x := ∃ l ∈ x.considered, ∃ sn ∈ l, some sn = x.highestSubmitted ∨ sn ∈ x.notAcked
  respected := { nextAck := 4, waiting := [], repeating := [], highestSubmitted := some 6, notAcked := [4, 6], considered := some [6], nextPoll := some true }
  broken := { nextAck := 4, waiting := [], repeating := [], highestSubmitted := some 6, notAcked := [4, 6], considered := some [], nextPoll := some true }
  respected_ok := by decide
  broken_ok := by decide
def pollExpiryConsiders.watch : Watch pollExpiryConsiders where read := look pollExpiry

/-- At the expiry, an RLC SDU whose retransmission is stopped is never among those considered for retransmission, whatever else is considered with it. -/
abbrev pollExpiryLeavesStopped : Rule PollExpiry where
  sources := [⟨"38.322", "5.3.3.4"⟩, ⟨"38.322", "5.2.3.1.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.stopped = []
  respected := { nextAck := 4, waiting := [], repeating := [], highestSubmitted := some 6, notAcked := [4, 6], considered := some [6], nextPoll := some true }
  broken := { nextAck := 4, waiting := [], repeating := [], highestSubmitted := some 6, notAcked := [4, 6], considered := some [5, 6], nextPoll := some true, stopped := [5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pollExpiryLeavesStopped.watch : Watch pollExpiryLeavesStopped where read := look pollExpiry

/-- In any case, it includes a poll in an AMD PDU, if there is one: the next that it submits. -/
abbrev pollExpiryPolls : Rule PollExpiry where
  sources := [⟨"38.322", "5.3.3.4"⟩, ⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.nextPoll ≠ none
  demands x := x.nextPoll = some true
  respected := { nextAck := 4, waiting := [], repeating := [], highestSubmitted := some 6, notAcked := [4, 6], considered := some [6], nextPoll := some true }
  broken := { nextAck := 4, waiting := [], repeating := [], highestSubmitted := some 6, notAcked := [4, 6], considered := some [6], nextPoll := some false }
  respected_ok := by decide
  broken_ok := by decide
def pollExpiryPolls.watch : Watch pollExpiryPolls where read := look pollExpiry

/-! ## SDU discard (5.4, 5.2.3.1.1) -/

/-- An RLC SDU that upper layers indicate to discard, in a UM or AM entity. `submitted`: it, or a segment of it, had been submitted. `kept`: the entity still has it afterwards, or submits something of it later.
`again`: something of it is considered for retransmission, transmitted or retransmitted later.
From: 38.322 5.4, 38.322 5.2.3.1.1 -/
structure DiscardedSdu where
  kind : EntityKind
  stopConfigured : Bool
  submitted : Bool
  kept : Bool
  again : Bool
deriving DecidableEq

/-- Only when the course says what became of the SDU, or when a later transmission opportunity shows it. -/
def discardedSdus (b : Beat) (r : List Beat) : List DiscardedSdu := match b.act with
  | .discardAsked id =>
    let c := b.before.config
    let said := b.notes.findSome? fun | .keepsSdu i x => if i = id then some x else none | _ => none
    if said.isNone && (inLife (fun x _ => match x.act with | .opportunity _ => some () | _ => none) r).isNone then [] else
    ((b.before.tx.sdus.find id).filter (!·.acked)).toList.map fun o =>
      let carries (x : Beat) : Bool := match x.carried with | some p => p.id == id | none => x.submittedData.any fun x => !x.dataField.isEmpty && (o.sdu.drop (x.header.so.getD 0)).take x.dataField.length == x.dataField
      let back := (inLife (fun x _ => if carries x then some () else none) r).isSome
      let considers (x : Beat) : Bool := x.notes.any fun | .considers i .. => i == id | _ => false
      ⟨c.kind, c.stopReTxDiscardedSdu, !o.sent.isEmpty, said.getD false || back, back || considers b || (inLife (fun x _ => if considers x then some () else none) r).isSome⟩
  | _ => []

/-- An indicated RLC SDU is discarded, if neither it nor a segment of it has been submitted. -/
abbrev discardsUnsubmitted : Rule DiscardedSdu where
  sources := [⟨"38.322", "5.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity", "transmitting UM RLC entity"]
  applies x := (x.kind = .am ∨ x.kind = .umTransmitting) ∧ x.submitted = false
  demands x := x.kept = false
  respected := ⟨.am, true, false, false, false⟩
  broken := ⟨.am, true, false, true, false⟩
  respected_ok := by decide
  broken_ok := by decide
def discardsUnsubmitted.watch : Watch discardsUnsubmitted where read := look discardedSdus

/-- If stopReTxDiscardedSDU is configured and the SDU, or segments of it, have been submitted, the SDU is not considered for retransmission, nor its segments for transmission or retransmission. -/
abbrev stopsRetransmission : Rule DiscardedSdu where
  sources := [⟨"38.322", "5.2.3.1.1"⟩, ⟨"38.322", "7.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.kind = .am ∧ x.stopConfigured = true ∧ x.submitted = true
  demands x := x.again = false
  respected := ⟨.am, true, true, true, false⟩
  broken := ⟨.am, true, true, true, true⟩
  respected_ok := by decide
  broken_ok := by decide
def stopsRetransmission.watch : Watch stopsRetransmission where read := look discardedSdus

/-- After an AM entity has discarded an RLC SDU not submitted, two RLC SDUs submitted for the first time one after the other. `last`: the SN of the first of them; at the start, the highest SN submitted before the discard, or the one before TX_Next_Ack when there is none.
From: 38.322 5.4 -/
structure SnsAroundDiscard where
  snBits : Nat
  last : Nat
  following : Nat
deriving DecidableEq

def snsAroundDiscard (b : Beat) (r : List Beat) : List SnsAroundDiscard := match b.act with
  | .discardAsked id =>
    let c := b.before.config; let t := b.before.tx; let m := 2 ^ c.sendBits
    if c.kind ≠ .am ∨ (t.sdus.find id).any (·.sent.isEmpty) = false then [] else
    -- up to the next such discard, which gives the situations that follow
    let upTo := (sameLife r).takeWhile fun x => match x.act with | .discardAsked i => !(x.before.tx.sdus.find i).any (·.sent.isEmpty) | _ => true
    let firsts := upTo.filterMap fun x => match x.dataPdu?, x.carried with
      | some p, some q => if (x.before.tx.sdus.find q.id).any (·.sent.isEmpty) then some (snOf x.before p) else none
      | _, _ => none
    ((t.highest.getD ((t.nextAck + m - 1) % m) :: firsts).zip firsts).map fun (a, b) => ⟨c.sendBits, a, b⟩
  | _ => []

/-- Discarding an RLC SDU introduces no gap in the SNs of an AM entity: the next RLC SDU has the SN after the last one. -/
abbrev noSnGap : Rule SnsAroundDiscard where
  sources := [⟨"38.322", "5.4"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.following = (x.last + 1) % 2 ^ x.snBits
  respected := ⟨12, 4095, 0⟩
  broken := ⟨12, 4095, 1⟩
  respected_ok := by decide
  broken_ok := by decide
def noSnGap.watch : Watch noSnGap where read := look snsAroundDiscard

end FiveG.NrRlc
