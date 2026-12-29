import FiveG.NrRlc.Entity

/-! The receiving side of an AM RLC entity: reception of AMD PDUs (38.322 4.2.1.3.3, 5.2.3.2). -/
namespace FiveG.NrRlc

/-! ## Reception of an AMD PDU (5.2.3.2.2) -/

/-- An AMD PDU, with no reserved or invalid value, received by an AM entity. `vars`: the variables before. `segment`: the bytes y to z of the SDU with SN = x that it brings. `buffer`: what was received before of the SDUs of the window.
`fates`: what the entity does with the PDU: discarded, or placed in the reception buffer. `dropped`: the octets of the SDU, from the first to the last, that it discards from a PDU as duplicate.
From: 38.322 5.2.3.2.2 -/
structure ReceivedAmd where
  snBits : Nat
  vars : AmVariables
  segment : ReceivedSegment
  buffer : List ReceivedSegment
  fates : List Fate
  dropped : List (Nat × Nat) := []
deriving DecidableEq

/-- The segment of a valid AMD PDU received by an AM entity. -/
def Beat.amdSegment (b : Beat) : Option ReceivedSegment := match b.act with
  | .receives p => let c := b.before.config
    if c.kind = .am ∧ b.before.exists_ = true ∧ dcField p = 1 ∧ invalidValues c p = false then some ((amdHeader c.receiveBits p).segment p) else none
  | _ => none

/-- A situation only when the course shows what was done with the PDU: it says so, or an SDU was delivered, or the PDU had to be discarded and upper layers indeed got nothing. -/
def Beat.receivedAmd (b : Beat) : Option ReceivedAmd := b.amdSegment.bind fun s =>
  let bits := b.before.config.receiveBits; let r := b.before.am
  let said := (if b.notes.contains .places then [Fate.placed] else []) ++ (if b.notes.contains .discards then [.discarded] else [])
  let fates := if said ≠ [] then said else if b.delivered ≠ [] then [.placed] else if b.before.hidden = false ∧ amFate bits r.vars r.buffer s = .discarded then [.discarded] else []
  if fates = [] then none else some ⟨bits, r.vars, s, r.buffer, fates, b.notes.filterMap fun | .dropsOctets x y => some (x, y) | _ => none⟩

/-- The byte `i` of the SDU was received before. -/
def ReceivedAmd.had (x : ReceivedAmd) (i : Nat) : Bool := (octetOf x.buffer x.segment.sn i).isSome
/-- The bytes that the PDU brings: their places in the SDU. -/
def ReceivedAmd.bytes (x : ReceivedAmd) : List Nat := (List.range x.segment.data.length).map (x.segment.first + ·)

/-- A received AMD PDU is either discarded or placed in the reception buffer. -/
abbrev amOneFate : Rule ReceivedAmd where
  sources := [⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.fates = [.discarded] ∨ x.fates = [.placed]
  respected := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨4, 1, [2, 3], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.placed], dropped := [(1, 1)] }
  broken := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨4, 1, [2, 3], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.placed, .discarded], dropped := [(1, 1)] }
  respected_ok := by decide
  broken_ok := by decide
def amOneFate.watch : Watch amOneFate where read := look (one Beat.receivedAmd)

/-- It is discarded if its SN falls outside of the receiving window. -/
abbrev amDiscardsOutside : Rule ReceivedAmd where
  sources := [⟨"38.322", "5.2.3.2.2"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.vars.window x.snBits x.segment.sn = false
  demands x := x.fates = [.discarded]
  respected := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨3, 0, [9], true⟩, buffer := [⟨4, 0, [1, 2], false⟩], fates := [.discarded] }
  broken := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨3, 0, [9], true⟩, buffer := [⟨4, 0, [1, 2], false⟩], fates := [.placed] }
  respected_ok := by decide
  broken_ok := by decide
def amDiscardsOutside.watch : Watch amDiscardsOutside where read := look (one Beat.receivedAmd)

/-- It is discarded if all the bytes that it brings have been received before. -/
abbrev amDiscardsDuplicate : Rule ReceivedAmd where
  sources := [⟨"38.322", "5.2.3.2.2"⟩, ⟨"38.322", "4.2.1.3.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.vars.window x.snBits x.segment.sn = true ∧ ∀ i ∈ x.bytes, x.had i = true
  demands x := x.fates = [.discarded]
  respected := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨6, 0, [9], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.discarded] }
  broken := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨6, 0, [9], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.placed] }
  respected_ok := by decide
  broken_ok := by decide
def amDiscardsDuplicate.watch : Watch amDiscardsDuplicate where read := look (one Beat.receivedAmd)

/-- Otherwise it is placed in the reception buffer. -/
abbrev amPlacesOther : Rule ReceivedAmd where
  sources := [⟨"38.322", "5.2.3.2.2"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.vars.window x.snBits x.segment.sn = true ∧ ∃ i ∈ x.bytes, x.had i = false
  demands x := x.fates = [.placed]
  respected := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨4, 1, [2, 3], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.placed], dropped := [(1, 1)] }
  broken := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨4, 1, [2, 3], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.discarded], dropped := [(1, 1)] }
  respected_ok := by decide
  broken_ok := by decide
def amPlacesOther.watch : Watch amPlacesOther where read := look (one Beat.receivedAmd)

/-- And, if some of its bytes have been received before, these are discarded, and no others. -/
abbrev amDropsDuplicateBytes : Rule ReceivedAmd where
  sources := [⟨"38.322", "5.2.3.2.2"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.vars.window x.snBits x.segment.sn = true ∧ ∃ i ∈ x.bytes, x.had i = false
  demands x := ∀ i ∈ x.bytes, x.had i = true ↔ ∃ d ∈ x.dropped, d.1 ≤ i ∧ i ≤ d.2
  respected := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨4, 1, [2, 3], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.placed], dropped := [(1, 1)] }
  broken := { snBits := 12, vars := ⟨4, 7, 4, 0, 0⟩, segment := ⟨4, 1, [2, 3], true⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [9], true⟩], fates := [.placed], dropped := [(2, 2)] }
  respected_ok := by decide
  broken_ok := by decide
def amDropsDuplicateBytes.watch : Watch amDropsDuplicateBytes where read := look (one fun b => if b.notes.any fun | .dropsOctets .. => true | _ => false then b.receivedAmd else none)

/-! ## An AMD PDU placed in the reception buffer (5.2.3.2.3) -/

/-- An AMD PDU with SN = `sn` was placed in the reception buffer. `before`, `after_`: the variables before and after. `buffer`: what was received of the SDUs of the window, this PDU included.
`hasRxDiscard`: t-RxDiscard is configured. `delivered`: the SDUs delivered now. `reassembly`, `discard`: t-Reassembly and t-RxDiscard.
From: 38.322 5.2.3.2.3 -/
structure PlacedAmd where
  snBits : Nat
  sn : Nat
  before : AmVariables
  after_ : AmVariables
  buffer : List ReceivedSegment
  hasRxDiscard : Bool := false
  delivered : List Octets := []
  reassembly : TimerStory := ⟨false, false, false⟩
  discard : TimerStory := ⟨false, false, false⟩
deriving DecidableEq

def Beat.placedAmd (b : Beat) : Option PlacedAmd := b.amdSegment.bind fun s =>
  let c := b.before.config; let r := b.before.am
  let story (t : RlcTimer) (was : Bool) : TimerStory := (b.timer t was).getD ⟨was, false, false⟩
  if fateSaid b.notes (amFate c.receiveBits r.vars r.buffer s) = .placed then
    some ⟨c.receiveBits, s.sn, r.vars, b.after.am.vars, s :: r.buffer, c.tRxDiscard, b.delivered, story .reassembly r.reassembly, story .rxDiscard r.discard⟩ else none

/-- Only when the course says a variable, or a timer. -/
def Beat.placedAmdSaying (q : Quantity) (b : Beat) : Option PlacedAmd := if (b.said q).isSome then b.placedAmd else none
/-- When the course only says that the timer runs, although it has to run now anyway, nothing tells whether it was stopped before. -/
def Beat.placedAmdTimed (t : RlcTimer) (b : Beat) : Option PlacedAmd :=
  if (b.timer t true).isNone then none else b.placedAmd.filter fun x => !(b.onlyRuns t && (match t with | .rxDiscard => x.discard.was | _ => x.reassembly.was) && amStarts x.snBits x.after_ x.buffer)

/-- `high > low + 1`, with RX_Next as modulus base; or `high = low + 1` and at least one byte segment of the SDU with SN = `low` is missing before the last byte of all received segments of this SDU. -/
def waitsForBytes (snBits next low high : Nat) (buffer : List ReceivedSegment) : Prop :=
  after (2 ^ snBits) next high > after (2 ^ snBits) next ((low + 1) % 2 ^ snBits) ∨ (high = (low + 1) % 2 ^ snBits ∧ missingBefore buffer low = true)
instance (a b c d : Nat) (l : List ReceivedSegment) : Decidable (waitsForBytes a b c d l) := by unfold waitsForBytes; infer_instance

/-- `trigger = RX_Next`; or `trigger = RX_Next + 1` and no byte segment of the SDU with SN = RX_Next is missing before the last byte of all received segments of this SDU;
or `trigger` falls outside of the receiving window and is not equal to RX_Next + AM_Window_Size. -/
def triggerPassed (snBits trigger next : Nat) (buffer : List ReceivedSegment) : Prop :=
  trigger = next ∨ (trigger = (next + 1) % 2 ^ snBits ∧ missingBefore buffer next = false)
    ∨ (inside (2 ^ snBits) next (amWindowSize snBits) trigger = false ∧ trigger ≠ (next + amWindowSize snBits) % 2 ^ snBits)
instance (a b c : Nat) (l : List ReceivedSegment) : Decidable (triggerPassed a b c l) := by unfold triggerPassed; infer_instance

/-- If x >= RX_Next_Highest, with RX_Next as modulus base, RX_Next_Highest becomes x + 1. -/
abbrev amUpdatesNextHighest : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := after (2 ^ x.snBits) x.before.next x.sn ≥ after (2 ^ x.snBits) x.before.next x.before.nextHighest
  demands x := x.after_.nextHighest = (x.sn + 1) % 2 ^ x.snBits
  respected := { snBits := 12, sn := 8, before := ⟨4, 7, 4, 7, 7⟩, after_ := ⟨4, 9, 4, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [9], true⟩, ⟨8, 0, [3], true⟩], hasRxDiscard := true, delivered := [[3]], reassembly := ⟨true, false, false⟩, discard := ⟨true, false, false⟩ }
  broken := { snBits := 12, sn := 8, before := ⟨4, 7, 4, 7, 7⟩, after_ := ⟨4, 8, 4, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [9], true⟩, ⟨8, 0, [3], true⟩], hasRxDiscard := true, delivered := [[3]], reassembly := ⟨true, false, false⟩, discard := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amUpdatesNextHighest.watch : Watch amUpdatesNextHighest where read := look (one (·.placedAmdSaying .rxNextHighest))

/-- If all bytes of the RLC SDU with SN = x are received, it is reassembled from its AMD PDUs, without the headers, and delivered to upper layers. -/
abbrev amDelivers : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "4.2.1.3.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := allReceived x.buffer x.sn = true
  demands x := reassembled x.buffer x.sn ∈ x.delivered
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amDelivers.watch : Watch amDelivers where read := look (one fun b => if b.before.hidden = false ∨ b.delivered ≠ [] then b.placedAmd else none)

/-- Then, if x = RX_Highest_Status, this variable goes to the SN of the first RLC SDU after it of which not all bytes have been received. -/
abbrev amUpdatesHighestStatus : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := allReceived x.buffer x.sn = true ∧ x.sn = x.before.highestStatus
  demands x := x.after_.highestStatus = firstNot (2 ^ x.snBits) (allReceived x.buffer) x.buffer.length ((x.before.highestStatus + 1) % 2 ^ x.snBits)
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 5, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amUpdatesHighestStatus.watch : Watch amUpdatesHighestStatus where read := look (one (·.placedAmdSaying .rxHighestStatus))

/-- And, if x = RX_Next, RX_Next goes to the SN of the first RLC SDU after it of which not all bytes have been received. -/
abbrev amUpdatesNext : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "7.1"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := allReceived x.buffer x.sn = true ∧ x.sn = x.before.next
  demands x := x.after_.next = firstNot (2 ^ x.snBits) (allReceived x.buffer) x.buffer.length ((x.before.next + 1) % 2 ^ x.snBits)
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨5, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amUpdatesNext.watch : Watch amUpdatesNext where read := look (one (·.placedAmdSaying .rxNext))

/-- If t-Reassembly runs, it is stopped and reset, with the variables up to date, if RX_Next_Status_Trigger = RX_Next;
or if RX_Next_Status_Trigger = RX_Next + 1 and no byte segment of the SDU of RX_Next is missing before the last byte of all its received segments;
or if RX_Next_Status_Trigger falls outside of the receiving window and is not equal to RX_Next + AM_Window_Size. Otherwise it goes on. -/
abbrev amStopsReassembly : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.reassembly.was = true
  demands x := x.reassembly.stopped = true ↔
    triggerPassed x.snBits x.before.statusTrigger x.after_.next x.buffer
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, false, false⟩, discard := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amStopsReassembly.watch : Watch amStopsReassembly where read := look (one (·.placedAmdTimed .reassembly))

/-- If it does not run, or no longer, t-Reassembly is started if RX_Next_Highest > RX_Next + 1;
or if RX_Next_Highest = RX_Next + 1 and at least one byte segment of the SDU of RX_Next is missing before the last byte of all its received segments. Otherwise it is not started. -/
abbrev amStartsReassembly : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.reassembly.was = false ∨ x.reassembly.stopped = true
  demands x := x.reassembly.started = true ↔
    waitsForBytes x.snBits x.after_.next x.after_.next x.after_.nextHighest x.buffer
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, false⟩, discard := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amStartsReassembly.watch : Watch amStartsReassembly where read := look (one (·.placedAmdTimed .reassembly))

/-- When t-Reassembly is started so, RX_Next_Status_Trigger becomes RX_Next_Highest. -/
abbrev amSetsStatusTrigger : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := (x.reassembly.was = false ∨ x.reassembly.stopped = true) ∧ waitsForBytes x.snBits x.after_.next x.after_.next x.after_.nextHighest x.buffer
  demands x := x.after_.statusTrigger = x.after_.nextHighest
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 5, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amSetsStatusTrigger.watch : Watch amSetsStatusTrigger where read := look (one fun b => if (b.timer .reassembly true).isSome then b.placedAmdSaying .rxNextStatusTrigger else none)

/-- If t-RxDiscard is configured and runs, it is stopped and reset, with the variables up to date, if RX_Next_Discard_Trigger = RX_Next;
or if RX_Next_Discard_Trigger = RX_Next + 1 and no byte segment of the SDU of RX_Next is missing before the last byte of all its received segments;
or if RX_Next_Discard_Trigger falls outside of the receiving window and is not equal to RX_Next + AM_Window_Size. Otherwise it goes on. -/
abbrev amStopsRxDiscard : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.hasRxDiscard = true ∧ x.discard.was = true
  demands x := x.discard.stopped = true ↔
    triggerPassed x.snBits x.before.discardTrigger x.after_.next x.buffer
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amStopsRxDiscard.watch : Watch amStopsRxDiscard where read := look (one (·.placedAmdTimed .rxDiscard))

/-- If it does not run, or no longer, t-RxDiscard is started if RX_Next_Highest > RX_Next + 1;
or if RX_Next_Highest = RX_Next + 1 and at least one byte segment of the SDU of RX_Next is missing before the last byte of all its received segments. Otherwise it is not started. -/
abbrev amStartsRxDiscard : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.hasRxDiscard = true ∧ (x.discard.was = false ∨ x.discard.stopped = true)
  demands x := x.discard.started = true ↔
    waitsForBytes x.snBits x.after_.next x.after_.next x.after_.nextHighest x.buffer
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amStartsRxDiscard.watch : Watch amStartsRxDiscard where read := look (one (·.placedAmdTimed .rxDiscard))

/-- When t-RxDiscard is started so, RX_Next_Discard_Trigger becomes RX_Next_Highest. -/
abbrev amSetsDiscardTrigger : Rule PlacedAmd where
  sources := [⟨"38.322", "5.2.3.2.3"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.hasRxDiscard = true ∧ (x.discard.was = false ∨ x.discard.stopped = true) ∧ waitsForBytes x.snBits x.after_.next x.after_.next x.after_.nextHighest x.buffer
  demands x := x.after_.discardTrigger = x.after_.nextHighest
  respected := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  broken := { snBits := 12, sn := 4, before := ⟨4, 7, 4, 5, 5⟩, after_ := ⟨6, 7, 6, 7, 5⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨5, 0, [7], true⟩, ⟨6, 1, [9], true⟩, ⟨4, 2, [3], true⟩], hasRxDiscard := true, delivered := [[1, 2, 3]], reassembly := ⟨true, true, true⟩, discard := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amSetsDiscardTrigger.watch : Watch amSetsDiscardTrigger where read := look (one fun b => if (b.timer .rxDiscard true).isSome then b.placedAmdSaying .rxNextDiscardTrigger else none)

/-! ## Expiry of t-Reassembly (5.2.3.2.4) and of t-RxDiscard (5.2.3.2.5) -/

/-- t-Reassembly expires in an AM entity. `before`, `after_`: the variables. `buffer`: what was received of the SDUs of the window. `started`: t-Reassembly is started again.
From: 38.322 5.2.3.2.4 -/
structure AmReassemblyExpiry where
  snBits : Nat
  before : AmVariables
  after_ : AmVariables
  buffer : List ReceivedSegment
  started : Bool
deriving DecidableEq

def Beat.amReassemblyExpiry (b : Beat) : Option AmReassemblyExpiry :=
  if b.act = .expires .reassembly ∧ b.before.config.kind = .am then
    some ⟨b.before.config.receiveBits, b.before.am.vars, b.after.am.vars, b.before.am.buffer, ((b.timer .reassembly false).map (·.started)).getD false⟩ else none
def Beat.amReassemblyExpirySaying (q : Quantity) (b : Beat) : Option AmReassemblyExpiry := if (b.said q).isSome then b.amReassemblyExpiry else none

/-- RX_Highest_Status goes to the SN of the first RLC SDU, from RX_Next_Status_Trigger on, of which not all bytes have been received. -/
abbrev amExpiryUpdatesHighestStatus : Rule AmReassemblyExpiry where
  sources := [⟨"38.322", "5.2.3.2.4"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.after_.highestStatus = firstNot (2 ^ x.snBits) (allReceived x.buffer) x.buffer.length x.before.statusTrigger
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨4, 9, 7, 9, 6⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨4, 9, 6, 9, 6⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], started := true }
  respected_ok := by decide
  broken_ok := by decide
def amExpiryUpdatesHighestStatus.watch : Watch amExpiryUpdatesHighestStatus where read := look (one (·.amReassemblyExpirySaying .rxHighestStatus))

/-- If RX_Next_Highest > RX_Highest_Status + 1, or if RX_Next_Highest = RX_Highest_Status + 1 and at least one byte segment of the SDU of RX_Highest_Status is missing before the last byte of all its received segments, t-Reassembly is started. Otherwise it is not. -/
abbrev amExpiryStartsReassembly : Rule AmReassemblyExpiry where
  sources := [⟨"38.322", "5.2.3.2.4"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.started = true ↔
    waitsForBytes x.snBits x.after_.next x.after_.highestStatus x.after_.nextHighest x.buffer
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨4, 9, 7, 9, 6⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨4, 9, 7, 9, 6⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], started := false }
  respected_ok := by decide
  broken_ok := by decide
def amExpiryStartsReassembly.watch : Watch amExpiryStartsReassembly where read := look (one fun b => if (b.timer .reassembly false).isSome then b.amReassemblyExpiry else none)

/-- And RX_Next_Status_Trigger becomes RX_Next_Highest. -/
abbrev amExpirySetsStatusTrigger : Rule AmReassemblyExpiry where
  sources := [⟨"38.322", "5.2.3.2.4"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := waitsForBytes x.snBits x.after_.next x.after_.highestStatus x.after_.nextHighest x.buffer
  demands x := x.after_.statusTrigger = x.after_.nextHighest
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨4, 9, 7, 9, 6⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨4, 9, 7, 6, 6⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], started := true }
  respected_ok := by decide
  broken_ok := by decide
def amExpirySetsStatusTrigger.watch : Watch amExpirySetsStatusTrigger where read := look (one (·.amReassemblyExpirySaying .rxNextStatusTrigger))

/-- t-RxDiscard expires. `keeps`: what is left in the reception buffer afterwards. `started`: t-RxDiscard is started again.
From: 38.322 5.2.3.2.5 -/
structure RxDiscardExpiry where
  snBits : Nat
  before : AmVariables
  after_ : AmVariables
  buffer : List ReceivedSegment
  keeps : List ReceivedSegment
  started : Bool
deriving DecidableEq

def Beat.rxDiscardExpiry (b : Beat) : Option RxDiscardExpiry :=
  if b.act = .expires .rxDiscard ∧ b.before.config.kind = .am then
    some ⟨b.before.config.receiveBits, b.before.am.vars, b.after.am.vars, b.before.am.buffer, if b.notes.any (fun | .keepsSegments .. => true | _ => false) then b.left b.before.am.buffer b.after.am.buffer else [], ((b.timer .rxDiscard false).map (·.started)).getD false⟩ else none
def Beat.rxDiscardExpirySaying (q : Quantity) (b : Beat) : Option RxDiscardExpiry := if (b.said q).isSome then b.rxDiscardExpiry else none

/-- The AMD PDUs in the reception buffer with SN < RX_Next_Discard_Trigger are discarded. -/
abbrev rxDiscardDiscards : Rule RxDiscardExpiry where
  sources := [⟨"38.322", "5.2.3.2.5"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := ∀ s ∈ x.keeps, ¬ after (2 ^ x.snBits) x.before.next s.sn < after (2 ^ x.snBits) x.before.next x.before.discardTrigger
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨4, 0, [1], false⟩, ⟨8, 0, [9], true⟩], started := true }
  respected_ok := by decide
  broken_ok := by decide
def rxDiscardDiscards.watch : Watch rxDiscardDiscards where read := look (one fun b => if b.notes.any fun | .keepsSegments .. => true | _ => false then b.rxDiscardExpiry else none)

/-- RX_Next goes to the SN of the first RLC SDU, from RX_Next_Discard_Trigger on, of which not all bytes have been received. -/
abbrev rxDiscardUpdatesNext : Rule RxDiscardExpiry where
  sources := [⟨"38.322", "5.2.3.2.5"⟩, ⟨"38.322", "7.1"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.after_.next = firstNot (2 ^ x.snBits) (allReceived x.buffer) x.buffer.length x.before.discardTrigger
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨6, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  respected_ok := by decide
  broken_ok := by decide
def rxDiscardUpdatesNext.watch : Watch rxDiscardUpdatesNext where read := look (one (·.rxDiscardExpirySaying .rxNext))

/-- If RX_Highest_Status then falls outside of the receiving window, it becomes RX_Next. -/
abbrev rxDiscardUpdatesHighestStatus : Rule RxDiscardExpiry where
  sources := [⟨"38.322", "5.2.3.2.5"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.after_.window x.snBits x.before.highestStatus = false
  demands x := x.after_.highestStatus = x.after_.next
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 4, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  respected_ok := by decide
  broken_ok := by decide
def rxDiscardUpdatesHighestStatus.watch : Watch rxDiscardUpdatesHighestStatus where read := look (one (·.rxDiscardExpirySaying .rxHighestStatus))

/-- If RX_Next_Highest > RX_Next + 1, or if RX_Next_Highest = RX_Next + 1 and at least one byte segment of the SDU of RX_Next is missing before the last byte of all its received segments, t-RxDiscard is started. Otherwise it is not. -/
abbrev rxDiscardStartsAgain : Rule RxDiscardExpiry where
  sources := [⟨"38.322", "5.2.3.2.5"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.started = true ↔
    waitsForBytes x.snBits x.after_.next x.after_.next x.after_.nextHighest x.buffer
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := false }
  respected_ok := by decide
  broken_ok := by decide
def rxDiscardStartsAgain.watch : Watch rxDiscardStartsAgain where read := look (one fun b => if (b.timer .rxDiscard false).isSome then b.rxDiscardExpiry else none)

/-- And RX_Next_Discard_Trigger becomes RX_Next_Highest. -/
abbrev rxDiscardSetsTrigger : Rule RxDiscardExpiry where
  sources := [⟨"38.322", "5.2.3.2.5"⟩, ⟨"38.322", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := waitsForBytes x.snBits x.after_.next x.after_.next x.after_.nextHighest x.buffer
  demands x := x.after_.discardTrigger = x.after_.nextHighest
  respected := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 9⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  broken := { snBits := 12, before := ⟨4, 9, 4, 6, 6⟩, after_ := ⟨7, 9, 7, 6, 6⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [7], true⟩, ⟨8, 0, [9], true⟩], keeps := [⟨8, 0, [9], true⟩], started := true }
  respected_ok := by decide
  broken_ok := by decide
def rxDiscardSetsTrigger.watch : Watch rxDiscardSetsTrigger where read := look (one (·.rxDiscardExpirySaying .rxNextDiscardTrigger))

/-! ## PDUs with reserved or invalid values (5.6.1, 6.2.3.8) -/

/-- Any PDU received by an RLC entity. `discarded`: the entity discards it, and does nothing of what it asks. `discardedIfZero`: what 38.322 prescribes for the same PDU with all its R bits at 0.
From: 38.322 5.6.1, 38.322 6.2.3.8 -/
structure ReceivedPdu where
  config : EntityConfig
  pdu : Octets
  discarded : Bool
  discardedIfZero : Bool := false
deriving DecidableEq

/-- The PDU with all its R bits at 0. -/
def withoutReserved (c : EntityConfig) (pdu : Octets) : Octets :=
  let first (mask : UInt8) : Octets := match pdu with | o :: r => (o &&& mask) :: r | [] => []
  match c.kind with
  | .umReceiving => if bitsAt pdu 0 2 = 0 then first 0xc0 else if c.receiveBits = 12 then first 0xcf else pdu
  | .am =>
    if dcField pdu = 1 then (if c.receiveBits = 18 then first 0xf3 else pdu) else if cptField pdu ≠ 0 then pdu else
    match readStatus c.sendBits pdu with | some s => if s.reserved.all (· == 0) then pdu else statusPdu c.sendBits s.ack s.nacks | none => pdu
  | _ => pdu

/-- What the course shows of a received PDU: the entity says that it discards it, or it does something with it. With nothing shown, a PDU that had to be discarded was. -/
def Beat.receivedPdu (b : Beat) : Option ReceivedPdu := match b.act with
  | .receives p =>
    let c := b.before.config; let e := b.before; let bad (p : Octets) : Bool := reservedType c.kind p || invalidValues c p
    let used := b.notes.any fun | .places | .delivers _ | .indicatesDelivery _ | .considers .. => true | _ => false
    let p' := withoutReserved c p
    let old := match c.kind with
      | .umReceiving => let h := umdHeader c.receiveBits p'; umFate c.receiveBits (e.um.start c h.sn).vars h.sn == .discarded
      | .am => dcField p' == 1 && amFate c.receiveBits e.am.vars e.am.buffer ((amdHeader c.receiveBits p').segment p') == .discarded
      | _ => false
    let made (d : Bool) : Option ReceivedPdu := some ⟨c, p, d, bad p' || old⟩
    if b.after.exists_ = false then none else if used then made false else if b.notes.contains .discards then made true else if bad p && !e.hidden then made true else none
  | _ => none

/-- A PDU with a reserved value, that is a control PDU whose type is not 000, is discarded. -/
abbrev discardsReservedType : Rule ReceivedPdu where
  sources := [⟨"38.322", "5.6.1"⟩, ⟨"38.322", "6.2.3.9"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := reservedType x.config.kind x.pdu = true
  demands x := x.discarded = true
  respected := { config := { kind := .am, channel := .dtch }, pdu := [0x70, 0, 0], discarded := true, discardedIfZero := true }
  broken := { config := { kind := .am, channel := .dtch }, pdu := [0x70, 0, 0], discarded := false, discardedIfZero := true }
  respected_ok := by decide
  broken_ok := by decide
def discardsReservedType.watch : Watch discardsReservedType where read := look (one Beat.receivedPdu)

/-- A PDU with an invalid value is discarded: a field or the Data field cut short, an SO of 0 for a segment that is not the first, a NACK range of 0, an SOend before the SOstart of the same SDU. -/
abbrev discardsInvalid : Rule ReceivedPdu where
  sources := [⟨"38.322", "5.6.1"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := invalidValues x.config x.pdu = true
  demands x := x.discarded = true
  respected := { config := { kind := .umReceiving, channel := .dtch }, pdu := [0x80, 5, 0, 0, 7], discarded := true, discardedIfZero := true }
  broken := { config := { kind := .umReceiving, channel := .dtch }, pdu := [0x80, 5, 0, 0, 7], discarded := false, discardedIfZero := true }
  respected_ok := by decide
  broken_ok := by decide
def discardsInvalid.watch : Watch discardsInvalid where read := look (one Beat.receivedPdu)

/-- The receiving entity ignores R bits: a PDU where some are 1 is discarded or not as the same PDU with 0 there. -/
abbrev ignoresReservedBits : Rule ReceivedPdu where
  sources := [⟨"38.322", "6.2.3.8"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := withoutReserved x.config x.pdu ≠ x.pdu
  demands x := x.discarded = x.discardedIfZero
  respected := { config := { kind := .am, channel := .dtch, receiveBits := 18 }, pdu := [0x8c, 0, 0, 7], discarded := false }
  broken := { config := { kind := .am, channel := .dtch, receiveBits := 18 }, pdu := [0x8c, 0, 0, 7], discarded := true }
  respected_ok := by decide
  broken_ok := by decide
def ignoresReservedBits.watch : Watch ignoresReservedBits where read := look (one Beat.receivedPdu)

end FiveG.NrRlc
