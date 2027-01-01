import FiveG.NrRlc.Formats

/-! Unacknowledged mode (38.322 4.2.1.2, 5.2.2). -/
namespace FiveG.NrRlc

/-! ## Transmit operations (5.2.2.1) -/

/-- A UMD PDU submitted by a transmitting UM RLC entity. `next`: TX_Next before. `nextAfter`: TX_Next after, when the course says it. `isLast`: the PDU carries the last byte of its SDU.
From: 38.322 5.2.2.1.1 -/
structure SubmittedUmd where
  snBits : Nat
  next : Nat
  header : DataHeader
  isSegment : Bool
  isLast : Bool
  nextAfter : Option Nat
deriving DecidableEq

def Beat.submittedUmd (b : Beat) : Option SubmittedUmd := match b.before.config.kind, b.dataPdu?, b.carried with
  | .umTransmitting, some p, some c => some ⟨b.before.config.sendBits, b.before.tx.next, umdHeader b.before.config.sendBits p, !c.isWhole, c.isLast, b.said .txNext⟩
  | _, _, _ => none

/-- The SN of a UMD PDU that contains a segment of an RLC SDU is TX_Next. -/
abbrev umdSnIsNext : Rule SubmittedUmd where
  sources := [⟨"38.322", "5.2.2.1.1"⟩, ⟨"38.322", "6.2.3.3"⟩, ⟨"38.322", "4.2.1.2.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity"]
  applies x := x.isSegment = true
  demands x := x.header.sn = some x.next
  respected := ⟨6, 63, ⟨2, some 63, some 4, 0, 3⟩, true, true, some 0⟩
  broken := ⟨6, 63, ⟨2, some 0, some 4, 0, 3⟩, true, true, some 0⟩
  respected_ok := by decide
  broken_ok := by decide
def umdSnIsNext.watch : Watch umdSnIsNext where read := look (one Beat.submittedUmd)

/-- When the segment maps to the last byte of the SDU, TX_Next is incremented by one, modulo 64 or 4096. -/
abbrev umIncrementsNext : Rule SubmittedUmd where
  sources := [⟨"38.322", "5.2.2.1.1"⟩, ⟨"38.322", "6.2.3.3"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity"]
  applies x := x.isSegment = true ∧ x.isLast = true ∧ x.nextAfter ≠ none
  demands x := x.nextAfter = some ((x.next + 1) % 2 ^ x.snBits)
  respected := ⟨6, 63, ⟨2, some 63, some 4, 0, 3⟩, true, true, some 0⟩
  broken := ⟨6, 63, ⟨2, some 63, some 4, 0, 3⟩, true, true, some 63⟩
  respected_ok := by decide
  broken_ok := by decide
def umIncrementsNext.watch : Watch umIncrementsNext where read := look (one Beat.submittedUmd)

/-! ## Reception of a UMD PDU (5.2.2.2.2) -/

/-- A UMD PDU, with no reserved or invalid value, received by a receiving UM RLC entity. `vars`: the variables before. `data`: the PDU without its header.
`fates`: what the entity does with it, all that holds of: delivered at once, discarded, placed in the reception buffer. `delivered`: the SDUs delivered because of it.
From: 38.322 5.2.2.2.1, 38.322 5.2.2.2.2 -/
structure ReceivedUmd where
  snBits : Nat
  vars : UmVariables
  sn : Option Nat
  data : Octets
  fates : List Fate
  delivered : List Octets
deriving DecidableEq

/-- A situation only when the course shows what was done with the PDU: it says that it was discarded or placed, or an SDU was delivered, or had to be and was not. -/
def Beat.receivedUmd (b : Beat) : Option ReceivedUmd := match b.act with
  | .receives p =>
    let c := b.before.config
    if c.kind ≠ .umReceiving ∨ b.after.exists_ = false ∨ invalidValues c p = true then none else
    let h := umdHeader c.receiveBits p; let v := (b.before.um.start c h.sn).vars
    let said := (if b.notes.contains .places then [Fate.placed] else []) ++ (if b.notes.contains .discards then [.discarded] else []) ++ (if h.sn = none ∧ b.delivered ≠ [] then [.delivered] else [])
    let fates := if said = [] ∧ h.sn ≠ none ∧ b.delivered ≠ [] then [.placed] else said
    if fates ≠ [] ∨ (h.sn = none ∧ b.before.hidden = false) then some ⟨c.receiveBits, v, h.sn, p.drop h.length, fates, b.delivered⟩ else none
  | _ => none

/-- The entity delivers a received UMD PDU after removing its header, or discards it, or places it in the reception buffer: one of the three. -/
abbrev umOneFate : Rule ReceivedUmd where
  sources := [⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies _ := True
  demands x := x.fates.length = 1
  respected := ⟨6, ⟨4, 7, 7⟩, some 5, [1, 2], [.placed], []⟩
  broken := ⟨6, ⟨4, 7, 7⟩, some 5, [1, 2], [.placed, .discarded], []⟩
  respected_ok := by decide
  broken_ok := by decide
def umOneFate.watch : Watch umOneFate where read := look (one Beat.receivedUmd)

/-- Without an SN in the header, the entity removes the header and delivers the RLC SDU to upper layers. -/
abbrev umDeliversWithoutSn : Rule ReceivedUmd where
  sources := [⟨"38.322", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.sn = none
  demands x := x.fates = [.delivered] ∧ x.delivered = [x.data]
  respected := ⟨6, ⟨4, 7, 7⟩, none, [1, 2], [.delivered], [[1, 2]]⟩
  broken := ⟨6, ⟨4, 7, 7⟩, none, [1, 2], [.delivered], [[0, 1, 2]]⟩
  respected_ok := by decide
  broken_ok := by decide
def umDeliversWithoutSn.watch : Watch umDeliversWithoutSn where read := look (one Beat.receivedUmd)

/-- Otherwise, if (RX_Next_Highest - UM_Window_Size) <= SN < RX_Next_Reassembly, it discards the PDU. -/
abbrev umDiscardsOld : Rule ReceivedUmd where
  sources := [⟨"38.322", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := ∃ sn ∈ x.sn, after (2 ^ x.snBits) (x.vars.base x.snBits) sn < after (2 ^ x.snBits) (x.vars.base x.snBits) x.vars.nextReassembly
  demands x := x.fates = [.discarded]
  respected := ⟨6, ⟨4, 7, 7⟩, some 40, [1, 2], [.discarded], []⟩
  broken := ⟨6, ⟨4, 7, 7⟩, some 40, [1, 2], [.placed], []⟩
  respected_ok := by decide
  broken_ok := by decide
def umDiscardsOld.watch : Watch umDiscardsOld where read := look (one Beat.receivedUmd)

/-- Otherwise, it places the PDU in the reception buffer. -/
abbrev umPlacesOther : Rule ReceivedUmd where
  sources := [⟨"38.322", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := ∃ sn ∈ x.sn, ¬ after (2 ^ x.snBits) (x.vars.base x.snBits) sn < after (2 ^ x.snBits) (x.vars.base x.snBits) x.vars.nextReassembly
  demands x := x.fates = [.placed]
  respected := ⟨6, ⟨4, 7, 7⟩, some 5, [1, 2], [.placed], []⟩
  broken := ⟨6, ⟨4, 7, 7⟩, some 5, [1, 2], [.discarded], []⟩
  respected_ok := by decide
  broken_ok := by decide
def umPlacesOther.watch : Watch umPlacesOther where read := look (one Beat.receivedUmd)

/-! ## A UMD PDU placed in the reception buffer (5.2.2.2.3) -/

/-- A UMD PDU with SN = `sn` was placed in the reception buffer. `before`, `after_`: the variables before and after. `buffer`: the segments not reassembled yet, those of this PDU included; `keeps`: the ones left afterwards, when the course says it.
`reassembledSns`: the SNs whose SDU was reassembled and delivered before: all those of the window, and some that have left it. `delivered`: the SDUs delivered now. `timer`: t-Reassembly.
From: 38.322 5.2.2.2.3 -/
structure PlacedUmd where
  snBits : Nat
  sn : Nat
  before : UmVariables
  after_ : UmVariables
  buffer : List ReceivedSegment
  reassembledSns : List Nat
  keeps : List ReceivedSegment := []
  delivered : List Octets := []
  timer : TimerStory
deriving DecidableEq

def Beat.saysKept (b : Beat) : Bool := b.notes.any fun | .keepsSegments .. => true | _ => false

def Beat.placedUmd (b : Beat) : Option PlacedUmd := match b.act with
  | .receives p =>
    let c := b.before.config
    if c.kind ≠ .umReceiving ∨ b.after.exists_ = false ∨ invalidValues c p = true then none else
    let h := umdHeader c.receiveBits p; let u := b.before.um.start c h.sn; let t := (b.timer .reassembly u.running).getD ⟨u.running, false, false⟩
    match h.sn with
    | some x => if fateSaid b.notes (umFate c.receiveBits u.vars (some x)) = .placed then
        let l := h.segment p :: u.buffer
        some ⟨c.receiveBits, x, u.vars, b.after.um.vars, l, u.delivered, if b.saysKept then b.left l b.after.um.buffer else [], b.delivered, t⟩ else none
    | none => none
  | _ => none

/-- Only when the course says a variable, the timer, or what is kept. -/
def Beat.placedUmdSaying (q : Quantity) (b : Beat) : Option PlacedUmd := if (b.said q).isSome then b.placedUmd else none
/-- When the course only says that the timer runs, although it has to run now anyway, nothing tells whether it was stopped before. -/
def Beat.placedUmdTimed (b : Beat) : Option PlacedUmd :=
  if (b.timer .reassembly true).isNone then none else b.placedUmd.filter fun x => !(x.timer.was && b.onlyRuns .reassembly && umStarts x.snBits x.after_ x.buffer)
def Beat.placedUmdKept (b : Beat) : Option PlacedUmd := if b.saysKept then b.placedUmd else none
def Beat.placedUmdSeen (b : Beat) : Option PlacedUmd := if b.before.hidden = false ∨ b.delivered ≠ [] then b.placedUmd else none

/-- If all byte segments with SN = x are received, the entity reassembles the RLC SDU from them, without the headers, and delivers it to upper layers. -/
abbrev umDelivers : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "4.2.1.2.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := allReceived x.buffer x.sn = true
  demands x := reassembled x.buffer x.sn ∈ x.delivered
  respected := { snBits := 6, sn := 4, before := ⟨4, 7, 7⟩, after_ := ⟨6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 keeps := [⟨6, 1, [8], true⟩], delivered := [[1, 2, 3]], timer := ⟨true, false, false⟩ }
  broken := { snBits := 6, sn := 4, before := ⟨4, 7, 7⟩, after_ := ⟨6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 delivered := [[1, 2]], timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umDelivers.watch : Watch umDelivers where read := look (one Beat.placedUmdSeen)

/-- Then, if x = RX_Next_Reassembly, this variable goes to the first SN after it that has not been reassembled and delivered. -/
abbrev umUpdatesNextReassembly : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := allReceived x.buffer x.sn = true ∧ x.sn = x.before.nextReassembly
  demands x := x.after_.nextReassembly = firstNot (2 ^ x.snBits) (x.reassembledSns.contains ·) x.reassembledSns.length ((x.before.nextReassembly + 1) % 2 ^ x.snBits)
  respected := { snBits := 6, sn := 4, before := ⟨4, 7, 7⟩, after_ := ⟨6, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 keeps := [⟨6, 1, [8], true⟩], delivered := [[1, 2, 3]], timer := ⟨true, false, false⟩ }
  broken := { snBits := 6, sn := 4, before := ⟨4, 7, 7⟩, after_ := ⟨5, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 delivered := [[1, 2, 3]], timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umUpdatesNextReassembly.watch : Watch umUpdatesNextReassembly where read := look (one (·.placedUmdSaying .rxNextReassembly))

/-- Otherwise, if x falls outside of the reassembly window, RX_Next_Highest becomes x + 1. -/
abbrev umUpdatesNextHighest : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := allReceived x.buffer x.sn = false ∧ x.before.window x.snBits x.sn = false
  demands x := x.after_.nextHighest = (x.sn + 1) % 2 ^ x.snBits
  respected := { snBits := 6, sn := 37, before := ⟨4, 7, 7⟩, after_ := ⟨6, 38, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], reassembledSns := [5],
                 keeps := [⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], timer := ⟨true, false, false⟩ }
  broken := { snBits := 6, sn := 37, before := ⟨4, 7, 7⟩, after_ := ⟨4, 7, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], reassembledSns := [5], timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umUpdatesNextHighest.watch : Watch umUpdatesNextHighest where read := look (one (·.placedUmdSaying .rxNextHighest))

/-- And the UMD PDUs whose SN falls outside of the window, as RX_Next_Highest now places it, are discarded. -/
abbrev umDiscardsOutside : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := allReceived x.buffer x.sn = false ∧ x.before.window x.snBits x.sn = false
  demands x := ∀ s ∈ x.keeps, x.after_.window x.snBits s.sn = true
  respected := { snBits := 6, sn := 37, before := ⟨4, 7, 7⟩, after_ := ⟨6, 38, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], reassembledSns := [5],
                 keeps := [⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], timer := ⟨true, false, false⟩ }
  broken := { snBits := 6, sn := 37, before := ⟨4, 7, 7⟩, after_ := ⟨6, 38, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], reassembledSns := [5],
                 keeps := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umDiscardsOutside.watch : Watch umDiscardsOutside where read := look (one Beat.placedUmdKept)

/-- And, if RX_Next_Reassembly falls outside of this window, it goes to the first SN, from (RX_Next_Highest - UM_Window_Size) on, that has not been reassembled and delivered. -/
abbrev umPullsNextReassembly : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := allReceived x.buffer x.sn = false ∧ x.before.window x.snBits x.sn = false ∧ x.after_.window x.snBits x.before.nextReassembly = false
  demands x := x.after_.nextReassembly = firstNot (2 ^ x.snBits) (x.reassembledSns.contains ·) x.reassembledSns.length (x.after_.base x.snBits)
  respected := { snBits := 6, sn := 36, before := ⟨4, 7, 7⟩, after_ := ⟨6, 37, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨36, 0, [9], false⟩], reassembledSns := [5],
                 keeps := [⟨6, 1, [8], true⟩, ⟨36, 0, [9], false⟩], timer := ⟨true, false, false⟩ }
  broken := { snBits := 6, sn := 36, before := ⟨4, 7, 7⟩, after_ := ⟨5, 37, 7⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨36, 0, [9], false⟩], reassembledSns := [5], timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umPullsNextReassembly.watch : Watch umPullsNextReassembly where read := look (one (·.placedUmdSaying .rxNextReassembly))

/-- With the variables up to date, t-Reassembly, if it runs, is stopped and reset if RX_Timer_Trigger <= RX_Next_Reassembly;
or if RX_Timer_Trigger falls outside of the reassembly window and is not equal to RX_Next_Highest;
or if RX_Next_Highest = RX_Next_Reassembly + 1 and no byte segment of the SDU of RX_Next_Reassembly is missing before the last byte of all its received segments. Otherwise it goes on. -/
abbrev umStopsReassembly : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.timer.was = true
  demands x := x.timer.stopped = true ↔
    let m := 2 ^ x.snBits; let v := x.after_
    (after m (v.base x.snBits) x.before.timerTrigger ≤ after m (v.base x.snBits) v.nextReassembly ∨
      (v.window x.snBits x.before.timerTrigger = false ∧ x.before.timerTrigger ≠ v.nextHighest) ∨
      (v.nextHighest = (v.nextReassembly + 1) % m ∧ missingBefore x.buffer v.nextReassembly = false))
  respected := { snBits := 6, sn := 4, before := ⟨4, 8, 5⟩, after_ := ⟨6, 8, 8⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨7, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 keeps := [⟨7, 1, [8], true⟩], delivered := [[1, 2, 3]], timer := ⟨true, true, true⟩ }
  broken := { snBits := 6, sn := 4, before := ⟨4, 8, 5⟩, after_ := ⟨6, 8, 5⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨7, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 delivered := [[1, 2, 3]], timer := ⟨true, false, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umStopsReassembly.watch : Watch umStopsReassembly where read := look (one Beat.placedUmdTimed)

/-- Then, if it does not run, or no longer, it is started if RX_Next_Highest > RX_Next_Reassembly + 1; or if RX_Next_Highest = RX_Next_Reassembly + 1
and at least one byte segment of the SDU of RX_Next_Reassembly is missing before the last byte of all its received segments. Otherwise it is not started. -/
abbrev umStartsReassembly : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.timer.was = false ∨ x.timer.stopped = true
  demands x := x.timer.started = true ↔
    let m := 2 ^ x.snBits; let v := x.after_
    (after m (v.base x.snBits) v.nextHighest > after m (v.base x.snBits) ((v.nextReassembly + 1) % m) ∨
      (v.nextHighest = (v.nextReassembly + 1) % m ∧ missingBefore x.buffer v.nextReassembly = true))
  respected := { snBits := 6, sn := 4, before := ⟨4, 8, 5⟩, after_ := ⟨6, 8, 8⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨7, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 keeps := [⟨7, 1, [8], true⟩], delivered := [[1, 2, 3]], timer := ⟨true, true, true⟩ }
  broken := { snBits := 6, sn := 4, before := ⟨4, 8, 5⟩, after_ := ⟨6, 8, 5⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨7, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 delivered := [[1, 2, 3]], timer := ⟨true, true, false⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umStartsReassembly.watch : Watch umStartsReassembly where read := look (one Beat.placedUmdTimed)

/-- When it is started so, RX_Timer_Trigger becomes RX_Next_Highest. -/
abbrev umSetsTrigger : Rule PlacedUmd where
  sources := [⟨"38.322", "5.2.2.2.3"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := (x.timer.was = false ∨ x.timer.stopped = true) ∧ waitsFor (2 ^ x.snBits) (x.after_.base x.snBits) x.after_.nextReassembly x.after_.nextHighest x.buffer = true
  demands x := x.after_.timerTrigger = x.after_.nextHighest
  respected := { snBits := 6, sn := 4, before := ⟨4, 8, 5⟩, after_ := ⟨6, 8, 8⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨7, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 keeps := [⟨7, 1, [8], true⟩], delivered := [[1, 2, 3]], timer := ⟨true, true, true⟩ }
  broken := { snBits := 6, sn := 4, before := ⟨4, 8, 5⟩, after_ := ⟨6, 8, 6⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨7, 1, [8], true⟩, ⟨4, 2, [3], true⟩], reassembledSns := [5],
                 delivered := [[1, 2, 3]], timer := ⟨true, true, true⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umSetsTrigger.watch : Watch umSetsTrigger where read := look (one fun b => if (b.timer .reassembly true).isSome then b.placedUmdSaying .rxTimerTrigger else none)

/-! ## Expiry of t-Reassembly (5.2.2.2.4) -/

/-- t-Reassembly expires in a receiving UM RLC entity. `before`, `after_`: the variables. `buffer`, `keeps`: the segments not reassembled, before and, when the course says it, after. `reassembledSns`: the SNs whose SDU was reassembled: all those of the window, and some that have left it.
`detected`: the SNs of which the entity finds that something was lost. `started`: t-Reassembly is started again.
From: 38.322 5.2.2.2.4 -/
structure UmReassemblyExpiry where
  snBits : Nat
  before : UmVariables
  after_ : UmVariables
  buffer : List ReceivedSegment
  reassembledSns : List Nat
  keeps : List ReceivedSegment := []
  detected : List Nat := []
  started : Bool := false
deriving DecidableEq

def Beat.umExpiry (b : Beat) : Option UmReassemblyExpiry :=
  let u := b.before.um
  if b.act = .expires .reassembly ∧ b.before.config.kind = .umReceiving then
    some ⟨b.before.config.receiveBits, u.vars, b.after.um.vars, u.buffer, u.delivered, if b.saysKept then b.left u.buffer b.after.um.buffer else [], (b.notes.findSome? fun | .detectsLoss l => some l | _ => none).getD [], ((b.timer .reassembly false).map (·.started)).getD false⟩
  else none
def Beat.umExpirySaying (q : Quantity) (b : Beat) : Option UmReassemblyExpiry := if (b.said q).isSome then b.umExpiry else none
def Beat.umExpiryTimed (b : Beat) : Option UmReassemblyExpiry := if (b.timer .reassembly false).isSome then b.umExpiry else none
def Beat.umExpiryKept (b : Beat) : Option UmReassemblyExpiry := if b.saysKept then b.umExpiry else none
def Beat.umExpiryDetecting (b : Beat) : Option UmReassemblyExpiry := if b.notes.any fun | .detectsLoss _ => true | _ => false then b.umExpiry else none

/-- RX_Next_Reassembly goes to the first SN, from RX_Timer_Trigger on, that has not been reassembled. -/
abbrev umExpiryUpdates : Rule UmReassemblyExpiry where
  sources := [⟨"38.322", "5.2.2.2.4"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies _ := True
  demands x := x.after_.nextReassembly = firstNot (2 ^ x.snBits) (x.reassembledSns.contains ·) x.reassembledSns.length x.before.timerTrigger
  respected := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  broken := ⟨6, ⟨4, 9, 6⟩, ⟨6, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  respected_ok := by decide
  broken_ok := by decide
def umExpiryUpdates.watch : Watch umExpiryUpdates where read := look (one (·.umExpirySaying .rxNextReassembly))

/-- All segments with an SN below the updated RX_Next_Reassembly are discarded. -/
abbrev umExpiryDiscards : Rule UmReassemblyExpiry where
  sources := [⟨"38.322", "5.2.2.2.4"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies _ := True
  demands x := ∀ s ∈ x.keeps, ¬ after (2 ^ x.snBits) (x.after_.base x.snBits) s.sn < after (2 ^ x.snBits) (x.after_.base x.snBits) x.after_.nextReassembly
  respected := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  broken := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [4, 5], true⟩
  respected_ok := by decide
  broken_ok := by decide
def umExpiryDiscards.watch : Watch umExpiryDiscards where read := look (one Beat.umExpiryKept)

/-- If RX_Next_Highest > RX_Next_Reassembly + 1, or if RX_Next_Highest = RX_Next_Reassembly + 1 and at least one byte segment of the SDU of RX_Next_Reassembly is missing before the last byte of all its received segments,
t-Reassembly is started. Otherwise it is not. -/
abbrev umExpiryStarts : Rule UmReassemblyExpiry where
  sources := [⟨"38.322", "5.2.2.2.4"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies _ := True
  demands x := x.started = true ↔
    let m := 2 ^ x.snBits; let v := x.after_
    (after m (v.base x.snBits) v.nextHighest > after m (v.base x.snBits) ((v.nextReassembly + 1) % m) ∨
      (v.nextHighest = (v.nextReassembly + 1) % m ∧ missingBefore x.buffer v.nextReassembly = true))
  respected := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  broken := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 6⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], false⟩
  respected_ok := by decide
  broken_ok := by decide
def umExpiryStarts.watch : Watch umExpiryStarts where read := look (one Beat.umExpiryTimed)

/-- And RX_Timer_Trigger becomes RX_Next_Highest. -/
abbrev umExpirySetsTrigger : Rule UmReassemblyExpiry where
  sources := [⟨"38.322", "5.2.2.2.4"⟩, ⟨"38.322", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := waitsFor (2 ^ x.snBits) (x.after_.base x.snBits) x.after_.nextReassembly x.after_.nextHighest x.buffer = true
  demands x := x.after_.timerTrigger = x.after_.nextHighest
  respected := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  broken := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 6⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  respected_ok := by decide
  broken_ok := by decide
def umExpirySetsTrigger.watch : Watch umExpirySetsTrigger where read := look (one (·.umExpirySaying .rxTimerTrigger))

/-- The entity detects the loss of RLC SDU segments at lower layers. t-Reassembly serves this: when it expires, something was lost of each SDU with an SN below RX_Timer_Trigger that still waits for reassembly; and nothing was lost of an SDU already reassembled. -/
abbrev umDetectsLoss : Rule UmReassemblyExpiry where
  sources := [⟨"38.322", "4.2.1.2.3"⟩, ⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.detected ≠ [] ∨ ∃ s ∈ x.buffer, after (2 ^ x.snBits) (x.before.base x.snBits) s.sn < after (2 ^ x.snBits) (x.before.base x.snBits) x.before.timerTrigger
  demands x := (∀ sn ∈ x.detected, sn ∉ x.reassembledSns) ∧ ∀ s ∈ x.buffer, after (2 ^ x.snBits) (x.before.base x.snBits) s.sn < after (2 ^ x.snBits) (x.before.base x.snBits) x.before.timerTrigger → s.sn ∈ x.detected
  respected := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  broken := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [], true⟩
  respected_ok := by decide
  broken_ok := by decide
def umDetectsLoss.watch : Watch umDetectsLoss where read := look (one Beat.umExpiryDetecting)

/-- It discards the UMD PDUs that cannot be re-assembled into an RLC SDU because a UMD PDU of this SDU was lost. -/
abbrev umDiscardsUnassemblable : Rule UmReassemblyExpiry where
  sources := [⟨"38.322", "4.2.1.2.3"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := ∃ s ∈ x.buffer, s.sn ∈ x.detected
  demands x := ∀ s ∈ x.keeps, s.sn ∉ x.detected
  respected := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨8, 0, [1], false⟩], [4, 5], true⟩
  broken := ⟨6, ⟨4, 9, 6⟩, ⟨7, 9, 9⟩, [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [6], [⟨4, 0, [1], false⟩, ⟨8, 0, [1], false⟩], [4, 5], true⟩
  respected_ok := by decide
  broken_ok := by decide
def umDiscardsUnassemblable.watch : Watch umDiscardsUnassemblable where read := look (one fun b => if b.umExpiryKept.isSome then b.umExpiryDetecting else none)

end FiveG.NrRlc
