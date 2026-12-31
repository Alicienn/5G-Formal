import FiveG.NrPdcp.Entity

/-! What a receiving PDCP entity does with the PDCP Data PDUs that it gets, when t-Reordering expires, and with a PDCP SN gap report (38.323 5.2.2, 5.16.2). -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets TimerStory)

/-! ## What is said in one moment -/

/-- The entity just after the event, if it does what 38.323 prescribes. -/
def Moment.prescribed (b : Moment) : PdcpEntity := b.before.effect b.act b.notes b.as_

/-- The entity is configured, established, re-established, suspended or released: other rules tell what happens then. -/
def Moment.setsUp (b : Moment) : Bool := match b.act with
  | .configured _ | .establishmentAsked | .reestablishmentAsked _ | .suspendAsked | .releaseAsked | .upperLayersUnseen => true
  | _ => false

/-- A Data PDU received that the entity can process. -/
def Moment.reception (b : Moment) : Option DataReception := match b.act with | .receives l p => b.before.reception l p b.notes | _ => none

/-- Nobody saw whether it delivers something. -/
def Moment.silent (b : Moment) : Bool := b.before.hidden && b.delivered.isEmpty

/-- The course says something of t-Reordering. When a timer that ran is said to run, or to be started, and it had to be stopped and started again (`again`), this is what it means. -/
def Moment.reordering (b : Moment) (was again : Bool) : Option TimerStory := (b.timer was).map fun s => if was && again && !b.notes.contains (.runs false) && (b.onlyRuns || s.started) then ⟨was, true, true⟩ else s

/-! ## The COUNT of a received PDU -/

/-- The COUNT that an entity finds for a PDCP Data PDU received. `sn`: RCVD_SN. `deliv`: RX_DELIV. `found`: RCVD_COUNT.
From: 38.323 5.2.2.1
Also: RCVD_COUNT, RCVD_HFN, RCVD_SN -/
structure CountFound where
  snBits : Nat
  sn : Nat
  deliv : Nat
  found : Nat
deriving DecidableEq

/-- The course gives it, or it is the COUNT with which the PDU was deciphered or verified. -/
def Moment.countFound (b : Moment) : List CountFound := match b.reception with
  | some d => ((b.first fun | .determines n => some n | .protects _ (some u) => some u.count | _ => none).map fun n => ⟨b.before.config.receiveBits, d.sn, d.before.deliv, n⟩).toList
  | none => []

/-- When RCVD_SN < SN(RX_DELIV) - Window_Size, RCVD_HFN = HFN(RX_DELIV) + 1. -/
abbrev hfnAfter : Rule CountFound where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "6.3.5"⟩, ⟨"38.323", "7.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := (x.sn : Int) < snOf x.snBits x.deliv - windowSize x.snBits
  demands x := x.found = (hfnOf x.snBits x.deliv + 1) * 2 ^ x.snBits + x.sn
  respected := ⟨12, 3, 4095, 4099⟩
  broken := ⟨12, 3, 4095, 3⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hfnAfter.watch : Watch hfnAfter where read := observe (atOnce Moment.countFound)

/-- When RCVD_SN >= SN(RX_DELIV) + Window_Size, RCVD_HFN = HFN(RX_DELIV) - 1. With an HFN of 0 there is no such COUNT, and the entity can find none. -/
abbrev hfnBefore : Rule CountFound where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "6.3.5"⟩, ⟨"38.323", "7.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.sn ≥ snOf x.snBits x.deliv + windowSize x.snBits
  demands x := x.found + 2 ^ x.snBits = hfnOf x.snBits x.deliv * 2 ^ x.snBits + x.sn
  respected := ⟨12, 4095, 4099, 4095⟩
  broken := ⟨12, 4095, 4099, 8191⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hfnBefore.watch : Watch hfnBefore where read := observe (atOnce Moment.countFound)

/-- Otherwise RCVD_HFN = HFN(RX_DELIV). -/
abbrev hfnSame : Rule CountFound where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "6.3.5"⟩, ⟨"38.323", "7.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := ¬ (x.sn : Int) < snOf x.snBits x.deliv - windowSize x.snBits ∧ ¬ x.sn ≥ snOf x.snBits x.deliv + windowSize x.snBits
  demands x := x.found = hfnOf x.snBits x.deliv * 2 ^ x.snBits + x.sn
  respected := ⟨12, 5, 4099, 4101⟩
  broken := ⟨12, 5, 4099, 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hfnSame.watch : Watch hfnSame where read := observe (atOnce Moment.countFound)

/-! ## Discarded or stored -/

/-- What an entity does with a PDCP Data PDU received, once its COUNT is found. `known`: a PDCP Data PDU with this COUNT was received before. `fails`: its integrity verification fails. `discarded`: the entity discards it, or stores its SDU; `none` when nothing shows it.
`delivers`: it delivers something to upper layers. `indicated`: it indicates the integrity verification failure to upper layers, or not. `nextAfter`: RX_NEXT afterwards.
From: 38.323 5.2.2.1 -/
structure JudgedData where
  count : Int
  deliv : Nat
  next : Nat
  known : Bool := false
  fails : Bool := false
  discarded : Option Bool := none
  delivers : Bool := false
  indicated : Option Bool := none
  nextAfter : Option Nat := none
deriving DecidableEq

/-- What is delivered because of a PDU that has to be discarded shows that it was not. -/
def Moment.judgedData (b : Moment) : List JudgedData := match b.reception with
  | some d => [{
      count := d.count, deliv := d.before.deliv, next := d.before.next, known := d.before.stored.contains d.count.toNat && 0 ≤ d.count, fails := d.fails,
      discarded := if b.notes.contains .discards then some true else if b.notes.contains .stores then some false else none, delivers := !b.delivered.isEmpty,
      indicated := b.first fun | .indicatesFailure x => some x | _ => none, nextAfter := b.said .rxNext }]
  | none => []
/-- Only when the course tells something of the failure indication. -/
def Moment.failureIndicated (b : Moment) : List JudgedData := b.judgedData.filter (·.indicated.isSome)
def Moment.nextAfterData (b : Moment) : List JudgedData := b.judgedData.filter (·.nextAfter.isSome)

/-- When integrity verification fails, the entity indicates it to upper layers. -/
abbrev failureIsIndicated : Rule JudgedData where
  sources := [⟨"38.323", "5.2.2.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fails = true
  demands x := x.indicated = some true
  respected := { count := 5, deliv := 5, next := 5, fails := true, discarded := some true, indicated := some true }
  broken := { count := 5, deliv := 5, next := 5, fails := true, discarded := some true, indicated := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsIndicated.watch : Watch failureIsIndicated where read := observe (atOnce Moment.failureIndicated)

/-- It indicates an integrity verification failure only when there is one. -/
abbrev onlyFailureIsIndicated : Rule JudgedData where
  sources := [⟨"38.323", "5.2.2.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fails = false
  demands x := x.indicated ≠ some true
  respected := { count := 5, deliv := 5, next := 5, discarded := some false, delivers := true, indicated := some false, nextAfter := some 6 }
  broken := { count := 5, deliv := 5, next := 5, indicated := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyFailureIsIndicated.watch : Watch onlyFailureIsIndicated where read := observe (atOnce Moment.failureIndicated)

/-- When integrity verification fails, it discards the PDCP Data PDU and considers it as not received: nothing is stored nor delivered because of it. -/
abbrev failureDiscards : Rule JudgedData where
  sources := [⟨"38.323", "5.2.2.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fails = true
  demands x := x.discarded ≠ some false ∧ x.delivers = false
  respected := { count := 5, deliv := 5, next := 5, fails := true, discarded := some true, indicated := some true }
  broken := { count := 5, deliv := 5, next := 5, fails := true, delivers := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureDiscards.watch : Watch failureDiscards where read := observe (atOnce Moment.judgedData)

/-- It discards a PDCP Data PDU with RCVD_COUNT < RX_DELIV, or whose COUNT has been received before. -/
abbrev discardsOldOrKnown : Rule JudgedData where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.count < x.deliv ∨ x.known = true
  demands x := x.discarded ≠ some false ∧ x.delivers = false
  respected := { count := 4, deliv := 5, next := 7, discarded := some true }
  broken := { count := 6, deliv := 5, next := 7, known := true, delivers := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsOldOrKnown.watch : Watch discardsOldOrKnown where read := observe (atOnce Moment.judgedData)

/-- It stores the SDU of any other PDCP Data PDU, those that come because the lower layers are re-established included: it does not discard it. -/
abbrev storesTheOthers : Rule JudgedData where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fails = false ∧ ¬ x.count < x.deliv ∧ x.known = false
  demands x := x.discarded ≠ some true
  respected := { count := 5, deliv := 5, next := 5, discarded := some false, delivers := true, indicated := some false, nextAfter := some 6 }
  broken := { count := 6, deliv := 5, next := 7, discarded := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesTheOthers.watch : Watch storesTheOthers where read := observe (atOnce Moment.judgedData)

/-- When it is not discarded and RCVD_COUNT >= RX_NEXT, RX_NEXT becomes RCVD_COUNT + 1. -/
abbrev updatesRxNext : Rule JudgedData where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fails = false ∧ ¬ x.count < x.deliv ∧ x.known = false ∧ x.count ≥ x.next
  demands x := ∀ n ∈ x.nextAfter, (n : Int) = x.count + 1
  respected := { count := 7, deliv := 5, next := 7, nextAfter := some 8 }
  broken := { count := 7, deliv := 5, next := 7, nextAfter := some 7 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesRxNext.watch : Watch updatesRxNext where read := observe (atOnce Moment.nextAfterData)

/-! ## Delivery -/

/-- The SDUs that follow each other from the COUNT `at_` on, and the first COUNT that is missing after them. In `known`, by ascending COUNT, `none` stands for an SDU considered as discarded (38.323 5.16.2). -/
def consecutive (at_ : Nat) : List (Nat × Option StoredSdu) → List StoredSdu × Nat
  | [] => ([], at_)
  | (n, s) :: r => if n < at_ then consecutive at_ r else if n = at_ then let (l, stop) := consecutive (at_ + 1) r; (s.toList ++ l, stop) else ([], at_)

/-- What is delivered is these SDUs, in this order, without those that were delivered before and those whose decompression failed. An SDU whose octets are not known is only counted. -/
def areDelivered (l : List StoredSdu) (delivered : List Octets) : Bool :=
  let l := l.filter fun s => !s.handed && !s.failed
  l.length == delivered.length && (l.zip delivered).all fun (s, o) => s.sdu.isNone || s.sdu == some o

/-- Two lists by ascending COUNT, put together. -/
def weave {α : Type} : List (Nat × α) → List (Nat × α) → List (Nat × α)
  | [], m => m
  | a :: l, m => m.takeWhile (·.1 < a.1) ++ a :: weave l (m.dropWhile (·.1 < a.1))

/-- All that is stored or considered as discarded, by ascending COUNT. -/
def ReceptionMemory.all (r : ReceptionMemory) : List (Nat × Option StoredSdu) :=
  let stored := r.stored.toList.map fun (n, s) => (n, some s); let gone := (r.gone.toList.filter fun n => !r.stored.contains n).map fun n => (n, none)
  if gone.isEmpty then stored else weave gone stored

/-- What an entity delivers to upper layers because of a PDCP Data PDU that it does not discard. `sdu`: the SDU of this PDU. `known`: the SDUs in the reception buffer, this one included, and those considered as discarded (`none`), by ascending COUNT;
it is left empty when COUNT is not RX_DELIV, since these SDUs then have no part. `delivAfter`: RX_DELIV afterwards.
From: 38.323 5.2.2.1 -/
structure DataDelivery where
  outOfOrder : Bool := false
  count : Nat
  deliv : Nat
  sdu : StoredSdu
  known : List (Nat × Option StoredSdu) := []
  delivered : List Octets
  delivAfter : Option Nat := none
deriving DecidableEq

def Moment.dataDelivery (b : Moment) : List DataDelivery := match b.reception with
  | some d => if d.dropped b.notes || d.count < 0 || b.silent then [] else
    let n := d.count.toNat; let s := { d.sdu with handed := false }
    [{
       outOfOrder := b.before.config.outOfOrder, count := n, deliv := d.before.deliv, sdu := s, known := if n = d.before.deliv then ({ d.before with stored := d.before.stored.insert n s } : ReceptionMemory).all else [],
       delivered := b.delivered, delivAfter := b.said .rxDeliv }]
  | none => []
def Moment.delivAfterData (b : Moment) : List DataDelivery := b.dataDelivery.filter (·.delivAfter.isSome)

/-- When RCVD_COUNT = RX_DELIV, it delivers in ascending order of COUNT all the stored SDUs with consecutive COUNTs from RX_DELIV on, where the SDUs considered as discarded count as present. An SDU delivered already because of outOfOrderDelivery is not delivered again. -/
abbrev deliversInOrder : Rule DataDelivery where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.count = x.deliv
  demands x := areDelivered (consecutive x.deliv x.known).1 x.delivered = true
  respected := { count := 5, deliv := 5, sdu := ⟨some [1], false, false⟩, known := [(5, some ⟨some [1], false, false⟩), (6, none), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8 }
  broken := { count := 5, deliv := 5, sdu := ⟨some [1], false, false⟩, known := [(5, some ⟨some [1], false, false⟩), (6, none), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1]], delivAfter := some 8 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversInOrder.watch : Watch deliversInOrder where read := observe (atOnce Moment.dataDelivery)

/-- When RCVD_COUNT is not RX_DELIV, it delivers nothing or, with outOfOrderDelivery, only the SDU just received. -/
abbrev deliversNothingEarly : Rule DataDelivery where
  sources := [⟨"38.323", "5.2.2.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.count ≠ x.deliv
  demands x := areDelivered (if x.outOfOrder then [x.sdu] else []) x.delivered = true
  respected := { count := 7, deliv := 5, sdu := ⟨some [2], false, false⟩, delivered := [], delivAfter := some 5 }
  broken := { count := 7, deliv := 5, sdu := ⟨some [2], false, false⟩, delivered := [[2]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversNothingEarly.watch : Watch deliversNothingEarly where read := observe (atOnce Moment.dataDelivery)

/-- With outOfOrderDelivery, it delivers the SDU just received whatever its COUNT. -/
abbrev deliversAtOnce : Rule DataDelivery where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.outOfOrder = true ∧ x.sdu.failed = false
  demands x := areDelivered [x.sdu] (x.delivered.take 1) = true
  respected := { outOfOrder := true, count := 7, deliv := 5, sdu := ⟨some [2], false, false⟩, delivered := [[2]], delivAfter := some 5 }
  broken := { outOfOrder := true, count := 7, deliv := 5, sdu := ⟨some [2], false, false⟩, delivered := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversAtOnce.watch : Watch deliversAtOnce where read := observe (atOnce Moment.dataDelivery)

/-- When RCVD_COUNT = RX_DELIV, RX_DELIV becomes the COUNT of the first SDU after it neither delivered nor considered as discarded. -/
abbrev updatesRxDeliv : Rule DataDelivery where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.count = x.deliv
  demands x := ∀ n ∈ x.delivAfter, n = (consecutive x.deliv x.known).2
  respected := { count := 5, deliv := 5, sdu := ⟨some [1], false, false⟩, known := [(5, some ⟨some [1], false, false⟩), (6, none), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8 }
  broken := { count := 5, deliv := 5, sdu := ⟨some [1], false, false⟩, known := [(5, some ⟨some [1], false, false⟩), (6, none), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 6 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesRxDeliv.watch : Watch updatesRxDeliv where read := observe (atOnce Moment.delivAfterData)

/-- What an entity delivers to upper layers in a moment when nothing gives it a reason: no Data PDU is stored, t-Reordering does not expire, no SN gap report comes, it is neither re-established, suspended nor released.
From: 38.323 5.2.2 -/
structure IdleDelivery where
  delivered : List Octets
deriving DecidableEq

def Moment.idleDelivery (b : Moment) : List IdleDelivery := if b.setsUp || !b.before.exists_ then [] else match b.act with
  | .receives l p => if b.reception.isSome || (isControl b.before.config p && controlKind p == some .gapReport && !invalidPdu b.before.config l p) then [] else [⟨b.delivered⟩]
  | .reorderingExpires | .reconfigured _ => []
  | _ => [⟨b.delivered⟩]

/-- It then delivers nothing: 38.323 has SDUs delivered only for these reasons. -/
abbrev deliversOnlyWithReason : Rule IdleDelivery where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.2.2.2"⟩, ⟨"38.323", "5.16.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies _ := True
  demands x := x.delivered = []
  respected := ⟨[]⟩
  broken := ⟨[[1]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversOnlyWithReason.watch : Watch deliversOnlyWithReason where read := observe (atOnce Moment.idleDelivery)

/-! ## t-Reordering -/

/-- t-Reordering after a Data PDU that is not discarded, or an SN gap report. `deliv`, `next`: RX_DELIV and RX_NEXT once they are updated. `reord`: RX_REORD before; `reordAfter`: afterwards. `timer`: what happens to the timer.
From: 38.323 5.2.2.1, 38.323 5.16.2 -/
structure ReorderingStep where
  deliv : Nat
  next : Nat
  reord : Nat
  timer : Option TimerStory := none
  reordAfter : Option Nat := none
deriving DecidableEq

def ReorderingStep.was (x : ReorderingStep) : Bool := x.timer.any (·.was)
/-- The timer is not running, or was just stopped, and an SDU is missing. -/
def ReorderingStep.starts (x : ReorderingStep) : Bool := (!x.was || decide (x.deliv ≥ x.reord)) && decide (x.deliv < x.next)

/-- An SN gap report about nothing from RX_DELIV on changes nothing. -/
def Moment.reorderingStep (b : Moment) : Option ReorderingStep :=
  let relevant := match b.act with
    | .receives l p => if isControl b.before.config p then b.before.canReceive && !invalidPdu b.before.config l p && controlKind p == some .gapReport && (firstCount p :: countsSet (firstCount p) (bitmapField p)).any (b.before.rx.deliv ≤ ·) else b.reception.any fun d => !d.dropped b.notes && 0 ≤ d.count
    | _ => false
  if !relevant then none else
  let r := b.prescribed.rx; let deliv := (b.said .rxDeliv).getD r.deliv; let next := (b.said .rxNext).getD r.next; let old := b.before.rx; let was := old.running
  let again := was && deliv ≥ old.reord && deliv < next
  let t := b.reordering was again
  if t.isNone && (b.said .rxReord).isNone then none else some ⟨deliv, next, old.reord, some (t.getD ⟨was, again, again⟩), b.said .rxReord⟩
/-- Only when the course says something of the timer. -/
def Moment.reorderingTimer (b : Moment) : List ReorderingStep := if (b.timer false).isNone then [] else b.reorderingStep.toList
def Moment.reorderingValue (b : Moment) : List ReorderingStep := b.reorderingStep.toList.filter (·.reordAfter.isSome)

/-- When t-Reordering runs and RX_DELIV >= RX_REORD, it is stopped and reset. -/
abbrev stopsReordering : Rule ReorderingStep where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.16.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.was = true ∧ x.deliv ≥ x.reord
  demands x := ∀ t ∈ x.timer, t.stopped = true
  respected := ⟨7, 9, 7, some ⟨true, true, true⟩, some 9⟩
  broken := ⟨7, 7, 7, some ⟨true, false, false⟩, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsReordering.watch : Watch stopsReordering where read := observe (atOnce Moment.reorderingTimer)

/-- While RX_DELIV < RX_REORD, it is not stopped. -/
abbrev keepsReordering : Rule ReorderingStep where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.16.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.was = true ∧ x.deliv < x.reord
  demands x := ∀ t ∈ x.timer, t.stopped = false
  respected := ⟨6, 9, 7, some ⟨true, false, false⟩, some 7⟩
  broken := ⟨6, 9, 7, some ⟨true, true, false⟩, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsReordering.watch : Watch keepsReordering where read := observe (atOnce Moment.reorderingTimer)

/-- When it does not run, or was just stopped, and RX_DELIV < RX_NEXT, it is started. -/
abbrev startsReordering : Rule ReorderingStep where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.16.2"⟩, ⟨"38.323", "7.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.starts = true
  demands x := ∀ t ∈ x.timer, t.started = true
  respected := ⟨7, 9, 7, some ⟨true, true, true⟩, some 9⟩
  broken := ⟨5, 9, 0, some ⟨false, false, false⟩, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsReordering.watch : Watch startsReordering where read := observe (atOnce Moment.reorderingTimer)

/-- Otherwise it is not started: when RX_DELIV is not below RX_NEXT, or when it runs already, for only one t-Reordering runs at a time. -/
abbrev startsReorderingOnlyThen : Rule ReorderingStep where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.16.2"⟩, ⟨"38.323", "7.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.starts = false
  demands x := ∀ t ∈ x.timer, t.started = false
  respected := ⟨6, 9, 7, some ⟨true, false, false⟩, some 7⟩
  broken := ⟨6, 9, 7, some ⟨true, false, true⟩, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsReorderingOnlyThen.watch : Watch startsReorderingOnlyThen where read := observe (atOnce Moment.reorderingTimer)

/-- When it starts t-Reordering, it first sets RX_REORD to RX_NEXT. -/
abbrev setsRxReord : Rule ReorderingStep where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.16.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.starts = true
  demands x := ∀ n ∈ x.reordAfter, n = x.next
  respected := ⟨7, 9, 7, some ⟨true, true, true⟩, some 9⟩
  broken := ⟨7, 9, 7, some ⟨true, true, true⟩, some 7⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsRxReord.watch : Watch setsRxReord where read := observe (atOnce Moment.reorderingValue)

/-- t-Reordering in a moment when nothing gives a reason to start or stop it.
From: 38.323 7.3 -/
structure IdleTimer where
  timer : TimerStory
deriving DecidableEq

def Moment.idleTimer (b : Moment) : List IdleTimer := if b.setsUp || b.reorderingStep.isSome || !b.before.exists_ then [] else match b.act with
  | .reorderingExpires | .reorderingChanged | .reconfigured _ => []
  | _ => ((b.timer b.before.rx.running).map (⟨·⟩)).toList

/-- It is then neither started nor stopped. -/
abbrev timerLeftAlone : Rule IdleTimer where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.2.2.2"⟩, ⟨"38.323", "7.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies _ := True
  demands x := x.timer.started = false ∧ x.timer.stopped = false
  respected := ⟨⟨true, false, false⟩⟩
  broken := ⟨⟨false, false, true⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerLeftAlone.watch : Watch timerLeftAlone where read := observe (atOnce Moment.idleTimer)

/-- t-Reordering expires. `known`: as in `DataDelivery`, from RX_DELIV on. `reord`, `next`: RX_REORD and RX_NEXT before.
From: 38.323 5.2.2.2 -/
structure ReorderingExpiry where
  reord : Nat
  next : Nat
  known : List (Nat × Option StoredSdu)
  delivered : List Octets
  delivAfter : Option Nat := none
  started : Option Bool := none
  reordAfter : Option Nat := none
deriving DecidableEq

/-- RX_DELIV once updated: the first COUNT from RX_REORD on that is neither stored nor considered as discarded. -/
def ReorderingExpiry.newDeliv (x : ReorderingExpiry) : Nat := (consecutive x.reord x.known).2

def Moment.reorderingExpiry (b : Moment) : List ReorderingExpiry := match b.act with
  | .reorderingExpires => let r := b.before.rx; if !b.before.exists_ then [] else
    [⟨r.reord, r.next, r.all, b.delivered, b.said .rxDeliv, (b.timer false).map (·.started), b.said .rxReord⟩]
  | _ => []
def Moment.expiryDelivery (b : Moment) : List ReorderingExpiry := if b.silent then [] else b.reorderingExpiry
def Moment.expiryDeliv (b : Moment) : List ReorderingExpiry := b.reorderingExpiry.filter (·.delivAfter.isSome)
def Moment.expiryTimer (b : Moment) : List ReorderingExpiry := b.reorderingExpiry.filter (·.started.isSome)
def Moment.expiryReord (b : Moment) : List ReorderingExpiry := b.reorderingExpiry.filter (·.reordAfter.isSome)

/-- It delivers, in ascending order of COUNT, all stored SDUs with COUNT < RX_REORD, then those with consecutive COUNTs from RX_REORD on. -/
abbrev expiryDelivers : Rule ReorderingExpiry where
  sources := [⟨"38.323", "5.2.2.2"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies _ := True
  demands x := areDelivered ((x.known.takeWhile (·.1 < x.reord)).filterMap (·.2) ++ (consecutive x.reord x.known).1) x.delivered = true
  respected := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8, started := some true, reordAfter := some 10 }
  broken := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1]], delivAfter := some 8, started := some true, reordAfter := some 10 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryDelivers.watch : Watch expiryDelivers where read := observe (atOnce Moment.expiryDelivery)

/-- RX_DELIV becomes the COUNT of the first SDU from RX_REORD on neither delivered nor considered as discarded. -/
abbrev expiryUpdatesRxDeliv : Rule ReorderingExpiry where
  sources := [⟨"38.323", "5.2.2.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies _ := True
  demands x := ∀ n ∈ x.delivAfter, n = x.newDeliv
  respected := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8, started := some true, reordAfter := some 10 }
  broken := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 7, started := some true, reordAfter := some 10 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryUpdatesRxDeliv.watch : Watch expiryUpdatesRxDeliv where read := observe (atOnce Moment.expiryDeliv)

/-- If RX_DELIV < RX_NEXT, it starts t-Reordering. -/
abbrev expiryStartsAgain : Rule ReorderingExpiry where
  sources := [⟨"38.323", "5.2.2.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.newDeliv < x.next
  demands x := x.started ≠ some false
  respected := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8, started := some true, reordAfter := some 10 }
  broken := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8, started := some false, reordAfter := some 10 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryStartsAgain.watch : Watch expiryStartsAgain where read := observe (atOnce Moment.expiryTimer)

/-- Otherwise it does not start it. -/
abbrev expiryStartsOnlyThen : Rule ReorderingExpiry where
  sources := [⟨"38.323", "5.2.2.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := ¬ x.newDeliv < x.next
  demands x := x.started ≠ some true
  respected := { reord := 7, next := 7, known := [(5, some ⟨some [1], false, false⟩)], delivered := [[1]], delivAfter := some 7, started := some false }
  broken := { reord := 7, next := 7, known := [(5, some ⟨some [1], false, false⟩)], delivered := [[1]], delivAfter := some 7, started := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryStartsOnlyThen.watch : Watch expiryStartsOnlyThen where read := observe (atOnce Moment.expiryTimer)

/-- If RX_DELIV < RX_NEXT, it sets RX_REORD to RX_NEXT. -/
abbrev expirySetsRxReord : Rule ReorderingExpiry where
  sources := [⟨"38.323", "5.2.2.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.newDeliv < x.next
  demands x := ∀ n ∈ x.reordAfter, n = x.next
  respected := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8, started := some true, reordAfter := some 10 }
  broken := { reord := 7, next := 10, known := [(5, some ⟨some [1], false, false⟩), (7, some ⟨some [2], false, false⟩), (9, some ⟨some [3], false, false⟩)], delivered := [[1], [2]], delivAfter := some 8, started := some true, reordAfter := some 7 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expirySetsRxReord.watch : Watch expirySetsRxReord where read := observe (atOnce Moment.expiryReord)

/-- Upper layers reconfigure the value of t-Reordering. `timer`: what happens to it. `next`: RX_NEXT.
From: 38.323 5.2.2.3 -/
structure ReorderingReconfigured where
  next : Nat
  reordAfter : Option Nat
  timer : Option TimerStory
  was : Bool
deriving DecidableEq

def Moment.reorderingReconfigured (b : Moment) : List ReorderingReconfigured := match b.act with
  | .reorderingChanged => let was := b.before.rx.running; let t := b.reordering was (was && !b.onlyRuns)
    if t.isNone && (b.said .rxReord).isNone then [] else [⟨b.before.rx.next, b.said .rxReord, if b.onlyRuns && was then none else t, was⟩]
  | _ => []

/-- While t-Reordering runs, RX_REORD is then set to RX_NEXT. -/
abbrev reconfiguredSetsRxReord : Rule ReorderingReconfigured where
  sources := [⟨"38.323", "5.2.2.3"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.was = true
  demands x := ∀ n ∈ x.reordAfter, n = x.next
  respected := ⟨9, some 9, some ⟨true, true, true⟩, true⟩
  broken := ⟨9, some 7, none, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfiguredSetsRxReord.watch : Watch reconfiguredSetsRxReord where read := observe (atOnce fun b => b.reorderingReconfigured.filter (·.reordAfter.isSome))

/-- While t-Reordering runs, it is stopped and restarted. -/
abbrev reconfiguredRestarts : Rule ReorderingReconfigured where
  sources := [⟨"38.323", "5.2.2.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.was = true
  demands x := ∀ t ∈ x.timer, t.stopped = true ∧ t.started = true
  respected := ⟨9, some 9, some ⟨true, true, true⟩, true⟩
  broken := ⟨9, none, some ⟨true, true, false⟩, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfiguredRestarts.watch : Watch reconfiguredRestarts where read := observe (atOnce fun b => b.reorderingReconfigured.filter (·.timer.isSome))

/-- When t-Reordering does not run, its new value does not start it. -/
abbrev reconfiguredIdle : Rule ReorderingReconfigured where
  sources := [⟨"38.323", "5.2.2.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.was = false
  demands x := ∀ t ∈ x.timer, t.started = false
  respected := ⟨9, none, some ⟨false, false, false⟩, false⟩
  broken := ⟨9, none, some ⟨false, false, true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfiguredIdle.watch : Watch reconfiguredIdle where read := observe (atOnce fun b => b.reorderingReconfigured.filter (·.timer.isSome))

/-! ## An SN gap report is received -/

/-- A PDCP SN gap report received. `deliv`, `next`: RX_DELIV and RX_NEXT before. `known`: as in `DataDelivery`, before the report. `considered`: the COUNTs that the entity then considers as discarded.
From: 38.323 5.16.2, 38.323 6.2.3.5 -/
structure GapReception where
  fdc : Nat
  bitmap : Octets
  deliv : Nat
  next : Nat
  known : List (Nat × Option StoredSdu) := []
  considered : Option (List Nat) := none
  delivered : List Octets := []
  nextAfter : Option Nat := none
  delivAfter : Option Nat := none
deriving DecidableEq

/-- The SDUs that the report says discarded: FDC, and those with a bit 1. -/
def GapReception.counts (x : GapReception) : List Nat := x.fdc :: countsSet x.fdc x.bitmap
/-- The largest of them. -/
def GapReception.last (x : GapReception) : Nat := x.counts.foldl max 0
/-- What is stored or considered as discarded, those of the report included. -/
def GapReception.knownNow (x : GapReception) : List (Nat × Option StoredSdu) :=
  weave ((x.counts.filter fun n => !x.known.any (·.1 == n)).map fun n => (n, none)) x.known

def Moment.gapReception (b : Moment) : List GapReception := match b.act with
  | .receives l p => if !b.before.canReceive || invalidPdu b.before.config l p || !isControl b.before.config p || controlKind p != some .gapReport then [] else
    let r := b.before.rx; [⟨firstCount p, bitmapField p, r.deliv, r.next, r.all, b.first fun | .considersDiscarded l => some l | _ => none, b.delivered, b.said .rxNext, b.said .rxDeliv⟩]
  | _ => []

/-- The entity considers as discarded the SDU with COUNT = FDC and those whose bit in the discard bitmap is 1, the N-th bit being about COUNT = (FDC + N) modulo 2^32; no other. -/
abbrev considersDiscarded : Rule GapReception where
  sources := [⟨"38.323", "5.16.2"⟩, ⟨"38.323", "6.3.15"⟩, ⟨"38.323", "6.3.16"⟩, ⟨"38.323", "6.2.3.5"⟩, ⟨"38.323", "6.3.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.considered ≠ none
  demands x := ∀ l ∈ x.considered, (∀ n ∈ x.counts, n ∈ l) ∧ ∀ n ∈ l, n ∈ x.counts
  respected := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6, 9], delivered := [[1]], nextAfter := some 10, delivAfter := some 8 }
  broken := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6], delivered := [[1]], nextAfter := some 10, delivAfter := some 8 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def considersDiscarded.watch : Watch considersDiscarded where read := observe (atOnce Moment.gapReception)

/-- If RX_DELIV is not above the largest COUNT discarded, and RX_NEXT <= the COUNT of the last SDU discarded, RX_NEXT becomes this largest COUNT + 1. -/
abbrev gapUpdatesRxNext : Rule GapReception where
  sources := [⟨"38.323", "5.16.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.deliv ≤ x.last ∧ x.next ≤ x.last
  demands x := ∀ n ∈ x.nextAfter, n = x.last + 1
  respected := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6, 9], delivered := [[1]], nextAfter := some 10, delivAfter := some 8 }
  broken := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6, 9], delivered := [[1]], nextAfter := some 8, delivAfter := some 8 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapUpdatesRxNext.watch : Watch gapUpdatesRxNext where read := observe (atOnce fun b => b.gapReception.filter (·.nextAfter.isSome))

/-- If RX_DELIV is the COUNT of an SDU discarded, it delivers in ascending order of COUNT all stored SDUs with consecutive COUNTs from RX_DELIV + 1 on, those considered as discarded counting as present. -/
abbrev gapDelivers : Rule GapReception where
  sources := [⟨"38.323", "5.16.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.deliv ∈ x.counts
  demands x := areDelivered (consecutive (x.deliv + 1) x.knownNow).1 x.delivered = true
  respected := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6, 9], delivered := [[1]], nextAfter := some 10, delivAfter := some 8 }
  broken := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6, 9], delivered := [], nextAfter := some 10, delivAfter := some 8 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapDelivers.watch : Watch gapDelivers where read := observe (atOnce fun b => if b.silent then [] else b.gapReception)

/-- Otherwise it delivers nothing because of the report. -/
abbrev gapDeliversOnlyThen : Rule GapReception where
  sources := [⟨"38.323", "5.16.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.deliv ∉ x.counts
  demands x := x.delivered = []
  respected := { fdc := 6, bitmap := [], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [6], nextAfter := some 8, delivAfter := some 5 }
  broken := { fdc := 6, bitmap := [], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], delivered := [[1]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapDeliversOnlyThen.watch : Watch gapDeliversOnlyThen where read := observe (atOnce fun b => if b.silent then [] else b.gapReception)

/-- If RX_DELIV is the COUNT of an SDU discarded, it becomes the COUNT of the first SDU after it neither delivered nor considered as discarded. -/
abbrev gapUpdatesRxDeliv : Rule GapReception where
  sources := [⟨"38.323", "5.16.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.deliv ∈ x.counts
  demands x := ∀ n ∈ x.delivAfter, n = (consecutive (x.deliv + 1) x.knownNow).2
  respected := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6, 9], delivered := [[1]], nextAfter := some 10, delivAfter := some 8 }
  broken := { fdc := 5, bitmap := [0x90], deliv := 5, next := 8, known := [(7, some ⟨some [1], false, false⟩)], considered := some [5, 6, 9], delivered := [[1]], nextAfter := some 10, delivAfter := some 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapUpdatesRxDeliv.watch : Watch gapUpdatesRxDeliv where read := observe (atOnce fun b => b.gapReception.filter (·.delivAfter.isSome))

/-! ## Variables that nothing changes -/

/-- The value of RX_NEXT, RX_DELIV or RX_REORD that a course gives after an event. `before`: its value before. `prescribed`: the one that clause 5 gives it because of this event; the same as `before` when nothing there speaks of it.
From: 38.323 7.1 -/
structure ReceiveVariableAfter where
  v : CountVariable
  before : Nat
  prescribed : Nat
  after_ : Nat
deriving DecidableEq

def ReceptionMemory.value (r : ReceptionMemory) : CountVariable → Nat
  | .rxNext => r.next
  | .rxDeliv => r.deliv
  | _ => r.reord

/-- Not when the variables have no value yet: RX_REORD has no initial value, and the others may start from the first PDU. -/
def Moment.receiveVariables (b : Moment) : List ReceiveVariableAfter :=
  if b.setsUp || !b.before.exists_ || b.before.rx.fresh then [] else [CountVariable.rxNext, .rxDeliv, .rxReord].filterMap fun v => (b.said v).bind fun n =>
    let old := b.before.rx.value v; if v = .rxReord ∧ old = 0 then none else some ⟨v, old, b.prescribed.rx.value v, n⟩

/-- A state variable is updated only by the events for which 38.323 updates it: after any other, it holds the value that it had. -/
abbrev receiveVariablesKept : Rule ReceiveVariableAfter where
  sources := [⟨"38.323", "7.1"⟩, ⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.16.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.prescribed = x.before
  demands x := x.after_ = x.before
  respected := ⟨.rxNext, 5, 5, 5⟩
  broken := ⟨.rxDeliv, 5, 5, 6⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receiveVariablesKept.watch : Watch receiveVariablesKept where read := observe (atOnce Moment.receiveVariables)

/-! ## Sidelink -/

/-- An entity delivers an SDU with an indication of the type of message.
From: 38.323 5.2.4 -/
structure MessageTypeTold where
  bearer : BearerKind
  told : Bool
deriving DecidableEq

def Moment.messageTypeTold (b : Moment) : List MessageTypeTold := if b.delivered.isEmpty then [] else [⟨b.before.config.bearer, b.notes.contains .saysMessageType⟩]

/-- For sidelink SRBs except SRB3, the UE may tell upper layers, with the SDU, whether it is a PC5-S message or a NR sidelink discovery message. -/
abbrev mayTellMessageType : Rule MessageTypeTold where
  sources := [⟨"38.323", "5.2.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.bearer.isSidelink = true ∧ x.bearer.isSrb = true ∧ x.bearer ≠ .slSrb3
  demands x := x.told = true
  respected := ⟨.slSrb4, true⟩
  broken := ⟨.slSrb4, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellMessageType.watch : Watch mayTellMessageType where read := observe (atOnce Moment.messageTypeTold)

/-! ## Header decompression when t-Reordering expires -/

/-- An SDU delivered because t-Reordering expires. `headerCompression`: ROHC or EHC is configured for what the entity receives. `decompressed`: what header decompression, done once, gives for this SDU. `delivered`: what upper layers get in its place.
From: 38.323 5.2.2.2 -/
structure ExpiryDecompression where
  headerCompression : Bool
  decompressed : Octets
  delivered : Octets
deriving DecidableEq

/-- Only when as many SDUs are delivered as are due, so that each one is known. -/
def Moment.expiryDecompression (b : Moment) : List ExpiryDecompression := let c := b.before.config; b.expiryDelivery.flatMap fun x =>
  let due := ((x.known.takeWhile (·.1 < x.reord)).filterMap (·.2) ++ (consecutive x.reord x.known).1).filter fun s => !s.handed && !s.failed
  if due.length ≠ x.delivered.length then [] else (due.zip x.delivered).filterMap fun (s, o) => s.sdu.map fun d => ⟨c.rohcReceive.isSome || c.targetRohcReceive.isSome || c.ehcReceive, d, o⟩

/-- What the entity delivers when t-Reordering expires has gone through header decompression, once: before, or at the latest now. -/
abbrev expiryDecompresses : Rule ExpiryDecompression where
  sources := [⟨"38.323", "5.2.2.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.headerCompression = true
  demands x := x.delivered = x.decompressed
  respected := ⟨true, [1, 2, 7], [1, 2, 7]⟩
  broken := ⟨true, [1, 2, 7], [3, 7]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryDecompresses.watch : Watch expiryDecompresses where read := observe (atOnce Moment.expiryDecompression)

end FiveG.NrPdcp
