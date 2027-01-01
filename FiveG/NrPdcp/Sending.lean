import FiveG.NrPdcp.Handling

/-! How a transmitting PDCP entity numbers, submits, submits again and discards PDCP SDUs, and to which lower entity each PDU goes (38.323 5.1.2, 5.2.1, 5.2.3, 5.3, 5.5, 5.11, 5.13, 5.17). -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets)

/-! ## Which SDU a Data PDU carries, and its COUNT -/

/-- A PDCP Data PDU submitted, seen against the SDUs that upper layers gave. `sn`: its SN, of `snBits` bits. `sdu`: it carries an SDU that upper layers gave. `origin`: as in `SentAs`. `dropped`: why the entity should no longer have the SDU. `lost`: the reasons for which it no longer has some of its SDUs.
`low`, `high`: the least and the greatest COUNT that the SDU can have. For one submitted before, both are its COUNT; for a new one, TX_NEXT, plus the number of SDUs that came before it and wait still. Those discarded meanwhile make the difference between the two: they may have taken a COUNT.
`due`: the COUNTs still to be submitted again, in ascending order, because of `why`. `extraLink`: a copy of the PDU for a link where duplication is active, that comes later than the first. `sameAsBefore`: it has the same octets as when it was last submitted.
`passedBy`: how many SDUs with a lower COUNT the entity had to submit before it, because they are considered as received again after a re-establishment or, for a UM DRB, were processed and not submitted when uplink data switching was requested.
From: 38.323 5.2.1, 38.323 5.1.2, 38.323 5.5, 38.323 5.13 -/
structure NumberedPdu where
  snBits : Nat := 12
  sn : Nat
  sdu : Bool := true
  origin : PduOrigin := .new
  dropped : Option DropReason := none
  lost : List DropReason := []
  low : Nat
  high : Nat
  due : List Nat := []
  why : ResubmissionCause := .reestablishment
  extraLink : Bool := false
  sameAsBefore : Bool := true
  passedBy : Nat := 0
deriving DecidableEq

/-- Only when the SDUs given by upper layers are seen. -/
def Moment.numberedPdu (b : Moment) : List NumberedPdu := match b.data? with
  | some (l, p) => if !b.before.given || !b.before.exists_ then [] else
    let c := b.before.config; let t := b.before.tx; let sn := (readHeader c c.sendBits p).sn
    let x : NumberedPdu := { snBits := c.sendBits, sn := sn, sdu := b.as_.sdu.isSome, origin := b.as_.origin, low := 0, high := 0, due := t.due, why := t.why, lost := t.reasons }
    match b.as_.sdu with
    | none => [x]
    | some g =>
      let x := { x with dropped := g.dropped, extraLink := b.before.duplicating && !g.links.contains l, sameAsBefore := g.pdu.isNone || g.pdu == some p }
      match g.count with
      | some n => [{ x with low := n, high := n, passedBy := if b.before.switched && !c.am && g.links.isEmpty then t.held.toList.countP fun (y : Nat × GivenSdu) => y.1 < n && y.2.links.isEmpty else 0 }]
      | none => let ahead := t.ahead b.as_.arrival; [{ x with low := t.next + ahead.countP fun (y : Nat × GivenSdu) => y.2.dropped.isNone, high := t.next + ahead.length, passedBy := ahead.countP fun (y : Nat × GivenSdu) => y.2.dropped.isNone && y.2.renewed }]
  | none => []

/-- The Data field of a PDCP Data PDU is a PDCP SDU received from upper layers, compressed or not, from the first bit onward. -/
abbrev carriesGivenSdu : Rule NumberedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.3"⟩, ⟨"38.323", "6.1.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.sdu = true
  respected := { sn := 5, low := 5, high := 5 }
  broken := { sn := 5, sdu := false, low := 0, high := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def carriesGivenSdu.watch : Watch carriesGivenSdu where read := observe (atOnce Moment.numberedPdu)

/-- The Data field of a Data PDU submitted, the MAC-I left out, and the SDU that it carries, when no header compression and no UDC is configured for its link: nothing may then change the SDU. Only when the SDU is known.
From: 38.323 6.3.3 -/
structure PlainData where
  data : Octets
  sdu : Octets
deriving DecidableEq
def Moment.plainData (b : Moment) : List PlainData := match b.data?, b.as_.sdu with
  | some (l, p), some g => let c := b.before.config; if c.transforms l then [] else [⟨dataField (readHeader c c.sendBits p) (c.macLength (c.securityOf l)) p, g.sdu⟩]
  | _, _ => []

/-- Without header compression and UDC, the Data field is the SDU as upper layers gave it, octet for octet. -/
abbrev plainDataIsSdu : Rule PlainData where
  sources := [⟨"38.323", "6.3.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.data = x.sdu
  respected := ⟨[1, 2], [1, 2]⟩
  broken := ⟨[1, 3], [1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plainDataIsSdu.watch : Watch plainDataIsSdu where read := observe (atOnce Moment.plainData)

/-- An SDU received from upper layers is associated with the COUNT value TX_NEXT, which is then incremented by one; the SN of its PDU, compressed or not, is TX_NEXT modulo 2^length of the SN. So are the SDUs that a re-establishment considers as received from upper layers, for a UM DRB or an AM DRB that was suspended. -/
abbrev newPduHasNextSn : Rule NumberedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.2.3"⟩, ⟨"38.323", "7.1"⟩, ⟨"38.323", "6.3.5"⟩, ⟨"38.323", "4.4"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.14.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sdu = true ∧ x.origin = .new
  demands x := ∃ k ∈ List.range (x.high - x.low + 1), (x.low + k) % 2 ^ x.snBits = x.sn
  respected := { sn := 5, low := 4101, high := 4101 }
  broken := { sn := 6, low := 4101, high := 4101 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPduHasNextSn.watch : Watch newPduHasNextSn where read := observe (atOnce Moment.numberedPdu)

/-- An SDU submitted again after a re-establishment, a data recovery or an uplink data switching keeps the COUNT value associated with it, and so the SN. -/
abbrev resubmittedKeepsCount : Rule NumberedPdu where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.5"⟩, ⟨"38.323", "5.13"⟩, ⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.14.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.origin = .again ∨ x.origin = .copy
  demands x := x.sn = x.low % 2 ^ x.snBits
  respected := { sn := 5, origin := .again, low := 4101, high := 4101, due := [4101, 4102], why := .recovery }
  broken := { sn := 6, origin := .again, low := 4101, high := 4101, due := [4101, 4102] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resubmittedKeepsCount.watch : Watch resubmittedKeepsCount where read := observe (atOnce Moment.numberedPdu)

/-- SDUs are submitted again in ascending order of COUNT; for a re-establishment and an uplink data switching, those that have a COUNT and were never submitted among them. -/
abbrev resubmitsInOrder : Rule NumberedPdu where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.5"⟩, ⟨"38.323", "5.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := (x.origin = .again ∨ x.origin = .new) ∧ x.low ∈ x.due
  demands x := x.due.head? = some x.low
  respected := { sn := 5, origin := .again, low := 4101, high := 4101, due := [4101, 4102], why := .recovery }
  broken := { sn := 6, origin := .again, low := 4102, high := 4102, due := [4101, 4102] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resubmitsInOrder.watch : Watch resubmitsInOrder where read := observe (atOnce Moment.numberedPdu)

/-- After a re-establishment or a data recovery, the entity follows the transmit operation only after it has submitted again what it has to: no other SDU comes before. -/
abbrev resubmitsBeforeNew : Rule NumberedPdu where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.5"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.origin = .new ∧ x.why ≠ .switching ∧ x.low ∉ x.due
  demands x := x.due = []
  respected := { sn := 5, low := 4101, high := 4101 }
  broken := { sn := 5, low := 4101, high := 4101, due := [4099] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resubmitsBeforeNew.watch : Watch resubmitsBeforeNew where read := observe (atOnce Moment.numberedPdu)

/-- A PDU is submitted once, and its copies through other links when duplication is active: it comes again only because of a re-establishment, a data recovery or an uplink data switching that asks for it. -/
abbrev resubmitsOnlyWhatIsDue : Rule NumberedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.5"⟩, ⟨"38.323", "5.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.origin = .again
  demands x := x.low ∈ x.due ∨ x.extraLink = true
  respected := { sn := 5, origin := .again, low := 4101, high := 4101, due := [4101, 4102], why := .recovery }
  broken := { sn := 5, origin := .again, low := 4101, high := 4101 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resubmitsOnlyWhatIsDue.watch : Watch resubmitsOnlyWhatIsDue where read := observe (atOnce Moment.numberedPdu)

/-- A data recovery retransmits the PDCP Data PDUs themselves, as they were submitted before. -/
abbrev recoverySendsSamePdu : Rule NumberedPdu where
  sources := [⟨"38.323", "5.5"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.origin = .again ∧ x.why = .recovery ∧ x.low ∈ x.due
  demands x := x.sameAsBefore = true
  respected := { sn := 5, origin := .again, low := 4101, high := 4101, due := [4101, 4102], why := .recovery }
  broken := { sn := 5, origin := .again, low := 4101, high := 4101, due := [4101, 4102], why := .recovery, sameAsBefore := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoverySendsSamePdu.watch : Watch recoverySendsSamePdu where read := observe (atOnce Moment.numberedPdu)

/-- SDUs of a UM DRB associated with an SN but not submitted before a re-establishment, and those of an AM DRB that was suspended, are transmitted in ascending order of the COUNT that they had, before any other. For a UM DRB, so are the SDUs processed but not submitted before an uplink data switching. -/
abbrev waitingGoInOrder : Rule NumberedPdu where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.origin = .new
  demands x := x.passedBy = 0
  respected := { sn := 5, low := 4101, high := 4101 }
  broken := { sn := 5, low := 4101, high := 4101, passedBy := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitingGoInOrder.watch : Watch waitingGoInOrder where read := observe (atOnce Moment.numberedPdu)

/-- An SDU is discarded with its PDU when its discard timer expires, or the one of an SDU of its PDU Set: it is not submitted afterwards. Neither is a later SDU of that PDU Set. -/
abbrev discardedIsNotSent : Rule NumberedPdu where
  sources := [⟨"38.323", "5.3"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := .expired ∈ x.lost
  demands x := x.origin = .dropped → x.dropped ≠ some .expired
  respected := { sn := 5, lost := [.expired], low := 5, high := 5 }
  broken := { sn := 5, origin := .dropped, dropped := some .expired, lost := [.expired], low := 5, high := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardedIsNotSent.watch : Watch discardedIsNotSent where read := observe (atOnce Moment.numberedPdu)

/-- An SDU whose successful delivery is confirmed by a PDCP status report is discarded with its PDU: it is not submitted afterwards. -/
abbrev deliveredIsNotSentAgain : Rule NumberedPdu where
  sources := [⟨"38.323", "5.3"⟩, ⟨"38.323", "5.4.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := .reported ∈ x.lost
  demands x := x.origin = .dropped → x.dropped ≠ some .reported
  respected := { sn := 5, lost := [.reported], low := 5, high := 5 }
  broken := { sn := 5, origin := .dropped, dropped := some .reported, lost := [.reported], low := 5, high := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliveredIsNotSentAgain.watch : Watch deliveredIsNotSentAgain where read := observe (atOnce Moment.numberedPdu)

/-- What is submitted again begins with the first SDU whose delivery is not confirmed by lower layers: those before it are not submitted again. -/
abbrev confirmedIsNotSentAgain : Rule NumberedPdu where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.5"⟩, ⟨"38.323", "5.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := .confirmed ∈ x.lost
  demands x := x.origin = .dropped → x.dropped ≠ some .confirmed
  respected := { sn := 5, lost := [.confirmed], low := 5, high := 5 }
  broken := { sn := 5, origin := .dropped, dropped := some .confirmed, lost := [.confirmed], low := 5, high := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confirmedIsNotSentAgain.watch : Watch confirmedIsNotSentAgain where read := observe (atOnce Moment.numberedPdu)

/-- For an SRB, when upper layers request an SDU discard, all stored SDUs and PDUs are discarded: none is submitted afterwards. -/
abbrev askedDiscardIsNotSent : Rule NumberedPdu where
  sources := [⟨"38.323", "5.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := .asked ∈ x.lost
  demands x := x.origin = .dropped → x.dropped ≠ some .asked
  respected := { sn := 5, lost := [.asked], low := 5, high := 5 }
  broken := { sn := 5, origin := .dropped, dropped := some .asked, lost := [.asked], low := 5, high := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def askedDiscardIsNotSent.watch : Watch askedDiscardIsNotSent where read := observe (atOnce Moment.numberedPdu)

/-- The stored SDUs and PDUs of an SRB that is re-established, or of an entity that is released, are discarded: none is submitted afterwards. -/
abbrev resetIsNotSent : Rule NumberedPdu where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.1.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := .reset ∈ x.lost
  demands x := x.origin = .dropped → x.dropped ≠ some .reset
  respected := { sn := 5, lost := [.reset], low := 5, high := 5 }
  broken := { sn := 5, origin := .dropped, dropped := some .reset, lost := [.reset], low := 5, high := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetIsNotSent.watch : Watch resetIsNotSent where read := observe (atOnce Moment.numberedPdu)

/-- What a transmitting entity still had to submit when it is said to have had all the time that it needs. `due`: COUNTs to submit again; `why`: because of what. `unsent`: how many SDUs received from upper layers, not discarded, were never submitted.
From: 38.323 5.2.1, 38.323 5.1.2, 38.323 5.5, 38.323 5.13 -/
structure LeftUnsent where
  due : List Nat
  why : ResubmissionCause
  unsent : Nat
deriving DecidableEq
def Moment.leftUnsent (b : Moment) : List LeftUnsent :=
  if b.act != .settled || !b.before.given || !b.before.exists_ || b.before.suspended then [] else
  let t := b.before.tx; [⟨t.due, t.why, t.waiting.values.countP (·.dropped.isNone) + t.held.values.countP (·.links.isEmpty)⟩]
/-- Only when something was submitted again, or had to be. -/
def Moment.resubmissionEnd (b : Moment) : List LeftUnsent := b.leftUnsent.filter fun x => !x.due.isEmpty || b.before.tx.renewed

/-- For each PDCP SDU received from upper layers, the transmitting PDCP entity submits the PDCP Data PDU to lower layer; those that are considered as received again after a re-establishment included. -/
abbrev sendsEverySdu : Rule LeftUnsent where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.unsent = 0
  respected := ⟨[], .reestablishment, 0⟩
  broken := ⟨[], .reestablishment, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsEverySdu.watch : Watch sendsEverySdu where read := observe (atOnce Moment.leftUnsent)

/-- After a re-establishment, for an AM DRB that was not suspended, all SDUs already associated with SNs are submitted again, from the first whose delivery has not been confirmed by lower layers. -/
abbrev reestablishmentSendsAgain : Rule LeftUnsent where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.why = .reestablishment
  demands x := x.due = []
  respected := ⟨[], .reestablishment, 0⟩
  broken := ⟨[4], .reestablishment, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishmentSendsAgain.watch : Watch reestablishmentSendsAgain where read := observe (atOnce Moment.resubmissionEnd)

/-- After a data recovery, for an AM DRB, all PDCP Data PDUs submitted to the re-established or released AM RLC entities, for which the delivery has not been confirmed, are submitted again. -/
abbrev recoverySendsAgain : Rule LeftUnsent where
  sources := [⟨"38.323", "5.5"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.why = .recovery
  demands x := x.due = []
  respected := ⟨[], .recovery, 0⟩
  broken := ⟨[4], .recovery, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoverySendsAgain.watch : Watch recoverySendsAgain where read := observe (atOnce Moment.resubmissionEnd)

/-- After an uplink data switching, for an AM DRB, all SDUs already associated with SNs are submitted, from the first whose delivery has not been confirmed by the RLC entity associated with the source cell. -/
abbrev switchingSendsAgain : Rule LeftUnsent where
  sources := [⟨"38.323", "5.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.why = .switching
  demands x := x.due = []
  respected := ⟨[], .switching, 0⟩
  broken := ⟨[4], .switching, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchingSendsAgain.watch : Watch switchingSendsAgain where read := observe (atOnce Moment.resubmissionEnd)

/-- The COUNT that the course says associated with an SDU, or the value of TX_NEXT that it gives. The value has to be from `low` to `high`, found as in `NumberedPdu`.
From: 38.323 5.2.1, 38.323 7.1 -/
structure CountTaken where
  nextVariable : Bool
  low : Nat
  high : Nat
  value : Nat
deriving DecidableEq

/-- TX_NEXT may grow for each SDU that waits, and only for them. Not when the entity is set up, which other rules judge. -/
def Moment.countsTaken (b : Moment) : List CountTaken :=
  let e := b.prescribed; let t := e.tx; if b.setsUp || !b.before.given || !b.before.exists_ then [] else
  b.notes.filterMap fun
    | .associates id n => match t.places[id]? with
      | some (true, a) => let ahead := t.ahead a; some ⟨false, t.next + ahead.countP fun (y : Nat × GivenSdu) => y.2.dropped.isNone, t.next + ahead.length, n⟩
      | some (false, m) => some ⟨false, m, m, n⟩
      | none => none
    | .has .txNext n => some ⟨true, t.next, t.next + t.waiting.size, n⟩
    | _ => none

/-- The entity associates the COUNT value corresponding to TX_NEXT with an SDU received from upper layers. -/
abbrev associatesTxNext : Rule CountTaken where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "7.1"⟩, ⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.nextVariable = false
  demands x := x.low ≤ x.value ∧ x.value ≤ x.high
  respected := ⟨false, 5, 5, 5⟩
  broken := ⟨false, 5, 5, 6⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatesTxNext.watch : Watch associatesTxNext where read := observe (atOnce Moment.countsTaken)

/-- It increments TX_NEXT by one for each SDU, and for nothing else: a ROHC or an EHC feedback has no PDCP SN. -/
abbrev incrementsTxNext : Rule CountTaken where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "7.1"⟩, ⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.7.6.1"⟩, ⟨"38.323", "5.12.6.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.nextVariable = true
  demands x := x.low ≤ x.value ∧ x.value ≤ x.high
  respected := ⟨true, 5, 6, 6⟩
  broken := ⟨true, 5, 6, 7⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def incrementsTxNext.watch : Watch incrementsTxNext where read := observe (atOnce Moment.countsTaken)

/-! ## Discard timers -/

/-- The timer started for an SDU received from upper layers. `configured`, `lowConfigured`: discardTimer and discardTimerForLowImportance are. `active`: PSI based SDU discard is activated. `low`: the SDU belongs to a low importance PDU Set.
From: 38.323 5.2.1 -/
structure DiscardTimerStart where
  configured : Bool
  lowConfigured : Bool
  active : Bool
  low : Bool
  started : Option PdcpTimer
deriving DecidableEq
def DiscardTimerStart.useLow (x : DiscardTimerStart) : Bool := x.lowConfigured && x.active && x.low
def Moment.timerStarts (b : Moment) : List DiscardTimerStart := match b.act with
  | .sduFromAbove id _ f => b.notes.filterMap fun | .timerOf i t => let c := b.before.config; if i = id then some ⟨c.discardTimer, c.lowImportanceTimer, b.before.lowImportance, f.lowImportance && f.pduSet.isSome, t⟩ else none | _ => none
  | _ => []

/-- If discardTimerForLowImportance is configured, PSI based SDU discard is activated and the SDU belongs to a low importance PDU Set, the entity starts discardTimerForLowImportance for it. -/
abbrev startsLowImportanceTimer : Rule DiscardTimerStart where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "7.3"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.useLow = true
  demands x := x.started = some .discardLowImportance
  respected := ⟨true, true, true, true, some .discardLowImportance⟩
  broken := ⟨true, true, true, true, some .discard⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsLowImportanceTimer.watch : Watch startsLowImportanceTimer where read := observe (atOnce Moment.timerStarts)

/-- Otherwise it starts discardTimer for it, if configured. -/
abbrev startsDiscardTimer : Rule DiscardTimerStart where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "7.3"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.useLow = false ∧ x.configured = true
  demands x := x.started = some .discard
  respected := ⟨true, true, false, true, some .discard⟩
  broken := ⟨true, true, false, true, some .discardLowImportance⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsDiscardTimer.watch : Watch startsDiscardTimer where read := observe (atOnce Moment.timerStarts)

/-- It starts none if discardTimer is not configured. -/
abbrev startsNoDiscardTimer : Rule DiscardTimerStart where
  sources := [⟨"38.323", "5.2.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.useLow = false ∧ x.configured = false
  demands x := x.started = none
  respected := ⟨false, false, false, false, none⟩
  broken := ⟨false, false, false, false, some .discard⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsNoDiscardTimer.watch : Watch startsNoDiscardTimer where read := observe (atOnce Moment.timerStarts)

/-- Whether the discard timer of an SDU that the entity already has is started again; or a discard timer is started for an SDU at another moment than the one when it comes from upper layers, which counts as `again`.
From: 38.323 5.1.2, 38.323 7.3 -/
structure TimerRestart where
  again : Bool
deriving DecidableEq
def Moment.timerRestarts (b : Moment) : List TimerRestart := b.notes.filterMap fun
  | .restartsTimerOf id x => (b.before.tx.find id).map fun _ => ⟨x⟩
  | .timerOf id (some _) => match b.act with | .sduFromAbove i _ _ => if i = id then none else some ⟨true⟩ | _ => some ⟨true⟩
  | _ => none

/-- A discard timer is started when the SDU comes from upper layers, at no other moment, and not again: SDUs submitted because of a re-establishment keep their discardTimer or discardTimerForLowImportance. -/
abbrev timerNotRestarted : Rule TimerRestart where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "7.3"⟩, ⟨"38.323", "5.2.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.again = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerNotRestarted.watch : Watch timerNotRestarted where read := observe (atOnce Moment.timerRestarts)

/-! ## Discard -/

/-- Whether an entity still has an SDU after something happened. `reason`: why it has to discard it; `none`: nothing asks for it. `ofSet`: the timer that expired is the one of another SDU of its PDU Set, or expired before the SDU came. `setDiscard`: pdu-SetDiscard is configured.
From: 38.323 5.3 -/
structure SduKept where
  reason : Option DropReason
  setDiscard : Bool := false
  ofSet : Bool := false
  kept : Bool
deriving DecidableEq

/-- Not when the entity is set up, which other rules judge; nor for an SDU that it had discarded already. -/
def Moment.sdusKept (b : Moment) : List SduKept := if b.setsUp then [] else b.notes.filterMap fun
  | .keepsSdu id x =>
    let c := b.before.config
    match (b.before.tx.find id), b.prescribed.tx.find id with
    | some old, some new => if old.dropped.isSome then none else some ⟨new.dropped, c.pduSetDiscard, b.act != .discardExpires id, x⟩
    | none, some new => some ⟨new.dropped, c.pduSetDiscard, true, x⟩
    | _, none => none
  | _ => none

/-- When the discardTimer or discardTimerForLowImportance of an SDU expires, the entity discards this SDU. -/
abbrev discardsExpired : Rule SduKept where
  sources := [⟨"38.323", "5.3"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.reason = some .expired ∧ x.ofSet = false
  demands x := x.kept = false
  respected := { reason := some .expired, kept := false }
  broken := { reason := some .expired, kept := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsExpired.watch : Watch discardsExpired where read := observe (atOnce Moment.sdusKept)

/-- If pdu-SetDiscard is configured, it discards all SDUs of the PDU Set of this SDU, those received later included. -/
abbrev discardsPduSet : Rule SduKept where
  sources := [⟨"38.323", "5.3"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.reason = some .expired ∧ x.setDiscard = true
  demands x := x.kept = false
  respected := { reason := some .expired, setDiscard := true, ofSet := true, kept := false }
  broken := { reason := some .expired, setDiscard := true, ofSet := true, kept := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsPduSet.watch : Watch discardsPduSet where read := observe (atOnce Moment.sdusKept)

/-- It discards an SDU whose successful delivery is confirmed by PDCP status report. -/
abbrev discardsReported : Rule SduKept where
  sources := [⟨"38.323", "5.3"⟩, ⟨"38.323", "5.4.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.reason = some .reported
  demands x := x.kept = false
  respected := { reason := some .reported, ofSet := true, kept := false }
  broken := { reason := some .reported, ofSet := true, kept := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsReported.watch : Watch discardsReported where read := observe (atOnce Moment.sdusKept)

/-- For SRBs, when upper layers request an SDU discard, it discards all stored SDUs. -/
abbrev discardsWhenAsked : Rule SduKept where
  sources := [⟨"38.323", "5.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.reason = some .asked
  demands x := x.kept = false
  respected := { reason := some .asked, ofSet := true, kept := false }
  broken := { reason := some .asked, ofSet := true, kept := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsWhenAsked.watch : Watch discardsWhenAsked where read := observe (atOnce Moment.sdusKept)

/-- It discards an SDU for no other reason: without pdu-SetDiscard, the expiry of the timer of one SDU does not discard the others. -/
abbrev keepsOtherSdus : Rule SduKept where
  sources := [⟨"38.323", "5.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.reason = none
  demands x := x.kept = true
  respected := { reason := none, ofSet := true, kept := true }
  broken := { reason := none, ofSet := true, kept := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsOtherSdus.watch : Watch keepsOtherSdus where read := observe (atOnce Moment.sdusKept)

/-- After upper layers request an SDU discard for an SRB: how many SDUs and PDUs the entity still has.
From: 38.323 5.3 -/
structure LeftAfterRequest where
  number : Nat
deriving DecidableEq
def Moment.leftAfterRequest (b : Moment) : List LeftAfterRequest := if b.act != .discardAsked || !b.before.config.bearer.isSrb then [] else b.notes.filterMap fun | .keepsInAll n => some ⟨n⟩ | _ => none

/-- Whether an entity indicates to a lower layer the discard of the PDU of an SDU. `submitted`: the PDU was submitted to it already. `discarded`: the SDU was just discarded because of 38.323 5.3.
From: 38.323 5.3 -/
structure DiscardIndicated where
  submitted : Bool
  discarded : Bool
  told : Bool
deriving DecidableEq
/-- When an RLC entity confirms the delivery, or duplication ends, other rules judge the indication. -/
def Moment.discardsIndicated (b : Moment) : List DiscardIndicated := match b.act with
  | .confirmed .. | .duplicationForBearer _ | .duplicationForLinks .. => []
  | _ => if b.setsUp then [] else b.notes.filterMap fun
    | .tells l (.discard id) x => (b.before.tx.find id).map fun g => ⟨g.links.contains l, g.dropped.isNone && ((b.prescribed.tx.find id).any fun h => h.dropped.any fun r => r != .confirmed && r != .reset), x⟩
    | _ => none

/-- It then has no PDCP SDU and no PDCP PDU left. -/
abbrev requestLeavesNothing : Rule LeftAfterRequest where
  sources := [⟨"38.323", "5.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.number = 0
  respected := ⟨0⟩
  broken := ⟨1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestLeavesNothing.watch : Watch requestLeavesNothing where read := observe (atOnce Moment.leftAfterRequest)

/-- When an SDU is discarded after its PDCP Data PDU was submitted to lower layers, the discard is indicated to lower layers. -/
abbrev indicatesDiscard : Rule DiscardIndicated where
  sources := [⟨"38.323", "5.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.submitted = true ∧ x.discarded = true
  demands x := x.told = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesDiscard.watch : Watch indicatesDiscard where read := observe (atOnce Moment.discardsIndicated)

/-- Otherwise it is not. -/
abbrev indicatesDiscardOnlyThen : Rule DiscardIndicated where
  sources := [⟨"38.323", "5.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.submitted = false ∨ x.discarded = false
  demands x := x.told = false
  respected := ⟨false, true, false⟩
  broken := ⟨false, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesDiscardOnlyThen.watch : Watch indicatesDiscardOnlyThen where read := observe (atOnce Moment.discardsIndicated)

/-! ## Where a PDU goes -/

/-- What stands below an entity, for the routing of 38.323 5.2.1 and 5.2.3: one lower entity; RLC entities and an indirect path; at least two RLC entities; two RLC entities of a SLRB.
From: 38.323 5.2.1, 38.323 5.2.3 -/
inductive LowerShape where
  | single
  | multiPath
  | several
  | sidelinkPair
deriving DecidableEq
def PdcpConfig.shape (c : PdcpConfig) : LowerShape := if c.sendingLinks.length ≤ 1 then .single else if !c.indirectLinks.isEmpty then .multiPath else if c.bearer.isSidelink then .sidelinkPair else .several

/-- Where a PDCP PDU was submitted. `links`: the links through which it went, one after the other. `primary`: the link of the primary RLC entity, or of the MP primary path. `other`: the split secondary RLC entity or, in multi-path, the other path that is allowed when there is much data.
`sending`: all its links that can send. `active`: those, besides the primary one, for which duplication is activated. `over`: the data pending is equal to or larger than ul-DataSplitThreshold; `none`: not known. `switched`: uplink data switching has been requested.
`source`, `target`: the links of the two cells of a DAPS bearer. `ofSource`: this Control PDU is associated with the source cell; `none`: not known.
From: 38.323 5.2.1, 38.323 5.2.3 -/
structure RoutedPdu where
  shape : LowerShape
  data : Bool
  links : List Nat
  primary : Nat := 0
  other : Option Nat := none
  sending : List Nat := [0, 1]
  duplicating : Bool := false
  active : List Nat := []
  over : Option Bool := some false
  daps : Bool := false
  switched : Bool := false
  source : List Nat := []
  target : List Nat := []
  ofSource : Option Bool := none
deriving DecidableEq

/-- The path that is not the primary one, in multi-path without duplication: the split secondary RLC entity, the only RLC entity, or the indirect path. -/
def PdcpConfig.otherPath (c : PdcpConfig) : Option Nat :=
  if c.shape = .multiPath then (if c.indirectLinks.contains c.primary then c.splitSecondary <|> c.sendingRlc.head? else c.indirectLinks.head?) else
  if c.sendingRlc.length = 2 && c.split then c.splitSecondary <|> c.sendingRlc.find? (· != c.primary) else c.splitSecondary
def overThreshold (threshold pending : Option Nat) : Option Bool := match threshold, pending with
  | none, _ => some false
  | some t, some n => some (decide (t ≤ n))
  | some _, none => none

/-- The PDU, once for all its copies. -/
def Moment.routed (b : Moment) (r : List Moment) : List RoutedPdu := match b.pdu? with
  | none => []
  | some (l, p) => if !b.before.exists_ || b.as_.origin = .copy then [] else
    let c := b.before.config; let e := b.before
    let copies := (r.takeWhile fun x => x.as_.origin = .copy && !x.as_.control).filterMap fun x => x.pdu?.map (·.1)
    let feedback := e.feedback.find? fun f => some f.1 == controlKind p && f.2.2 == p.drop 1
    let cell (t : Bool) := c.sendingLinks.filter fun i => (c.links[i]?).any fun l => l.target == t
    [{ shape := c.shape, data := !b.as_.control, links := l :: copies, primary := c.primary, other := c.otherPath, sending := c.sendingLinks, duplicating := e.duplicating, active := e.active,
       over := overThreshold c.splitThreshold (b.first fun | .pendingInAll n => some n | _ => none), daps := c.daps, switched := e.switched, source := if c.daps then cell false else [], target := if c.daps then cell true else [],
       ofSource := if !b.as_.control then none else if controlKind p = some .rohcFeedback then feedback.map fun f => !f.2.1 else some false }]

/-- An entity associated with one SRAP entity, or with one RLC entity, submits each PDCP PDU to it, once. -/
abbrev toTheOnlyOne : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .single
  demands x := x.links = x.sending
  respected := { shape := .single, data := true, links := [0], sending := [0] }
  broken := { shape := .single, data := true, links := [0, 0], sending := [0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def toTheOnlyOne.watch : Watch toTheOnlyOne where read := observe Moment.routed

/-- In multi-path, if PDCP duplication is activated, a PDCP Data PDU is duplicated and submitted to the MP primary path and to all that is activated for duplication on the secondary path, associated Uu RLC entities included. -/
abbrev multiPathDuplicates : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .multiPath ∧ x.duplicating = true ∧ x.data = true
  demands x := (∀ l ∈ x.links, l ∈ x.primary :: x.active) ∧ ∀ l ∈ x.primary :: x.active, x.links.count l = 1
  respected := { shape := .multiPath, data := true, links := [0, 1], duplicating := true, active := [1] }
  broken := { shape := .multiPath, data := true, links := [0], duplicating := true, active := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiPathDuplicates.watch : Watch multiPathDuplicates where read := observe Moment.routed

/-- In multi-path, if PDCP duplication is activated, a PDCP Control PDU goes to the MP primary path only: the primary RLC entity if it is direct, else the SRAP entity or N3C. -/
abbrev multiPathControlToPrimary : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .multiPath ∧ x.duplicating = true ∧ x.data = false
  demands x := x.links = [x.primary]
  respected := { shape := .multiPath, data := false, links := [0], duplicating := true, active := [1] }
  broken := { shape := .multiPath, data := false, links := [1], duplicating := true, active := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiPathControlToPrimary.watch : Watch multiPathControlToPrimary where read := observe Moment.routed

/-- In multi-path without duplication, if the data pending is equal to or larger than ul-DataSplitThreshold, a PDCP PDU goes to either the Uu RLC entity or the SRAP entity or N3C. -/
abbrev multiPathSplits : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.2.2"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .multiPath ∧ x.duplicating = false ∧ x.over ≠ some false
  demands x := ∃ l ∈ x.primary :: x.other.toList, x.links = [l]
  respected := { shape := .multiPath, data := true, links := [1], other := some 1, over := some true }
  broken := { shape := .multiPath, data := true, links := [2], other := some 1, sending := [0, 1, 2], over := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiPathSplits.watch : Watch multiPathSplits where read := observe Moment.routed

/-- Otherwise it goes to the MP primary path: the primary RLC entity if it is direct, else the SRAP entity or N3C. -/
abbrev multiPathPrimary : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .multiPath ∧ x.duplicating = false ∧ x.over = some false
  demands x := x.links = [x.primary]
  respected := { shape := .multiPath, data := true, links := [0], other := some 1 }
  broken := { shape := .multiPath, data := true, links := [1], other := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiPathPrimary.watch : Watch multiPathPrimary where read := observe Moment.routed

/-- With at least two RLC entities, if PDCP duplication is activated, a PDCP Data PDU is duplicated and submitted to the associated RLC entities activated for duplication, the primary one among them. -/
abbrev duplicates : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = true ∧ x.data = true
  demands x := (∀ l ∈ x.links, l ∈ x.primary :: x.active) ∧ ∀ l ∈ x.primary :: x.active, x.links.count l = 1
  respected := { shape := .several, data := true, links := [0, 1], duplicating := true, active := [1] }
  broken := { shape := .several, data := true, links := [0], duplicating := true, active := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicates.watch : Watch duplicates where read := observe Moment.routed

/-- If PDCP duplication is activated, a PDCP Control PDU goes to the primary RLC entity, and is not duplicated. -/
abbrev controlToPrimary : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = true ∧ x.data = false
  demands x := x.links = [x.primary]
  respected := { shape := .several, data := false, links := [0], duplicating := true, active := [1] }
  broken := { shape := .several, data := false, links := [1], duplicating := true, active := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlToPrimary.watch : Watch controlToPrimary where read := observe Moment.routed

/-- Without duplication, if the split secondary RLC entity is configured and the data pending is equal to or larger than ul-DataSplitThreshold, a PDCP PDU goes to either the primary or the split secondary RLC entity. -/
abbrev splits : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.2.2"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = false ∧ x.other ≠ none ∧ x.over ≠ some false
  demands x := ∃ l ∈ x.primary :: x.other.toList, x.links = [l]
  respected := { shape := .several, data := true, links := [1], other := some 1, over := some true }
  broken := { shape := .several, data := true, links := [0, 1], other := some 1, over := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splits.watch : Watch splits where read := observe Moment.routed

/-- Otherwise, for a DAPS bearer, while uplink data switching has not been requested, a PDCP PDU goes to the RLC entity associated with the source cell. -/
abbrev dapsSource : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.2.2"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = false ∧ (x.other = none ∨ x.over = some false) ∧ x.daps = true ∧ x.switched = false
  demands x := ∃ l ∈ x.source, x.links = [l]
  respected := { shape := .several, data := true, links := [0], daps := true, source := [0], target := [1] }
  broken := { shape := .several, data := true, links := [1], daps := true, source := [0], target := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsSource.watch : Watch dapsSource where read := observe Moment.routed

/-- Once it has been requested, a PDCP Data PDU goes to the RLC entity associated with the target cell. -/
abbrev dapsTarget : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.13"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = false ∧ (x.other = none ∨ x.over = some false) ∧ x.daps = true ∧ x.switched = true ∧ x.data = true
  demands x := ∃ l ∈ x.target, x.links = [l]
  respected := { shape := .several, data := true, links := [1], switched := true, daps := true, source := [0], target := [1] }
  broken := { shape := .several, data := true, links := [0], switched := true, daps := true, source := [0], target := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsTarget.watch : Watch dapsTarget where read := observe Moment.routed

/-- Once it has been requested, a PDCP Control PDU associated with the source cell goes to the RLC entity associated with the source cell. -/
abbrev dapsSourceControl : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = false ∧ (x.other = none ∨ x.over = some false) ∧ x.daps = true ∧ x.switched = true ∧ x.data = false ∧ x.ofSource = some true
  demands x := ∃ l ∈ x.source, x.links = [l]
  respected := { shape := .several, data := false, links := [0], switched := true, ofSource := some true, daps := true, source := [0], target := [1] }
  broken := { shape := .several, data := false, links := [1], switched := true, ofSource := some true, daps := true, source := [0], target := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsSourceControl.watch : Watch dapsSourceControl where read := observe Moment.routed

/-- Once it has been requested, any other PDCP Control PDU goes to the RLC entity associated with the target cell. -/
abbrev dapsTargetControl : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = false ∧ (x.other = none ∨ x.over = some false) ∧ x.daps = true ∧ x.switched = true ∧ x.data = false ∧ x.ofSource = some false
  demands x := ∃ l ∈ x.target, x.links = [l]
  respected := { shape := .several, data := false, links := [1], switched := true, ofSource := some false, daps := true, source := [0], target := [1] }
  broken := { shape := .several, data := false, links := [0], switched := true, ofSource := some false, daps := true, source := [0], target := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsTargetControl.watch : Watch dapsTargetControl where read := observe Moment.routed

/-- Otherwise, for a bearer that is not a DAPS bearer, a PDCP PDU goes to the primary RLC entity. -/
abbrev toPrimary : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.shape = .several ∧ x.duplicating = false ∧ (x.other = none ∨ x.over = some false) ∧ x.daps = false
  demands x := x.links = [x.primary]
  respected := { shape := .several, data := true, links := [0], other := some 1 }
  broken := { shape := .several, data := true, links := [1], other := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def toPrimary.watch : Watch toPrimary where read := observe Moment.routed

/-- For a SLRB with two RLC entities, PDCP duplication is considered as activated: a PDCP Data PDU goes to both. -/
abbrev sidelinkDuplicates : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.3"⟩, ⟨"38.323", "5.2.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.shape = .sidelinkPair ∧ x.data = true
  demands x := (∀ l ∈ x.links, l ∈ x.sending) ∧ ∀ l ∈ x.sending, x.links.count l = 1
  respected := { shape := .sidelinkPair, data := true, links := [0, 1] }
  broken := { shape := .sidelinkPair, data := true, links := [0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkDuplicates.watch : Watch sidelinkDuplicates where read := observe Moment.routed

/-- For a SLRB with two RLC entities, a PDCP Control PDU goes to one of them. -/
abbrev sidelinkControlToOne : Rule RoutedPdu where
  sources := [⟨"38.323", "5.2.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.shape = .sidelinkPair ∧ x.data = false
  demands x := x.links.length = 1 ∧ ∀ l ∈ x.links, l ∈ x.sending
  respected := { shape := .sidelinkPair, data := false, links := [1] }
  broken := { shape := .sidelinkPair, data := false, links := [0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkControlToOne.watch : Watch sidelinkControlToOne where read := observe Moment.routed

/-! ## PDCP duplication -/

/-- What an entity configured with pdcp-Duplication does with it. `asked`: what is indicated for the DRB; `forLinks`: what is indicated for the RLC entities `links`. `established`: the entity is just set up. `before`, `active`: whether duplication is activated for the RB, and for which links besides the primary one, until then; `after_`, `activeAfter`: afterwards.
From: 38.323 5.11.1 -/
structure DuplicationChange where
  srb : Bool := false
  established : Bool := false
  asked : Option Bool := none
  forLinks : Option Bool := none
  links : List Nat := []
  primary : Nat := 0
  before : Bool := false
  active : List Nat := []
  after_ : Bool
  activeAfter : List Nat
deriving DecidableEq

def Moment.duplicationChanges (b : Moment) : List DuplicationChange := let c := b.after.config; if !c.duplication || c.bearer.isSidelink then [] else b.notes.filterMap fun
  | .duplicates x l =>
    let d : DuplicationChange := { srb := c.bearer.isSrb, primary := c.primary, before := b.before.duplicating, active := b.before.active, after_ := x, activeAfter := l }
    match b.act with
    | .configured _ | .reconfigured _ | .reestablishmentAsked _ | .establishmentAsked => some { d with established := true }
    | .duplicationForBearer y => some { d with asked := some y }
    | .duplicationForLinks y m => some { d with forLinks := some y, links := m }
    | _ => some d
  | _ => none

/-- For SRBs configured with pdcp-Duplication, PDCP duplication is activated, and stays so. -/
abbrev srbDuplicates : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = true
  demands x := x.after_ = true
  respected := { srb := true, established := true, after_ := true, activeAfter := [1] }
  broken := { srb := true, established := true, after_ := false, activeAfter := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srbDuplicates.watch : Watch srbDuplicates where read := observe (atOnce Moment.duplicationChanges)

/-- When the activation is indicated for the DRB, duplication is activated for the DRB. -/
abbrev drbActivated : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = false ∧ x.asked = some true
  demands x := x.after_ = true
  respected := { asked := some true, after_ := true, activeAfter := [1] }
  broken := { asked := some true, after_ := false, activeAfter := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drbActivated.watch : Watch drbActivated where read := observe (atOnce Moment.duplicationChanges)

/-- When the activation is indicated for associated RLC entities, duplication is activated for them and for the DRB. The others stay as they are. -/
abbrev linksActivated : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = false ∧ x.asked = none ∧ x.forLinks = some true
  demands x := x.after_ = true ∧ (∀ l ∈ x.links, l = x.primary ∨ l ∈ x.activeAfter) ∧ (∀ l ∈ x.active, l ∈ x.activeAfter) ∧ ∀ l ∈ x.activeAfter, l ∈ x.active ∨ l ∈ x.links
  respected := { forLinks := some true, links := [2], before := true, active := [1], after_ := true, activeAfter := [1, 2] }
  broken := { forLinks := some true, links := [2], before := true, active := [1], after_ := true, activeAfter := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def linksActivated.watch : Watch linksActivated where read := observe (atOnce Moment.duplicationChanges)

/-- When the deactivation is indicated for the DRB, duplication is deactivated for the DRB. -/
abbrev drbDeactivated : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = false ∧ x.asked = some false
  demands x := x.after_ = false
  respected := { asked := some false, before := true, active := [1], after_ := false, activeAfter := [] }
  broken := { asked := some false, before := true, active := [1], after_ := true, activeAfter := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drbDeactivated.watch : Watch drbDeactivated where read := observe (atOnce Moment.duplicationChanges)

/-- When the deactivation is indicated for associated RLC entities, duplication is deactivated for them. The others stay as they are. -/
abbrev linksDeactivated : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = false ∧ x.forLinks = some false
  demands x := (∀ l ∈ x.links, l ∉ x.activeAfter) ∧ (∀ l ∈ x.active, l ∈ x.links ∨ l ∈ x.activeAfter) ∧ ∀ l ∈ x.activeAfter, l ∈ x.active
  respected := { forLinks := some false, links := [2], before := true, active := [1, 2], after_ := true, activeAfter := [1] }
  broken := { forLinks := some false, links := [2], before := true, active := [1, 2], after_ := true, activeAfter := [1, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def linksDeactivated.watch : Watch linksDeactivated where read := observe (atOnce Moment.duplicationChanges)

/-- If all associated RLC entities other than the primary one are then deactivated, duplication is deactivated for the DRB; else it stays activated. -/
abbrev allLinksDeactivated : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = false ∧ x.forLinks = some false ∧ x.before = true
  demands x := x.after_ = !(x.active.all (· ∈ x.links))
  respected := { forLinks := some false, links := [1, 2], before := true, active := [1, 2], after_ := false, activeAfter := [] }
  broken := { forLinks := some false, links := [1, 2], before := true, active := [1, 2], after_ := true, activeAfter := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allLinksDeactivated.watch : Watch allLinksDeactivated where read := observe (atOnce Moment.duplicationChanges)

/-- When the deactivation is indicated for RLC entities of a DRB whose duplication is already deactivated, the DRB stays deactivated: what activates it is an indication of activation, and nothing else. -/
abbrev linksOffKeepsDrbOff : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = false ∧ x.asked = none ∧ x.forLinks = some false ∧ x.before = false
  demands x := x.after_ = false
  respected := { forLinks := some false, links := [1], after_ := false, activeAfter := [] }
  broken := { forLinks := some false, links := [1], after_ := true, activeAfter := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def linksOffKeepsDrbOff.watch : Watch linksOffKeepsDrbOff where read := observe (atOnce Moment.duplicationChanges)

/-- Without such an indication, duplication for a DRB is neither activated nor deactivated. -/
abbrev duplicationUnchanged : Rule DuplicationChange where
  sources := [⟨"38.323", "5.11.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.srb = false ∧ x.established = false ∧ x.asked = none ∧ x.forLinks = none
  demands x := x.after_ = x.before
  respected := { before := true, active := [1], after_ := true, activeAfter := [1] }
  broken := { before := true, active := [1], after_ := false, activeAfter := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationUnchanged.watch : Watch duplicationUnchanged where read := observe (atOnce Moment.duplicationChanges)

/-- An indication to an RLC entity to discard duplicated PDCP Data PDUs. `one`: the duplicate of one PDU, whose delivery the AM RLC entity `by_` confirmed; otherwise all duplicated PDUs. `link`: to which it goes. `isAm`: it is an AM RLC entity. `srap`: it, or `by_`, is associated with an SRAP entity.
`had`: the PDU was submitted through it. `forBearer`, `forLinks`: the deactivation of duplication was just indicated for the DRB, or for these links. `secondaryDirect`: the MP primary path is the indirect one.
From: 38.323 5.11.2 -/
structure DuplicateDiscard where
  one : Bool
  by_ : Option Nat := none
  link : Nat
  primary : Nat := 0
  isAm : Bool := true
  srap : Bool := false
  had : Bool := true
  forBearer : Bool := false
  forLinks : List Nat := []
  secondaryDirect : Bool := false
  told : Bool
deriving DecidableEq

/-- It is for an entity configured with pdcp-Duplication, or a SLRB with two RLC entities. -/
def Moment.duplicateDiscards (b : Moment) : List DuplicateDiscard := let c := b.before.config; if !c.duplication && !c.sidelinkDuplication then [] else
  let am (l : Nat) : Bool := c.kindOf l == some .am; let srap (l : Nat) : Bool := c.kindOf l == some .srap
  match b.act with
  | .confirmed l id => b.notes.filterMap fun
    | .tells m (.discard i) x => if i = id then some { one := true, by_ := some l, link := m, primary := c.primary, isAm := am m, srap := srap l || srap m, had := (b.before.tx.find id).any fun g => g.links.contains m, told := x } else none
    | _ => none
  | .duplicationForBearer false => b.notes.filterMap fun | .tells m .discardDuplicates x => some { one := false, link := m, primary := c.primary, isAm := am m, srap := srap m, forBearer := true, secondaryDirect := c.indirectLinks.contains c.primary, told := x } | _ => none
  | .duplicationForLinks false ls => b.notes.filterMap fun | .tells m .discardDuplicates x => some { one := false, link := m, primary := c.primary, isAm := am m, srap := srap m, forLinks := ls, told := x } | _ => none
  | _ => b.notes.filterMap fun | .tells m .discardDuplicates x => some { one := false, link := m, primary := c.primary, isAm := am m, srap := srap m, told := x } | _ => none

/-- When one of the associated AM RLC entities, not associated with an SRAP entity, confirms the successful delivery of a PDCP Data PDU, the other AM RLC entities are told to discard the duplicated PDU. -/
abbrev confirmedDiscardsDuplicates : Rule DuplicateDiscard where
  sources := [⟨"38.323", "5.11.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.one = true ∧ x.srap = false ∧ x.isAm = true ∧ x.had = true ∧ x.by_ ≠ some x.link
  demands x := x.told = true
  respected := { one := true, by_ := some 0, link := 1, told := true }
  broken := { one := true, by_ := some 0, link := 1, told := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confirmedDiscardsDuplicates.watch : Watch confirmedDiscardsDuplicates where read := observe (atOnce Moment.duplicateDiscards)

/-- The one that confirmed it is not told, nor are other lower entities. -/
abbrev confirmerNotTold : Rule DuplicateDiscard where
  sources := [⟨"38.323", "5.11.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.one = true ∧ (x.by_ = some x.link ∨ x.srap = true ∨ x.isAm = false)
  demands x := x.told = false
  respected := { one := true, by_ := some 0, link := 0, told := false }
  broken := { one := true, by_ := some 0, link := 0, told := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confirmerNotTold.watch : Watch confirmerNotTold where read := observe (atOnce Moment.duplicateDiscards)

/-- When the deactivation of duplication is indicated for the DRB in multi-path with an indirect MP primary path, the RLC entities on the MP secondary path are told to discard all duplicated PDCP Data PDUs. -/
abbrev deactivationDiscardsSecondary : Rule DuplicateDiscard where
  sources := [⟨"38.323", "5.11.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.one = false ∧ x.forBearer = true ∧ x.secondaryDirect = true ∧ x.link ≠ x.primary
  demands x := x.told = true
  respected := { one := false, link := 0, primary := 1, forBearer := true, secondaryDirect := true, told := true }
  broken := { one := false, link := 0, primary := 1, forBearer := true, secondaryDirect := true, told := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivationDiscardsSecondary.watch : Watch deactivationDiscardsSecondary where read := observe (atOnce Moment.duplicateDiscards)

/-- When it is indicated for the DRB in any other case, the RLC entities other than the primary one are told to discard all duplicated PDCP Data PDUs. -/
abbrev deactivationDiscardsOthers : Rule DuplicateDiscard where
  sources := [⟨"38.323", "5.11.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.one = false ∧ x.forBearer = true ∧ x.secondaryDirect = false ∧ x.link ≠ x.primary ∧ x.srap = false
  demands x := x.told = true
  respected := { one := false, link := 1, forBearer := true, told := true }
  broken := { one := false, link := 1, forBearer := true, told := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivationDiscardsOthers.watch : Watch deactivationDiscardsOthers where read := observe (atOnce Moment.duplicateDiscards)

/-- When it is indicated for associated RLC entities, these are told to discard all duplicated PDCP Data PDUs. -/
abbrev deactivatedLinksDiscard : Rule DuplicateDiscard where
  sources := [⟨"38.323", "5.11.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.one = false ∧ x.link ∈ x.forLinks
  demands x := x.told = true
  respected := { one := false, link := 1, forLinks := [1], told := true }
  broken := { one := false, link := 1, forLinks := [1], told := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivatedLinksDiscard.watch : Watch deactivatedLinksDiscard where read := observe (atOnce Moment.duplicateDiscards)

/-- No other lower entity is told to discard all duplicated PDUs: neither the primary one when duplication is deactivated for the DRB, nor those that stay activated, nor any without a deactivation. -/
abbrev noOtherDiscardsDuplicates : Rule DuplicateDiscard where
  sources := [⟨"38.323", "5.11.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.one = false ∧ x.link ∉ x.forLinks ∧ (x.forBearer = false ∨ x.link = x.primary)
  demands x := x.told = false
  respected := { one := false, link := 2, forLinks := [1], told := false }
  broken := { one := false, link := 2, forLinks := [1], told := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherDiscardsDuplicates.watch : Watch noOtherDiscardsDuplicates where read := observe (atOnce Moment.duplicateDiscards)

/-! ## Remaining time and RLC -/

/-- The indication to lower layers that the condition for remaining-time-based RLC retransmission, or polling, is met for a PDU. `polling`: which of the two. `threshold`: remainingTimeThresholdRLC-ReTx or -Polling. `before`, `now`: the remaining time till discardTimer expiry; `none`: not known.
`submitted`: the PDU was already submitted to lower layers. `confirmed`: its delivery was confirmed by them.
From: 38.323 5.17 -/
structure RemainingTimeTold where
  polling : Bool
  threshold : Option Nat
  before : Option Nat := none
  now : Option Nat
  submitted : Bool := true
  confirmed : Bool := false
  told : Bool
deriving DecidableEq
def RemainingTimeTold.below (x : RemainingTimeTold) (t : Option Nat) : Bool := match x.threshold, t with | some n, some r => r < n | _, _ => false
/-- The remaining time becomes less than the threshold. -/
def RemainingTimeTold.met (x : RemainingTimeTold) : Bool := x.below x.now && !x.below x.before && x.submitted && !x.confirmed

def Moment.remainingTimeTold (b : Moment) : List RemainingTimeTold := match b.act with
  | .remaining id now => b.notes.filterMap fun a =>
    let make (polling : Bool) (i : Nat) (told : Bool) : Option RemainingTimeTold := if i ≠ id then none else
      let c := b.before.config; (b.before.tx.find id).map fun g => ⟨polling, if polling then c.pollBelow else c.retransmitBelow, g.remaining, some now, !g.links.isEmpty, !g.confirmedBy.isEmpty || g.dropped.isSome, told⟩
    match a with | .tells _ (.retransmissionTime i) x => make false i x | .tells _ (.pollingTime i) x => make true i x | _ => none
  | _ => []

/-- If the remaining time till discardTimer expiry becomes less than remainingTimeThresholdRLC-ReTx for an SDU whose PDU has been submitted to lower layers and whose delivery has not been confirmed by them, the entity indicates to lower layers that the condition for remaining-time-based RLC retransmission is met for this PDU. -/
abbrev retransmissionTimeIndicated : Rule RemainingTimeTold where
  sources := [⟨"38.323", "5.17"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.polling = false ∧ x.met = true
  demands x := x.told = true
  respected := { polling := false, threshold := some 5, before := some 7, now := some 4, told := true }
  broken := { polling := false, threshold := some 5, before := some 7, now := some 4, told := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionTimeIndicated.watch : Watch retransmissionTimeIndicated where read := observe (atOnce Moment.remainingTimeTold)

/-- It does not indicate that the condition for RLC retransmission is met when it is not. -/
abbrev retransmissionTimeOnlyThen : Rule RemainingTimeTold where
  sources := [⟨"38.323", "5.17"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.polling = false ∧ (x.below x.now = false ∨ x.submitted = false ∨ x.confirmed = true)
  demands x := x.told = false
  respected := { polling := false, threshold := some 5, before := some 7, now := some 6, told := false }
  broken := { polling := false, threshold := some 5, before := some 7, now := some 6, told := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionTimeOnlyThen.watch : Watch retransmissionTimeOnlyThen where read := observe (atOnce Moment.remainingTimeTold)

/-- If the remaining time till discardTimer expiry becomes less than remainingTimeThresholdRLC-Polling for an SDU whose PDU has been submitted to lower layers and whose delivery has not been confirmed by them, the entity indicates to lower layers that the condition for remaining-time-based RLC polling is met for this PDU. -/
abbrev pollingTimeIndicated : Rule RemainingTimeTold where
  sources := [⟨"38.323", "5.17"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.polling = true ∧ x.met = true
  demands x := x.told = true
  respected := { polling := true, threshold := some 5, before := some 7, now := some 4, told := true }
  broken := { polling := true, threshold := some 5, before := some 7, now := some 4, told := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pollingTimeIndicated.watch : Watch pollingTimeIndicated where read := observe (atOnce Moment.remainingTimeTold)

/-- It does not indicate that the condition for RLC polling is met when it is not. -/
abbrev pollingTimeOnlyThen : Rule RemainingTimeTold where
  sources := [⟨"38.323", "5.17"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.polling = true ∧ (x.below x.now = false ∨ x.submitted = false ∨ x.confirmed = true)
  demands x := x.told = false
  respected := { polling := true, threshold := some 5, before := some 7, now := some 6, told := false }
  broken := { polling := true, threshold := some 5, before := some 7, now := some 6, told := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pollingTimeOnlyThen.watch : Watch pollingTimeOnlyThen where read := observe (atOnce Moment.remainingTimeTold)

/-- It indicates it when the remaining time becomes less than the threshold for RLC retransmission, not again while it was less already. -/
abbrev retransmissionTimeNotAgain : Rule RemainingTimeTold where
  sources := [⟨"38.323", "5.17"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.polling = false ∧ x.below x.before = true
  demands x := x.told = false
  respected := { polling := false, threshold := some 5, before := some 4, now := some 3, told := false }
  broken := { polling := false, threshold := some 5, before := some 4, now := some 3, told := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionTimeNotAgain.watch : Watch retransmissionTimeNotAgain where read := observe (atOnce Moment.remainingTimeTold)

/-- It indicates it when the remaining time becomes less than the threshold for RLC polling, not again while it was less already. -/
abbrev pollingTimeNotAgain : Rule RemainingTimeTold where
  sources := [⟨"38.323", "5.17"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.polling = true ∧ x.below x.before = true
  demands x := x.told = false
  respected := { polling := true, threshold := some 5, before := some 4, now := some 3, told := false }
  broken := { polling := true, threshold := some 5, before := some 4, now := some 3, told := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pollingTimeNotAgain.watch : Watch pollingTimeNotAgain where read := observe (atOnce Moment.remainingTimeTold)

end FiveG.NrPdcp
