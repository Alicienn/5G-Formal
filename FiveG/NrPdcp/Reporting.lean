import FiveG.NrPdcp.Sending

/-! PDCP status reports, PDCP SN gap reports, and the data volume told to MAC (38.323 5.4, 5.6, 5.15, 5.16.1). -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets VolumePurpose)

/-! ## PDCP status report -/

/-- What can trigger a PDCP status report: upper layers request a re-establishment, a data recovery or an uplink data switching, or they release DAPS with daps-SourceRelease configured; or anything else.
From: 38.323 5.4.1 -/
inductive ReportOccasion where
  | reestablishment
  | recovery
  | switching
  | dapsRelease
  | other
deriving DecidableEq

/-- Whether a PDCP status report is triggered. `required`: statusReportRequired is configured.
From: 38.323 5.4.1 -/
structure StatusTrigger where
  bearer : BearerKind
  am : Bool
  required : Bool
  occasion : ReportOccasion
  triggered : Bool
deriving DecidableEq

/-- For the uplink and the sidelink: what the network does in the downlink, 38.323 does not say. A report that is submitted before anything else happens was triggered. -/
def Moment.statusTriggers (b : Moment) (r : List Moment) : List StatusTrigger :=
  let c := b.after.config; if !c.atUe || !b.before.exists_ || !b.act.isCause then [] else
  let submitted := (sameCause r).any fun x => x.pdu?.any fun (_, p) => x.as_.control && controlKind p == some .status
  let o : ReportOccasion := match b.act with
    | .reestablishmentAsked _ => .reestablishment
    | .recoveryAsked _ => .recovery
    | .switchAsked => .switching
    | .reconfigured d => if b.before.config.daps && !d.daps && d.dapsSourceRelease then .dapsRelease else .other
    | _ => .other
  match b.first fun | .triggers .status x => some x | _ => none with
  | some x => [⟨c.bearer, c.am, c.statusReport, o, x⟩]
  | none => if submitted && !b.before.statusDue then [⟨c.bearer, c.am, c.statusReport, o, true⟩] else []

/-- For an AM DRB configured to send a PDCP status report in the uplink, one is triggered when upper layers request a re-establishment, a data recovery or an uplink data switching, or reconfigure the entity to release DAPS with daps-SourceRelease configured. -/
abbrev amDrbTriggersStatus : Rule StatusTrigger where
  sources := [⟨"38.323", "5.4.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.bearer = .drb ∧ x.am = true ∧ x.required = true ∧ x.occasion ≠ .other
  demands x := x.triggered = true
  respected := ⟨.drb, true, true, .recovery, true⟩
  broken := ⟨.drb, true, true, .recovery, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amDrbTriggersStatus.watch : Watch amDrbTriggersStatus where read := observe Moment.statusTriggers

/-- For a UM DRB configured to send a PDCP status report in the uplink, one is triggered when upper layers request an uplink data switching. -/
abbrev umDrbTriggersStatus : Rule StatusTrigger where
  sources := [⟨"38.323", "5.4.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.bearer = .drb ∧ x.am = false ∧ x.required = true ∧ x.occasion = .switching
  demands x := x.triggered = true
  respected := ⟨.drb, false, true, .switching, true⟩
  broken := ⟨.drb, false, true, .switching, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def umDrbTriggersStatus.watch : Watch umDrbTriggersStatus where read := observe Moment.statusTriggers

/-- For an AM DRB in the sidelink, one is triggered when upper layers request a re-establishment. -/
abbrev sidelinkTriggersStatus : Rule StatusTrigger where
  sources := [⟨"38.323", "5.4.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.bearer = .slDrb ∧ x.am = true ∧ x.occasion = .reestablishment
  demands x := x.triggered = true
  respected := ⟨.slDrb, true, false, .reestablishment, true⟩
  broken := ⟨.slDrb, true, false, .reestablishment, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkTriggersStatus.watch : Watch sidelinkTriggersStatus where read := observe Moment.statusTriggers

/-- For an AM MRB configured to send a PDCP status report in the uplink, one is triggered when upper layers request a re-establishment or a data recovery. -/
abbrev amMrbTriggersStatus : Rule StatusTrigger where
  sources := [⟨"38.323", "5.4.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.bearer = .mrb ∧ x.am = true ∧ x.required = true ∧ (x.occasion = .reestablishment ∨ x.occasion = .recovery)
  demands x := x.triggered = true
  respected := ⟨.mrb, true, true, .recovery, true⟩
  broken := ⟨.mrb, true, true, .recovery, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amMrbTriggersStatus.watch : Watch amMrbTriggersStatus where read := observe Moment.statusTriggers

/-- 38.323 has a status report triggered in this case. -/
def StatusTrigger.asked (x : StatusTrigger) : Bool := match x.bearer, x.am with
  | .drb, true => x.required && x.occasion != .other
  | .drb, false => x.required && x.occasion == .switching
  | .slDrb, true => x.occasion == .reestablishment
  | .mrb, true => x.required && (x.occasion == .reestablishment || x.occasion == .recovery)
  | _, _ => false

/-- In all other cases, for other bearers, without statusReportRequired, or when nothing of this happens, no PDCP status report is triggered. -/
abbrev statusOnlyWhenTriggered : Rule StatusTrigger where
  sources := [⟨"38.323", "5.4.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.asked = false
  demands x := x.triggered = false
  respected := ⟨.drb, true, false, .recovery, false⟩
  broken := ⟨.drb, true, true, .other, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusOnlyWhenTriggered.watch : Watch statusOnlyWhenTriggered where read := observe Moment.statusTriggers

/-- What an entity submits while a triggered PDCP status report waits, or that it had all the time that it needs (`atEnd`). `first`: nothing was submitted since the report was triggered. `report`: this PDU is a status report.
From: 38.323 5.4.1 -/
structure WhileStatusDue where
  atEnd : Bool := false
  first : Bool := true
  report : Bool := false
deriving DecidableEq
def Moment.whileStatusDue (b : Moment) : List WhileStatusDue := if !b.before.statusDue || !b.before.exists_ || !b.before.config.atUe || b.before.suspended then [] else match b.act with
  | .submits _ p => [{ first := !b.before.overtaken, report := b.as_.control && controlKind p == some .status }]
  | .settled => [{ atEnd := true }]
  | _ => []

/-- A triggered PDCP status report is submitted to lower layers as the first PDCP PDU for transmission. -/
abbrev statusComesFirst : Rule WhileStatusDue where
  sources := [⟨"38.323", "5.4.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.atEnd = false ∧ x.first = true
  demands x := x.report = true
  respected := { report := true }
  broken := { report := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusComesFirst.watch : Watch statusComesFirst where read := observe (atOnce Moment.whileStatusDue)

/-- A triggered PDCP status report is compiled and submitted: it does not wait for ever. -/
abbrev statusIsSubmitted : Rule WhileStatusDue where
  sources := [⟨"38.323", "5.4.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.report = true ∨ x.atEnd = true
  demands x := x.report = true
  respected := { report := true }
  broken := { atEnd := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusIsSubmitted.watch : Watch statusIsSubmitted where read := observe (atOnce Moment.whileStatusDue)

/-- A PDCP status report submitted, and what the receiving side holds. `deliv`, `next`: RX_DELIV and RX_NEXT. `stored`: the COUNTs of the SDUs received out of sequence, ascending, each with whether its decompression failed. `gone`: those considered as discarded because of an SN gap report, which have not been received either.
From: 38.323 5.4.1, 38.323 6.2.3.1 -/
structure StatusContent where
  fmc : Nat
  bitmap : Octets
  deliv : Nat
  next : Nat
  stored : List (Nat × Bool) := []
  gone : List Nat := []
deriving DecidableEq

/-- The COUNTs about which the bitmap speaks, each with its bit. -/
def bitmapSays (first : Nat) (bitmap : Octets) : List (Nat × Bool) := (bitsOf bitmap).zipIdx.map fun (b, i) => ((first + i + 1) % 2 ^ 32, b)
/-- How many octets a bitmap from COUNT `first` + 1 to COUNT `last` takes in a Control PDU of at most 9000 octets, of which five come before. -/
def bitmapOctetsFor (first last : Nat) : Nat := min ((last - first + 7) / 8) 8995

/-- Not when a PDU was received after the report was triggered: the text does not say which of the two states it shows. -/
def Moment.statusContents (b : Moment) : List StatusContent := match b.pdu? with
  | some (_, p) => if !b.as_.control || controlKind p != some .status || p.length < 5 || !b.before.exists_ || b.before.rx.fresh || (b.before.statusDue && b.before.moved) then [] else
    let r := b.before.rx; [⟨firstCount p, bitmapField p, r.deliv, r.next, r.stored.toList.map fun (n, s) => (n, s.failed), r.gone.toList⟩]
  | none => []

/-- The FMC field is set to RX_DELIV. -/
abbrev fmcIsRxDeliv : Rule StatusContent where
  sources := [⟨"38.323", "5.4.1"⟩, ⟨"38.323", "6.3.9"⟩, ⟨"38.323", "6.2.3.1"⟩, ⟨"38.323", "6.3.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies _ := True
  demands x := x.fmc = x.deliv
  respected := { fmc := 5, bitmap := [0x40], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  broken := { fmc := 6, bitmap := [0x40], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fmcIsRxDeliv.watch : Watch fmcIsRxDeliv where read := observe (atOnce Moment.statusContents)

/-- Without RX_DELIV < RX_NEXT, there is no Bitmap field. -/
abbrev bitmapOnlyWhenMissing : Rule StatusContent where
  sources := [⟨"38.323", "5.4.1"⟩, ⟨"38.323", "6.3.10"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := ¬ x.deliv < x.next
  demands x := x.bitmap = []
  respected := { fmc := 5, bitmap := [], deliv := 5, next := 5 }
  broken := { fmc := 5, bitmap := [0], deliv := 5, next := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitmapOnlyWhenMissing.watch : Watch bitmapOnlyWhenMissing where read := observe (atOnce Moment.statusContents)

/-- If RX_DELIV < RX_NEXT, the Bitmap field goes from the COUNT after the first missing SDU up to and including the last out-of-sequence SDU, rounded up to a multiple of 8 bits, or up to where the PDCP Control PDU has 9000 bytes. -/
abbrev bitmapReachesLastReceived : Rule StatusContent where
  sources := [⟨"38.323", "5.4.1"⟩, ⟨"38.323", "6.3.10"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.deliv < x.next ∧ x.stored ≠ []
  demands x := ∀ l ∈ x.stored.getLast?, x.bitmap.length = bitmapOctetsFor x.deliv l.1
  respected := { fmc := 5, bitmap := [0x40], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  broken := { fmc := 5, bitmap := [0x40, 0], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitmapReachesLastReceived.watch : Watch bitmapReachesLastReceived where read := observe (atOnce Moment.statusContents)

/-- A bit of the Bitmap is 1 for an SDU that has been received; for one whose decompression failed it may be 0. -/
abbrev bitmapSaysReceived : Rule StatusContent where
  sources := [⟨"38.323", "5.4.1"⟩, ⟨"38.323", "6.3.10"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.deliv < x.next
  demands x := ∀ s ∈ bitmapSays x.fmc x.bitmap, (s.1, false) ∈ x.stored → s.2 = true
  respected := { fmc := 5, bitmap := [0x40], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  broken := { fmc := 5, bitmap := [0x20], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitmapSaysReceived.watch : Watch bitmapSaysReceived where read := observe (atOnce Moment.statusContents)

/-- A bit of the Bitmap is 0 for an SDU that has not been received, one that an SN gap report said discarded included. -/
abbrev bitmapSaysMissing : Rule StatusContent where
  sources := [⟨"38.323", "5.4.1"⟩, ⟨"38.323", "6.3.10"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.deliv < x.next
  demands x := ∀ s ∈ bitmapSays x.fmc x.bitmap, (∀ t ∈ x.stored, t.1 ≠ s.1) → s.2 = false
  respected := { fmc := 5, bitmap := [0x40], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  broken := { fmc := 5, bitmap := [0xc0], deliv := 5, next := 9, stored := [(7, false), (8, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitmapSaysMissing.watch : Watch bitmapSaysMissing where read := observe (atOnce Moment.statusContents)

/-- A PDCP status report received, and what the transmitting side then considers. `held`: the SDUs that it has with their COUNT, by id. `considered`: those that it now considers as successfully delivered.
From: 38.323 5.4.2 -/
structure StatusReception where
  amDrb : Bool
  fmc : Nat
  bitmap : Octets
  held : List (Nat × Nat)
  considered : List Nat
deriving DecidableEq
/-- The report says that this SDU was received. -/
def StatusReception.says (x : StatusReception) (count : Nat) : Bool := count < x.fmc || (countsSet x.fmc x.bitmap).contains count
def Moment.statusReceptions (b : Moment) : List StatusReception := match b.act with
  | .receives l p => let c := b.before.config; if !b.before.canReceive || invalidPdu c l p || !isControl c p || controlKind p != some .status then [] else
    b.notes.filterMap fun | .considersDelivered ids => some ⟨c.amDrb, firstCount p, bitmapField p, b.before.tx.held.toList.map fun (n, g) => (g.id, n), ids⟩ | _ => none
  | _ => []

/-- For an AM DRB, when a PDCP status report is received, each SDU with a COUNT below FMC, or whose bit in the bitmap is 1, is considered as successfully delivered. -/
abbrev reportedAreDelivered : Rule StatusReception where
  sources := [⟨"38.323", "5.4.2"⟩, ⟨"38.323", "6.3.9"⟩, ⟨"38.323", "6.3.10"⟩, ⟨"38.323", "6.2.3.1"⟩, ⟨"38.323", "6.3.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.amDrb = true
  demands x := ∀ h ∈ x.held, x.says h.2 = true → h.1 ∈ x.considered
  respected := ⟨true, 5, [0x40], [(1, 4), (2, 5), (3, 7)], [1, 3]⟩
  broken := ⟨true, 5, [0x40], [(1, 4), (2, 5), (3, 7)], [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportedAreDelivered.watch : Watch reportedAreDelivered where read := observe (atOnce Moment.statusReceptions)

/-- No other SDU is considered as successfully delivered because of a PDCP status report. -/
abbrev othersAreNotDelivered : Rule StatusReception where
  sources := [⟨"38.323", "5.4.2"⟩, ⟨"38.323", "6.3.10"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := ∀ h ∈ x.held, h.1 ∈ x.considered → x.amDrb = true ∧ x.says h.2 = true
  respected := ⟨true, 5, [0x40], [(1, 4), (2, 5), (3, 7)], [1, 3]⟩
  broken := ⟨true, 5, [0x40], [(1, 4), (2, 5), (3, 7)], [1, 2, 3]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def othersAreNotDelivered.watch : Watch othersAreNotDelivered where read := observe (atOnce Moment.statusReceptions)

/-! ## PDCP SN gap report -/

/-- Whether an SN gap report is triggered by a discard. `configured`: sn-GapReport is, for a DRB. `discarded`: the COUNTs of the SDUs that were just discarded and never submitted. `submitted`: SDUs were just discarded, but all had been submitted. `largest`: the largest COUNT of a stored SDU. `unknown`: an SDU was discarded whose COUNT is not known.
From: 38.323 5.16.1 -/
structure GapTrigger where
  configured : Bool
  discarded : List Nat := []
  largest : Option Nat := none
  unknown : Bool := false
  triggered : Bool
deriving DecidableEq
def GapTrigger.asked (x : GapTrigger) : Bool := x.configured && x.discarded.any fun n => x.largest.any (n < ·)

def Moment.gapTriggers (b : Moment) : List GapTrigger := if b.setsUp then [] else b.notes.filterMap fun
  | .triggers .gapReport x =>
    let t := b.before.tx; let u := b.prescribed.tx; let c := b.before.config
    some {
           configured := c.gapReport && c.bearer = .drb, discarded := t.held.toList.filterMap fun (n, g) => if !u.held.contains n && g.links.isEmpty then some n else none, largest := greatest u.held,
           unknown := t.waiting.toList.any fun (a, g) => g.dropped.isNone && (u.waiting[a]?).any (·.dropped.isSome), triggered := x }
  | _ => none

/-- For a DRB configured to send a PDCP SN gap report, one is triggered when SDUs are discarded that were not submitted to lower layers, and at least one stored SDU is associated with a larger COUNT. -/
abbrev triggersGapReport : Rule GapTrigger where
  sources := [⟨"38.323", "5.16.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.asked = true
  demands x := x.triggered = true
  respected := { configured := true, discarded := [5], largest := some 7, triggered := true }
  broken := { configured := true, discarded := [5], largest := some 7, triggered := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersGapReport.watch : Watch triggersGapReport where read := observe (atOnce Moment.gapTriggers)

/-- Otherwise none is triggered. -/
abbrev triggersGapOnlyThen : Rule GapTrigger where
  sources := [⟨"38.323", "5.16.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.asked = false ∧ x.unknown = false
  demands x := x.triggered = false
  respected := { configured := true, discarded := [5], largest := some 4, triggered := false }
  broken := { configured := false, discarded := [5], largest := some 7, triggered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersGapOnlyThen.watch : Watch triggersGapOnlyThen where read := observe (atOnce Moment.gapTriggers)

/-- A PDCP SN gap report submitted. `configured`: as in `GapTrigger`. `triggers`: for each SN gap report triggered and not submitted, the COUNTs of the SDUs discarded, ascending; it is empty when they are not known. `held`: the COUNTs of the SDUs that the entity has, or that it submitted before they were discarded.
From: 38.323 5.16.1, 38.323 6.2.3.5 -/
structure GapContent where
  configured : Bool := true
  fdc : Nat
  bitmap : Octets
  triggers : List (List Nat)
  held : List Nat := []
deriving DecidableEq

/-- The COUNTs that the report says discarded: FDC, and those whose bit is 1. -/
def GapContent.reported (x : GapContent) : List Nat := x.fdc :: countsSet x.fdc x.bitmap

/-- Of the SDUs that the entity has, only those that the report can speak of. -/
def Moment.gapContents (b : Moment) : List GapContent := match b.pdu? with
  | some (_, p) => if !b.as_.control || controlKind p != some .gapReport || p.length < 5 || !b.before.exists_ then [] else
    let t := b.before.tx; let first := firstCount p; let reach := first + 8 * (p.length - 5); let near (n : Nat) : Bool := first ≤ n && n ≤ reach
    [⟨b.before.config.gapReport && b.before.config.bearer = .drb, first, bitmapField p, b.before.gaps, (t.held.toList.filter fun x => near x.1).map (·.1) ++ (t.lost.toList.filter fun x => near x.1 && !x.2.links.isEmpty).map (·.1)⟩]
  | none => []

/-- A PDCP SN gap report is sent only for a DRB configured with sn-GapReport. -/
abbrev gapReportOnlyIfConfigured : Rule GapContent where
  sources := [⟨"38.323", "5.16.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.configured = true
  respected := { fdc := 5, bitmap := [0x90], triggers := [[5, 6, 9]], held := [7, 8] }
  broken := { configured := false, fdc := 5, bitmap := [], triggers := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapReportOnlyIfConfigured.watch : Watch gapReportOnlyIfConfigured where read := observe (atOnce Moment.gapContents)

/-- The FDC field is set to the smallest COUNT of the discarded SDUs. -/
abbrev fdcIsSmallest : Rule GapContent where
  sources := [⟨"38.323", "5.16.1"⟩, ⟨"38.323", "6.3.15"⟩, ⟨"38.323", "6.2.3.5"⟩, ⟨"38.323", "6.3.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.triggers ≠ []
  demands x := ∃ l ∈ x.triggers, l.head? = some x.fdc
  respected := { fdc := 5, bitmap := [0x90], triggers := [[5, 6, 9]], held := [7, 8] }
  broken := { fdc := 6, bitmap := [0x20], triggers := [[5, 6, 9]], held := [7, 8] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fdcIsSmallest.watch : Watch fdcIsSmallest where read := observe (atOnce Moment.gapContents)

/-- If more than one SDU is discarded, the Discard Bitmap field goes from the COUNT after the first of them up to and including the last of them, rounded up to a multiple of 8 bits, or up to where the PDCP Control PDU has 9000 bytes. If only one is, there is no such field. -/
abbrev discardBitmapLength : Rule GapContent where
  sources := [⟨"38.323", "5.16.1"⟩, ⟨"38.323", "6.3.16"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := ∃ l ∈ x.triggers, l.head? = some x.fdc
  demands x := ∃ l ∈ x.triggers, l.head? = some x.fdc ∧ x.bitmap.length = bitmapOctetsFor x.fdc (l.getLastD x.fdc)
  respected := { fdc := 5, bitmap := [0x90], triggers := [[5, 6, 9]], held := [7, 8] }
  broken := { fdc := 5, bitmap := [0x90, 0], triggers := [[5, 6, 9]], held := [7, 8] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardBitmapLength.watch : Watch discardBitmapLength where read := observe (atOnce Moment.gapContents)

/-- A bit of the Discard Bitmap is 1 for the discarded SDUs. -/
abbrev discardBitmapSaysDiscarded : Rule GapContent where
  sources := [⟨"38.323", "5.16.1"⟩, ⟨"38.323", "6.3.16"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := ∃ l ∈ x.triggers, l.head? = some x.fdc
  demands x := ∃ l ∈ x.triggers, l.head? = some x.fdc ∧ ∀ s ∈ bitmapSays x.fdc x.bitmap, s.1 ∈ l → s.2 = true
  respected := { fdc := 5, bitmap := [0x90], triggers := [[5, 6, 9]], held := [7, 8] }
  broken := { fdc := 5, bitmap := [0x80], triggers := [[5, 6, 9]], held := [7, 8] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardBitmapSaysDiscarded.watch : Watch discardBitmapSaysDiscarded where read := observe (atOnce Moment.gapContents)

/-- It is 0 for all other SDUs: a report never says discarded an SDU that the entity still has, or that it submitted. -/
abbrev discardBitmapSaysOthers : Rule GapContent where
  sources := [⟨"38.323", "5.16.1"⟩, ⟨"38.323", "6.3.16"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := ∀ n ∈ x.reported, n ∉ x.held ∧ (x.triggers = [] ∨ ∃ l ∈ x.triggers, n ∈ l)
  respected := { fdc := 5, bitmap := [0x90], triggers := [[5, 6, 9]], held := [7, 8] }
  broken := { fdc := 5, bitmap := [0xd0], triggers := [[5, 6, 9]], held := [7, 8] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardBitmapSaysOthers.watch : Watch discardBitmapSaysOthers where read := observe (atOnce Moment.gapContents)

/-- An entity that said that an SN gap report is triggered has had all the time that it needs. `submitted`: the report was submitted.
From: 38.323 5.16.1 -/
structure GapReportEnd where
  submitted : Bool
deriving DecidableEq
def Moment.gapReportEnds (b : Moment) : List GapReportEnd := match b.act with
  | .settled => if b.before.gapSaid && b.before.exists_ then [⟨false⟩] else []
  | .submits _ p => if b.before.gapSaid && b.as_.control && controlKind p == some .gapReport then [⟨true⟩] else []
  | _ => []

/-- A PDCP SN gap report that is triggered is compiled and submitted to lower layers. How often reports are triggered is left to the UE. -/
abbrev gapReportIsSubmitted : Rule GapReportEnd where
  sources := [⟨"38.323", "5.16.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.submitted = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapReportIsSubmitted.watch : Watch gapReportIsSubmitted where read := observe (atOnce Moment.gapReportEnds)

/-! ## Data volume -/

/-- An SDU of a transmitting entity, for the data volume. `submitted`: a PDU for it was submitted to lower layers. `again`: it, or its PDU, is to be retransmitted. `remaining`: the remaining time till its discardTimer expires or, with pdu-SetDiscard, the shortest one in its PDU Set.
From: 38.323 5.6, 38.323 5.15 -/
structure VolumeSdu where
  id : Nat
  submitted : Bool := false
  again : Bool := false
  remaining : Option Nat := none
deriving DecidableEq

/-- What an entity counts as PDCP data volume for a purpose of MAC. `sdus`: the SDUs that it has, in ascending order of COUNT. `critical`: remainingTimeThreshold. `thresholds`: the DSR-ReportingThresholds, ascending. `reportsOthers`: dsr-ReportNonDelayCriticalData is configured.
`controls`: how many PDCP Control PDUs wait; `none`: not known. `fresh`: the SDUs counted because no PDU was constructed for them, or it was not submitted. `again`: those counted because they are to be retransmitted. `control`: how many Control PDUs are counted.
From: 38.323 5.6, 38.323 5.15 -/
structure VolumeCount where
  purpose : VolumePurpose
  am : Bool := true
  sdus : List VolumeSdu
  critical : Option Nat := none
  thresholds : List Nat := []
  reportsOthers : Bool := false
  controls : Option Nat := some 0
  fresh : List Nat
  again : List Nat := []
  control : Nat := 0
deriving DecidableEq

def Moment.volumeCounts (b : Moment) : List VolumeCount := b.notes.filterMap fun
  | .counts p fresh again control =>
    let e := b.after; let t := e.tx; let c := e.config; let having := t.having
    let sets := if c.pduSetDiscard then having.foldl (fun (m : Std.TreeMap Nat Nat) g => match g.facts.pduSet, g.remaining with | some s, some r => m.insert s (min r (m.getD s r)) | _, _ => m) ∅ else ∅
    let due : Std.TreeSet Nat := .ofList t.due
    some {
           purpose := p, am := c.am, sdus := having.map fun g => ⟨g.id, !g.links.isEmpty, g.count.any due.contains, if c.pduSetDiscard && g.facts.pduSet.isSome then g.facts.pduSet.bind (sets[·]?) else g.remaining⟩, critical := c.criticalBelow,
           thresholds := c.reportingThresholds, reportsOthers := c.reportsNonCritical, controls := if c.gapReport then none else some (FiveG.NrRlc.truth e.statusDue + e.feedback.countP (·.1 != .ehcFeedback) + max e.established.length (e.feedback.countP (·.1 == .ehcFeedback))), fresh := fresh, again := again, control := control }
  | _ => none

/-- The SDU has not been submitted, and is not to be retransmitted. -/
def VolumeSdu.fresh (s : VolumeSdu) : Bool := !s.submitted && !s.again
/-- Delay-critical (38.323 3.1). -/
def VolumeCount.isCritical (x : VolumeCount) (s : VolumeSdu) : Bool := match x.critical, s.remaining with | some t, some r => r < t | _, _ => false
/-- Delay-reporting, associated with the i:th DSR-ReportingThreshold (38.323 3.1). -/
def reportingWith (thresholds : List Nat) (i : Nat) (remaining : Option Nat) : Bool := match thresholds[i - 1]?, remaining with
  | some t, some r => i ≥ 1 && r < t && (if i = 1 then 0 < r else (thresholds[i - 2]?).any (· ≤ r))
  | _, _ => false
/-- Non-delay-reporting, associated with the i:th threshold (38.323 3.1): it goes before a delay-reporting one associated with it, and is none itself. -/
def othersBefore (thresholds : List Nat) (i : Nat) : List VolumeSdu → List Nat
  | [] => []
  | s :: r => if !reportingWith thresholds i s.remaining && s.fresh && r.any (fun u => reportingWith thresholds i u.remaining) then s.id :: othersBefore thresholds i r else othersBefore thresholds i r
/-- The SDUs that count for the i:th threshold, whatever counts for a lower one. -/
def VolumeCount.countsFor (x : VolumeCount) (i : Nat) : List Nat :=
  ((x.sdus.filter fun s => s.fresh && reportingWith x.thresholds i s.remaining).map (·.id)) ++ (if x.reportsOthers then othersBefore x.thresholds i x.sdus else [])
/-- Without those that count already for a lower threshold. -/
def VolumeCount.newFor (x : VolumeCount) (i : Nat) : List Nat := (x.countsFor i).filter fun id => !(List.range (i - 1)).any fun k => (x.countsFor (k + 1)).contains id

/-- For buffer status reporting, the PDCP data volume has the PDCP SDUs for which no PDCP Data PDUs have been constructed, and the PDCP Data PDUs that have not been submitted to lower layers. -/
abbrev volumeHasUnsent : Rule VolumeCount where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .bufferStatus
  demands x := ∀ s ∈ x.sdus, s.fresh = true → s.id ∈ x.fresh
  respected := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [3, 4], again := [1], control := 1 }
  broken := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [3], again := [1], control := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeHasUnsent.watch : Watch volumeHasUnsent where read := observe (atOnce Moment.volumeCounts)

/-- For AM DRBs, it has the SDUs to be retransmitted because of a re-establishment or an uplink data switching, and the PDUs to be retransmitted because of a data recovery. -/
abbrev volumeHasRetransmissions : Rule VolumeCount where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .bufferStatus ∧ x.am = true
  demands x := ∀ s ∈ x.sdus, s.again = true → s.id ∈ x.again
  respected := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [3, 4], again := [1], control := 1 }
  broken := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [3, 4], again := [], control := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeHasRetransmissions.watch : Watch volumeHasRetransmissions where read := observe (atOnce Moment.volumeCounts)

/-- It has the PDCP Control PDUs. -/
abbrev volumeHasControlPdus : Rule VolumeCount where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .bufferStatus ∧ x.controls ≠ none
  demands x := ∀ n ∈ x.controls, x.control = n
  respected := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [3, 4], again := [1], control := 1 }
  broken := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [3, 4], again := [1], control := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeHasControlPdus.watch : Watch volumeHasControlPdus where read := observe (atOnce Moment.volumeCounts)

/-- It has nothing else: no SDU whose PDU was submitted and is not to be retransmitted. -/
abbrev volumeHasNothingElse : Rule VolumeCount where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .bufferStatus
  demands x := (∀ i ∈ x.fresh, ∃ s ∈ x.sdus, s.id = i ∧ s.fresh = true) ∧ ∀ i ∈ x.again, ∃ s ∈ x.sdus, s.id = i ∧ s.again = true
  respected := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [3, 4], again := [1], control := 1 }
  broken := { purpose := .bufferStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], controls := some 1, fresh := [2, 3, 4], again := [1], control := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeHasNothingElse.watch : Watch volumeHasNothingElse where read := observe (atOnce Moment.volumeCounts)

/-- For single entry delay status reporting, the delay-critical PDCP data volume has the delay-critical PDCP SDUs for which no PDCP Data PDUs have been constructed, and the PDCP Data PDUs that contain them and have not been submitted. -/
abbrev criticalHasUnsent : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .delayStatus
  demands x := ∀ s ∈ x.sdus, s.fresh = true ∧ x.isCritical s = true → s.id ∈ x.fresh
  respected := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [3], again := [1], control := 1 }
  broken := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [], again := [1], control := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalHasUnsent.watch : Watch criticalHasUnsent where read := observe (atOnce Moment.volumeCounts)

/-- For AM DRBs, it has all SDUs and PDUs to be retransmitted, delay-critical or not. -/
abbrev criticalHasRetransmissions : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .delayStatus ∧ x.am = true
  demands x := ∀ s ∈ x.sdus, s.again = true → s.id ∈ x.again
  respected := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [3], again := [1], control := 1 }
  broken := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [3], again := [], control := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalHasRetransmissions.watch : Watch criticalHasRetransmissions where read := observe (atOnce Moment.volumeCounts)

/-- It has the PDCP Control PDUs. -/
abbrev criticalHasControlPdus : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .delayStatus ∧ x.controls ≠ none
  demands x := ∀ n ∈ x.controls, x.control = n
  respected := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [3], again := [1], control := 1 }
  broken := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [3], again := [1], control := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalHasControlPdus.watch : Watch criticalHasControlPdus where read := observe (atOnce Moment.volumeCounts)

/-- It has nothing else, in particular no SDU not submitted that is not delay-critical. -/
abbrev criticalHasNothingElse : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.purpose = .delayStatus
  demands x := (∀ i ∈ x.fresh, ∃ s ∈ x.sdus, s.id = i ∧ s.fresh = true ∧ x.isCritical s = true) ∧ ∀ i ∈ x.again, ∃ s ∈ x.sdus, s.id = i ∧ s.again = true
  respected := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [3], again := [1], control := 1 }
  broken := { purpose := .delayStatus, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], critical := some 5, controls := some 1, fresh := [3, 4], again := [1], control := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalHasNothingElse.watch : Watch criticalHasNothingElse where read := observe (atOnce Moment.volumeCounts)

/-- The number of the DSR-ReportingThreshold for which it counts, from 1. -/
def VolumeCount.threshold (x : VolumeCount) : Option Nat := match x.purpose with | .delayStatusThreshold i => some i | _ => none

/-- For multiple entry delay status reporting, the data volume associated with the i:th DSR-ReportingThreshold has the delay-reporting SDUs associated with it that are not submitted, constructed as PDUs or not, and, if dsr-ReportNonDelayCriticalData is configured, the non-delay-reporting ones, except those that count already for a lower threshold. -/
abbrev thresholdHasUnsent : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold ≠ none
  demands x := ∀ i ∈ x.threshold, ∀ n ∈ x.newFor i, n ∈ x.fresh
  respected := { purpose := .delayStatusThreshold 2, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [4], again := [], control := 0 }
  broken := { purpose := .delayStatusThreshold 2, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [], again := [], control := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdHasUnsent.watch : Watch thresholdHasUnsent where read := observe (atOnce Moment.volumeCounts)

/-- It has no other SDU that is not submitted: none that counts for a lower threshold, none that is not delay-reporting without dsr-ReportNonDelayCriticalData. -/
abbrev thresholdHasNoOther : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold ≠ none
  demands x := ∀ i ∈ x.threshold, ∀ n ∈ x.fresh, n ∈ x.newFor i
  respected := { purpose := .delayStatusThreshold 2, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [4], again := [], control := 0 }
  broken := { purpose := .delayStatusThreshold 2, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [3, 4], again := [], control := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdHasNoOther.watch : Watch thresholdHasNoOther where read := observe (atOnce Moment.volumeCounts)

/-- For AM DRBs, the volume associated with the first threshold has the SDUs and PDUs to be retransmitted. -/
abbrev firstThresholdHasRetransmissions : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold = some 1 ∧ x.am = true
  demands x := ∀ s ∈ x.sdus, s.again = true → s.id ∈ x.again
  respected := { purpose := .delayStatusThreshold 1, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [3], again := [1], control := 1 }
  broken := { purpose := .delayStatusThreshold 1, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [3], again := [], control := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstThresholdHasRetransmissions.watch : Watch firstThresholdHasRetransmissions where read := observe (atOnce Moment.volumeCounts)

/-- The volume associated with the first threshold has the PDCP Control PDUs. -/
abbrev firstThresholdHasControlPdus : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold = some 1 ∧ x.controls ≠ none
  demands x := ∀ n ∈ x.controls, x.control = n
  respected := { purpose := .delayStatusThreshold 1, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [3], again := [1], control := 1 }
  broken := { purpose := .delayStatusThreshold 1, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [3], again := [1], control := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstThresholdHasControlPdus.watch : Watch firstThresholdHasControlPdus where read := observe (atOnce Moment.volumeCounts)

/-- The volumes associated with the other thresholds have neither, and that of the first has no SDU that is not to be retransmitted as one that is. -/
abbrev laterThresholdsHaveNeither : Rule VolumeCount where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold ≠ none
  demands x := ∀ i ∈ x.threshold, if i = 1 then ∀ n ∈ x.again, ∃ s ∈ x.sdus, s.id = n ∧ s.again = true else x.again = [] ∧ x.control = 0
  respected := { purpose := .delayStatusThreshold 2, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [4], again := [], control := 0 }
  broken := { purpose := .delayStatusThreshold 2, sdus := [⟨1, true, true, some 9⟩, ⟨2, true, false, some 9⟩, ⟨3, false, false, some 4⟩, ⟨4, false, false, some 8⟩], thresholds := [5, 9], reportsOthers := true, controls := some 1, fresh := [4], again := [1], control := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterThresholdsHaveNeither.watch : Watch laterThresholdsHaveNeither where read := observe (atOnce Moment.volumeCounts)

/-- An indication about the delay of an SDU to a lower layer. `threshold`: `none` for the delay-critical indication, `some i` for the DSR data indication associated with the i:th DSR-ReportingThreshold. `submitted`: the PDU of the SDU is, or was, submitted to this lower layer.
`met`: the SDU is delay-critical, or is associated with this threshold as a delay-reporting SDU or, if dsr-ReportNonDelayCriticalData is configured, as a non-delay-reporting one; `metBefore`: it was so already before this event. `now`: the PDU is submitted by this very event. `told`: the indication is given.
From: 38.323 5.15 -/
structure DelayTold where
  threshold : Option Nat
  submitted : Bool
  met : Bool
  metBefore : Bool
  now : Bool
  told : Bool
deriving DecidableEq

/-- Whether an SDU meets it in this state. -/
def PdcpEntity.delayMet (e : PdcpEntity) (g : GivenSdu) : Option Nat → Bool
  | none => let c := e.config; match c.criticalBelow, e.tx.shortest c g with | some t, some r => r < t | _, _ => false
  | some i =>
    let c := e.config; let r := reportingWith c.reportingThresholds i (e.tx.shortest c g)
    r || (c.reportsNonCritical && match g.count with
      | some n => e.tx.having.any fun h => (h.count.isNone || h.count.any (n < ·)) && reportingWith c.reportingThresholds i (e.tx.shortest c h)
      | none => false)

def Moment.delaysTold (b : Moment) : List DelayTold := b.notes.filterMap fun a =>
  let make (l id : Nat) (t : Option Nat) (x : Bool) : Option DelayTold := (b.after.tx.find id).map fun g =>
    let had := (b.before.tx.find id).any fun h => h.links.contains l
    ⟨t, g.links.contains l, b.after.delayMet g t, (b.before.tx.find id).any fun h => b.before.delayMet h t, !had && g.links.contains l, x⟩
  match a with | .tells l (.delayCritical id) x => make l id none x | .tells l (.delayReporting id i) x => make l id (some i) x | _ => none

/-- The entity provides a delay-critical indication for a PDCP Data PDU to lower layers when the PDU was already submitted and its SDU becomes delay-critical, or when it is submitted and its SDU is already delay-critical. -/
abbrev indicatesCritical : Rule DelayTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold = none ∧ x.submitted = true ∧ x.met = true ∧ (x.now = true ∨ x.metBefore = false)
  demands x := x.told = true
  respected := ⟨none, true, true, false, false, true⟩
  broken := ⟨none, true, true, false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesCritical.watch : Watch indicatesCritical where read := observe (atOnce Moment.delaysTold)

/-- It does not for an SDU that is not delay-critical, nor for a PDU not submitted. -/
abbrev indicatesCriticalOnlyThen : Rule DelayTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold = none ∧ (x.submitted = false ∨ x.met = false)
  demands x := x.told = false
  respected := ⟨none, true, false, false, true, false⟩
  broken := ⟨none, true, false, false, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesCriticalOnlyThen.watch : Watch indicatesCriticalOnlyThen where read := observe (atOnce Moment.delaysTold)

/-- It provides a DSR data indication associated with the i:th DSR-ReportingThreshold for a PDCP Data PDU to lower layers when the PDU was already submitted and its SDU becomes a delay-reporting SDU associated with this threshold, or a non-delay-reporting one if dsr-ReportNonDelayCriticalData is configured, or when it is submitted and its SDU is already one. -/
abbrev indicatesReporting : Rule DelayTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold ≠ none ∧ x.submitted = true ∧ x.met = true ∧ (x.now = true ∨ x.metBefore = false)
  demands x := x.told = true
  respected := ⟨some 2, true, true, false, false, true⟩
  broken := ⟨some 2, true, true, false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesReporting.watch : Watch indicatesReporting where read := observe (atOnce Moment.delaysTold)

/-- It does not for an SDU that is not associated with this threshold, nor for a PDU not submitted. -/
abbrev indicatesReportingOnlyThen : Rule DelayTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.threshold ≠ none ∧ (x.submitted = false ∨ x.met = false)
  demands x := x.told = false
  respected := ⟨some 2, true, false, false, true, false⟩
  broken := ⟨some 2, true, false, false, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesReportingOnlyThen.watch : Watch indicatesReportingOnlyThen where read := observe (atOnce Moment.delaysTold)

/-! ## Which MAC entity is told what -/

/-- What an entity indicates of a data volume to the MAC entity associated with one link. The situation is the one of `RoutedPdu`. `delay`: the volume is the delay-critical or a delay-reporting one, not the one for buffer status reporting. `rlc`: the link is a Uu RLC entity, not the SRAP entity or the N3C.
From: 38.323 5.6, 38.323 5.15 -/
structure VolumeTold where
  delay : Bool := false
  shape : LowerShape := .several
  link : Nat
  rlc : Bool := true
  primary : Nat := 0
  other : Option Nat := none
  duplicating : Bool := false
  active : List Nat := []
  over : Option Bool := some false
  daps : Bool := false
  switched : Bool := false
  ofTarget : Bool := false
  share : VolumeShare
deriving DecidableEq
def Moment.volumesTold (b : Moment) : List VolumeTold := let e := b.after; let c := e.config; if c.shape = .single || c.shape = .sidelinkPair then [] else b.notes.filterMap fun
  | .tellsVolume p l s => some {
      delay := p != .bufferStatus, shape := c.shape, link := l, rlc := c.sendingRlc.contains l, primary := c.primary, other := c.otherPath, duplicating := e.duplicating, active := e.active,
      over := overThreshold c.splitThreshold (b.first fun | .pendingInAll n => some n | _ => none), daps := c.daps, switched := e.switched, ofTarget := (c.links[l]?).any (·.target), share := s }
  | _ => none
/-- Without duplication, there is less data than ul-DataSplitThreshold, or no split. -/
def VolumeTold.little (x : VolumeTold) : Bool := !x.duplicating && (x.over == some false || (x.shape = .several && x.other.isNone))
/-- Without duplication, there is as much data, or more. -/
def VolumeTold.much (x : VolumeTold) : Bool := !x.duplicating && x.over == some true && !(x.shape = .several && x.other.isNone)

/-- If PDCP duplication is activated, the PDCP data volume is indicated to the MAC entity associated with the primary RLC entity, or with the SRAP entity if the MP primary path is the indirect path. -/
abbrev volumeToPrimary : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.duplicating = true ∧ x.link = x.primary
  demands x := x.share = .entire
  respected := { delay := false, link := 0, duplicating := true, active := [1], share := .entire }
  broken := { delay := false, link := 0, duplicating := true, active := [1], share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeToPrimary.watch : Watch volumeToPrimary where read := observe (atOnce Moment.volumesTold)

/-- The PDCP data volume is indicated, excluding the PDCP Control PDU, to the MAC entity associated with any other RLC entity activated for PDCP duplication. -/
abbrev volumeToDuplicates : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.duplicating = true ∧ x.link ≠ x.primary ∧ x.link ∈ x.active ∧ x.rlc = true
  demands x := x.share = .exceptControl
  respected := { delay := false, link := 1, duplicating := true, active := [1], share := .exceptControl }
  broken := { delay := false, link := 1, duplicating := true, active := [1], share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeToDuplicates.watch : Watch volumeToDuplicates where read := observe (atOnce Moment.volumesTold)

/-- The PDCP data volume is indicated as 0 to the MAC entity associated with an RLC entity deactivated for PDCP duplication. -/
abbrev volumeZeroToDeactivated : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.duplicating = true ∧ x.link ≠ x.primary ∧ x.link ∉ x.active ∧ x.rlc = true
  demands x := x.share = .zero
  respected := { delay := false, link := 2, duplicating := true, active := [1], share := .zero }
  broken := { delay := false, link := 2, duplicating := true, active := [1], share := .exceptControl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeZeroToDeactivated.watch : Watch volumeZeroToDeactivated where read := observe (atOnce Moment.volumesTold)

/-- Without duplication, if the split secondary RLC entity is configured and the data pending is equal to or larger than ul-DataSplitThreshold, the PDCP data volume is indicated to both the MAC entities associated with the primary and the split secondary RLC entity. -/
abbrev volumeToBoth : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.much = true ∧ x.shape = .several ∧ (x.link = x.primary ∨ x.other = some x.link)
  demands x := x.share = .entire
  respected := { delay := false, link := 1, other := some 1, over := some true, share := .entire }
  broken := { delay := false, link := 1, other := some 1, over := some true, share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeToBoth.watch : Watch volumeToBoth where read := observe (atOnce Moment.volumesTold)

/-- The PDCP data volume is then indicated as 0 to the MAC entity associated with any other RLC entity. -/
abbrev volumeZeroBesideBoth : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.much = true ∧ x.shape = .several ∧ x.link ≠ x.primary ∧ x.other ≠ some x.link
  demands x := x.share = .zero
  respected := { delay := false, link := 2, other := some 1, over := some true, share := .zero }
  broken := { delay := false, link := 2, other := some 1, over := some true, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeZeroBesideBoth.watch : Watch volumeZeroBesideBoth where read := observe (atOnce Moment.volumesTold)

/-- In multi-path without duplication, if the data pending is equal to or larger than ul-DataSplitThreshold, the PDCP data volume is indicated to both the MAC entity associated with the Uu RLC entity, primary or split secondary, and the MAC entity associated with the SRAP entity. -/
abbrev volumeToBothPaths : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.much = true ∧ x.shape = .multiPath ∧ (x.link = x.primary ∨ x.other = some x.link)
  demands x := x.share = .entire
  respected := { delay := false, shape := .multiPath, link := 1, other := some 1, over := some true, share := .entire }
  broken := { delay := false, shape := .multiPath, link := 1, other := some 1, over := some true, share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeToBothPaths.watch : Watch volumeToBothPaths where read := observe (atOnce Moment.volumesTold)

/-- The PDCP data volume is then indicated as 0 to the MAC entity associated with any other Uu RLC entity. -/
abbrev volumeZeroBesidePaths : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.much = true ∧ x.shape = .multiPath ∧ x.link ≠ x.primary ∧ x.other ≠ some x.link
  demands x := x.share = .zero
  respected := { delay := false, shape := .multiPath, link := 2, other := some 1, over := some true, share := .zero }
  broken := { delay := false, shape := .multiPath, link := 2, other := some 1, over := some true, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeZeroBesidePaths.watch : Watch volumeZeroBesidePaths where read := observe (atOnce Moment.volumesTold)

/-- Otherwise, for a DAPS bearer, while uplink data switching has not been requested, the PDCP data volume is indicated to the MAC entity associated with the source cell. -/
abbrev volumeToSource : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.little = true ∧ x.daps = true ∧ x.switched = false ∧ x.ofTarget = false
  demands x := x.share = .entire
  respected := { delay := false, link := 0, daps := true, share := .entire }
  broken := { delay := false, link := 0, daps := true, share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeToSource.watch : Watch volumeToSource where read := observe (atOnce Moment.volumesTold)

/-- The PDCP data volume is not indicated to the MAC entity associated with the target cell before the switching. -/
abbrev volumeNotToTarget : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.little = true ∧ x.daps = true ∧ x.switched = false ∧ x.ofTarget = true
  demands x := x.share = .zero
  respected := { delay := false, link := 1, daps := true, ofTarget := true, share := .zero }
  broken := { delay := false, link := 1, daps := true, ofTarget := true, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeNotToTarget.watch : Watch volumeNotToTarget where read := observe (atOnce Moment.volumesTold)

/-- Once uplink data switching has been requested, the PDCP data volume is indicated to the MAC entity associated with the target cell, excluding the PDCP Control PDU for interspersed ROHC feedback associated with the source cell. -/
abbrev volumeToTarget : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.little = true ∧ x.daps = true ∧ x.switched = true ∧ x.ofTarget = true
  demands x := x.share = .exceptSourceFeedback
  respected := { delay := false, link := 1, daps := true, switched := true, ofTarget := true, share := .exceptSourceFeedback }
  broken := { delay := false, link := 1, daps := true, switched := true, ofTarget := true, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeToTarget.watch : Watch volumeToTarget where read := observe (atOnce Moment.volumesTold)

/-- Of the PDCP data volume, only the PDCP Control PDU for interspersed ROHC feedback associated with the source cell is then indicated to the MAC entity associated with the source cell. -/
abbrev feedbackVolumeToSource : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.little = true ∧ x.daps = true ∧ x.switched = true ∧ x.ofTarget = false
  demands x := x.share = .onlySourceFeedback
  respected := { delay := false, link := 0, daps := true, switched := true, share := .onlySourceFeedback }
  broken := { delay := false, link := 0, daps := true, switched := true, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedbackVolumeToSource.watch : Watch feedbackVolumeToSource where read := observe (atOnce Moment.volumesTold)

/-- Otherwise the PDCP data volume is indicated to the MAC entity associated with the primary RLC entity or, if the MP primary path is the indirect path, with the SRAP entity. -/
abbrev volumeToPrimaryAlone : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.little = true ∧ x.daps = false ∧ x.link = x.primary
  demands x := x.share = .entire
  respected := { delay := false, link := 0, other := some 1, share := .entire }
  broken := { delay := false, link := 0, other := some 1, share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeToPrimaryAlone.watch : Watch volumeToPrimaryAlone where read := observe (atOnce Moment.volumesTold)

/-- The PDCP data volume is then indicated as 0 to the MAC entity associated with any other RLC entity. -/
abbrev volumeZeroToOthers : Rule VolumeTold where
  sources := [⟨"38.323", "5.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = false ∧ x.little = true ∧ x.daps = false ∧ x.link ≠ x.primary ∧ x.rlc = true
  demands x := x.share = .zero
  respected := { delay := false, link := 1, other := some 1, share := .zero }
  broken := { delay := false, link := 1, other := some 1, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeZeroToOthers.watch : Watch volumeZeroToOthers where read := observe (atOnce Moment.volumesTold)

/-- If PDCP duplication is activated, the delay-critical or delay-reporting PDCP data volume is indicated to the MAC entity associated with the primary RLC entity. -/
abbrev delayVolumeToPrimary : Rule VolumeTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = true ∧ x.shape = .several ∧ x.duplicating = true ∧ x.link = x.primary
  demands x := x.share = .entire
  respected := { delay := true, link := 0, duplicating := true, active := [1], share := .entire }
  broken := { delay := true, link := 0, duplicating := true, active := [1], share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayVolumeToPrimary.watch : Watch delayVolumeToPrimary where read := observe (atOnce Moment.volumesTold)

/-- The delay-critical or delay-reporting PDCP data volume is indicated, excluding the PDCP Control PDU, to the MAC entity associated with any other RLC entity activated for PDCP duplication. -/
abbrev delayVolumeToDuplicates : Rule VolumeTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = true ∧ x.shape = .several ∧ x.duplicating = true ∧ x.link ≠ x.primary ∧ x.link ∈ x.active ∧ x.rlc = true
  demands x := x.share = .exceptControl
  respected := { delay := true, link := 1, duplicating := true, active := [1], share := .exceptControl }
  broken := { delay := true, link := 1, duplicating := true, active := [1], share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayVolumeToDuplicates.watch : Watch delayVolumeToDuplicates where read := observe (atOnce Moment.volumesTold)

/-- The delay-critical or delay-reporting PDCP data volume is indicated as 0 to the MAC entity associated with an RLC entity deactivated for PDCP duplication. -/
abbrev delayVolumeZeroToDeactivated : Rule VolumeTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = true ∧ x.shape = .several ∧ x.duplicating = true ∧ x.link ≠ x.primary ∧ x.link ∉ x.active ∧ x.rlc = true
  demands x := x.share = .zero
  respected := { delay := true, link := 2, duplicating := true, active := [1], share := .zero }
  broken := { delay := true, link := 2, duplicating := true, active := [1], share := .exceptControl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayVolumeZeroToDeactivated.watch : Watch delayVolumeZeroToDeactivated where read := observe (atOnce Moment.volumesTold)

/-- Without duplication, if the split secondary RLC entity is configured and the data pending is equal to or larger than ul-DataSplitThreshold, the delay-critical or delay-reporting PDCP data volume is indicated to both the MAC entities associated with the primary and the split secondary RLC entity. -/
abbrev delayVolumeToBoth : Rule VolumeTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = true ∧ x.shape = .several ∧ x.much = true ∧ (x.link = x.primary ∨ x.other = some x.link)
  demands x := x.share = .entire
  respected := { delay := true, link := 1, other := some 1, over := some true, share := .entire }
  broken := { delay := true, link := 1, other := some 1, over := some true, share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayVolumeToBoth.watch : Watch delayVolumeToBoth where read := observe (atOnce Moment.volumesTold)

/-- The delay-critical or delay-reporting PDCP data volume is then indicated as 0 to the MAC entity associated with any other RLC entity. -/
abbrev delayVolumeZeroBesideBoth : Rule VolumeTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = true ∧ x.shape = .several ∧ x.much = true ∧ x.link ≠ x.primary ∧ x.other ≠ some x.link
  demands x := x.share = .zero
  respected := { delay := true, link := 2, other := some 1, over := some true, share := .zero }
  broken := { delay := true, link := 2, other := some 1, over := some true, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayVolumeZeroBesideBoth.watch : Watch delayVolumeZeroBesideBoth where read := observe (atOnce Moment.volumesTold)

/-- Otherwise the delay-critical or delay-reporting PDCP data volume is indicated to the MAC entity associated with the primary RLC entity. -/
abbrev delayVolumeToPrimaryAlone : Rule VolumeTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = true ∧ x.shape = .several ∧ x.little = true ∧ x.daps = false ∧ x.link = x.primary
  demands x := x.share = .entire
  respected := { delay := true, link := 0, other := some 1, share := .entire }
  broken := { delay := true, link := 0, other := some 1, share := .zero }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayVolumeToPrimaryAlone.watch : Watch delayVolumeToPrimaryAlone where read := observe (atOnce Moment.volumesTold)

/-- The delay-critical or delay-reporting PDCP data volume is then indicated as 0 to the MAC entity associated with any other RLC entity. -/
abbrev delayVolumeZeroToOthers : Rule VolumeTold where
  sources := [⟨"38.323", "5.15"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.delay = true ∧ x.shape = .several ∧ x.little = true ∧ x.daps = false ∧ x.link ≠ x.primary ∧ x.rlc = true
  demands x := x.share = .zero
  respected := { delay := true, link := 1, other := some 1, share := .zero }
  broken := { delay := true, link := 1, other := some 1, share := .entire }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayVolumeZeroToOthers.watch : Watch delayVolumeZeroToOthers where read := observe (atOnce Moment.volumesTold)

end FiveG.NrPdcp
