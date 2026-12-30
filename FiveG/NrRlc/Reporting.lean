import FiveG.NrRlc.Entity

/-! Status reporting by the receiving side of an AM RLC entity (38.322 5.3.4), what its STATUS PDUs say (6.2.3.10 to 6.2.3.17), and the RLC data volume (5.5). -/
namespace FiveG.NrRlc

/-! ## What triggers a STATUS report -/

/-- Something that can trigger a STATUS report. `vars`: the state variables afterwards. `polled`: the SN of an AMD PDU received with a P field of 1. `discarded`: this PDU is to be discarded as 5.2.3.2.2 says.
`expired`: a timer that expires. `delayed`: the SNs of earlier polls for which triggering was delayed. `triggered`: a STATUS report is triggered now.
From: 38.322 5.3.4 -/
structure ReportCause where
  snBits : Nat := 12
  vars : AmVariables
  polled : Option Nat := none
  discarded : Bool := false
  expired : Option RlcTimer := none
  delayed : List Nat := []
  triggered : Bool
deriving DecidableEq

/-- What the course shows: it says it, or the first transmission opportunity that a STATUS PDU can use has one or not, before anything else can trigger a report. `none`: nothing shows it. -/
def Beat.triggered (b : Beat) (r : List Beat) : Option Bool :=
  match b.notes.findSome? fun | .triggersReport x => some x | _ => none with
  | some x => some x
  | none =>
    if b.before.am.pending then none else
    let quiet (x : Beat) : Bool := match x.act with | .receives p => dcField p == 0 | .expires .reassembly | .expires .rxDiscard => false | _ => true
    let rec first : List Beat → Option Bool
      | [] => none
      | x :: r => if x.newLife || !quiet x then none else match x.act with
        | .opportunity n => if x.before.am.prohibit || n < 3 then first r else some ((underIt r).any Beat.sendsStatus)
        | _ => first r
    first r

def reportCauses (b : Beat) (r : List Beat) : List ReportCause :=
  let c := b.before.config; let e := b.before.am; let bits := c.receiveBits
  if c.kind ≠ .am ∨ b.before.exists_ = false then [] else
  let made (polled : Option Nat) (discarded : Bool) (expired : Option RlcTimer) : List ReportCause :=
    ((b.triggered r).map fun x => ⟨bits, b.after.am.vars, polled, discarded, expired, e.delayed, x⟩).toList
  match b.act with
  | .receives p =>
    if dcField p = 0 ∨ invalidValues c p = true then [] else
    let s := (amdHeader bits p).segment p; let old := amFate bits e.vars e.buffer s == .discarded
    if pollField p = 1 then made (some s.sn) old none else if e.delayed ≠ [] then made none old none else []
  | .expires .reassembly => made none false (some .reassembly)
  | .expires .rxDiscard => made none false (some .rxDiscard)
  | _ => []

/-- `x < RX_Highest_Status or x >= RX_Next + AM_Window_Size`, with RX_Next as modulus base. -/
def ReportCause.due (c : ReportCause) (x : Nat) : Prop :=
  after (2 ^ c.snBits) c.vars.next x < after (2 ^ c.snBits) c.vars.next c.vars.highestStatus ∨ after (2 ^ c.snBits) c.vars.next x ≥ amWindowSize c.snBits
instance (c : ReportCause) (x : Nat) : Decidable (c.due x) := by unfold ReportCause.due; infer_instance

/-- A STATUS report is triggered when an AMD PDU with SN = x and a P field of 1 is received, if this PDU is to be discarded. -/
abbrev pollOfDiscardedReports : Rule ReportCause where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.polled ≠ none ∧ x.discarded = true
  demands x := x.triggered = true
  respected := { vars := ⟨5, 7, 5, 7, 0⟩, polled := some 4, discarded := true, triggered := true }
  broken := { vars := ⟨5, 7, 5, 7, 0⟩, polled := some 4, discarded := true, triggered := false }
  respected_ok := by decide
  broken_ok := by decide
def pollOfDiscardedReports.watch : Watch pollOfDiscardedReports where read := look reportCauses

/-- Or if x < RX_Highest_Status or x >= RX_Next + AM_Window_Size, once the PDU is placed and the variables are up to date. -/
abbrev pollReportsAtOnce : Rule ReportCause where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ p ∈ x.polled, x.discarded = false ∧ x.due p
  demands x := x.triggered = true
  respected := { vars := ⟨5, 7, 5, 7, 0⟩, polled := some 4, delayed := [4], triggered := true }
  broken := { vars := ⟨5, 7, 5, 7, 0⟩, polled := some 4, triggered := false }
  respected_ok := by decide
  broken_ok := by decide
def pollReportsAtOnce.watch : Watch pollReportsAtOnce where read := look reportCauses

/-- Otherwise, triggering is delayed: nothing is triggered now, unless an earlier poll is no longer to be delayed. -/
abbrev pollReportDelayed : Rule ReportCause where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.expired = none ∧ ∃ p ∈ x.polled, x.discarded = false ∧ ¬ x.due p ∧ ∀ d ∈ x.delayed, ¬ x.due d
  demands x := x.triggered = false
  respected := { vars := ⟨5, 7, 5, 7, 0⟩, polled := some 6, triggered := false }
  broken := { vars := ⟨5, 7, 5, 7, 0⟩, polled := some 6, triggered := true }
  respected_ok := by decide
  broken_ok := by decide
def pollReportDelayed.watch : Watch pollReportDelayed where read := look reportCauses

/-- It is delayed until x < RX_Highest_Status or x >= RX_Next + AM_Window_Size: the STATUS report is triggered then. -/
abbrev delayedReportTriggered : Rule ReportCause where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ d ∈ x.delayed, x.due d
  demands x := x.triggered = true
  respected := { vars := ⟨5, 7, 5, 7, 0⟩, polled := some 4, delayed := [4], triggered := true }
  broken := { vars := ⟨7, 7, 7, 7, 0⟩, delayed := [6], triggered := false }
  respected_ok := by decide
  broken_ok := by decide
def delayedReportTriggered.watch : Watch delayedReportTriggered where read := look reportCauses

/-- A STATUS report is triggered when t-Reassembly expires. -/
abbrev reassemblyExpiryReports : Rule ReportCause where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.expired = some .reassembly
  demands x := x.triggered = true
  respected := { vars := ⟨5, 7, 7, 7, 0⟩, expired := some .reassembly, delayed := [6], triggered := true }
  broken := { vars := ⟨5, 7, 7, 7, 0⟩, expired := some .reassembly, triggered := false }
  respected_ok := by decide
  broken_ok := by decide
def reassemblyExpiryReports.watch : Watch reassemblyExpiryReports where read := look reportCauses

/-- A STATUS report is triggered when t-RxDiscard expires. -/
abbrev rxDiscardExpiryReports : Rule ReportCause where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.expired = some .rxDiscard
  demands x := x.triggered = true
  respected := { vars := ⟨7, 7, 7, 7, 7⟩, expired := some .rxDiscard, delayed := [6], triggered := true }
  broken := { vars := ⟨7, 7, 7, 7, 7⟩, expired := some .rxDiscard, triggered := false }
  respected_ok := by decide
  broken_ok := by decide
def rxDiscardExpiryReports.watch : Watch rxDiscardExpiryReports where read := look reportCauses

/-! ## When a STATUS PDU is submitted -/

/-- A transmission opportunity of an AM entity, seen from its receiving side. `size`: in octets. `pending`: a STATUS report has been triggered, and no STATUS PDU was submitted since. `prohibited`: t-StatusProhibit runs.
`waited`: a report was triggered while t-StatusProhibit ran. `statuses`: how many STATUS PDUs the entity submits in this opportunity.
From: 38.322 5.3.4 -/
structure ReportOpportunity where
  size : Nat
  pending : Bool
  prohibited : Bool
  waited : Bool
  statuses : Nat
deriving DecidableEq

def reportOpportunities (b : Beat) (r : List Beat) : List ReportOpportunity := match b.act with
  | .opportunity n => let e := b.before.am
    if b.before.config.kind = .am then [⟨n, e.pending, e.prohibit, e.waited, (underIt r).countP Beat.sendsStatus⟩] else []
  | _ => []

/-- When a STATUS report has been triggered and t-StatusProhibit does not run, a STATUS PDU is constructed and submitted at the first transmission opportunity. The smallest STATUS PDU has three octets. -/
abbrev reportsAtFirstOpportunity : Rule ReportOpportunity where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.pending = true ∧ x.prohibited = false ∧ x.waited = false ∧ 3 ≤ x.size
  demands x := x.statuses = 1
  respected := ⟨40, true, false, false, 1⟩
  broken := ⟨40, true, false, false, 0⟩
  respected_ok := by decide
  broken_ok := by decide
def reportsAtFirstOpportunity.watch : Watch reportsAtFirstOpportunity where read := look reportOpportunities

/-- While t-StatusProhibit runs, no STATUS PDU is submitted. -/
abbrev reportsWaitForProhibit : Rule ReportOpportunity where
  sources := [⟨"38.322", "5.3.4"⟩, ⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.prohibited = true
  demands x := x.statuses = 0
  respected := ⟨40, true, true, true, 0⟩
  broken := ⟨40, true, true, true, 1⟩
  respected_ok := by decide
  broken_ok := by decide
def reportsWaitForProhibit.watch : Watch reportsWaitForProhibit where read := look reportOpportunities

/-- At the first transmission opportunity after t-StatusProhibit expires, a single STATUS PDU is constructed and submitted, even if several reports were triggered while it ran. -/
abbrev reportsOnceAfterProhibit : Rule ReportOpportunity where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.pending = true ∧ x.prohibited = false ∧ x.waited = true ∧ 3 ≤ x.size
  demands x := x.statuses = 1
  respected := ⟨40, true, false, true, 1⟩
  broken := ⟨40, true, false, true, 2⟩
  respected_ok := by decide
  broken_ok := by decide
def reportsOnceAfterProhibit.watch : Watch reportsOnceAfterProhibit where read := look reportOpportunities

/-! ## What a STATUS PDU says -/

/-- A continuous sequence of bytes of an RLC SDU that have not been received: from `first` to `last`, or to the end of the SDU when `last` is `toLastByte`.
From: 38.322 5.3.4, 38.322 6.2.3.15 -/
structure MissingBytes where
  sn : Nat
  first : Nat
  last : Nat
deriving DecidableEq

/-- No byte segment of the SDU has been received. -/
def MissingBytes.isWhole (p : MissingBytes) : Bool := p.first == 0 && p.last == toLastByte

/-- Consecutive numbers of a list in increasing order, joined: the first and the last of each sequence. -/
def sequences (l : List Nat) : List (Nat × Nat) := l.foldr (fun i acc => match acc with
  | (a, b) :: r => if i + 1 = a then (i, b) :: r else (i, i) :: (a, b) :: r
  | [] => [(i, i)]) []

/-- What is missing of one SDU, of which these are the segments received, in increasing byte order. While its last segment is not there, what comes after the last byte received is missing too. -/
def missingOf (own : List ReceivedSegment) (sn : Nat) : List MissingBytes :=
  let stop := endIn own
  ((sequences ((List.range stop).filter fun i => (octetIn own i).isNone)).map fun (a, b) => ⟨sn, a, b⟩) ++ if (sizeIn own).isNone then [⟨sn, stop, toLastByte⟩] else []

/-- The segments of a reception buffer, sorted by SN. -/
def bySn (l : List ReceivedSegment) : Std.TreeMap Nat (List ReceivedSegment) := l.foldr (fun s t => t.insert s.sn (s :: (t[s.sn]?).getD [])) ∅

/-- A STATUS PDU submitted by an AM entity. `room`: the octets that the transmission opportunity has for it. `length`: its own. `next`, `highestStatus`: RX_Next and RX_Highest_Status when it is constructed.
`buffer`: what was received of the SDUs of the window. `ack`, `nacks`: what the PDU says. `prohibitStarted`: whether t-StatusProhibit is then started, when the course says it.
From: 38.322 5.3.4, 38.322 6.2.2.5 -/
structure ConstructedStatus where
  snBits : Nat := 12
  room : Nat := 40
  length : Nat
  next : Nat
  highestStatus : Nat
  buffer : List ReceivedSegment
  ack : Nat
  nacks : List NackSet
  prohibitStarted : Option Bool := some true
deriving DecidableEq

def Beat.constructedStatus (b : Beat) : Option ConstructedStatus := match b.act with
  | .submits p =>
    let c := b.before.config; let e := b.before.am
    if b.sendsStatus then (readStatus c.receiveBits p).map fun s =>
      ⟨c.receiveBits, b.before.room.getD p.length, p.length, e.vars.next, e.vars.highestStatus, e.buffer, s.ack, s.nacks, (b.timer .statusProhibit false).map (·.started)⟩
    else none
  | _ => none

namespace ConstructedStatus

def modulus (x : ConstructedStatus) : Nat := 2 ^ x.snBits
/-- How far an SN is after RX_Next, the modulus base. -/
def rank (x : ConstructedStatus) (sn : Nat) : Nat := after x.modulus x.next sn
def received (x : ConstructedStatus) (sn : Nat) : Bool := allReceived x.buffer sn

/-- All that is missing of the SDUs with RX_Next <= SN < RX_Highest_Status not completely received yet, in increasing SN order, then in increasing byte order. -/
def missing (x : ConstructedStatus) : List MissingBytes :=
  let own := bySn x.buffer
  (List.range (x.rank x.highestStatus)).flatMap fun k => let sn := (x.next + k) % x.modulus; let l := (own[sn]?).getD []; if allIn l then [] else missingOf l sn

/-- A set of the STATUS PDU names this SDU, and reports just these bytes of it. -/
def reports (x : ConstructedStatus) (p : MissingBytes) : Bool := x.nacks.any fun n => n.names x.modulus p.sn && n.portion x.modulus p.sn == (p.first, p.last)

/-- A set of the STATUS PDU is about this SDU. -/
def names (x : ConstructedStatus) (sn : Nat) : Bool := x.nacks.any (·.names x.modulus sn)

/-- The octets that one more set takes: a NACK_SN with its extension bits, and SOstart and SOend when only a part of the SDU is missing. -/
def setLength (x : ConstructedStatus) (p : MissingBytes) : Nat := (if x.snBits = 12 then 2 else 3) + if p.isWhole then 0 else 4

/-- The last SN that a set names. -/
def lastNamed (x : ConstructedStatus) (n : NackSet) : Nat := (n.sn + n.range.getD 1 - 1) % x.modulus

/-- The octets that the PDU grows by when it also reports `p`, the first thing missing that it does not report. When `p` is an RLC SDU of which nothing was received, just after one of which nothing was received either,
the last set covers both with its NACK range (5.3.4 for a continuous sequence of such SDUs): nothing more if it has one, one octet if not. A NACK range counts up to 255 SDUs. -/
def growth (x : ConstructedStatus) (p : MissingBytes) : Nat := match x.nacks.getLast? with
  | some n => if p.isWhole ∧ x.rank (x.lastNamed n) + 1 = x.rank p.sn ∧ n.range.getD 1 < 255 ∧ x.buffer.any (·.sn == x.lastNamed n) = false ∧ (n.portion x.modulus (x.lastNamed n)).2 = toLastByte
      then (if n.range = none then 1 else 0) else x.setLength p
  | none => x.setLength p

/-- The second set is about later bytes than the first: of an SDU with a higher SN, or further in the same SDU. -/
def ordered (x : ConstructedStatus) (n k : NackSet) : Bool :=
  decide (x.rank (x.lastNamed n) < x.rank k.sn) || (x.lastNamed n == k.sn && decide ((n.portion x.modulus k.sn).2 < (k.portion x.modulus k.sn).1))

/-- Sequences of consecutive SDUs below ACK_SN of which no byte was received: the first rank after RX_Next, and the last. -/
def unreceivedRuns (x : ConstructedStatus) : List (Nat × Nat) := sequences ((x.missing.filter fun p => p.isWhole && decide (x.rank p.sn < x.rank x.ack)).map fun p => x.rank p.sn)

end ConstructedStatus

/-- Each RLC SDU below ACK_SN of which no byte segment has been received is reported with its SN as NACK_SN, or in the NACK range of a set. -/
abbrev reportsUnreceived : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ p ∈ x.missing, p.isWhole = true ∧ x.rank p.sn < x.rank x.ack
  demands x := ∀ p ∈ x.missing, p.isWhole = true ∧ x.rank p.sn < x.rank x.ack → x.reports p = true
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsUnreceived.watch : Watch reportsUnreceived where read := look (one Beat.constructedStatus)

/-- Each continuous sequence of missing bytes of a partly received RLC SDU is reported by a set of NACK_SN, SOstart and SOend, or by the end of a sequence of SDUs that has them. The STATUS PDU may stop before it, when one more set does not fit. -/
abbrev reportsPartlyReceived : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ p ∈ x.missing, p.isWhole = false ∧ x.rank p.sn < x.rank x.ack
  demands x := ∀ p ∈ x.missing, p.isWhole = false ∧ x.rank p.sn < x.rank x.ack → x.reports p = true ∨ x.length + x.setLength p > x.room
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 65535) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsPartlyReceived.watch : Watch reportsPartlyReceived where read := look (one Beat.constructedStatus)

/-- A continuous sequence of two RLC SDUs or more, of which no byte was received, is reported by one set of NACK_SN and NACK range that covers it. A NACK range counts up to 255 SDUs: a longer sequence takes several such sets, and only its last SDU can be left alone in a set without range. -/
abbrev reportsRunsByRange : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ s ∈ x.unreceivedRuns, s.1 < s.2
  demands x := ∀ s ∈ x.unreceivedRuns, s.1 < s.2 →
    if 255 ≤ s.2 - s.1 then ∀ n ∈ x.nacks, n.range = none → ¬ (s.1 ≤ x.rank n.sn ∧ x.rank n.sn < s.2) else ∃ n ∈ x.nacks, n.range ≠ none ∧ n.names x.modulus ((x.next + s.1) % x.modulus) = true ∧ n.names x.modulus ((x.next + s.2) % x.modulus) = true
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6 }, { sn := 7 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsRunsByRange.watch : Watch reportsRunsByRange where read := look (one Beat.constructedStatus)

/-- The sets are in increasing SN order of RLC SDUs, and in increasing byte order within an SDU. -/
abbrev reportsInOrder : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := 2 ≤ x.nacks.length
  demands x := ∀ s ∈ x.nacks.zip x.nacks.tail, x.ordered s.1 s.2 = true
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 6, range := some 2 }, { sn := 4, so := some (2, 3) }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsInOrder.watch : Watch reportsInOrder where read := look (one Beat.constructedStatus)

/-- The STATUS PDU starts with what is missing from RX_Next on, and skips nothing: once something missing is not reported, nothing after it is. -/
abbrev reportsFromNext : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩, ⟨"38.322", "4.2.1.3.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.missing ≠ []
  demands x := ∀ p ∈ x.missing.dropWhile x.reports, x.reports p = false
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsFromNext.watch : Watch reportsFromNext where read := look (one Beat.constructedStatus)

/-- It goes up to the point where it still fits in the total size of RLC PDUs indicated by the lower layer: if something missing is not reported, the first such part does not fit, in one more set or, for one more RLC SDU of a sequence, in the NACK range of the last one. -/
abbrev reportsAllThatFits : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩, ⟨"38.322", "4.2.1.3.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ p ∈ x.missing, x.reports p = false
  demands x := ∀ p ∈ (x.missing.filter fun p => !x.reports p).head?, x.length + x.growth p > x.room
  respected := { room := 10, length := 9, next := 4, highestStatus := 7, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩], ack := 6, nacks := [{ sn := 4, so := some (2, 3) }] }
  broken := { room := 40, length := 9, next := 4, highestStatus := 7, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩], ack := 6, nacks := [{ sn := 4, so := some (2, 3) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsAllThatFits.watch : Watch reportsAllThatFits where read := look (one Beat.constructedStatus)

/-- ACK_SN is the SN of the next RLC SDU not received which the STATUS PDU does not indicate as missing. Those discarded at the expiry of t-RxDiscard are below RX_Next: they are not considered. -/
abbrev ackIsNextNotReceived : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩, ⟨"38.322", "6.2.3.10"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.ack = firstNot x.modulus (fun sn => x.received sn || x.names sn) (x.rank x.highestStatus + x.buffer.length) x.next
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 10, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ackIsNextNotReceived.watch : Watch ackIsNextNotReceived where read := look (one Beat.constructedStatus)

/-- RX_Highest_Status is the highest possible value of ACK_SN. -/
abbrev ackAtMostHighestStatus : Rule ConstructedStatus where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.rank x.ack ≤ x.rank x.highestStatus
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 13, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ackAtMostHighestStatus.watch : Watch ackAtMostHighestStatus where read := look (one Beat.constructedStatus)

/-- A NACK_SN is the SN of an RLC SDU of which something was detected as lost: RX_Next <= SN < RX_Highest_Status, and not all its bytes have been received. So is each SN of its NACK range: retransmission is requested for lost PDUs only. -/
abbrev nackIsLost : Rule ConstructedStatus where
  sources := [⟨"38.322", "6.2.3.12"⟩, ⟨"38.322", "4.2.1.3.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.nacks ≠ []
  demands x := ∀ n ∈ x.nacks, ∀ i ∈ List.range (n.range.getD 1), x.rank ((n.sn + i) % x.modulus) < x.rank x.highestStatus ∧ x.received ((n.sn + i) % x.modulus) = false
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 5 }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nackIsLost.watch : Watch nackIsLost where read := look (one Beat.constructedStatus)

/-- SOstart is the position in the SDU of NACK_SN, from 0, of the first byte of a portion that was lost. -/
abbrev soStartIsFirstLost : Rule ConstructedStatus where
  sources := [⟨"38.322", "6.2.3.14"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ n ∈ x.nacks, n.so ≠ none
  demands x := ∀ n ∈ x.nacks, ∀ s ∈ n.so, ∃ p ∈ x.missing, p.sn = n.sn ∧ p.first = s.1
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (3, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def soStartIsFirstLost.watch : Watch soStartIsFirstLost where read := look (one Beat.constructedStatus)

/-- SOend is the position of the last byte of the lost portion, or 1111111111111111 when it goes to the last byte of the SDU: without a NACK range, of the portion of the SDU of NACK_SN that starts at SOstart; with one, of the SDU with SN = NACK_SN + NACK range - 1. -/
abbrev soEndIsLastLost : Rule ConstructedStatus where
  sources := [⟨"38.322", "6.2.3.15"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ n ∈ x.nacks, n.so ≠ none
  demands x := ∀ n ∈ x.nacks, ∀ s ∈ n.so, ∃ p ∈ x.missing, p.last = s.2 ∧ (n.range = none → p.sn = n.sn ∧ p.first = s.1) ∧ (n.range ≠ none → p.sn = x.lastNamed n ∧ (p.sn = n.sn ∨ p.first = 0))
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 4) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def soEndIsLastLost.watch : Watch soEndIsLastLost where read := look (one Beat.constructedStatus)

/-- A NACK range is the number of consecutively lost RLC SDUs from NACK_SN on, this one included. -/
abbrev rangeCountsLost : Rule ConstructedStatus where
  sources := [⟨"38.322", "6.2.3.17"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ n ∈ x.nacks, n.range ≠ none
  demands x := ∀ n ∈ x.nacks, ∀ k ∈ n.range, 0 < k ∧ ∀ i ∈ List.range k, x.received ((n.sn + i) % x.modulus) = false
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 3 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangeCountsLost.watch : Watch rangeCountsLost where read := look (one Beat.constructedStatus)

/-- The STATUS PDU tells the peer what was received: all RLC SDUs from RX_Next up to but not including ACK_SN that no set names were completely received. -/
abbrev acknowledgedIsReceived : Rule ConstructedStatus where
  sources := [⟨"38.322", "6.1.3"⟩, ⟨"38.322", "6.2.3.10"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.ack ≠ x.next
  demands x := ∀ i ∈ List.range (x.rank x.ack), x.names ((x.next + i) % x.modulus) = false → x.received ((x.next + i) % x.modulus) = true
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgedIsReceived.watch : Watch acknowledgedIsReceived where read := look (one Beat.constructedStatus)

/-- The entity detects the loss of AMD PDUs at lower layers and requests retransmissions to its peer: when something is missing and there is room for a set, the STATUS PDU names the first SDU concerned. -/
abbrev requestsRetransmission : Rule ConstructedStatus where
  sources := [⟨"38.322", "4.2.1.3.3"⟩, ⟨"38.322", "6.1.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := ∃ p ∈ x.missing.head?, 3 + x.setLength p ≤ x.room
  demands x := ∀ p ∈ x.missing.head?, x.names p.sn = true
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 4, nacks := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsRetransmission.watch : Watch requestsRetransmission where read := look (one Beat.constructedStatus)

/-- When a STATUS PDU has been submitted, t-StatusProhibit is started. -/
abbrev startsStatusProhibit : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.prohibitStarted ≠ none
  demands x := x.prohibitStarted = some true
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }], prohibitStarted := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsStatusProhibit.watch : Watch startsStatusProhibit where read := look (one Beat.constructedStatus)

/-! ## RLC data volume (5.5) -/

/-- An RLC SDU of an entity, when its data volume is calculated. `fresh`: octets of it have not been submitted yet, included or not in an RLC data PDU pending for initial transmission. `again`: an RLC data PDU with octets of it is pending for retransmission.
`critical`: it is delay-critical. `thresholds`: the DSR-ReportingThresholds, from 1, with which its DSR data indications are associated.
From: 38.322 5.5 -/
structure CountedSdu where
  id : Nat
  fresh : Bool
  again : Bool
  critical : Bool := false
  thresholds : List Nat := []
deriving DecidableEq

/-- What a UE considers as RLC data volume of an entity, for one purpose. `sdus`: the SDUs of the entity. `reportDue`: a STATUS PDU has been triggered and t-StatusProhibit does not run.
`fresh`, `again`: the SDUs of which it counts octets not submitted yet, and those of which it counts PDUs pending for retransmission. `status`: the size of the STATUS PDU that it counts, 0 for none. `evaluated`: the thresholds for which it has already calculated a volume in the same evaluation.
From: 38.322 5.5 -/
structure DataVolume where
  purpose : VolumePurpose
  sdus : List CountedSdu
  reportDue : Bool
  fresh : List Nat
  again : List Nat
  status : Nat
  evaluated : List Nat := []
deriving DecidableEq

/-- An evaluation ends with a count for another purpose, or when a threshold comes again: this one belongs to the next evaluation. -/
def volumesIn (sdus : List CountedSdu) (due : Bool) : List Nat → List Act → List DataVolume
  | _, [] => []
  | done, .counts p fresh again status :: r =>
    let done := match p with | .delayStatusThreshold i => if done.contains i then [] else done | _ => []
    ⟨p, sdus, due, fresh, again, status, done⟩ :: volumesIn sdus due (match p with | .delayStatusThreshold i => i :: done | _ => []) r
  | done, _ :: r => volumesIn sdus due done r

/-- SDUs of which the transmission and retransmission are stopped (5.2.3.1.1) are left out: 5.5 does not speak of them. -/
def Beat.dataVolumes (b : Beat) : List DataVolume :=
  if !b.notes.any (fun | .counts .. => true | _ => false) then [] else
  let c := b.before.config; let e := b.after
  volumesIn ((e.tx.sdus.toList.filter fun o => !o.stopped c && !o.acked).map fun o => ⟨o.id, o.unsent, !o.again.isEmpty, o.critical, o.thresholds⟩) (e.am.pending && !e.am.prohibit) [] b.notes

/-- Only when it is known what the entity has to send. -/
def Beat.knownVolumes (b : Beat) : List DataVolume := if b.after.blind then [] else b.dataVolumes

/-- The two lists have the same members. -/
def sameMembers (l k : List Nat) : Bool := l.all k.contains && k.all l.contains

/-- An SDU is considered for the lowest of the thresholds with which its indications are associated: for i when it has one for i, and none for k < i. -/
def CountedSdu.countsAt (s : CountedSdu) (i : Nat) : Bool := s.thresholds.contains i && s.thresholds.all fun k => !decide (k < i)

/-- For MAC buffer status reporting, the RLC data volume is: the RLC SDUs and segments not yet included in an RLC data PDU and the RLC data PDUs pending for initial transmission; and the RLC data PDUs pending for retransmission. -/
abbrev volumeForBufferStatus : Rule DataVolume where
  sources := [⟨"38.322", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.purpose = .bufferStatus
  demands x := sameMembers x.fresh ((x.sdus.filter fun s => s.fresh).map (·.id)) = true ∧ sameMembers x.again ((x.sdus.filter fun s => s.again).map (·.id)) = true
  respected := { purpose := .bufferStatus, sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2, 3], again := [1], status := 3 }
  broken := { purpose := .bufferStatus, sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2, 3], again := [], status := 3 }
  respected_ok := by decide
  broken_ok := by decide
def volumeForBufferStatus.watch : Watch volumeForBufferStatus where read := look fun b _ => b.knownVolumes

/-- For MAC single entry delay status reporting, the delay-critical RLC data volume is the same with delay-critical RLC SDUs only, except that all RLC data PDUs pending for retransmission count. -/
abbrev volumeForDelayStatus : Rule DataVolume where
  sources := [⟨"38.322", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.purpose = .delayStatus
  demands x := sameMembers x.fresh ((x.sdus.filter fun s => s.fresh && s.critical).map (·.id)) = true ∧ sameMembers x.again ((x.sdus.filter fun s => s.again).map (·.id)) = true
  respected := { purpose := .delayStatus, sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2], again := [1], status := 3 }
  broken := { purpose := .delayStatus, sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2, 3], again := [1], status := 3 }
  respected_ok := by decide
  broken_ok := by decide
def volumeForDelayStatus.watch : Watch volumeForDelayStatus where read := look fun b _ => b.knownVolumes

/-- For MAC multiple entry delay status reporting, the volume associated with the i:th DSR-ReportingThreshold is that of the RLC SDUs with a DSR data indication associated with it and not already considered for a k:th one with k < i; and, if i = 1, the RLC data PDUs pending for retransmission. -/
abbrev volumeForThreshold : Rule DataVolume where
  sources := [⟨"38.322", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ∃ i ∈ List.range (x.purpose.code + 1), 0 < i ∧ x.purpose = .delayStatusThreshold i
  demands x := ∀ i ∈ List.range (x.purpose.code + 1), x.purpose = .delayStatusThreshold i → sameMembers x.fresh ((x.sdus.filter fun s => s.fresh && s.countsAt i).map (·.id)) = true ∧ sameMembers x.again (if i = 1 then (x.sdus.filter fun s => s.again).map (·.id) else []) = true
  respected := { purpose := (.delayStatusThreshold 1), sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2], again := [1], status := 3 }
  broken := { purpose := (.delayStatusThreshold 2), sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [3], again := [1], status := 0, evaluated := [1] }
  respected_ok := by decide
  broken_ok := by decide
def volumeForThreshold.watch : Watch volumeForThreshold where read := look fun b _ => b.knownVolumes

/-- The volumes are evaluated in ascending order of DSR-ReportingThreshold. -/
abbrev thresholdsAscending : Rule DataVolume where
  sources := [⟨"38.322", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.evaluated ≠ [] ∧ ∃ i ∈ List.range (x.purpose.code + 1), 0 < i ∧ x.purpose = .delayStatusThreshold i
  demands x := ∀ k ∈ x.evaluated, k + 1 < x.purpose.code
  respected := { purpose := (.delayStatusThreshold 2), sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [3], again := [], status := 0, evaluated := [1] }
  broken := { purpose := (.delayStatusThreshold 1), sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2], again := [1], status := 3, evaluated := [2] }
  respected_ok := by decide
  broken_ok := by decide
def thresholdsAscending.watch : Watch thresholdsAscending where read := look fun b _ => b.dataVolumes

/-- If a STATUS PDU has been triggered and t-StatusProhibit does not run, the estimated size of the STATUS PDU of the next transmission opportunity is part of the volume: for buffer status, for single entry delay status, and for the first DSR-ReportingThreshold. -/
abbrev volumeCountsStatus : Rule DataVolume where
  sources := [⟨"38.322", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reportDue = true ∧ (x.purpose = .bufferStatus ∨ x.purpose = .delayStatus ∨ x.purpose = .delayStatusThreshold 1)
  demands x := 0 < x.status
  respected := { purpose := .bufferStatus, sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2, 3], again := [1], status := 3 }
  broken := { purpose := .bufferStatus, sdus := [⟨1, false, true, false, []⟩, ⟨2, true, false, true, [1]⟩, ⟨3, true, false, false, [2]⟩, ⟨4, false, false, true, []⟩], reportDue := true, fresh := [2, 3], again := [1], status := 0 }
  respected_ok := by decide
  broken_ok := by decide
def volumeCountsStatus.watch : Watch volumeCountsStatus where read := look fun b _ => b.dataVolumes

/-- Otherwise no STATUS PDU counts: when none was triggered, while t-StatusProhibit runs, or for another DSR-ReportingThreshold than the first. -/
abbrev volumeCountsStatusOnlyThen : Rule DataVolume where
  sources := [⟨"38.322", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reportDue = false ∨ (x.purpose ≠ .bufferStatus ∧ x.purpose ≠ .delayStatus ∧ x.purpose ≠ .delayStatusThreshold 1)
  demands x := x.status = 0
  respected := { purpose := .bufferStatus, sdus := [⟨1, false, true, false, []⟩], reportDue := false, fresh := [], again := [1], status := 0 }
  broken := { purpose := .bufferStatus, sdus := [⟨1, false, true, false, []⟩], reportDue := false, fresh := [], again := [1], status := 3 }
  respected_ok := by decide
  broken_ok := by decide
def volumeCountsStatusOnlyThen.watch : Watch volumeCountsStatusOnlyThen where read := look fun b _ => b.dataVolumes

end FiveG.NrRlc
