import FiveG.NrRlc.Formats

/-! Establishment, re-establishment and release of an RLC entity (38.322 5.1), and what is common to all entities: architecture (4.2.1), functions (4.4), variables, constants and timers (7). -/
namespace FiveG.NrRlc

/-! ## Establishment, re-establishment, release -/

/-- What makes a UE establish, re-establish or release an entity.
From: 38.322 5.1 -/
inductive HandlingCause where
  | establishmentAsked
  | firstSidelinkPdu
  | reestablishmentAsked
  | releaseAsked
deriving DecidableEq

/-- What the UE does then. `exists_`: whether the entity exists afterwards. `kept`: how many SDUs, SDU segments and PDUs of before it still has. `timers`: whether each timer runs afterwards.
`values`: the values given to the state variables and counters. Each watch gives a situation only when the course says what its rule is about.
From: 38.322 5.1 -/
structure HandledEntity where
  config : EntityConfig
  cause : HandlingCause
  exists_ : Bool := true
  kept : Nat := 0
  timers : List (RlcTimer × Bool) := []
  values : List (Quantity × Nat) := []
deriving DecidableEq

/-- The initial value of a variable, from 38.322 7.1. `firstSn`: the SN of the first UMD PDU received that has one. `none`: the text gives no value, or leaves it free, or it is not known yet. -/
def initialValue (c : EntityConfig) (firstSn : Option Nat) : Quantity → Option Nat
  | .rxNextStatusTrigger | .rxTimerTrigger | .rxNextDiscardTrigger => none
  | .rxNextReassembly => if c.cast ≠ .usual then firstSn else if c.channel = .mcch ∨ c.channel = .mtch then none else some 0
  | .rxNextHighest => if c.kind = .umReceiving ∧ (c.cast ≠ .usual ∨ c.channel = .mcch ∨ c.channel = .mtch) then firstSn else some 0
  | _ => some 0

def Beat.handlingCause (b : Beat) : Option HandlingCause := match b.act with
  | .establishmentAsked => some .establishmentAsked
  | .reestablishmentAsked => some .reestablishmentAsked
  | .releaseAsked => some .releaseAsked
  | .receives p => if b.before.config.kind = .umReceiving ∧ b.before.config.cast ≠ .usual ∧ b.before.exists_ = false ∧ invalidValues b.before.config p = false then some .firstSidelinkPdu else none
  | _ => none

/-- How many PDUs, submitted later, carry an SDU given before the entity was handled and not given again since. -/
def revived (b : Beat) (r : List Beat) : Nat := let old := b.before.tx.sdus.toList; if old.isEmpty then 0 else ((sameLife r).filterMap Beat.submittedData).countP fun x =>
  x.carried == none && !x.dataField.isEmpty && old.any fun o => (o.sdu.drop (x.header.so.getD 0)).take x.dataField.length == x.dataField

/-- After a release, the entity still submits or delivers something, although it was not established again. A receiving entity of NR sidelink groupcast or broadcast is left out: the next PDU may establish another. -/
def livesOn (b : Beat) (r : List Beat) : Bool := b.act == .releaseAsked && b.before.config.cast == .usual && (inLife (fun x _ => if x.pdu?.isSome || !x.delivered.isEmpty then some () else none) r).isSome

def handled (b : Beat) (r : List Beat) : Option HandledEntity := b.handlingCause.map fun k =>
  { config := b.before.config, cause := k, exists_ := b.notes.contains (.exists_ true) || livesOn b r,
    kept := (b.notes.findSome? fun | .keepsInAll n => some n | _ => none).getD (revived b r),
    timers := RlcTimer.all.filterMap fun t => (b.timer t false).map fun s => (t, s.started),
    values := b.notes.filterMap fun | .initially q n => some (q, n) | .has q n => if k = .firstSidelinkPdu then none else some (q, n) | _ => none }

/-- The situations where the course shows whether the entity exists. -/
def handledExistence (b : Beat) (r : List Beat) : List HandledEntity := if (b.notes.any fun | .exists_ _ => true | _ => false) || livesOn b r then (handled b r).toList else []
/-- The situations where the course shows whether something was kept. -/
def handledContents (b : Beat) (r : List Beat) : List HandledEntity := if b.handlingCause.isNone then [] else if (b.notes.any fun | .keepsInAll _ => true | _ => false) || revived b r != 0 then (handled b r).toList else []
def handledTimers (b : Beat) (r : List Beat) : List HandledEntity := (handled b r).toList.filter (!·.timers.isEmpty)
def handledValues (b : Beat) (r : List Beat) : List HandledEntity := (handled b r).toList.filter (!·.values.isEmpty)

/-- When upper layers request it, the UE establishes the entity. -/
abbrev establishedOnRequest : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .establishmentAsked
  demands x := x.exists_ = true
  respected := { config := { kind := .am, channel := .dtch }, cause := .establishmentAsked, values := [(.txNext, 0), (.rxNextHighest, 0)] }
  broken := { config := { kind := .am, channel := .dtch }, cause := .establishmentAsked, exists_ := false }
  respected_ok := by decide
  broken_ok := by decide
def establishedOnRequest.watch : Watch establishedOnRequest where read := look handledExistence

/-- And it sets the state variables to their initial values. -/
abbrev initialOnRequest : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.1"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .establishmentAsked
  demands x := ∀ v ∈ x.values, ∀ i ∈ initialValue x.config none v.1, v.2 = i
  respected := { config := { kind := .am, channel := .dtch }, cause := .establishmentAsked, values := [(.txNext, 0), (.rxNextHighest, 0)] }
  broken := { config := { kind := .am, channel := .dtch }, cause := .establishmentAsked, values := [(.txNext, 1), (.rxNextHighest, 0)] }
  respected_ok := by decide
  broken_ok := by decide
def initialOnRequest.watch : Watch initialOnRequest where read := look handledValues

/-- For NR sidelink groupcast and broadcast or SL-SRB4, the first UMD PDU of a pair of Source and Destination Layer 2 IDs for an LCID, when no receiving entity corresponds to it yet, makes the UE establish one. -/
abbrev establishedOnSidelinkPdu : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .firstSidelinkPdu
  demands x := x.exists_ = true
  respected := { config := { kind := .umReceiving, channel := .stch, cast := .slSrb4, receiveBits := 6 }, cause := .firstSidelinkPdu }
  broken := { config := { kind := .umReceiving, channel := .stch, cast := .slSrb4, receiveBits := 6 }, cause := .firstSidelinkPdu, exists_ := false }
  respected_ok := by decide
  broken_ok := by decide
def establishedOnSidelinkPdu.watch : Watch establishedOnSidelinkPdu where read := look handledExistence

/-- At a re-establishment, the UE discards all RLC SDUs, RLC SDU segments and RLC PDUs. -/
abbrev reestablishmentDiscards : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .reestablishmentAsked
  demands x := x.kept = 0
  respected := { config := { kind := .am, channel := .dtch }, cause := .reestablishmentAsked, timers := [(.reassembly, false), (.statusProhibit, false)], values := [(.txNext, 0), (.rxNext, 0)] }
  broken := { config := { kind := .am, channel := .dtch }, cause := .reestablishmentAsked, kept := 1 }
  respected_ok := by decide
  broken_ok := by decide
def reestablishmentDiscards.watch : Watch reestablishmentDiscards where read := look handledContents

/-- It stops and resets all timers. -/
abbrev reestablishmentStopsTimers : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .reestablishmentAsked
  demands x := ∀ t ∈ x.timers, t.2 = false
  respected := { config := { kind := .am, channel := .dtch }, cause := .reestablishmentAsked, timers := [(.reassembly, false), (.statusProhibit, false)], values := [(.txNext, 0), (.rxNext, 0)] }
  broken := { config := { kind := .am, channel := .dtch }, cause := .reestablishmentAsked, timers := [(.reassembly, false), (.statusProhibit, true)] }
  respected_ok := by decide
  broken_ok := by decide
def reestablishmentStopsTimers.watch : Watch reestablishmentStopsTimers where read := look handledTimers

/-- It resets all state variables to their initial values. -/
abbrev reestablishmentResets : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.2"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .reestablishmentAsked
  demands x := ∀ v ∈ x.values, ∀ i ∈ initialValue x.config none v.1, v.2 = i
  respected := { config := { kind := .am, channel := .dtch }, cause := .reestablishmentAsked, timers := [(.reassembly, false), (.statusProhibit, false)], values := [(.txNext, 0), (.rxNext, 0)] }
  broken := { config := { kind := .am, channel := .dtch }, cause := .reestablishmentAsked, values := [(.txNext, 0), (.rxNext, 3)] }
  respected_ok := by decide
  broken_ok := by decide
def reestablishmentResets.watch : Watch reestablishmentResets where read := look handledValues

/-- At a release, the UE discards all RLC SDUs, RLC SDU segments and RLC PDUs. -/
abbrev releaseDiscards : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .releaseAsked
  demands x := x.kept = 0
  respected := { config := { kind := .am, channel := .dtch }, cause := .releaseAsked, exists_ := false }
  broken := { config := { kind := .am, channel := .dtch }, cause := .releaseAsked, exists_ := false, kept := 2 }
  respected_ok := by decide
  broken_ok := by decide
def releaseDiscards.watch : Watch releaseDiscards where read := look handledContents

/-- And it releases the entity. -/
abbrev releasedOnRequest : Rule HandledEntity where
  sources := [⟨"38.322", "5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .releaseAsked
  demands x := x.exists_ = false
  respected := { config := { kind := .am, channel := .dtch }, cause := .releaseAsked, exists_ := false }
  broken := { config := { kind := .am, channel := .dtch }, cause := .releaseAsked }
  respected_ok := by decide
  broken_ok := by decide
def releasedOnRequest.watch : Watch releasedOnRequest where read := look handledExistence

/-! ### Variables that start from the first SN received -/

/-- The first UMD PDU with an SN that a receiving UM entity receives, for an entity whose variables start from it, and the initial values that the entity then gives. `none`: the course does not say it.
From: 38.322 7.1 -/
structure FirstSnReceived where
  config : EntityConfig
  sn : Nat
  nextReassembly : Option Nat
  nextHighest : Option Nat
deriving DecidableEq

def Beat.initial (b : Beat) (q : Quantity) : Option Nat := b.notes.findSome? fun | .initially p n => if p = q then some n else none | _ => none

def Beat.firstSnReceived (b : Beat) : Option FirstSnReceived := match b.act with
  | .receives p =>
    let c := b.before.config
    if c.kind = .umReceiving ∧ b.before.um.fresh = true ∧ invalidValues c p = false ∧ ((b.initial .rxNextReassembly).isSome ∨ (b.initial .rxNextHighest).isSome) then
      (umdHeader c.receiveBits p).sn.map fun x => ⟨c, x, b.initial .rxNextReassembly, b.initial .rxNextHighest⟩
    else none
  | _ => none

/-- For groupcast and broadcast of NR sidelink communication and for SL-SRB4, RX_Next_Reassembly and RX_Next_Highest start with the SN of the first UMD PDU received that has one. -/
abbrev sidelinkInitial : Rule FirstSnReceived where
  sources := [⟨"38.322", "5.1.1"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["UE", "receiving UM RLC entity"]
  applies x := x.config.cast = .sidelinkGroupcastOrBroadcast ∨ x.config.cast = .slSrb4
  demands x := (∀ n ∈ x.nextReassembly, n = x.sn) ∧ (∀ n ∈ x.nextHighest, n = x.sn)
  respected := ⟨{ kind := .umReceiving, channel := .stch, cast := .slSrb4, receiveBits := 6 }, 9, some 9, some 9⟩
  broken := ⟨{ kind := .umReceiving, channel := .stch, cast := .slSrb4, receiveBits := 6 }, 9, some 0, some 0⟩
  respected_ok := by decide
  broken_ok := by decide
def sidelinkInitial.watch : Watch sidelinkInitial where read := look (one Beat.firstSnReceived)

/-- For MCCH and MTCH, RX_Next_Highest starts with the SN of the first UMD PDU received that has one. -/
abbrev broadcastInitialHighest : Rule FirstSnReceived where
  sources := [⟨"38.322", "7.1"⟩, ⟨"38.322", "5.1.1"⟩, ⟨"38.322", "5.1.2"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.config.cast = .usual ∧ (x.config.channel = .mcch ∨ x.config.channel = .mtch) ∧ x.nextHighest ≠ none
  demands x := x.nextHighest = some x.sn
  respected := ⟨{ kind := .umReceiving, channel := .mtch, receiveBits := 6 }, 9, some 7, some 9⟩
  broken := ⟨{ kind := .umReceiving, channel := .mtch, receiveBits := 6 }, 9, some 0, some 0⟩
  respected_ok := by decide
  broken_ok := by decide
def broadcastInitialHighest.watch : Watch broadcastInitialHighest where read := look (one Beat.firstSnReceived)

/-- For MCCH and MTCH, the UE chooses the initial RX_Next_Reassembly, before RX_Next_Highest: with the lower edge of the reassembly window as modulus base, it is less. -/
abbrev broadcastInitialReassembly : Rule FirstSnReceived where
  sources := [⟨"38.322", "7.1"⟩, ⟨"38.322", "5.1.1"⟩, ⟨"38.322", "5.1.2"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.config.cast = .usual ∧ (x.config.channel = .mcch ∨ x.config.channel = .mtch) ∧ x.nextReassembly ≠ none ∧ x.nextHighest ≠ none
  demands x := ∀ n ∈ x.nextReassembly, ∀ h ∈ x.nextHighest,
    let base := (h + 2 ^ x.config.receiveBits - umWindowSize x.config.receiveBits) % 2 ^ x.config.receiveBits
    after (2 ^ x.config.receiveBits) base n < after (2 ^ x.config.receiveBits) base h
  respected := ⟨{ kind := .umReceiving, channel := .mtch, receiveBits := 6 }, 9, some 7, some 9⟩
  broken := ⟨{ kind := .umReceiving, channel := .mtch, receiveBits := 6 }, 9, some 9, some 9⟩
  respected_ok := by decide
  broken_ok := by decide
def broadcastInitialReassembly.watch : Watch broadcastInitialReassembly where read := look (one Beat.firstSnReceived)

/-! ## Architecture (4.2.1) -/

/-- Any RLC PDU submitted. `opportunity`: the size left in the transmission opportunity that the lower layer has notified for it, `none` without one.
From: 38.322 4.2.1 -/
structure SubmittedPdu where
  pdu : Octets
  opportunity : Option Nat
deriving DecidableEq

def Beat.submittedPdu (b : Beat) : Option SubmittedPdu := b.pdu?.map fun p => ⟨p, b.before.room⟩

/-- RLC PDUs are submitted only when a transmission opportunity has been notified. -/
abbrev submitsOnlyWhenNotified : Rule SubmittedPdu where
  sources := [⟨"38.322", "4.2.1"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies _ := True
  demands x := x.opportunity ≠ none
  respected := ⟨[0x80, 0, 7], some 10⟩
  broken := ⟨[0x80, 0, 7], none⟩
  respected_ok := by decide
  broken_ok := by decide
def submitsOnlyWhenNotified.watch : Watch submitsOnlyWhenNotified where read := look (one Beat.submittedPdu)

/-- The first construction of an RLC PDU from an RLC SDU. `waited`: it only came after a transmission opportunity was notified, although the SDU was there before.
From: 38.322 4.2.1 -/
structure PduConstruction where
  id : Nat
  pdu : Octets
  waited : Bool
deriving DecidableEq

/-- What comes after a beat about the construction of PDUs: how many opportunities, and for each SDU the PDU that the next construction makes from it, with how many opportunities come after the beat where it is.
From: 38.322 4.2.1 -/
structure LaterConstructions where
  opportunities : Nat := 0
  made : Std.TreeMap Nat (Octets × Nat) := ∅

def Beat.constructsLater (b : Beat) (l : LaterConstructions) : LaterConstructions :=
  { opportunities := l.opportunities + match b.act with | .opportunity _ => 1 | _ => 0
    made := if b.newLife then ∅ else b.notes.foldr (fun a t => match a with | .constructs i p => t.insert i (p, l.opportunities) | _ => t) l.made }

/-- `l`: what comes after `b`. -/
def Beat.constructions (b : Beat) (l : LaterConstructions) : List PduConstruction := match b.act with
  | .sduFromAbove id .. => match b.notes.findSome? fun | .constructs i p => if i = id then some p else none | _ => none with
    | some p => [⟨id, p, false⟩]
    | none => match l.made[id]? with | some (p, n) => [⟨id, p, n < l.opportunities⟩] | none => []
  | _ => []

/-- Each RLC SDU is used to construct an RLC PDU without waiting for the lower layer to notify a transmission opportunity. -/
abbrev constructsWithoutWaiting : Rule PduConstruction where
  sources := [⟨"38.322", "4.2.1"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies _ := True
  demands x := x.waited = false
  respected := ⟨1, [0x80, 0, 7], false⟩
  broken := ⟨1, [0x80, 0, 7], true⟩
  respected_ok := by decide
  broken_ok := by decide
def constructsWithoutWaiting.watch : Watch constructsWithoutWaiting where read := lookBack {} Beat.constructsLater Beat.constructions

/-- What goes through a channel, in one direction.
From: 38.322 4.2.1 -/
inductive ChannelTraffic where
  | sdu
  | dataPdu
  | controlPdu
deriving DecidableEq

/-- Two uses of a channel by the same entity in the same direction, one after the other: the RLC channel with upper layers for SDUs, the logical channel with the lower layer for PDUs.
From: 38.322 4.2.1 -/
structure ChannelUses where
  first : ChannelTraffic
  firstChannel : Nat
  second : ChannelTraffic
  secondChannel : Nat
deriving DecidableEq

/-- The direction (true towards the lower layer), the traffic and the channel. -/
def Beat.channelUse (b : Beat) : Option (Bool × ChannelTraffic × Nat) :=
  let logical := b.notes.findSome? fun | .throughLogicalChannel n => some n | _ => none
  let rlc := b.notes.findSome? fun | .throughRlcChannel n => some n | _ => none
  match b.act with
  | .submits _ => logical.map fun n => (true, if b.sendsStatus then .controlPdu else .dataPdu, n)
  | .receives p => match logical with
    | some n => some (false, if b.before.config.kind = .am ∧ dcField p = 0 then .controlPdu else .dataPdu, n)
    | none => if b.delivered.isEmpty then none else rlc.map fun n => (false, .sdu, n)
  | .sduFromAbove .. => rlc.map fun n => (true, .sdu, n)
  | _ => none

/-- The channels used after a beat, for each direction and traffic.
From: 38.322 4.2.1 -/
structure LaterUses where
  uses : List (Bool × ChannelTraffic × Nat) := []

def Beat.usesLater (b : Beat) (l : LaterUses) : LaterUses := match b.channelUse with
  | some (d, t, n) => ⟨(d, t, n) :: l.uses.filter (· != (d, t, n))⟩
  | none => l

/-- Each use with the channels used later, each once. -/
def Beat.channelUses (b : Beat) (l : LaterUses) : List ChannelUses := match b.channelUse with
  | some (d, t, n) => l.uses.filterMap fun (d', t', n') => if d = d' ∧ (t = .sdu ↔ t' = .sdu) then some ⟨t, n, t', n'⟩ else none
  | none => []

/-- An entity submits its RLC data PDUs through a single logical channel, and receives them through a single one. -/
abbrev oneLogicalChannel : Rule ChannelUses where
  sources := [⟨"38.322", "4.2.1"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := x.first = .dataPdu ∧ x.second = .dataPdu
  demands x := x.firstChannel = x.secondChannel
  respected := ⟨.dataPdu, 4, .dataPdu, 4⟩
  broken := ⟨.dataPdu, 4, .dataPdu, 5⟩
  respected_ok := by decide
  broken_ok := by decide
def oneLogicalChannel.watch : Watch oneLogicalChannel where read := lookBack {} Beat.usesLater Beat.channelUses

/-- It submits, or receives, RLC control PDUs through the same logical channel as RLC data PDUs. -/
abbrev controlWithData : Rule ChannelUses where
  sources := [⟨"38.322", "4.2.1"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := (x.first = .dataPdu ∧ x.second = .controlPdu) ∨ (x.first = .controlPdu ∧ x.second = .dataPdu)
  demands x := x.firstChannel = x.secondChannel
  respected := ⟨.dataPdu, 4, .controlPdu, 4⟩
  broken := ⟨.dataPdu, 4, .controlPdu, 5⟩
  respected_ok := by decide
  broken_ok := by decide
def controlWithData.watch : Watch controlWithData where read := lookBack {} Beat.usesLater Beat.channelUses

/-- It receives RLC SDUs from upper layers through a single RLC channel, and delivers them through a single one. -/
abbrev oneRlcChannel : Rule ChannelUses where
  sources := [⟨"38.322", "4.2.1"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := x.first = .sdu ∧ x.second = .sdu
  demands x := x.firstChannel = x.secondChannel
  respected := ⟨.sdu, 1, .sdu, 1⟩
  broken := ⟨.sdu, 1, .sdu, 2⟩
  respected_ok := by decide
  broken_ok := by decide
def oneRlcChannel.watch : Watch oneRlcChannel where read := lookBack {} Beat.usesLater Beat.channelUses

/-! ## Functions (4.4, 5.3.1) -/

/-- A function that an entity performs.
From: 38.322 4.4 -/
structure PerformedFunction where
  kind : EntityKind
  function : RlcFunction
deriving DecidableEq

/-- ARQ shows by a retransmission, by what it asks for retransmission or by a STATUS report that it triggers; segmentation by a segment submitted; the others by what the course says. -/
def Beat.functions (b : Beat) : List PerformedFunction :=
  let own := b.submittedData.toList.flatMap fun x =>
    (if x.carried ≠ none ∧ x.isNew = false then [RlcFunction.errorCorrection] else []) ++ (if x.holds = some .whole ∨ x.holds = none then [] else [.segmentation])
  let told := b.notes.filterMap fun
    | .performs f => some f
    | .considers .. | .triggersReport true | .indicatesMaxRetransmission => some .errorCorrection
    | .dropsOctets .. => some .duplicateDetection
    | .keepsSdu _ false => match b.act with | .discardAsked _ => some .sduDiscard | _ => none
    | _ => none
  (own ++ told).eraseDups.map fun f => ⟨b.before.config.kind, f⟩

/-- ARQ procedures are only performed by an AM RLC entity. -/
abbrev arqOnlyInAm : Rule PerformedFunction where
  sources := [⟨"38.322", "5.3.1"⟩, ⟨"38.322", "4.4"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := x.function = .errorCorrection
  demands x := x.kind = .am
  respected := ⟨.am, .errorCorrection⟩
  broken := ⟨.umTransmitting, .errorCorrection⟩
  respected_ok := by decide
  broken_ok := by decide
def arqOnlyInAm.watch : Watch arqOnlyInAm where read := look fun b _ => b.functions

/-- Segmentation and reassembly, and SDU discard, are only for UM and AM. -/
abbrev functionsNotInTm : Rule PerformedFunction where
  sources := [⟨"38.322", "4.4"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := x.function = .segmentation ∨ x.function = .sduDiscard
  demands x := x.kind = .umTransmitting ∨ x.kind = .umReceiving ∨ x.kind = .am
  respected := ⟨.umTransmitting, .segmentation⟩
  broken := ⟨.tmTransmitting, .segmentation⟩
  respected_ok := by decide
  broken_ok := by decide
def functionsNotInTm.watch : Watch functionsNotInTm where read := look fun b _ => b.functions

/-- Re-segmentation, duplicate detection and protocol error detection are only for AM. -/
abbrev functionsOnlyInAm : Rule PerformedFunction where
  sources := [⟨"38.322", "4.4"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := x.function = .resegmentation ∨ x.function = .duplicateDetection ∨ x.function = .protocolErrorDetection
  demands x := x.kind = .am
  respected := ⟨.am, .duplicateDetection⟩
  broken := ⟨.umReceiving, .duplicateDetection⟩
  respected_ok := by decide
  broken_ok := by decide
def functionsOnlyInAm.watch : Watch functionsOnlyInAm where read := look fun b _ => b.functions

/-! ## Variables (7.1) -/

/-- The value that a variable has at some time.
From: 38.322 7.1 -/
structure VariableValue where
  config : EntityConfig
  quantity : Quantity
  value : Nat
deriving DecidableEq

/-- The SN length that goes with a variable: that of what the entity sends or of what it receives. -/
def VariableValue.snBits (x : VariableValue) : Nat := if x.quantity ∈ [Quantity.txNextAck, .txNext, .pollSn] then x.config.sendBits else x.config.receiveBits

def Beat.variableValues (b : Beat) : List VariableValue := b.notes.filterMap fun
  | .has q n | .initially q n => some ⟨match b.act with | .configured c => c | _ => b.before.config, q, n⟩
  | _ => none

/-- The state variables of AM, which hold SNs, go from 0 to 4095 with a 12 bit SN and from 0 to 262143 with an 18 bit SN. The two counters are not concerned. -/
abbrev amVariableRange : Rule VariableValue where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["AM RLC entity"]
  applies x := x.config.kind = .am ∧ x.quantity ≠ .pduWithoutPoll ∧ x.quantity ≠ .byteWithoutPoll
  demands x := x.value ≤ if x.snBits = 12 then 4095 else 262143
  respected := ⟨{ kind := .am, channel := .dtch }, .rxNext, 4095⟩
  broken := ⟨{ kind := .am, channel := .dtch }, .rxNext, 4096⟩
  respected_ok := by decide
  broken_ok := by decide
def amVariableRange.watch : Watch amVariableRange where read := look fun b _ => b.variableValues

/-- Those of UM go from 0 to 63 with a 6 bit SN and from 0 to 4095 with a 12 bit SN. -/
abbrev umVariableRange : Rule VariableValue where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["UM RLC entity"]
  applies x := x.config.kind = .umTransmitting ∨ x.config.kind = .umReceiving
  demands x := x.value ≤ if x.snBits = 6 then 63 else 4095
  respected := ⟨{ kind := .umReceiving, channel := .dtch, receiveBits := 6 }, .rxNextHighest, 63⟩
  broken := ⟨{ kind := .umReceiving, channel := .dtch, receiveBits := 6 }, .rxNextHighest, 64⟩
  respected_ok := by decide
  broken_ok := by decide
def umVariableRange.watch : Watch umVariableRange where read := look fun b _ => b.variableValues

/-- The state variables and counters that an entity maintains.
From: 38.322 7.1 -/
structure MaintainedVariables where
  config : EntityConfig
  quantities : List Quantity
deriving DecidableEq

def Beat.maintained (b : Beat) : Option MaintainedVariables := b.notes.findSome? fun
  | .maintains l => some ⟨match b.act with | .configured c => c | _ => b.before.config, l⟩
  | _ => none

/-- Each side of an AM entity, each transmitting UM entity and each receiving UM entity maintains its variables. RETX_COUNT, one for each SDU, is not in the list. -/
abbrev maintainsVariables : Rule MaintainedVariables where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["AM RLC entity", "UM RLC entity"]
  applies x := x.config.kind = .am ∨ x.config.kind = .umTransmitting ∨ x.config.kind = .umReceiving
  demands x :=
    (x.config.kind = .am → ∀ q ∈ [Quantity.txNextAck, .txNext, .pollSn, .pduWithoutPoll, .byteWithoutPoll, .rxNext, .rxNextStatusTrigger, .rxHighestStatus, .rxNextHighest], q ∈ x.quantities) ∧
    (x.config.kind = .am → x.config.tRxDiscard = true → .rxNextDiscardTrigger ∈ x.quantities) ∧
    (x.config.kind = .umTransmitting → .txNext ∈ x.quantities) ∧
    (x.config.kind = .umReceiving → ∀ q ∈ [Quantity.rxNextReassembly, .rxTimerTrigger, .rxNextHighest], q ∈ x.quantities)
  respected := ⟨{ kind := .am, channel := .dtch }, [.txNextAck, .txNext, .pollSn, .pduWithoutPoll, .byteWithoutPoll, .rxNext, .rxNextStatusTrigger, .rxHighestStatus, .rxNextHighest]⟩
  broken := ⟨{ kind := .umReceiving, channel := .dtch }, [.rxNextReassembly, .rxNextHighest]⟩
  respected_ok := by decide
  broken_ok := by decide
def maintainsVariables.watch : Watch maintainsVariables where read := look (one Beat.maintained)

/-- RX_Next_Discard_Trigger is maintained only when the entity is configured with t-RxDiscard. -/
abbrev discardTriggerOnlyIfConfigured : Rule MaintainedVariables where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["AM RLC entity"]
  applies x := x.config.kind = .am ∧ x.config.tRxDiscard = false
  demands x := .rxNextDiscardTrigger ∉ x.quantities
  respected := ⟨{ kind := .am, channel := .dtch }, [.txNextAck, .txNext, .pollSn, .pduWithoutPoll, .byteWithoutPoll, .rxNext, .rxNextStatusTrigger, .rxHighestStatus, .rxNextHighest]⟩
  broken := ⟨{ kind := .am, channel := .dtch }, [.txNextAck, .txNext, .pollSn, .pduWithoutPoll, .byteWithoutPoll, .rxNext, .rxNextStatusTrigger, .rxHighestStatus, .rxNextHighest, .rxNextDiscardTrigger]⟩
  respected_ok := by decide
  broken_ok := by decide
def discardTriggerOnlyIfConfigured.watch : Watch discardTriggerOnlyIfConfigured where read := look (one Beat.maintained)

/-- What the receiving side of an AM entity holds, and the values of RX_Next and RX_Next_Highest at that time. `buffer`: what was received of the SDUs from RX_Next on.
From: 38.322 7.1 -/
structure AmHoldings where
  snBits : Nat
  next : Nat
  nextHighest : Nat
  buffer : List ReceivedSegment
deriving DecidableEq

def Beat.amHoldings (b : Beat) (q : Quantity) : Option AmHoldings :=
  if b.before.config.kind = .am ∧ b.after.exists_ = true ∧ (b.said q).isSome then some ⟨b.before.config.receiveBits, b.after.am.vars.next, b.after.am.vars.nextHighest, b.after.am.buffer⟩ else none

/-- RX_Next holds the SN of an RLC SDU which is not yet completely received. -/
abbrev rxNextNotReceived : Rule AmHoldings where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := allReceived x.buffer x.next = false
  respected := ⟨12, 4, 7, [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [1, 2], true⟩]⟩
  broken := ⟨12, 4, 7, [⟨4, 0, [1, 2], false⟩, ⟨4, 2, [3], true⟩, ⟨6, 0, [1, 2], true⟩]⟩
  respected_ok := by decide
  broken_ok := by decide
def rxNextNotReceived.watch : Watch rxNextNotReceived where read := look (one (·.amHoldings .rxNext))

/-- RX_Next_Highest holds the SN after that of the RLC SDU with the highest SN among received ones. -/
abbrev rxNextHighestFollowsHighest : Rule AmHoldings where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.buffer ≠ []
  demands x := (∃ s ∈ x.buffer, x.nextHighest = (s.sn + 1) % 2 ^ x.snBits) ∧ ∀ s ∈ x.buffer, after (2 ^ x.snBits) x.next s.sn < after (2 ^ x.snBits) x.next x.nextHighest
  respected := ⟨12, 4, 7, [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [1, 2], true⟩]⟩
  broken := ⟨12, 4, 5, [⟨4, 0, [1, 2], false⟩, ⟨6, 0, [1, 2], true⟩]⟩
  respected_ok := by decide
  broken_ok := by decide
def rxNextHighestFollowsHighest.watch : Watch rxNextHighestFollowsHighest where read := look (one (·.amHoldings .rxNextHighest))

/-- The same for a receiving UM entity, with RX_Next_Reassembly and RX_Next_Highest. `buffer`: the segments not reassembled yet; `delivered`: the SNs of the reassembly window whose SDU was reassembled.
From: 38.322 7.1 -/
structure UmHoldings where
  snBits : Nat
  nextReassembly : Nat
  nextHighest : Nat
  buffer : List ReceivedSegment
  delivered : List Nat
deriving DecidableEq

def Beat.umHoldings (b : Beat) (q : Quantity) : Option UmHoldings :=
  let u := b.after.um
  if b.before.config.kind = .umReceiving ∧ b.after.exists_ = true ∧ (b.said q).isSome then some ⟨b.before.config.receiveBits, u.vars.nextReassembly, u.vars.nextHighest, u.buffer, u.delivered⟩ else none

/-- RX_Next_Reassembly holds the earliest SN that is still considered for reassembly: no SDU with a lower SN has something in the buffer, and its own SDU was not reassembled yet. -/
abbrev rxNextReassemblyEarliest : Rule UmHoldings where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies _ := True
  demands x := x.nextReassembly ∉ x.delivered ∧
    let base := (x.nextHighest + 2 ^ x.snBits - umWindowSize x.snBits) % 2 ^ x.snBits
    ∀ s ∈ x.buffer, after (2 ^ x.snBits) base x.nextReassembly ≤ after (2 ^ x.snBits) base s.sn
  respected := ⟨6, 4, 7, [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [1, 2], true⟩], [5]⟩
  broken := ⟨6, 6, 7, [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [1, 2], true⟩], [5]⟩
  respected_ok := by decide
  broken_ok := by decide
def rxNextReassemblyEarliest.watch : Watch rxNextReassemblyEarliest where read := look (one (·.umHoldings .rxNextReassembly))

/-- RX_Next_Highest holds the SN after that of the UMD PDU with the highest SN among received ones. Once RX_Next_Reassembly has reached it, that PDU may be forgotten and nothing shows it. -/
abbrev umNextHighestFollowsHighest : Rule UmHoldings where
  sources := [⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.nextReassembly ≠ x.nextHighest ∧ (x.buffer ≠ [] ∨ x.delivered ≠ [])
  demands x := ((x.nextHighest + 2 ^ x.snBits - 1) % 2 ^ x.snBits) ∈ x.buffer.map (·.sn) ++ x.delivered
  respected := ⟨6, 4, 7, [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [1, 2], true⟩], [5]⟩
  broken := ⟨6, 4, 9, [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [1, 2], true⟩], [5]⟩
  respected_ok := by decide
  broken_ok := by decide
def umNextHighestFollowsHighest.watch : Watch umNextHighestFollowsHighest where read := look (one (·.umHoldings .rxNextHighest))

/-! ## Windows (5.2.2.2.1, 5.2.3.1.1, 5.2.3.2.1, 7.2) -/

/-- An entity takes an SN as inside or outside one of its windows. `variable_`: the state variable that the window follows, RX_Next_Highest, TX_Next_Ack or RX_Next.
From: 38.322 5.2.2.2.1, 38.322 5.2.3.1.1, 38.322 5.2.3.2.1 -/
structure WindowJudgement where
  window : RlcWindow
  snBits : Nat
  variable_ : Nat
  sn : Nat
  isInside : Bool
deriving DecidableEq

/-- The variable that a window follows, and its value. -/
def Entity.edge (e : Entity) : RlcWindow → Quantity × Nat
  | .reassembly => (.rxNextHighest, e.um.vars.nextHighest)
  | .transmitting => (.txNextAck, e.tx.nextAck)
  | .receiving => (.rxNext, e.am.vars.next)

/-- The SN is in the window whose variable has this value. -/
def windowHolds (w : RlcWindow) (bits edge sn : Nat) : Bool := match w with
  | .reassembly => UmVariables.window { nextHighest := edge } bits sn
  | _ => inside (2 ^ bits) edge (amWindowSize bits) sn

/-- When the event moves the window, the entity may look at it before or after. The course tells when, by the place of the new value of the variable among what it says.
When it does not, there is a situation only if the answer is the same before and after. -/
def Beat.windowJudgements (b : Beat) : List WindowJudgement := b.notes.zipIdx.filterMap fun
  | (.takesAsInside w sn x, i) =>
    let bits := if w = .transmitting then b.before.config.sendBits else b.before.config.receiveBits
    let (q, old) := b.before.edge w; let new := (b.after.edge w).2
    let gives : Act → Bool := fun | .has p _ | .initially p _ => p == q | _ => false
    if old = new ∨ (b.notes.take i).any gives then some ⟨w, bits, new, sn, x⟩
    else if (b.notes.drop i).any gives then some ⟨w, bits, old, sn, x⟩
    else if windowHolds w bits old sn = windowHolds w bits new sn then some ⟨w, bits, new, sn, x⟩ else none
  | _ => none

/-- A SN is inside the reassembly window if (RX_Next_Highest - UM_Window_Size) <= SN < RX_Next_Highest, outside otherwise. The lower edge is the modulus base: it is taken from all the values, modulo 2 to the SN length, before they are compared. -/
abbrev reassemblyWindow : Rule WindowJudgement where
  sources := [⟨"38.322", "5.2.2.2.1"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.window = .reassembly
  demands x :=
    let m := 2 ^ x.snBits
    let base := (x.variable_ + m - umWindowSize x.snBits) % m
    x.isInside = true ↔ (x.sn + m - base) % m < (x.variable_ + m - base) % m
  respected := ⟨.reassembly, 6, 5, 40, true⟩
  broken := ⟨.reassembly, 6, 5, 5, true⟩
  respected_ok := by decide
  broken_ok := by decide
def reassemblyWindow.watch : Watch reassemblyWindow where read := look fun b _ => b.windowJudgements

/-- A SN is inside the transmitting window if TX_Next_Ack <= SN < TX_Next_Ack + AM_Window_Size, with TX_Next_Ack as modulus base. -/
abbrev transmittingWindow : Rule WindowJudgement where
  sources := [⟨"38.322", "5.2.3.1.1"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.window = .transmitting
  demands x := x.isInside = true ↔ (x.sn + 2 ^ x.snBits - x.variable_) % 2 ^ x.snBits < amWindowSize x.snBits
  respected := ⟨.transmitting, 12, 4000, 100, true⟩
  broken := ⟨.transmitting, 12, 4000, 1952, true⟩
  respected_ok := by decide
  broken_ok := by decide
def transmittingWindow.watch : Watch transmittingWindow where read := look fun b _ => b.windowJudgements

/-- A SN is inside the receiving window if RX_Next <= SN < RX_Next + AM_Window_Size, with RX_Next as modulus base. -/
abbrev receivingWindow : Rule WindowJudgement where
  sources := [⟨"38.322", "5.2.3.2.1"⟩, ⟨"38.322", "7.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.window = .receiving
  demands x := x.isInside = true ↔ (x.sn + 2 ^ x.snBits - x.variable_) % 2 ^ x.snBits < amWindowSize x.snBits
  respected := ⟨.receiving, 12, 4000, 100, true⟩
  broken := ⟨.receiving, 12, 4000, 100, false⟩
  respected_ok := by decide
  broken_ok := by decide
def receivingWindow.watch : Watch receivingWindow where read := look fun b _ => b.windowJudgements

/-- The size that an entity gives to a window, with the length of its SNs.
From: 38.322 7.2
Also: AM_Window_Size, UM_Window_Size -/
structure WindowSize where
  window : RlcWindow
  snBits : Nat
  size : Nat
deriving DecidableEq

def Beat.windowSizes (b : Beat) : List WindowSize := b.notes.filterMap fun
  | .usesWindowSize w n => let c := match b.act with | .configured c => c | _ => b.before.config; some ⟨w, if w = .transmitting then c.sendBits else c.receiveBits, n⟩
  | _ => none

/-- AM_Window_Size, for both windows of an AM entity, is 2048 with a 12 bit SN and 131072 with an 18 bit SN. -/
abbrev amWindow : Rule WindowSize where
  sources := [⟨"38.322", "7.2"⟩]
  strength := .must
  actors := ["AM RLC entity"]
  applies x := x.window = .transmitting ∨ x.window = .receiving
  demands x := (x.snBits = 12 → x.size = 2048) ∧ (x.snBits = 18 → x.size = 131072)
  respected := ⟨.receiving, 18, 131072⟩
  broken := ⟨.receiving, 18, 2048⟩
  respected_ok := by decide
  broken_ok := by decide
def amWindow.watch : Watch amWindow where read := look fun b _ => b.windowSizes

/-- UM_Window_Size is 32 with a 6 bit SN and 2048 with a 12 bit SN. -/
abbrev umWindow : Rule WindowSize where
  sources := [⟨"38.322", "7.2"⟩]
  strength := .must
  actors := ["receiving UM RLC entity"]
  applies x := x.window = .reassembly
  demands x := (x.snBits = 6 → x.size = 32) ∧ (x.snBits = 12 → x.size = 2048)
  respected := ⟨.reassembly, 6, 32⟩
  broken := ⟨.reassembly, 6, 64⟩
  respected_ok := by decide
  broken_ok := by decide
def umWindow.watch : Watch umWindow where read := look fun b _ => b.windowSizes

/-! ## Timers (7.3) -/

/-- What an entity does with one of its timers because of one event.
From: 38.322 7.3 -/
structure TimerUse where
  kind : EntityKind
  timer : RlcTimer
  story : TimerStory
deriving DecidableEq

/-- Whether a timer runs just before what the entity does. A timer that has just expired does not. -/
def Beat.running (b : Beat) (t : RlcTimer) : Bool := b.act != .expires t && match t with
  | .pollRetransmit => b.before.tx.running
  | .reassembly => if b.before.config.kind = .am then b.before.am.reassembly else b.before.um.running
  | .statusProhibit => b.before.am.prohibit
  | .rxDiscard => b.before.am.discard

def Beat.timerUses (b : Beat) : List TimerUse := RlcTimer.all.filterMap fun t => (b.timer t (b.running t)).map fun s => ⟨b.before.config.kind, t, s⟩

/-- t-Reassembly is not started additionally when it runs: only one runs at a time for an entity. -/
abbrev reassemblyNotStartedTwice : Rule TimerUse where
  sources := [⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity", "receiving UM RLC entity"]
  applies x := x.timer = .reassembly ∧ x.story.was = true ∧ x.story.stopped = false
  demands x := x.story.started = false
  respected := ⟨.am, .reassembly, { was := true }⟩
  broken := ⟨.am, .reassembly, { was := true, started := true }⟩
  respected_ok := by decide
  broken_ok := by decide
def reassemblyNotStartedTwice.watch : Watch reassemblyNotStartedTwice where read := look fun b _ => b.timerUses

/-- Nor t-RxDiscard. -/
abbrev rxDiscardNotStartedTwice : Rule TimerUse where
  sources := [⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.timer = .rxDiscard ∧ x.story.was = true ∧ x.story.stopped = false
  demands x := x.story.started = false
  respected := ⟨.am, .rxDiscard, { was := true }⟩
  broken := ⟨.am, .rxDiscard, { was := true, started := true }⟩
  respected_ok := by decide
  broken_ok := by decide
def rxDiscardNotStartedTwice.watch : Watch rxDiscardNotStartedTwice where read := look fun b _ => b.timerUses

/-- t-PollRetransmit, t-StatusProhibit and t-RxDiscard are used by AM entities, t-Reassembly by AM entities and receiving UM entities. -/
abbrev timersOfEntities : Rule TimerUse where
  sources := [⟨"38.322", "7.3"⟩]
  strength := .must
  actors := ["RLC entity"]
  applies x := x.story.started = true
  demands x := x.kind = .am ∨ (x.timer = .reassembly ∧ x.kind = .umReceiving)
  respected := ⟨.umReceiving, .reassembly, { was := false, started := true }⟩
  broken := ⟨.umTransmitting, .pollRetransmit, { was := false, started := true }⟩
  respected_ok := by decide
  broken_ok := by decide
def timersOfEntities.watch : Watch timersOfEntities where read := look fun b _ => b.timerUses

end FiveG.NrRlc
