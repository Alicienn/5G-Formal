import FiveG.Rule

/-! What can happen to an NR RLC entity (38.322), and how to write it down. Every rule about NR RLC reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. Each event concerns **one entity**, given by the name of the node: any name that stands for one entity only, such as `"UE DRB1"`, `"gNB DRB1"`, `"UE BCCH"`.
An unacknowledged bearer in both directions has two entities on each side, one that sends and one that receives; an acknowledged one has a single entity on each side.

    say 1 0 "UE DRB1" (.configured { kind := .am, channel := .dtch }),
    say 2 10 "UE DRB1" (.sduFromAbove 7 [1, 2, 3]),
    say 3 20 "UE DRB1" (.opportunity 100),
    say 4 20 "UE DRB1" (.submits (amdPdu 12 true .whole 0 0 [1, 2, 3])),

`say number time node act` is the event. Numbers increase. `Act` lists all that can be said, with its meaning.

A PDU seen on its way is the event `air number time from to pdu`: the entity `from` submits it, and the entity `to` receives it. When a PDU is lost below, use `submits` alone; when only one end matters, `submits` or `receives`.
Never write the same PDU both ways. The PDU is always given as the octets that are really on the wire; `umdPdu`, `amdPdu` and `statusPdu` write them for a well-formed PDU.

`course first node [act, act, ...]` writes several of them in a row for one entity, with numbers from `first`.

## Order

An entity is described by causes (`Act.isCause`): an SDU arrives, a PDU arrives, a timer expires, a transmission opportunity is notified, upper layers ask something...
**What the entity does because of a cause is written after it, and before the next cause of the same entity.** Under an opportunity, write the PDUs that use it, in their order.
What is written after `submits`, before the next `submits` or the next cause, is about this PDU and its effects.

* Start with `configured`. The entity then exists, with its variables at their initial values, unless it is a sidelink entity that only the first PDU establishes (`Cast`).
* Write an `opportunity` before the PDUs that use it, including PDUs written with `air`. It lasts until the next cause.
* Write each expiry of a timer. Nothing is deduced from the time of the events.

## What is not written

* **What the entity gives out is complete**: PDUs to the lower layer, SDUs and indications to upper layers. If it is not written, it did not happen.
  When nobody can see what passes between the entity and the upper layers, say `upperLayersUnseen` after `configured`: nothing is then concluded from their silence.
  If the RLC SDUs that the entity has to send are not seen either, write no `sduFromAbove` at all: its buffers are then unknown, not empty. If you write one, write them all, and what upper layers ask about them.
* **What stays inside is optional**: variables, timers, buffers, decisions. What is not written is unknown: no rule is judged on it, and the rest of the course is read as if the entity had done what 38.322 prescribes.
  What is written is taken as it is, right or wrong.
* When one act about a timer is written after a cause (`starts`, `stops`, `runs`), it says all that happened to this timer because of this cause. A timer that is stopped and started again needs both.
  Only `runs t true`, for a timer that already ran, leaves open whether it was restarted: say `starts`, or `stops` and `starts`, if it was.
-/
namespace FiveG.NrRlc

/-- A string of octets: an SDU, a PDU or a part of one.
From: none, a common notion of octet strings; 38.322 6.2.1 only orders their bits -/
abbrev Octets := List UInt8

/-- The kind of an RLC entity: its mode of data transfer and, for the two modes in one direction, its direction.
From: 38.322 4.2.1
Also: NR RLC entity -/
inductive EntityKind where
  | tmTransmitting
  | tmReceiving
  | umTransmitting
  | umReceiving
  | am
deriving DecidableEq

/-- A logical channel, between RLC and MAC. `other`: one that 38.322 does not name.
From: 38.322 4.2.1.1.1, 38.322 4.2.1.2.1, 38.322 4.2.1.3.1 -/
inductive LogicalChannel where
  | bcch
  | ccch
  | pcch
  | sbcch
  | dcch
  | dtch
  | scch
  | stch
  | mcch
  | mtch
  | other
deriving DecidableEq

/-- Whom the entity serves, when 38.322 treats it apart. For the last two, no upper layer establishes the receiving UM entity:
the first UMD PDU of a pair of Source and Destination Layer 2 IDs for an LCID does. A node name then stands for one such pair and LCID.
`usual`: all the rest, multicast and broadcast (MCCH, MTCH) included.
From: 38.322 5.1.1, 38.322 7.1 -/
inductive Cast where
  | usual
  | sidelinkGroupcastOrBroadcast
  | slSrb4
deriving DecidableEq

/-- How an entity is configured. A field that does not concern its kind is ignored.
`sendBits`, `receiveBits`: length of the SN field in what it sends and in what it receives. A STATUS PDU has the length of the data that it reports.
`maxDataField`: the maximum size of a PDCP PDU, in octets, or what replaces it when the upper layer is BAP or SRAP.
`pollPdu`, `pollByte`: `none` is infinity. `stopReTxDiscardedSdu`: stopReTxDiscardedSDU is configured. `tRxDiscard`: t-RxDiscard is configured.
From: 38.322 7.3, 38.322 7.4, 38.331 RLC-Config
Also: NR RLC configuration -/
structure EntityConfig where
  kind : EntityKind
  channel : LogicalChannel
  cast : Cast := .usual
  sendBits : Nat := 12
  receiveBits : Nat := 12
  maxDataField : Nat := 9007
  maxRetxThreshold : Nat := 32
  pollPdu : Option Nat := none
  pollByte : Option Nat := none
  stopReTxDiscardedSdu : Bool := false
  tRxDiscard : Bool := false
deriving DecidableEq

/-- The timers of an RLC entity.
From: 38.322 7.3
Also: t-PollRetransmit, t-Reassembly, t-StatusProhibit, t-RxDiscard -/
inductive RlcTimer where
  | pollRetransmit
  | reassembly
  | statusProhibit
  | rxDiscard
deriving DecidableEq

/-- The state variables and the counters of an entity, except RETX_COUNT, of which there is one for each RLC SDU. TX_Next and RX_Next_Highest exist in UM and in AM.
From: 38.322 7.1
Also: RLC state variable -/
inductive Quantity where
  | txNextAck
  | txNext
  | pollSn
  | pduWithoutPoll
  | byteWithoutPoll
  | rxNext
  | rxNextStatusTrigger
  | rxHighestStatus
  | rxNextHighest
  | rxNextDiscardTrigger
  | rxNextReassembly
  | rxTimerTrigger
deriving DecidableEq

/-- The windows of 38.322: the UM reassembly window, the AM transmitting window, the AM receiving window.
From: 38.322 5.2.2.2.1, 38.322 5.2.3.1.1, 38.322 5.2.3.2.1 -/
inductive RlcWindow where
  | reassembly
  | transmitting
  | receiving
deriving DecidableEq

/-- The functions of the RLC sublayer that only some modes have.
From: 38.322 4.4 -/
inductive RlcFunction where
  | errorCorrection
  | segmentation
  | resegmentation
  | duplicateDetection
  | sduDiscard
  | protocolErrorDetection
deriving DecidableEq

/-- For what MAC wants the RLC data volume: buffer status reporting, single entry delay status reporting, or multiple entry delay status reporting for the i:th DSR-ReportingThreshold, i from 1.
From: 38.322 5.5 -/
inductive VolumePurpose where
  | bufferStatus
  | delayStatus
  | delayStatusThreshold (i : Nat)
deriving DecidableEq

/-- What a PDU holds of its RLC SDU, as the SI field says it.
From: 38.322 6.2.3.4
Also: Segmentation Info, SI -/
inductive SegmentKind where
  | whole
  | firstSegment
  | lastSegment
  | middleSegment
deriving DecidableEq

/-- One set of a STATUS PDU: a NACK_SN with, when they are there, its NACK range and its SOstart and SOend.
From: 38.322 6.2.2.5
Also: NACK_SN, NACK range, SOstart, SOend -/
structure NackSet where
  sn : Nat
  range : Option Nat := none
  so : Option (Nat × Nat) := none
deriving DecidableEq

/-- All that can be said about an entity.

Causes, from outside or from a timer:
* `configured`: RRC gives it this configuration. `upperLayersUnseen`: see "What is not written".
* `establishmentAsked`, `reestablishmentAsked`, `releaseAsked`: upper layers ask for it.
* `sduFromAbove id sdu critical`: upper layers give an RLC SDU. `id` is a number of your choice, different for each SDU of the entity: the other acts name the SDU by it. `critical`: it is delay-critical already.
* `discardAsked id`: upper layers indicate to discard this SDU.
* `retransmissionTimeMet id`, `pollingTimeMet id`: upper layers indicate that the condition for remaining-time-based RLC retransmission, or polling, is met for this SDU.
* `becomesCritical id`: upper layers give a delay-critical indication for this SDU after they gave the SDU itself.
* `reportingThresholdMet id i`: upper layers give a DSR data indication for this SDU, associated with the i:th DSR-ReportingThreshold, i from 1.
* `retxCountResetAsked id`: upper layers indicate to reset the RETX_COUNT of this SDU.
* `opportunity size`: the lower layer notifies a transmission opportunity, with the total size in octets of the RLC PDUs to be transmitted.
* `receives pdu`: the lower layer gives a PDU. `expires t`: this timer expires.

What it gives out:
* `submits pdu`: to the lower layer.
* `delivers sdu`: an RLC SDU, to upper layers.
* `indicatesDelivery id`: tells upper layers that this SDU was successfully delivered. `indicatesMaxRetransmission`: tells them that max retransmission has been reached.

About the PDU just submitted or received, and only when needed:
* `carries id first length`: its Data field stands for these octets of this SDU, the first octet of an SDU being 0. With it, the PDU is a data PDU whatever its first bits say. Without it, this is found from the content; say it when the PDU is badly formed or when several SDUs are alike.
* `meantAsStatus`: it is a STATUS PDU, whatever its first bits say. `requestsReport b`: the entity wants, or not, a STATUS report by it.
* `throughLogicalChannel n`, `throughRlcChannel n`: the channel it went through; for the second, the SDU just received from or delivered to upper layers. Any numbering will do.

Inside:
* `places`, `discards`: it places the PDU just received in the reception buffer, or discards it. `dropsOctets first last`: it discards, from the PDU just received, these octets of the SDU as duplicate.
* `keepsSegments sn b`: after this, the reception buffer has, or not, something of the SDU with this SN. `keepsSdu id b`: the same for an SDU to send. `keepsInAll n`: how many SDUs, SDU segments and PDUs it has in all.
* `exists_ b`: after this, the entity exists or not.
* `constructs id pdu`: it constructs this PDU from this SDU, without submitting it yet.
* `starts t`, `stops t`: a timer is started or restarted, or is stopped and reset. `runs t b`: after this, it runs or not.
* `initially q n`: the value given to a variable when the entity is established, re-established, or sees its first SN. `has q n`: the value after what just happened. `maintains qs`: the variables that it maintains.
* `retxCount id n`: the RETX_COUNT of this SDU after what just happened.
* `considers id first length`: it considers these octets of this SDU for retransmission. `considersNot id`: nothing of this SDU is considered for retransmission.
* `triggersReport b`: what just happened has, or has not, triggered a STATUS report.
* `detectsLoss sns`: it finds that something of the SDUs with these SNs was lost. The list is complete.
* `takesAsInside w sn b`: it takes this SN as inside, or outside, this window. If the window moves because of the same event, write it before or after the `has` that gives the variable, as it happened. `usesWindowSize w n`: the size it gives to a window.
* `performs f`: it performs this function.
* `counts purpose fresh again status`: what it counts as RLC data volume for this purpose: `fresh`, the SDUs of which it counts octets not submitted yet, in PDUs or not;
  `again`, the SDUs of which it counts PDUs pending for retransmission; `status`, the size of a coming STATUS PDU, 0 when none is counted.

From: none, it gathers in one place what 38.322 says can happen to an RLC entity
Also: NR RLC event -/
inductive Act where
  | configured (config : EntityConfig)
  | upperLayersUnseen
  | establishmentAsked
  | reestablishmentAsked
  | releaseAsked
  | sduFromAbove (id : Nat) (sdu : Octets) (critical : Bool := false)
  | discardAsked (id : Nat)
  | retransmissionTimeMet (id : Nat)
  | pollingTimeMet (id : Nat)
  | becomesCritical (id : Nat)
  | reportingThresholdMet (id i : Nat)
  | retxCountResetAsked (id : Nat)
  | opportunity (size : Nat)
  | receives (pdu : Octets)
  | expires (timer : RlcTimer)
  | submits (pdu : Octets)
  | delivers (sdu : Octets)
  | indicatesDelivery (id : Nat)
  | indicatesMaxRetransmission
  | carries (id first length : Nat)
  | meantAsStatus
  | requestsReport (b : Bool)
  | throughLogicalChannel (n : Nat)
  | throughRlcChannel (n : Nat)
  | places
  | discards
  | dropsOctets (first last : Nat)
  | keepsSegments (sn : Nat) (b : Bool)
  | keepsSdu (id : Nat) (b : Bool)
  | keepsInAll (n : Nat)
  | exists_ (b : Bool)
  | constructs (id : Nat) (pdu : Octets)
  | starts (timer : RlcTimer)
  | stops (timer : RlcTimer)
  | runs (timer : RlcTimer) (b : Bool)
  | initially (quantity : Quantity) (n : Nat)
  | has (quantity : Quantity) (n : Nat)
  | maintains (quantities : List Quantity)
  | retxCount (id n : Nat)
  | considers (id first length : Nat)
  | considersNot (id : Nat)
  | triggersReport (b : Bool)
  | detectsLoss (sns : List Nat)
  | takesAsInside (window : RlcWindow) (sn : Nat) (b : Bool)
  | usesWindowSize (window : RlcWindow) (n : Nat)
  | performs (function : RlcFunction)
  | counts (purpose : VolumePurpose) (fresh again : List Nat) (status : Nat)
deriving DecidableEq

/-- The acts that come from outside the entity, or from a timer. All the others are what the entity does, and belong to the last cause. -/
def Act.isCause : Act → Bool
  | .configured _ | .upperLayersUnseen | .establishmentAsked | .reestablishmentAsked | .releaseAsked | .sduFromAbove .. | .discardAsked _ | .retransmissionTimeMet _
  | .pollingTimeMet _ | .becomesCritical _ | .reportingThresholdMet .. | .retxCountResetAsked _ | .opportunity _ | .receives _ | .expires _ => true
  | _ => false

/-! ## Acts as lines of a capture

In a capture, an act is a line with `inside` as protocol, the entity as source, the words of `Act.words` as destination, and `Act.data` as payload.
Each number takes four octets, the most significant first, a truth value too (0 or 1); infinity is `ffffffff`. An enumerated value is its place in its list above, from 0.
A PDU or an SDU comes last, as it is. A PDU on its way is a packet of protocol `nr-rlc`. -/

def four (n : Nat) : Octets := [(n / 16777216).toUInt8, (n / 65536).toUInt8, (n / 256).toUInt8, n.toUInt8]
def truth (b : Bool) : Nat := if b then 1 else 0
def numbers (ns : List Nat) : Octets := ns.flatMap four

def EntityKind.all : List EntityKind := [.tmTransmitting, .tmReceiving, .umTransmitting, .umReceiving, .am]
def LogicalChannel.all : List LogicalChannel := [.bcch, .ccch, .pcch, .sbcch, .dcch, .dtch, .scch, .stch, .mcch, .mtch, .other]
def Cast.all : List Cast := [.usual, .sidelinkGroupcastOrBroadcast, .slSrb4]
def RlcTimer.all : List RlcTimer := [.pollRetransmit, .reassembly, .statusProhibit, .rxDiscard]
def Quantity.all : List Quantity := [.txNextAck, .txNext, .pollSn, .pduWithoutPoll, .byteWithoutPoll, .rxNext, .rxNextStatusTrigger, .rxHighestStatus, .rxNextHighest,
  .rxNextDiscardTrigger, .rxNextReassembly, .rxTimerTrigger]
def RlcWindow.all : List RlcWindow := [.reassembly, .transmitting, .receiving]
def RlcFunction.all : List RlcFunction := [.errorCorrection, .segmentation, .resegmentation, .duplicateDetection, .sduDiscard, .protocolErrorDetection]

/-- The place of a value in a list, from 0. -/
def placeIn {α : Type} [DecidableEq α] (l : List α) (x : α) : Nat := l.idxOf x

/-- 0 for buffer status, 1 for delay status, and i + 1 for the i:th threshold. -/
def VolumePurpose.code : VolumePurpose → Nat
  | .bufferStatus => 0
  | .delayStatus => 1
  | .delayStatusThreshold i => i + 1

def VolumePurpose.ofCode : Nat → VolumePurpose
  | 0 => .bufferStatus
  | 1 => .delayStatus
  | n + 1 => .delayStatusThreshold n

def EntityConfig.data (c : EntityConfig) : Octets :=
  numbers [placeIn EntityKind.all c.kind, placeIn LogicalChannel.all c.channel, placeIn Cast.all c.cast, c.sendBits, c.receiveBits, c.maxDataField, c.maxRetxThreshold,
    c.pollPdu.getD 0xffffffff, c.pollByte.getD 0xffffffff, truth c.stopReTxDiscardedSdu, truth c.tRxDiscard]

def Act.words : Act → String
  | .configured _ => "is configured"
  | .upperLayersUnseen => "upper layers are unseen"
  | .establishmentAsked => "is asked: establishment"
  | .reestablishmentAsked => "is asked: re-establishment"
  | .releaseAsked => "is asked: release"
  | .sduFromAbove .. => "is given an SDU"
  | .discardAsked _ => "is asked: discard"
  | .retransmissionTimeMet _ => "is told: retransmission time"
  | .pollingTimeMet _ => "is told: polling time"
  | .becomesCritical _ => "is told: delay-critical"
  | .reportingThresholdMet .. => "is told: DSR threshold"
  | .retxCountResetAsked _ => "is asked: reset RETX_COUNT"
  | .opportunity _ => "opportunity"
  | .receives _ => "receives"
  | .expires _ => "expiry"
  | .submits _ => "submits"
  | .delivers _ => "delivers"
  | .indicatesDelivery _ => "indicates delivery"
  | .indicatesMaxRetransmission => "indicates max retransmission"
  | .carries .. => "carries"
  | .meantAsStatus => "is a STATUS"
  | .requestsReport _ => "requests report"
  | .throughLogicalChannel _ => "logical channel"
  | .throughRlcChannel _ => "RLC channel"
  | .places => "places"
  | .discards => "discards"
  | .dropsOctets .. => "drops octets"
  | .keepsSegments .. => "keeps segments"
  | .keepsSdu .. => "keeps SDU"
  | .keepsInAll _ => "keeps in all"
  | .exists_ _ => "exists"
  | .constructs .. => "constructs"
  | .starts _ => "starts"
  | .stops _ => "stops"
  | .runs .. => "runs"
  | .initially .. => "initially"
  | .has .. => "has"
  | .maintains _ => "maintains"
  | .retxCount .. => "RETX_COUNT"
  | .considers .. => "considers"
  | .considersNot _ => "considers not"
  | .triggersReport _ => "triggers report"
  | .detectsLoss _ => "detects loss"
  | .takesAsInside .. => "takes as inside"
  | .usesWindowSize .. => "window size"
  | .performs _ => "performs"
  | .counts .. => "counts"

def Act.data : Act → Octets
  | .configured c => c.data
  | .sduFromAbove id sdu critical => numbers [id, truth critical] ++ sdu
  | .discardAsked n | .retransmissionTimeMet n | .pollingTimeMet n | .becomesCritical n | .retxCountResetAsked n | .opportunity n | .indicatesDelivery n | .throughLogicalChannel n
  | .throughRlcChannel n | .keepsInAll n | .considersNot n => four n
  | .reportingThresholdMet a b | .dropsOctets a b | .retxCount a b => numbers [a, b]
  | .receives o | .submits o | .delivers o => o
  | .expires t | .starts t | .stops t => four (placeIn RlcTimer.all t)
  | .carries a b c | .considers a b c => numbers [a, b, c]
  | .requestsReport b | .exists_ b | .triggersReport b => four (truth b)
  | .keepsSegments n b | .keepsSdu n b => numbers [n, truth b]
  | .constructs id pdu => four id ++ pdu
  | .runs t b => numbers [placeIn RlcTimer.all t, truth b]
  | .initially q n | .has q n => numbers [placeIn Quantity.all q, n]
  | .maintains qs => numbers (qs.map (placeIn Quantity.all))
  | .detectsLoss ns => numbers ns
  | .takesAsInside w n b => numbers [placeIn RlcWindow.all w, n, truth b]
  | .usesWindowSize w n => numbers [placeIn RlcWindow.all w, n]
  | .performs f => four (placeIn RlcFunction.all f)
  | .counts p fresh again status => numbers ([p.code, status, fresh.length] ++ fresh ++ again)
  | _ => []

/-- The event that says this act of this entity. -/
def say (number time : Nat) (entity : String) (a : Act) : Event := .inside number time entity a.words a.data

/-- A PDU on its way: `sender` submits it and `receiver` receives it. -/
def air (number time : Nat) (sender receiver : String) (pdu : Octets) : Event := .packet ⟨number, time, "nr-rlc", sender, receiver, pdu, none⟩

/-- The same for several acts of one entity in a row, numbered from `first`. The time is the number. -/
def course (first : Nat) (entity : String) (acts : List Act) : List Event := acts.zipIdx.map fun (a, i) => say (first + i) (first + i) entity a

/-! ### Back from the lines -/

/-- The numbers of four octets each that make up a payload. -/
def numbersOf : Octets → List Nat
  | a :: b :: c :: d :: r => (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) :: numbersOf r
  | _ => []

def limit (n : Nat) : Option Nat := if n == 0xffffffff then none else some n

def EntityConfig.ofData (o : Octets) : Option EntityConfig :=
  match numbersOf o with
  | [k, ch, ca, sb, rb, m, t, pp, pb, st, rd] => do
    return ⟨← EntityKind.all[k]?, ← LogicalChannel.all[ch]?, ← Cast.all[ca]?, sb, rb, m, t, limit pp, limit pb, st == 1, rd == 1⟩
  | _ => none

/-- An act with these words and this payload. `none`: they are not of this vocabulary. -/
def Act.ofWords (words : String) (o : Octets) : Option Act :=
  let n (i : Nat) : Nat := (numbersOf (o.take 16)).getD i 0
  let timer : Option RlcTimer := RlcTimer.all[n 0]?
  match words with
  | "is configured" => (EntityConfig.ofData o).map .configured
  | "upper layers are unseen" => some .upperLayersUnseen
  | "is asked: establishment" => some .establishmentAsked
  | "is asked: re-establishment" => some .reestablishmentAsked
  | "is asked: release" => some .releaseAsked
  | "is given an SDU" => some (.sduFromAbove (n 0) (o.drop 8) (n 1 == 1))
  | "is asked: discard" => some (.discardAsked (n 0))
  | "is told: retransmission time" => some (.retransmissionTimeMet (n 0))
  | "is told: polling time" => some (.pollingTimeMet (n 0))
  | "is told: delay-critical" => some (.becomesCritical (n 0))
  | "is told: DSR threshold" => some (.reportingThresholdMet (n 0) (n 1))
  | "is asked: reset RETX_COUNT" => some (.retxCountResetAsked (n 0))
  | "opportunity" => some (.opportunity (n 0))
  | "receives" => some (.receives o)
  | "expiry" => timer.map .expires
  | "submits" => some (.submits o)
  | "delivers" => some (.delivers o)
  | "indicates delivery" => some (.indicatesDelivery (n 0))
  | "indicates max retransmission" => some .indicatesMaxRetransmission
  | "carries" => some (.carries (n 0) (n 1) (n 2))
  | "is a STATUS" => some .meantAsStatus
  | "requests report" => some (.requestsReport (n 0 == 1))
  | "logical channel" => some (.throughLogicalChannel (n 0))
  | "RLC channel" => some (.throughRlcChannel (n 0))
  | "places" => some .places
  | "discards" => some .discards
  | "drops octets" => some (.dropsOctets (n 0) (n 1))
  | "keeps segments" => some (.keepsSegments (n 0) (n 1 == 1))
  | "keeps SDU" => some (.keepsSdu (n 0) (n 1 == 1))
  | "keeps in all" => some (.keepsInAll (n 0))
  | "exists" => some (.exists_ (n 0 == 1))
  | "constructs" => some (.constructs (n 0) (o.drop 4))
  | "starts" => timer.map .starts
  | "stops" => timer.map .stops
  | "runs" => timer.map (.runs · (n 1 == 1))
  | "initially" => (Quantity.all[n 0]?).map (.initially · (n 1))
  | "has" => (Quantity.all[n 0]?).map (.has · (n 1))
  | "maintains" => some (.maintains ((numbersOf o).filterMap (Quantity.all[·]?)))
  | "RETX_COUNT" => some (.retxCount (n 0) (n 1))
  | "considers" => some (.considers (n 0) (n 1) (n 2))
  | "considers not" => some (.considersNot (n 0))
  | "triggers report" => some (.triggersReport (n 0 == 1))
  | "detects loss" => some (.detectsLoss (numbersOf o))
  | "takes as inside" => (RlcWindow.all[n 0]?).map (.takesAsInside · (n 1) (n 2 == 1))
  | "window size" => (RlcWindow.all[n 0]?).map (.usesWindowSize · (n 1))
  | "performs" => (RlcFunction.all[n 0]?).map .performs
  | "counts" => let l := (numbersOf o).drop 3; some (.counts (.ofCode (n 0)) (l.take (n 2)) (l.drop (n 2)) (n 1))
  | _ => none

/-- What an event says about an entity. -/
def Act.of (entity : String) : Event → Option (Nat × Act)
  | .inside n _ node words o => if node == entity then (Act.ofWords words o).map (n, ·) else none
  | .packet p => if p.proto == "nr-rlc" then (if p.src == entity then some (p.number, .submits p.data) else if p.dst == entity then some (p.number, .receives p.data) else none) else none

/-! ## Writing well-formed PDUs (38.322 6.2.2) -/

/-- An SN or another number on this many octets, the most significant first. -/
def octets : Nat → Nat → Octets
  | 0, _ => []
  | k + 1, n => octets k (n / 256) ++ [n.toUInt8]

def SegmentKind.si : SegmentKind → Nat
  | .whole => 0
  | .firstSegment => 1
  | .lastSegment => 2
  | .middleSegment => 3

/-- The SO field, which only a last or a middle segment has. -/
def soField (k : SegmentKind) (so : Nat) : Octets := match k with
  | .lastSegment | .middleSegment => octets 2 so
  | _ => []

/-- A UMD PDU with an SN of 6 or 12 bits. For a whole SDU, `sn` and `so` are not written; `so` neither for a first segment. -/
def umdPdu (snBits : Nat) (k : SegmentKind) (sn so : Nat) (data : Octets) : Octets :=
  (if k = .whole then [0] else if snBits = 6 then octets 1 (k.si * 64 + sn) else octets 2 (k.si * 16384 + sn)) ++ soField k so ++ data

/-- An AMD PDU with an SN of 12 or 18 bits. `so` is only written for a last or a middle segment. -/
def amdPdu (snBits : Nat) (poll : Bool) (k : SegmentKind) (sn so : Nat) (data : Octets) : Octets :=
  let first := 8 + truth poll * 4 + k.si
  (if snBits = 12 then octets 2 (first * 4096 + sn) else octets 3 (first * 1048576 + sn)) ++ soField k so ++ data

def nackOctets (snBits : Nat) (n : NackSet) (more : Bool) : Octets :=
  let e := truth more * 4 + truth n.so.isSome * 2 + truth n.range.isSome
  (if snBits = 12 then octets 2 (n.sn * 16 + e * 2) else octets 3 (n.sn * 64 + e * 8))
    ++ (match n.so with | some (a, b) => octets 2 a ++ octets 2 b | none => []) ++ (match n.range with | some r => octets 1 r | none => [])

def nacksOctets (snBits : Nat) : List NackSet → Octets
  | [] => []
  | n :: r => nackOctets snBits n (!r.isEmpty) ++ nacksOctets snBits r

/-- A STATUS PDU with SNs of 12 or 18 bits. -/
def statusPdu (snBits ack : Nat) (nacks : List NackSet) : Octets :=
  (if snBits = 12 then octets 3 (ack * 256 + truth (!nacks.isEmpty) * 128) else octets 3 (ack * 4 + truth (!nacks.isEmpty) * 2)) ++ nacksOctets snBits nacks

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.configured { kind := .umReceiving, channel := .stch, cast := .slSrb4, sendBits := 6, receiveBits := 6, pollPdu := some 4, tRxDiscard := true }, .upperLayersUnseen,
    .establishmentAsked, .reestablishmentAsked, .releaseAsked, .sduFromAbove 70000 [1, 2, 3] true, .discardAsked 3, .retransmissionTimeMet 3, .pollingTimeMet 3, .becomesCritical 3, .reportingThresholdMet 3 2,
    .retxCountResetAsked 3, .opportunity 300, .receives [1, 2], .expires .rxDiscard, .submits [8], .delivers [], .indicatesDelivery 4] : List Act),
    Act.of "e" (say 5 0 "e" a) = some (5, a) := by decide +kernel
example : ∀ a ∈ ([.indicatesMaxRetransmission, .carries 1 2 3,
    .meantAsStatus, .requestsReport true, .throughLogicalChannel 4, .throughRlcChannel 5, .places, .discards, .dropsOctets 1 2, .keepsSegments 9 true, .keepsSdu 9 false, .keepsInAll 0,
    .exists_ true, .constructs 3 [1, 2, 3, 4, 5], .starts .reassembly, .stops .statusProhibit, .runs .pollRetransmit false] : List Act),
    Act.of "e" (say 5 0 "e" a) = some (5, a) := by decide +kernel
example : ∀ a ∈ ([.initially .rxNext 4, .has .rxTimerTrigger 262143, .maintains [.txNext, .pollSn], .retxCount 7 2, .considers 7 0 5, .considersNot 7, .triggersReport true,
    .detectsLoss [4, 5], .takesAsInside .receiving 4095 false, .usesWindowSize .reassembly 32, .performs .resegmentation, .counts (.delayStatusThreshold 2) [1, 2, 3] [4] 5] : List Act),
    Act.of "e" (say 5 0 "e" a) = some (5, a) := by decide +kernel

end FiveG.NrRlc
