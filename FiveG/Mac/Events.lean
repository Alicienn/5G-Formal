import FiveG.Nas.Events

/-! What can happen to a MAC entity of a UE (38.321), and how to write it down. Every rule about NR MAC reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. Each event concerns **one MAC entity** of a UE, given by the name of the node: any name that stands for one entity only, such as `"UE MAC"`, or `"UE MCG"` and `"UE SCG"`.
Say `holds _ _ node macEntity` first: a node without it is never judged.

    holds 1 0 "UE MAC" macEntity,
    holds 2 0 "UE MAC" (cell spCell "PCell"),
    holds 3 0 "UE MAC" (raFor bySelf),
    happens 4 10 "UE MAC" raTriggered,
    does 5 10 "UE MAC" (initiates "PCell"),
    does 6 10 "UE MAC" (flushes msg3Buffer),
    does 7 10 "UE MAC" (sets preambleTransmissionCounter 1),

There are six things to say, the words of `FiveG/Nas/Events.lean`:
* `happens`: a **cause**. Something reaches the entity or starts in it: the physical layer gives a PDCCH, a transport block or a notification, upper layers ask or indicate something, a timer expires, a procedure is triggered.
* `does`: a **deed**, done because of the last cause. `omits`: it did *not* do it, and somebody checked.
* `holds`: a **fact**, true from now on: what RRC configured, what was measured, what the procedure was initiated for. `ceases`: false from now on.
* `settles`: the entity has had all the time it needs.

`number` increases from event to event. `time` is in microseconds and counts only where a rule says so: a backoff time.

## Order

Facts are written before the cause for which they matter. **Deeds are written after their cause, in the order in which the entity does them, and before the next cause.**
One cause may lead to a long chain of deeds: a Random Access procedure that is triggered is initialized, then its resources are selected, then its preamble is transmitted, all under the same cause. A deed done later, such as a resource selection after a backoff time, still belongs to the last cause; give it its own time.

## What is not written

* **What the entity gives out is complete**: instructions to the physical layer (`instructs`), indications to upper layers, to lower layers and to the Multiplexing and assembly entity (`indicates`), notifications to RRC, uplink transmissions (`transmits`). Not written, not done.
* **All other deeds are optional**: variables, timers, buffers, selections, what the entity considers. What is not written is unknown, and no rule is judged on it; `omits` says that it was not done.
* **Facts are complete**: what is not said to hold is false or not configured. A number that is not given is unknown.

## Units

Powers, levels, thresholds and offsets are whole numbers of hundredths of a dB, or of a dBm for an absolute level or power: −110 dBm is `-11000`, a step of 2 dB is `200`.
A backoff (PREAMBLE_BACKOFF, a backoff time) is in microseconds, like `time`; SCALING_FACTOR_BI is in hundredths: 1 is `100`, 0.25 is `25`. A Timing Advance Command is its value as the MAC CE or the RAR gives it.

## What the entity remembers

`Memory` is what is known of the entity after each event. A fact replaces the one with the same name about the same thing; `sets` gives a variable its value, `discards` takes it away; `starts`, `stops`, `expires` and `considersExpired` say whether a timer runs; `stores` and `flushes` fill and empty a buffer.
The indications of UL synchronization and of its loss are remembered as facts (`syncLost`, `lostBySatellite`), and the last PDCCH received, so that a MAC PDU after it is known for which RNTI it came. `initiates` begins a Random Access procedure: what the entity selected, applied and considered for the procedure before is forgotten, and so are its transmissions. A procedure ends when the entity considers it completed, successfully or not.
Nothing else changes the memory.

## Extending it

An act is a verb and names, not a constructor of a closed list. The other procedures of clause 5 add names of facts, causes, deeds, variables, timers and buffers, here at the end or in a file of their own, and change none of those that exist.
-/
namespace FiveG.Mac
open FiveG.NrRlc (Octets octets)
open FiveG.Nas (Saying letters word)

/-- One thing that can be said of a MAC entity: a cause, a deed or a fact. `verb`: what it is; `name`: of what, in the words of the text; `value`: which one of several, such as `2-stepRA`;
`about`: the cell, TAG, carrier, set of resources or configuration concerned; `numbers`: values, such as a counter or a threshold.
From: none, it is the form of everything that this vocabulary says
Differs: FiveG.Nas.Act, the acts of NAS carry an access and octets where those of MAC carry numbers and the thing they are about; FiveG.NrRlc.Act, the closed list of what an RLC entity does, where this is open to other procedures; FiveG.Ngap.Act, what happens in a node about PDU sessions and QoS flows -/
structure Act where
  verb : String
  name : String := ""
  value : String := ""
  about : String := ""
  numbers : List Int := []
deriving DecidableEq

/-- The first number, if any. -/
def Act.num (a : Act) : Option Int := a.numbers.head?
def Act.of (a : Act) (thing : String) : Act := { a with about := thing }

/-! ## Acts as events

In a capture, an act is a line with `inside` as protocol, the entity as source, the verb as destination, and as payload: the place of the saying in `Saying.all`, the name, the value and `about`, each as its length on one octet and its ASCII characters,
then each number as a sign octet (1 for a negative one) and four octets, the most significant first. -/

def text (s : String) : Octets := s.length.toUInt8 :: letters s
def int4 (n : Int) : Octets := (if n < 0 then 1 else 0) :: octets 4 n.natAbs
def Act.payload (a : Act) (s : Saying) : Octets := (Saying.all.idxOf s).toUInt8 :: text a.name ++ text a.value ++ text a.about ++ a.numbers.flatMap int4

def say (s : Saying) (number time : Nat) (node : String) (a : Act) : Event := .inside number time node a.verb (a.payload s)
def happens := say .cause
def does := say .deed
def omits := say .omission
def holds := say .fact
def ceases := say .noFact
def settles (number time : Nat) (node : String) : Event := say .settled number time node { verb := "settles" }

/-- Several things said of one entity in a row, numbered from `first`. The time is the number. -/
def story (first : Nat) (node : String) (l : List (Saying × Act)) : List Event := l.zipIdx.map fun ((s, a), i) => say s (first + i) (first + i) node a

def readText (o : Octets) : String × Octets := match o with
  | n :: r => (word (r.take n.toNat), r.drop n.toNat)
  | [] => ("", [])
/-- `fuel` is any number not below the number of octets. -/
def readInts : Nat → Octets → List Int
  | 0, _ => []
  | f + 1, s :: a :: b :: c :: d :: r => let v : Int := (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat : Nat); (if s == 1 then -v else v) :: readInts f r
  | _, _ => []
def Act.read (verb : String) (o : Octets) : Option (Saying × Act) := match o with
  | s :: r => (Saying.all[s.toNat]?).map fun sy =>
    let (n, r) := readText r; let (v, r) := readText r; let (ab, r) := readText r
    (sy, ⟨verb, n, v, ab, readInts r.length r⟩)
  | [] => none

/-! ## Facts

`holds` and `ceases` say them. A fact is about something (`about`): a cell, a TAG, a carrier, a set of Random Access resources, a configuration. -/

def fact (name : String) (value : String := "") (about : String := "") : Act := { verb := "is", name, value, about }
/-- The node is a MAC entity of a UE. -/
def macEntity := fact "a MAC entity of a UE"

/-- RRC configured this parameter, with these values when it has some. `about`: where, such as `BeamFailureRecoveryConfig`, a carrier or a set of Random Access resources; empty when there is only one. -/
def configured (parameter : String) (values : List Int := []) (about : String := "") : Act := { verb := "is configured with", name := parameter, about, numbers := values }
/-- A value that the entity knows from below, or from another specification: the RSRP of the downlink pathloss reference, a pathloss, PCMAX,f,c of a carrier, a size. -/
def known (quantity : String) (value : Int) (about : String := "") : Act := { verb := "knows", name := quantity, about, numbers := [value] }

/-! ### Cells, carriers and TAGs -/

/-- What a cell is to the entity: `spCell`, `sCell`, `ltmCandidate`. A CLTM candidate cell is an LTM candidate cell with the fact `cltmCandidate`. -/
def cell (kind : String) (c : String) : Act := fact "a cell" kind c
def spCell := "the SpCell"
def sCell := "an SCell"
def ltmCandidate := "an LTM candidate cell"
def cltmCandidate (c : String) : Act := fact "a CLTM candidate cell" "" c
/-- The cell belongs to a non-terrestrial network. -/
def nonTerrestrial (c : String) : Act := fact "on a non-terrestrial network" "" c
/-- The cell is configured with supplementary uplink. -/
def withSul (c : String) : Act := fact "configured with supplementary uplink" "" c
/-- pusch-Config is configured for this carrier of the cell (`nul` or `sul`). -/
def withPusch (c : String) (carrier : String) : Act := fact "configured with pusch-Config" carrier c
def nul := "NUL"
def sul := "SUL"
/-- The cell belongs to this TAG. A cell configured with two TAGs belongs to two. -/
def inTag (c tag : String) : Act := fact "in the TAG" tag c
/-- The TAG is a PTAG, the TAG of the SpCell; otherwise an STAG. -/
def ptag (tag : String) : Act := fact "a PTAG" "" tag
/-- The SpCell is configured with two PTAGs. -/
def twoPtags := fact "configured with two PTAGs"
/-- An NTA is maintained with the TAG. -/
def ntaMaintained (tag : String) : Act := fact "maintaining an NTA" "" tag
/-- The CLTM candidate cell is configured with two TAGs; `tag2` names the TAG with ID tag2-Id. -/
def cltmTwoTags (c : String) : Act := fact "configured with two TAGs for CLTM" "" c

/-! ### What the procedure is for

A Random Access procedure is initiated by a PDCCH order, by the MAC entity itself or by RRC, for an event. Say each of these with `raFor` before the cause that triggers it, and `ceases` once they no longer hold. -/

def raFor (purpose : String) : Act := fact "Random Access initiated" purpose
def byPdcchOrder := "by a PDCCH order"
def bySelf := "by the MAC entity itself"
def byRrc := "by RRC"
def forSiRequest := "for SI request"
def forSib1Request := "for SIB1 request"
/-- Beam failure recovery of the SpCell. `forBeamFailureRecovery` also holds for it. -/
def forSpCellBfr := "for SpCell beam failure recovery"
/-- Beam failure recovery of any serving cell. -/
def forBeamFailureRecovery := "for beam failure recovery"
def forBothBfdSets := "for beam failure recovery of both BFD-RS sets of SpCell"
def forSdtBfr := "for SDT beam failure recovery"
def forReconfigurationWithSync := "for reconfiguration with sync"
/-- Recovery using an LTM candidate configuration (38.331 5.3.7.3). -/
def forLtmRecovery := "for recovery using an LTM candidate configuration"
def forScgActivation := "for SCG activation"
def forLtmCellSwitch := "for LTM cell switch"
def forDapsHandover := "for DAPS handover"
def forCcch := "for the CCCH logical channel"
def forMoSdt := "for RA-SDT by MO-SDT"
/-- A PDCCH order for an LTM candidate cell. -/
def forLtmCandidate := "by a PDCCH order for an LTM candidate cell"

/-- Contention-free Random Access Resources were explicitly provided for the procedure, here: `byPdcch`, `inLtmSwitch`, `inDedicated`, `inBfrConfig`. -/
def contentionFree (where_ : String) : Act := fact "contention-free resources provided" where_
def byPdcch := "by PDCCH"
def inLtmSwitch := "in the (Enhanced) LTM Cell Switch Command MAC CE"
def inDedicated := "in rach-ConfigDedicated"
def inBfrConfig := "in BeamFailureRecoveryConfig"
/-- Contention-free resources of rach-ConfigDedicated for 4-step RA type are associated with SSBs, or with CSI-RSs; those for 2-step RA type with SSBs. -/
def cfreeSsbs := fact "contention-free resources associated with SSBs in rach-ConfigDedicated"
def cfreeCsiRss := fact "contention-free resources associated with CSI-RSs in rach-ConfigDedicated"
def cfreeTwoStep := fact "contention-free resources for 2-step RA type in rach-ConfigDedicated"
/-- cfra-TwoStep is configured for the selected carrier. -/
def cfraTwoStep := fact "cfra-TwoStep configured"
/-- Random Access Resources for SI request, or for SIB1 request, were provided by RRC. -/
def siResources := fact "Random Access resources for SI request provided"
def sib1Resources := fact "Random Access resources for SIB1 request provided"
/-- Random Access Resources associated with Msg1 repetition for SI request, with a Msg1 repetition number, were provided. -/
def siRepetitionResources := fact "Random Access resources with Msg1 repetition for SI request provided"
/-- The contention-free resources for beam failure recovery request were provided for the SSBs and CSI-RSs of candidateBeamRSList. -/
def bfrResources := fact "contention-free resources for beam failure recovery request provided"
/-- The contention-free resources for beam failure recovery request for 4-step RA type were explicitly provided by RRC for the BWP selected. -/
def bfrResourcesForBwp := fact "contention-free resources for beam failure recovery request provided for the BWP"
/-- The carrier to use was explicitly signalled; `value`: which. -/
def signalledCarrier (c : String) : Act := fact "carrier explicitly signalled" c

/-- What the PDCCH order of the procedure says: `ra-PreambleIndex`, `SSB`, `PRACH mask index`, `UL/SUL indicator` (0 NUL, 1 SUL), `RACH occasion indicator`, `PRACH association indicator`, and for an LTM candidate cell
`initial transmission` (1 initial, 0 re-transmission). Each is `orderSays field n`. The cell of the order is the `about` of `initiates`. -/
def orderSays (field : String) (n : Int) : Act := { verb := "is ordered", name := field, numbers := [n] }

/-! ### What upper layers provided -/

/-- (e)RedCap is applicable: `redCap`, `eRedCap`. -/
def applicable (feature : String) : Act := fact "applicable" feature
def redCap := "RedCap"
def eRedCap := "eRedCap"
/-- Upper layers provided this NSAG-ID, this Access Identity. -/
def providedNsag (id : Int) : Act := { verb := "is provided with", name := "NSAG-ID", numbers := [id] }
def providedAccessIdentity (id : Int) : Act := { verb := "is provided with", name := "Access Identity", numbers := [id] }

/-! ### Ongoing procedures -/

def cgSdtOngoing := fact "in an ongoing CG-SDT procedure"
def posSrsOngoing := fact "in an ongoing Positioning SRS transmission in RRC_INACTIVE"
def srsValidityArea := fact "configured with an SRS positioning validity area"
def rachLessCltmOngoing := fact "in an ongoing RACH-less CLTM cell switch"
def mayStopForTiming := fact "beyond the maximum uplink transmission timing difference"

/-! ## Causes -/

/-- A Random Access procedure is triggered, for what the facts `raFor` say. -/
def raTriggered : Act := { verb := "is triggered", name := "Random Access procedure" }
/-- A timer expires. `about`: the TAG, the cell or the configuration it belongs to. -/
def expires (timer : String) (about : String := "") : Act := { verb := "expires", name := timer, about }
/-- Lower layers notify something: `suspendRamping`, `lbtFailure` (for the last transmission of a preamble or of an MSGA preamble), `largeBandwidth` (an eRedCap UE cannot receive the PDSCH that the PDCCH schedules). -/
def notified (what : String) : Act := { verb := "is notified by lower layers", name := what }
def suspendRamping := "suspending power ramping counter"
def lbtFailure := "LBT failure"
def largeBandwidth := "PDSCH larger than the UE can receive or process"

/-- A PDCCH transmission is received, addressed to this RNTI (`cRnti`, `raRnti`, `msgbRnti`, `tcRnti`), on this cell. `space`: `recoverySpace` when it is on the search space of recoverySearchSpaceId.
What it carries, as numbers: 1 if it has a UL grant for a new transmission, 1 if it is a downlink assignment that is valid and whose TB is decoded, 1 if it has a UL grant for a Msg3 retransmission. -/
def pdcch (rnti : String) (c : String) (newUplink assignment msg3Retx : Bool := false) (space : String := "") : Act :=
  { verb := "receives a PDCCH", name := rnti, value := space, about := c, numbers := [if newUplink then 1 else 0, if assignment then 1 else 0, if msg3Retx then 1 else 0] }
def cRnti := "C-RNTI"
def raRnti := "RA-RNTI"
def msgbRnti := "MSGB-RNTI"
def tcRnti := "TEMPORARY_C-RNTI"
def recoverySpace := "recoverySearchSpaceId"

/-- A Random Access Response, an MSGB or a MAC PDU received after a PDCCH, as a list of MAC subPDUs. Each subPDU is four numbers: its kind, and three values.
* `0, BI, 0, 0`: Backoff Indicator. `1, RAPID, 0, 0`: RAPID only. `2, RAPID, TEMPORARY_C-RNTI, TAC`: a MAC RAR.
* `3, RAPID, TEMPORARY_C-RNTI, TAC`: a fallbackRAR. `4, identity, C-RNTI, TAC`: a successRAR, with its UE Contention Resolution Identity.
* `5, identity, 0, 0`: a UE Contention Resolution Identity MAC CE. `6, TAC, PTAG, 0`: an Absolute Timing Advance Command MAC CE.
`tag`: the TAG that a RAR or an MSGB indicates for its Timing Advance Command, when the cell has two TAGs.
The identities and the CCCH SDUs (`ccchSdu`) are compared as numbers: any numbering of the CCCH SDUs will do. -/
def receivesPdu (subPdus : List Int) (tag : String := "") : Act := { verb := "receives a MAC PDU", about := tag, numbers := subPdus }

/-- A MAC CE received in a MAC PDU, with its values: `taCommand` (TAC, about the TAG), `ltmSwitch` (its Timing Advance Command; 4095 is FFF), `ltmCandidateTa` (TA, about the cell, value the TAG). -/
def receivesCe (ce : String) (values : List Int) (about : String := "") (value : String := "") : Act := { verb := "receives the MAC CE", name := ce, value, about, numbers := values }
def taCommand := "Timing Advance Command"
def ltmSwitch := "(Enhanced) LTM Cell Switch Command"
def ltmCandidateTa := "LTM Candidate Timing Advance Command"

/-- Upper layers give an indication or an instruction, such as `startTimer timeAlignmentTimer`, about a TAG when it has one. -/
def fromUpper (what : String) (about : String := "") : Act := { verb := "is told by upper layers", name := what, about }
def startTimer (t : String) : String := "start " ++ t
def stopTimer (t : String) : String := "stop " ++ t
def ulSync := "uplink synchronization"
def ulSyncLoss := "uplink synchronization loss"
def ulSyncLossSatellite := "uplink synchronization loss due to satellite switch with re-synchronization"
def cltmReleased := "CLTM candidate configuration released"
/-- The entity is configured with rach-LessHO, with this targetNTA. -/
def rachLessHo (target : Int) : Act := { verb := "is configured with rach-LessHO", numbers := [target] }
/-- A conditional LTM cell switch procedure is triggered for this CLTM candidate cell, or indicated by upper layers. `value`: the TAG of the selected SSB or CSI-RS when the cell has two. -/
def cltmSwitch (c : String) (tag : String := "") : Act := { verb := "is triggered", name := "conditional LTM cell switch", about := c, value := tag }
/-- The entity stops uplink transmissions of a cell, or of the STAG of a cell with two TAGs, because the maximum uplink transmission timing difference is exceeded. -/
def stopsForTiming (c : String) (tag : String := "") : Act := { verb := "stops uplink transmissions for timing difference", about := c, value := tag }
/-- The entity measured the Timing Advance (38.321 5.18.35). A fact. -/
def taMeasured := fact "in possession of a measured Timing Advance"
/-- What the entity remembers of the indications of upper layers about UL synchronization: lost on a Serving Cell, and lost by a satellite switch with re-synchronization. -/
def syncLost (c : String) : Act := fact "without uplink synchronization" "" c
def lostBySatellite : Act := fact "after uplink synchronization loss due to satellite switch"

/-! ## Deeds -/

/-- It initiates a Random Access procedure on this cell, or for this LTM candidate cell. -/
def initiates (c : String) : Act := { verb := "initiates", name := "Random Access procedure", about := c }
/-- It keeps the ongoing procedure and does not initialize another one for the trigger. -/
def keepsOngoing : Act := { verb := "keeps", name := "Random Access procedure" }
/-- It gives a variable this value. -/
def sets (var : String) (n : Int) (about : String := "") : Act := { verb := "sets", name := var, about, numbers := [n] }
/-- It gives an enumerated variable this value: `setsTo raType twoStep`. -/
def setsTo (var : String) (value : String) : Act := { verb := "sets", name := var, value }
/-- PREAMBLE_INDEX takes this value; `contentionBased`: the MAC entity selected it among the contention-based Random Access Preambles. -/
def cbPreamble := "contention-based"
def setsIndex (n : Int) (contentionBased : Bool) : Act := { verb := "sets", name := "PREAMBLE_INDEX", value := if contentionBased then cbPreamble else "", numbers := [n] }
def discards (thing : String) : Act := { verb := "discards", name := thing }
/-- It selects something: `carrier`, `ssb` or `csiRs` with its index, `resourceSet` with the name of the set, `preambleGroup`, `prachOccasion` with the name of the occasion, `backoffTime` in ms. -/
def selects (what : String) (value : String := "") (numbers : List Int := []) : Act := { verb := "selects", name := what, value, numbers }
/-- It applies a parameter, with its value, from this configuration. -/
def applies (parameter : String) (values : List Int) (from_ : String := "") : Act := { verb := "applies", name := parameter, about := from_, numbers := values }
/-- It considers something: a procedure completed, a reception successful, a set of resources not available... -/
def considers (thing : String) (verdict : String) (about : String := "") (numbers : List Int := []) : Act := { verb := "considers", name := thing, value := verdict, about, numbers }
def starts (timer : String) (about : String := "") (how : String := "") : Act := { verb := "starts", name := timer, about, value := how }
def stops (timer : String) (about : String := "") : Act := { verb := "stops", name := timer, about }
/-- It considers a timer as expired. -/
def considersExpired (timer : String) (about : String := "") : Act := { verb := "considers as expired", name := timer, about }
def flushes (buffer : String) (about : String := "") : Act := { verb := "flushes", name := buffer, about }
/-- It stores a MAC PDU in a buffer; `value`: where it comes from, `fromMux` or `fromMsgABuffer`. -/
def stores (buffer : String) (source : String) : Act := { verb := "stores", name := buffer, value := source }
def fromMux := "from the Multiplexing and assembly entity"
def fromMsgABuffer := "from the MSGA buffer"
/-- It performs a procedure that another clause describes, named by its clause: `performs "5.1.2"`. -/
def performs (clause : String) : Act := { verb := "performs", name := clause }
/-- It instructs the physical layer. -/
def instructs (what : String) (about : String := "") (numbers : List Int := []) : Act := { verb := "instructs the physical layer", name := what, about, numbers }
/-- It indicates something to someone: `upper`, `lower`, `mux` (the Multiplexing and assembly entity, for the next uplink transmission), `rrc` (a notification to release something). -/
def indicates (to_ : String) (what : String) (about : String := "") (numbers : List Int := []) : Act := { verb := "indicates", value := to_, name := what, about, numbers }
def upper := FiveG.Nas.upperLayers
def lower := "lower layers"
def mux := "the Multiplexing and assembly entity"
def rrc := "RRC"
/-- It monitors the PDCCH: `name` says for what. -/
def monitors (what : String) (c : String := "") : Act := { verb := "monitors", name := what, about := c }
/-- It delivers the UL grant and the associated HARQ information to the HARQ entity. -/
def deliversGrant : Act := { verb := "delivers to the HARQ entity", name := "UL grant and HARQ information" }
def ignores (what : String) : Act := { verb := "ignores", name := what }
def clears (what : String) (about : String := "") : Act := { verb := "clears", name := what, about }
def maintainsNta (tag : String) : Act := { verb := "maintains", name := "NTA", about := tag }
/-- It performs an uplink transmission: `name` says what (`preambleTx`, `msgATx`, `pusch`, `pucch`, `srs`, `reportIndication`), `about` on which cell; `value` names the TAG of the TCI state used, if any. -/
def transmits (what : String) (c : String) (tag : String := "") : Act := { verb := "transmits", name := what, about := c, value := tag }
def allowsUplink (c : String) : Act := { verb := "allows uplink transmission", about := c }
def finishesDemultiplexing : Act := { verb := "finishes", name := "disassembly and demultiplexing" }
/-- It delays the next Random Access transmission until a PDCCH order with the same ra-PreambleIndex, mask index and UL/SUL indicator. -/
def delaysTransmission : Act := { verb := "delays", name := "Random Access transmission" }
/-- It stores a TA value for a CLTM candidate cell (`value`: the TAG, if two), or releases the stored one. -/
def storesTa (c : String) (ta : Int) (tag : String := "") : Act := { verb := "stores the TA value", about := c, value := tag, numbers := [ta] }
def releasesTa (c : String) : Act := { verb := "releases the stored TA value", about := c }
/-- It sends HARQ feedback for what it just received. -/
def sendsHarqFeedback : Act := { verb := "sends HARQ feedback" }
/-- It considers this Random Access procedure the same as the ongoing one. -/
def sameProcedure := "the same Random Access procedure as the ongoing one"

/-! ### Names of variables, timers, buffers, things -/

def preambleIndex := "PREAMBLE_INDEX"
def preambleTransmissionCounter := "PREAMBLE_TRANSMISSION_COUNTER"
def rampingCounter := "PREAMBLE_POWER_RAMPING_COUNTER"
def rampingStep := "PREAMBLE_POWER_RAMPING_STEP"
def targetPower := "PREAMBLE_RECEIVED_TARGET_POWER"
def preambleBackoff := "PREAMBLE_BACKOFF"
def pcmax := "PCMAX"
def scalingFactorBi := "SCALING_FACTOR_BI"
def temporaryCRnti := tcRnti
def raType := "RA_TYPE"
def powerOffset2Step := "POWER_OFFSET_2STEP_RA"
def msgARampingStep := "MSGA_PREAMBLE_POWER_RAMPING_STEP"
def roType := "RO_TYPE"
def powerOffsetRoType := "POWER_OFFSET_RO_TYPE"
def previousRoTypeStep := "PREVIOUS_RO_TYPE_PREAMBLE_POWER_RAMPING_STEP"
def deltaPreamble := "DELTA_PREAMBLE"
def cRntiVariable := cRnti
def nta := "NTA"
def twoStep := "2-stepRA"
def fourStep := "4-stepRA"
def firstRo := "1st-RO"
def secondRo := "2nd-RO"

def msg3Buffer := "Msg3 buffer"
def msgABuffer := "MSGA buffer"
/-- The HARQ buffer used for the MAC PDU of the Msg3 buffer, or of the MSGA buffer; all HARQ buffers, of all serving cells or of one. -/
def msg3Harq := "HARQ buffer of the Msg3 buffer"
def msgAHarq := "HARQ buffer of the MSGA buffer"
def allHarq := "all HARQ buffers"

def raResponseWindow := "ra-ResponseWindow"
def msgBResponseWindow := "msgB-ResponseWindow"
def contentionResolutionTimer := "ra-ContentionResolutionTimer"
def beamFailureRecoveryTimer := "beamFailureRecoveryTimer"
def timeAlignmentTimer := "timeAlignmentTimer"
def cgSdtTimer := "cg-SDT-TimeAlignmentTimer"
def posSrsTimer := "inactivePosSRS-TimeAlignmentTimer"
def posSrsAreaTimer := "inactivePosSRS-ValidityAreaTAT"
def ltmTimer := "ltm-TimeAlignmentTimer"
def ltmTimerTag2 := "ltm-TimeAlignmentTimerTag2"

def carrier := "carrier"
def ssb := "SSB"
def csiRs := "CSI-RS"
def resourceSet := "set of Random Access resources"
def preambleGroup := "Random Access Preambles group"
def prachOccasion := "PRACH occasion"
def backoffTime := "backoff time"

def preambleTx := "Random Access Preamble"
def msgATx := "MSGA"
def pusch := "PUSCH"
def pucch := "PUCCH"
def srs := "SRS"
def reportIndication := "UE Initiated Report Indication"

def raProcedure := "Random Access procedure"
def rarReception := "Random Access Response reception"
def contentionResolution := "Contention Resolution"
def successfully := "successfully completed"
def unsuccessfully := "unsuccessfully completed"
def successful := FiveG.Nas.successful
def notSuccessful := "not successful"

def transmitPreambleName := "transmit the Random Access Preamble"
def transmitMsgAName := "transmit the MSGA"

/-! ## What is known of an entity -/

/-- One preamble, or MSGA, that the entity instructed the physical layer to transmit in the current procedure. `beam`: the SSB or CSI-RS selected then, as `selects` says it (`ssb` or `csiRs` with its index).
`cell`: where. `index`: PREAMBLE_INDEX. `contentionBased`: the preamble was selected among the contention-based ones. `ramping`: PREAMBLE_POWER_RAMPING_COUNTER then.
`lbtFailed`, `suspended`: lower layers notified an LBT failure for it, or the suspension of the power ramping counter, before the next one.
From: 38.321 5.1.3, 38.321 5.1.3a
Differs: FiveG.Pfcp.Sending, what a PFCP sender knows when it fills in a SEID -/
structure Sending where
  msgA : Bool
  beam : Option Act
  cell : String
  index : Option Int
  contentionBased : Bool
  ramping : Option Int
  lbtFailed : Bool := false
  suspended : Bool := false
deriving DecidableEq

/-- What is known of a MAC entity. `facts`: what holds. `values`: the variables, by their last `sets`. `procedure`: what was selected, applied, considered and stored since the Random Access procedure began, the last first.
`timers`: those that run, each with what it is about. `buffers`: those that hold a MAC PDU. `ongoing`: a Random Access procedure is ongoing, on `raCell`. `sent`: its transmissions, the last first.
`rars`: how many Random Access Responses it considered successful in this procedure. `group`: the Random Access Preambles group selected in it, and `firstGroup` the one of the last transmission before the first successful Random Access Response, which gave the first Msg3.
`tatPending`: the TAGs of the Timing Advance Commands that the entity processed from a Random Access Response or an MSGB after a contention-based preamble while their timeAlignmentTimer did not run, with NTA before, until the procedure is initiated again.
`previous`: the last transmission of a preamble, in this procedure or an earlier one. `lastPdcch`: the last PDCCH received. `retxSinceCr`: a PDCCH addressed to TEMPORARY_C-RNTI with a UL grant for a Msg3 retransmission came since ra-ContentionResolutionTimer last started.
From: none, it is the memory of the reader of a course of events -/
structure Memory where
  facts : List Act := []
  values : List Act := []
  procedure : List Act := []
  timers : List (String × String) := []
  buffers : List String := []
  ongoing : Bool := false
  raCell : String := ""
  sent : List Sending := []
  rars : Nat := 0
  group : Option String := none
  firstGroup : Option String := none
  tatPending : List (String × Option Int) := []
  previous : Option Sending := none
  lastPdcch : Option Act := none
  retxSinceCr : Bool := false

namespace Memory

/-- The fact with this name about this thing. -/
def get (m : Memory) (verb name : String) (about : String := "") : Option Act := m.facts.find? fun f => f.verb == verb && f.name == name && f.about == about
def is (m : Memory) (a : Act) : Bool := m.facts.any fun f => f.verb == a.verb && f.name == a.name && f.about == a.about && f.value == a.value
def isFor (m : Memory) (purpose : String) : Bool := m.is (raFor purpose)
/-- What RRC configured, if it did. -/
def config (m : Memory) (parameter : String) (about : String := "") : Option Act := m.get "is configured with" parameter about
def has (m : Memory) (parameter : String) (about : String := "") : Bool := (m.config parameter about).isSome
def param (m : Memory) (parameter : String) (about : String := "") : Option Int := (m.config parameter about).bind (·.num)
def knows (m : Memory) (quantity : String) (about : String := "") : Option Int := (m.get "knows" quantity about).bind (·.num)
def ordered (m : Memory) (field : String) : Option Int := (m.get "is ordered" field).bind (·.num)
/-- The values that a variable took in the procedure, the last first. -/
def took (m : Memory) (var : String) : List Act := m.procedure.filter fun a => a.verb == "sets" && a.name == var
/-- The last value of a variable. -/
def value (m : Memory) (var : String) (about : String := "") : Option Act := m.values.find? fun a => a.name == var && a.about == about
def number (m : Memory) (var : String) (about : String := "") : Option Int := (m.value var about).bind (·.num)
def word (m : Memory) (var : String) : Option String := (m.value var).map (·.value)
/-- The last thing of this kind selected, applied or considered in the procedure. -/
def chosen (m : Memory) (verb name : String) : Option Act := m.procedure.find? fun a => a.verb == verb && a.name == name
def selected (m : Memory) (what : String) : Option Act := m.chosen "selects" what
def considered (m : Memory) (thing : String) (about : String := "") : Option String := (m.procedure.find? fun a => a.verb == "considers" && a.name == thing && a.about == about).map (·.value)
def runs (m : Memory) (timer : String) (about : String := "") : Bool := m.timers.contains (timer, about)
def holds (m : Memory) (buffer : String) : Bool := m.buffers.contains buffer
/-- The SSB or CSI-RS selected last in the procedure. -/
def beam (m : Memory) : Option Act := m.procedure.find? fun a => a.verb == "selects" && (a.name == ssb || a.name == csiRs)
def cellIs (m : Memory) (kind c : String) : Bool := m.is (cell kind c)
def tagsOf (m : Memory) (c : String) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == "in the TAG" && f.about == c).map (·.value)
def isPtag (m : Memory) (tag : String) : Bool := m.is (ptag tag)

def put (m : Memory) (a : Act) : Memory := { m with facts := a :: m.facts.filter fun f => !(f.verb == a.verb && f.name == a.name && f.about == a.about && (a.name != "Random Access initiated" && a.name != "contention-free resources provided" && a.name != "a cell" && a.name != "in the TAG" || f.value == a.value)) }
def drop (m : Memory) (a : Act) : Memory := { m with facts := m.facts.filter fun f => !(f.verb == a.verb && f.name == a.name && f.about == a.about && (a.value == "" || f.value == a.value)) }
def setTimer (m : Memory) (t about : String) (on : Bool) : Memory := { m with timers := if on then (if m.timers.contains (t, about) then m.timers else (t, about) :: m.timers) else m.timers.filter (· != (t, about)) }
def remember (m : Memory) (a : Act) : Memory := { m with procedure := a :: m.procedure }
def lastSent (m : Memory) : Option Sending := m.sent.head?
def markLast (m : Memory) (f : Sending → Sending) : Memory := { m with sent := match m.sent with | s :: r => f s :: r | [] => [] }

/-- What a cause does. -/
def afterCause (m : Memory) (a : Act) : Memory :=
  if a.verb == "receives a PDCCH" then { m with lastPdcch := some a, retxSinceCr := m.retxSinceCr || (a.name == tcRnti && a.numbers.getD 2 0 == 1) }
  else if a.verb == "is told by upper layers" && (a.name == ulSyncLoss || a.name == ulSyncLossSatellite) then
    let m := m.put (syncLost a.about)
    if a.name == ulSyncLossSatellite then m.put lostBySatellite else m
  else if a.verb == "is told by upper layers" && a.name == ulSync then (m.drop (syncLost a.about)).drop lostBySatellite
  else if a.verb == "expires" then m.setTimer a.name a.about false
  else if a.verb == "is notified by lower layers" then
    let f : Sending → Sending := if a.name == lbtFailure then ({ · with lbtFailed := true }) else if a.name == suspendRamping then ({ · with suspended := true }) else id
    { m.markLast f with previous := m.previous.map f }
  else m

/-- What a deed does. -/
def afterDeed (m : Memory) (a : Act) : Memory :=
  if a.verb == "sets" then { m.remember a with values := a :: m.values.filter fun v => !(v.name == a.name && v.about == a.about) }
  else if a.verb == "discards" then { m with values := m.values.filter (·.name != a.name) }
  else if a.verb == "starts" then { m.setTimer a.name a.about true with retxSinceCr := if a.name == contentionResolutionTimer then false else m.retxSinceCr }
  else if a.verb == "stops" || a.verb == "considers as expired" then m.setTimer a.name a.about false
  else if a.verb == "flushes" then { m with buffers := m.buffers.filter (· != a.name) }
  else if a.verb == "stores" then { m.remember a with buffers := if m.buffers.contains a.name then m.buffers else a.name :: m.buffers }
  else if a.verb == "initiates" then { m with ongoing := true, raCell := a.about, procedure := [], sent := [], rars := 0, group := none, firstGroup := none, tatPending := [] }
  else if a.verb == "selects" then
    let m := m.remember a
    if a.name == preambleGroup then { m with group := some a.value } else m
  else if a.verb == "applies" || a.verb == "indicates" then m.remember a
  else if a.verb == "processes" then
    let tag := if a.about != "" then a.about else (m.tagsOf m.raCell).headD ""
    if m.ongoing && m.lastSent.any (·.contentionBased) && !m.runs timeAlignmentTimer tag then { m.remember a with tatPending := (tag, m.number nta tag) :: m.tatPending } else m.remember a
  else if a.verb == "considers" then
    let m := m.remember a
    let m := if a.name == raProcedure && (a.value == successfully || a.value == unsuccessfully) then { m with ongoing := false } else m
    if a.name == rarReception && a.value == successful then { m with rars := m.rars + 1 } else m
  else if a.verb == "instructs the physical layer" && (a.name == transmitPreambleName || a.name == transmitMsgAName) then
    let s : Sending := {
      msgA := a.name == transmitMsgAName, beam := m.beam, cell := m.raCell, index := m.number preambleIndex,
      contentionBased := (m.value preambleIndex).any (·.value == cbPreamble), ramping := m.number rampingCounter }
    { m.remember a with sent := s :: m.sent, previous := some s, firstGroup := if m.rars == 0 then m.group else m.firstGroup }
  else m

def hear (m : Memory) (s : Saying) (a : Act) : Memory := match s with
  | .cause => m.afterCause a
  | .deed => m.afterDeed a
  | .fact => m.put a
  | .noFact => m.drop a
  | _ => m

end Memory

/-- The instruction to transmit a Random Access Preamble: on this PRACH occasion, with RA-RNTI (−1 when there is none), PREAMBLE_INDEX and PREAMBLE_RECEIVED_TARGET_POWER. -/
def transmitPreamble (occasion : String) (rnti index power : Int) : Act := instructs transmitPreambleName occasion [rnti, index, power]
/-- The instruction to transmit an MSGA: RA-RNTI, MSGB-RNTI, PREAMBLE_INDEX, PREAMBLE_RECEIVED_TARGET_POWER, msgA-PreambleReceivedTargetPower, the power ramping applied, and 1 if the PUSCH resource is used. -/
def transmitMsgA (occasion : String) (raR msgbR index power msgATarget ramp : Int) (withPusch : Bool) : Act :=
  instructs transmitMsgAName occasion [raR, msgbR, index, power, msgATarget, ramp, if withPusch then 1 else 0]

/-! ## A course of events, one step at a time -/

/-- One event about a MAC entity. `cause`: the cause in force, itself for a cause, and `causeTime` its time. `before`, `after`: what is known of the entity.
From: none, it is one step in the reading of a course of events
Differs: FiveG.Aper.Step, one line of a capture; FiveG.Nas.Step, one deed after one cause of a NAS node -/
structure Step where
  number : Nat
  time : Nat
  saying : Saying
  act : Act
  cause : Act
  causeTime : Nat
  before : Memory
  after : Memory

def Step.isDeed (s : Step) (verb : String) (name : String := "") : Bool := s.saying == .deed && s.act.verb == verb && (name == "" || s.act.name == name)

/-- The steps of one entity, after its fact `macEntity`. -/
def stepsFrom (node : String) (m : Memory) (cause : Act) (ct : Nat) (started : Bool) : List Event → List Step
  | [] => []
  | .packet _ :: es => stepsFrom node m cause ct started es
  | .inside n t nd verb o :: es => if nd != node then stepsFrom node m cause ct started es else match Act.read verb o with
    | none => stepsFrom node m cause ct started es
    | some (s, a) =>
      if !started then stepsFrom node m cause ct (s == .fact && a == macEntity) es else
      let (c, ctime) := if s == .cause then (a, t) else (cause, ct)
      let m' := m.hear s a
      ⟨n, t, s, a, c, ctime, m, m'⟩ :: stepsFrom node m' c ctime true es

/-- The entities of a course of events: the nodes said to be MAC entities. -/
def entitiesOf (es : List Event) : List String :=
  (es.filterMap fun | .inside _ _ node verb o => (if verb == macEntity.verb then (Act.read verb o).bind fun (s, a) => if s == .fact && a == macEntity then some node else none else none) | _ => none).eraseDups

/-- The situations that `f` finds in each step, knowing the steps after it, with the number of the event. -/
def scan {α : Type} (f : Step → List Step → List α) : List Step → List (Nat × α)
  | [] => []
  | s :: r => match f s r with
    | [] => scan f r
    | l => l.map (s.number, ·) ++ scan f r

/-- The same for every entity. All watches of NR MAC are written with it. -/
def look {α : Type} (f : Step → List Step → List α) (es : List Event) : List (Nat × α) := (entitiesOf es).flatMap fun e => scan f (stepsFrom e {} { verb := "" } 0 false es)

/-- The steps that follow under the same cause. -/
def sameCause (r : List Step) : List Step := r.takeWhile (·.saying != .cause)

/-- The deeds that follow under the same cause: done (`true`) or omitted (`false`). -/
def deedsAfter (r : List Step) : List (Act × Bool) := (sameCause r).filterMap fun s => if s.saying == .deed then some (s.act, true) else if s.saying == .omission then some (s.act, false) else none

/-- Whether a deed that `p` recognizes follows under the same cause: `some true` done, `some false` omitted, `none` not said. -/
def doneAfter (r : List Step) (p : Act → Bool) : Option Bool := ((deedsAfter r).find? fun (a, _) => p a).map (·.2)
/-- The first value that a deed `sets` gives to a variable under the same cause. -/
def setAfter (r : List Step) (var : String) (about : String := "") : Option Act := ((deedsAfter r).find? fun (a, d) => d && a.verb == "sets" && a.name == var && a.about == about).map (·.1)
def numberAfter (r : List Step) (var : String) (about : String := "") : Option Int := (setAfter r var about).bind (·.num)
def wordAfter (r : List Step) (var : String) : Option String := (setAfter r var).map (·.value)
/-- An act with this verb and name follows under the same cause, done. -/
def didAfter (r : List Step) (verb name : String) (about : String := "") : Bool := (deedsAfter r).any fun (a, d) => d && a.verb == verb && a.name == name && (about == "" || a.about == about)
/-- The same, done or omitted. -/
def saidAfter (r : List Step) (verb name : String) (about : String := "") : Option Bool := doneAfter r fun a => a.verb == verb && a.name == name && (about == "" || a.about == about)

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([macEntity, configured "rsrp-ThresholdSSB-SUL" [-9000] "BWP 1", sets rampingCounter 3, setsIndex 5 true, receivesPdu [2, 7, 300, -12]] : List Act),
    Act.read a.verb (a.payload .deed) = some (.deed, a) := by decide +kernel

end FiveG.Mac
