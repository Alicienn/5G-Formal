import FiveG.Mac.Alignment

/-! Words for the transfer of data of a MAC entity (38.321 5.3 to 5.6): downlink assignments, uplink grants, HARQ, logical channel prioritization, scheduling requests, the reports, PCH and BCH.
They continue `FiveG/Mac/Events.lean`: the same six sayings, the same `Memory`.

## How a course says it

* **Causes.** What the physical layer, upper layers and lower layers give: `dlAssignment`, `configuredDl`, `receivesTb`, `ulGrant`, `configuredUl`, `performed`, `harqFeedback`, `newTransmission`, `pduSent`, `srOccasion`... Each one carries in its numbers its values first, then the codes of its flags,
  names taken from a list of the cause (`tbFlags`, `grantFlags`...): `receivesTb "PCell" (harqProcess "PCell" 0) cRnti [ndiToggled, decoded]`.
* **Facts.** What RRC configured (`configured`), what the entity knows from below (`known`), and the state that the text names as a condition: an ongoing procedure, the previous grant of a HARQ process, an overlap. They hold until `ceases`.
* **Deeds.** Outputs (`indicates`, `instructs`, `transmits`, deliveries to the HARQ entity and to a HARQ process, instructions to a HARQ process) are complete: not written, not done. The others are optional: `omits` says that one was not done.
  `triggers` and `cancels` do not change the memory: what is triggered and not cancelled, or a HARQ process considered pending, is a fact (`pendingFact`) that the course states after the deed and ends with `ceases` after the cancellation.

HARQ processes are named by their cell and identifier, `harqProcess "PCell" 3`; logical channels by any name, such as `"LC1"`; logical channel groups as `lcg 1`; SR configurations by any name. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- What the entity holds as triggered and not cancelled, or as pending: an SR for this source (`value`: its SR configuration), a Regular BSR for a logical channel, a PHR, a HARQ process considered pending...
`kind` names what, such as `"SR"`; `about` what for. -/
def pendingFact (kind : String) (about : String := "") (value : String := "") : Act := fact ("pending " ++ kind) value about

/-! ## Reactions

A reaction is one thing that reaches the entity, or one deed that starts a step of the text, with what the entity did and omitted after it, until the next cause or the next such deed. -/

/-- What starts a reaction, one value for each kind of situation of the text. Rules about different kinds never judge the same situation.
From: none, it sorts the situations of 38.321 5.3 to 5.6 -/
inductive On where
  | dlAssignment
  | dlConfigured
  | dlTb
  | demux
  | pch
  | bch
  | ulGrant
  | ulConfigured
  | grantDecision
  | grantCancelled
  | harqGrant
  | performed
  | processRequest
  | feedback
  | cgExpiry
  | cgInitialised
  | harqFlush
  | lcEstablished
  | newTransmission
  | slOverlap
  | srTriggered
  | srOccasion
  | srCheck
  | raStopped
  | bsrEvent
  | regularBsr
  | pduSent
  | phrEvent
  | preemptiveEvent
  | tarEvent
  | dsrEvent
  | noResources
  | bsrCancelled
  | preemptiveTriggered
deriving DecidableEq

/-- One reaction of a MAC entity. `m`: what is known when it starts (after the cause, or before the deed). `act`: the cause or the deed; `cause`: the cause in force.
`did`, `omitted`: what the entity did and omitted after it, in order.
From: none, it is one step of a course of events with what follows it -/
structure Reaction (on : On) where
  m : Memory
  act : Act
  cause : Act
  did : List Act := []
  omitted : List Act := []

/-- What the entity gives out, and the handovers inside it that start other steps: these are written whenever they are done. -/
def given (a : Act) : Bool :=
  isOutput a || a.verb == "delivers to the HARQ entity" || a.verb == "delivers to the HARQ process" || a.verb == "instructs the HARQ process"

namespace Reaction
/-- A deed like `p` was done. -/
def does {k : On} (x : Reaction k) (p : Act) : Bool := x.did.any p.like
/-- A deed like `p` was said not to be done. -/
def skips {k : On} (x : Reaction k) (p : Act) : Bool := x.omitted.any p.like
/-- `p` is done as far as the course lets us know: an output is written, another deed is not said to be omitted. -/
def fulfils {k : On} (x : Reaction k) (p : Act) : Bool := if given p then x.does p else !x.skips p
/-- All of `need` is done, as far as the course lets us know. -/
def meets {k : On} (x : Reaction k) (need : List Act) : Bool := need.all x.fulfils
/-- None of `forbid` is done. -/
def avoids {k : On} (x : Reaction k) (forbid : List Act) : Bool := forbid.all fun p => !x.does p
/-- `p` is done when `c` holds, and not done otherwise. -/
def exactly {k : On} (x : Reaction k) (p : Act) (c : Bool) : Bool := if c then x.fulfils p else !x.does p
/-- Something like one of these was said, done or omitted. -/
def says {k : On} (x : Reaction k) (l : List Act) : Bool := l.any fun p => x.does p || x.skips p
/-- The first deed like `p`. -/
def first {k : On} (x : Reaction k) (p : Act) : Option Act := x.did.find? p.like
end Reaction

/-- The reactions of one kind: each step that `starts` picks, with the deeds after it until the next cause or the next step it picks. -/
def reacting (on : On) (starts : Step → Bool) (s : Step) (r : List Step) : List (Reaction on) :=
  if starts s then
    let after := r.takeWhile fun t => t.saying != .cause && !starts t
    [{ m := if s.saying == .cause then s.after else s.before, act := s.act, cause := s.cause,
       did := (after.filter (·.saying == .deed)).map (·.act), omitted := (after.filter (·.saying == .omission)).map (·.act) }]
  else []

/-- A step is a cause with this verb. -/
def causeIs (verb : String) (s : Step) : Bool := s.saying == .cause && s.act.verb == verb
/-- A step is a deed with this verb, and this name when one is given. -/
def deedIs (verb : String) (name : String := "") (s : Step) : Bool := s.saying == .deed && s.act.verb == verb && (name == "" || s.act.name == name)

/-! ## Flags

Some causes carry yes-or-no conditions as flags: the codes, after the values, of names in a list that belongs to the cause. -/

/-- The codes of these names in a list of flags. -/
def flags (vocab : List String) (names : List String) : List Int := names.map fun n => (vocab.idxOf n : Int)
/-- The flag is set on the act, whose first `skip` numbers are values. -/
def Act.flagged (a : Act) (skip : Nat) (vocab : List String) (name : String) : Bool := (a.numbers.drop skip).contains (vocab.idxOf name : Int)
/-- The number at this place, if any. -/
def Act.at (a : Act) (i : Nat) : Option Int := a.numbers[i]?

/-! ## Names -/

/-- A HARQ process of a cell, by its identifier. -/
def harqProcess (c : String) (id : Int) : String := c ++ " HARQ " ++ toString id
/-- The HARQ buffer of a HARQ process. -/
def harqBuffer (p : String) : String := "HARQ buffer of " ++ p
/-- The dedicated broadcast HARQ process, used for BCCH. -/
def broadcastProcess := "the broadcast HARQ process"
/-- A logical channel group by its LCG ID. -/
def lcg (id : Int) : String := "LCG " ++ toString id

def csRnti := "CS-RNTI"
def siRnti := "SI-RNTI"
def pRnti := "P-RNTI"
def mcchRnti := "MCCH-RNTI"
def multicastMcchRnti := "Multicast MCCH-RNTI"
/-- A G-RNTI or a G-CS-RNTI, by any name after its kind: `gRnti "1"`. A G-RNTI for multicast MTCH has the fact `multicastMtch`; one without it is for broadcast MTCH. -/
def gRnti (n : String) : String := "G-RNTI " ++ n
def gCsRnti (n : String) : String := "G-CS-RNTI " ++ n
def isGRnti (r : String) : Bool := r.startsWith "G-RNTI "
/-- The two kinds never share a name; the second test says it in a form that proofs can use. -/
def isGCsRnti (r : String) : Bool := r.startsWith "G-CS-RNTI " && !isGRnti r
def multicastMtch (r : String) : Act := fact "configured for multicast MTCH" "" r

/-- The kinds of uplink grant, as the name of `ulGrant` or of a delivery: received in a MAC RAR, in a fallbackRAR, determined for the MSGA payload, configured. -/
def macRarGrant := "MAC RAR"
def fallbackRarGrant := "fallbackRAR"
def msgAPayload := "MSGA payload"
def configuredGrant := "configured uplink grant"
/-- The kinds of downlink assignment that a HARQ process can have had before: these and the RNTIs. -/
def configuredUnicast := "configured downlink assignment for unicast"
def configuredMulticast := "configured downlink assignment for MBS multicast"

/-- Timers of configured grants, each about a HARQ process. -/
def configuredGrantTimer := "configuredGrantTimer"
def cgRetxTimer := "cg-RetransmissionTimer"
def cgSdtRetxTimer := "cg-SDT-RetransmissionTimer"
def cgRrcRetxTimer := "cg-RRC-RetransmissionTimer"

/-- What the entity considers of the NDI of a HARQ process: `considers ndi toggled p`. -/
def ndi := "NDI"
def toggled := "toggled"
def notToggled := "not toggled"

/-! ## Facts of state -/

/-- The previous downlink assignment indicated to the HARQ entity for this HARQ process was of this kind: an RNTI, `configuredUnicast`, `configuredMulticast`. -/
def previousDl (p kind : String) : Act := fact "previous downlink assignment of the HARQ process" kind p
/-- The previous uplink grant delivered to the HARQ entity for this HARQ process was of this kind: an RNTI, `configuredGrant`, or one of `forInitialSdt`, `forFirstHo`, `forFirstLtm` for a configured uplink grant of that first transmission or of its retransmission. -/
def previousUl (p kind : String) : Act := fact "previous uplink grant of the HARQ process" kind p
def forInitialSdt := "configured uplink grant for the initial CG-SDT transmission with CCCH message"
def forFirstHo := "configured uplink grant for the first PUSCH transmission of RACH-less handover"
def forFirstLtm := "configured uplink grant for the first PUSCH transmission at RACH-less LTM cell switch"
/-- No downlink assignment came before for this TEMPORARY_C-RNTI. -/
def firstForTcRnti := fact "no downlink assignment before for the TEMPORARY_C-RNTI"
/-- The NDI of the previous transmission of the HARQ process, leaving out what came for the TEMPORARY_C-RNTI. -/
def lastNdi (p : String) (v : Int) : Act := { verb := "knows", name := "NDI of the previous transmission", about := p, numbers := [v] }
/-- The HARQ process of the initial transmission with CCCH message of CG-SDT; that of the first PUSCH transmission of a RACH-less handover or RACH-less LTM cell switch. -/
def sdtProcess (p : String) : Act := fact "HARQ process of the initial CG-SDT transmission" "" p
def firstPuschProcess (p : String) : Act := fact "HARQ process of the first PUSCH transmission" "" p
/-- The first PUSCH transmission to the Serving Cell has been made. -/
def afterFirstPusch (c : String) : Act := fact "after the first PUSCH transmission" "" c
def rachLessHoOngoing := fact "in an ongoing RACH-less handover"
def rachLessLtmOngoing := fact "in an ongoing RACH-less LTM cell switch"
/-- The HARQ process is configured for a configured uplink grant (NOTE 2 of 5.4.1 says when). -/
def cgProcess (p : String) : Act := fact "configured for a configured uplink grant" "" p
/-- The cell on which the HARQ feedback is to be transmitted, and, for a cell with two TAGs, the TAG of the TCI states used for it. -/
def feedbackCell (c : String) : Act := fact "cell of the HARQ feedback" c
def feedbackTag (tag : String) : Act := fact "TAG of the TCI states of the HARQ feedback" tag
/-- The entity needs to read BCCH, MCCH or broadcast MTCH, or to receive PCH or BCH. -/
def needs (what : String) : Act := fact "needs to receive" "" what
/-- What RRC disabled or restricted for the HARQ feedback of a G-RNTI or a G-CS-RNTI, or of a HARQ process. -/
def feedbackDisabledFor (r : String) : Act := fact "HARQ feedback disabled" "" r
def nackOnlyFor (r : String) : Act := fact "NACK only HARQ feedback" "" r
def processFeedbackDisabled (p : String) : Act := fact "configured with disabled HARQ feedback" "" p
/-- The cell group of the entity is deactivated. -/
def groupDeactivated := fact "a deactivated cell group"

/-! ## Deeds -/

/-- A delivery to the HARQ entity: `what` is delivered, for this cell and HARQ process. -/
def delivers (what c p : String) : Act := { verb := "delivers to the HARQ entity", name := what, value := c, about := p }
def dlInfo := "downlink assignment and HARQ information"
def configuredDlInfo := "configured downlink assignment and stored HARQ information"
def broadcastInfo := "downlink assignment and redundancy version"
def ulInfo := "uplink grant and HARQ information"
/-- It considers something completed successfully, and tells upper layers. -/
def rachLessHoName := "RACH-less handover"
def ltmCellSwitch := "LTM cell switch"
def completedNote (what : String) : String := what ++ " successfully completed"
/-- It keeps an assignment or a grant as configured, and makes it start and recur. -/
def keepsConfigured (what c : String) : Act := { verb := "stores as configured", name := what, about := c }
def initialisesConfigured (what c : String) (config : String := "") : Act := { verb := "initialises or re-initialises", name := what, about := c, value := config }
def configuredAssignment := "configured downlink assignment"
def spsAck := "positive acknowledgement for the SPS deactivation"
def receiveConfigured := "receive the transport block of the configured downlink assignment"
def harqProcessId := "HARQ Process ID"
/-- It decides a transmission of a HARQ process: `considers transmission newTx p`. -/
def transmission := "transmission"
def newTx := "new transmission"
def retx := "retransmission"
def attemptsDecode (what : String) : Act := { verb := "attempts to decode", about := what }
def combine := "combine with the soft buffer and decode"
def replaceSoft := "replace the soft buffer"
def acknowledgement := "generate acknowledgement"
def decodedPdu := "decoded MAC PDU"
def demuxEntity := "the disassembly and demultiplexing entity"
def allocates (p : String) : Act := { verb := "allocates to the HARQ process", name := "transport block", about := p }

end FiveG.Mac
