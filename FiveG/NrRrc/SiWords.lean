import FiveG.NrRrc.Establishment
import FiveG.NrRrc.Story

/-! Words of the acquisition of system information (38.331 5.2.2), which the files `Si…` and `Resume…` share: tables of cases, blocks of system information that the UE acquires, and the facts that several clauses read. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)
open FiveG.NrIdle (inRrc inSib1)
open FiveG.Gtpu (pack unpack)

/-! ## Tables of cases

A table gives deeds, each with the condition under which the text asks for it. A rule on a whole table says that each deed is done when its condition holds, and is not done when it does not. -/

/-- A condition on the situation in which a deed is due.
From: none, it is how the tables of these files write a condition of the text -/
abbrev SiCase := RrcDeed [] → Bool
def siAlways : SiCase := fun _ => true
/-- All these facts hold; one of them holds; none holds. -/
def siAll (l : List Act) : SiCase := fun x => l.all x.is
def siAny (l : List Act) : SiCase := fun x => l.any x.is
def siNone (l : List Act) : SiCase := fun x => l.all x.isNot
/-- The message, or the block of system information, that the cause brought has this field. -/
def siField (f : String) : SiCase := fun x => x.message.has f
/-- The deed is one of the table, whatever it is about. -/
def siInCases {l : List Act} (x : RrcDeed l) (cases : List (Act × SiCase)) : Bool := cases.any fun c => FiveG.NrIdle.kind x.deed == c.1
/-- The table asks for the deed in this situation. -/
def siDue {l : List Act} (x : RrcDeed l) (cases : List (Act × SiCase)) : Bool := cases.any fun c => FiveG.NrIdle.kind x.deed == c.1 && c.2 (x.retag [])

/-! ## Blocks of system information -/

def mib := "MIB"
/-- Cause: the UE acquires this block of system information, with these fields. The MIB, each SIB and each posSIB count here as a message of their own, also when an SI message or a dedicated message brings them. -/
def siAcquired (block : String) (fields : List (String × String) := []) : Act := receivesRrc { name := block, fields := fields }
/-- Cause: the UE has acquired an SI message. -/
def siMessageAcquired := receivesRrc { name := "SystemInformation" }
/-- Deed: the UE applies the acquisition procedure of 5.2.2.3, for this block or for all that it needs. -/
def siAcquires (block : String := "") : Act := actsAs "5.2.2.3" block
/-- Fact: the UE holds a valid version of this block. -/
def siHolds (block : String) : Act := hasInfoIn "the stored system information, in a valid version" block
/-- Fact: si-SchedulingInfo of SIB1 schedules this block. -/
def siScheduled (block : String) : Act := sibHas inSib1 ("scheduling information for " ++ block)
/-- The state of the UE is RRC_IDLE or RRC_INACTIVE. -/
def siIdleOrInactive {l : List Act} (x : RrcDeed l) : Bool := x.inState idleState || x.inState inactiveState
/-- The same, or RRC_CONNECTED while T311 runs: the UE then looks for a cell. -/
def siWithoutServing {l : List Act} (x : RrcDeed l) : Bool := siIdleOrInactive x || (x.inState connectedState && x.runs t311)

/-- The cell is barred as 38.304 says; the UE re-selects another cell on the same frequency; it does so as if intraFreqReselection were notAllowed. -/
def siCellBarred := considering "the cell" "barred as in 38.304"
def siReselectsSameFrequency := carriesOut "cell re-selection to other cells on the frequency of the barred cell, as in 38.304"
def siReselectsNotAllowed := carriesOut "cell re-selection to other cells on the frequency of the barred cell, as if intraFreqReselection were notAllowed"

def siEitherRedCap {l : List Act} (x : RrcDeed l) : Bool := x.is FiveG.NrIdle.redCapUe || x.is FiveG.NrIdle.eRedCapUe
/-- The cell is an NPN-only cell. -/
def siNpnOnlyCell := fact "in an NPN-only cell"
def siNpnCase {l : List Act} (x : RrcDeed l) : Bool := x.is FiveG.NrIdle.npnCapable && x.is siNpnOnlyCell
/-- The acquisition would disturb the reception of unicast, or of MBS multicast for a UE in RRC_CONNECTED: the UE is then not required to acquire what is broadcast. -/
def siWouldDisturb := fact "unable to acquire the broadcast without disrupting its unicast or MBS multicast reception"
def siExcused {l : List Act} (x : RrcDeed l) : Bool := x.is siWouldDisturb && (x.inState connectedState || (x.inState inactiveState && x.runs t319a))
/-- SIB1 of the cell is not transmitted unless it is asked for, and the UE knows from SIB26 how to ask. -/
def siSib1Scheduled := fact "in a cell whose ssb-SubcarrierOffset indicates that SIB1 is transmitted"
def siOdConfigStored := hasInfoIn "the stored SIB26, in a valid version" "od-SIB1-Config for this cell"

/-- To write a situation shortly: this deed because of this cause, with the message or the block that it brings. -/
def siOn {l : List Act} (cause deed : Act) (known : List Act := []) (done : Bool := true) : RrcDeed l :=
  { deed := deed, done := done, cause := cause, message := if cause.verb == (receivesRrc {}).verb then unpack cause.about else {}, known := known, sent := sentBy deed }
/-- To write a situation shortly: the same with these stored values; the same after these deeds since the cause. -/
def siWithValues {l : List Act} (x : RrcDeed l) (values : List (String × String)) : RrcDeed l := { x with values := values }
def siAfterDeeds {l : List Act} (x : RrcDeed l) (earlier : List Act) : RrcDeed l := { x with earlier := earlier }

/-- A turn of a scenario that follows a table: after this cause, in this situation, the deeds that the table asks for are done and the others are checked not to be. `earlier`: what is done first. `sent`: the messages whose submission the table asks for, with their fields. -/
def siTurn (cause : Act) (known : List Act) (cases : List (Act × SiCase)) (values : List (String × String) := []) (earlier : List Act := []) (sent : List RrcMessage := []) : List (FiveG.Nas.Saying × Act) :=
  let m : RrcMessage := if cause.verb == (receivesRrc {}).verb then unpack cause.about else {}
  let now : RrcDeed [] := { deed := noAct, cause := cause, message := m, known := known, values := values, earlier := earlier }
  let whole (a : Act) : Act := ((sent.find? fun m => a == submission m.name).map submitsRrc).getD a
  ((.cause, cause) :: earlier.map (.deed, ·)) ++ cases.map fun c => if c.2 now then (.deed, whole c.1) else (.omission, c.1)

/-- For a scenario: what is known, with the stored values, then the turn that follows the table. -/
def siPlay (cause : Act) (known : List Act) (cases : List (Act × SiCase)) (values : List (String × String) := []) (earlier : List Act := []) (sent : List RrcMessage := []) : List (FiveG.Nas.Saying × Act) :=
  knowing (known ++ values.map fun (n, v) => hasValue n v) ++ siTurn cause known cases values earlier sent
/-- For a scenario: what is known, then this cause with these deeds done and these not done. -/
def siPlain (cause : Act) (known done : List Act) (omitted : List Act := []) (values : List (String × String) := []) : List (FiveG.Nas.Saying × Act) :=
  knowing (known ++ values.map fun (n, v) => hasValue n v) ++ uponCause cause done omitted
/-- A scenario of several UEs, each with its own turns. -/
def siCourse (turns : List (List (FiveG.Nas.Saying × Act))) : List Event :=
  turns.zipIdx.flatMap fun (t, i) => FiveG.Nas.story (1 + 1000 * i) ("UE" ++ toString i) (aUe ++ t ++ settling)

end FiveG.NrRrc
