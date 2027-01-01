import FiveG.NrRrc.ResumeComplete
import FiveG.NrRrc.General
import FiveG.NrRrc.ReestMessages

/-! Words of the RRC reconfiguration (38.331 5.3.5.1 to 5.3.5.8), shared by the files `Reconf…`.

## Writing a reconfiguration

* **The message** is the cause `receivesRrc m way`. `way` says how it came: one of the names `reconfSrb1` to `reconfOtherRat` below. A cause without a way counts as SRB1.
* **A stored message** that the UE applies, because a conditional reconfiguration or an LTM cell switch is executed, is written as received anew, by the way it first came, with the fact `reconfByCond` or `reconfByLtm`: the text reads it so (5.3.5.1).
* **A message inside another**, in nr-SCG or in an E-UTRA message, has a turn of its own. The turn of the RRCReconfiguration in nr-SCG is written just before the one of the message that brings it, so that the message whose sync completes for the MCG is the last one received.
* **RRCReconfigurationComplete** is written with `submitsRrc` each time the UE makes one, also when it only goes inside another message; the deed `reconfVia` says by which way it leaves.
* **The fields** of the two cell groups and of the two radio bearer configurations are written flat, beside those of the message. The fields of a message with `secondaryCellGroup` are about the SCG, those of any other about the MCG.
  A bearer is `srb-ToAddMod`, `drb-ToAddMod` or `mrb-ToAddMod` with its number, as in `General.lean`, also for SRB4 to SRB6; a bearer that is released `srb-ToRelease`, `drb-ToRelease` or `mrb-ToRelease`.
  A flag or an element of one bearer has the bearer as its value: `("reestablishPDCP", "DRB 3")`, `("pdcp-Config", "SRB 2")`; one of a logical channel, of an SCell or of a channel has its identity: `("rlc-Config", "4")`. What one of them is set to is a field named after it: `("keyToUse of DRB 3", "secondary")`.
* **Deeds about one of several things** name it with `reconfOn`: `reconfOn reconfDropsRlc "4"`. A timer of the SCG is `reconfOn (stops t310) "SCG"`; without a name it is the one of the MCG.
* **The completion** of a reconfiguration with sync is a later cause: `reconfAccessDone`, `reconfAcknowledged`, `reconfRachLessDone` or `reconfSwitchDone`, with the cell group.
* Where the reconfiguration ends in the re-establishment, the deed is `actsAs "5.3.7"`, and the next cause is the trigger of `ReestInitiation.lean`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## The message and its way -/

def reconfSrb1 := "SRB1"
def reconfScgOnSrb1 := "SRB1, in the nr-SCG of an RRCReconfiguration"
def reconfScgInResume := "SRB1, in the nr-SCG of an RRCResume"
def reconfSrb3 := "SRB3"
def reconfInTransfer := "SRB3, in a DLInformationTransferMRDC"
def reconfScgInTransfer := "SRB3, in the nr-SCG of an RRCReconfiguration in a DLInformationTransferMRDC"
def reconfEutraSrb1 := "E-UTRA SRB1, in an RRCConnectionReconfiguration"
def reconfEutraResume := "E-UTRA SRB1, in an RRCConnectionResume"
def reconfEutraMobility := "an E-UTRA RRCConnectionReconfiguration in a MobilityFromNRCommand"
def reconfEutraInTransfer := "SRB3, in an E-UTRA RRCConnectionReconfiguration in a DLInformationTransferMRDC"
def reconfOtherRat := "another RAT, in a handover to NR"
/-- The ways by which the message comes inside an E-UTRA message other than one on SRB3; inside nr-SCG. -/
def reconfEutraWays : List String := [reconfEutraSrb1, reconfEutraResume, reconfEutraMobility]
def reconfScgWays : List String := [reconfScgOnSrb1, reconfScgInResume, reconfScgInTransfer]

def reconfMsg (fields : List (String × String)) : RrcMessage := { name := rrcReconfiguration, fields := fields }
/-- The way by which the message came. -/
def reconfWay {l : List Act} (x : RrcDeed l) : String := if x.cause.value == "" then reconfSrb1 else x.cause.value
/-- To write a situation shortly: this deed, because an RRCReconfiguration with these fields came by this way. -/
def reconfAt {l : List Act} (fields : List (String × String)) (deed : Act) (known : List Act := []) (done : Bool := true) (way : String := reconfSrb1) (earlier : List Act := []) : RrcDeed l :=
  siAfterDeeds (siOn (receivesRrc (reconfMsg fields) way) deed known done) earlier

/-- The thing that a deed or a fact is about, when there are several. -/
def reconfOn (a : Act) (thing : String) : Act := a.of (letters thing)
def reconfItem {l : List Act} (x : RrcDeed l) : String := word x.deed.about
/-- Fact: the current configuration of the UE, before the message, has this one of this kind. -/
def reconfHas (kind id : String) : Act := { verb := "has in its current configuration", name := kind, value := id }
def reconfOwns {l : List Act} (x : RrcDeed l) (kind : String) : Bool := x.is (reconfHas kind (reconfItem x))

/-- The cell group that the cell group configuration of a message is for. -/
def reconfGroup (m : RrcMessage) : String := if m.has "secondaryCellGroup" then "SCG" else "MCG"
/-- The message has reconfigurationWithSync in the spCellConfig of this cell group. -/
def reconfSyncs (m : RrcMessage) (group : String) : Bool := m.has generalWithSync && reconfGroup m == group
/-- The field is there and is not set to release. -/
def reconfSets (m : RrcMessage) (f : String) : Bool := m.has f && !m.says f releaseValue

/-- The cell group of a timer that the deed is about. -/
def reconfTimerGroup {l : List Act} (x : RrcDeed l) : String := if x.deed.about.isEmpty then "MCG" else reconfItem x
/-- The timer of this cell group runs; one that is started without naming a cell group is of the MCG. -/
def reconfRuns {l : List Act} (x : RrcDeed l) (timer group : String) : Bool := x.is (reconfOn (timerRuns timer) group) || (group == "MCG" && x.is (timerRuns timer))
def t420 := "T420"
/-- Deed: this timer starts, or starts again, with this value. -/
def reconfStarts (timer value : String) : Act := { verb := (starts timer).verb, name := timer, value := value }

/-! ## Why, and with what, the message is applied -/

/-- Facts: the message is a stored one, applied because a conditional reconfiguration (CHO, CPA, CPC or subsequent CPAC) is executed; that execution follows the selection of a cell while T311 ran (5.3.7.3); it is applied because an LTM cell switch is executed; that one follows such a selection; that one asks for a new master key (5.3.5.18.6). -/
def reconfByCond := fact "applying a stored message because a conditional reconfiguration is executed"
def reconfCondAfterT311 := fact "executing the conditional reconfiguration upon a cell selection made while T311 ran"
def reconfByLtm := fact "applying a stored message because an LTM cell switch is executed"
def reconfLtmAfterT311 := fact "executing the LTM cell switch upon a cell selection made while T311 ran"
def reconfLtmNewKey := fact "executing an LTM cell switch that requires an update of the master key"
/-- Fact: the stored message was configured by a conditionalReconfiguration or an LTM-Config contained in nr-SCG. -/
def reconfFromScg := fact "applying a message that a conditionalReconfiguration or LTM-Config of nr-SCG configured"
/-- Facts: the UE cannot comply with the configuration of the message, or with a part of it, the fields of later releases that it ignores left aside; upper layers say that nas-Container is invalid; what it cannot apply comes only from its temporary MUSIM restriction. -/
def reconfUnable := fact "unable to comply with the configuration of RRCReconfiguration, or with a part of it"
def reconfNasInvalid := fact "told by upper layers that the nas-Container is invalid"
def reconfMusim := fact "unable to apply a part of RRCReconfiguration only because of its temporary capability restriction for MUSIM"
/-- The UE received RRCReconfiguration and can carry out its steps to the end. A reconfiguration with sync before the activation of AS security ends the procedure. -/
def reconfHeeds {l : List Act} (x : RrcDeed l) : Bool :=
  x.got rrcReconfiguration && x.isNot reconfUnable && x.isNot reconfNasInvalid && (!x.message.has generalWithSync || x.is asSecurityOn)
/-- The same for any message that brings the configuration of a cell group: RRCSetup and RRCResume bring one for the MCG. -/
def reconfGroupHeeds {l : List Act} (x : RrcDeed l) : Bool :=
  (reconfHeeds x || x.got rrcSetup || resumeHeeds x) && (x.message.has "masterCellGroup" || x.message.has "secondaryCellGroup")
/-- A DAPS bearer is configured: the message has daps-Config for one, or there is one already. -/
def reconfDapsBearer := configuredWith "DAPS bearer"
def reconfDaps {l : List Act} (x : RrcDeed l) : Bool := x.message.has "daps-Config" || x.is reconfDapsBearer
def reconfInNrDc {l : List Act} (x : RrcDeed l) : Bool := x.is generalNrScg
def reconfInEnDc {l : List Act} (x : RrcDeed l) : Bool := x.is generalNrScgOfLte
/-- Fact: the message that contains this one has scg-State. The SCG is then deactivated. -/
def reconfScgStateOutside := fact "told by scg-State of the message containing the RRCReconfiguration that the SCG is deactivated"
/-- Whether the message, or the one that contains it, says that the SCG is deactivated. -/
def reconfScgOff {l : List Act} (x : RrcDeed l) : Bool := x.is reconfScgStateOutside || x.message.has "scg-State"
/-- The full configuration is used: what the UE had does not count as configured any more. -/
def reconfFull {l : List Act} (x : RrcDeed l) : Bool := x.message.has "fullConfig"

/-- The deed is one of the table; one of `shared`, which another clause may ask for in the same turn, is judged only where the table asks for it. -/
def reconfJudged {l : List Act} (x : RrcDeed l) (cases : List (Act × SiCase)) (shared : List Act) : Bool := siInCases x cases && (siDue x cases || !shared.contains (FiveG.NrIdle.kind x.deed))
/-- The turn has already submitted RRCReconfigurationComplete. -/
def reconfAnswered {l : List Act} (x : RrcDeed l) : Bool := x.earlier.any fun a => FiveG.NrIdle.kind a == submission rrcReconfigurationComplete

/-! ## The completion of a reconfiguration with sync -/

/-- Causes, each with its cell group: MAC completes the Random Access that the reconfiguration with sync triggered; lower layers say that the LTM cell switch is executed; that the RACH-less handover is completed. -/
def reconfAccessDone (group : String) : Act := toldByLower "successful completion of the Random Access of a reconfiguration with sync" group
def reconfSwitchDone (group : String) : Act := toldByLower "successful completion of the LTM cell switch execution" group
def reconfRachLessDone := toldByLower "successful completion of the RACH-less handover" "MCG"
/-- Cause: PC5 RLC acknowledges RRCReconfigurationComplete, sent to the target L2 U2N Relay UE. -/
def reconfAcknowledged := toldByLower "PC5 RLC acknowledgement of RRCReconfigurationComplete from the target L2 U2N Relay UE" "MCG"
def reconfPathSwitch := "sl-PathSwitchConfig"
def reconfMaintain := "sl-IndirectPathMaintain"
def reconfRachLess := "rach-LessHO"
/-- The reconfiguration with sync is completed: the cause is one of the four, and the last RRCReconfiguration has what it needs. -/
def reconfSynced {l : List Act} (x : RrcDeed l) : Bool :=
  x.after (reconfAccessDone x.cause.value) || x.after (reconfSwitchDone x.cause.value) || (x.after reconfRachLessDone && x.pending.has reconfRachLess) || (x.after reconfAcknowledged && x.pending.has reconfPathSwitch)
/-- It is completed for this cell group. -/
def reconfSyncedFor {l : List Act} (x : RrcDeed l) (group : String) : Bool := reconfSynced x && x.cause.value == group
/-- To write a situation shortly: this deed, because this completes the reconfiguration with sync of a message with these fields. -/
def reconfDoneAt {l : List Act} (cause : Act) (fields : List (String × String)) (deed : Act) (known : List Act := []) (done : Bool := true) : RrcDeed l :=
  { (siOn cause deed known done : RrcDeed l) with pending := reconfMsg fields }

/-! ## Scenarios -/

/-- The deeds of a table, for the thing that none names and for each of these things: done when the table asks for it, and checked not to be otherwise. -/
def reconfPlayed (cause : Act) (known : List Act) (cases : List (Act × SiCase)) (things : List String := []) (values : List (String × String) := []) (earlier : List Act := []) (pending : RrcMessage := {}) : List (FiveG.Nas.Saying × Act) :=
  let m : RrcMessage := if cause.verb == (receivesRrc {}).verb then FiveG.Gtpu.unpack cause.about else {}
  ("" :: things).flatMap fun t => (cases.map (·.1)).eraseDups.map fun a =>
    let now : RrcDeed [] := { deed := reconfOn a t, cause := cause, message := m, known := known, values := values, earlier := earlier, pending := pending }
    (if siDue now cases then .deed else .omission, reconfOn a t)
/-- A turn of a scenario: what is known, the cause, the deeds done first, then those of each table. -/
def reconfTurn (cause : Act) (known : List Act) (tables : List (List (Act × SiCase))) (things : List String := []) (values : List (String × String) := []) (earlier : List Act := []) (pending : RrcMessage := {}) : List (FiveG.Nas.Saying × Act) :=
  knowing (known ++ values.map fun (n, v) => hasValue n v) ++ (.cause, cause) :: earlier.map (.deed, ·) ++ tables.flatMap fun t => reconfPlayed cause known t things values earlier pending

end FiveG.NrRrc
