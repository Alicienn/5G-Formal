import FiveG.NrRrc.ReconfSync
import FiveG.NrRrc.ReconfOther

/-! Words of the measurements of the connected mode (38.331 5.5), shared by the files `Meas…`.

## Writing a course of measurements

* **An identity** of a measurement, of a measurement object or of a report configuration is named with the cell group of its measConfig, as in `ReconfSync.lean`: "MCG 3". In NR-DC each cell group has a VarMeasConfig and a VarMeasReportList of its own, and the name says which.
* **The message** that brings a measConfig is an RRCReconfiguration or an RRCResume with the field `measConfig`. The fields of measConfig stand beside those of the message, one for each entry of a list, without the cell group: `("measIdToAddModList", "3")`. What an entry holds is a field named after it: `("measObjectId of measId 3", "2")`, `("reportConfigId of measId 3", "1")`, `("reportType of reportConfig 1", "periodical")`, `("cellsToAddModList of measObject 2", "17")`. The cell group follows from the way of the message (`rcfGroup`).
* **The variables** are facts, said with `holds` before the cause: `reconfMeasId id report object` for an entry of measIdList, `measObject`, `measReport` and `measEntry` for an entry of measObjectList, of reportConfigList and of VarMeasReportList, each with the fields that matter, in the names of the ASN.1 without the release suffix.
  A choice is a field too: `("measObject", "measObjectNR")`, `("FR", "FR1")`; `("reportType", "eventTriggered")`, `("eventId", "eventA3")`. What is set to FALSE, or absent, is left out.
* **What changes a variable.** A cause or a deed changes none of these facts: what a turn did to the variables is said after it. A `holds` with the same identity takes the place of the earlier one, since the last one said counts; an entry that is removed is taken away with `ceases`. In a long course, take the earlier fact away too, with `ceases`: facts that pile up make the reading slow. A timer is different: `starts`, `stops` and `expires` are followed by the reader, each timer of a measurement being named with its measId, `reconfOn (starts t321) "MCG 3"`.
* **What is measured** is a fact `measThing`, one for each cell, relay UE, resource pool or CLI resource, with what the rules ask about it.
* **A turn of evaluation** is the cause `measEvaluates id`: the UE evaluates the reporting criteria of this measId. The other causes of a report are in `MeasTriggering.lean`. The report itself is the deed `measReports id`, the start of 5.5.5 for this measId, and the MeasurementReport follows in the same turn. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

/-! ## The variables -/

def measObjectKind := "measObject"
def measReportKind := "reportConfig"
def measEntryKind := "entry of VarMeasReportList"
def measThingKind := "thing measured"
/-- Fact: the UE holds this, with these contents. -/
def measHolds (kind id : String) (fields : List (String × String)) (numbers : List (String × Nat)) : Act :=
  { verb := "holds for its measurements", name := kind, value := id, about := pack ({ name := id, fields := fields, numbers := numbers } : RrcMessage) }
def measObject (id : String) (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := measHolds measObjectKind id fields numbers
def measReport (id : String) (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := measHolds measReportKind id fields numbers
def measEntry (id : String) (fields : List (String × String) := []) (numbers : List (String × Nat) := []) : Act := measHolds measEntryKind id fields numbers
def measThing (id : String) (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := measHolds measThingKind id fields numbers
def measIsHeld (kind id : String) (a : Act) : Bool := a.verb == (measHolds "" "" [] []).verb && a.name == kind && a.value == id
/-- What the last fact of this kind said for this identity holds; empty when there is none. -/
def measHeld {l : List Act} (x : RrcDeed l) (kind id : String) : RrcMessage := ((x.known.find? (measIsHeld kind id)).map fun a => unpack a.about).getD {}
def measHas {l : List Act} (x : RrcDeed l) (kind id : String) : Bool := x.known.any (measIsHeld kind id)
/-- All that the UE measures, one for each identity. -/
def measThings {l : List Act} (x : RrcDeed l) : List RrcMessage :=
  (x.known.filterMap fun a => if a.verb == (measHolds "" "" [] []).verb && a.name == measThingKind then some a.value else none).eraseDups.map (measHeld x measThingKind)

/-- The entry of measIdList for this measId, and the report configuration and the object that it links. -/
def measLink {l : List Act} (x : RrcDeed l) (id : String) : Option Act := (reconfMeasIds x).find? (·.name == id)
def measReportOf {l : List Act} (x : RrcDeed l) (id : String) : RrcMessage := ((measLink x id).map fun a => measHeld x measReportKind a.value).getD {}
def measObjectOf {l : List Act} (x : RrcDeed l) (id : String) : RrcMessage := ((measLink x id).map fun a => measHeld x measObjectKind (word a.about)).getD {}
def measGroup (id : String) : String := if id.startsWith "SCG" then "SCG" else "MCG"
/-- "3" of the SCG is "SCG 3". -/
def measOf (group id : String) : String := group ++ " " ++ id

/-- One of the values of a field. -/
def measSays (m : RrcMessage) (f : String) (values : List String) : Bool := values.any (m.says f)
/-- The report configuration is of the type eventTriggered or periodical; for NR, E-UTRA, UTRA-FDD and relay UEs alike. -/
def measEventOrPeriodic (r : RrcMessage) : Bool := measSays r "reportType" ["eventTriggered", "periodical"]

/-! ## Timers and deeds -/

def t321 := "T321"
def t322 := "T322"
def measPeriodic := "periodical reporting timer"
def measRuns {l : List Act} (x : RrcDeed l) (timer id : String) : Bool := x.is (reconfOn (timerRuns timer) id)
/-- Deeds on VarMeasReportList, each about a measId: the UE removes its entry; adds one; sets numberOfReportsSent. -/
def measDropsEntry := discarding "measurement reporting entry of the measId in VarMeasReportList"
def measAddsEntry := carriesOut "addition of a measurement reporting entry for the measId to VarMeasReportList"
def measCounting := "setting of numberOfReportsSent in VarMeasReportList"
def measCounts (id : String) (n : Nat) : Act := rcfAct measCounting id [] [("numberOfReportsSent", n)]
/-- Deed: the UE initiates the measurement reporting of 5.5.5, for this measId. -/
def measReporting := initiates "5.5.5"
def measReports (id : String) : Act := reconfOn measReporting id

/-! ## Causes -/

/-- Cause: the UE has measurement results for this measId and evaluates its reporting criteria. -/
def measEvaluates (id : String) : Act := meetsInRrc "measurement results for the reporting criteria of a measId" id
def measEvaluating {l : List Act} (x : RrcDeed l) : Bool := x.after (measEvaluates x.cause.value)
/-- The same item, among those of a list. -/
def measListed (items : List String) (group item : String) : Bool := items.any fun i => measOf group i == item

/-- To write a situation shortly: this deed, because of this cause, after these deeds. -/
def measAt {l : List Act} (cause deed : Act) (known : List Act := []) (done : Bool := true) (earlier : List Act := []) : RrcDeed l := siAfterDeeds (siOn cause deed known done) earlier

end FiveG.NrRrc
