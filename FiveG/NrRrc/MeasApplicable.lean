import FiveG.NrRrc.MeasConfig
import FiveG.NrRrc.MeasPerforming

/-! Which cells, relay UEs, pools and resources count for a measId (38.331 5.5.4.1, 5.5.1).

Each thing is a fact, `measThing "17" […]`, whose name is unique for the measId, with these fields: `kind`, one of the kinds below; `pci`, the physical cell identity of a cell; `SpCell`, for a serving cell that is the SpCell; `upper layers`, for a relay UE that meets their criteria. The fact says that the UE has detected it on the frequency of the measurement object, by its parameters, or that it is configured there. The lists of an object have one entry for each PCI, also those that the message gives by ranges. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

def measNear := "neighbour cell"
def measServingRelay := "serving relay UE"
def measRelay := "relay UE"
def measPoolKind := "transmission resource pool"
def measCliKind := "CLI measurement resource"
def measRxTxKind := "Rx-Tx time difference measurement resource"
def measRssiKind := "resource of rmtc-Config"
def measPsCell := "PSCell"

/-- The events of the report configuration, when it is eventTriggered. -/
def measOfEvent (r : RrcMessage) (events : List String) : Bool := r.says "reportType" "eventTriggered" && measSays r "eventId" events
def measIsPeriodical (r : RrcMessage) : Bool := r.says "reportType" "periodical"
/-- The cells of the kind "neighbour" that the SFTD measurement counts as its three strongest: the fields `strength` give the rank among the cells detected that are not excluded, "1" for the strongest. -/
def measRankOk (t : RrcMessage) : Bool := measSays t "strength" ["1", "2", "3"]
/-- Whether this thing counts for a measId with this report configuration and this object; none when the clause leaves it open. -/
def measCounted (r o t : RrcMessage) : Option Bool :=
  let pci := (t.get "pci").getD ""
  let isKind (k : String) : Bool := t.says "kind" k
  if r.says "measured" "NR sidelink" then if isKind measPoolKind then some (o.says "tx-PoolMeasToAddModList" ((t.get "pool").getD "")) else none
  else if measEventOrPeriodic r then
    if o.says "measObject" "measObjectNR" then
      if isKind measRssiKind then some (r.has "measRSSI-ReportConfig")
      else if measOfEvent r ["eventA1", "eventA2"] then some (isKind measServingKind)
      else if measOfEvent r ["eventX2"] then some (isKind measServingRelay)
      else if measOfEvent r ["eventD1", "eventD2", "eventH1", "eventH2"] then none
      else if isKind measNear || t.has "as neighbour" then some (if r.says "useAllowedCellList" "true" then o.says "allowedCellsToAddModList" pci else !o.says "excludedCellsToAddModList" pci) else none
    else if o.says "measObject" "measObjectEUTRA" then if isKind measNear || t.has "as neighbour" then some (!o.says "excludedCellsToAddModListEUTRAN" pci) else none
    else if o.says "measObject" "measObjectUTRA-FDD" then if isKind measNear && (measIsPeriodical r || measOfEvent r ["eventB1-UTRA-FDD", "eventB2-UTRA-FDD"]) then some (o.says "cellsToAddModList" pci) else none
    else if o.says "measObject" "measObjectRelay" && (measIsPeriodical r || measOfEvent r ["eventY1-Relay", "eventY2-Relay", "eventZ1-Relay"]) && isKind measRelay then some (t.has "upper layers") else none
  else if r.says "reportType" "reportCGI" then some (isKind measNear && r.says "cellForWhichToReportCGI" pci)
  else if r.says "reportType" "reportSFTD" then
    if r.says "reportSFTD-Meas" "true" then some (isKind measPsCell)
    else if o.says "measObject" "measObjectNR" && r.has "reportSFTD-NeighMeas" then
      if r.has "cellsForWhichToReportSFTD" then some (isKind measNear && r.says "cellsForWhichToReportSFTD" pci)
      else if isKind measNear && !o.says "excludedCellsToAddModList" pci && measRankOk t then none else some false
    else none
  else if measSays r "reportType" ["cli-Periodical", "cli-EventTriggered"] then if isKind measCliKind then some true else none
  else if r.says "reportType" "rxTxPeriodical" && isKind measRxTxKind then some true else none

/-- Deed: the UE considers this thing applicable for the measId that it evaluates. -/
def measApplicable := considering "thing applicable for the measId"
def measThingOf {l : List Act} (x : RrcDeed l) : RrcMessage := measHeld x measThingKind (reconfItem x)
/-- When it evaluates a measId, the UE considers applicable:
    with the reportType eventTriggered or periodical, on an object of NR, the resource of rmtc-Config if there is measRSSI-ReportConfig; for A1 and A2, only the serving cell; for X2, only the serving L2 U2N Relay UE; for periodical and the events other than A1, A2, D1, D2, X2, H1 and H2, each neighbour cell detected that is in allowedCellsToAddModList if useAllowedCellList is true, and otherwise that is not in excludedCellsToAddModList;
    on one of E-UTRA, each neighbour cell detected that is not in excludedCellsToAddModListEUTRAN; on one of UTRA-FDD, for periodical and the UTRA-FDD events, a neighbour cell of cellsToAddModList; on one of relay UEs, for periodical, Y1, Y2 and Z1, each relay UE detected that meets the criteria of upper layers;
    with reportCGI, the cell detected whose PCI is cellForWhichToReportCGI; with reportSFTD and reportSFTD-Meas true, the PSCell; with reportSFTD-NeighMeas on an object of NR, the neighbour cells detected whose PCI is in cellsForWhichToReportSFTD if this is there, and otherwise up to the three strongest ones that are not in excludedCellsToAddModList;
    with a CLI or an Rx-Tx reportType, all the resources of the object; with a report configuration for the NR sidelink, the pools of tx-PoolMeasToAddModList. It considers no other applicable among the things of these kinds. Which of the three strongest cells it takes is not judged. -/
abbrev measWhatApplies : Rule (RrcDeed [measApplicable]) where
  sources := [⟨"38.331", "5.5.4.1"⟩, ⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measEvaluating x ∧ x.is asSecurityOn ∧ (measLink x x.cause.value).isSome = true ∧ measHas x measThingKind (reconfItem x) = true ∧ (measCounted (measReportOf x x.cause.value) (measObjectOf x x.cause.value) (measThingOf x)).isSome = true
  demands x := x.done = (measCounted (measReportOf x x.cause.value) (measObjectOf x x.cause.value) (measThingOf x)).getD false
  respected := measAt (measEvaluates "MCG 3") (reconfOn measApplicable "17") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3")], measObject "MCG 2" [("measObject", "measObjectNR"), ("excludedCellsToAddModList", "18")], measThing "17" [("kind", measNear), ("pci", "17")]]
  broken := measAt (measEvaluates "MCG 3") (reconfOn measApplicable "17") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("useAllowedCellList", "true")], measObject "MCG 2" [("measObject", "measObjectNR"), ("allowedCellsToAddModList", "18")], measThing "17" [("kind", measNear), ("pci", "17")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measWhatApplies.watch : Watch measWhatApplies where read := rrcDeeds [measApplicable]

/-- Deed: the UE considers this serving cell as a neighbour cell for the measId. The fact on the cell then has the field `as neighbour`. -/
def measAsNeighbour := considering "serving cell as a neighbour cell for the measId"
/-- The events of NR that compare the SpCell with neighbours. -/
def measBothEvents : List String := ["eventA3", "eventA5", "eventA3H1", "eventA3H2", "eventA5H1", "eventA5H2"]
/-- For A3, A5, A3H1, A3H2, A5H1 and A5H2, when the SpCell is associated with another measurement object of NR than the neighbours, the UE considers as a neighbour each serving cell associated with the object of the neighbours, which is the one of the measId. For B1 and B2, it considers as a neighbour a serving cell on the E-UTRA frequency of the object.
    The field `SpCell object` of a serving cell's fact names the object of the SpCell, and `object` its own. -/
abbrev measServingAsNear : Rule (RrcDeed [measAsNeighbour]) where
  sources := [⟨"38.331", "5.5.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measEvaluating x ∧ x.is asSecurityOn ∧ (measThingOf x).says "kind" measServingKind ∧ (measThingOf x).has "SpCell" = false ∧ (measLink x x.cause.value).any (fun a => (measThingOf x).says "object" (word a.about) && !(measThingOf x).says "SpCell object" (word a.about)) = true ∧
    ((measOfEvent (measReportOf x x.cause.value) measBothEvents && (measObjectOf x x.cause.value).says "measObject" "measObjectNR") || (measOfEvent (measReportOf x x.cause.value) ["eventB1", "eventB2"] && (measObjectOf x x.cause.value).says "measObject" "measObjectEUTRA")) = true
  demands x := x.done = true
  respected := measAt (measEvaluates "MCG 3") (reconfOn measAsNeighbour "s1") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA5")], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "s1" [("kind", measServingKind), ("object", "MCG 2"), ("SpCell object", "MCG 4")]]
  broken := measAt (measEvaluates "MCG 3") (reconfOn measAsNeighbour "s1") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventB1")], measObject "MCG 2" [("measObject", "measObjectEUTRA")], measThing "s1" [("kind", measServingKind), ("object", "MCG 2")]] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measServingAsNear.watch : Watch measServingAsNear where read := rrcDeeds [measAsNeighbour]

/-- A UE evaluates an event A3 with a neighbour, an excluded neighbour and an SCell on the same object; then a periodical report on relay UEs. -/
def measApplicableScenario : List Event :=
  let link := [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2"]
  siCourse
  [siPlain (measEvaluates "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3")], measObject "MCG 2" [("measObject", "measObjectNR"), ("excludedCellsToAddModList", "18")], measThing "17" [("kind", measNear), ("pci", "17")], measThing "18" [("kind", measNear), ("pci", "18")],
     measThing "s1" [("kind", measServingKind), ("pci", "20"), ("object", "MCG 2"), ("SpCell object", "MCG 4"), ("as neighbour", present)]]) [reconfOn measAsNeighbour "s1", reconfOn measApplicable "17", reconfOn measApplicable "s1"] [reconfOn measApplicable "18"],
   siPlain (measEvaluates "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "periodical")], measObject "MCG 2" [("measObject", "measObjectRelay")], measThing "r1" [("kind", measRelay), ("upper layers", present)], measThing "r2" [("kind", measRelay)]]) [reconfOn measApplicable "r1"] [reconfOn measApplicable "r2"]]
def measApplicableSubject : Subject where
  title := "What counts for a measId"
  members := [⟨measWhatApplies.watch⟩, ⟨measServingAsNear.watch⟩]
  scenario := measApplicableScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
