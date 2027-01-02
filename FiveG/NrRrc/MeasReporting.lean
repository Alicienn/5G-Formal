import FiveG.NrRrc.MeasBeams
import FiveG.NrRrc.ReconfSubmission

/-! The measurement report (38.331 5.5.5.1): who sends it and how, the cells and the relay UEs that it holds, and what follows. The other parts of the report are in `MeasReportParts.lean`. The course is written as `MeasBeams.lean` says.

Serving cells are the facts `measServingWith`, with their results as numbers, `("ssb RSRP", 70)`. A neighbour cell is a `measThing` whose name is its PCI, with its measurement object in the field `object`, and `new` when results have come since the last periodical report, or since the measurement began. In the message, an entry of measResultServingMOList is a serving cell, which its servCellId names, and what the entry holds is named after it: `("RSRP of measResultServingCell of MCG 0", 70)`, `("measResultBestNeighCell of MCG 0", "17")`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## One report for several altitude events -/

/-- Fact: the reporting procedure was triggered for this measId, in the same evaluation. -/
def measTriggered (id : String) : Act := meetsInRrc "trigger of the measurement reporting" id
def measAltitude : List String := ["eventH1", "eventH2"]
def measCellAltitude : List String := ["eventA3H1", "eventA3H2", "eventA4H1", "eventA4H2", "eventA5H1", "eventA5H2"]
/-- The measIds triggered together for which one report is enough, each with the distance between its altitude threshold and the UE, the number `altitude difference` of its entry. -/
def measTogether {l : List Act} (x : RrcDeed l) : List (String × Nat) :=
  let r := measR x; let object := (measLink x x.cause.value).map fun a => word a.about
  if !measOfEvent r (measAltitude ++ measCellAltitude) then [] else
  (reconfMeasIds x).filterMap fun a =>
    let s := measReportOf x a.name
    if x.is (measTriggered a.name) && s.get "eventId" == r.get "eventId" && s.says "simulMultiTriggerSingleMeasReport" "true" && (measOfEvent r measAltitude || some (word a.about) == object) then ((measHeld x measEntryKind a.name).number "altitude difference").map (a.name, ·) else none
def measNearest (all : List (String × Nat)) : Nat := (all.map (·.2)).foldl min ((all.map (·.2)).headD 0)
def measSingleCases : List (Act × SiCase) :=
  let other (x : RrcDeed []) : Bool := (measTogether x).any fun (id, d) => id == reconfItem x && measNearest (measTogether x) < d
  [(measDropsEntry, other), (stops measPeriodic, fun x => other x && measRuns x measPeriodic (reconfItem x))]
/-- When the measId whose reporting starts has the event H1 or H2, the UE looks at all the entries of VarMeasReportList for which the reporting was triggered and whose report configuration has the same event with simulMultiTriggerSingleMeasReport true. It keeps the one whose altitude threshold is the nearest to the altitude of the UE, removes the others from the list and stops their periodical reporting timers that run.
    For A3H1, A3H2, A4H1, A4H2, A5H1 and A5H2, it does the same among the entries associated with the same measurement object. It does not remove the nearest one. Entries at the same smallest distance, and entries outside this group, are not judged. -/
abbrev measSingleReport : Rule (RrcDeed (measSingleCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ (measTogether x).any (·.1 == reconfItem x) = true ∧ ((measTogether x).filter (·.2 == measNearest (measTogether x))).length = 1 ∧ (x.deed.verb ≠ (stops "").verb ∨ x.cause.value ≠ reconfItem x ∨ siDue x measSingleCases)
  demands x := x.done = siDue x measSingleCases
  respected := siOn (measReportStarts "MCG 3") (reconfOn measDropsEntry "MCG 4") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 5" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventH1"), ("simulMultiTriggerSingleMeasReport", "true")], measReport "MCG 5" [("reportType", "eventTriggered"), ("eventId", "eventH1"), ("simulMultiTriggerSingleMeasReport", "true")],
  measTriggered "MCG 3", measTriggered "MCG 4", measEntry "MCG 3" [] [("altitude difference", 2)], measEntry "MCG 4" [] [("altitude difference", 30)]]
  broken := siOn (measReportStarts "MCG 3") (reconfOn measDropsEntry "MCG 3") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 5" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3H1"), ("simulMultiTriggerSingleMeasReport", "true")], measReport "MCG 5" [("reportType", "eventTriggered"), ("eventId", "eventA3H1"), ("simulMultiTriggerSingleMeasReport", "true")],
  measTriggered "MCG 3", measTriggered "MCG 4", measEntry "MCG 3" [] [("altitude difference", 2)], measEntry "MCG 4" [] [("altitude difference", 30)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSingleReport.watch : Watch measSingleReport where read := rrcDeeds (measSingleCases.map (·.1))

/-! ## The message, and its way -/

/-- In the reporting for a measId, the UE submits a MeasurementReport whose measId is the one that triggered it. The rule leaves out a measId whose entry the UE has just removed in favour of another one. -/
abbrev measReportSent : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩, ⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ x.is asSecurityOn ∧ x.didEarlier (reconfOn measDropsEntry x.cause.value) = false
  demands x := x.done = true ∧ x.cause.value = measOf (measGroup x.cause.value) ((x.sent.get "measId").getD "")
  respected := siOn (measReportStarts "SCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3")] }) [asSecurityOn, reconfMeasId "SCG 3" "SCG 1" "SCG 2"]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "4")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportSent.watch : Watch measReportSent where read := rrcDeeds [submission measurementReport]

/-- Deed: the UE submits the MeasurementReport to lower layers in this way. -/
def measVia (way : String) : Act := { verb := "submits MeasurementReport", name := way }
def measViaIrat := "on SRB1, in the E-UTRA ULInformationTransferIRAT, as 36.331 5.6.28"
def measViaSrb3 := "on SRB3"
def measViaLteTransfer := "in the E-UTRA ULInformationTransferMRDC, as 36.331"
def measViaTransfer := "on SRB1, in ULInformationTransferMRDC, as 5.7.2a.3"
def measViaSrb1 := "on SRB1"
/-- Fact: the measurement was configured by a sl-ConfigDedicatedNR received within an RRCConnectionReconfiguration. -/
def measFromLte := fact "with the measurement reporting configured by sl-ConfigDedicatedNR within RRCConnectionReconfiguration"
def measWayOf {l : List Act} (x : RrcDeed l) : String :=
  let srb3 := x.is (established "SRB3") && !x.is reconfScgDeactivated
  if x.is measFromLte then measViaIrat else if reconfInEnDc x then if srb3 then measViaSrb3 else measViaLteTransfer
  else if reconfInNrDc x && measGroup x.cause.value == "SCG" then if srb3 then measViaSrb3 else measViaTransfer else measViaSrb1
def measWays : List Act := [measViaIrat, measViaSrb3, measViaLteTransfer, measViaTransfer, measViaSrb1].map measVia
/-- The UE submits the MeasurementReport in one way and in no other. If a sl-ConfigDedicatedNR within RRCConnectionReconfiguration configured the reporting: on SRB1, inside the E-UTRA message ULInformationTransferIRAT. Otherwise, in (NG)EN-DC: on SRB3 if it is configured and the SCG is not deactivated, and if not inside the E-UTRA message ULInformationTransferMRDC. Otherwise, in NR-DC for a measurement of the SCG: on SRB3 under the same conditions, and if not on SRB1 inside the NR message ULInformationTransferMRDC. In NR-DC for a measurement of the MCG, it is on SRB1. In the other cases the text names no bearer, and SRB1 is the one that is left. -/
abbrev measReportWay : Rule (RrcDeed measWays) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ x.is asSecurityOn ∧ x.didEarlier (reconfOn measDropsEntry x.cause.value) = false
  demands x := x.done = (x.deed.name == measWayOf x)
  respected := siOn (measReportStarts "SCG 3") (measVia measViaTransfer) [asSecurityOn, generalNrScg, established "SRB3", reconfScgDeactivated, reconfMeasId "SCG 3" "SCG 1" "SCG 2"]
  broken := siOn (measReportStarts "SCG 3") (measVia measViaSrb1) [asSecurityOn, generalNrScgOfLte, reconfMeasId "SCG 3" "SCG 1" "SCG 2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportWay.watch : Watch measReportWay where read := rrcDeeds measWays

/-! ## The serving cells -/

/-- Fact: this serving cell, with its configuration and its results. -/
def measServingWith (cell : String) (fields : List (String × String)) (results : List (String × Nat)) : Act := measHolds measServingKind cell fields results
def measNamesOf {l : List Act} (x : RrcDeed l) (kind : String) : List String := (x.known.filterMap fun a => if a.verb == (measHolds "" "" [] []).verb && a.name == kind then some a.value else none).eraseDups
def measHasMo (c : RrcMessage) : Bool := c.has "servingCellMO" || c.has "servingCellMO-OD"
def measServings {l : List Act} (x : RrcDeed l) (group : String) : List String := (measNamesOf x measServingKind).filter fun c => measGroup c == group && measHasMo (measHeld x measServingKind c)
def measQuantityNames : List String := ["RSRP", "RSRQ", "SINR"]
def measHasResults (c : RrcMessage) (rs : String) : Bool := measQuantityNames.any fun q => (c.number (rs ++ " " ++ q)).isSome
/-- The signal of the results of a serving cell in the report: rsType if the report configuration has it, otherwise SSB if it has results, otherwise CSI-RS; none without results. -/
def measServingSignal (r c : RrcMessage) : Option String := if r.has "rsType" then (r.get "rsType").filter (measHasResults c) else ["ssb", "csi-rs"].find? (measHasResults c)
/-- The entry of the report on this serving cell has its results, those of this signal and no others. -/
def measServingSaid {l : List Act} (x : RrcDeed l) (cell : String) : Bool :=
  let c := measHeld x measServingKind cell; let s := measServingSignal (measR x) c; let e := resumeEntryOf "measResultServingCell" cell
  x.sent.get (resumeEntryOf "signal" e) == s && measQuantityNames.all fun q => x.sent.number (resumeEntryOf q e) == s.bind fun rs => c.number (rs ++ " " ++ q)
/-- The neighbour cells measured on this object, with their results in this quantity. -/
def measNearOn {l : List Act} (x : RrcDeed l) (object name : String) : List (String × Nat) := (measThings x).filterMap fun t => if t.says "kind" measNear && t.says "object" object then (t.number name).map (t.name, ·) else none
/-- The best of these cells: by RSRP if one has it, otherwise by RSRQ if one has it, otherwise by SINR. -/
def measBestOn {l : List Act} (x : RrcDeed l) (object rs : String) : List (String × Nat) := ((measQuantityNames.map fun q => measNearOn x object (rs ++ " " ++ q)).find? (· != [])).getD []
/-- What the report says in this field of the best neighbour on the object of a serving cell is right; when it is not due, it says nothing. -/
def measBestSaid {l : List Act} (x : RrcDeed l) (due : Bool) (field cell object : String) : Bool :=
  let rs := measSignal (measR x); let e := resumeEntryOf field cell; let all := if due then measBestOn x object rs else []
  measTop 1 all (x.sent.all e) && measQuantityNames.all fun q =>
    x.sent.number (resumeEntryOf q e) == if all != [] && (measR x).says "reportQuantityCell" q then (measHeld x measThingKind ((x.sent.get e).getD "")).number (rs ++ " " ++ q) else none
/-- The object has the resources of the signal of the report. -/
def measObjectFits {l : List Act} (x : RrcDeed l) (object : String) : Bool := (measR x).has "rsType" && (measHeld x measObjectKind object).has (measMobility (measSignal (measR x)))
/-- The best neighbour is due on this object: it is not the one of the measId, and a measId of the list uses it. -/
def measBestDue {l : List Act} (x : RrcDeed l) (object : String) : Bool :=
  (measR x).has "reportAddNeighMeas" && measObjectFits x object && (reconfMeasIds x).any (fun a => word a.about == object) && !(measLink x x.cause.value).any fun a => word a.about == object
/-- measResultServingMOList has one entry for each NR serving cell of the cell group with servingCellMO or servingCellMO-OD, with its servCellId, and no other. The entry has the RSRP, the RSRQ and the SINR that are available for the cell: on the rsType of the report configuration if this has one; otherwise on SSB if there are results, and if not on CSI-RS. Without results on this signal it has none. -/
abbrev measReportServing : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := (let cells := measServings x (measGroup x.cause.value); let said := x.sent.all "measResultServingMOList"; said.length == cells.length && cells.all fun c => said.contains c && measServingSaid x c) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultServingMOList", "MCG 0"), ("signal of measResultServingCell of MCG 0", "ssb")], numbers := [("RSRP of measResultServingCell of MCG 0", 70), ("RSRQ of measResultServingCell of MCG 0", 60)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("rsType", "ssb")], measServingWith "MCG 0" [("servingCellMO", "MCG 2")] [("ssb RSRP", 70), ("ssb RSRQ", 60)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultServingMOList", "MCG 0"), ("signal of measResultServingCell of MCG 0", "csi-rs")], numbers := [("RSRP of measResultServingCell of MCG 0", 71)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("rsType", "ssb")], measServingWith "MCG 0" [("servingCellMO", "MCG 2")] [("ssb RSRP", 70), ("csi-rs RSRP", 71)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportServing.watch : Watch measReportServing where read := rrcDeeds [submission measurementReport]

/-- With reportAddNeighMeas, for each serving cell whose servingCellMO is an object that a measId of the list uses, other than the object of the measId that triggered the report, and that has the resources of the rsType, the entry of this serving cell has measResultBestNeighCell: the non-serving cell of this object with the highest RSRP if results in RSRP are available on the object, otherwise with the highest RSRQ if there are some, otherwise with the highest SINR; with its physCellId and its available results in the quantities of reportQuantityCell, on the rsType. In the other cases the entry has no best neighbour. -/
abbrev measReportBest : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := ((measServings x (measGroup x.cause.value)).all fun c => let o := (measHeld x measServingKind c).get "servingCellMO"; measBestSaid x (o.any (measBestDue x)) "measResultBestNeighCell" c (o.getD "")) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultServingMOList", "MCG 1"), ("measResultBestNeighCell of MCG 1", "18")], numbers := [("RSRP of measResultBestNeighCell of MCG 1", 65)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 1" "MCG 5", measReport "MCG 1" [("rsType", "ssb"), ("reportAddNeighMeas", setupValue), ("reportQuantityCell", "RSRP")], measServingWith "MCG 1" [("servingCellMO", "MCG 5")] [], measObject "MCG 5" [("ssb-ConfigMobility", present)],
     measThing "17" [("kind", measNear), ("object", "MCG 5")] [("ssb RSRP", 60)], measThing "18" [("kind", measNear), ("object", "MCG 5")] [("ssb RSRP", 65)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultServingMOList", "MCG 0"), ("measResultBestNeighCell of MCG 0", "17")], numbers := [("RSRP of measResultBestNeighCell of MCG 0", 60)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("rsType", "ssb"), ("reportAddNeighMeas", setupValue), ("reportQuantityCell", "RSRP")], measServingWith "MCG 0" [("servingCellMO", "MCG 2")] [], measObject "MCG 2" [("ssb-ConfigMobility", present)], measThing "17" [("kind", measNear), ("object", "MCG 2")] [("ssb RSRP", 60)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportBest.watch : Watch measReportBest where read := rrcDeeds [submission measurementReport]

/-! ## The serving cells of the SCG, in a report for the MCG -/

def measNrScgEvents : List String := ["eventA3", "eventA4", "eventA5"] ++ measCellAltitude
def measScgNrDue {l : List Act} (x : RrcDeed l) : Bool := measOfEvent (measR x) measNrScgEvents && reconfInNrDc x && measGroup x.cause.value == "MCG"
def measScgLteDue {l : List Act} (x : RrcDeed l) : Bool := measOfEvent (measR x) (measNrScgEvents ++ ["eventB1", "eventB2"]) && x.is generalEutraScg && measGroup x.cause.value == "MCG"
def measNrScgList := "measResultServFreqListNR-SCG"
def measLteScgList := "measResultServFreqListEUTRA-SCG"
/-- The entry of this serving cell of the SCG has what it must. -/
def measScgSaid {l : List Act} (x : RrcDeed l) (cell : String) : Bool :=
  let c := measHeld x measServingKind cell; let object := (c.get "servingCellMO").getD ""; let o := measHeld x measObjectKind object; let s := measServingSignal (measR x) c
  measServingSaid x cell && x.sent.get (resumeEntryOf "ssbFrequency" cell) == (if s == some "ssb" then o.get "ssbFrequency" else none) && x.sent.get (resumeEntryOf "refFreqCSI-RS" cell) == (if s == some "csi-rs" then o.get "refFreqCSI-RS" else none) &&
  measBestSaid x ((measR x).has "reportAddNeighMeas" && measObjectFits x object) "measResultNeighCellListNR" cell object
/-- In NR-DC, a report for a measId of the MCG with the event A3, A4, A5, A3H1, A3H2, A4H1, A4H2, A5H1 or A5H2 has measResultServFreqListNR-SCG, with an entry for each NR serving cell of the SCG with servingCellMO. By the results available under the measurement configuration of the SCG, the entry has the RSRP, the RSRQ and the available SINR of the cell, on the rsType of the report configuration, or, without it, on SSB if there are results and on CSI-RS if not; with results on SSB, the ssbFrequency of the object of the cell; with results on CSI-RS, its refFreqCSI-RS; and, with reportAddNeighMeas and when this object has the resources of the rsType, in measResultNeighCellListNR, one entry for the best non-serving cell of the object, chosen and described as the best neighbour of measResultServingMOList. In another case the report does not have this list. -/
abbrev measReportScgNr : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := (let said := x.sent.all measNrScgList; if measScgNrDue x then let cells := (measServings x "SCG").filter fun c => (measHeld x measServingKind c).has "servingCellMO"; said.length == cells.length && cells.all fun c => said.contains c && measScgSaid x c else said == []) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNrScgList, "SCG 0"), ("signal of measResultServingCell of SCG 0", "ssb"), ("ssbFrequency of SCG 0", "640000")], numbers := [("RSRP of measResultServingCell of SCG 0", 70)] })
    [asSecurityOn, generalNrScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA4"), ("rsType", "ssb")], measObject "SCG 2" [("ssbFrequency", "640000")], measServingWith "SCG 0" [("servingCellMO", "SCG 2")] [("ssb RSRP", 70)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3")] })
    [asSecurityOn, generalNrScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("rsType", "ssb")], measServingWith "SCG 0" [("servingCellMO", "SCG 2")] [("ssb RSRP", 70)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportScgNr.watch : Watch measReportScgNr where read := rrcDeeds [submission measurementReport]

/-- Fact: this E-UTRA serving frequency of the SCG, with the results that the measurement configuration of the SCG asks for and that are available. -/
def measLteKind := "E-UTRA serving frequency of the SCG"
def measLteServing (frequency : String) (results : List (String × Nat)) : Act := measHolds measLteKind frequency [] results
/-- In NE-DC, a report for a measId of the MCG with the event A3, A4, A5, B1, B2, A3H1, A3H2, A4H1, A4H2, A5H1 or A5H2 has measResultServFreqListEUTRA-SCG, with an entry for each E-UTRA serving frequency of the SCG: its carrierFreq, and in measResultServingCell the results that the configuration of the SCG asks for and that are available. With reportAddNeighMeas, the entry also has in measResultBestNeighCell the best non-serving cell on this frequency by RSRP; without it, none. In another case the report does not have this list. -/
abbrev measReportScgLte : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := (let said := x.sent.all measLteScgList; let all := measNamesOf x measLteKind
  if measScgLteDue x then said.length == all.length && all.all fun f => said.contains f && (measQuantityNames.all fun q => x.sent.number (resumeEntryOf q (resumeEntryOf "measResultServingCell" f)) == (measHeld x measLteKind f).number q) &&
    measTop 1 (if (measR x).has "reportAddNeighMeas" then measNearOn x f "RSRP" else []) (x.sent.all (resumeEntryOf "measResultBestNeighCell" f)) else said == []) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measLteScgList, "1850")], numbers := [("RSRP of measResultServingCell of 1850", 50)] }) [asSecurityOn, generalEutraScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventB1")], measLteServing "1850" [("RSRP", 50)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measLteScgList, "1850")], numbers := [("RSRP of measResultServingCell of 1850", 50)] }) [asSecurityOn, generalEutraScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical")], measLteServing "1850" [("RSRP", 50)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportScgLte.watch : Watch measReportScgLte where read := rrcDeeds [submission measurementReport]

/-! ## The neighbour cells and the relay UEs -/

def measNearList := "measResultNeighCells"
def measRelayList := "sl-MeasResultsCandRelay"
def measOnRelay (o : RrcMessage) : Bool := o.says "measObject" "measObjectRelay"
/-- The cells, or the relay UEs, that a report is for: for an event, those of the list of the entry; for a periodical report, the applicable ones with new results. An event on the UE itself is left out: the clause does not say which cells are applicable then. -/
def measToReport {l : List Act} (x : RrcDeed l) : List RrcMessage :=
  let r := measR x; let o := measO x; let e := measHeld x measEntryKind x.cause.value
  if r.says "reportType" "eventTriggered" then (measThings x).filter fun t => (measListOf r).any fun f => (f == "cellsTriggeredList" || f == "relaysTriggeredList") && e.says f t.name
  else if measIsPeriodical r then (measThings x).filter fun t => (t.says "kind" measNear || t.says "kind" measRelay) && measCounted r o t == some true && t.has "new" else []
/-- The name of the results of the cells of this object, on the signal of the report for NR. -/
def measResultName (r o : RrcMessage) (quantity : String) : String := if measOnNr o then measSignal r ++ " " ++ quantity else quantity
def measCellPart (r o : RrcMessage) : String := if measOnNr o then if measSignal r == "ssb" then "resultsSSB-Cell" else "resultsCSI-RS-Cell" else "measResult"
def measRanked (x : List RrcMessage) (name : String) : List (String × Nat) := x.filterMap fun t => (t.number name).map (t.name, ·)
/-- The report is for cells, or for relay UEs, of which the sorting quantity is known for all. -/
def measListJudged {l : List Act} (x : RrcDeed l) (relay : Bool) : Bool :=
  let r := measR x; let o := measO x
  measIsReport x && measTypeIn r ["eventTriggered", "periodical"] && measOnRelay o == relay && !measOfEvent r measOwnEvents && !r.says "measured" "NR sidelink" && (relay || (measSortBy r o).isSome) && (measToReport x).all fun t => (t.number (if relay then "SD-RSRP" else measResultName r o ((measSortBy r o).getD ""))).isSome
/-- measResultNeighCells has the best neighbour cells, up to maxReportCells, in decreasing order of the sorting quantity. With an event on cells, they are taken from cellsTriggeredList; in a periodical report, from the applicable cells with new results since the last periodical report, or since the measurement began or was reset.
    Each has its physCellId and its filtered results in the reporting quantities of the report configuration, and in no other: for an object of NR, those of reportQuantityCell, in resultsSSB-Cell for the rsType ssb and in resultsCSI-RS-Cell for csi-rs; for one of E-UTRA, those of reportQuantity; for one of UTRA-FDD, those of reportQuantityUTRA-FDD. Without such a cell, the report has no such list. Reports on relay UEs and for D1, D2, H1 and H2 are not judged here. -/
abbrev measReportNear : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩, ⟨"38.331", "5.5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measListJudged x false
  demands x := (let r := measR x; let o := measO x
  measTop ((r.number "maxReportCells").getD 0) (measRanked (measToReport x) (measResultName r o ((measSortBy r o).getD ""))) (x.sent.all measNearList) &&
  (x.sent.all measNearList).all fun c => ["RSRP", "RSRQ", "SINR", "RSCP", "EcN0"].all fun q => x.sent.number (resumeEntryOf q (resumeEntryOf (measCellPart r o) c)) == if r.says (measQuantityField o) q then (measHeld x measThingKind c).number (measResultName r o q) else none) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNearList, "18"), (measNearList, "17")], numbers := [("RSRP of resultsSSB-Cell of 17", 60), ("RSRP of resultsSSB-Cell of 18", 65)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("quantity of a3-Offset", "RSRP"), ("rsType", "ssb"), ("reportQuantityCell", "RSRP")] [("maxReportCells", 4)], measObject "MCG 2" [("measObject", "measObjectNR")],
     measEntry "MCG 3" [("cellsTriggeredList", "17"), ("cellsTriggeredList", "18")], measThing "17" [("kind", measNear)] [("ssb RSRP", 60)], measThing "18" [("kind", measNear)] [("ssb RSRP", 65)], measThing "19" [("kind", measNear)] [("ssb RSRP", 50)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNearList, "17"), (measNearList, "18")], numbers := [("RSRP of measResult of 17", 60), ("RSRP of measResult of 18", 65)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("reportQuantity", "RSRP")] [("maxReportCells", 1)], measObject "MCG 2" [("measObject", "measObjectEUTRA")],
     measThing "17" [("kind", measNear), ("pci", "17"), ("new", present)] [("RSRP", 60)], measThing "18" [("kind", measNear), ("pci", "18"), ("new", present)] [("RSRP", 65)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportNear.watch : Watch measReportNear where read := rrcDeeds [submission measurementReport]

/-- The object does not rule out this neighbour cell: with useAllowedCellList it is in the allowed list, without it, outside the excluded one. -/
def measOnAllowed (r o t : RrcMessage) : Bool := let pci := (t.get "pci").getD t.name; if r.says "useAllowedCellList" "true" then o.says "allowedCellsToAddModList" pci else !o.says "excludedCellsToAddModList" pci
/-- In a report for the event D1, D2, H1 or H2, measResultNeighCells has neighbour cells of the object of the measId with new results since the last periodical report, or since the measurement began or was reset: all of them, or maxReportCells of them when there are more. Each has its filtered results in the reporting quantities of the report configuration, and in no other. The clauses say neither which cells are applicable for these events nor which quantity sorts them, so which of more cells than maxReportCells are taken, and their order, are not judged, nor a cell that the lists of the object exclude or do not allow. -/
abbrev measReportOwn : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x ∧ measOfEvent (measR x) measOwnEvents ∧ measTypeIn (measR x) ["eventTriggered"] ∧ (measR x).says "measured" "NR sidelink" = false ∧ measOnNr (measO x)
  demands x := (let r := measR x; let o := measO x; let said := x.sent.all measNearList
  let fresh := (measThings x).filter fun t => t.says "kind" measNear && t.has "new" && measOnAllowed r o t
  let most := min ((r.number "maxReportCells").getD 0) fresh.length
  said.eraseDups.length == said.length && decide (most ≤ said.length) && decide (said.length ≤ (r.number "maxReportCells").getD 0) && said.all fun c => (measHeld x measThingKind c).has "new" && ["RSRP", "RSRQ", "SINR"].all fun q => x.sent.number (resumeEntryOf q (resumeEntryOf (measCellPart r o) c)) == if r.says "reportQuantityCell" q then (measHeld x measThingKind c).number (measResultName r o q) else none) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNearList, "17")], numbers := [("RSRP of resultsSSB-Cell of 17", 60)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventH1"), ("rsType", "ssb"), ("reportQuantityCell", "RSRP")] [("maxReportCells", 4)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "17" [("kind", measNear), ("new", present)] [("ssb RSRP", 60)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNearList, "17")], numbers := [("RSRP of resultsSSB-Cell of 17", 60)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventD1"), ("rsType", "ssb"), ("reportQuantityCell", "RSRP")] [("maxReportCells", 4)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "17" [("kind", measNear)] [("ssb RSRP", 60)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportOwn.watch : Watch measReportOwn where read := rrcDeeds [submission measurementReport]

def measHopSupport := supporting "remoteUE-MH-OperationL2"
def measIdleRelaySupport := supporting "multipathRemoteUE-PC5L2 and the reporting of relay UEs in RRC_IDLE and RRC_INACTIVE"
/-- maxNrofRelayMeas. -/
def measMaxRelays : Nat := 32
/-- A measurement report on candidate L2 U2N Relay UEs has in sl-MeasResultsCandRelay the best ones, up to maxNrofRelayMeas, in decreasing order of their results: with an event, from relaysTriggeredList; in a periodical report, from the applicable ones with new results. Each has:
    in cellIdentity, the cellAccessRelatedInfo of the discovery message received from it; in sl-RelayUE-Identity, its Source L2 ID; in sl-MeasResult, its SD-RSRP;
    if the UE supports remoteUE-MH-OperationL2, sl-RelayUE-HopType, single-hop or multi-hop as the relay service that it offers; if the UE supports multipathRemoteUE-PC5L2 and the reporting of relay UEs in RRC_IDLE and RRC_INACTIVE, and the discovery message has sl-RelayIndication, sl-RelayIndicationMP. Outside these conditions the last two are absent. Without such a relay UE, the report has no such list. -/
abbrev measReportRelays : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩, ⟨"38.331", "5.5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measListJudged x true
  demands x := (measTop measMaxRelays (measRanked (measToReport x) "SD-RSRP") (x.sent.all measRelayList) && (x.sent.all measRelayList).all fun c =>
  let t := measHeld x measThingKind c; let said (f : String) : Option String := x.sent.get (resumeEntryOf f c)
  said "cellIdentity" == t.get "cellAccessRelatedInfo" && said "sl-RelayUE-Identity" == t.get "Source L2 ID" && x.sent.number (resumeEntryOf "sl-MeasResult" c) == t.number "SD-RSRP" &&
  said "sl-RelayUE-HopType" == (if x.is measHopSupport then t.get "hop" else none) && (said "sl-RelayIndicationMP").isSome == (x.is measIdleRelaySupport && t.has "sl-RelayIndication")) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measRelayList, "r1"), ("cellIdentity of r1", "c1"), ("sl-RelayUE-Identity of r1", "a1"), ("sl-RelayUE-HopType of r1", "multi-hop")], numbers := [("sl-MeasResult of r1", 60)] })
    [asSecurityOn, measHopSupport, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventY2-Relay")], measObject "MCG 2" [("measObject", "measObjectRelay")], measEntry "MCG 3" [("relaysTriggeredList", "r1")], measThing "r1" [("kind", measRelay), ("cellAccessRelatedInfo", "c1"), ("Source L2 ID", "a1"), ("hop", "multi-hop")] [("SD-RSRP", 60)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measRelayList, "r1"), ("cellIdentity of r1", "c1")], numbers := [("sl-MeasResult of r1", 60)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical")], measObject "MCG 2" [("measObject", "measObjectRelay")], measThing "r1" [("kind", measRelay), ("upper layers", present), ("new", present), ("cellAccessRelatedInfo", "c1"), ("Source L2 ID", "a1")] [("SD-RSRP", 60)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportRelays.watch : Watch measReportRelays where read := rrcDeeds [submission measurementReport]

/-- Fact: the serving relay UE, with what its discovery message says. Fact: the UE measures it by its SL-RSRP. Fact: the UE supports sl-MeasQuantity. -/
def measServingRelayKind := "serving L2 U2N Relay UE"
def measServingRelayWith (fields : List (String × String)) (results : List (String × Nat)) : Act := measHolds measServingRelayKind "" fields results
def measBySlRsrp := fact "measuring its serving relay UE by the SL-RSRP"
def measQuantitySupport := supporting "sl-MeasQuantity"
def measServingRelayField := "sl-MeasResultServingRelay"
/-- A UE that acts as an L2 U2N Remote UE has in its report sl-MeasResultServingRelay, with the cellAccessRelatedInfo of the discovery message of its serving relay UE in cellIdentity, the Source L2 ID of this relay UE in sl-RelayUE-Identity, and in sl-MeasResult its SL-RSRP if the measurement is based on it, and otherwise its SD-RSRP. If the UE supports it, sl-MeasQuantity says which: sl-rsrp or sd-rsrp. Another UE does not have this field. -/
abbrev measReportServingRelay : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x ∧ (x.isNot remoteUe ∨ measHas x measServingRelayKind "")
  demands x := (let t := measHeld x measServingRelayKind ""; let said (f : String) : Option String := x.sent.get (resumeEntryOf f measServingRelayField); let sl := x.is measBySlRsrp
  if x.is remoteUe then x.sent.has measServingRelayField && said "cellIdentity" == t.get "cellAccessRelatedInfo" && said "sl-RelayUE-Identity" == t.get "Source L2 ID" && x.sent.number (resumeEntryOf "sl-MeasResult" measServingRelayField) == t.number (if sl then "SL-RSRP" else "SD-RSRP") &&
    said "sl-MeasQuantity" == (if x.is measQuantitySupport then some (if sl then "sl-rsrp" else "sd-rsrp") else none) else !x.sent.has measServingRelayField) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measServingRelayField, present), ("cellIdentity of sl-MeasResultServingRelay", "c1"), ("sl-RelayUE-Identity of sl-MeasResultServingRelay", "a1"), ("sl-MeasQuantity of sl-MeasResultServingRelay", "sd-rsrp")], numbers := [("sl-MeasResult of sl-MeasResultServingRelay", 55)] })
    [asSecurityOn, remoteUe, measQuantitySupport, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measServingRelayWith [("cellAccessRelatedInfo", "c1"), ("Source L2 ID", "a1")] [("SD-RSRP", 55)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3")] }) [asSecurityOn, remoteUe, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measServingRelayWith [("cellAccessRelatedInfo", "c1"), ("Source L2 ID", "a1")] [("SD-RSRP", 55)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportServingRelay.watch : Watch measReportServingRelay where read := rrcDeeds [submission measurementReport]

/-- In a report for an event with enteringLeavingReport, the UE sets entering to true for each NR cell of measResultNeighCells that has met the entering condition and has just been put in cellsTriggeredList, and for no other; and when cellsMetLeavingCond of the entry has cells, it has them all in cellsMetReportOnLeaveList, and no other. In another report, and when there is nothing to say, neither is there. The fields `just entered` and `cellsMetLeavingCond` of the entry name these cells. -/
abbrev measReportEntering : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := (let on := (measR x).says "reportType" "eventTriggered" && (measR x).has "enteringLeavingReport"; let e := measHeld x measEntryKind x.cause.value
  let left := if on then e.all "cellsMetLeavingCond" else []; let said := x.sent.all "cellsMetReportOnLeaveList"
  ((x.sent.all measNearList).all fun c => x.sent.says (resumeEntryOf "entering" c) "true" == (on && measOnNr (measO x) && e.says "just entered" c)) && said.length == left.length && left.all said.contains) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNearList, "17"), (measNearList, "18"), ("entering of 18", "true"), ("cellsMetReportOnLeaveList", "19")] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("enteringLeavingReport", "true")], measObject "MCG 2" [("measObject", "measObjectNR")], measEntry "MCG 3" [("cellsTriggeredList", "17"), ("cellsTriggeredList", "18"), ("just entered", "18"), ("cellsMetLeavingCond", "19")]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNearList, "17"), ("entering of 17", "true")] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("enteringLeavingReport", "true")], measObject "MCG 2" [("measObject", "measObjectNR")], measEntry "MCG 3" [("cellsTriggeredList", "17")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportEntering.watch : Watch measReportEntering where read := rrcDeeds [submission measurementReport]

/-! ## After the report -/

/-- Deed: the UE sets reportedBestNeighbourCell of the entry to these cells, the best first. -/
def measRemembering := "setting of reportedBestNeighbourCell in VarMeasReportList"
def measRemembers (id : String) (cells : List String) : Act := rcfAct measRemembering id (cells.map (("cell", ·)))
/-- For an event with reportOnBestCellChange, the UE sets reportedBestNeighbourCell of the entry to the first cell of measResultNeighCells with n1, and to the first and, if there is one, the second with n2. These are the best cells of the list that the report takes its cells from. It does not do so for another measId, in another order, or without reportOnBestCellChange. -/
abbrev measRemembersBest : Rule (RrcDeed [rcfKind measRemembering]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ (measToReport x).all (fun t => (t.number (measResultName (measR x) (measO x) ((measSortBy (measR x) (measO x)).getD ""))).isSome) = true
  demands x := let r := measR x; let n := if !r.says "reportType" "eventTriggered" then 0 else if r.says "reportOnBestCellChange" "n1" then 1 else if r.says "reportOnBestCellChange" "n2" then 2 else 0
  if n = 0 ∨ measToReport x = [] then x.done = false else if (rcfEntry x).name = x.cause.value ∧ measTop n (measRanked (measToReport x) (measResultName r (measO x) ((measSortBy r (measO x)).getD ""))) ((rcfEntry x).all "cell") = true then x.done = true else x.done = false
  respected := siOn (measReportStarts "MCG 3") (measRemembers "MCG 3" ["18", "17"]) [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("quantity of a3-Offset", "RSRP"), ("rsType", "ssb"), ("reportOnBestCellChange", "n2")], measObject "MCG 2" [("measObject", "measObjectNR")],
     measEntry "MCG 3" [("cellsTriggeredList", "17"), ("cellsTriggeredList", "18")], measThing "17" [("kind", measNear)] [("ssb RSRP", 60)], measThing "18" [("kind", measNear)] [("ssb RSRP", 65)]]
  broken := siOn (measReportStarts "MCG 3") (measRemembers "MCG 3" ["17"]) [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("quantity of a3-Offset", "RSRP"), ("rsType", "ssb"), ("reportOnBestCellChange", "n1")], measObject "MCG 2" [("measObject", "measObjectNR")],
     measEntry "MCG 3" [("cellsTriggeredList", "17"), ("cellsTriggeredList", "18")], measThing "17" [("kind", measNear)] [("ssb RSRP", 60)], measThing "18" [("kind", measNear)] [("ssb RSRP", 65)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measRemembersBest.watch : Watch measRemembersBest where read := rrcDeeds [rcfKind measRemembering]

/-- More reports follow this one. -/
def measGoesOn (x : RrcDeed []) : Bool := measMoreDue (measR x) (measSentSoFar x x.cause.value + 1)
def measFinished (x : RrcDeed []) : Bool := !measGoesOn x && measSays (measR x) "reportType" measFirstKinds
def measAfterCases : List (Act × SiCase) :=
  [(stops measPeriodic, measSame fun x => measRuns x measPeriodic x.cause.value), (measDropsEntry, measSame fun x => measFinished x && measHas x measEntryKind x.cause.value), (reconfDropsMeasId, measSame measFinished)] ++
  measIntervals.map fun v => (measRestarts v, measSame fun x => measGoesOn x && (measR x).says "reportInterval" v)
/-- After it has set the contents of the report, the UE stops the periodical reporting timer of the measId if it runs. With the report counted, if numberOfReportsSent is below reportAmount, it starts this timer with the value of reportInterval. Otherwise, for the reportType periodical, cli-Periodical and rxTxPeriodical, it removes the entry of the measId from VarMeasReportList and the measId from measIdList; for the others it removes neither. It starts the timer in no other case and with no other value. -/
abbrev measAfterReport : Rule (RrcDeed (measAfterCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ reconfItem x = x.cause.value ∧ (measTogether x).length ≤ 1
  demands x := x.done = siDue x measAfterCases
  respected := siOn (measReportStarts "MCG 3") (reconfOn (measRestarts "ms480") "MCG 3") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("reportInterval", "ms480")] [("reportAmount", 4)], measEntry "MCG 3" [] [("numberOfReportsSent", 2)]]
  broken := siOn (measReportStarts "MCG 3") (reconfOn (measRestarts "ms480") "MCG 3") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("reportInterval", "ms480")] [("reportAmount", 4)], measEntry "MCG 3" [] [("numberOfReportsSent", 3)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measAfterReport.watch : Watch measAfterReport where read := rrcDeeds (measAfterCases.map (·.1))

/-- With each report, the UE adds one to numberOfReportsSent of the entry of the measId; it gives it no other value, and does not change the one of another measId. -/
abbrev measCountsOne : Rule (RrcDeed [rcfKind measCounting]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ measHas x measEntryKind x.cause.value
  demands x := x.done = ((rcfEntry x).name == x.cause.value && (rcfEntry x).number "numberOfReportsSent" == some (measSentSoFar (x.retag []) x.cause.value + 1))
  respected := siOn (measReportStarts "MCG 3") (measCounts "MCG 3" 3) [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measEntry "MCG 3" [] [("numberOfReportsSent", 2)]]
  broken := siOn (measReportStarts "MCG 3") (measCounts "MCG 3" 0) [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measEntry "MCG 3" [] [("numberOfReportsSent", 2)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measCountsOne.watch : Watch measCountsOne where read := rrcDeeds [rcfKind measCounting]

/-! ## The subjects -/

/-- A UE in NR-DC reports an event A3 of its MCG: its PCell, its PSCell, a neighbour that has just entered. -/
def measReportScenario : List Event := siCourse
  [siPlain (measReportStarts "MCG 3") [asSecurityOn, generalNrScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("quantity of a3-Offset", "RSRP"), ("rsType", "ssb"), ("reportQuantityCell", "RSRP"), ("enteringLeavingReport", "true"), ("reportOnBestCellChange", "n1")] [("maxReportCells", 4)],
      measObject "MCG 2" [("measObject", "measObjectNR"), ("ssb-ConfigMobility", present)], measObject "SCG 2" [("ssbFrequency", "640000")], measServingWith "MCG 0" [("servingCellMO", "MCG 2")] [("ssb RSRP", 50)], measServingWith "SCG 0" [("servingCellMO", "SCG 2")] [("ssb RSRP", 55)],
      measEntry "MCG 3" [("cellsTriggeredList", "17"), ("just entered", "17")], measThing "17" [("kind", measNear), ("pci", "17"), ("object", "MCG 2")] [("ssb RSRP", 60)]]
    [submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultServingMOList", "MCG 0"), ("signal of measResultServingCell of MCG 0", "ssb"), (measNrScgList, "SCG 0"), ("signal of measResultServingCell of SCG 0", "ssb"), ("ssbFrequency of SCG 0", "640000"), (measNearList, "17"), ("entering of 17", "true")], numbers := [("RSRP of measResultServingCell of MCG 0", 50), ("RSRP of measResultServingCell of SCG 0", 55), ("RSRP of resultsSSB-Cell of 17", 60)] },
     measVia measViaSrb1, measRemembers "MCG 3" ["17"]] [measVia measViaSrb3]]
def measReportSubject : Subject where
  title := "The cells of a measurement report, and its way"
  members := [⟨measReportSent.watch⟩, ⟨measReportWay.watch⟩, ⟨measReportServing.watch⟩, ⟨measReportBest.watch⟩, ⟨measReportScgNr.watch⟩, ⟨measReportScgLte.watch⟩, ⟨measReportNear.watch⟩, ⟨measReportEntering.watch⟩, ⟨measRemembersBest.watch⟩]
  scenario := measReportScenario
  together := Or.inr (by decide +kernel)

/-- A remote UE reports a candidate relay UE for the last time. -/
def measRelayScenario : List Event := siCourse
  [siPlain (measReportStarts "MCG 3") [asSecurityOn, remoteUe, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("reportInterval", "ms480")] [("reportAmount", 4)], measObject "MCG 2" [("measObject", "measObjectRelay")], measEntry "MCG 3" [] [("numberOfReportsSent", 3)], reconfOn (timerRuns measPeriodic) "MCG 3",
      measServingRelayWith [("cellAccessRelatedInfo", "c1"), ("Source L2 ID", "a1")] [("SD-RSRP", 55)], measThing "r1" [("kind", measRelay), ("upper layers", present), ("new", present), ("cellAccessRelatedInfo", "c2"), ("Source L2 ID", "a2")] [("SD-RSRP", 60)]]
    [submitsRrc { name := measurementReport, fields := [("measId", "3"), (measServingRelayField, present), ("cellIdentity of sl-MeasResultServingRelay", "c1"), ("sl-RelayUE-Identity of sl-MeasResultServingRelay", "a1"), (measRelayList, "r1"), ("cellIdentity of r1", "c2"), ("sl-RelayUE-Identity of r1", "a2")], numbers := [("sl-MeasResult of sl-MeasResultServingRelay", 55), ("sl-MeasResult of r1", 60)] },
     measCounts "MCG 3" 4, reconfOn (stops measPeriodic) "MCG 3", reconfOn measDropsEntry "MCG 3", reconfOn reconfDropsMeasId "MCG 3"] [reconfOn (measRestarts "ms480") "MCG 3"]]
def measRelaySubject : Subject where
  title := "Relay UEs in a measurement report, and what follows a report"
  members := [⟨measReportSent.watch⟩, ⟨measReportRelays.watch⟩, ⟨measReportServingRelay.watch⟩, ⟨measAfterReport.watch⟩, ⟨measCountsOne.watch⟩]
  scenario := measRelayScenario
  together := Or.inr (by decide +kernel)

/-- Two events H1 of a UE are triggered together: the one with the nearest threshold stays. -/
def measSingleScenario : List Event :=
  let high := [("reportType", "eventTriggered"), ("eventId", "eventH1"), ("simulMultiTriggerSingleMeasReport", "true")]
  siCourse [siPlain (measReportStarts "MCG 3") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 5" "MCG 2", measReport "MCG 1" high, measReport "MCG 5" high, measTriggered "MCG 3", measTriggered "MCG 4", measEntry "MCG 3" [] [("altitude difference", 2)], measEntry "MCG 4" [] [("altitude difference", 30)], reconfOn (timerRuns measPeriodic) "MCG 4", measObject "MCG 2" [("measObject", "measObjectNR")]]
    [reconfOn measDropsEntry "MCG 4", reconfOn (stops measPeriodic) "MCG 4", submitsRrc { name := measurementReport, fields := [("measId", "3")] }] [reconfOn measDropsEntry "MCG 3"]]
def measSingleSubject : Subject where
  title := "One measurement report for several altitude events"
  members := [⟨measSingleReport.watch⟩, ⟨measReportSent.watch⟩, ⟨measReportOwn.watch⟩]
  scenario := measSingleScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
