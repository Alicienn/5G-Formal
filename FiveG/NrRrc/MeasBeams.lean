import FiveG.NrRrc.MeasTriggering
import FiveG.NrRrc.MeasPerforming

/-! In which order a measurement report gives cells and beams, and which beams (38.331 5.5.5.2, 5.5.5.3).

**A report** is a turn of its own, after the one that triggered it: the cause `measReportStarts id`, then the deeds of 5.5.5 and the submission of MeasurementReport. Results are the numbers of the reported ranges, where a higher one is a better signal. The things measured have them as numbers, `("ssb RSRP", 70)` for a cell of NR, `("RSRP", 60)` for one of E-UTRA or UTRA-FDD, and `measBeamResults` has those of the beams of a cell.
**The report configuration** says the quantity of each threshold or offset of its event in `("quantity of a5-Threshold2", "RSRP")`.
**In the message**, a cell is named by its PCI, a serving cell by its name in the facts, and what the message says of it is named after it: `("resultsSSB-Indexes of 17", "0")`, `("RSRP of ssb 0 of 17", 70)`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-- Cause: the UE carries out the measurement reporting of 5.5.5 for this measId. -/
def measReportStarts (id : String) : Act := meetsInRrc "measurement reporting for a measId" id
def measReportsNow {l : List Act} (x : RrcDeed l) : Bool := x.after (measReportStarts x.cause.value) && (measLink x x.cause.value).isSome
/-- The message that the UE submits in such a turn. -/
def measIsReport {l : List Act} (x : RrcDeed l) : Bool := x.done && x.submits measurementReport && measReportsNow x && x.is asSecurityOn
/-- The reportType of the report configuration is one of these. -/
def measTypeIn (r : RrcMessage) (types : List String) : Bool := types.any fun t => r.get "reportType" == some t
/-- The list has the best of these things, `most` of them if there are so many, in decreasing order, and no other. -/
def measTop (most : Nat) (all : List (String × Nat)) (said : List String) : Bool :=
  let value (n : String) : Nat := ((all.find? (·.1 == n)).map (·.2)).getD 0
  said.length == min most all.length && said.eraseDups.length == said.length && said.all (fun n => all.any (·.1 == n)) &&
  (said.zip (said.drop 1)).all (fun (a, b) => value b ≤ value a) && all.all fun (n, v) => said.contains n || said.all fun m => v ≤ value m

/-! ## 5.5.5.3: the sorting quantity of the cells -/

/-- The threshold or the offset whose quantity sorts the cells, for each event. -/
def measSortFields : List (List String × String) :=
  [(["eventA1"], "a1-Threshold"), (["eventA2"], "a2-Threshold"), (["eventA4", "eventA4H1", "eventA4H2"], "a4-Threshold"), (["eventA5", "eventA5H1", "eventA5H2"], "a5-Threshold2"), (["eventA3", "eventA3H1", "eventA3H2"], "a3-Offset"), (["eventA6"], "a6-Offset"), (["eventX1"], "x1-Threshold2"),
   (["eventB1"], "b1-ThresholdEUTRA"), (["eventB2"], "b2-Threshold2EUTRA"), (["eventB1-UTRA-FDD"], "b1-ThresholdUTRA-FDD"), (["eventB2-UTRA-FDD"], "b2-Threshold2UTRA-FDD"), (["eventY1-Relay"], "y1-Threshold2-Relay"), (["eventY2-Relay"], "y2-Threshold-Relay"), (["eventZ1-Relay"], "z1-Threshold2-Relay")]
/-- The reporting quantities of the cells, or relay UEs, of this kind of object. -/
def measQuantityField (o : RrcMessage) : String :=
  if o.says "measObject" "measObjectEUTRA" then "reportQuantity" else if o.says "measObject" "measObjectUTRA-FDD" then "reportQuantityUTRA-FDD" else if o.says "measObject" "measObjectRelay" then "reportQuantityRelay" else "reportQuantityCell"
/-- A single quantity sorts; of several, this one if it is there, else the other. -/
def measOneOf (all : List String) (first second : String) : String := if all.length == 1 then all.headD "" else if all.contains first then first else second
def measSortBy (r o : RrcMessage) : Option String :=
  if r.says "reportType" "eventTriggered" then (measSortFields.find? fun f => measSays r "eventId" f.1).bind fun f => r.get (resumeEntryOf "quantity" f.2)
  else if !measIsPeriodical r || r.all (measQuantityField o) == [] then none
  else some (if o.says "measObject" "measObjectUTRA-FDD" then measOneOf (r.all (measQuantityField o)) "RSCP" "RSCP" else measOneOf (r.all (measQuantityField o)) "RSRP" "RSRQ")
def measSorting := "choice of the sorting quantity"
/-- Deed: the UE takes this quantity to sort the cells and the relay UEs of the report; to sort the beams of a cell. -/
def measSortsCells (quantity : String) : Act := rcfAct (measSorting ++ " of the cells") quantity
def measSortsBeams (cell quantity : String) : Act := rcfAct (measSorting ++ " of the beams") cell [("quantity", quantity)]
/-- The UE sorts the cells, or the candidate relay UEs, of a report by one quantity and by no other. For an event, it is the quantity of the threshold of A1, A2, A4, A4H1 or A4H2, of a5-Threshold2 for A5, A5H1 and A5H2, of the offset for A3, A3H1, A3H2 and A6, of x1-Threshold2 for X1; for E-UTRA and UTRA-FDD cells that of the B1 threshold or of the second B2 threshold; for relay UEs that of y1-Threshold2-Relay, y2-Threshold-Relay or z1-Threshold2-Relay.
    For a periodical report, it is the quantity of reportQuantityCell, or of reportQuantity for E-UTRA, if there is one only; otherwise RSRP if it is among them, and RSRQ if not; for UTRA-FDD, that of reportQuantityUTRA-FDD if there is one only, and otherwise RSCP; for relay UEs, that of reportQuantityRelay. -/
abbrev measCellOrder : Rule (RrcDeed [rcfKind (measSorting ++ " of the cells")]) where
  sources := [⟨"38.331", "5.5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ (measSortBy (measR x) (measO x)).isSome = true
  demands x := x.done = (measSortBy (measR x) (measO x) == some (rcfEntry x).name)
  respected := siOn (measReportStarts "MCG 3") (measSortsCells "RSRQ") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA5"), ("quantity of a5-Threshold1", "RSRP"), ("quantity of a5-Threshold2", "RSRQ")]]
  broken := siOn (measReportStarts "MCG 3") (measSortsCells "SINR") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("reportQuantityCell", "RSRP"), ("reportQuantityCell", "SINR")], measObject "MCG 2" [("measObject", "measObjectNR")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measCellOrder.watch : Watch measCellOrder where read := rrcDeeds [rcfKind (measSorting ++ " of the cells")]

/-! ## 5.5.5.2: the beams -/

def measBeamKind (rs : String) : String := "beam results on " ++ rs
/-- Fact: the filtered results of these beams of the cell on this signal, `("RSRP of 0", 70)` for the beam of index 0. -/
def measBeamResults (cell rs : String) (beams : List String) (results : List (String × Nat)) : Act := measHolds (measBeamKind rs) cell (beams.map (("beam", ·))) results
def measBeamsBy (b : RrcMessage) (quantity : String) : List (String × Nat) := (b.all "beam").filterMap fun i => (b.number (resumeEntryOf quantity i)).map (i, ·)
def measBeamSort (r b : RrcMessage) : Option String :=
  if measSays r "reportType" ["eventTriggered", measScellReport] then (((r.get "trigger quantity").toList ++ ["RSRP", "RSRQ", "SINR"]).find? fun q => measBeamsBy b q != [])
  else if measIsPeriodical r && r.has "reportQuantityRS-Indexes" then some (measOneOf (r.all "reportQuantityRS-Indexes") "RSRP" "RSRQ") else none
/-- The signal that the report is about. -/
def measSignal (r : RrcMessage) : String := (r.get "rsType").getD "ssb"
/-- To sort the beams of a cell, for an event or reportOnScellActivation, the UE takes the trigger quantity if the beams have results in it, otherwise RSRP if they have, otherwise RSRQ if they have, otherwise SINR. For a periodical report it takes the quantity of reportQuantityRS-Indexes if there is one only; otherwise RSRP if it is among them, and RSRQ if not. It takes no other. -/
abbrev measBeamOrder : Rule (RrcDeed [rcfKind (measSorting ++ " of the beams")]) where
  sources := [⟨"38.331", "5.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ measAsksBeams (measR x) ∧ measHas x (measBeamKind (measSignal (measR x))) (rcfEntry x).name ∧ (measBeamSort (measR x) (measHeld x (measBeamKind (measSignal (measR x))) (rcfEntry x).name)).isSome = true
  demands x := x.done = (measBeamSort (measR x) (measHeld x (measBeamKind (measSignal (measR x))) (rcfEntry x).name) == (rcfEntry x).get "quantity")
  respected := siOn (measReportStarts "MCG 3") (measSortsBeams "17" "RSRP") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("trigger quantity", "SINR"), ("rsType", "ssb"), ("reportQuantityRS-Indexes", "RSRP"), ("maxNrofRS-IndexesToReport", "4")], measBeamResults "17" "ssb" ["0"] [("RSRP of 0", 70)]]
  broken := siOn (measReportStarts "MCG 3") (measSortsBeams "17" "RSRQ") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("rsType", "ssb"), ("reportQuantityRS-Indexes", "RSRP"), ("reportQuantityRS-Indexes", "RSRQ"), ("maxNrofRS-IndexesToReport", "4")], measBeamResults "17" "ssb" ["0"] [("RSRP of 0", 70), ("RSRQ of 0", 60)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measBeamOrder.watch : Watch measBeamOrder where read := rrcDeeds [rcfKind (measSorting ++ " of the beams")]

def measIndexField (rs : String) : String := if rs == "ssb" then "resultsSSB-Indexes" else "resultsCSI-RS-Indexes"
def measThresholdField (rs : String) : String := if rs == "ssb" then "absThreshSS-BlocksConsolidation" else "absThreshCSI-RS-Consolidation"
/-- What the message says of the beams of this cell, measured on this object, is right. -/
def measBeamsSaid {l : List Act} (x : RrcDeed l) (r : RrcMessage) (cell object : String) : Bool :=
  let rs := measSignal r
  let b := measHeld x (measBeamKind rs) cell
  let said := x.sent.all (resumeEntryOf (measIndexField rs) cell)
  let q := (measBeamSort r b).getD ""
  let all := measBeamsBy b q
  let above := ((measHeld x measObjectKind object).number (resumeEntryOf q (measThresholdField rs))).map fun t => all.filter (t < ·.2)
  let best := above.getD []
  (if best == [] then measTop 1 all said else measTop ((r.number "maxNrofRS-IndexesToReport").getD 0) best said) &&
  said.all fun i => ["RSRP", "RSRQ", "SINR"].all fun k => x.sent.number (k ++ " of " ++ rs ++ " " ++ i ++ " of " ++ cell) == if r.says "includeBeamMeasurements" "true" && r.says "reportQuantityRS-Indexes" k then b.number (resumeEntryOf k i) else none
/-- The cells whose beams a report gives, each with its measurement object: the serving cells with servingCellMO, the best neighbour on the object of each, and, for an object of NR, the neighbour cells. -/
def measBeamCells {l : List Act} (x : RrcDeed l) : List (String × String) :=
  (["measResultServingMOList", "measResultServFreqListNR-SCG"].flatMap fun f => (x.sent.all f).flatMap fun c =>
    (((measHeld x measServingKind c).get "servingCellMO").toList.flatMap fun o => (c, o) :: (x.sent.get (resumeEntryOf "measResultBestNeighCell" c)).toList.map (·, o))) ++
  if measOnNr (measO x) then (x.sent.all "measResultNeighCells").filterMap fun c => (measLink x x.cause.value).map fun a => (c, word a.about) else []
/-- When the report configuration has reportQuantityRS-Indexes and maxNrofRS-IndexesToReport, the report gives beams for each serving cell with servingCellMO, for each best neighbour cell on the object of a serving cell, and for each neighbour cell of an object of NR. By the signal of the report, it gives in resultsSSB-Indexes or resultsCSI-RS-Indexes the index of the best beam, and, if the measurement object of the cell has absThreshSS-BlocksConsolidation or absThreshCSI-RS-Consolidation, those of the other beams above this threshold, in decreasing order of the sorting quantity, up to maxNrofRS-IndexesToReport in all.
    With includeBeamMeasurements true, it gives with each index the results in the quantities of reportQuantityRS-Indexes; otherwise only the indexes. Without the two fields, it gives no beam. -/
abbrev measBeamsReported : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩, ⟨"38.331", "5.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := ((measBeamCells x).all fun (c, o) => if measAsksBeams (measR x) then measBeamsSaid x (measR x) c o else !x.sent.has (resumeEntryOf "resultsSSB-Indexes" c) && !x.sent.has (resumeEntryOf "resultsCSI-RS-Indexes" c)) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultNeighCells", "17"), ("resultsSSB-Indexes of 17", "2"), ("resultsSSB-Indexes of 17", "0")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("rsType", "ssb"), ("reportQuantityRS-Indexes", "RSRP"), ("maxNrofRS-IndexesToReport", "2")] [("maxNrofRS-IndexesToReport", 2)],
    measObject "MCG 2" [("measObject", "measObjectNR")] [("RSRP of absThreshSS-BlocksConsolidation", 50)], measBeamResults "17" "ssb" ["0", "1", "2"] [("RSRP of 0", 70), ("RSRP of 1", 40), ("RSRP of 2", 75)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultNeighCells", "17"), ("resultsSSB-Indexes of 17", "2"), ("resultsSSB-Indexes of 17", "0")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("rsType", "ssb"), ("reportQuantityRS-Indexes", "RSRP"), ("maxNrofRS-IndexesToReport", "2")] [("maxNrofRS-IndexesToReport", 2)],
    measObject "MCG 2" [("measObject", "measObjectNR")], measBeamResults "17" "ssb" ["0", "1", "2"] [("RSRP of 0", 70), ("RSRP of 1", 40), ("RSRP of 2", 75)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measBeamsReported.watch : Watch measBeamsReported where read := rrcDeeds [submission measurementReport]

/-- A UE reports, for an event A3, a neighbour cell with its two best beams. -/
def measBeamScenario : List Event := siCourse
  [siPlain (measReportStarts "MCG 3") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("quantity of a3-Offset", "RSRP"), ("trigger quantity", "RSRP"), ("rsType", "ssb"), ("reportQuantityRS-Indexes", "RSRP"), ("maxNrofRS-IndexesToReport", "2"), ("includeBeamMeasurements", "true")] [("maxNrofRS-IndexesToReport", 2)],
      measObject "MCG 2" [("measObject", "measObjectNR")] [("RSRP of absThreshSS-BlocksConsolidation", 50)], measBeamResults "17" "ssb" ["0", "1"] [("RSRP of 0", 70), ("RSRP of 1", 60)]]
    [measSortsCells "RSRP", measSortsBeams "17" "RSRP", submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultNeighCells", "17"), ("resultsSSB-Indexes of 17", "0"), ("resultsSSB-Indexes of 17", "1")], numbers := [("RSRP of ssb 0 of 17", 70), ("RSRP of ssb 1 of 17", 60)] }] [measSortsCells "RSRQ"]]
def measBeamSubject : Subject where
  title := "Order of the cells and beams in a measurement report"
  members := [⟨measCellOrder.watch⟩, ⟨measBeamOrder.watch⟩, ⟨measBeamsReported.watch⟩]
  scenario := measBeamScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
