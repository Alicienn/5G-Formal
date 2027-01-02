import FiveG.NrRrc.MeasConfig

/-! What a UE measures (38.331 5.5.1, 5.5.3.1): its serving cells, what each measId asks for, the relay UEs, the Rx-Tx time difference and the sidelink pools.

A serving cell is a fact, `measServingCell "MCG 0" […]`, with the fields of its configuration that matter; its name begins with its cell group. `servingCellMO` and `servingCellMO-OD` name the measurement object with its cell group. A report configuration says its trigger quantity in `("trigger quantity", "SINR")` and the quantities of reportQuantityCell and reportQuantityRS-Indexes one by one, `("reportQuantityCell", "RSRP")`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc)

/-! ## The serving cells -/

def measServingKind := "serving cell"
def measServingCell (cell : String) (fields : List (String × String)) : Act := measHolds measServingKind cell fields []
/-- Cause: it is time to measure for this serving cell; for this measId. -/
def measMeasuresCell (cell : String) : Act := meetsInRrc "time to measure a serving cell" cell
def measMeasures (id : String) : Act := meetsInRrc "time to measure for a measId" id
/-- The field of a serving cell's fact that says that its OD-SSB transmission is activated. -/
def measOdOn := "OD-SSB transmission activated"
/-- The OD-SSB is what the UE measures: it is configured and activated, and the cell has no SS/PBCH block of its own frequency or the OD-SSB has another one. -/
def measByOd (c : RrcMessage) : Bool := c.has "od-ssb" && c.has measOdOn && (!c.has "absoluteFrequencySSB" || c.has "od-SSB-AbsoluteFrequency")
/-- The reference signals that the cell can be measured on. -/
def measCellSignals (c : RrcMessage) : List String := if measByOd c || c.has "absoluteFrequencySSB" then ["ssb", "csi-rs"] else ["csi-rs"]
/-- The measurement object for the cell. -/
def measCellObject (c : RrcMessage) : Option String := c.get (if measByOd c then "servingCellMO-OD" else "servingCellMO")
def measMobility (rs : String) : String := if rs == "ssb" then "ssb-ConfigMobility" else "CSI-RS-ResourceConfigMobility"
def measAsksBeams (r : RrcMessage) : Bool := r.has "reportQuantityRS-Indexes" && r.has "maxNrofRS-IndexesToReport"
/-- The report configurations of the measIds of this cell group. -/
def measReportsIn {l : List Act} (x : RrcDeed l) (group : String) : List RrcMessage := ((reconfMeasIds x).filter fun a => measGroup a.name == group).map fun a => measHeld x measReportKind a.value
def measBySinr (r : RrcMessage) : Bool := r.says "trigger quantity" "SINR" || r.says "reportQuantityCell" "SINR" || r.says "reportQuantityRS-Indexes" "SINR"
def measCellWork := "derivation of filtered results of a serving cell"
/-- Deed: the UE derives for this serving cell the results of this quantity, per cell or per beam, on this reference signal, by this measurement object. -/
def measDerivesCell (cell level rs quantity object : String) : Act := rcfAct measCellWork cell [("level", level), ("rsType", rs), ("quantity", quantity), ("object", object)]
/-- The measurements ask for such results of this cell. -/
def measCellDue {l : List Act} (x : RrcDeed l) : Bool :=
  let d := rcfEntry x
  let c := measHeld x measServingKind d.name
  let rs := (d.get "rsType").getD ""
  (measCellSignals c).contains rs && ((measCellObject c).any fun o => (measHeld x measObjectKind o).has (measMobility rs)) &&
  (measReportsIn x (measGroup d.name)).any fun r => r.says "rsType" rs && (d.says "level" "cell" || (d.says "level" "beam" && measAsksBeams r)) && (d.says "quantity" "RSRP" || d.says "quantity" "RSRQ" || (d.says "quantity" "SINR" && measBySinr r))
/-- While it has a measConfig, the UE measures each serving cell that has servingCellMO or servingCellMO-OD. When a measId of the cell group has a report configuration with the rsType ssb, or csi-rs, and the measurement object of the cell has ssb-ConfigMobility, or CSI-RS-ResourceConfigMobility, it derives on this signal the cell results in RSRP and RSRQ, as in 5.5.3.3, and, if this report configuration has reportQuantityRS-Indexes and maxNrofRS-IndexesToReport, the filtered results per beam, as in 5.5.3.3a. It does the same in SINR for a report configuration that has SINR as a trigger or a reporting quantity.
    The object is that of servingCellMO-OD when the OD-SSB is configured and activated, and the cell either has no absoluteFrequencySSB or its od-ssb has od-SSB-AbsoluteFrequency. Otherwise it is that of servingCellMO, on SS/PBCH blocks only if the cell has absoluteFrequencySSB. The UE does not take the other object for these results. Results that no measurement asks for are not judged. -/
abbrev measServingCells : Rule (RrcDeed [rcfKind measCellWork]) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measMeasuresCell (rcfEntry x).name) ∧ measCellDue x
  demands x := x.done = ((rcfEntry x).get "object" == measCellObject (measHeld x measServingKind (rcfEntry x).name))
  respected := siOn (measMeasuresCell "MCG 0") (measDerivesCell "MCG 0" "cell" "ssb" "RSRP" "MCG 2") [measServingCell "MCG 0" [("absoluteFrequencySSB", "640000"), ("servingCellMO", "MCG 2")], measObject "MCG 2" [("ssb-ConfigMobility", present)], reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("rsType", "ssb")]]
  broken := siOn (measMeasuresCell "MCG 0") (measDerivesCell "MCG 0" "beam" "csi-rs" "SINR" "MCG 2") [measServingCell "MCG 0" [("servingCellMO", "MCG 2")], measObject "MCG 2" [("CSI-RS-ResourceConfigMobility", present)], reconfMeasId "MCG 3" "MCG 1" "MCG 2",
  measReport "MCG 1" [("rsType", "csi-rs"), ("trigger quantity", "SINR"), ("reportQuantityRS-Indexes", "SINR"), ("maxNrofRS-IndexesToReport", "4")]] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measServingCells.watch : Watch measServingCells where read := rrcDeeds [rcfKind measCellWork]

/-! ## What a measId asks for -/

/-- The report configuration and the object of the measId that the cause names. -/
def measR {l : List Act} (x : RrcDeed l) : RrcMessage := measReportOf x x.cause.value
def measO {l : List Act} (x : RrcDeed l) : RrcMessage := measObjectOf x x.cause.value
def measOnNr (o : RrcMessage) : Bool := o.says "measObject" "measObjectNR"
def measOnEutra (o : RrcMessage) : Bool := o.says "measObject" "measObjectEUTRA"
/-- Deed: the UE performs the measurements that the report asks for, of this kind. -/
def measPerforms (what : String) : Act := carriesOut ("measurement: " ++ what)
def measCgi := "identity of the cell of reportCGI"
def measCgiCell := "cellForWhichToReportCGI"
/-- Facts: the cell to report is of NR, and broadcasts SIB1; it is of E-UTRA. -/
def measCgiNr := fact "asked for the identity of an NR cell"
def measCgiSib1 := fact "asked for the identity of a cell that broadcasts SIB1"
def measCgiEutra := fact "asked for the identity of an E-UTRA cell"
def measTriesSib1 (sib : String) : Act := carriesOut ("attempt to acquire " ++ sib ++ " in the cell of reportCGI")
def measCgiRuns : SiCase := fun x => (measR x).says "reportType" "reportCGI" && measRuns x t321 x.cause.value
def measCgiCases : List (Act × SiCase) :=
  [(measPerforms (measCgi ++ ", in autonomous gaps as necessary"), fun x => measCgiRuns x && (measR x).has "useAutonomousGaps"), (measPerforms (measCgi ++ ", in available idle periods"), fun x => measCgiRuns x && !(measR x).has "useAutonomousGaps"),
   (measTriesSib1 "SIB1", fun x => measCgiRuns x && x.is measCgiNr && x.is measCgiSib1), (measTriesSib1 "SystemInformationBlockType1", fun x => measCgiRuns x && x.is measCgiEutra)]
/-- While T321 runs for a measId whose reportType is reportCGI, the UE measures on the frequency and the RAT of the measurement object: in autonomous gaps as necessary if the report configuration has useAutonomousGaps, otherwise in the available idle periods. It tries to acquire SIB1 in the cell to report if this is an NR cell that broadcasts it, and SystemInformationBlockType1 if it is an E-UTRA cell. It does none of these for a measId in another case. -/
abbrev measReadsCgi : Rule (RrcDeed (measCgiCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measMeasures x.cause.value)
  demands x := x.done = siDue x measCgiCases
  respected := siOn (measMeasures "MCG 3") (measTriesSib1 "SIB1") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportCGI")], reconfOn (timerRuns t321) "MCG 3", measCgiNr, measCgiSib1]
  broken := siOn (measMeasures "MCG 3") (measPerforms (measCgi ++ ", in autonomous gaps as necessary")) [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportCGI")], reconfOn (timerRuns t321) "MCG 3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReadsCgi.watch : Watch measReadsCgi where read := rrcDeeds (measCgiCases.map (·.1))

/-- The two measurements of the PDCP delay: the field of the report configuration, and the step for each DRB of its list. -/
def measDelays : List (String × Act) :=
  [("ul-DelayValueConfig", carriesOut "configuration of PDCP to measure the average UL PDCP packet delay of a DRB"), ("ul-ExcessDelayConfig", carriesOut "configuration of PDCP to measure the UL PDCP excess packet delay of a DRB, by its configured threshold")]
def measIgnoresObject := FiveG.Nas.ignores "measObject"
def measDelayCases : List (Act × SiCase) :=
  (measIgnoresObject, fun x => measDelays.any fun (f, _) => (measR x).has f) :: measDelays.map fun (f, a) => (a, fun x => (measR x).has f && (measR x).says (resumeEntryOf "DRB" f) (reconfItem x))
/-- When the report configuration has ul-DelayValueConfig, the UE configures PDCP to measure the average UL PDCP packet delay of each DRB that this field lists; when it has ul-ExcessDelayConfig, the UL PDCP excess packet delay of each DRB that it lists, by the threshold configured for the DRB. It then ignores the measurement object. For a measId with neither, or for a DRB that is not listed, it does not. -/
abbrev measDelaysOfPdcp : Rule (RrcDeed (measDelayCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measMeasures x.cause.value)
  demands x := x.done = siDue x measDelayCases
  respected := siOn (measMeasures "MCG 3") (reconfOn (carriesOut "configuration of PDCP to measure the average UL PDCP packet delay of a DRB") "5") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("ul-DelayValueConfig", setupValue), ("DRB of ul-DelayValueConfig", "5")]]
  broken := siOn (measMeasures "MCG 3") measIgnoresObject [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measDelaysOfPdcp.watch : Watch measDelaysOfPdcp where read := rrcDeeds (measDelayCases.map (·.1))

/-- Fact: this measId stands in this list of execution conditions. -/
def measConditionIn (list : String) : Act := configuredWith "measId in an execution condition" list
/-- The lists of execution conditions, each with the cell group of the measId, and whether the conditions on a location or on the time are left out. -/
def measConditionLists : List (String × String × Bool) :=
  [("condExecutionCond of the MCG VarConditionalReconfig", "MCG", true), ("condExecutionCondPSCell of the MCG VarConditionalReconfig", "MCG", true), ("condExecutionCond of the SCG VarConditionalReconfig", "SCG", false), ("condExecutionCondSCG of the MCG VarConditionalReconfig", "SCG", false),
   ("triggerConditionSN of VarConditionalReconfiguration of 36.331", "SCG", false), ("LTM-ExecutionConditionList that the UE evaluates now on L3 measurements", "MCG", false)]
/-- The measId is one that the UE measures cells, relay UEs or the RSSI for. -/
def measIsActive {l : List Act} (x : RrcDeed l) : Bool :=
  let r := measR x
  r.says "reportType" "periodical" || (r.says "reportType" "eventTriggered" && !measSays r "eventId" ["eventD1", "eventD2"]) ||
  (r.says "reportType" "condTriggerConfig" && measConditionLists.any fun (list, group, out) => x.is (reconfOn (measConditionIn list) x.cause.value) && measGroup x.cause.value == group && !(out && measSays r "condEventId" ["condEventD1", "condEventD2", "condEventT1"]))
def measHasGap := fact "with a measurement gap configuration set up"
def measNeedsNoGap := fact "without the need for measurement gaps for this measurement"
/-- Fact: the filtered RSRP of the NR SpCell on this signal is lower than the threshold of s-MeasureConfig. -/
def measSpCellWeak (rs : String) : Act := configuredWith "filtered RSRP of the NR SpCell below s-MeasureConfig" rs
/-- Fact: s-MeasureConfig of this cell group is set to this choice, ssb-RSRP or csi-RSRP. -/
def measSMeasure (group choice : String) : Act := reconfOn (configuredWith "s-MeasureConfig" choice) group
def measGate {l : List Act} (x : RrcDeed l) : Bool := x.is measHasGap || x.is measNeedsNoGap
def measNotStopped {l : List Act} (x : RrcDeed l) : Bool :=
  let g := measGroup x.cause.value
  (!x.is (measSMeasure g "ssb-RSRP") && !x.is (measSMeasure g "csi-RSRP")) || (x.is (measSMeasure g "ssb-RSRP") && x.is (measSpCellWeak "ssb")) || (x.is (measSMeasure g "csi-RSRP") && x.is (measSpCellWeak "csi-rs"))
def measWork := "derivation of results for a measId"
def measWorkOf (what : String) (fields : List (String × String) := []) : Act := rcfAct measWork what fields
/-- Deed: for the measId, the UE derives results per cell, or per beam, on this signal and in this quantity. -/
def measDerives (level rs quantity : String) : Act := measWorkOf level [("rsType", rs), ("quantity", quantity)]
def measWorkDue {l : List Act} (x : RrcDeed l) : Bool :=
  let r := measR x; let o := measO x; let d := rcfEntry x; let q := (d.get "quantity").getD ""
  measIsActive x && measGate x &&
  (if d.name == "RSSI and channel occupancy, on rmtc-Frequency" then r.has "measRSSI-ReportConfig"
   else measNotStopped x && (if d.name == "cell" then measOnNr o && r.has "rsType" && r.get "rsType" == d.get "rsType" && (r.says "trigger quantity" q || r.says "reportQuantityCell" q)
    else if d.name == "beam" then measOnNr o && r.has "rsType" && r.get "rsType" == d.get "rsType" && measAsksBeams r && r.says "reportQuantityRS-Indexes" q
    else if d.name == "neighbour cells of E-UTRA" then measOnEutra o else if d.name == "neighbour cells of UTRA-FDD" then o.says "measObject" "measObjectUTRA-FDD" else d.name == "candidate relay UEs, as 5.5.3.4" && o.says "measObject" "measObjectRelay"))
/-- The UE measures for a measId whose reportType is periodical; eventTriggered with another event than D1 and D2; or condTriggerConfig, if the measId is in an execution condition of `measConditionLists` and in the VarMeasConfig of the cell group given there: for condExecutionCond and condExecutionCondPSCell in the MCG, not with condEventD1, condEventD2 or condEventT1. It does so when a measurement gap configuration is set up or the measurement needs no gap.
    If s-MeasureConfig of the cell group is absent, or if it is set to ssb-RSRP, or csi-RSRP, and the filtered RSRP of the NR SpCell on SS/PBCH blocks, or on CSI-RS, is lower than its threshold, it derives: for an object of NR, on the rsType, the cell results in the trigger quantity and in each quantity of reportQuantityCell, as in 5.5.3.3, and, with reportQuantityRS-Indexes and maxNrofRS-IndexesToReport, the beam results in each quantity of reportQuantityRS-Indexes, as in 5.5.3.3a; for one of E-UTRA or UTRA-FDD, the results of the neighbour cells on its frequencies; for one of relay UEs, those of the candidate relay UEs, as in 5.5.3.4.
    Whatever s-MeasureConfig says, it measures the RSSI and the channel occupancy on rmtc-Frequency when the report configuration has measRSSI-ReportConfig. A UE that measures more than this is not judged. -/
abbrev measForMeasId : Rule (RrcDeed [rcfKind measWork]) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measMeasures x.cause.value) ∧ measWorkDue x
  demands x := x.done = true
  respected := siOn (measMeasures "MCG 3") (measDerives "cell" "ssb" "RSRP") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("rsType", "ssb"), ("trigger quantity", "RSRP")], measObject "MCG 2" [("measObject", "measObjectNR")], measNeedsNoGap]
  broken := siOn (measMeasures "SCG 3") (measDerives "cell" "ssb" "RSRQ") [reconfMeasId "SCG 3" "SCG 1" "SCG 2", measReport "SCG 1" [("reportType", "condTriggerConfig"), ("rsType", "ssb"), ("trigger quantity", "RSRQ")], measObject "SCG 2" [("measObject", "measObjectNR")], measHasGap,
  reconfOn (measConditionIn "condExecutionCondSCG of the MCG VarConditionalReconfig") "SCG 3", measSMeasure "SCG" "ssb-RSRP", measSpCellWeak "ssb"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measForMeasId.watch : Watch measForMeasId where read := rrcDeeds [rcfKind measWork]

def measSftdEutra := "E-UTRA PSCell"
def measSftdNr := "NR PSCell"
def measSftdNear := "NR neighbour cells detected by the measurement object"
def measSftdOn {l : List Act} (x : RrcDeed l) : Bool := (measR x).says "reportType" "reportSFTD" && ((measHeld x measEntryKind x.cause.value).number "numberOfReportsSent").getD 0 < 1
/-- The cells that the SFTD is measured with. -/
def measSftdWith {l : List Act} (x : RrcDeed l) : Option String :=
  if !measSftdOn x then none else if (measR x).says "reportSFTD-Meas" "true" then if measOnEutra (measO x) then some measSftdEutra else if measOnNr (measO x) then some measSftdNr else none
  else if (measR x).has "reportSFTD-NeighMeas" && measOnNr (measO x) then some measSftdNear else none
def measSftd (cells : String) : Act := measPerforms ("SFTD between the PCell and the " ++ cells)
def measSftdIdle := measSftd (measSftdNear ++ ", in available idle periods")
def measRsrpOf (cells : String) : Act := measPerforms ("RSRP of the " ++ cells)
def measSftdCases : List (Act × SiCase) :=
  [(measSftd measSftdEutra, fun x => measSftdWith x == some measSftdEutra), (measSftd measSftdNr, fun x => measSftdWith x == some measSftdNr), (measSftd measSftdNear, fun x => measSftdWith x == some measSftdNear && !(measR x).has "drx-SFTD-NeighMeas"),
   (measSftdIdle, fun x => measSftdWith x == some measSftdNear && (measR x).has "drx-SFTD-NeighMeas")] ++
  [(measSftdEutra, measSftdEutra), (measSftdNr, measSftdNr ++ ", on SSB"), (measSftdNear, measSftdNear ++ ", on SSB")].map fun (c, d) => (measRsrpOf d, fun x => measSftdWith x == some c && (measR x).says "reportRSRP" "true")
/-- For a measId whose reportType is reportSFTD and for which numberOfReportsSent is below one, the UE measures the SFTD between the PCell and: with reportSFTD-Meas true, the E-UTRA PSCell for an object of E-UTRA, the NR PSCell for one of NR; otherwise, with reportSFTD-NeighMeas and an object of NR, the NR neighbour cells that it detects by this object, in the available idle periods if drx-SFTD-NeighMeas is there. With reportRSRP true, it also measures the RSRP of these same cells, those of NR on SSB. It does none of these in another case. -/
abbrev measSftdMeasured : Rule (RrcDeed (measSftdCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measMeasures x.cause.value)
  demands x := x.done = siDue x measSftdCases
  respected := siOn (measMeasures "MCG 3") measSftdIdle [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportSFTD"), ("reportSFTD-NeighMeas", present), ("drx-SFTD-NeighMeas", present)], measObject "MCG 2" [("measObject", "measObjectNR")]]
  broken := siOn (measMeasures "MCG 3") (measSftd measSftdNr) [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportSFTD"), ("reportSFTD-Meas", "true")], measObject "MCG 2" [("measObject", "measObjectNR")], measEntry "MCG 3" [] [("numberOfReportsSent", 1)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSftdMeasured.watch : Watch measSftdMeasured where read := rrcDeeds (measSftdCases.map (·.1))

def measEvaluation := actsAs "5.5.4" "evaluation of the reporting criteria"
def measCliWork := measPerforms "CLI resources of measObjectCLI"
def measCriteriaCases : List (Act × SiCase) := [(measEvaluation, fun x => (measLink x x.cause.value).isSome && !(measR x).says "reportType" "condTriggerConfig"), (measCliWork, fun x => measSays (measR x) "reportType" ["cli-Periodical", "cli-EventTriggered"])]
/-- For each measId, the UE evaluates the reporting criteria by 5.5.4, except for one whose report configuration is condTriggerConfig: for this one it does not. For a measId whose reportType is cli-Periodical or cli-EventTriggered, and for no other, it measures the CLI resources of its measObjectCLI. -/
abbrev measCriteria : Rule (RrcDeed (measCriteriaCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measMeasures x.cause.value)
  demands x := x.done = siDue x measCriteriaCases
  respected := siOn (measMeasures "MCG 3") measCliWork [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "cli-Periodical")]]
  broken := siOn (measMeasures "MCG 3") measEvaluation [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "condTriggerConfig")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measCriteria.watch : Watch measCriteria where read := rrcDeeds (measCriteriaCases.map (·.1))

/-! ## Relay UEs, Rx-Tx time difference, kinds of cells -/

/-- Cause: the UE has a measConfig, and it is time to measure. Facts: it can measure the Rx-Tx time difference, and has a measObjectRxTxDiff. -/
def measHasConfig := meetsInRrc "time to measure, with a measConfig"
def measRxTxAble := supporting "Rx-Tx time difference measurement"
def measRxTxObject := configuredWith "measObjectRxTxDiff"
def measExtraCases : List (Act × SiCase) :=
  [(measPerforms "serving L2 U2N Relay UE, as 5.5.3.4", fun x => x.is remoteUe), (measPerforms "Rx-Tx time difference on the downlink reference signals of measObjectRxTxDiff", fun x => x.is measRxTxAble && x.is measRxTxObject)]
/-- A UE that acts as an L2 U2N Remote UE and has a measConfig measures its serving L2 U2N Relay UE, as in 5.5.3.4. One that can measure the Rx-Tx time difference and has a measObjectRxTxDiff measures it on the downlink reference signals of this object. -/
abbrev measRelayAndRxTx : Rule (RrcDeed (measExtraCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after measHasConfig ∧ siDue x measExtraCases
  demands x := x.done = true
  respected := siOn measHasConfig (measPerforms "serving L2 U2N Relay UE, as 5.5.3.4") [remoteUe]
  broken := siOn measHasConfig (measPerforms "Rx-Tx time difference on the downlink reference signals of measObjectRxTxDiff") [measRxTxAble, measRxTxObject] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measRelayAndRxTx.watch : Watch measRelayAndRxTx where read := rrcDeeds (measExtraCases.map (·.1))

/-- What a UE measures and reports for each kind of object. -/
def measKindsOf : List (String × List String) :=
  [("measObjectNR", ["serving cell", "serving relay UE", "listed cell", "detected cell", "configured RSSI resource"]), ("measObjectEUTRA", ["listed cell", "detected cell", "configured RSSI resource"]), ("measObjectUTRA-FDD", ["listed cell"]),
   ("measObjectCLI", ["configured SRS or CLI-RSSI resource"]), ("measObjectRelay", ["serving cell", "discovered relay UE"])]
def measTreats := "measurement and report of a thing for a measurement object"
/-- Deed: for an object of this kind, the UE measures and reports such a thing. -/
def measTreatsFor (object thing : String) : Act := rcfAct measTreats object [("thing", thing)]
/-- For an NR object, the UE measures and reports its serving cells, or its serving relay UE, the cells listed in the object and those that it detects; for one of E-UTRA, listed and detected cells, and the resources configured for the RSSI and the channel occupancy; for one of UTRA-FDD, listed cells; for one of CLI, the SRS and CLI-RSSI resources configured; for one of relay UEs, the serving NR cells and the relay UEs discovered. It measures and reports nothing else for these objects, such as a cell of UTRA-FDD that is not listed. -/
abbrev measKinds : Rule (RrcDeed [rcfKind measTreats]) where
  sources := [⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (measKindsOf.find? (·.1 == (rcfEntry x).name)).any (fun k => !k.2.contains (((rcfEntry x).get "thing").getD "")) = true
  demands x := x.done = false
  respected := siOn measHasConfig (measTreatsFor "measObjectUTRA-FDD" "detected cell") [] (done := false)
  broken := siOn measHasConfig (measTreatsFor "measObjectUTRA-FDD" "detected cell")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measKinds.watch : Watch measKinds where read := rrcDeeds [rcfKind measTreats]

/-! ## The channel busy ratio -/

/-- Cause: it is time to measure the channel busy ratio on this sidelink frequency. Facts: the UE can measure it; it is configured to transmit this service: communication, discovery or positioning; the frequency is in sl-FreqInfoToAddModList or its extension in sl-ConfigDedicatedNR, in sl-ConfigCommonNR of SIB12 or in sl-PosConfigCommonNR of SIB23; this source has this pool for the frequency. -/
def measCbrTime (frequency : String) : Act := meetsInRrc "time to measure the channel busy ratio" frequency
def measCbrAble := supporting "CBR measurement"
def measSends (service : String) : Act := configuredWith "transmission over the NR sidelink" service
def measSlListed := fact "with the sidelink frequency in the lists of the network"
def measPool (source pool : String) : Act := configuredWith ("pool of the sidelink frequency in " ++ source) pool
def measDedicated := "sl-ConfigDedicatedNR"
def measPre := "SidelinkPreconfigNR"
def measDedicatedPools : List String := ["sl-DiscTxPoolSelected", "sl-TxPoolSelectedNormal", "sl-TxPoolScheduling", "sl-TxPoolExceptional", "sl-PRS-TxPoolSelectedNormal", "sl-PRS-TxPoolScheduling", "sl-PRS-TxPoolExceptional"]
def measCommonPools : List String := ["sl-TxPoolSelectedNormal", "sl-TxPoolExceptional"]
def measPrsPools : List String := ["sl-PRS-TxPoolSelectedNormal", "sl-PRS-TxPoolExceptional"]
def measCbrWork := "CBR measurement on a pool"
def measCbrOn (source pool : String) : Act := rcfAct measCbrWork pool [("source", source)]
/-- The pools that the system information gives to measure. -/
def measCbrBySib {l : List Act} (x : RrcDeed l) (source pool : String) : Bool :=
  let disc := x.is (measPool "SIB12" "sl-DiscTxPoolSelected")
  (source == "SIB12" && measCommonPools.contains pool && (x.is (measSends "communication") || (x.is (measSends "discovery") && !disc) || x.is (measSends "positioning"))) ||
  (source == "SIB12" && x.is (measSends "discovery") && disc && ["sl-DiscTxPoolSelected", "sl-TxPoolExceptional"].contains pool) || (source == "SIB23" && x.is (measSends "positioning") && measPrsPools.contains pool)
def measCbrByPre {l : List Act} (x : RrcDeed l) (pool : String) : Bool :=
  let disc := x.is (measPool measPre "sl-DiscTxPoolSelected")
  (pool == "sl-TxPoolSelectedNormal" && (x.is (measSends "communication") || (x.is (measSends "discovery") && !disc) || x.is (measSends "positioning"))) ||
  (pool == "sl-DiscTxPoolSelected" && x.is (measSends "discovery")) || (pool == "sl-PRS-TxPoolSelectedNormal" && x.is (measSends "positioning"))
def measCbrDue {l : List Act} (x : RrcDeed l) : Bool :=
  let pool := (rcfEntry x).name; let source := ((rcfEntry x).get "source").getD ""
  let dedicated := measDedicatedPools.any fun p => x.is (measPool measDedicated p)
  x.is (measPool source pool) &&
  (if !x.is measSlListed then source == measPre && measCbrByPre x pool
   else if x.inState connectedState then source == "tx-PoolMeasToAddModList" || (source == measDedicated && measDedicatedPools.contains pool) || (!dedicated && measCbrBySib x source pool)
   else (x.inState idleState || x.inState inactiveState) && measCbrBySib x source pool)
/-- A UE that can measure the channel busy ratio and is configured to transmit sidelink communication, discovery or positioning measures it on each of these pools that is there for the frequency.
    When the frequency is in the lists of the network, in RRC_IDLE or RRC_INACTIVE: for communication, sl-TxPoolSelectedNormal and sl-TxPoolExceptional of SIB12; for discovery, the same if SIB12 has no sl-DiscTxPoolSelected, and if it has it, this one and sl-TxPoolExceptional; for positioning, sl-PRS-TxPoolSelectedNormal and sl-PRS-TxPoolExceptional of SIB23 and the same two pools of SIB12 as for communication.
    In RRC_CONNECTED: each pool of tx-PoolMeasToAddModList, and the pools of sl-ConfigDedicatedNR; if the latter has none for the frequency, those of SIB12 and SIB23 as above.
    When the frequency is in no list, the pools of SidelinkPreconfigNR: sl-TxPoolSelectedNormal for communication, for discovery without sl-DiscTxPoolSelected, and for positioning; sl-DiscTxPoolSelected for discovery; sl-PRS-TxPoolSelectedNormal for positioning. -/
abbrev measCbrPools : Rule (RrcDeed [rcfKind measCbrWork]) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measCbrTime x.cause.value) ∧ x.is measCbrAble ∧ (["communication", "discovery", "positioning"].any fun s => x.is (measSends s)) = true ∧ measCbrDue x
  demands x := x.done = true
  respected := siOn (measCbrTime "5900") (measCbrOn "SIB12" "sl-DiscTxPoolSelected") [inRrc idleState, measCbrAble, measSends "discovery", measSlListed, measPool "SIB12" "sl-DiscTxPoolSelected"]
  broken := siOn (measCbrTime "5900") (measCbrOn measPre "sl-TxPoolSelectedNormal") [inRrc idleState, measCbrAble, measSends "communication", measPool measPre "sl-TxPoolSelectedNormal"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measCbrPools.watch : Watch measCbrPools where read := rrcDeeds [rcfKind measCbrWork]

/-! ## The subjects -/

/-- A UE measures its PCell, then for an event A3; then it looks for the identity of a cell, and for the SFTD of its PSCell; the last measId is a condition of a conditional reconfiguration. -/
def measPerformingScenario : List Event :=
  let link := reconfMeasId "MCG 3" "MCG 1" "MCG 2"
  let object := measObject "MCG 2" [("measObject", "measObjectNR"), ("ssb-ConfigMobility", present)]
  let on (report known : List (String × String)) (facts done omitted : List Act) : List (FiveG.Nas.Saying × Act) := siPlain (measMeasures "MCG 3") ([link, object, measReport "MCG 1" (report ++ known)] ++ facts) done omitted
  siCourse
  [siPlain (measMeasuresCell "MCG 0") [link, object, measReport "MCG 1" [("rsType", "ssb")], measServingCell "MCG 0" [("absoluteFrequencySSB", "640000"), ("servingCellMO", "MCG 2")]] [measDerivesCell "MCG 0" "cell" "ssb" "RSRP" "MCG 2", measDerivesCell "MCG 0" "cell" "ssb" "RSRQ" "MCG 2"],
   on [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("rsType", "ssb"), ("trigger quantity", "RSRP")] [] [measHasGap] [measDerives "cell" "ssb" "RSRP", measEvaluation] [measCliWork, measIgnoresObject, measSftd measSftdNr],
   on [("reportType", "reportCGI")] [] [reconfOn (timerRuns t321) "MCG 3", measCgiNr, measCgiSib1] [measPerforms (measCgi ++ ", in available idle periods"), measTriesSib1 "SIB1", measEvaluation] [measTriesSib1 "SystemInformationBlockType1"],
   on [("reportType", "reportSFTD"), ("reportSFTD-Meas", "true"), ("reportRSRP", "true")] [] [] [measSftd measSftdNr, measRsrpOf (measSftdNr ++ ", on SSB"), measEvaluation] [measSftdIdle],
   on [("reportType", "condTriggerConfig")] [] [] [] [measEvaluation]]
def measPerformingSubject : Subject where
  title := "What the UE measures for its cells and its measIds"
  members := [⟨measServingCells.watch⟩, ⟨measReadsCgi.watch⟩, ⟨measDelaysOfPdcp.watch⟩, ⟨measForMeasId.watch⟩, ⟨measSftdMeasured.watch⟩, ⟨measCriteria.watch⟩]
  scenario := measPerformingScenario
  together := Or.inr (by decide +kernel)

/-- A remote UE measures its relay UE, and the channel busy ratio of two pools. -/
def measSidelinkScenario : List Event := siCourse
  [siPlain measHasConfig [remoteUe, measRxTxAble] [measPerforms "serving L2 U2N Relay UE, as 5.5.3.4"] [measTreatsFor "measObjectRelay" "detected cell"],
   siPlain (measCbrTime "5900") [inConnected, measCbrAble, measSends "communication", measSlListed, measPool "SIB12" "sl-TxPoolSelectedNormal", measPool "tx-PoolMeasToAddModList" "7"] [measCbrOn "SIB12" "sl-TxPoolSelectedNormal", measCbrOn "tx-PoolMeasToAddModList" "7"]]
def measSidelinkSubject : Subject where
  title := "Measurements of relay UEs and of the sidelink"
  members := [⟨measRelayAndRxTx.watch⟩, ⟨measKinds.watch⟩, ⟨measCbrPools.watch⟩]
  scenario := measSidelinkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
