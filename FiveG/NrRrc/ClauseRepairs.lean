import FiveG.NrRrc.MeasPairs
import FiveG.NrRrc.ReconfPairs
import FiveG.NrRrc.MeasLocation

/-! Demands of 38.331 on the reconfiguration and on the measurements that the first readings found missing.
What an RRCReconfiguration does not make the UE do: 5.3.5.3. The derivation of the results of a cell outside RRC_CONNECTED: 5.5.3.3. What a report has on the best cells of the SCG, and what follows a report for several altitude events: 5.5.5.1. What the speed of the UE does not scale: 5.5.7.1. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act stops)
open FiveG.NrIdle (inRrc)

/-! ## On RRCReconfiguration -/

/-- The bearers and channels that the first RRCReconfiguration after a re-establishment brings back. -/
def repairResumed : List Act := reconfResumed.map fun b => resuming b.1
/-- The UE resumes SRB2, SRB4, SRB6, the DRBs, the multicast MRBs and the BH and Uu Relay RLC channels on the first RRCReconfiguration that follows a successful re-establishment. A later one, or one that follows no re-establishment, does not make it resume them, though they are suspended. A reconfiguration with sync is left aside: 5.3.5.5.2 has its own resumption. -/
abbrev reconfResumesOnlyAtFirst : Rule (RrcDeed repairResumed) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.isNot reconfFirstAfterReest ∧ x.message.has generalWithSync = false ∧ x.is (resumeSuspended x.deed.name)
  demands x := x.done = false
  respected := reconfAt [] (resuming "SRB2") [resumeSuspended "SRB2"] (done := false)
  broken := reconfAt [("masterCellGroup", present)] (resuming "all suspended DRBs") [resumeSuspended "all suspended DRBs"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfResumesOnlyAtFirst.watch : Watch reconfResumesOnlyAtFirst where read := rrcDeeds repairResumed

/-- The UE goes on with an application layer measurement configuration that has appLayerIdleInactiveConfig when RRCReconfiguration has no appLayerMeasConfig, or has one with idleInactiveReportAllowed while the RPLMN is in plmn-IdentityList of VarAppLayerPLMN-ListConfig. It does not tell upper layers of a release, does not discard the reports not fully submitted, and does not take itself as no longer configured to report.
    Left aside, for they end configurations by other clauses: fullConfig, the release of the SCG and measConfigAppLayerToReleaseList. -/
abbrev reconfGoesOnReporting : Rule (RrcDeed [appLayerForward, appLayerDiscardReports, appLayerNotReporting]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.is appLayerWithIdle ∧ reconfFull x = false ∧ reconfScgGoes x = false ∧ (x.message.has "appLayerMeasConfig" = false ∨ (x.message.has "idleInactiveReportAllowed" ∧ x.isNot setupRplmnOutOfAppList ∧ x.message.has "measConfigAppLayerToReleaseList" = false))
  demands x := x.done = false
  respected := reconfAt [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] appLayerForward [appLayerWithIdle] (done := false)
  broken := reconfAt [] appLayerDiscardReports [appLayerWithIdle]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfGoesOnReporting.watch : Watch reconfGoesOnReporting where read := rrcDeeds [appLayerForward, appLayerDiscardReports, appLayerNotReporting]

/-- A UE receives two messages: the second is not the first since its re-establishment, and has nothing on its application layer measurements. -/
def reconfRepairScenario : List Event := siCourse
  [siPlain (receivesRrc (reconfMsg [])) [resumeSuspended "SRB2", resumeSuspended "all suspended DRBs", appLayerWithIdle] [] [resuming "SRB2", resuming "all suspended DRBs", appLayerForward, appLayerDiscardReports, appLayerNotReporting]]
def reconfRepairSubject : Subject where
  title := "What an RRCReconfiguration does not make the UE do"
  members := [⟨reconfResumesOnlyAtFirst.watch⟩, ⟨reconfGoesOnReporting.watch⟩]
  scenario := reconfRepairScenario
  together := Or.inr (by decide +kernel)

/-! ## The results of cells outside RRC_CONNECTED -/

/-- Cause: the network wants results of NR carriers from this UE in RRC_IDLE or RRC_INACTIVE. Deed: it has the UE derive this quantity for each cell of a carrier, with the parameters of this field. -/
def measIdleNeed := meetsInRrc "need for measurements in RRC_IDLE or RRC_INACTIVE"
def measIdleDerivation := "configuration of a cell quantity to derive in RRC_IDLE or RRC_INACTIVE"
def measIdleDerives (quantity by_ : String) : Act := rcfAct measIdleDerivation quantity [("by", by_)]
/-- The network may have a UE in RRC_IDLE or in RRC_INACTIVE derive the RSRP and the RSRQ of each cell of the NR carriers, with the parameters of measIdleCarrierListNR in its VarMeasIdleConfig, for the measurements of 5.7.8.2a. -/
abbrev measNetworkMayInIdle : Rule (RrcDeed [rcfKind measIdleDerivation]) where
  sources := [⟨"38.331", "5.5.3.3"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.after measIdleNeed ∧ (x.inState idleState ∨ x.inState inactiveState) ∧ ["RSRP", "RSRQ"].contains (rcfEntry x).name = true ∧ (rcfEntry x).says "by" "measIdleCarrierListNR of VarMeasIdleConfig" = true
  demands x := x.done = true
  respected := siOn measIdleNeed (measIdleDerives "RSRP" "measIdleCarrierListNR of VarMeasIdleConfig") [inRrc idleState]
  broken := siOn measIdleNeed (measIdleDerives "RSRQ" "measIdleCarrierListNR of VarMeasIdleConfig") [inRrc inactiveState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkMayInIdle.watch : Watch measNetworkMayInIdle where read := rrcDeeds [rcfKind measIdleDerivation]

/-! ## Scaling -/

/-- Deed: for this measId, the UE scales this parameter of its configuration by its speed. -/
def measScaling := "scaling of a measurement parameter by the speed of the UE"
def measScalesBySpeed (id parameter : String) : Act := rcfAct measScaling id [("parameter", parameter)]
/-- Of the parameters of its measurements, the UE adapts only timeToTrigger to its speed. It scales no other, such as the hysteresis, an offset, a threshold or the reporting interval, whatever its mobility state. -/
abbrev measScalesNothingElse : Rule (RrcDeed [rcfKind measScaling]) where
  sources := [⟨"38.331", "5.5.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measEvaluating x ∧ (rcfEntry x).has "parameter" = true ∧ (rcfEntry x).says "parameter" "timeToTrigger" = false
  demands x := x.done = false
  respected := siOn (measEvaluates "MCG 3") (measScalesBySpeed "MCG 3" "hysteresis") [measHighSpeed, measSpeed "MCG" "oDot5" "oDot75"] (done := false)
  broken := siOn (measEvaluates "MCG 3") (measScalesBySpeed "MCG 3" "a3-Offset") [measHighSpeed, measSpeed "MCG" "oDot5" "oDot75"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measScalesNothingElse.watch : Watch measScalesNothingElse where read := rrcDeeds [rcfKind measScaling]

/-! ## The best cells of the SCG in a report for the MCG -/

/-- In measResultServFreqListNR-SCG, a best non-serving cell of measResultNeighCellListNR comes with its beams when the report configuration has reportQuantityRS-Indexes and maxNrofRS-IndexesToReport: the best beam, and the others above the consolidation threshold of the measurement object of the serving cell, chosen, ordered and described as 5.5.5.2 says for any cell. Without these two fields it comes without beams. -/
abbrev measScgBestHasBeams : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := ((x.sent.all measNrScgList).all fun c => (x.sent.all (resumeEntryOf "measResultNeighCellListNR" c)).all fun best =>
    if measAsksBeams (measR x) then measBeamsSaid x (measR x) best (((measHeld x measServingKind c).get "servingCellMO").getD "") else !x.sent.has (resumeEntryOf "resultsSSB-Indexes" best) && !x.sent.has (resumeEntryOf "resultsCSI-RS-Indexes" best)) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNrScgList, "SCG 0"), ("measResultNeighCellListNR of SCG 0", "17"), ("resultsSSB-Indexes of 17", "2")] })
    [asSecurityOn, generalNrScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA4"), ("rsType", "ssb"), ("reportAddNeighMeas", setupValue), ("reportQuantityRS-Indexes", "RSRP"), ("maxNrofRS-IndexesToReport", "2")] [("maxNrofRS-IndexesToReport", 2)], measServingWith "SCG 0" [("servingCellMO", "SCG 2")] [], measObject "SCG 2" [("ssb-ConfigMobility", present)], measThing "17" [("kind", measNear), ("object", "SCG 2")] [("ssb RSRP", 60)],
     measBeamResults "17" "ssb" ["0", "2"] [("RSRP of 0", 70), ("RSRP of 2", 75)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNrScgList, "SCG 0"), ("measResultNeighCellListNR of SCG 0", "17")] })
    [asSecurityOn, generalNrScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA4"), ("rsType", "ssb"), ("reportAddNeighMeas", setupValue), ("reportQuantityRS-Indexes", "RSRP"), ("maxNrofRS-IndexesToReport", "2")] [("maxNrofRS-IndexesToReport", 2)], measServingWith "SCG 0" [("servingCellMO", "SCG 2")] [], measObject "SCG 2" [("ssb-ConfigMobility", present)], measThing "17" [("kind", measNear), ("object", "SCG 2")] [("ssb RSRP", 60)],
     measBeamResults "17" "ssb" ["0", "2"] [("RSRP of 0", 70), ("RSRP of 2", 75)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measScgBestHasBeams.watch : Watch measScgBestHasBeams where read := rrcDeeds [submission measurementReport]

/-- In measResultServFreqListEUTRA-SCG, a best non-serving cell of measResultBestNeighCell comes with its results: each of RSRP, RSRQ and SINR that the UE has of this cell, with its value. -/
abbrev measScgBestHasResults : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := ((x.sent.all measLteScgList).all fun f => let e := resumeEntryOf "measResultBestNeighCell" f
    (x.sent.all e).all fun best => measQuantityNames.all fun q => x.sent.number (resumeEntryOf q e) == (measHeld x measThingKind best).number q) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measLteScgList, "1850"), ("measResultBestNeighCell of 1850", "44")], numbers := [("RSRP of measResultBestNeighCell of 1850", 50), ("RSRQ of measResultBestNeighCell of 1850", 20)] })
    [asSecurityOn, generalEutraScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventB1"), ("reportAddNeighMeas", setupValue)], measLteServing "1850" [], measThing "44" [("kind", measNear), ("object", "1850")] [("RSRP", 50), ("RSRQ", 20)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), (measLteScgList, "1850"), ("measResultBestNeighCell of 1850", "44")] })
    [asSecurityOn, generalEutraScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventB1"), ("reportAddNeighMeas", setupValue)], measLteServing "1850" [], measThing "44" [("kind", measNear), ("object", "1850")] [("RSRP", 50), ("RSRQ", 20)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measScgBestHasResults.watch : Watch measScgBestHasResults where read := rrcDeeds [submission measurementReport]

/-! ## After one report for several altitude events -/

/-- Several altitude events triggered together, and this measId is the one that stays: its threshold is nearer to the altitude of the UE than any other. -/
def measStaysAlone {l : List Act} (x : RrcDeed l) : Bool :=
  decide (1 < (measTogether x).length) && ((measTogether x).filter (·.2 == measNearest (measTogether x))).map (·.1) == [x.cause.value]
/-- Facts, to write a situation shortly: two events H1 with reportAmount 4 are triggered together, and the measId `MCG 3`, the nearer one, has sent so many reports. -/
def measTwoHigh (sent : Nat) : List Act :=
  let high := [("reportType", "eventTriggered"), ("eventId", "eventH1"), ("simulMultiTriggerSingleMeasReport", "true"), ("reportInterval", "ms480")]
  [reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 5" "MCG 2", measReport "MCG 1" high [("reportAmount", 4)], measReport "MCG 5" high [("reportAmount", 4)], measTriggered "MCG 3", measTriggered "MCG 4",
   measEntry "MCG 3" [] [("altitude difference", 2), ("numberOfReportsSent", sent)], measEntry "MCG 4" [] [("altitude difference", 30)]]
/-- When one report serves for several altitude events triggered together, what follows a report is due for the measId that stays, as after any other: the UE stops its periodical reporting timer if it runs, and starts it with the value of reportInterval while, with this report counted, numberOfReportsSent is below reportAmount. These events are event triggered: the UE removes for this measId neither the entry of VarMeasReportList nor the measId itself. It starts the timer in no other case and with no other value. -/
abbrev measAfterSharedReport : Rule (RrcDeed (measAfterCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measReportsNow x ∧ reconfItem x = x.cause.value ∧ measStaysAlone x
  demands x := x.done = siDue x measAfterCases
  respected := siOn (measReportStarts "MCG 3") (reconfOn (measRestarts "ms480") "MCG 3") (measTwoHigh 2)
  broken := siOn (measReportStarts "MCG 3") (reconfOn (measRestarts "ms480") "MCG 3") (measTwoHigh 3)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measAfterSharedReport.watch : Watch measAfterSharedReport where read := rrcDeeds (measAfterCases.map (·.1))

/-- A UE reports for the nearer of two events H1, and goes on with it. Another, in NE-DC, reports the best cell of the E-UTRA SCG with its results; a third, in NR-DC, that of the NR SCG with its beam. -/
def measRepairScenario : List Event := siCourse
  [siPlain (measReportStarts "MCG 3") (asSecurityOn :: measTwoHigh 2) [reconfOn (measRestarts "ms480") "MCG 3"] [reconfOn measDropsEntry "MCG 3", reconfOn reconfDropsMeasId "MCG 3"],
   siPlain (measReportStarts "MCG 3") [asSecurityOn, generalEutraScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventB1"), ("reportAddNeighMeas", setupValue)], measLteServing "1850" [], measThing "44" [("kind", measNear), ("object", "1850")] [("RSRP", 50)]]
     [submitsRrc { name := measurementReport, fields := [("measId", "3"), (measLteScgList, "1850"), ("measResultBestNeighCell of 1850", "44")], numbers := [("RSRP of measResultBestNeighCell of 1850", 50)] }],
   siPlain (measReportStarts "MCG 3") [asSecurityOn, generalNrScg, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA4"), ("rsType", "ssb"), ("reportAddNeighMeas", setupValue), ("reportQuantityRS-Indexes", "RSRP"), ("maxNrofRS-IndexesToReport", "2")] [("maxNrofRS-IndexesToReport", 2)], measServingWith "SCG 0" [("servingCellMO", "SCG 2")] [], measObject "SCG 2" [("ssb-ConfigMobility", present)], measThing "17" [("kind", measNear), ("object", "SCG 2")] [("ssb RSRP", 60)], measBeamResults "17" "ssb" ["2"] [("RSRP of 2", 75)]]
     [submitsRrc { name := measurementReport, fields := [("measId", "3"), (measNrScgList, "SCG 0"), ("measResultNeighCellListNR of SCG 0", "17"), ("resultsSSB-Indexes of 17", "2")] }],
   siPlain (measEvaluates "MCG 3") [measHighSpeed, measSpeed "MCG" "oDot5" "oDot75"] [] [measScalesBySpeed "MCG 3" "hysteresis"],
   siPlain measIdleNeed [inRrc idleState] [measIdleDerives "RSRP" "measIdleCarrierListNR of VarMeasIdleConfig"]]
def measRepairSubject : Subject where
  title := "Measurements: the best cells of the SCG, several altitude events, the speed, and RRC_IDLE"
  members := [⟨measAfterSharedReport.watch⟩, ⟨measScgBestHasBeams.watch⟩, ⟨measScgBestHasResults.watch⟩, ⟨measScalesNothingElse.watch⟩, ⟨measNetworkMayInIdle.watch⟩]
  scenario := measRepairScenario
  together := Or.inr (by decide +kernel)

/-! ## Pairs -/

theorem generalReportsAfterSecurity_apart_measScgBestHasBeams : Apart generalReportsAfterSecurity measScgBestHasBeams := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measScgBestHasResults : Apart generalReportsAfterSecurity measScgBestHasResults := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩

end FiveG.NrRrc
