import FiveG.NrRrc.InfoLogging
import FiveG.NrRrc.SiBlocks

/-! The idle/inactive measurements (38.331 5.7.8): the update of their configuration from system information, the measurements and their results, and T331. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc inSib1)

def infoIdleVar := "VarMeasIdleConfig"
def infoNrList := "measIdleCarrierListNR"
def infoEutraList := "measIdleCarrierListEUTRA"

/-! ## When the configurations are updated -/

/-- Cause: the UE selects a cell on entering RRC_IDLE or RRC_INACTIVE, from RRC_CONNECTED or RRC_INACTIVE. -/
def infoCellOnEntry := meetsInRrc "selection of a cell on entering RRC_IDLE or RRC_INACTIVE"
def infoUpdateIdle := actsAs "5.7.8.1a"
def infoUpdateReselection := actsAs "5.7.8.1b"
def infoUpdateCases : List (Act × SiCase) :=
  [(infoUpdateIdle, fun x => siIdleOrInactive x && x.isNot sdtOngoing && x.runs t331), (infoUpdateReselection, fun x => siIdleOrInactive x && x.isNot sdtOngoing && !x.got "SIB4")]
/-- When it selects a cell on entering RRC_IDLE or RRC_INACTIVE, and when SIB11 is updated, the UE updates its idle/inactive measurement configuration, if T331 runs, and its reselection measurement configuration, whether T331 runs or not; when SIB4 is updated, the first one only, if T331 runs. It does so for these reasons only outside SDT. For an update of system information during SDT, the clauses on SIB4 and SIB11 ask for the actions of 5.7.8.1a without this condition, and the rule leaves that case open. -/
abbrev infoStartsUpdate : Rule (RrcDeed (infoUpdateCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.8.1a"⟩, ⟨"38.331", "5.7.8.1b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = infoCellOnEntry ∨ (x.gotOne ["SIB4", "SIB11"] = true ∧ x.isNot sdtOngoing = true)) ∧ siInCases x infoUpdateCases
  demands x := x.done = siDue x infoUpdateCases
  respected := siOn infoCellOnEntry infoUpdateReselection [inRrc idleState]
  broken := siOn infoCellOnEntry infoUpdateIdle [inRrc inactiveState, timerRuns t331, sdtOngoing]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoStartsUpdate.watch : Watch infoStartsUpdate where read := rrcDeeds (infoUpdateCases.map (·.1))

/-! ## What the update does -/

/-- Fact: this field of the variable came in RRCRelease. SIB11 has the field in its measIdleConfigSIB. -/
def infoDedicated (field : String) : Act := { verb := "has, as received in RRCRelease,", name := field }
def infoSib11 (field : String) : SiCase := fun x => x.is (sibHas "SIB11" field) || (x.got "SIB11" && x.message.has field)
def infoFromSib (field var sib : String) : Act := { storing (field ++ " in " ++ var) with value := "from " ++ sib }
def infoRemoves (field var : String) : Act := releasing (field ++ " in " ++ var)
/-- One line for each field that SIB11 can give: its variable, the support that it needs, and the fields of RRCRelease that keep the UE from taking it. -/
def infoRowCases (rows : List (String × String × String × List String)) : List (Act × SiCase) := rows.flatMap fun (field, var, support, dedicated) =>
  let takes : SiCase := fun x => dedicated.all (fun f => x.isNot (infoDedicated f)) && x.is (supporting support)
  [(infoFromSib field var "SIB11", fun x => takes x && infoSib11 field x), (infoRemoves field var, fun x => takes x && !infoSib11 field x && x.is (hasInfoIn var field))]
def infoIdleRows := [(infoEutraList, infoIdleVar, "idleInactiveEUTRA-MeasReport", [infoEutraList, infoNrList]), (infoNrList, infoIdleVar, "idleInactiveNR-MeasReport", [infoEutraList, infoNrList]), ("measIdleValidityDuration", "VarEnhMeasIdleConfig", "measValidationReportEMR", ["measIdleValidityDuration"])]
def infoIdleCases : List (Act × SiCase) := infoRowCases infoIdleRows ++ [(actsAs "5.7.8.2a", siAlways)]
/-- In an update of the idle/inactive measurement configuration, the UE takes fields from measIdleConfigSIB of SIB11, or removes them, if stored, when SIB11 does not have them. It does so for measIdleCarrierListEUTRA and measIdleCarrierListNR of VarMeasIdleConfig only if neither of the two came in RRCRelease, each with the support of its report, idleInactiveEUTRA-MeasReport or idleInactiveNR-MeasReport; for measIdleValidityDuration of VarEnhMeasIdleConfig only if it did not come in RRCRelease, with the support of measValidationReportEMR. Otherwise it leaves them as they are. It then measures as 5.7.8.2a says. -/
abbrev infoUpdatesIdle : Rule (RrcDeed (infoIdleCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.8.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier infoUpdateIdle = true ∧ siInCases x infoIdleCases
  demands x := x.done = siDue x infoIdleCases
  respected := siAfterDeeds (siOn (siAcquired "SIB11" [(infoNrList, present)]) (infoFromSib infoNrList infoIdleVar "SIB11") [supporting "idleInactiveNR-MeasReport"]) [infoUpdateIdle]
  broken := siAfterDeeds (siOn (siAcquired "SIB11" [(infoNrList, present)]) (infoFromSib infoNrList infoIdleVar "SIB11") [supporting "idleInactiveNR-MeasReport", infoDedicated infoEutraList]) [infoUpdateIdle]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoUpdatesIdle.watch : Watch infoUpdatesIdle where read := rrcDeeds (infoIdleCases.map (·.1))

def infoReselectionVar := "VarMeasReselectionConfig"
def infoReselectionCases : List (Act × SiCase) := infoRowCases (["measReselectionCarrierListNR", "measReselectionValidityDuration"].map fun f => (f, infoReselectionVar, "reselection measurement reporting", [f]))
/-- In an update of the reselection measurement configuration, a UE that supports the reporting of reselection measurements takes measReselectionCarrierListNR and measReselectionValidityDuration, each if it did not come in RRCRelease, from measIdleConfigSIB of SIB11 into VarMeasReselectionConfig, and removes it, if stored, when SIB11 does not have it. It does neither for a field that came in RRCRelease, nor without this support. -/
abbrev infoUpdatesReselection : Rule (RrcDeed (infoReselectionCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.8.1b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier infoUpdateReselection = true ∧ siInCases x infoReselectionCases
  demands x := x.done = siDue x infoReselectionCases
  respected := siAfterDeeds (siOn infoCellOnEntry (infoRemoves "measReselectionCarrierListNR" infoReselectionVar) [supporting "reselection measurement reporting", hasInfoIn infoReselectionVar "measReselectionCarrierListNR"]) [infoUpdateReselection]
  broken := siAfterDeeds (siOn infoCellOnEntry (infoRemoves "measReselectionCarrierListNR" infoReselectionVar) [supporting "reselection measurement reporting", hasInfoIn infoReselectionVar "measReselectionCarrierListNR", infoDedicated "measReselectionCarrierListNR"]) [infoUpdateReselection]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoUpdatesReselection.watch : Watch infoUpdatesReselection where read := rrcDeeds (infoReselectionCases.map (·.1))

/-- Facts, each about an entry of measIdleCarrierListNR in VarMeasIdleConfig: it has no ssb-MeasConfig that came in RRCRelease; it has one that is stored; SIB11 has in its measIdleCarrierListNR an entry with the same carrier frequency and subcarrier spacing, and with ssb-MeasConfig; SIB4 has one such entry in interFreqCarrierFreqList. -/
def infoNoDedicatedSsb := fact "with an entry of measIdleCarrierListNR without ssb-MeasConfig of RRCRelease"
def infoStoredSsb := fact "with an entry of measIdleCarrierListNR with a stored ssb-MeasConfig"
def infoSsbIn (sib : String) : Act := { fact "with an SSB measurement configuration for an entry of measIdleCarrierListNR" with value := sib }
def infoSsb := "ssb-MeasConfig of the entry"
def infoSsbCases : List (Act × SiCase) :=
  [(infoRemoves infoSsb infoIdleVar, fun x => failOf infoNoDedicatedSsb x && failOf infoStoredSsb x), (infoFromSib infoSsb infoIdleVar "SIB11", fun x => failOf infoNoDedicatedSsb x && failOf (infoSsbIn "SIB11") x),
   (infoFromSib infoSsb infoIdleVar "SIB4", fun x => failOf infoNoDedicatedSsb x && !failOf (infoSsbIn "SIB11") x && failOf (infoSsbIn "SIB4") x)]
/-- In an update of the idle/inactive measurement configuration, for each entry of measIdleCarrierListNR whose ssb-MeasConfig did not come in RRCRelease, and for no other, the UE removes the stored ssb-MeasConfig, if any, and stores the SSB measurement configuration of the same carrier frequency and subcarrier spacing: that of measIdleCarrierListNR of SIB11 if it has one with ssb-MeasConfig; otherwise that of interFreqCarrierFreqList of SIB4, if any; otherwise none.
    What it stores is nrofSS-BlocksToAverage, absThreshSS-BlocksConsolidation, smtc, ssb-ToMeasure, deriveSSB-IndexFromCell and ss-RSSI-Measurement. -/
abbrev infoUpdatesSsb : Rule (RrcDeed (infoSsbCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.8.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier infoUpdateIdle = true ∧ siInCases x infoSsbCases
  demands x := x.done = siDue x infoSsbCases
  respected := siAfterDeeds (siOn (siAcquired "SIB4") (reconfOn (infoFromSib infoSsb infoIdleVar "SIB4") "1") [reconfOn infoNoDedicatedSsb "1", reconfOn (infoSsbIn "SIB4") "1"]) [infoUpdateIdle]
  broken := siAfterDeeds (siOn (siAcquired "SIB4") (reconfOn (infoFromSib infoSsb infoIdleVar "SIB4") "1") [reconfOn infoNoDedicatedSsb "1", reconfOn (infoSsbIn "SIB4") "1", reconfOn (infoSsbIn "SIB11") "1"]) [infoUpdateIdle]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoUpdatesSsb.watch : Watch infoUpdatesSsb where read := rrcDeeds (infoSsbCases.map (·.1))

/-! ## The measurements -/

/-- Cause: the UE goes through its idle/inactive measurements. Fact: VarMeasIdleConfig has this entry in this list, named by its carrier, with its fields; an entry of NR with ssb-MeasConfig has ("ssb-MeasConfig", present). -/
def infoIdleRound := meetsInRrc "idle/inactive measurements to perform"
def infoCarrier (list carrier : String) (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := measHolds list carrier fields numbers
/-- Fact: the UE supports this between the serving carrier and the carrier of the entry. -/
def infoPairs (what carrier : String) : Act := { verb := "supports, between the serving carrier and another one,", name := what, value := carrier }
def infoIdleNow : SiCase := fun x => siIdleOrInactive x && x.runs t331 && x.isNot sdtOngoing
def infoRats : List (String × String × String) := [(infoEutraList, "idleModeMeasurementsEUTRA", "NE-DC"), (infoNrList, "idleModeMeasurementsNR", "carrier aggregation or NR-DC")]
def infoMeasured (list sib1 pair : String) : SiCase := fun x =>
  let c := reconfItem x
  measHas x list c && x.is (sibHas inSib1 sib1) && x.is (infoPairs pair c) && (list != infoNrList || (measHeld x list c).has "ssb-MeasConfig")
def infoSortsRsrq {l : List Act} (x : RrcDeed l) (list carrier : String) : Bool := (measHeld x list carrier).get "report quantities" == some "rsrq"
def infoMeasures (list : String) : Act := carriesOut ("idle/inactive measurements on the carrier and bandwidth, or subcarrier spacing, of an entry of " ++ list)
def infoSortsBy (list quantity : String) : Act := considering ("the sorting quantity of the cells of an entry of " ++ list) quantity
def infoMeasureCases : List (Act × SiCase) := infoRats.flatMap (fun (list, sib1, pair) =>
  [(infoMeasures list, infoMeasured list sib1 pair), (infoSortsBy list "RSRQ", fun x => infoMeasured list sib1 pair x && infoSortsRsrq x list (reconfItem x)), (infoSortsBy list "RSRP", fun x => infoMeasured list sib1 pair x && !infoSortsRsrq x list (reconfItem x))]) ++
  [(actsAs "5.5.3.3" "cell quality of the cells of an entry of measIdleCarrierListNR", infoMeasured infoNrList "idleModeMeasurementsNR" "carrier aggregation or NR-DC"), (considering "the beam quality" "the result of the beam, averaged as in 38.215", infoMeasured infoNrList "idleModeMeasurementsNR" "carrier aggregation or NR-DC")]
/-- Facts on which notes leave the UE free: the SSB configuration of an NR carrier came by dedicated signalling and differs from the one that the serving cell broadcasts; the UE has more frequencies than it can measure or report; SIB5 has idleModeMeasVoiceFallback. -/
def infoSsbDiffers := fact "with an SSB configuration of a carrier that differs from the one broadcast"
def infoTooMany := fact "configured with more frequencies than it can measure or report"
def infoVoiceFallback := sibHas "SIB5" "idleModeMeasVoiceFallback"
/-- While T331 runs, in RRC_IDLE or RRC_INACTIVE and outside SDT, a UE with an idle/inactive measurement configuration measures the carrier of each entry of measIdleCarrierListEUTRA, if SIB1 has idleModeMeasurementsEUTRA and it supports NE-DC between the serving carrier and this one; and of each entry of measIdleCarrierListNR with ssb-MeasConfig, if SIB1 has idleModeMeasurementsNR and it supports carrier aggregation or NR-DC between the two. It does not measure the others for this purpose.
    The sorting quantity of the cells is RSRQ if reportQuantitiesEUTRA, or reportQuantities, is rsrq, and RSRP otherwise. On NR it derives the cell quality as 5.5.3.3 says, and takes as beam quality the result of the beam, averaged as 38.215 says.
    The rule leaves open what the notes leave to the UE: a carrier whose dedicated SSB configuration differs from the broadcast one, more frequencies than the UE can handle, and idleModeMeasVoiceFallback in SIB5. -/
abbrev infoMeasuresIdle : Rule (RrcDeed (infoMeasureCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.8.1"⟩, ⟨"38.331", "5.7.8.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = infoIdleRound ∧ infoIdleNow (x.retag []) = true ∧ [infoSsbDiffers, infoTooMany, infoVoiceFallback].all x.isNot = true ∧ siInCases x infoMeasureCases
  demands x := x.done = siDue x infoMeasureCases
  respected := siOn infoIdleRound (reconfOn (infoSortsBy infoNrList "RSRP") "620000") [inRrc idleState, timerRuns t331, sibHas inSib1 "idleModeMeasurementsNR", infoPairs "carrier aggregation or NR-DC" "620000", infoCarrier infoNrList "620000" [("ssb-MeasConfig", present), ("report quantities", "both")]]
  broken := siOn infoIdleRound (reconfOn (infoMeasures infoNrList) "620000") [inRrc idleState, timerRuns t331, sibHas inSib1 "idleModeMeasurementsNR", infoPairs "carrier aggregation or NR-DC" "620000", infoCarrier infoNrList "620000" [("report quantities", "both")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoMeasuresIdle.watch : Watch infoMeasuresIdle where read := rrcDeeds (infoMeasureCases.map (·.1))

/-! ## The results -/

/-- Deed: the UE stores in VarMeasIdleReport the results of these cells of the carrier, in this order, in these quantities. -/
def infoStoresCells (list carrier : String) (cells quantities : List String) : Act :=
  { verb := "stores in VarMeasIdleReport the cells of a carrier of", name := list, about := pack ({ name := carrier, fields := cells.map (("cell", ·)) ++ quantities.map (("quantity", ·)) } : RrcMessage) }
def infoStoreKinds : List Act := [infoEutraList, infoNrList].map fun l => FiveG.NrIdle.kind (infoStoresCells l "" [] [])
def infoQuantities (said : Option String) : List String := if said == some "rsrp" then ["RSRP"] else if said == some "rsrq" then ["RSRQ"] else ["RSRP", "RSRQ"]
/-- maxCellMeasIdle of 6.4. -/
def infoMaxCells := 8
/-- The cells of the deed are the applicable ones that pass the thresholds, the best first. -/
def infoCellsRight {l : List Act} (x : RrcDeed l) : Bool :=
  let said : RrcMessage := unpack x.deed.about
  let c := measHeld x x.deed.name said.name
  let sort := if infoSortsRsrq x x.deed.name said.name then "RSRQ" else "RSRP"
  let items := (failItems x x.deed.name).filter (·.says "frequency" said.name)
  let value (m : RrcMessage) : Nat := (m.number sort).getD 0
  let named := c.all "measCellList"
  let applicable := if named != [] then items.filter fun m => named.contains m.name else items.filter fun m => items.countP (fun n => value m < value n) < infoMaxCells
  let due := applicable.filter fun m => ["RSRP", "RSRQ"].all fun q => (c.number (resumeEntryOf "quality threshold" q)).all fun t => (m.number q).any fun v => t < v
  measTop (if named != [] then due.length else min infoMaxCells due.length) (due.map fun m => (m.name, value m)) (said.all "cell") && said.all "quantity" == infoQuantities (c.get "report quantities")
/-- For each carrier that it measures, the UE stores in VarMeasIdleReport, in measReportIdleEUTRA or in measResultsPerCarrierListIdleNR of measReportIdleNR, the results in the quantities of reportQuantitiesEUTRA or reportQuantities, in decreasing order of the sorting quantity. The cells that count are those of measCellListEUTRA or measCellListNR if the entry has it, otherwise the strongest identified ones, maxCellMeasIdle at most. With qualityThresholdEUTRA or qualityThreshold, it stores only those whose RSRP and RSRQ are above the values given there; without, all of them. -/
abbrev infoStoresResults : Rule (RrcDeed infoStoreKinds) where
  sources := [⟨"38.331", "5.7.8.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = infoIdleRound ∧ infoIdleNow (x.retag []) = true ∧ measHas x x.deed.name (unpack x.deed.about : RrcMessage).name = true ∧ x.done = true
  demands x := infoCellsRight x = true
  respected := siOn infoIdleRound (infoStoresCells infoNrList "620000" ["7", "5"] ["RSRP"]) [inRrc idleState, timerRuns t331, infoCarrier infoNrList "620000" [("report quantities", "rsrp")] [("quality threshold of RSRP", 30)], failItem infoNrList "5" [("RSRP", 40)] [("frequency", "620000")], failItem infoNrList "7" [("RSRP", 60)] [("frequency", "620000")], failItem infoNrList "9" [("RSRP", 30)] [("frequency", "620000")]]
  broken := siOn infoIdleRound (infoStoresCells infoNrList "620000" ["5"] ["RSRP"]) [inRrc idleState, timerRuns t331, infoCarrier infoNrList "620000" [("report quantities", "rsrp"), ("measCellList", "7")], failItem infoNrList "5" [("RSRP", 40)] [("frequency", "620000")], failItem infoNrList "7" [("RSRP", 60)] [("frequency", "620000")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoStoresResults.watch : Watch infoStoresResults where read := rrcDeeds infoStoreKinds

/-- Having measured a carrier, the UE stores its cell results. -/
abbrev infoStoresEach : Rule (RrcDeed infoStoreKinds) where
  sources := [⟨"38.331", "5.7.8.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = infoIdleRound ∧ x.didEarlier (reconfOn (infoMeasures x.deed.name) (unpack x.deed.about : RrcMessage).name) = true
  demands x := x.done = true
  respected := siAfterDeeds (siOn infoIdleRound (infoStoresCells infoNrList "620000" ["7"] ["RSRP"])) [reconfOn (infoMeasures infoNrList) "620000"]
  broken := siAfterDeeds (siOn infoIdleRound (infoStoresCells infoNrList "620000" [] []) [] false) [reconfOn (infoMeasures infoNrList) "620000"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoStoresEach.watch : Watch infoStoresEach where read := rrcDeeds infoStoreKinds

def infoStoresResults_with_infoStoresEach : Agree infoStoresResults infoStoresEach := ⟨siAfterDeeds (siOn infoIdleRound (infoStoresCells infoNrList "620000" [] ["RSRP"]) [inRrc idleState, timerRuns t331, infoCarrier infoNrList "620000" [("report quantities", "rsrp")]]) [reconfOn (infoMeasures infoNrList) "620000"], by decide +kernel⟩
def infoServingResult := setsValue "measResultServingCell of measReportIdleNR of VarMeasIdleReport" "RSRP and RSRQ of the serving cell"
/-- If, and only if, the UE measures a carrier of one of the two lists, it also stores the RSRP and the RSRQ of the serving cell, in measResultServingCell of measReportIdleNR. -/
abbrev infoStoresServing : Rule (RrcDeed [infoServingResult]) where
  sources := [⟨"38.331", "5.7.8.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = infoIdleRound
  demands x := x.done = ([infoEutraList, infoNrList].any fun l => x.earlier.any fun a => FiveG.NrIdle.kind a == infoMeasures l)
  respected := siAfterDeeds (siOn infoIdleRound infoServingResult) [reconfOn (infoMeasures infoEutraList) "1300"]
  broken := siOn infoIdleRound infoServingResult
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoStoresServing.watch : Watch infoStoresServing where read := rrcDeeds [infoServingResult]

/-! ## The beams -/

/-- Deed: the UE puts these beams of a cell of this NR carrier in resultsSSB-Indexes, in this order, with their results in these quantities. The serving cell is named "serving cell". Facts: the UE supports idleInactiveNR-MeasBeamReport for the frequency range of this carrier; SIB2 of the serving cell has this absThreshSS-BlocksConsolidation. -/
def infoStoresBeams (carrier cell : String) (beams quantities : List String) : Act :=
  { verb := "stores in VarMeasIdleReport", name := "the beams of a cell", about := pack ({ name := cell, fields := [("carrier", carrier)] ++ beams.map (("beam", ·)) ++ quantities.map (("quantity", ·)) } : RrcMessage) }
def infoBeamSupport (carrier : String) : Act := { supporting "idleInactiveNR-MeasBeamReport for the frequency range of the carrier" with value := carrier }
def infoThreshold := "absThreshSS-BlocksConsolidation"
def infoSib2Threshold (n : Nat) : Act := measHolds "SIB2" "" [] [(infoThreshold, n)]
def infoBeamCell {l : List Act} (x : RrcDeed l) : String := (unpack x.deed.about : RrcMessage).name
def infoBeamCarrier {l : List Act} (x : RrcDeed l) : String := ((unpack x.deed.about : RrcMessage).get "carrier").getD ""
def infoBeamsDue {l : List Act} (x : RrcDeed l) (c : RrcMessage) (carrier : String) : Bool := c.has "beamMeasConfigIdle" && x.is (infoBeamSupport carrier)
def infoBeamsRight {l : List Act} (x : RrcDeed l) : Bool :=
  let said : RrcMessage := unpack x.deed.about
  let carrier := (said.get "carrier").getD ""
  let c := measHeld x infoNrList carrier
  let asked := c.get "reportQuantityRS-Indexes"
  let all := measBeamsBy (measHeld x (measBeamKind "ssb") said.name) (if asked == some "rsrq" then "RSRQ" else "RSRP")
  let n := match (if said.name == measServingKind then measHeld x "SIB2" "" else c).number infoThreshold with | none => 1 | some t => max 1 (all.countP fun b => t < b.2)
  measTop (min ((c.number "maxNrofRS-IndexesToReport").getD 0) n) all (said.all "beam") && said.all "quantity" == (if c.says "includeBeamMeasurements" "true" then infoQuantities asked else [])
/-- For each cell whose results it stores on an NR carrier, and for the serving cell when it measures and an entry has the serving frequency, the UE gives beams if the entry has beamMeasConfigIdle and it supports idleInactiveNR-MeasBeamReport for the frequency range of the carrier, and only then.
    It derives them on SS/PBCH blocks in the quantities of reportQuantityRS-Indexes, and sorts them by RSRQ if this is rsrq, otherwise by RSRP. resultsSSB-Indexes has, in decreasing order, maxNrofRS-IndexesToReport indexes at most: the best beam, and, if absThreshSS-BlocksConsolidation is there, the others above it. This threshold is the one of the entry, and, for the serving cell, the one of SIB2. The beam results are there, in these quantities, if includeBeamMeasurements is true, and only then. -/
abbrev infoStoresBeamsOf : Rule (RrcDeed [FiveG.NrIdle.kind (infoStoresBeams "" "" [] [])]) where
  sources := [⟨"38.331", "5.7.8.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = infoIdleRound ∧ (infoBeamCell x == measServingKind || x.earlier.any (fun a => infoStoreKinds.contains (FiveG.NrIdle.kind a) && a.name == infoNrList && (unpack a.about : RrcMessage).says "cell" (infoBeamCell x))) = true
  demands x := x.done = ((x.didEarlier (reconfOn (infoMeasures infoNrList) (infoBeamCarrier x)) || (infoBeamCell x == measServingKind && x.didEarlier infoServingResult)) && infoBeamsDue x (measHeld x infoNrList (infoBeamCarrier x)) (infoBeamCarrier x)) ∧ (x.done = true → infoBeamsRight x = true)
  respected := siAfterDeeds (siOn infoIdleRound (infoStoresBeams "620000" "7" ["2", "0"] ["RSRP"]) [infoBeamSupport "620000", infoCarrier infoNrList "620000" [("beamMeasConfigIdle", present), ("reportQuantityRS-Indexes", "rsrp"), ("includeBeamMeasurements", "true")] [("maxNrofRS-IndexesToReport", 4), (infoThreshold, 30)], measBeamResults "7" "ssb" ["0", "1", "2"] [("RSRP of 0", 40), ("RSRP of 1", 20), ("RSRP of 2", 50)]]) [reconfOn (infoMeasures infoNrList) "620000", infoStoresCells infoNrList "620000" ["7"] ["RSRP"]]
  broken := siAfterDeeds (siOn infoIdleRound (infoStoresBeams "620000" "7" ["2", "0"] []) [infoBeamSupport "620000", infoCarrier infoNrList "620000" [("beamMeasConfigIdle", present), ("reportQuantityRS-Indexes", "rsrp")] [("maxNrofRS-IndexesToReport", 4)], measBeamResults "7" "ssb" ["0", "2"] [("RSRP of 0", 40), ("RSRP of 2", 50)]]) [reconfOn (infoMeasures infoNrList) "620000", infoStoresCells infoNrList "620000" ["7"] ["RSRP"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoStoresBeamsOf.watch : Watch infoStoresBeamsOf where read := rrcDeeds [FiveG.NrIdle.kind (infoStoresBeams "" "" [] [])]

/-! ## T331 -/

/-- When T331 expires or is stopped, the UE releases VarMeasIdleConfig. -/
abbrev infoT331Over : Rule (RrcDeed [releasing infoIdleVar]) where
  sources := [⟨"38.331", "5.7.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t331) = true ∨ x.didEarlier (stops t331) = true ∨ x.didEarlier (actsAs "5.7.8.3") = true
  demands x := x.done = true
  respected := siOn (expires t331) (releasing infoIdleVar)
  broken := siOn (expires t331) (releasing infoIdleVar) [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoT331Over.watch : Watch infoT331Over where read := rrcDeeds [releasing infoIdleVar]

/-- Causes: a cell is selected or re-selected, in NR or in another RAT. Facts, on validityAreaList of VarMeasIdleConfig: the serving frequency is the carrierFreq of an entry; this entry has validityCellList; the physical cell identity of the serving cell is in it. -/
def infoCellChange (to : String) : Act := meetsInRrc "cell selection or reselection" to
def infoArea := hasInfoIn infoIdleVar "validityAreaList"
def infoAreaFrequency := fact "on a frequency of an entry of validityAreaList"
def infoAreaCells := fact "with validityCellList in the entry of validityAreaList for its frequency"
def infoAreaCell := fact "on a cell of validityCellList"
def infoOutside : SiCase := fun x => x.is infoArea && (x.isNot infoAreaFrequency || (x.is infoAreaCells && x.isNot infoAreaCell))
def infoLeaves : SiCase := fun x => x.runs t331 && (x.cause == infoCellChange "another RAT" || infoOutside x)
/-- While T331 runs, the UE stops it and does as 5.7.8.3 says when it selects or re-selects a cell of another RAT; and, for a cell of NR, when validityAreaList is configured and the serving frequency is that of none of its entries, or is that of an entry with a validityCellList that does not have the physical cell identity of the serving cell. Within the area, or without validityAreaList, a cell of NR does not make it do so. -/
abbrev infoLeavesArea : Rule (RrcDeed ([(stops t331, infoLeaves), (actsAs "5.7.8.3", infoLeaves)].map (·.1))) where
  sources := [⟨"38.331", "5.7.8.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = infoCellChange "NR" ∨ x.cause = infoCellChange "another RAT") ∧ siInCases x [(stops t331, infoLeaves), (actsAs "5.7.8.3", infoLeaves)]
  demands x := x.done = siDue x [(stops t331, infoLeaves), (actsAs "5.7.8.3", infoLeaves)]
  respected := siOn (infoCellChange "NR") (stops t331) [timerRuns t331, infoArea]
  broken := siOn (infoCellChange "NR") (stops t331) [timerRuns t331, infoArea, infoAreaFrequency]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoLeavesArea.watch : Watch infoLeavesArea where read := rrcDeeds ([(stops t331, infoLeaves), (actsAs "5.7.8.3", infoLeaves)].map (·.1))

/-! ## The subjects -/

/-- A UE enters RRC_IDLE, gets SIB11, then leaves the validity area. -/
def infoIdleConfigScenario : List Event := siCourse
  [siPlain infoCellOnEntry [inRrc idleState, timerRuns t331, supporting "idleInactiveNR-MeasReport", reconfOn infoNoDedicatedSsb "1", reconfOn (infoSsbIn "SIB4") "1"] [infoUpdateIdle, infoUpdateReselection, actsAs "5.7.8.2a", reconfOn (infoFromSib infoSsb infoIdleVar "SIB4") "1"] [infoRemoves infoNrList infoIdleVar, infoRemoves "measReselectionCarrierListNR" infoReselectionVar] ++
   uponCause (siAcquired "SIB11" [(infoNrList, present)]) [infoUpdateIdle, infoUpdateReselection, infoFromSib infoNrList infoIdleVar "SIB11", actsAs "5.7.8.2a", reconfOn (infoFromSib infoSsb infoIdleVar "SIB4") "1"] ++ knowing [infoArea] ++ uponCause (infoCellChange "NR") [stops t331, actsAs "5.7.8.3", releasing infoIdleVar]]
def infoIdleConfigSubject : Subject where
  title := "Idle/inactive measurements: the configuration and T331"
  members := [⟨infoStartsUpdate.watch⟩, ⟨infoUpdatesIdle.watch⟩, ⟨infoUpdatesReselection.watch⟩, ⟨infoUpdatesSsb.watch⟩, ⟨infoT331Over.watch⟩, ⟨infoLeavesArea.watch⟩]
  scenario := infoIdleConfigScenario
  together := Or.inr (by decide +kernel)

/-- A UE measures an NR carrier, with its beams. -/
def infoIdleMeasuringScenario : List Event := siCourse
  [siPlain infoIdleRound [inRrc inactiveState, timerRuns t331, sibHas inSib1 "idleModeMeasurementsNR", infoPairs "carrier aggregation or NR-DC" "620000", infoBeamSupport "620000", infoCarrier infoNrList "620000" [("ssb-MeasConfig", present), ("report quantities", "rsrq"), ("beamMeasConfigIdle", present), ("reportQuantityRS-Indexes", "both")] [("maxNrofRS-IndexesToReport", 4)],
   failItem infoNrList "5" [("RSRP", 60), ("RSRQ", 40)] [("frequency", "620000")], failItem infoNrList "7" [("RSRP", 40), ("RSRQ", 60)] [("frequency", "620000")], measBeamResults "7" "ssb" ["0", "2"] [("RSRP of 0", 40), ("RSRP of 2", 50)]]
   [reconfOn (infoMeasures infoNrList) "620000", reconfOn (infoSortsBy infoNrList "RSRQ") "620000", infoStoresCells infoNrList "620000" ["7", "5"] ["RSRQ"], infoStoresBeams "620000" "7" ["2"] [], infoServingResult] [reconfOn (infoSortsBy infoNrList "RSRP") "620000"]]
def infoIdleMeasuringSubject : Subject where
  title := "Idle/inactive measurements: measuring and storing"
  members := [⟨infoMeasuresIdle.watch⟩, ⟨infoStoresResults.watch⟩, ⟨infoStoresEach.watch⟩, ⟨infoStoresServing.watch⟩, ⟨infoStoresBeamsOf.watch⟩]
  scenario := infoIdleMeasuringScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
