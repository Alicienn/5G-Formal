import FiveG.NrRrc.UeInfoSuccess

/-! The report of a successful handover (38.331 5.7.10.6): when it is made, and the content that is proper to it, with the field descriptions of SuccessHO-Report in UEInformationResponse. What it shares with the report on a PSCell is in `UeInfoSuccess`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-- A storing of the report on a successful handover, done or not, with its situation.
From: none, it is a name for what the rules of these files judge -/
abbrev ueInfoHoDeed := RrcDeed ueInfoHoDeeds
def ueInfoHoStored {l : List Act} (x : RrcDeed l) : Bool := x.after ueInfoHoEnds && x.done

/-- On the completion of a handover the UE stores a report in VarSuccessHO-Report in these cases, and in no other.
    For a reconfiguration with sync: the time elapsed of T304, in percent of its value in the RRCReconfiguration applied, is greater than thresholdPercentageT304, if this is in the successHO-Config received before; or sourceDAPS-FailureReporting of the source PCell is true and a radio link failure occurred at the source PCell during the DAPS handover while T304 ran.
    For a reconfiguration with sync or a mobility from NR to E-UTRA: the time elapsed of T310, in percent of the value configured while the UE was connected to the source PCell, is greater than the thresholdPercentageT310 of the source PCell; or T312 for the measurement identity of the target cell ran as the execution started and its time elapsed, in percent of its value configured then, is greater than the thresholdPercentageT312 of the source PCell. -/
abbrev ueInfoHoTriggers : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after ueInfoHoEnds
  demands x := x.done = ueInfoTriggered false (ueInfoOwn x)
  respected := ueInfoHoOf [("procedure", ueInfoToLte)] [("elapsed time of T304", 95), ("value of T304", 100), ("thresholdPercentageT304", 80)] [] []
  broken := upon ueInfoHoEnds (ueInfoStoresHo []) [ueInfoHolds ueInfoChange [("procedure", ueInfoSync)] [("elapsed time of T312", 90), ("value of T312", 100), ("thresholdPercentageT312 of the source PCell", 80)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoTriggers.watch : Watch ueInfoHoTriggers where read := rrcDeeds ueInfoHoDeeds

/-- The report has the cells of the handover and the identity that the UE had from the target:
    sourcePCellId, the global cell identity of the source PCell, with the tracking area code if it is available;
    for a reconfiguration with sync, c-RNTI, the C-RNTI that the target PCell assigned, and targetPCellId, the global cell identity of the target PCell with the tracking area code, if available; otherwise targetCell-PCI-ARFCN, its physical cell identity and carrier frequency, and the content of targetPCellId is then left to the UE;
    for a mobility from NR to E-UTRA, eutra-TargetCellInfo with targetPCellId, the global cell identity and the tracking area code of the target PCell if available, and otherwise its physical cell identity and carrier frequency; the content of targetCellInfo is then left to the UE. If eutra-C-RNTI is there, it is the C-RNTI that the E-UTRA target PCell assigned. Each field is absent for the other kind of handover. -/
abbrev ueInfoHoCells : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let sync := ueInfoWas own ueInfoSync; let wide := own.get (ueInfoGlobal "target PCell"); let assigned := own.get "C-RNTI assigned by the target PCell"
  ueInfoIs m "sourcePCellId of sourceCellInfo" (own.get (ueInfoGlobal "source PCell")) && ueInfoIs m "c-RNTI" (if sync then assigned else none) && (!sync || wide.isNone || m.get "targetPCellId of targetCellInfo" == wide) &&
  ueInfoIs m "targetCell-PCI-ARFCN" (if sync && wide.isNone then own.get (ueInfoLocal "target PCell") else none) && ueInfoIs m "targetPCellId of eutra-TargetCellInfo" (if ueInfoWas own ueInfoToLte then ueInfoCell own "target PCell" else none) &&
  (!m.has "eutra-C-RNTI" || (ueInfoWas own ueInfoToLte && m.get "eutra-C-RNTI" == assigned))) = true
  respected := ueInfoHoOf [("procedure", ueInfoSync), (ueInfoGlobal "source PCell", "a"), (ueInfoLocal "target PCell", "b"), ("C-RNTI assigned by the target PCell", "4601")] [] [] [("sourcePCellId of sourceCellInfo", "a"), ("c-RNTI", "4601"), ("targetCell-PCI-ARFCN", "b")]
  broken := ueInfoHoOf [("procedure", ueInfoToLte), (ueInfoGlobal "source PCell", "a"), (ueInfoGlobal "target PCell", "b")] [] [] [("sourcePCellId of sourceCellInfo", "a"), ("targetPCellId of targetCellInfo", "b")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoCells.watch : Watch ueInfoHoCells where read := rrcDeeds ueInfoHoDeeds

/-- After a CHO with candidate SCGs, and not otherwise, the report has sourcePSCellId in sourcePSCellInfo, the global cell identity of the source PSCell, with the tracking area code if it is available, and targetPSCellID, that of the target PSCell if available, and otherwise its physical cell identity and carrier frequency. -/
abbrev ueInfoHoPsCells : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := (let own := ueInfoOwn x; let scg := ueInfoWas own ueInfoChoScg
  ueInfoIs (generalContent x) "sourcePSCellId of sourcePSCellInfo" (if scg then own.get (ueInfoGlobal "source PSCell") else none) && ueInfoIs (generalContent x) "targetPSCellID" (if scg then ueInfoCell own "target PSCell" else none)) = true
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("procedure", ueInfoChoScg), (ueInfoGlobal "source PSCell", "a"), (ueInfoLocal "target PSCell", "b")] [] [] [("sourcePSCellId of sourcePSCellInfo", "a"), ("targetPSCellID", "b")]
  broken := ueInfoHoOf [("procedure", ueInfoSync), (ueInfoGlobal "source PSCell", "a")] [] [] [("sourcePSCellId of sourcePSCellInfo", "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoPsCells.watch : Watch ueInfoHoPsCells where read := rrcDeeds ueInfoHoDeeds

/-- After a mobility from NR to E-UTRA, eutra-TargetCellInfo has in targetCellMeas the cell level RSRP, RSRQ and, if available, SINR of the target PCell, from the measurements available up to the moment when the UE sends the E-UTRA RRCConnectionReconfigurationComplete; after another handover it has none.
    In measResultListEUTRA of measResultNeighCells, the report has an entry for each measObjectEUTRA that the source PCell configured and for which measurements are available: the best measured cells, 8 at most, in decreasing order of RSRP if it is available, and otherwise of RSRQ, each with the optional fields that are available. -/
abbrev ueInfoHoEutra : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let list := "measResultListEUTRA of measResultNeighCells"; let measured (f : String) := (own.all (resumeEntryOf "cell" f)).filter fun c => measQuantityNames.any fun q => own.has (resumeEntryOf q c)
  measQuantityNames.all (fun q => ueInfoCounts m (resumeEntryOf q "targetCellMeas of eutra-TargetCellInfo") (if ueInfoWas own ueInfoToLte then own.number (resumeEntryOf q "target PCell") else none)) &&
  m.all list == (own.all "measObjectEUTRA of the source PCell").filter (fun f => !(measured f).isEmpty) && (m.all list).all fun f => measTop ueInfoMostCells (ueInfoRankBy own (measured f) ["RSRP", "RSRQ"]) (m.all (resumeEntryOf "measResultList" f)) &&
    (m.all (resumeEntryOf "measResultList" f)).all fun c => ueInfoSame m own (measQuantityNames.map fun q => resumeEntryOf q c)) = true
  respected := ueInfoHoOf [("procedure", ueInfoToLte), ("measObjectEUTRA of the source PCell", "1850"), ("cell of 1850", "a"), ("cell of 1850", "b")] [("RSRP of target PCell", 60), ("RSRP of a", 30), ("RSRP of b", 40), ("RSRQ of b", 10)] []
    [("measResultListEUTRA of measResultNeighCells", "1850"), ("measResultList of 1850", "b"), ("measResultList of 1850", "a")] [("RSRP of targetCellMeas of eutra-TargetCellInfo", 60), ("RSRP of a", 30), ("RSRP of b", 40), ("RSRQ of b", 10)]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("measObjectEUTRA of the source PCell", "1850"), ("cell of 1850", "a"), ("cell of 1850", "b")] [("RSRP of a", 30), ("RSRP of b", 40)] []
    [("measResultListEUTRA of measResultNeighCells", "1850"), ("measResultList of 1850", "a"), ("measResultList of 1850", "b")] [("RSRP of a", 30), ("RSRP of b", 40)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoEutra.watch : Watch ueInfoHoEutra where read := rrcDeeds ueInfoHoDeeds

/-- sourceCellInfo has rlf-InSourceDAPS, true, if the last handover executed was a DAPS handover during which a radio link failure occurred at the source PCell while T304 ran, whatever the configuration of the report, and not otherwise. -/
abbrev ueInfoHoDapsFailure : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := ueInfoFlag (generalContent x) "rlf-InSourceDAPS of sourceCellInfo" (ueInfoDapsFailed (ueInfoOwn x))
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("procedure", ueInfoDaps), ("radio link failure at the source PCell while T304 ran", "true")] [] [] [("rlf-InSourceDAPS of sourceCellInfo", "true")]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("procedure", ueInfoDaps)] [] [] [("rlf-InSourceDAPS of sourceCellInfo", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoDapsFailure.watch : Watch ueInfoHoDapsFailure where read := rrcDeeds ueInfoHoDeeds

/-- If measRSSI-ReportConfig is configured for the frequency of the source PCell in a measObjectNR of the source PCell, the report has in measResultServCellRSSI the linear average of the RSSI samples that lower layers gave for this frequency up to the completion message; for each other frequency with a measRSSI-ReportConfig, an entry of measResultNeighFreqListRSSI with the same average for that frequency and the optional fields that are available. Without such a configuration, or without samples, they are absent. -/
abbrev ueInfoHoRssi : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let list := "measResultNeighFreqListRSSI"; let average (f : String) := own.number (resumeEntryOf "average of the RSSI samples" f); let serving := own.get "frequency of the source PCell"; let configured := own.all "frequency with measRSSI-ReportConfig"
  ueInfoCounts m "measResultServCellRSSI" (serving.bind fun f => if configured.contains f then average f else none) && m.all list == configured.filter (fun f => some f != serving && (average f).isSome) &&
  (m.all list).all fun f => ueInfoCounts m (resumeEntryOf "measResult-RSSI" f) (average f) && ueInfoSame m own (["ssbFrequency", "ssbSubcarrierSpacing", "refFreqCSI-RS"].map fun p => resumeEntryOf p f)) = true
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("frequency of the source PCell", "1"), ("frequency with measRSSI-ReportConfig", "1"), ("frequency with measRSSI-ReportConfig", "2"), ("ssbFrequency of 2", "640000")] [("average of the RSSI samples of 1", 30), ("average of the RSSI samples of 2", 20)] []
    [("measResultNeighFreqListRSSI", "2"), ("ssbFrequency of 2", "640000")] [("measResultServCellRSSI", 30), ("measResult-RSSI of 2", 20)]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("frequency of the source PCell", "1")] [("average of the RSSI samples of 1", 30)] [] [] [("measResultServCellRSSI", 30)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoRssi.watch : Watch ueInfoHoRssi where read := rrcDeeds ueInfoHoDeeds

/-- Fact: the UE supports the successful handover report for MCG LTM cell switch. -/
def ueInfoLtmReport := reconfLtmSuccessHo
/-- A UE that supports the successful handover report for MCG LTM cell switch, and that had the ltm-Config of the MCG when it was connected to the source PCell, reports its last L1-RSRP measurements on SS/PBCH blocks made as LTM-CSI-ReportConfig says, those that are available up to RRCReconfigurationComplete: in resultsSSB-Indexes of sourceCellMeasL1, of the source PCell; in that of targetCellMeasL1, of the target PCell of a reconfiguration with sync; in neighCellsMeasL1ListNR, of the other MCG LTM candidate cells, in decreasing order of the highest L1-RSRP of each cell. What is not available is absent, and so are the three fields for another UE. -/
abbrev ueInfoHoL1 : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let ltm := x.is ueInfoLtmReport && own.has "MCG ltm-Config when connected to the source PCell"; let l1 := "L1-RSRP beam by beam"
  let others := (own.all "MCG LTM candidate cell").filter fun c => !(ueInfoLeftAndReached false).contains c && own.has (resumeEntryOf l1 c)
  [("sourceCellMeasL1", "source PCell", true), ("targetCellMeasL1", "target PCell", ueInfoWas own ueInfoSync)].all (fun (f, c, due) => ueInfoIs m (resumeEntryOf "resultsSSB-Indexes" f) (if ltm && due then own.get (resumeEntryOf l1 c) else none)) &&
  if ltm then measTop others.length (others.map fun c => (c, (own.number (resumeEntryOf "highest L1-RSRP" c)).getD 0)) (m.all "neighCellsMeasL1ListNR") && others.all fun c => ueInfoIs m (resumeEntryOf "resultsSSB-Indexes" c) (own.get (resumeEntryOf l1 c)) else !m.has "neighCellsMeasL1ListNR") = true
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("procedure", ueInfoLtmSwitch), ("MCG ltm-Config when connected to the source PCell", "true"), ("L1-RSRP beam by beam of source PCell", "3: 50"), ("MCG LTM candidate cell", "a"), ("MCG LTM candidate cell", "b"), ("L1-RSRP beam by beam of a", "1: 40"), ("L1-RSRP beam by beam of b", "1: 45")] [("highest L1-RSRP of a", 40), ("highest L1-RSRP of b", 45)] [ueInfoLtmReport]
    [("resultsSSB-Indexes of sourceCellMeasL1", "3: 50"), ("neighCellsMeasL1ListNR", "b"), ("neighCellsMeasL1ListNR", "a"), ("resultsSSB-Indexes of a", "1: 40"), ("resultsSSB-Indexes of b", "1: 45")]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("L1-RSRP beam by beam of source PCell", "3: 50")] [] [ueInfoLtmReport] [("resultsSSB-Indexes of sourceCellMeasL1", "3: 50")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoL1.watch : Watch ueInfoHoL1 where read := rrcDeeds ueInfoHoDeeds

/-- For a UE that supports the successful handover report for MCG LTM cell switch, the report on such a switch has rach-Less if the last one executed was a RACH-less LTM cell switch; the field is absent in every other report. -/
abbrev ueInfoHoRachLess : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := ueInfoFlag (generalContent x) "rach-Less" (x.is ueInfoLtmReport && ueInfoWas (ueInfoOwn x) ueInfoSync && ueInfoWas (ueInfoOwn x) ueInfoLtmSwitch && (ueInfoOwn x).has "RACH-less LTM cell switch")
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("procedure", ueInfoLtmSwitch), ("RACH-less LTM cell switch", "true")] [] [ueInfoLtmReport] [("rach-Less", "true")]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("procedure", ueInfoLtmSwitch)] [] [ueInfoLtmReport] [("rach-Less", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoRachLess.watch : Watch ueInfoHoRachLess where read := rrcDeeds ueInfoHoDeeds

/-- In an entry of cho-WithCandidateSCGInfoList, fulfilledConfigWhenChoOnly is there if, after this configuration of a CHO with candidate SCGs, the UE received a conditional handover configuration for the same candidate PCell: cho if condExecutionCond was fulfilled when it received the last one, cpac if condExecutionCondPSCell was, neither if none was. It is absent otherwise. -/
abbrev ueInfoHoChoOnly : Rule ueInfoHoDeed where
  sources := [⟨"38.331", "5.7.10.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoHoStored x
  demands x := ((generalContent x).all failScgChoList).all fun e => let then_ := (ueInfoOwn x).all (resumeEntryOf "condition fulfilled at the later CHO configuration for the PCell" e); let f := resumeEntryOf "fulfilledConfigWhenChoOnly" e
    if (ueInfoOwn x).has (resumeEntryOf "later CHO configuration for the PCell" e) then (if then_.isEmpty then (generalContent x).says f "neither" else then_.any fun w => (generalContent x).get f == ueInfoConfigs.lookup w) else !(generalContent x).has f
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("condReconfigId with both conditions", "1"), ("later CHO configuration for the PCell of 1", "true")] [] [] [(failScgChoList, "1"), ("fulfilledConfigWhenChoOnly of 1", "neither")]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("condReconfigId with both conditions", "1"), ("later CHO configuration for the PCell of 1", "true"), ("condition fulfilled at the later CHO configuration for the PCell of 1", ueInfoCpac)] [] [] [(failScgChoList, "1"), ("fulfilledConfigWhenChoOnly of 1", "cho")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoChoOnly.watch : Watch ueInfoHoChoOnly where read := rrcDeeds ueInfoHoDeeds

end FiveG.NrRrc
