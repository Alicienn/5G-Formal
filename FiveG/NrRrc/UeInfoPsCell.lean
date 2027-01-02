import FiveG.NrRrc.UeInfoSuccess

/-! The report of a successful PSCell change or addition (38.331 5.7.10.7): when it is made, and the content that is proper to it, with the field descriptions of SuccessPSCell-Report in UEInformationResponse. What it shares with the report on a handover is in `UeInfoSuccess`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-- A storing of the report on a successful PSCell change or addition, done or not, with its situation.
From: none, it is a name for what the rules of these files judge -/
abbrev ueInfoPsDeed := RrcDeed ueInfoPsDeeds
def ueInfoPsStored {l : List Act} (x : RrcDeed l) : Bool := x.after ueInfoPsEnds && x.done

/-- On the completion of a PSCell change or addition the UE stores a report in VarSuccessPSCell-Report in these cases, and in no other: the time elapsed of T304, in percent of its value in the RRCReconfiguration applied for the SCG, is greater than thresholdPercentageT304-SCG, if this is in the successPSCell-Config received before; the time elapsed of T310, in percent of the value configured while the UE was connected to the source PSCell, is greater than thresholdPercentageT310-SCG; or T312 for the measurement identity of the target PSCell, in a measConfig associated with the SCG, ran as the execution started and its time elapsed, in percent of its value configured then, is greater than thresholdPercentageT312-SCG.
    These last two thresholds are those of the successPSCell-Config of the source PSCell if sn-InitiatedPSCellChange is configured for the change, and those of the PCell if not. -/
abbrev ueInfoPsTriggers : Rule ueInfoPsDeed where
  sources := [⟨"38.331", "5.7.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after ueInfoPsEnds
  demands x := x.done = ueInfoTriggered true (ueInfoOwn x)
  respected := ueInfoPsOf [] [] [] []
  broken := ueInfoPsOf [("procedure", ueInfoBySn)] [] [] [("sn-InitiatedPSCellChange", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoPsTriggers.watch : Watch ueInfoPsTriggers where read := rrcDeeds ueInfoPsDeeds

/-- The report has the cells of the change. After a CHO with candidate SCGs: pCellId, the global cell identity of the source PCell, with the tracking area code if available; targetPCellID, that of the target PCell if available, and otherwise its physical cell identity and carrier frequency; c-RNTI, the C-RNTI that the target PCell assigned. Otherwise: pCellId, the global cell identity of the PCell, with the tracking area code if available, without targetPCellID and c-RNTI.
    In sourcePSCellInfo, if there was a source PSCell, sourcePSCellId, and in targetPSCellInfo, targetPSCellId: each the global cell identity and the tracking area code if available, and otherwise the physical cell identity and carrier frequency. -/
abbrev ueInfoPsCells : Rule ueInfoPsDeed where
  sources := [⟨"38.331", "5.7.10.7"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoPsStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let cho := ueInfoWas own ueInfoChoScg
  ueInfoIs m "pCellId" (own.get (ueInfoGlobal (if cho then "source PCell" else "PCell"))) && ueInfoIs m "targetPCellID" (if cho then ueInfoCell own "target PCell" else none) && ueInfoIs m "c-RNTI" (if cho then own.get "C-RNTI assigned by the target PCell" else none) &&
  ueInfoIs m "sourcePSCellId of sourcePSCellInfo" (ueInfoCell own "source PSCell") && ueInfoIs m "targetPSCellId of targetPSCellInfo" (ueInfoCell own "target PSCell")) = true
  respected := ueInfoPsOf [("procedure", ueInfoChoScg), (ueInfoGlobal "source PCell", "a"), (ueInfoGlobal "target PCell", "b"), ("C-RNTI assigned by the target PCell", "4601"), (ueInfoLocal "target PSCell", "c")] [] [] [("pCellId", "a"), ("targetPCellID", "b"), ("c-RNTI", "4601"), ("targetPSCellId of targetPSCellInfo", "c")]
  broken := ueInfoPsOf [(ueInfoGlobal "PCell", "a"), (ueInfoGlobal "source PSCell", "b"), (ueInfoGlobal "target PSCell", "c")] [] [] [("pCellId", "a"), ("targetPSCellId of targetPSCellInfo", "c")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoPsCells.watch : Watch ueInfoPsCells where read := rrcDeeds ueInfoPsDeeds

/-- The report has sn-InitiatedPSCellChange if this is configured for the RRCReconfiguration applied for the SCG: the SN initiated the PSCell change that is reported. It does not have it otherwise. -/
abbrev ueInfoPsInitiator : Rule ueInfoPsDeed where
  sources := [⟨"38.331", "5.7.10.7"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoPsStored x
  demands x := ueInfoFlag (generalContent x) "sn-InitiatedPSCellChange" (ueInfoWas (ueInfoOwn x) ueInfoBySn)
  respected := ueInfoPsOf [("procedure", ueInfoBySn)] [("thresholdPercentageT310-SCG of the source PSCell", 60)] [] [("sn-InitiatedPSCellChange", "true")]
  broken := ueInfoPsOf [] [] [] [("sn-InitiatedPSCellChange", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoPsInitiator.watch : Watch ueInfoPsInitiator where read := rrcDeeds ueInfoPsDeeds

end FiveG.NrRrc
