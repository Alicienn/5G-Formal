import FiveG.NrRrc.FailWords
import FiveG.NrRrc.UeInfoAccess

/-! What the report of a successful handover (38.331 5.7.10.6) and that of a successful PSCell change or addition (5.7.10.7) have in common, with the field descriptions of UEInformationResponse on both. What is proper to one is in `UeInfoHandover` and `UeInfoPsCell`.

* **The change of cell** is what the UE holds on the matter `ueInfoChange`. Its field `procedure` says what it was, one or more of the words below.
* **Measurements** are those collected up to the moment when the UE sends RRCReconfigurationComplete, or the E-UTRA RRCConnectionReconfigurationComplete for a handover to E-UTRA; for the PSCell, up to the moment when the random access procedure for the SCG succeeds. RSRP, RSRQ and SINR are numbers that grow with the quality, counted from a low level so that they are not negative.
* **Cells** have names: `source PCell`, `target PCell`, `PCell`, `source PSCell`, `target PSCell`, and any name for a neighbour. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-! ## The determination of a report -/

/-- Causes: the UE goes through 5.7.10.6, or 5.7.10.7. -/
def ueInfoHoEnds := meetsInRrc "determination of the successful handover report"
def ueInfoPsEnds := meetsInRrc "determination of the successful PSCell change or addition report"
def ueInfoChange := "successful change of cell"
/-- Deeds: the UE stores this report in its variable. -/
def ueInfoStoresHo (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := { storing "VarSuccessHO-Report" with about := pack ({ fields := fields, numbers := numbers } : RrcMessage) }
def ueInfoStoresPs (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := { storing "VarSuccessPSCell-Report" with about := pack ({ fields := fields, numbers := numbers } : RrcMessage) }
def ueInfoHoDeeds : List Act := [storing "VarSuccessHO-Report"]
def ueInfoPsDeeds : List Act := [storing "VarSuccessPSCell-Report"]
def ueInfoSuccessDeeds : List Act := ueInfoHoDeeds ++ ueInfoPsDeeds
def ueInfoOwn {l : List Act} (x : RrcDeed l) : RrcMessage := ueInfoHeld x ueInfoChange
def ueInfoForPs {l : List Act} (x : RrcDeed l) : Bool := x.after ueInfoPsEnds
def ueInfoStored {l : List Act} (x : RrcDeed l) : Bool := (x.after ueInfoHoEnds || x.after ueInfoPsEnds) && x.done

/-! The words of `procedure`. -/

def ueInfoSync := "reconfiguration with sync"
def ueInfoToLte := "mobility from NR to E-UTRA"
def ueInfoChoScg := "CHO with candidate SCG"
def ueInfoDaps := "DAPS handover"
def ueInfoLtmSwitch := "MCG LTM cell switch"
def ueInfoBySn := "initiated by the SN"
def ueInfoWas (own : RrcMessage) (what : String) : Bool := own.says "procedure" what

/-! ## The thresholds -/

/-- The timer had run for a larger part of its value than this percentage, if the percentage is configured. -/
def ueInfoOver (own : RrcMessage) (timer percentage : String) : Bool :=
  match own.number (resumeEntryOf "elapsed time" timer), own.number (resumeEntryOf "value" timer), own.number percentage with
  | some t, some v, some p => decide (p * v < 100 * t)
  | _, _, _ => false
/-- The node that gave the thresholds of T310 and T312 for the SCG: the source PSCell for a change that the SN initiated, the PCell for another. -/
def ueInfoGiver (own : RrcMessage) : String := if ueInfoWas own ueInfoBySn then "the source PSCell" else "the PCell"
/-- T304, T310, or T312 when it ran for the target cell as the change started, went beyond its threshold, for the report on a handover or on a PSCell. -/
def ueInfoLate (ps : Bool) (own : RrcMessage) (timer : String) : Bool :=
  let threshold := "thresholdPercentage" ++ timer ++ if ps then "-SCG" else ""
  (timer != "T304" || ps || ueInfoWas own ueInfoSync) && (timer != "T312" || own.has "T312 of the measId of the target cell ran as the change started") &&
  ueInfoOver own timer (if timer == "T304" then threshold else resumeEntryOf threshold (if ps then ueInfoGiver own else "the source PCell"))
/-- A DAPS handover during which, while T304 ran, a radio link failure occurred at the source PCell. -/
def ueInfoDapsFailed (own : RrcMessage) : Bool := ueInfoWas own ueInfoSync && ueInfoWas own ueInfoDaps && own.has "radio link failure at the source PCell while T304 ran"
def ueInfoDapsLate (own : RrcMessage) : Bool := ueInfoDapsFailed own && own.has "sourceDAPS-FailureReporting of the source PCell"
def ueInfoTimers : List (String × String) := [("T304", "t304-cause"), ("T310", "t310-cause"), ("T312", "t312-cause")]
def ueInfoTriggered (ps : Bool) (own : RrcMessage) : Bool := ueInfoTimers.any (fun (t, _) => ueInfoLate ps own t) || (!ps && ueInfoDapsLate own)

/-- To write a situation shortly: of this change of cell, for which T310 went beyond the threshold of the source PCell, or of the PCell, this report. -/
def ueInfoHoOf {l : List Act} (own : List (String × String)) (ownNumbers : List (String × Nat)) (known : List Act) (fields : List (String × String)) (numbers : List (String × Nat) := []) : RrcDeed l :=
  upon ueInfoHoEnds (ueInfoStoresHo ([("plmn-IdentityList", "208 01"), ("shr-Cause", present), ("t310-cause of shr-Cause", "true")] ++ fields) numbers)
    (ueInfoHolds ueInfoChange ((ueInfoEquivalents, "208 01") :: own) ([("elapsed time of T310", 90), ("value of T310", 100), ("thresholdPercentageT310 of the source PCell", 80)] ++ ownNumbers) :: known)
def ueInfoPsOf {l : List Act} (own : List (String × String)) (ownNumbers : List (String × Nat)) (known : List Act) (fields : List (String × String)) (numbers : List (String × Nat) := []) : RrcDeed l :=
  upon ueInfoPsEnds (ueInfoStoresPs ([("plmn-IdentityList", "208 01"), ("spr-Cause", present), ("t310-cause of spr-Cause", "true")] ++ fields) numbers)
    (ueInfoHolds ueInfoChange ((ueInfoEquivalents, "208 01") :: own) ([("elapsed time of T310", 90), ("value of T310", 100), ("thresholdPercentageT310-SCG of the PCell", 80)] ++ ownNumbers) :: known)

/-! ## Demands that both reports share -/

def ueInfoClearing : List Act := [discarding "content of VarSuccessHO-Report", discarding "content of VarSuccessPSCell-Report"]
/-- When the UE stores a report on a successful handover in VarSuccessHO-Report, or one on a successful PSCell change or addition in VarSuccessPSCell-Report, it clears what the variable held, if anything; without a report to store it does not clear it. -/
abbrev ueInfoClearsFirst : Rule (RrcDeed ueInfoClearing) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after ueInfoHoEnds ∧ x.deed = discarding "content of VarSuccessHO-Report" ∧ x.is (hasInfoIn "VarSuccessHO-Report")) ∨ (x.after ueInfoPsEnds ∧ x.deed = discarding "content of VarSuccessPSCell-Report" ∧ x.is (hasInfoIn "VarSuccessPSCell-Report"))
  demands x := x.done = ueInfoTriggered (ueInfoForPs x) (ueInfoOwn x)
  respected := upon ueInfoHoEnds (discarding "content of VarSuccessHO-Report") [hasInfoIn "VarSuccessHO-Report", ueInfoHolds ueInfoChange [("procedure", ueInfoSync)] [("elapsed time of T304", 90), ("value of T304", 100), ("thresholdPercentageT304", 80)]]
  broken := upon ueInfoPsEnds (discarding "content of VarSuccessPSCell-Report") [hasInfoIn "VarSuccessPSCell-Report", ueInfoHolds ueInfoChange [] [("elapsed time of T304", 70), ("value of T304", 100), ("thresholdPercentageT304-SCG", 80)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoClearsFirst.watch : Watch ueInfoClearsFirst where read := rrcDeeds ueInfoClearing

/-- Both reports have the networks for which they are: outside SNPN access mode, in plmn-IdentityList the equivalent PLMNs that the UE stores, the RPLMN among them; in this mode, in snpn-IdentityList the equivalent SNPNs that it stores, the registered one among them, if it has them. The other list is absent. -/
abbrev ueInfoSuccessNetworks : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := (let m := generalContent x; let all := (ueInfoOwn x).all ueInfoEquivalents; let here := ueInfoListName x
  m.all here == all && !m.has (if here == "snpn-IdentityList" then "plmn-IdentityList" else "snpn-IdentityList")) = true
  respected := ueInfoHoOf [("procedure", ueInfoSync)] [] [] []
  broken := ueInfoPsOf [] [] [establishmentSnpnMode] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessNetworks.watch : Watch ueInfoSuccessNetworks where read := rrcDeeds ueInfoSuccessDeeds

/-- The report says why it was made, in shr-Cause for a handover and in spr-Cause for a PSCell, each cause true if it holds and absent if not: t304-cause, t310-cause and t312-cause when the timer had gone beyond its threshold in percent of its value, as for the decision to store the report; for a handover also sourceDAPS-Failure, when sourceDAPS-FailureReporting of the source PCell is true and a radio link failure occurred at the source PCell during a DAPS handover while T304 ran.
    With t304-cause, the report has ra-InformationCommon on the random access procedure in the target PCell or PSCell, as 5.7.10.5 says; for a handover, only if it was made with random access. Without t304-cause it does not have it. -/
abbrev ueInfoSuccessCauses : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let ps := ueInfoForPs x; let outer := if ps then "spr-Cause" else "shr-Cause"
  ueInfoTimers.all (fun (t, c) => ueInfoFlag m (resumeEntryOf c outer) (ueInfoLate ps own t)) && ueInfoFlag m (resumeEntryOf "sourceDAPS-Failure" outer) (!ps && ueInfoDapsLate own) &&
  ueInfoFlag m "ra-InformationCommon" (ueInfoLate ps own "T304" && (ps || own.has "random access in the target PCell"))) = true
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("random access in the target PCell", "true")] [("elapsed time of T304", 90), ("value of T304", 100), ("thresholdPercentageT304", 80)] [] [("t304-cause of shr-Cause", "true"), ("ra-InformationCommon", present)]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("procedure", ueInfoDaps), ("radio link failure at the source PCell while T304 ran", "true")] [] [] [("sourceDAPS-Failure of shr-Cause", "true"), ("rlf-InSourceDAPS of sourceCellInfo", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessCauses.watch : Watch ueInfoSuccessCauses where read := rrcDeeds ueInfoSuccessDeeds

/-- The quantities of a cell, by kind of reference signal. -/
def ueInfoSsbQuantities : List String := ["SSB RSRP", "SSB RSRQ", "SSB SINR"]
/-- The fields with the measurements of the cells left and reached, each with its cell, and whether it is in this report on this change. After a mobility to E-UTRA, the UE fills targetCellInfo as it likes, so that it is not in the list. -/
def ueInfoOwnCells (ps : Bool) (own : RrcMessage) : List (String × String × Bool) :=
  (if !ps && !ueInfoWas own ueInfoSync then [] else [("targetCellMeas of targetCellInfo", "target PCell", !ps)]) ++ [("sourceCellMeas of sourceCellInfo", "source PCell", !ps),
   ("sourcePSCellMeas of sourcePSCellInfo", "source PSCell", ps || ueInfoWas own ueInfoChoScg), ("targetPSCellMeas of targetPSCellInfo", "target PSCell", ps)]
/-- The report has the last measurements of the cells of the change, collected up to its completion, in cellResults the cell level RSRP, RSRQ and SINR on SS/PBCH blocks and on CSI-RS, those that are available, and in rsIndexResults every quantity available beam by beam. For a handover: of the source PCell in sourceCellMeas; of the target PCell in targetCellMeas, for a reconfiguration with sync, the content of targetCellInfo being left to the UE after a mobility to E-UTRA; of the source PSCell in sourcePSCellMeas, for a CHO with candidate SCGs. For a PSCell: of the source PSCell, if there was one, in sourcePSCellMeas, and of the target PSCell in targetPSCellMeas. What is not available is absent. -/
abbrev ueInfoSuccessMeasures : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := (ueInfoOwnCells (ueInfoForPs x) (ueInfoOwn x)).all fun (field, cell, due) => ("rsIndexResults" :: ueInfoSsbQuantities ++ failCsi).all fun q =>
    if due then assistSame (generalContent x) (ueInfoOwn x) (resumeEntryOf q field) (resumeEntryOf q cell) else !(generalContent x).has (resumeEntryOf q field)
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("rsIndexResults of source PCell", "beam 3: 50")] [("SSB RSRP of source PCell", 50), ("SSB RSRP of target PCell", 70)] []
    [("rsIndexResults of sourceCellMeas of sourceCellInfo", "beam 3: 50")] [("SSB RSRP of sourceCellMeas of sourceCellInfo", 50), ("SSB RSRP of targetCellMeas of targetCellInfo", 70)]
  broken := ueInfoPsOf [] [("SSB RSRP of target PSCell", 70), ("SSB SINR of target PSCell", 20)] [] [] [("SSB RSRP of targetPSCellMeas of targetPSCellInfo", 70)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessMeasures.watch : Watch ueInfoSuccessMeasures where read := rrcDeeds ueInfoSuccessDeeds

/-! ### Neighbour cells -/

/-- The first of these quantities that some of the cells have, with its value for each cell that has one of the quantities. -/
def ueInfoRankBy (own : RrcMessage) (cells quantities : List String) : List (String × Nat) :=
  let value (q c : String) := own.number (resumeEntryOf q c); let here := cells.filter fun c => quantities.any fun q => (value q c).isSome
  let q := (quantities.find? fun q => here.any fun c => (value q c).isSome).getD ""; here.map fun c => (c, (value q c).getD 0)
/-- The measured cells of a frequency but the cells left and reached. -/
def ueInfoOthers (own : RrcMessage) (frequency : String) (apart : List String) : List String := (own.all (resumeEntryOf "cell" frequency)).filter fun c => !apart.contains c
/-- The most cells of a list of this report: maxCellReport of 6.4.
Differs: FiveG.NrRrc.infoMaxCells, which is another constant of 6.4 with the same value. -/
def ueInfoMostCells := 8
/-- The cells told for a frequency: first those with measurements on SS/PBCH blocks, the best first, then those with measurements on CSI-RS only, the best first. -/
def ueInfoNrOrder (own : RrcMessage) (cells told : List String) : Bool :=
  let ssb := ueInfoRankBy own cells ueInfoSsbQuantities; let csi := (ueInfoRankBy own cells failCsi).filter fun c => !ssb.any (·.1 == c.1); let first := told.takeWhile fun c => ssb.any (·.1 == c)
  measTop ueInfoMostCells ssb first && measTop (ueInfoMostCells - first.length) csi (told.drop first.length)
/-- The frequencies to report: those of each measObjectNR that the source PCell configured, for a handover; for a PSCell, that the source PSCell configured if the SN initiated the change, and that the PCell configured otherwise. -/
def ueInfoObjects (ps : Bool) (own : RrcMessage) : List String := own.all (resumeEntryOf "measObjectNR" (if ps then ueInfoGiver own else "the source PCell"))
def ueInfoLeftAndReached (ps : Bool) : List String := if ps then ["source PSCell", "target PSCell"] else ["source PCell", "target PCell"]
/-- In measResultListNR of measResultNeighCells, the report has an entry for each frequency with available measurements of other cells than the ones left and reached, the source and target PCell for a handover, the source and target PSCell for a PSCell. The frequencies are those of the measObjectNR that the source PCell configured, for a handover; for a PSCell, of those that the source PSCell configured if sn-InitiatedPSCellChange is configured for the change, and the PCell if not.
    The entry has the best measured cells, 8 at most. First come the cells with measurements on SS/PBCH blocks, in decreasing order of RSRP if it is available, otherwise of RSRQ if it is, otherwise of SINR; then those with measurements on CSI-RS only, in decreasing order of the first of the same quantities on CSI-RS that is available. Each cell has all its available quantities, on SS/PBCH blocks and on CSI-RS. -/
abbrev ueInfoSuccessNeighbours : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let ps := ueInfoForPs x; let measured (f : String) := (ueInfoOthers own f (ueInfoLeftAndReached ps)).filter fun c => (ueInfoSsbQuantities ++ failCsi).any fun q => own.has (resumeEntryOf q c)
  m.all "measResultListNR of measResultNeighCells" == (ueInfoObjects ps own).filter (fun f => !(measured f).isEmpty) && (m.all "measResultListNR of measResultNeighCells").all fun f =>
    ueInfoNrOrder own (measured f) (m.all (resumeEntryOf "measResultList" f)) && (m.all (resumeEntryOf "measResultList" f)).all fun c => ueInfoSame m own ((ueInfoSsbQuantities ++ failCsi).map fun q => resumeEntryOf q c)) = true
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("measObjectNR of the source PCell", "632000"), ("cell of 632000", "source PCell"), ("cell of 632000", "a"), ("cell of 632000", "b"), ("cell of 632000", "c")] [("SSB RSRP of a", 40), ("SSB RSRP of b", 50), ("CSI-RS RSRP of b", 51), ("CSI-RS RSRP of c", 60)] []
    [("measResultListNR of measResultNeighCells", "632000"), ("measResultList of 632000", "b"), ("measResultList of 632000", "a"), ("measResultList of 632000", "c")] [("SSB RSRP of a", 40), ("SSB RSRP of b", 50), ("CSI-RS RSRP of b", 51), ("CSI-RS RSRP of c", 60)]
  broken := ueInfoPsOf [("measObjectNR of the PCell", "632000"), ("cell of 632000", "a"), ("cell of 632000", "b")] [("SSB RSRQ of a", 40), ("SSB RSRQ of b", 50)] []
    [("measResultListNR of measResultNeighCells", "632000"), ("measResultList of 632000", "a"), ("measResultList of 632000", "b")] [("SSB RSRQ of a", 40), ("SSB RSRQ of b", 50)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessNeighbours.watch : Watch ueInfoSuccessNeighbours where read := rrcDeeds ueInfoSuccessDeeds

/-- The events of condExecutionCond with which a node configured the cell as candidate, in condRRCReconfig, when the change was applied. -/
def ueInfoCandidateBy (own : RrcMessage) (node cell : String) : List String := own.all (resumeEntryOf ("condEvent of " ++ node) cell)
def ueInfoWasCandidate (ps : Bool) (own : RrcMessage) (cell : String) : Bool :=
  if ps then (ueInfoCandidateBy own "the source PCell" cell).contains "condEventA4" || !(ueInfoCandidateBy own "the source PSCell" cell).isEmpty else (ueInfoCandidateBy own "the source PCell" cell).any ["condEventA3", "condEventA5"].contains
/-- Each NR neighbour cell of measResultNeighCells has choCandidate, true, if it was a candidate target cell in a condRRCReconfig when the change was applied: for a handover, one that the source PCell configured with a condExecutionCond for condEventA3 or condEventA5; for a PSCell, one that the source PCell configured with a condExecutionCond for condEventA4, or that the source PSCell configured. For another cell the field is absent. -/
abbrev ueInfoSuccessCandidates : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := ((generalContent x).all "measResultListNR of measResultNeighCells").all fun f => ((generalContent x).all (resumeEntryOf "measResultList" f)).all fun c => ueInfoFlag (generalContent x) (resumeEntryOf "choCandidate" c) (ueInfoWasCandidate (ueInfoForPs x) (ueInfoOwn x) c)
  respected := ueInfoPsOf [("measObjectNR of the PCell", "632000"), ("cell of 632000", "a"), ("condEvent of the source PCell of a", "condEventA4")] [("SSB RSRP of a", 40)] [] [("measResultListNR of measResultNeighCells", "632000"), ("measResultList of 632000", "a"), ("choCandidate of a", "true")] [("SSB RSRP of a", 40)]
  broken := ueInfoHoOf [("procedure", ueInfoSync), ("measObjectNR of the source PCell", "632000"), ("cell of 632000", "a"), ("condEvent of the source PCell of a", "condEventA3")] [("SSB RSRP of a", 40)] [] [("measResultListNR of measResultNeighCells", "632000"), ("measResultList of 632000", "a")] [("SSB RSRP of a", 40)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessCandidates.watch : Watch ueInfoSuccessCandidates where read := rrcDeeds ueInfoSuccessDeeds

/-! ### CHO with candidate SCGs, time, location -/

def ueInfoCho := "condExecutionCond"
def ueInfoCpac := "condExecutionCondPSCell"
/-- cho stands for the condition of the handover, cpac for that of the PSCell. -/
def ueInfoConfigs : List (String × String) := [(ueInfoCho, "cho"), (ueInfoCpac, "cpac")]
/-- Both reports have in cho-WithCandidateSCGInfoList one entry for each entry of condReconfigList in the MCG VarConditionalReconfig that has both condExecutionCond and condExecutionCondPSCell, and no other. In the entry:
    firstFulfilledConfig, cho if condExecutionCond was fulfilled first and cpac if condExecutionCondPSCell was; timeBetweenFulfillment, the time between the last triggering events of the two conditions, if all events of both are fulfilled, and absent if not;
    pCellId and psCellId, the candidate PCell and PSCell stored in its condRRCReconfig, each by its global cell identity with the tracking area code, if available, and otherwise by its physical cell identity and carrier frequency. -/
abbrev ueInfoSuccessPairs : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := (let own := ueInfoOwn x; let m := generalContent x; let entries := own.all "condReconfigId with both conditions"
  m.all failScgChoList == entries && entries.all fun e => ueInfoIs m (resumeEntryOf "firstFulfilledConfig" e) ((own.get (resumeEntryOf "condition fulfilled first" e)).bind fun w => ueInfoConfigs.lookup w) &&
    ueInfoCounts m (resumeEntryOf "timeBetweenFulfillment" e) (if own.has (resumeEntryOf "all events fulfilled" e) then own.number (resumeEntryOf "time between the last events of the two conditions" e) else none) &&
    [("pCellId", "the candidate PCell of "), ("psCellId", "the candidate PSCell of ")].all fun (f, c) => ueInfoIs m (resumeEntryOf f e) (ueInfoCell own (c ++ e))) = true
  respected := ueInfoPsOf [("condReconfigId with both conditions", "1"), ("condition fulfilled first of 1", ueInfoCpac), ("all events fulfilled of 1", "true"), (ueInfoGlobal "the candidate PCell of 1", "a"), (ueInfoLocal "the candidate PSCell of 1", "b")] [("time between the last events of the two conditions of 1", 40)] []
    [(failScgChoList, "1"), ("firstFulfilledConfig of 1", "cpac"), ("pCellId of 1", "a"), ("psCellId of 1", "b")] [("timeBetweenFulfillment of 1", 40)]
  broken := ueInfoPsOf [("condReconfigId with both conditions", "1"), ("condition fulfilled first of 1", ueInfoCho)] [("time between the last events of the two conditions of 1", 40)] [] [(failScgChoList, "1"), ("firstFulfilledConfig of 1", "cho")] [("timeBetweenFulfillment of 1", 40)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessPairs.watch : Watch ueInfoSuccessPairs where read := rrcDeeds ueInfoSuccessDeeds

/-- If the RRCReconfiguration applied for the change was in a stored condRRCReconfig, the report says how long before its execution began the UE had received the last applied conditionalReconfiguration with the condRRCReconfig of the target cell: in timeSinceCHO-Reconfig for a handover, a reconfiguration with sync; in timeSinceCPAC-Reconfig for a PSCell. The value is in units of 100 ms, 1023 if the time is longer. Otherwise the field is absent. -/
abbrev ueInfoSuccessSince : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := (let own := ueInfoOwn x; let ps := ueInfoForPs x; let time := own.number "time from conditionalReconfiguration to its execution, in units of 100 ms"; let due := own.has "applied from condRRCReconfig" && (ps || ueInfoWas own ueInfoSync)
  (!due || time.isSome) && ueInfoCounts (generalContent x) (if ps then "timeSinceCPAC-Reconfig" else "timeSinceCHO-Reconfig") (if due then ueInfoCapped 1023 time else none)) = true
  respected := ueInfoHoOf [("procedure", ueInfoSync), ("applied from condRRCReconfig", "true")] [("time from conditionalReconfiguration to its execution, in units of 100 ms", 2000)] [] [] [("timeSinceCHO-Reconfig", 1023)]
  broken := ueInfoPsOf [("applied from condRRCReconfig", "true")] [("time from conditionalReconfiguration to its execution, in units of 100 ms", 30)] [] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessSince.watch : Watch ueInfoSuccessSince where read := rrcDeeds ueInfoSuccessDeeds

/-- Both reports have in locationInfo the location information that is available, as 5.3.3.7 sets it, and do not have the field without any. For a PSCell it is what the otherConfig associated with the source PSCell allows, if sn-InitiatedPSCellChange is configured for the change, and what that associated with the PCell allows if not. -/
abbrev ueInfoSuccessLocation : Rule (RrcDeed ueInfoSuccessDeeds) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoStored x
  demands x := ueInfoIs (generalContent x) "locationInfo" ((ueInfoOwn x).get (if ueInfoForPs x then resumeEntryOf "location" ("the otherConfig of " ++ ueInfoGiver (ueInfoOwn x)) else "location"))
  respected := ueInfoPsOf [("location of the otherConfig of the PCell", "here")] [] [] [("locationInfo", "here")]
  broken := ueInfoPsOf [("location of the otherConfig of the source PSCell", "here")] [] [] [("locationInfo", "here")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessLocation.watch : Watch ueInfoSuccessLocation where read := rrcDeeds ueInfoSuccessDeeds

/-- What the UE releases at the end, each with the fact that it has it and the determination that ends. -/
def ueInfoReleases : List (Act × Act × Act) :=
  [(reconfDropsHoConfig, reconfHoConfig, ueInfoHoEnds), (reconfDropsT304Threshold, reconfT304Threshold, ueInfoHoEnds), (reconfDropsPsCellConfig "source PSCell", reconfPsCellConfigOf "source PSCell", ueInfoPsEnds),
   ({ releasing "thresholdPercentageT304-SCG" with value := "target PSCell" }, configuredWith "thresholdPercentageT304-SCG" "target PSCell", ueInfoPsEnds)]
/-- At the end, whether it has stored a report or not, the UE releases what it was configured with for it: for a handover, the successHO-Config of the source PCell and the thresholdPercentageT304 of the target PCell, if configured; for a PSCell, the successPSCell-Config of the source PSCell and the thresholdPercentageT304-SCG of the target PSCell, if configured. -/
abbrev ueInfoSuccessReleases : Rule (RrcDeed (ueInfoReleases.map (·.1))) where
  sources := [⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoReleases.any fun (deed, held, cause) => x.deed == deed && x.is held && x.after cause
  demands x := x.done = true
  respected := upon ueInfoHoEnds reconfDropsHoConfig [reconfHoConfig]
  broken := upon ueInfoPsEnds (reconfDropsPsCellConfig "source PSCell") [reconfPsCellConfigOf "source PSCell"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoSuccessReleases.watch : Watch ueInfoSuccessReleases where read := rrcDeeds (ueInfoReleases.map (·.1))

end FiveG.NrRrc
