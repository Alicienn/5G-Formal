import FiveG.NrRrc.UeInfoAnswer

/-! What the field descriptions of UEInformationResponse add to the clauses on the report of a failure, RLF-Report, and on the entries of the logged measurements (38.331, UEInformationResponse). The steps that write these variables are in other clauses: 5.3.10.5, 5.5a.3.2 and others.

The UE knows the failure, and the circumstances of a log, as what it holds on the matters `ueInfoFailure` and `ueInfoCircumstances`. The rules compare the fields of the answer with them. A field that another clause decides to set is compared only when it is there. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-! ## RLF-Report -/

def ueInfoFailure := "connection failure"
def ueInfoInRlf (field : String) : String := resumeEntryOf field "rlf-Report"
/-- The answer has the report of a failure in NR that the UE knows. -/
def ueInfoTellsFailure {l : List Act} (x : RrcDeed l) : Bool := ueInfoAnswers x && x.message.has "rlf-ReportReq" && ueInfoRlfNr x && x.sent.has "rlf-Report" && (ueInfoFound x ueInfoFailure).isSome
/-- To write a situation shortly: of this failure, this report, each field in rlf-Report. -/
def ueInfoFailed {l : List Act} (own : List (String × String)) (ownNumbers : List (String × Nat)) (fields : List (String × String)) (numbers : List (String × Nat) := []) : RrcDeed l :=
  ueInfoReply [("rlf-ReportReq", "true")] [asSecurityOn, setupRlfHere, setupRplmnInRlf, ueInfoHolds "VarRLF-Report" [("rlf-Report", "f")] [("time since the last failure", 90)], ueInfoHolds ueInfoFailure own ownNumbers]
    (("rlf-Report", "f") :: fields.map fun (f, v) => (ueInfoInRlf f, v)) ((ueInfoInRlf "timeSinceFailure", 90) :: numbers.map fun (f, n) => (ueInfoInRlf f, n))
def ueInfoHofKind := "handover failure"
/-- A radio link failure was detected in the source PCell while a DAPS handover was performed. -/
def ueInfoSourceFailed (own : RrcMessage) : Bool := own.has "radio link failure in the source PCell during a DAPS handover"

/-- connectionFailureType says whether the connection failed by a radio link failure, rlf, or by a handover failure, hof. rlf-Cause is the cause of the last radio link failure detected. With hof the UE may give rlf-Cause any value, unless a radio link failure was detected in the source PCell while a DAPS handover was performed: it is then the cause of this one. -/
abbrev ueInfoFailureCause : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := (let own := ueInfoHeld x ueInfoFailure; let rlf := own.says "failure" reestRlf
  x.sent.says (ueInfoInRlf "connectionFailureType") (if rlf then "rlf" else "hof") && (!(rlf || ueInfoSourceFailed own) || (x.sent.has (ueInfoInRlf "rlf-Cause") && x.sent.get (ueInfoInRlf "rlf-Cause") == own.get "cause of the last radio link failure"))) = true
  respected := ueInfoFailed [("failure", ueInfoHofKind)] [] [("connectionFailureType", "hof"), ("rlf-Cause", "t310-Expiry")]
  broken := ueInfoFailed [("failure", ueInfoHofKind), ("radio link failure in the source PCell during a DAPS handover", "true"), ("cause of the last radio link failure", "rlc-MaxNumRetx")] [] [("connectionFailureType", "hof"), ("rlf-Cause", "t310-Expiry")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureCause.watch : Watch ueInfoFailureCause where read := rrcDeeds [submission ueInformationResponse]

def ueInfoAccessCauses : List String := ["randomAccessProblem", "beamFailureRecoveryFailure", "lbtFailure"]
/-- The report of a failure has ra-InformationCommon only with connectionFailureType hof, if a random access procedure was triggered for the reconfiguration with sync that failed, or with connectionFailureType rlf and rlf-Cause randomAccessProblem, beamFailureRecoveryFailure or lbtFailure. In these cases it is optional; in the others it is absent. -/
abbrev ueInfoFailureAccess : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x ∧ x.sent.has (ueInfoInRlf "ra-InformationCommon")
  demands x := (x.sent.says (ueInfoInRlf "connectionFailureType") "hof" && (ueInfoHeld x ueInfoFailure).has "random access procedure triggered for the failed reconfiguration with sync") ||
    (x.sent.says (ueInfoInRlf "connectionFailureType") "rlf" && ueInfoAccessCauses.any (x.sent.says (ueInfoInRlf "rlf-Cause")))
  respected := ueInfoFailed [("failure", reestRlf), ("cause of the last radio link failure", "lbtFailure")] [] [("connectionFailureType", "rlf"), ("rlf-Cause", "lbtFailure"), ("ra-InformationCommon", present)]
  broken := ueInfoFailed [("failure", reestRlf), ("cause of the last radio link failure", "t310-Expiry")] [] [("connectionFailureType", "rlf"), ("rlf-Cause", "t310-Expiry"), ("ra-InformationCommon", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureAccess.watch : Watch ueInfoFailureAccess where read := rrcDeeds [submission ueInformationResponse]

/-- The fields that name a cell in one way for NR and in another for E-UTRA, each way with what it is used for, and the cell that it names. -/
def ueInfoTwoRats : List (String × String × List (String × String)) :=
  [("failedPCellId", "the PCell that failed", [("nrFailedPCellId", "radio link failure in NR"), ("nrFailedPCellId", "reconfiguration with sync within NR"), ("eutraFailedPCellId", "handover from NR to E-UTRA")]),
   ("previousPCellId", "the source PCell of the last handover", [("nrPreviousCell", "handover within NR"), ("nrPreviousCell", "handover from NR to E-UTRA"), ("eutraPreviousCell", "handover from E-UTRA to NR")]),
   ("reconnectCellId", "the cell of the return to RRC_CONNECTED", [("nrReconnectCellId", "NR cell"), ("eutraReconnectCellId", "E-UTRA cell")])]
/-- Three cells of the report are named in one of two ways, and the other one is then absent.
    failedPCellId is the PCell where the radio link failure was detected, or the target PCell of the handover that failed: nrFailedPCellId for a radio link failure and for a reconfiguration with sync within NR, eutraFailedPCellId for a handover from NR to E-UTRA; its carrier frequency, if it has one, is the one of the frequency band in use when the failure occurred.
    previousPCellId is the source PCell of the last handover: nrPreviousCell for a handover within NR or from NR to E-UTRA, eutraPreviousCell for one from E-UTRA to NR.
    reconnectCellId is the cell where the UE came back to RRC_CONNECTED after the failure and a failed re-establishment, or the suitable cell where it connected again after a failed MobilityFromNRCommand for voice fallback without re-establishment: nrReconnectCellId for an NR cell, eutraReconnectCellId for an E-UTRA one. -/
abbrev ueInfoFailureCells : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := ueInfoTwoRats.all fun (field, cell, ways) => ways.all fun (way, _) => !x.sent.has (ueInfoInRlf way) || (x.sent.get (ueInfoInRlf way) == ueInfoCell (ueInfoHeld x ueInfoFailure) cell && ways.any fun (w, use) => w == way && (ueInfoHeld x ueInfoFailure).says (field ++ " is for") use)
  respected := ueInfoFailed [("failure", ueInfoHofKind), ("failedPCellId is for", "handover from NR to E-UTRA"), ("previousPCellId is for", "handover from NR to E-UTRA"), (ueInfoGlobal "the PCell that failed", "b"), (ueInfoGlobal "the source PCell of the last handover", "a")] []
    [("connectionFailureType", "hof"), ("eutraFailedPCellId", "b"), ("nrPreviousCell", "a")]
  broken := ueInfoFailed [("failure", reestRlf), ("previousPCellId is for", "handover from E-UTRA to NR"), (ueInfoGlobal "the source PCell of the last handover", "a")] [] [("connectionFailureType", "rlf"), ("nrPreviousCell", "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureCells.watch : Watch ueInfoFailureCells where read := rrcDeeds [submission ueInformationResponse]

/-- The kinds of the last handover, and the value of lastHO-Type for each. -/
def ueInfoLastKinds : List (String × String) := [("conditional reconfiguration", "cho"), ("DAPS handover", "daps"), ("MCG LTM cell switch", "ltm"), ("reconfiguration with condExecutionCond and condExecutionCondPSCell", "choWithCandidateSCG")]
/-- lastHO-Type, if it is there, says what the last handover or MCG LTM cell switch executed before the failure was: cho if the execution of a conditional reconfiguration started it, daps for a DAPS handover, ltm if the last RRCReconfiguration executed with reconfigurationWithSync was an MCG LTM cell switch, choWithCandidateSCG if the one executed went with both condExecutionCond and condExecutionCondPSCell. -/
abbrev ueInfoFailureLastType : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x ∧ x.sent.has (ueInfoInRlf "lastHO-Type")
  demands x := ueInfoLastKinds.any fun (kind, value) => (ueInfoHeld x ueInfoFailure).says "last handover" kind && x.sent.says (ueInfoInRlf "lastHO-Type") value
  respected := ueInfoFailed [("failure", ueInfoHofKind), ("last handover", "MCG LTM cell switch")] [] [("connectionFailureType", "hof"), ("lastHO-Type", "ltm")]
  broken := ueInfoFailed [("failure", ueInfoHofKind), ("last handover", "DAPS handover")] [] [("connectionFailureType", "hof"), ("lastHO-Type", "cho")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureLastType.watch : Watch ueInfoFailureLastType where read := rrcDeeds [submission ueInformationResponse]

/-- The fields with a time or a distance, each with what it measures, in its unit, and its maximum. -/
def ueInfoMeasured (rlf : Bool) : List (String × String × Nat) :=
  [("timeConnFailure", "time from the execution of the last handover to the failure, in units of 100 ms", 1023), ("timeConnSourceDAPS-Failure", "time from the execution of the DAPS handover to the failure of the source, in ms", 1023),
   ("timeSinceCHO-Reconfig", if rlf then "time from the last conditional reconfiguration in the PCell to the radio link failure, in units of 100 ms" else "time from the last, or last applied, conditional reconfiguration to the start of the handover, in units of 100 ms", 1023),
   ("timeUntilReconnection", "time from the failure to the return to RRC_CONNECTED, in s", ueInfoTwoDays), ("elapsedTimeSCG-Failure", "time between the SCG failure and the MCG failure, in ms", 1023), ("elapsedTimeT316", "time elapsed of T316, in ms", 2000),
   ("distanceFromReference1", "distance to the reference location of the serving cell, in whole steps of 50 m", 65535)]
/-- Each of these fields, if it is there, has the value measured, or its maximum if the value is larger:
    timeConnFailure, from the execution of the last handover or MCG LTM cell switch to the failure, in units of 100 ms, 1023 at most;
    timeConnSourceDAPS-Failure, from the execution of the last DAPS handover to the radio link failure of the source cell while T304 ran, in ms, 1023 at most;
    timeSinceCHO-Reconfig, in units of 100 ms, 1023 at most: for a handover failure, from the reception of the last conditional reconfiguration, or of the last one applied, to the start of the last handover execution towards the target; for a radio link failure, from the reception of the last conditional reconfiguration while connected to the PCell to this failure;
    timeUntilReconnection, from the failure to the next time in RRC_CONNECTED in an NR or E-UTRA cell after a failed re-establishment, in seconds, 172800 at most;
    elapsedTimeSCG-Failure, between the failures of the SCG and of the MCG, in ms, 1023 at most; elapsedTimeT316, the time elapsed of T316, in ms;
    distanceFromReference1, only for a conditional handover based on condEventD2: from the UE to the moving reference location of the serving cell, in steps of 50 m rounded down, 65535 at most. -/
abbrev ueInfoFailureTimes : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := (ueInfoMeasured ((ueInfoHeld x ueInfoFailure).says "failure" reestRlf)).all fun (field, what, most) => !x.sent.has (ueInfoInRlf field) ||
    ((x.sent.number (ueInfoInRlf field)).isSome && x.sent.number (ueInfoInRlf field) == ueInfoCapped most ((ueInfoHeld x ueInfoFailure).number what) && (field != "distanceFromReference1" || (ueInfoHeld x ueInfoFailure).has "conditional handover based on condEventD2"))
  respected := ueInfoFailed [("failure", reestRlf), ("cause of the last radio link failure", "t310-Expiry")] [("time from the execution of the last handover to the failure, in units of 100 ms", 4000)] [("connectionFailureType", "rlf"), ("rlf-Cause", "t310-Expiry")] [("timeConnFailure", 1023)]
  broken := ueInfoFailed [("failure", reestRlf), ("conditional handover based on condEventD2", "true")] [("distance to the reference location of the serving cell, in whole steps of 50 m", 11)] [("connectionFailureType", "rlf")] [("distanceFromReference1", 12)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureTimes.watch : Watch ueInfoFailureTimes where read := rrcDeeds [submission ueInformationResponse]

/-- The numbers given under this name, in order. -/
def ueInfoNumbers (m : RrcMessage) (f : String) : List Nat := (m.numbers.filter (·.1 == f)).map (·.2)
def ueInfoBitmaps : List String := ["ssbRLMConfigBitmap", "csi-rsRLMConfigBitmap", "csi-rsRLMConfigBitmap-v1650"]
/-- The positions of the bits set in a bitmap, the first, leftmost, being 0. -/
def ueInfoBits (own : RrcMessage) (bitmap : String) : List Nat :=
  let csi := ueInfoNumbers own "CSI-RS index of the RLM configuration"
  if bitmap == "ssbRLMConfigBitmap" then ueInfoNumbers own "SS/PBCH block index of the RLM configuration" else if bitmap == "csi-rsRLMConfigBitmap" then csi.filter (· < 96) else (csi.filter (96 ≤ ·)).map (· - 96)
/-- ssbRLMConfigBitmap, csi-rsRLMConfigBitmap and csi-rsRLMConfigBitmap-v1650 are in the report only if RadioLinkMonitoringConfig is configured for the BWP active at the failure. Their bits set are the indexes of the reference signals configured there for radio link monitoring: the first, leftmost, bit of the first field is the SS/PBCH block of index 0, and so on; that of the second is the CSI-RS of index 0, and so on up to index 95; that of the third is the CSI-RS of index 96, and so on. Here a bitmap is the list of the positions of its bits set, each a number of the field. -/
abbrev ueInfoFailureBitmaps : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := ueInfoBitmaps.all fun b => !x.sent.has (ueInfoInRlf b) || ((ueInfoHeld x ueInfoFailure).has "RadioLinkMonitoringConfig of the active BWP" && ueInfoNumbers x.sent (ueInfoInRlf b) == ueInfoBits (ueInfoHeld x ueInfoFailure) b)
  respected := ueInfoFailed [("failure", ueInfoHofKind), ("RadioLinkMonitoringConfig of the active BWP", present)] [("CSI-RS index of the RLM configuration", 3), ("CSI-RS index of the RLM configuration", 97)] [("connectionFailureType", "hof")] [("csi-rsRLMConfigBitmap", 3), ("csi-rsRLMConfigBitmap-v1650", 1)]
  broken := ueInfoFailed [("failure", ueInfoHofKind)] [("SS/PBCH block index of the RLM configuration", 3)] [("connectionFailureType", "hof")] [("ssbRLMConfigBitmap", 3)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureBitmaps.watch : Watch ueInfoFailureBitmaps where read := rrcDeeds [submission ueInformationResponse]

/-- choCandidateCellList, if it is there, lists the candidate target cells for conditional handover that condRRCReconfig had at the failure, without those that are in measResultNeighCells, where choConfig is given for them.
    choCellId, if it is there, is such a candidate that the UE selected for a recovery by conditional handover while T311 ran; ltm-RecoveryCellId, a candidate of the ltm-Config of the MCG that it selected for a recovery by LTM while T311 ran. -/
abbrev ueInfoFailureCandidates : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := (let own := ueInfoHeld x ueInfoFailure; let list := ueInfoInRlf "choCandidateCellList"
  (!x.sent.has list || x.sent.all list == (own.all "candidate of condRRCReconfig").filter fun c => !(x.sent.all (ueInfoInRlf "measResultNeighCells")).contains c) &&
  [("choCellId", "candidate of condRRCReconfig"), ("ltm-RecoveryCellId", "candidate of the MCG ltm-Config")].all fun (f, among) => !x.sent.has (ueInfoInRlf f) || (x.sent.get (ueInfoInRlf f) == own.get ("selected while T311 ran, " ++ among) && (own.get ("selected while T311 ran, " ++ among)).any (own.all among).contains)) = true
  respected := ueInfoFailed [("failure", ueInfoHofKind), ("candidate of condRRCReconfig", "a"), ("candidate of condRRCReconfig", "b"), ("selected while T311 ran, candidate of condRRCReconfig", "b")] [] [("connectionFailureType", "hof"), ("measResultNeighCells", "b"), ("choCandidateCellList", "a"), ("choCellId", "b")]
  broken := ueInfoFailed [("failure", ueInfoHofKind), ("candidate of condRRCReconfig", "a"), ("candidate of condRRCReconfig", "b")] [] [("connectionFailureType", "hof"), ("measResultNeighCells", "b"), ("choCandidateCellList", "a"), ("choCandidateCellList", "b")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureCandidates.watch : Watch ueInfoFailureCandidates where read := rrcDeeds [submission ueInformationResponse]

/-- The flags of the report, each with what it says, and the support that another clause asks for before it sets it, if any. -/
def ueInfoRlfFlags : List (String × String × Option String) :=
  [("noSuitableCellFound", "expiry of T311", none), ("voiceFallbackHO", "failed mobility from NR whose MobilityFromNRCommand had voiceFallbackIndication", some "RLF report for inter-system handover for voice fallback"),
   ("scg-FailedAfterMCG", "SCG failure after the MCG failure while T316 ran", some "RLF-Report for fast MCG recovery procedure")]
/-- Three fields are in the report when what they say has happened, and not otherwise: noSuitableCellFound on the expiry of T311; voiceFallbackHO for a failed mobility from NR when the MobilityFromNRCommand had voiceFallbackIndication; scg-FailedAfterMCG when a failure of the SCG was detected after that of the MCG, while T316 ran. The last two are asked only of a UE that supports the report that they belong to.
    bwp-Info, the BWP where the UE detected consistent uplink LBT failure, is there only if this failure did not trigger the random access procedure. -/
abbrev ueInfoFailureFlags : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := ueInfoRlfFlags.all (fun (field, what, support) => if (ueInfoHeld x ueInfoFailure).has what then x.sent.has (ueInfoInRlf field) || support.any fun s => x.isNot (supporting s) else !x.sent.has (ueInfoInRlf field)) &&
    (!x.sent.has (ueInfoInRlf "bwp-Info") || (x.sent.get (ueInfoInRlf "bwp-Info") == (ueInfoHeld x ueInfoFailure).get "BWP of a consistent uplink LBT failure" && !(ueInfoHeld x ueInfoFailure).has "random access procedure triggered by this LBT failure"))
  respected := ueInfoFailed [("failure", reestRlf), ("cause of the last radio link failure", "lbtFailure"), ("expiry of T311", "true"), ("BWP of a consistent uplink LBT failure", "1")] [] [("connectionFailureType", "rlf"), ("rlf-Cause", "lbtFailure"), ("noSuitableCellFound", "true"), ("bwp-Info", "1")]
  broken := ueInfoFailed [("failure", reestRlf)] [] [("connectionFailureType", "rlf"), ("noSuitableCellFound", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureFlags.watch : Watch ueInfoFailureFlags where read := rrcDeeds [submission ueInformationResponse]

/-- reestablishmentCellId, if it is there, is the cell where the UE attempted to re-establish the connection after the failure, and this attempt was made without conditionalReconfiguration configured, or in a cell that was no candidate target cell for conditional reconfiguration.
    pSCellId, if it is there, is the PSCell with which the fast recovery of the MCG failed or succeeded, or, for a UE configured with condExecutionCond and condExecutionCondPSCell, the source PSCell of a PSCell change, and the PSCell without such a change. -/
abbrev ueInfoFailureOtherCells : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := (let own := ueInfoHeld x ueInfoFailure; let again := ueInfoInRlf "reestablishmentCellId"; let ps := ueInfoInRlf "pSCellId"
  (!x.sent.has again || (x.sent.get again == own.get "cell of the re-establishment attempt" && !(own.has "conditionalReconfiguration configured at the attempt" && own.has "the cell of the attempt was a candidate for conditional reconfiguration"))) &&
  (!x.sent.has ps || (own.has "fast recovery of the MCG" && x.sent.get ps == ueInfoCell own "the PSCell of the fast recovery of the MCG") || (own.has "configured with both conditions" && x.sent.get ps == ueInfoCell own (if own.has "PSCell change" then "the source PSCell" else "the PSCell")))) = true
  respected := ueInfoFailed [("failure", ueInfoHofKind), ("cell of the re-establishment attempt", "a"), ("conditionalReconfiguration configured at the attempt", "true"), ("configured with both conditions", "true"), ("PSCell change", "true"), (ueInfoGlobal "the source PSCell", "b")] []
    [("connectionFailureType", "hof"), ("reestablishmentCellId", "a"), ("pSCellId", "b")]
  broken := ueInfoFailed [("failure", ueInfoHofKind), ("cell of the re-establishment attempt", "a"), ("conditionalReconfiguration configured at the attempt", "true"), ("the cell of the attempt was a candidate for conditional reconfiguration", "true")] [] [("connectionFailureType", "hof"), ("reestablishmentCellId", "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureOtherCells.watch : Watch ueInfoFailureOtherCells where read := rrcDeeds [submission ueInformationResponse]

/-- Measurements that the report has only in a case: each field, what it has, and the case. -/
def ueInfoCaseMeasures : List (String × String × String) :=
  [("measResultL1-LastServCell", "last L1 measurements of the PCell, or of the source PCell of the failed reconfiguration with sync", "MCG ltm-Config in that cell"), ("measResultL1-NeighCells", "last L1 measurements of the neighbour MCG LTM candidate cells", "MCG ltm-Config in that cell"),
   ("measResultNeighFreqListRSSI", "RSSI of the neighbour frequencies", "operation in shared spectrum")]
/-- measResultL1-LastServCell, the last L1 measurements of the PCell for a radio link failure and of the source PCell for a failed reconfiguration with sync, and measResultL1-NeighCells, those of the neighbour MCG LTM candidate cells, are in the report only if the UE had the ltm-Config of the MCG in that cell. measResultNeighFreqListRSSI, the RSSI of the neighbour frequencies, is there only if the UE operates in shared spectrum. -/
abbrev ueInfoFailureMeasures : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x
  demands x := ueInfoCaseMeasures.all fun (field, what, case) => !x.sent.has (ueInfoInRlf field) || ((ueInfoHeld x ueInfoFailure).has case && x.sent.get (ueInfoInRlf field) == (ueInfoHeld x ueInfoFailure).get what)
  respected := ueInfoFailed [("failure", ueInfoHofKind), ("MCG ltm-Config in that cell", present), ("last L1 measurements of the PCell, or of the source PCell of the failed reconfiguration with sync", "1")] [] [("connectionFailureType", "hof"), ("measResultL1-LastServCell", "1")]
  broken := ueInfoFailed [("failure", ueInfoHofKind), ("last L1 measurements of the PCell, or of the source PCell of the failed reconfiguration with sync", "1")] [] [("connectionFailureType", "hof"), ("measResultL1-LastServCell", "1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailureMeasures.watch : Watch ueInfoFailureMeasures where read := rrcDeeds [submission ueInformationResponse]

/-! ## Entries of the logs -/

def ueInfoCircumstances := "circumstances of the logged entries"
def ueInfoLogged := "logMeasInfoList of logMeasReport"
def ueInfoTellsLogs {l : List Act} (x : RrcDeed l) : Bool := ueInfoAnswers x && x.sent.has ueInfoLogged && (ueInfoFound x ueInfoCircumstances).isSome
/-- To write a situation shortly: one logged entry, logged in these circumstances, and what the answer has of it. -/
def ueInfoLogsOf {l : List Act} (own : List (String × String)) (ownNumbers : List (String × Nat)) (fields : List (String × String)) (numbers : List (String × Nat) := []) : RrcDeed l :=
  ueInfoReply [("logMeasReportReq", "true")] [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("traceReference", "ref"), ("traceRecordingSessionRef", "s"), ("tce-Id", "c"), ("logMeasInfoList", "1")], ueInfoHolds ueInfoCircumstances own ownNumbers]
    ([("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("traceReference of logMeasReport", "ref"), ("traceRecordingSessionRef of logMeasReport", "s"), ("tce-Id of logMeasReport", "c"), (ueInfoLogged, "1")] ++ fields) numbers
/-- In each entry of the logged measurements: relativeTimeStamp is the time of the log since absoluteTimeStamp, in seconds. anyCellSelectionDetected says that the UE was in any cell selection state, logging in RRC_IDLE or RRC_INACTIVE without a suitable or an acceptable cell. inDeviceCoexDetected says that the logging was suspended because of an IDC problem.
    nsag-ID and reselectedCellId are for a UE configured with slice-based cell re-selection within NR that could not camp on a suitable cell of the NSAG with the highest priority: the identity of this NSAG, as given by upper layers, and the NR cell, which does not support it, that the UE re-selected. Each of these four fields is absent when this is not so. -/
abbrev ueInfoLogEntries : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsLogs x
  demands x := (let own := ueInfoHeld x ueInfoCircumstances; (x.sent.all ueInfoLogged).all fun e => let of (f : String) := resumeEntryOf f e
  (!x.sent.has (of "relativeTimeStamp") || x.sent.number (of "relativeTimeStamp") == own.number (of "seconds since absoluteTimeStamp")) && ueInfoFlag x.sent (of "anyCellSelectionDetected") (own.has (of "any cell selection state")) && (!x.sent.has (of "inDeviceCoexDetected") || own.has (of "logging suspended for an IDC problem")) &&
  [("nsag-ID", "NSAG with the highest priority"), ("reselectedCellId", "cell re-selected without this NSAG")].all fun (f, what) => !x.sent.has (of f) || (own.has (of "no suitable cell of the NSAG with the highest priority") && x.sent.get (of f) == own.get (of what))) = true
  respected := ueInfoLogsOf [("no suitable cell of the NSAG with the highest priority of 1", "true"), ("NSAG with the highest priority of 1", "5"), ("cell re-selected without this NSAG of 1", "a")] [("seconds since absoluteTimeStamp of 1", 60)] [("nsag-ID of 1", "5"), ("reselectedCellId of 1", "a")] [("relativeTimeStamp of 1", 60)]
  broken := ueInfoLogsOf [] [("seconds since absoluteTimeStamp of 1", 60)] [("anyCellSelectionDetected of 1", "true")] [("relativeTimeStamp of 1", 60)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoLogEntries.watch : Watch ueInfoLogEntries where read := rrcDeeds [submission ueInformationResponse]

/-- In the logged measurements, numberOfGoodSSB of a cell is the number of its good beams: those above absThreshSS-BlocksConsolidation, for cells within the range R of the highest ranked cell that the network configured for cell re-selection. Without this threshold configured, or without a beam above it, numberOfGoodSSB is absent for a neighbour cell, and 1 for the serving cell. -/
abbrev ueInfoGoodBeams : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsLogs x
  demands x := (let own := ueInfoHeld x ueInfoCircumstances; (x.sent.all ueInfoLogged).all fun e => ["serving", "neighbour"].all fun kind => (own.all (resumeEntryOf (kind ++ " cell with logged results") e)).all fun c =>
    let good := if own.has "absThreshSS-BlocksConsolidation" then (own.number (resumeEntryOf "beams above the threshold" c)).getD 0 else 0; let field := resumeEntryOf "numberOfGoodSSB" c
    if good != 0 then (!x.sent.has field && kind == "neighbour" && !own.has (resumeEntryOf "within the range R" c)) || x.sent.number field == some good else if kind == "serving" then x.sent.number field == some 1 else !x.sent.has field) = true
  respected := ueInfoLogsOf [("absThreshSS-BlocksConsolidation", "40"), ("serving cell with logged results of 1", "a"), ("neighbour cell with logged results of 1", "b"), ("within the range R of b", "true"), ("neighbour cell with logged results of 1", "c")] [("beams above the threshold of b", 3)] [] [("numberOfGoodSSB of a", 1), ("numberOfGoodSSB of b", 3)]
  broken := ueInfoLogsOf [("neighbour cell with logged results of 1", "b")] [] [] [("numberOfGoodSSB of b", 1)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoGoodBeams.watch : Watch ueInfoGoodBeams where read := rrcDeeds [submission ueInformationResponse]

/-- For the example below: a UE that is asked for everything, and has something to tell of each. -/
def ueInfoTellsAll : RrcDeed [submission ueInformationResponse] := ueInfoJoined
  [ueInfoIdleResults.respected, ueInfoReselection.respected, ueInfoCsiLogs.respected, ueInfoRaReports.respected, ueInfoCefReports.respected, ueInfoPsCellHistory.respected, ueInfoHoReport.respected, ueInfoPsCellReport.respected, ueInfoCoarseLocation.respected, ueInfoFlightPath.respected,
   ueInfoLogsOf [("absThreshSS-BlocksConsolidation", "40"), ("serving cell with logged results of 1", "a"), ("gap longer than the logging period before of c1", "true")] [("seconds since absoluteTimeStamp of 1", 60)] [("timeGap of c1", "true")] [("relativeTimeStamp of 1", 60), ("numberOfGoodSSB of a", 1)],
   ueInfoFailed [("failure", reestRlf), ("cause of the last radio link failure", "lbtFailure"), ("last handover", "MCG LTM cell switch")] [] [("connectionFailureType", "rlf"), ("rlf-Cause", "lbtFailure"), ("ra-InformationCommon", present), ("lastHO-Type", "ltm")]]
/-- In the CSI measurements logged for the data collection of the network, an entry of csi-LogMeasInfoList has timeGap only if there was a gap, longer than the period of the logging, between its measurements and those of the previous entry with the same refCSI-LoggedMeasurementConfigId for the same serving cell. In its results, resourceId is the NZP-CSI-RS-ResourceId and ssb-Id the SSB-Index measured. -/
abbrev ueInfoTimeGap : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.sent.has "csi-LogMeasReport" ∧ (ueInfoFound x ueInfoCircumstances).isSome
  demands x := (x.sent.all "csi-LogMeasInfoList").all fun e => !x.sent.has (resumeEntryOf "timeGap" e) || (ueInfoHeld x ueInfoCircumstances).has (resumeEntryOf "gap longer than the logging period before" e)
  respected := ueInfoTellsAll
  broken := ueInfoReply [("csi-LogMeasReportReq", "true")] [asSecurityOn, ueInfoHolds "VarCSI-LogMeasReport" [("csi-LogMeasInfoList", "c1")], ueInfoHolds ueInfoCircumstances []] [("csi-LogMeasReport", present), ("csi-LogMeasInfoList", "c1"), ("timeGap of c1", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoTimeGap.watch : Watch ueInfoTimeGap where read := rrcDeeds [submission ueInformationResponse]

end FiveG.NrRrc
