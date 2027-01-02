import FiveG.NrRrc.UeInfoWords

/-! The UE information procedure (38.331 5.7.10.1 to 5.7.10.3): the request of the network, the answer of the UE report by report, its bearer, and what the UE discards once the answer is delivered; with the field descriptions of UEInformationRequest and of the response that belong there.

What a report contains is the matter of `UeInfoAccess`, `UeInfoSuccess`, `UeInfoHandover`, `UeInfoPsCell` and `UeInfoFields`: here the name of a report stands for its whole content. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-- A submission of UEInformationResponse, done or not, with its situation.
From: none, it is a name for what the rules of these files judge -/
abbrev ueInfoDeed := RrcDeed [submission ueInformationResponse]

/-! ## The procedure -/

/-- The network starts the UE information procedure, which asks the UE to report information, by sending UEInformationRequest. -/
abbrev ueInfoRequests : Rule (RrcDeed [submission ueInformationRequest]) where
  sources := [⟨"38.331", "5.7.10.1"⟩, ⟨"38.331", "5.7.10.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.didEarlier (initiates "5.7.10") = true
  demands x := x.done = true
  respected := siAfterDeeds (upon (meetsInRrc "need of information from the UE") (submitsNamed ueInformationRequest) [asSecurityOn]) [initiates "5.7.10"]
  broken := siAfterDeeds (upon (meetsInRrc "need of information from the UE") (submitsNamed ueInformationRequest) [asSecurityOn] false) [initiates "5.7.10"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoRequests.watch : Watch ueInfoRequests where read := rrcDeeds [submission ueInformationRequest]

/-- Deed: the network sends UEInformationRequest on this signalling radio bearer. -/
def ueInfoRequestsOn (srb : String) : Act := { verb := "sends UEInformationRequest", name := srb }
/-- The network sends UEInformationRequest on SRB1, and on no other signalling radio bearer. -/
abbrev ueInfoRequestBearer : Rule (RrcDeed (["SRB0", "SRB1", "SRB2", "SRB3"].map ueInfoRequestsOn)) where
  sources := [⟨"38.331", "UEInformationRequest"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.didEarlier (initiates "5.7.10") = true ∧ x.done
  demands x := x.deed.name = "SRB1"
  respected := siAfterDeeds (upon (meetsInRrc "need of information from the UE") (ueInfoRequestsOn "SRB1") [asSecurityOn]) [initiates "5.7.10"]
  broken := siAfterDeeds (upon (meetsInRrc "need of information from the UE") (ueInfoRequestsOn "SRB3") [asSecurityOn]) [initiates "5.7.10"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoRequestBearer.watch : Watch ueInfoRequestBearer where read := rrcDeeds (["SRB0", "SRB1", "SRB2", "SRB3"].map ueInfoRequestsOn)

/-- The network should start this procedure only once AS security has been activated. -/
abbrev ueInfoAsksSecured : Rule (RrcDeed [initiates "5.7.10"]) where
  sources := [⟨"38.331", "5.7.10.2"⟩]
  strength := .should
  actors := ["network"]
  applies x := x.isNot asSecurityOn
  demands x := x.done = false
  respected := upon (meetsInRrc "need of information from the UE") (initiates "5.7.10") [] false
  broken := upon (meetsInRrc "need of information from the UE") (initiates "5.7.10")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoAsksSecured.watch : Watch ueInfoAsksSecured where read := rrcDeeds [initiates "5.7.10"]

/-- On UEInformationRequest a UE with AS security activated submits UEInformationResponse, and a UE without it does not. -/
abbrev ueInfoReplies : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got ueInformationRequest ∧ x.submits ueInformationResponse
  demands x := x.done = x.is asSecurityOn
  respected := ueInfoReply [] [asSecurityOn] []
  broken := ueInfoReply [] [] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoReplies.watch : Watch ueInfoReplies where read := rrcDeeds [submission ueInformationResponse]

/-- Each report with the field of the request that asks for it. -/
def ueInfoAskedBy : List (String × String) :=
  [("measResultIdleEUTRA", "idleModeMeasurementReq"), ("measResultIdleNR", "idleModeMeasurementReq"), ("measResultReselectionNR", "reselectionMeasurementReq"), ("logMeasReport", "logMeasReportReq"), ("connEstFailReport", "connEstFailReportReq"), ("connEstFailReportList", "connEstFailReportReq"),
   ("ra-ReportList", "ra-ReportReq"), ("rlf-Report", "rlf-ReportReq"), ("mobilityHistoryReport", "mobilityHistoryReportReq"), ("successHO-Report", "successHO-ReportReq"), ("successPSCell-Report", "successPSCell-ReportReq"), ("coarseLocationInfo", "coarseLocationRequest"),
   ("flightPathInfoReport", "flightPathInfoReq"), ("csi-LogMeasReport", "csi-LogMeasReportReq")]
/-- The UE reports only what the request asks for, each report having its field there: idle or inactive measurements of E-UTRA and of NR; measurements of cell re-selection; logged measurements; failures to establish or to resume a connection, the last one and the list; random access; radio link or handover failure; mobility history; successful handover; successful PSCell change or addition; coarse location; flight path; CSI measurements logged for the data collection of the network. -/
abbrev ueInfoOnlyAsked : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x
  demands x := ueInfoAskedBy.all fun (report, request) => !x.sent.has report || x.message.has request
  respected := ueInfoReply [("coarseLocationRequest", "true")] [asSecurityOn, ueInfoHolds "coarse location" [("location", "a")]] [("coarseLocationInfo", "a"), ("accuracy of coarseLocationInfo", "about 2 km")]
  broken := ueInfoReply [("rlf-ReportReq", "true")] [asSecurityOn] [("connEstFailReport", "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoOnlyAsked.watch : Watch ueInfoOnlyAsked where read := rrcDeeds [submission ueInformationResponse]

/-! ## Measurements made in RRC_IDLE or RRC_INACTIVE -/

/-- The field has this stored value, with the status of validity beside it where it is asked for, and is absent when there is no such value. -/
def ueInfoResultRight {l : List Act} (x : RrcDeed l) (field stored : String) (status : Option String) : Bool :=
  ueInfoIs x.sent field (x.value stored) && ((x.value stored).isNone || status.all fun d => (x.value d).isSome && x.sent.get ("validityStatus of " ++ field) == x.value d)
/-- When the request has idleModeMeasurementReq and VarMeasIdleReport has measurements of cells other than the PCell, the answer has the results available there, in measResultIdleEUTRA and measResultIdleNR. If the request also has validatedMeasurementsReq and VarEnhMeasIdleConfig has measIdleValidityDuration, these are the valid results, each with a validityStatus equal to that duration. Without such measurements both fields are absent. -/
abbrev ueInfoIdleResults : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "idleModeMeasurementReq"
  demands x := ["EUTRA", "NR"].all fun rat => if !resumeHasIdleResults x then !x.sent.has ("measResultIdle" ++ rat)
    else if resumeIdleValidated x then ueInfoResultRight x ("measResultIdle" ++ rat) (resumeIdleValid rat) (some resumeIdleDurationValue) else ueInfoResultRight x ("measResultIdle" ++ rat) (resumeIdleStored rat) none
  respected := ueInfoReply [("idleModeMeasurementReq", "true")] [asSecurityOn, resumeNrIdleResults] [("measResultIdleNR", "m1")] [] [] [(resumeIdleStored "NR", "m1")]
  broken := ueInfoReply [("idleModeMeasurementReq", "true"), ("validatedMeasurementsReq", "true")] [asSecurityOn, resumeNrIdleResults, resumeIdleDuration] [("measResultIdleNR", "m1")] [] [] [(resumeIdleValid "NR", "m1"), (resumeIdleDurationValue, "s10")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoIdleResults.watch : Watch ueInfoIdleResults where read := rrcDeeds [submission ueInformationResponse]

/-- On UEInformationRequest a UE with AS security activated removes measIdleValidityDuration from VarEnhMeasIdleConfig, if it is stored there, when the request has idleModeMeasurementReq and VarMeasIdleReport has measurements of cells other than the PCell, and only then. -/
abbrev ueInfoRemovesDuration : Rule (RrcDeed [resumeForgetsDuration]) where
  sources := [⟨"38.331", "5.7.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got ueInformationRequest
  demands x := x.done = (x.is asSecurityOn && resumeIdleAsked x x.message && x.is resumeIdleDuration)
  respected := gets { name := ueInformationRequest, fields := [("idleModeMeasurementReq", "true")] } resumeForgetsDuration [asSecurityOn, resumeNrIdleResults, resumeIdleDuration]
  broken := gets { name := ueInformationRequest } resumeForgetsDuration [asSecurityOn, resumeNrIdleResults, resumeIdleDuration]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoRemovesDuration.watch : Watch ueInfoRemovesDuration where read := rrcDeeds [resumeForgetsDuration]

/-- When the request has reselectionMeasurementReq, the answer has in measResultReselectionNR the NR results of cell re-selection that the UE has: only those for the frequencies of measReselectionCarrierListNR when VarMeasReselectionConfig has that list. If the request also has validatedMeasurementsReq and the variable has measReselectionValidityDuration, these are the valid results, with a validityStatus equal to that duration. Without such results the field is absent. -/
abbrev ueInfoReselection : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "reselectionMeasurementReq"
  demands x := if x.message.has "validatedMeasurementsReq" && x.is resumeReselectionDuration then ueInfoResultRight x "measResultReselectionNR" (resumeReselectionStored true (x.is resumeCarrierList)) (some resumeReselectionDurationValue)
    else ueInfoResultRight x "measResultReselectionNR" (resumeReselectionStored false (x.is resumeCarrierList)) none
  respected := ueInfoReply [("reselectionMeasurementReq", "true")] [asSecurityOn, resumeCarrierList] [("measResultReselectionNR", "m1")] [] [] [(resumeReselectionStored false true, "m1")]
  broken := ueInfoReply [("reselectionMeasurementReq", "true")] [asSecurityOn, resumeCarrierList] [("measResultReselectionNR", "m1, m2")] [] [] [(resumeReselectionStored false true, "m1"), (resumeReselectionStored false false, "m1, m2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoReselection.watch : Watch ueInfoReselection where read := rrcDeeds [submission ueInformationResponse]

/-! ## Logged measurements -/

/-- The entries sent are the first ones of those held, in the order in which they were logged, and at least one. -/
def ueInfoFirstOnes (sent held : List String) : Bool := !sent.isEmpty && sent == held.take sent.length
/-- When the request has logMeasReportReq, and VarLogMeasReport is for the RPLMN or the registered SNPN and has logged entries, the answer has logMeasReport: absoluteTimeStamp, equal to the absoluteTimeInfo of the variable, which is the time at which the logging was configured as NR told it; traceReference, traceRecordingSessionRef and tce-Id, as in the variable; logMeasInfoList, with one or more entries of the variable from the first logged on, each with all that the variable has of it. Otherwise logMeasReport is absent. -/
abbrev ueInfoLogs : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "logMeasReportReq"
  demands x := (let own := ueInfoHeld x "VarLogMeasReport"; let of (f : String) := resumeEntryOf f "logMeasReport"
  if x.is setupLogsForNetwork && own.has "logMeasInfoList" then
    x.sent.has "logMeasReport" && own.has "absoluteTimeInfo" && x.sent.get (of "absoluteTimeStamp") == own.get "absoluteTimeInfo" && assistCopies x.sent own "logMeasReport" ["traceReference", "traceRecordingSessionRef", "tce-Id"] && ueInfoFirstOnes (x.sent.all (of "logMeasInfoList")) (own.all "logMeasInfoList")
  else !x.sent.has "logMeasReport") = true
  respected := ueInfoReply [("logMeasReportReq", "true")] [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("traceReference", "ref"), ("traceRecordingSessionRef", "s"), ("tce-Id", "c"), ("logMeasInfoList", "1"), ("logMeasInfoList", "2"), ("bt-LocationInfo of 2", present)]]
    [("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("traceReference of logMeasReport", "ref"), ("traceRecordingSessionRef of logMeasReport", "s"), ("tce-Id of logMeasReport", "c"), ("logMeasInfoList of logMeasReport", "1"), ("logMeasAvailable of logMeasReport", "true"), ("logMeasAvailableBT of logMeasReport", "true")]
  broken := ueInfoReply [("logMeasReportReq", "true")] [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("logMeasInfoList", "1"), ("logMeasInfoList", "2")]] [("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("logMeasInfoList of logMeasReport", "2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoLogs.watch : Watch ueInfoLogs where read := rrcDeeds [submission ueInformationResponse]

/-- logMeasReport has logMeasAvailable if VarLogMeasReport has more logged entries than those of the message; then also logMeasAvailableBT if one or more of these further entries have bt-LocationInfo, and logMeasAvailableWLAN if one or more have wlan-LocationInfo. Each of the three is absent otherwise. -/
abbrev ueInfoMoreLogs : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.sent.has "logMeasReport"
  demands x := (let own := ueInfoHeld x "VarLogMeasReport"; let of (f : String) := resumeEntryOf f "logMeasReport"; let rest := (own.all "logMeasInfoList").drop (x.sent.all (of "logMeasInfoList")).length
  ueInfoFlag x.sent (of "logMeasAvailable") (!rest.isEmpty) && [("logMeasAvailableBT", "bt-LocationInfo"), ("logMeasAvailableWLAN", "wlan-LocationInfo")].all fun (f, p) => ueInfoFlag x.sent (of f) (rest.any fun e => own.has (resumeEntryOf p e))) = true
  respected := ueInfoReply [("logMeasReportReq", "true")] [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("logMeasInfoList", "1"), ("logMeasInfoList", "2"), ("wlan-LocationInfo of 2", present)]]
    [("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("logMeasInfoList of logMeasReport", "1"), ("logMeasAvailable of logMeasReport", "true"), ("logMeasAvailableWLAN of logMeasReport", "true")]
  broken := ueInfoReply [("logMeasReportReq", "true")] [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("logMeasInfoList", "1"), ("wlan-LocationInfo of 1", present)]] [("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("logMeasInfoList of logMeasReport", "1"), ("logMeasAvailableWLAN of logMeasReport", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoMoreLogs.watch : Watch ueInfoMoreLogs where read := rrcDeeds [submission ueInformationResponse]

/-- When the request has csi-LogMeasReportReq and VarCSI-LogMeasReport has logged entries, the answer has csi-LogMeasReport: in csi-LogMeasInfoCellList one or more entries of the variable from the first logged on, each under the cell where it was logged and the CSI-LoggedMeasurementConfig that it belongs to, in refCSI-LoggedMeasurementConfigId; and csi-MoreLogMeasAvailable if the variable has more entries than these, and not otherwise. The cell is named in cellId by its global identity, and by its physical identity and frequency if the UE does not have the former. Without logged entries csi-LogMeasReport is absent. -/
abbrev ueInfoCsiLogs : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "csi-LogMeasReportReq"
  demands x := (let own := ueInfoHeld x "VarCSI-LogMeasReport"; let held := own.all "csi-LogMeasInfoList"; let sent := x.sent.all "csi-LogMeasInfoList"
  if held.isEmpty then !x.sent.has "csi-LogMeasReport" else
    x.sent.has "csi-LogMeasReport" && ueInfoFirstOnes sent held && ueInfoFlag x.sent "csi-MoreLogMeasAvailable of csi-LogMeasReport" (decide (sent.length < held.length)) &&
    sent.all fun e => ueInfoIs x.sent (resumeEntryOf "cellId" e) (ueInfoCell own ("the cell of " ++ e)) && ueInfoSame x.sent own [resumeEntryOf "refCSI-LoggedMeasurementConfigId" e]) = true
  respected := ueInfoReply [("csi-LogMeasReportReq", "true")] [asSecurityOn, ueInfoHolds "VarCSI-LogMeasReport" [("csi-LogMeasInfoList", "c1"), ("refCSI-LoggedMeasurementConfigId of c1", "3"), (ueInfoGlobal "the cell of c1", "a"), (ueInfoLocal "the cell of c1", "b"), ("csi-LogMeasInfoList", "c2")]]
    [("csi-LogMeasReport", present), ("csi-LogMeasInfoList", "c1"), ("cellId of c1", "a"), ("refCSI-LoggedMeasurementConfigId of c1", "3"), ("csi-MoreLogMeasAvailable of csi-LogMeasReport", "true")]
  broken := ueInfoReply [("csi-LogMeasReportReq", "true")] [asSecurityOn, ueInfoHolds "VarCSI-LogMeasReport" [("csi-LogMeasInfoList", "c1"), ("csi-LogMeasInfoList", "c2")]] [("csi-LogMeasReport", present), ("csi-LogMeasInfoList", "c1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCsiLogs.watch : Watch ueInfoCsiLogs where read := rrcDeeds [submission ueInformationResponse]

/-! ## Reports of failures and of random access -/

/-- The maximum of a time told in seconds: two days, which also stands for more. -/
def ueInfoTwoDays := 172800
/-- Facts: VarRA-Report has random access information, and is for the RPLMN or for the registered SNPN. -/
def ueInfoRaHere := hasInfoIn "VarRA-Report" "random access related information"
def ueInfoRaPlmn := fact "with the RPLMN in plmn-IdentityList of VarRA-Report"
def ueInfoRaSnpn := fact "with the registered SNPN in snpn-IdentityList of VarRA-Report"
/-- When the request has ra-ReportReq, and VarRA-Report has random access information and lists the RPLMN or the registered SNPN, the answer has in ra-ReportList the list of the variable; in each entry on a failed SDT, timeSinceSdt-Execution is the time since the SDT was executed, in seconds, and 172800 if this is longer. Otherwise ra-ReportList is absent. -/
abbrev ueInfoRaReports : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "ra-ReportReq"
  demands x := (let own := ueInfoHeld x "VarRA-Report"
  if x.is ueInfoRaHere && (x.is ueInfoRaPlmn || x.is ueInfoRaSnpn) then ueInfoSame x.sent own ["ra-ReportList"] && x.sent.has "ra-ReportList" &&
    (own.all "ra-ReportList").all fun e => !own.has (resumeEntryOf "sdt-Failed" e) || ((own.number (resumeEntryOf "time since the SDT" e)).isSome && ueInfoCounts x.sent (resumeEntryOf "timeSinceSdt-Execution" e) (ueInfoCapped ueInfoTwoDays (own.number (resumeEntryOf "time since the SDT" e))))
  else !x.sent.has "ra-ReportList") = true
  respected := ueInfoReply [("ra-ReportReq", "true")] [asSecurityOn, ueInfoRaHere, ueInfoRaPlmn, ueInfoHolds "VarRA-Report" [("ra-ReportList", "ra1"), ("sdt-Failed of ra1", "true"), ("ra-ReportList", "ra2")] [("time since the SDT of ra1", 200000)]] [("ra-ReportList", "ra1"), ("ra-ReportList", "ra2")] [("timeSinceSdt-Execution of ra1", 172800)]
  broken := ueInfoReply [("ra-ReportReq", "true")] [asSecurityOn, ueInfoRaHere, ueInfoHolds "VarRA-Report" [("ra-ReportList", "ra1")]] [("ra-ReportList", "ra1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoRaReports.watch : Watch ueInfoRaReports where read := rrcDeeds [submission ueInformationResponse]

/-- A list of RA reports has eight entries at most, one for each random access procedure, and two at most from an eRedCap UE. -/
abbrev ueInfoRaListShort : Rule ueInfoDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x
  demands x := (x.sent.all "ra-ReportList").length ≤ if x.is (fact "an eRedCap UE") then 2 else 8
  respected := ueInfoReply [("ra-ReportReq", "true")] [asSecurityOn, ueInfoRaHere, ueInfoRaSnpn, fact "an eRedCap UE", ueInfoHolds "VarRA-Report" [("ra-ReportList", "ra1"), ("ra-ReportList", "ra2")]] [("ra-ReportList", "ra1"), ("ra-ReportList", "ra2")]
  broken := ueInfoReply [("ra-ReportReq", "true")] [asSecurityOn, ueInfoRaHere, ueInfoRaSnpn, fact "an eRedCap UE"] [("ra-ReportList", "ra1"), ("ra-ReportList", "ra2"), ("ra-ReportList", "ra3")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoRaListShort.watch : Watch ueInfoRaListShort where read := rrcDeeds [submission ueInformationResponse]

/-- The cases of a failure report: from NR, or from E-UTRA for a UE that can report RLF across RATs and has none to give from NR. -/
def ueInfoRlfNr {l : List Act} (x : RrcDeed l) : Bool := x.is setupRlfHere && (x.is setupRplmnInRlf || x.is setupSnpnInRlf)
def ueInfoRlfLte {l : List Act} (x : RrcDeed l) : Bool := !ueInfoRlfNr x && x.is (supporting "cross-RAT RLF reporting") && x.is setupLteRlfHere && x.is setupRplmnInLteRlf
/-- When the request has rlf-ReportReq, the answer has rlf-Report in these two cases, and no other.
    VarRLF-Report has radio link or handover failure information and lists the RPLMN or the registered SNPN: the rlf-Report of this variable, in which timeSinceFailure is the time since the last radio link failure, handover failure or failure of an MCG LTM cell switch in NR; where a DAPS handover had several failures, since the latest.
    Failing this, the UE is capable of cross-RAT RLF reporting and the VarRLF-Report of 36.331 has such information and lists the RPLMN: failedPCellId-EUTRA, the PCell of the radio link failure or the source PCell of the failed handover, and measResult-RLF-Report-EUTRA, the rlf-Report of that variable, in which timeSinceFailure is the time since the last of these failures in E-UTRA, with measResult-RLF-Report-EUTRA-v1690 for its extension RLF-Report-v9e0, if there is one.
    The time is in seconds, and 172800 if it is longer. -/
abbrev ueInfoRlfReport : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "rlf-ReportReq"
  demands x := (let own := ueInfoHeld x (if ueInfoRlfNr x then "VarRLF-Report" else "VarRLF-Report of 36.331"); let time := ueInfoCapped ueInfoTwoDays (own.number "time since the last failure")
  if ueInfoRlfNr x then x.sent.has "rlf-Report" && ueInfoSame x.sent own ["rlf-Report"] && time.isSome && ueInfoCounts x.sent "timeSinceFailure of rlf-Report" time
  else if ueInfoRlfLte x then x.sent.says "rlf-Report" "eutra-RLF-Report" && own.has "failedPCellId-EUTRA" && assistCopies x.sent own "rlf-Report" ["failedPCellId-EUTRA"] && own.has "rlf-Report" && x.sent.get "measResult-RLF-Report-EUTRA of rlf-Report" == own.get "rlf-Report" &&
    ueInfoIs x.sent "measResult-RLF-Report-EUTRA-v1690 of rlf-Report" (own.get "RLF-Report-v9e0") && time.isSome && ueInfoCounts x.sent "timeSinceFailure of measResult-RLF-Report-EUTRA" time
  else !x.sent.has "rlf-Report") = true
  respected := ueInfoReply [("rlf-ReportReq", "true")] [asSecurityOn, setupRlfHere, setupRplmnInRlf, ueInfoHolds "VarRLF-Report" [("rlf-Report", "f")] [("time since the last failure", 90)]] [("rlf-Report", "f")] [("timeSinceFailure of rlf-Report", 90)]
  broken := ueInfoReply [("rlf-ReportReq", "true")] [asSecurityOn, setupLteRlfHere, setupRplmnInLteRlf, ueInfoHolds "VarRLF-Report of 36.331" [("rlf-Report", "f"), ("failedPCellId-EUTRA", "a")] [("time since the last failure", 90)]]
    [("rlf-Report", "eutra-RLF-Report"), ("failedPCellId-EUTRA of rlf-Report", "a"), ("measResult-RLF-Report-EUTRA of rlf-Report", "f")] [("timeSinceFailure of measResult-RLF-Report-EUTRA", 90)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoRlfReport.watch : Watch ueInfoRlfReport where read := rrcDeeds [submission ueInformationResponse]

/-- The UE has failure information of establishment or resume for the RPLMN or the registered SNPN, in VarConnEstFailReport or in an entry of VarConnEstFailReportList. -/
def ueInfoCefDue {l : List Act} (x : RrcDeed l) : Bool := (x.is establishmentReportHeld && x.is establishmentReportOurs) || (x.is establishmentListHeld && x.isNot establishmentListForeign)
/-- When the request has connEstFailReportReq and the UE has failure information of connection establishment or resume, in VarConnEstFailReport or VarConnEstFailReportList, for the RPLMN or the registered SNPN, the answer has the connEstFailReport of the first variable, and connEstFailReportList with the reports of the second, if they have any: each with a timeSinceFailure equal to the time since the failure that it is about, in seconds, and 172800 if this is longer. Otherwise both fields are absent. A UE that does not support multiple CEF reports has no second variable. -/
abbrev ueInfoCefReports : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "connEstFailReportReq"
  demands x := (let own := ueInfoHeld x "VarConnEstFailReport"
  if ueInfoCefDue x then ueInfoSame x.sent own ["connEstFailReport", "connEstFailReportList"] && (own.all "connEstFailReport" ++ own.all "connEstFailReportList").all fun e =>
    (own.number (resumeEntryOf "time since the failure" e)).isSome && ueInfoCounts x.sent (resumeEntryOf "timeSinceFailure" e) (ueInfoCapped ueInfoTwoDays (own.number (resumeEntryOf "time since the failure" e)))
  else !x.sent.has "connEstFailReport" && !x.sent.has "connEstFailReportList") = true
  respected := ueInfoReply [("connEstFailReportReq", "true")] [asSecurityOn, establishmentReportHeld, establishmentReportOurs, ueInfoHolds "VarConnEstFailReport" [("connEstFailReport", "e1"), ("connEstFailReportList", "e2")] [("time since the failure of e1", 30), ("time since the failure of e2", 300)]]
    [("connEstFailReport", "e1"), ("connEstFailReportList", "e2")] [("timeSinceFailure of e1", 30), ("timeSinceFailure of e2", 300)]
  broken := ueInfoReply [("connEstFailReportReq", "true")] [asSecurityOn, establishmentReportHeld, establishmentReportOurs, ueInfoHolds "VarConnEstFailReport" [("connEstFailReport", "e1"), ("connEstFailReportList", "e2")] [("time since the failure of e1", 30), ("time since the failure of e2", 300)]]
    [("connEstFailReport", "e1"), ("connEstFailReportList", "e2")] [("timeSinceFailure of e1", 30), ("timeSinceFailure of e2", 30)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCefReports.watch : Watch ueInfoCefReports where read := rrcDeeds [submission ueInformationResponse]

/-! ## Mobility history -/

def ueInfoMobility := "mobility history"
/-- The entry of the report for the current PCell, and in it that for the current PSCell, or for the time without one. -/
def ueInfoNow := "the stay in the current PCell"
def ueInfoNowPs := "the stay in the current PSCell, or without one"
/-- When the request has mobilityHistoryReportReq, the answer has mobilityHistoryReport: first an entry for the current PCell, with its visitedCellId, the global cell identity or the physical cell identity and carrier frequency, and in timeSpent the time spent there, in seconds, 4095 if it is longer; then the visitedCellInfoList of VarMobilityHistoryReport, whose oldest entry is left out if there would be more than 16. -/
abbrev ueInfoCellHistory : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "VisitedCellInfoList"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "mobilityHistoryReportReq"
  demands x := (let own := ueInfoHeld x ueInfoMobility
  x.sent.all "mobilityHistoryReport" == ueInfoNow :: (own.all "visitedCellInfoList").take 15 && (x.sent.get (resumeEntryOf "visitedCellId" ueInfoNow)).any [own.get (ueInfoGlobal "the PCell"), own.get (ueInfoLocal "the PCell")].reduceOption.contains &&
  (own.number "time in the PCell").isSome && ueInfoCounts x.sent (resumeEntryOf "timeSpent" ueInfoNow) (ueInfoCapped 4095 (own.number "time in the PCell"))) = true
  respected := ueInfoReply [("mobilityHistoryReportReq", "true")] [asSecurityOn, ueInfoHolds ueInfoMobility [("visitedCellInfoList", "v1"), (ueInfoGlobal "the PCell", "a")] [("time in the PCell", 60)]] [("mobilityHistoryReport", ueInfoNow), ("mobilityHistoryReport", "v1"), (resumeEntryOf "visitedCellId" ueInfoNow, "a")] [(resumeEntryOf "timeSpent" ueInfoNow, 60)]
  broken := ueInfoReply [("mobilityHistoryReportReq", "true")] [asSecurityOn, ueInfoHolds ueInfoMobility [("visitedCellInfoList", "v1"), (ueInfoGlobal "the PCell", "a")] [("time in the PCell", 60)]] [("mobilityHistoryReport", "v1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCellHistory.watch : Watch ueInfoCellHistory where read := rrcDeeds [submission ueInformationResponse]

/-- The PSCell entries of all the PCell entries, the most recent first, each as the PCell entry and its own name. -/
def ueInfoPsEntries (m : RrcMessage) (cells : List String) : List (String × String) := cells.flatMap fun c => (m.all (resumeEntryOf "visitedPSCellInfoListReport" c)).map fun p => (c, p)
/-- In this report a UE that supports PSCell mobility history information gives the entry of the current PCell a visitedPSCellInfoListReport. Its first entry is for the current PSCell, if one is configured: visitedCellId, in one of the same two ways, timeSpent, the time spent there while connected to the current PCell, and, if the UE supports storing and reporting SCG activation information there, scgActiveDuration, the part of this time with the SCG activated, if the UE has it. Without a PSCell the first entry has only timeSpent, the time without one in the current PCell since the last PSCell was released, or since the UE was connected to this PCell if it has had none. The next entries are the visitedPSCellInfoList of VarMobilityHistoryReport, if present there.
    Times are in seconds, 4095 if they are longer. If the whole report would have more than 16 PSCell entries, the oldest are left out. Another UE reports no PSCell entry. -/
abbrev ueInfoPsCellHistory : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "VisitedCellInfoList"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "mobilityHistoryReportReq"
  demands x := (let own := ueInfoHeld x ueInfoMobility; let cells := x.sent.all "mobilityHistoryReport"; let of (f : String) := resumeEntryOf f ueInfoNowPs; let ps := x.is generalNrScg || x.is generalNrScgOfLte || x.is generalEutraScg
  if x.is (supporting "PSCell mobility history information") then
    ueInfoPsEntries x.sent cells == ([(ueInfoNow, ueInfoNowPs)] ++ (own.all "visitedPSCellInfoList").map (ueInfoNow, ·) ++ ueInfoPsEntries own cells).take 16 &&
    (if ps then (x.sent.get (of "visitedCellId")).any [own.get (ueInfoGlobal "the PSCell"), own.get (ueInfoLocal "the PSCell")].reduceOption.contains else !x.sent.has (of "visitedCellId")) &&
    (let time := own.number (if ps then "time in the PSCell" else "time without PSCell"); time.isSome && ueInfoCounts x.sent (of "timeSpent") (ueInfoCapped 4095 time)) &&
    ueInfoCounts x.sent (of "scgActiveDuration") (if ps && x.is (supporting "SCG activation information in mobility history information") then ueInfoCapped 4095 (own.number "time in the PSCell with the SCG activated") else none)
  else (ueInfoPsEntries x.sent cells).isEmpty) = true
  respected := ueInfoReply [("mobilityHistoryReportReq", "true")] [asSecurityOn, generalNrScg, supporting "PSCell mobility history information", ueInfoHolds ueInfoMobility [("visitedCellInfoList", "v1"), (ueInfoGlobal "the PCell", "a"), (ueInfoLocal "the PSCell", "b"), ("visitedPSCellInfoList", "p1")] [("time in the PCell", 60), ("time in the PSCell", 20)]]
    [("mobilityHistoryReport", ueInfoNow), ("mobilityHistoryReport", "v1"), (resumeEntryOf "visitedCellId" ueInfoNow, "a"), (resumeEntryOf "visitedPSCellInfoListReport" ueInfoNow, ueInfoNowPs), (resumeEntryOf "visitedPSCellInfoListReport" ueInfoNow, "p1"), (resumeEntryOf "visitedCellId" ueInfoNowPs, "b")]
    [(resumeEntryOf "timeSpent" ueInfoNow, 60), (resumeEntryOf "timeSpent" ueInfoNowPs, 20)]
  broken := ueInfoReply [("mobilityHistoryReportReq", "true")] [asSecurityOn, supporting "PSCell mobility history information", ueInfoHolds ueInfoMobility [(ueInfoGlobal "the PCell", "a")] [("time in the PCell", 60), ("time without PSCell", 60)]] [("mobilityHistoryReport", ueInfoNow), (resumeEntryOf "visitedCellId" ueInfoNow, "a")] [(resumeEntryOf "timeSpent" ueInfoNow, 60)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoPsCellHistory.watch : Watch ueInfoPsCellHistory where read := rrcDeeds [submission ueInformationResponse]

/-! ## Reports of success, location, flight path -/

/-- When the request has successHO-ReportReq, and VarSuccessHO-Report has successful handover information and lists the RPLMN or the registered SNPN, the answer has the successHO-Report of the variable. In it:
    upInterruptionTimeAtHO only for a DAPS handover in which a PDCP PDU came from the source cell and a PDCP PDU that was no duplicate from the target cell: the time from the arrival of the last one from the source to that of the first such one from the target, for any DRB, measured when this one came; in milliseconds, 1023 if it is longer;
    timeSinceSHR only if the report is about a MobilityFromNRCommand: the time since that command was executed, in seconds, 172800 if it is longer. Otherwise successHO-Report is absent. -/
abbrev ueInfoHoReport : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "successHO-ReportReq"
  demands x := (let own := ueInfoHeld x "VarSuccessHO-Report"
  if setupReportFieldDue x.known "successHO-InfoAvailable" then ueInfoSame x.sent own ["successHO-Report"] && x.sent.has "successHO-Report" &&
    ueInfoCounts x.sent "upInterruptionTimeAtHO of successHO-Report" (if own.says "procedure" "DAPS handover" then ueInfoCapped 1023 (own.number "time from the last PDCP PDU of the source to the first new one of the target") else none) &&
    ueInfoCounts x.sent "timeSinceSHR of successHO-Report" (if own.says "procedure" "MobilityFromNRCommand" then ueInfoCapped ueInfoTwoDays (own.number "time since the MobilityFromNRCommand") else none) && (!own.says "procedure" "MobilityFromNRCommand" || own.has "time since the MobilityFromNRCommand")
  else !x.sent.has "successHO-Report") = true
  respected := ueInfoReply [("successHO-ReportReq", "true")] [asSecurityOn, hasInfoIn "VarSuccessHO-Report", fact "with the RPLMN in plmn-IdentityList of VarSuccessHO-Report", ueInfoHolds "VarSuccessHO-Report" [("successHO-Report", "h"), ("procedure", "DAPS handover")] [("time from the last PDCP PDU of the source to the first new one of the target", 12)]]
    [("successHO-Report", "h")] [("upInterruptionTimeAtHO of successHO-Report", 12)]
  broken := ueInfoReply [("successHO-ReportReq", "true")] [asSecurityOn, hasInfoIn "VarSuccessHO-Report", fact "with the RPLMN in plmn-IdentityList of VarSuccessHO-Report", ueInfoHolds "VarSuccessHO-Report" [("successHO-Report", "h"), ("procedure", "MobilityFromNRCommand")] [("time since the MobilityFromNRCommand", 50)]] [("successHO-Report", "h")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoHoReport.watch : Watch ueInfoHoReport where read := rrcDeeds [submission ueInformationResponse]

/-- When the request has successPSCell-ReportReq, and VarSuccessPSCell-Report has information on a successful PSCell change or addition and lists the RPLMN or the registered SNPN, the answer has the successPSCell-Report of the variable; otherwise this field is absent. -/
abbrev ueInfoPsCellReport : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "successPSCell-ReportReq"
  demands x := if setupReportFieldDue x.known "successPSCell-InfoAvailable" then x.sent.has "successPSCell-Report" ∧ ueInfoSame x.sent (ueInfoHeld x "VarSuccessPSCell-Report") ["successPSCell-Report"] else x.sent.has "successPSCell-Report" = false
  respected := ueInfoReply [("successPSCell-ReportReq", "true")] [asSecurityOn, hasInfoIn "VarSuccessPSCell-Report", fact "with the registered SNPN in snpn-IdentityList of VarSuccessPSCell-Report", ueInfoHolds "VarSuccessPSCell-Report" [("successPSCell-Report", "p")]] [("successPSCell-Report", "p")]
  broken := ueInfoReply [("successPSCell-ReportReq", "true")] [asSecurityOn, hasInfoIn "VarSuccessPSCell-Report", ueInfoHolds "VarSuccessPSCell-Report" [("successPSCell-Report", "p")]] [("successPSCell-Report", "p")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoPsCellReport.watch : Watch ueInfoPsCellReport where read := rrcDeeds [submission ueInformationResponse]

/-- When the request has coarseLocationRequest, the answer has coarseLocationInfo if the UE has such a location, and not otherwise: an Ellipsoid-Point of 37.355 in which the UE has set to 0 as many of the least significant bits of the latitude and of the longitude as it needs so that the accuracy is about 2 km. -/
abbrev ueInfoCoarseLocation : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "coarseLocationRequest"
  demands x := ueInfoIs x.sent "coarseLocationInfo" ((ueInfoHeld x "coarse location").get "location") ∧ (x.sent.has "coarseLocationInfo" → x.sent.says "accuracy of coarseLocationInfo" "about 2 km")
  respected := ueInfoReply [("coarseLocationRequest", "true")] [asSecurityOn] []
  broken := ueInfoReply [("coarseLocationRequest", "true")] [asSecurityOn, ueInfoHolds "coarse location" [("location", "a")]] [("coarseLocationInfo", "a"), ("accuracy of coarseLocationInfo", "about 1 m")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCoarseLocation.watch : Watch ueInfoCoarseLocation where read := rrcDeeds [submission ueInformationResponse]

/-- The waypoints told are some of those held, in the order of the flight path. -/
def ueInfoAlong : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a == b then ueInfoAlong r s else ueInfoAlong (a :: r) s
/-- When the request has flightPathInfoReq and the UE has flight path information, new or updated, the answer has flightPathInfoReport, and not otherwise: a list of waypoints of its flight path, each with its wayPointLocation, at most maxWayPointNumber of the request; it is empty if the UE has no waypoint any more, which tells that the path told before is no longer valid, and only then. If the request has includeTimeStamp, each waypoint of the list has in timeStamp the time when the UE intends to arrive there, if it is available; without it, none has one. -/
abbrev ueInfoFlightPath : Rule ueInfoDeed where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationRequest"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x ∧ x.message.has "flightPathInfoReq"
  demands x := (let own := ueInfoHeld x "flight path"; let path := own.all "waypoint"; let told := x.sent.all "waypoint"
  if x.is setupFlightPath then x.sent.has "flightPathInfoReport" && ueInfoAlong told path && told.isEmpty == path.isEmpty && ((x.message.number "maxWayPointNumber of flightPathInfoReq").all fun n => decide (told.length ≤ n)) &&
    told.all fun w => ueInfoSame x.sent own [resumeEntryOf "wayPointLocation" w] && ueInfoIs x.sent (resumeEntryOf "timeStamp" w) (if x.message.has "includeTimeStamp of flightPathInfoReq" then own.get (resumeEntryOf "timeStamp" w) else none)
  else !x.sent.has "flightPathInfoReport") = true
  respected := ueInfoReply [("flightPathInfoReq", present), ("includeTimeStamp of flightPathInfoReq", "true")] [asSecurityOn, setupFlightPath, ueInfoHolds "flight path" [("waypoint", "w1"), ("wayPointLocation of w1", "a"), ("timeStamp of w1", "t"), ("waypoint", "w2"), ("wayPointLocation of w2", "b")]]
    [("flightPathInfoReport", present), ("waypoint", "w1"), ("wayPointLocation of w1", "a"), ("timeStamp of w1", "t")] [] [("maxWayPointNumber of flightPathInfoReq", 1)]
  broken := ueInfoReply [("flightPathInfoReq", present)] [asSecurityOn, setupFlightPath, ueInfoHolds "flight path" [("waypoint", "w1"), ("waypoint", "w2")]] [("flightPathInfoReport", present), ("waypoint", "w1"), ("waypoint", "w2")] [] [("maxWayPointNumber of flightPathInfoReq", 1)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFlightPath.watch : Watch ueInfoFlightPath where read := rrcDeeds [submission ueInformationResponse]

/-! ## The bearer of the answer, and what is discarded after it -/

/-- Deed: the UE submits the UEInformationResponse that it has just set to lower layers, for transmission on this signalling radio bearer. -/
def ueInfoVia (srb : String) : Act := { verb := "submits UEInformationResponse", name := srb }
/-- The UEInformationResponse that the UE has submitted since the cause. -/
def ueInfoSaid {l : List Act} (x : RrcDeed l) : Option RrcMessage := (x.earlier.reverse.find? fun a => a.verb == (submission "").verb && a.name == ueInformationResponse).map fun a => unpack a.about
def ueInfoBearer (m : RrcMessage) : String := if m.has "logMeasReport" then "SRB2" else if m.has "csi-LogMeasReport" then "SRB6" else "SRB1"
/-- The UE submits UEInformationResponse on SRB2 if it has logMeasReport; if it does not, on SRB6 if it has csi-LogMeasReport; otherwise on SRB1. It uses no other bearer. -/
abbrev ueInfoTakesBearer : Rule (RrcDeed (["SRB1", "SRB2", "SRB6"].map ueInfoVia)) where
  sources := [⟨"38.331", "5.7.10.3"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (ueInfoSaid x).isSome
  demands x := x.done = (ueInfoSaid x).any fun m => ueInfoBearer m == x.deed.name
  respected := siAfterDeeds (gets { name := ueInformationRequest, fields := [("csi-LogMeasReportReq", "true")] } (ueInfoVia "SRB6") [asSecurityOn]) [submitsRrc { name := ueInformationResponse, fields := [("csi-LogMeasReport", present)] }]
  broken := siAfterDeeds (gets { name := ueInformationRequest, fields := [("csi-LogMeasReportReq", "true"), ("logMeasReportReq", "true")] } (ueInfoVia "SRB6") [asSecurityOn]) [submitsRrc { name := ueInformationResponse, fields := [("csi-LogMeasReport", present), ("logMeasReport", present)] }]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoTakesBearer.watch : Watch ueInfoTakesBearer where read := rrcDeeds (["SRB1", "SRB2", "SRB6"].map ueInfoVia)

/-- Cause: lower layers confirm the delivery of UEInformationResponse. -/
def ueInfoDelivered := toldByLower "successful delivery of UEInformationResponse"
/-- What the UE discards once its answer is delivered, each with the part of the answer that makes it do so. -/
def ueInfoDiscards : List (Act × (RrcMessage → Bool)) :=
  [(discarding "VarMeasIdleReport", fun m => m.has "measResultIdleEUTRA" || m.has "measResultIdleNR"), (discarding "ra-ReportList of VarRA-Report", fun m => m.has "ra-ReportList"),
   (discarding "rlf-Report of VarRLF-Report", fun m => m.has "rlf-Report" && !m.says "rlf-Report" "eutra-RLF-Report"), (discarding "rlf-Report of VarRLF-Report of 36.331", fun m => m.says "rlf-Report" "eutra-RLF-Report"),
   (discarding "connEstFailReport of VarConnEstFailReport and of VarConnEstFailReportList", fun m => m.has "connEstFailReport" || m.has "connEstFailReportList"), (discarding "VarSuccessHO-Report", fun m => m.has "successHO-Report"), (discarding "VarSuccessPSCell-Report", fun m => m.has "successPSCell-Report"),
   (discarding "entries of VarLogMeasReport that the message had in logMeasInfoList", fun m => m.has "logMeasReport"),
   (discarding "entries of VarCSI-LogMeasReport that the message had, then each configuration entry and each cell entry left without any", fun m => m.has "csi-LogMeasReport" && !m.has "logMeasReport")]
/-- Once lower layers confirm the delivery of UEInformationResponse, the UE discards what it has reported, for each of these that the message had: VarMeasIdleReport for idle or inactive measurements; the ra-ReportList of VarRA-Report; the rlf-Report of VarRLF-Report, or that of the variable of 36.331 if it came from there; the connEstFailReport of VarConnEstFailReport and of VarConnEstFailReportList; VarSuccessHO-Report; VarSuccessPSCell-Report; the entries of VarLogMeasReport that were in logMeasInfoList; and, in a message on SRB6, the entries of VarCSI-LogMeasReport that were in the message, with the entries of csi-LogMeasInfoConfigList, then those of csi-LogMeasInfoCellList, that this leaves without any.
    It does not discard them on the request itself, before the delivery is confirmed. -/
abbrev ueInfoDiscardsReported : Rule (RrcDeed (ueInfoDiscards.map (·.1))) where
  sources := [⟨"38.331", "5.7.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got ueInformationRequest ∨ (x.after ueInfoDelivered ∧ x.answered.name = ueInformationResponse ∧ ueInfoDiscards.any fun (a, due) => x.deed == a && due x.answered)
  demands x := x.done = x.after ueInfoDelivered
  respected := { (upon ueInfoDelivered (discarding "VarSuccessHO-Report") : RrcDeed (ueInfoDiscards.map (·.1))) with answered := { name := ueInformationResponse, fields := [("successHO-Report", "h")] } }
  broken := gets { name := ueInformationRequest, fields := [("successHO-ReportReq", "true")] } (discarding "VarSuccessHO-Report") [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoDiscardsReported.watch : Watch ueInfoDiscardsReported where read := rrcDeeds (ueInfoDiscards.map (·.1))

end FiveG.NrRrc
