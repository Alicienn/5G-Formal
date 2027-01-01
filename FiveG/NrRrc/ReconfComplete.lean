import FiveG.NrRrc.ReconfReception

/-! What RRCReconfigurationComplete says (38.331 5.3.5.3). The lists in the message are written as in `ResumeComplete.lean`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)

/-- The UE answers an RRCReconfiguration that it carries out. -/
def reconfCompletes {l : List Act} (x : RrcDeed l) : Bool := reconfHeeds x && x.submits rrcReconfigurationComplete && x.done
def reconfHasSync {l : List Act} (x : RrcDeed l) : Bool := reconfSyncs x.message "MCG"
/-- To write a situation shortly: RRCReconfigurationComplete with these fields, in answer to RRCReconfiguration with those. -/
def reconfAnswer {l : List Act} (asked fields : List (String × String)) (known : List Act := []) (values : List (String × String) := []) (way : String := reconfSrb1) : RrcDeed l :=
  siWithValues (reconfAt asked (submitsRrc { name := rrcReconfigurationComplete, fields := fields }) known (way := way)) values

/-! ## Facts on what the UE has to say -/

def reconfScgUplinkCell (c : String) : Act := { verb := "has an uplink in the SCG serving cell", value := c }
def reconfScgSulCell (c : String) : Act := { verb := "has a SUL carrier in the SCG serving cell", value := c }
def reconfUplinkCells {l : List Act} (x : RrcDeed l) (sul : Bool) : List String :=
  resumeListed x.known (if reconfGroup x.message == "SCG" then (if sul then reconfScgSulCell "" else reconfScgUplinkCell "") else if sul then resumeSulCell "" else resumeUplinkCell "")
/-- Facts on an execution: it is one of a subsequent CPAC; it has made the UE select a new sk-Counter value; condExecutionCondPSCell is configured for the PSCell selected. -/
def reconfSubsequent := fact "executing a subsequent CPAC"
def reconfNewSkCounter := fact "with a new sk-Counter value selected by this execution"
def reconfCondPsCell := fact "with condExecutionCondPSCell configured for the selected PSCell"
/-- Stored values of an execution. -/
def reconfSelectedId := "condReconfigId of the selected cell"
def reconfSelectedSk := "selected sk-Counter value"
def reconfSelectedPsCell := "information of the selected PSCell"
def reconfAppliedLtm := "LTM-CandidateId of the applied LTM candidate configuration"
/-- Facts: the UE supports the successful handover report for MCG LTM cell switch; it has sent successHO-InfoAvailable for the current content of VarSuccessHO-Report since it entered the serving cell in RRC_CONNECTED; it has logged entries in VarCSI-LogMeasReport. -/
def reconfLtmSuccessHo := supporting "successful handover report for MCG LTM cell switch"
def reconfSaidSuccessHo := fact "having sent successHO-InfoAvailable for the present VarSuccessHO-Report in this serving cell"
def reconfCsiLogs := hasInfoIn "VarCSI-LogMeasReport" "logged measurement entries"
/-- Fact: this information, named by its field, is not what the UE last reported. -/
def reconfChanged (field : String) : Act := { verb := "has a change since it last reported", name := field }

/-- Facts on the flight path, since the UE last entered RRC_CONNECTED: it has provided none; a waypoint or a time of one that it has not provided is available; one that it has provided is to be removed; a waypoint has moved by more than flightPathUpdateDistanceThr; its time by more than flightPathUpdateTimeThr. -/
def reconfFlightNever := fact "not having provided flight path information since entering RRC_CONNECTED"
def reconfFlightNew := fact "with a waypoint, or a time of one, not provided since entering RRC_CONNECTED"
def reconfFlightGone := fact "with an upcoming waypoint, or a time of one, provided before and now to be removed"
def reconfFlightFar := fact "with a waypoint moved by more than flightPathUpdateDistanceThr"
def reconfFlightLate := fact "with a time of a waypoint changed by more than flightPathUpdateTimeThr"
def reconfFlightDistance := configuredWith "flightPathUpdateDistanceThr"
def reconfFlightTime := configuredWith "flightPathUpdateTimeThr"

/-! ## Two full answers, which the rules share as examples -/

/-- The answer to a reconfiguration with sync of the MCG, applied in an LTM cell switch, by a UE that has something to say in nearly every field. -/
def reconfRich {l : List Act} : RrcDeed l :=
  reconfAnswer [("masterCellGroup", present), (generalWithSync, present), ("reportUplinkTxDirectCurrent", "true"), ("mrdc-SecondaryCellGroupConfig", setupValue), ("mrdc-SecondaryCellGroup", "nr-SCG"), ("needForGapsConfigNR", setupValue), ("needForInterruptionConfigNR", "enabled"),
      ("retainLoggedMeasurements", "true"), ("assisted-SSB-MTC-MG-Config", setupValue), ("csi-ReportConfigToAddModList", "1"), ("csi-ReportConfigToAddModList of 1", "4")]
    [("uplinkTxDirectCurrentList", "0"), ("nr-SCG-Response", rrcReconfigurationComplete), ("appliedLTM-CandidateId", "3"), ("selectedSK-Counter", "9"), ("sigLogMeasConfigAvailable", "true"), ("rlf-InfoAvailable", present), ("csi-LogMeasAvailable", "true"), ("measConfigReportAppLayerAvailable", "true"),
      ("NeedForGapsInfoNR", present), ("intraFreq-needForGap", "0"), ("intraFreq-needForGap of 0", "no-gap"), ("needForInterruptionInfoNR", present), ("intraFreq-needForInterruption", "0"), ("intraFreq-needForInterruption of 0", "no-interruption"), ("flightPathInfoAvailable", "true"),
      ("assisted-SSB-MTC-MG-Report", "2"), ("applicabilityReportList", "1"), ("applicabilityInfoReportList of 1", "4"), ("applicabilityStatus of 1 4", "applicable")]
    [asSecurityOn, reconfByLtm, reconfNewSkCounter, resumeUplinkCell "0", setupSigLogType, timerRuns t330, setupRlfHere, setupRplmnInRlf, reconfCsiLogs, reestAppLayerUnsent, resumeServes "0", setupFlightPath, reconfFlightNever, resumeLocationKnown]
    [(reconfAppliedLtm, "3"), (reconfSelectedSk, "9"), ("intraFreq-needForGap of 0", "no-gap"), ("intraFreq-needForInterruption of 0", "no-interruption"), (resumeClosest, "2"), ("applicabilityStatus of 1 4", "applicable")]
/-- The answer of a UE in NR-DC to a message on SRB3 that only asks for the closest reference locations. -/
def reconfPlain {l : List Act} : RrcDeed l :=
  reconfAnswer [("assisted-SSB-MTC-MG-Config", setupValue)] [("assisted-SSB-MTC-MG-Report", "2"), ("successPSCell-InfoAvailable", "true")]
    [asSecurityOn, generalNrScg, resumeLocationKnown, hasInfoIn "VarSuccessPSCell-Report", fact "with the RPLMN in plmn-IdentityList of VarSuccessPSCell-Report"] [(resumeClosest, "2")] reconfSrb3
/-- For a scenario: what such a situation knows, its cause and its deed. -/
def reconfSaid (x : RrcDeed []) : List (FiveG.Nas.Saying × Act) := siPlain x.cause x.known [x.deed] [] x.values

/-! ## Direct current locations -/

/-- When the configuration of a cell group in RRCReconfiguration has reportUplinkTxDirectCurrent, RRCReconfigurationComplete has uplinkTxDirectCurrentList for each serving cell of this cell group with an uplink, and uplinkDirectCurrentBWP-SUL in it for each one with a SUL carrier; when it has reportUplinkTxDirectCurrentTwoCarrier or reportUplinkTxDirectCurrentMoreCarrier, the list of the same kind, with the locations for the uplink carrier aggregation in the band. Without the request, none of these lists is there. -/
abbrev reconfCompleteTxDc : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := (x.message.has "reportUplinkTxDirectCurrent" = false ∨ ((reconfUplinkCells x false).all (fun c => (x.sent.all "uplinkTxDirectCurrentList").contains c) ∧ (reconfUplinkCells x true).all fun c => (x.sent.all "uplinkDirectCurrentBWP-SUL").contains c)) ∧
    (x.sent.has "uplinkTxDirectCurrentList" = false ∨ x.message.has "reportUplinkTxDirectCurrent") ∧
    x.sent.has "uplinkTxDirectCurrentTwoCarrierList" = x.message.has "reportUplinkTxDirectCurrentTwoCarrier" ∧ x.sent.has "uplinkTxDirectCurrentMoreCarrierList" = x.message.has "reportUplinkTxDirectCurrentMoreCarrier"
  respected := reconfRich
  broken := reconfAnswer [("secondaryCellGroup", present), ("reportUplinkTxDirectCurrent", "true")] [("uplinkTxDirectCurrentList", "0")] [reconfScgUplinkCell "0", reconfScgUplinkCell "1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteTxDc.watch : Watch reconfCompleteTxDc where read := rrcDeeds [submission rrcReconfigurationComplete]

/-! ## The secondary cell group and the executions -/

/-- When mrdc-SecondaryCellGroup is set to eutra-SCG, RRCReconfigurationComplete has in eutra-SCG-Response the E-UTRA RRCConnectionReconfigurationComplete; when it is set to nr-SCG, it has in nr-SCG-Response the RRCReconfigurationComplete of the SCG; neither response without its kind of SCG. -/
abbrev reconfCompleteScg : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := resumeScgResponses.all fun (f, kind, m) => if reconfScgIs kind (x.retag []) then x.sent.get f == some m else !x.sent.has f
  respected := reconfRich
  broken := reconfAnswer [("mrdc-SecondaryCellGroupConfig", setupValue), ("mrdc-SecondaryCellGroup", "nr-SCG")] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteScg.watch : Watch reconfCompleteScg where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- The fields on an execution, each with the stored value that it has and the condition under which it is there. -/
def reconfExecutionFields : List (String × String × SiCase) :=
  [("selectedCondRRCReconfig", reconfSelectedId, fun x => reconfScgIs "nr-SCG" x && x.is reconfByCond && !reconfHasSync x),
   ("selectedSK-Counter", reconfSelectedSk, fun x => x.is reconfNewSkCounter && ((reconfScgIs "nr-SCG" x && x.is reconfByCond && x.is reconfSubsequent && !reconfHasSync x) || (x.is reconfByLtm && reconfWay x == reconfSrb1))),
   ("selectedPSCellForCHO-WithSCG", reconfSelectedPsCell, fun x => reconfScgIs "nr-SCG" x && x.is reconfByCond && x.is reconfCondPsCell), ("appliedLTM-CandidateId", reconfAppliedLtm, fun x => x.is reconfByLtm)]
/-- RRCReconfigurationComplete has each of these fields, with its value, when its condition holds, and not without it.
    In answer to a message with nr-SCG applied because a conditional reconfiguration is executed: selectedCondRRCReconfig, the condReconfigId of the selected cell, if masterCellGroup has no reconfigurationWithSync, and then selectedSK-Counter, if the execution of a subsequent CPAC made the UE select a new value; selectedPSCellForCHO-WithSCG, the information of the selected PSCell, if condExecutionCondPSCell is configured for it.
    In answer to a message applied in an LTM cell switch: appliedLTM-CandidateId, the identity of the candidate applied; and, if the message came on SRB1 but not in nr-SCG, selectedSK-Counter, if the switch made the UE select a new value. -/
abbrev reconfCompleteExecution : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := reconfExecutionFields.all fun (f, v, c) => if c (x.retag []) then (x.sent.get f).isSome && x.sent.get f == x.value v else !x.sent.has f
  respected := reconfRich
  broken := reconfAnswer [("masterCellGroup", present)] [] [reconfByLtm] [(reconfAppliedLtm, "3")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteExecution.watch : Watch reconfCompleteExecution where read := rrcDeeds [submission rrcReconfigurationComplete]

/-! ## Logs and reports -/

/-- In answer to a reconfiguration with sync of the MCG, RRCReconfigurationComplete has logMeasAvailable when the UE has logged measurements for NR and VarLogMeasReport lists the RPLMN or the registered SNPN, with logMeasAvailableBT and logMeasAvailableWLAN when these include Bluetooth or WLAN results. When a sigLoggedMeasType is stored for NR, or for LTE by a UE with the inter-RAT override protection, sigLogMeasConfigAvailable is true while T330 runs, and false otherwise if the UE has logged measurements of NR or LTE. -/
abbrev reconfCompleteLogs : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x ∧ reconfHasSync x
  demands x := ["logMeasAvailable", "logMeasAvailableBT", "logMeasAvailableWLAN"].all (fun f => x.sent.has f == setupLogFieldDue x.known f) ∧ x.sent.get "sigLogMeasConfigAvailable" = setupSigLogValue x
  respected := reconfRich
  broken := reconfAnswer [("masterCellGroup", present), (generalWithSync, present)] [("sigLogMeasConfigAvailable", "false")] [asSecurityOn, setupSigLogType, timerRuns t330]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteLogs.watch : Watch reconfCompleteLogs where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- The fields that say that the UE has a report, each with the condition under which it is there. -/
def reconfReportFields : List (String × SiCase) :=
  [("connEstFailInfoAvailable", fun x => reconfHasSync x && setupAvailabilityDue x.known "connEstFailInfoAvailable"), ("rlf-InfoAvailable", fun x => reconfHasSync x && setupReportFieldDue x.known "rlf-InfoAvailable"),
   ("successHO-InfoAvailable", fun x => setupReportFieldDue x.known "successHO-InfoAvailable" && (reconfHasSync x || (reconfWay x == reconfSrb1 && x.is reconfLtmSuccessHo && x.isNot reconfSaidSuccessHo))),
   ("successPSCell-InfoAvailable", fun x => setupReportFieldDue x.known "successPSCell-InfoAvailable" && (reconfHasSync x || (reconfWay x == reconfSrb3 && reconfInNrDc x))),
   ("csi-LogMeasAvailable", fun x => reconfHasSync x && x.message.has "retainLoggedMeasurements" && x.is reconfCsiLogs)]
/-- RRCReconfigurationComplete has each of these fields when its condition holds, and not without it.
    In answer to a reconfiguration with sync of the MCG: connEstFailInfoAvailable, for failure information of establishment or resume of the RPLMN or the registered SNPN; rlf-InfoAvailable, when VarRLF-Report has information for one of them, or that of 36.331 for the RPLMN if the UE can report RLF across RATs; successHO-InfoAvailable and successPSCell-InfoAvailable, when the variable of that report has information for one of them; csi-LogMeasAvailable, when the message has retainLoggedMeasurements and VarCSI-LogMeasReport has entries.
    Without such a sync too: successHO-InfoAvailable, in answer to a message on SRB1 that is in no other, by a UE that supports this report for MCG LTM cell switches and has not yet said so in this serving cell for the present report; successPSCell-InfoAvailable, in NR-DC, in answer to a message on SRB3 that is in no DLInformationTransferMRDC. -/
abbrev reconfCompleteReports : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := reconfReportFields.all fun (f, c) => x.sent.has f == c (x.retag [])
  respected := reconfRich
  broken := reconfAnswer [] [] [generalNrScg, hasInfoIn "VarSuccessPSCell-Report", fact "with the RPLMN in plmn-IdentityList of VarSuccessPSCell-Report"] (way := reconfSrb3)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteReports.watch : Watch reconfCompleteReports where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- Without a reconfiguration with sync of the MCG, RRCReconfigurationComplete does not say that logged measurements are available. -/
abbrev reconfCompleteLogsOnlyOnSync : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x ∧ reconfHasSync x = false
  demands x := ["logMeasAvailable", "logMeasAvailableBT", "logMeasAvailableWLAN", "sigLogMeasConfigAvailable"].all fun f => !x.sent.has f
  respected := reconfPlain
  broken := reconfAnswer [] [("logMeasAvailable", "true")] [setupNrLogs, setupLogsForNetwork]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteLogsOnlyOnSync.watch : Watch reconfCompleteLogsOnlyOnSync where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- On a reconfiguration with sync of the MCG without retainLoggedMeasurements, the UE discards the entries logged in VarCSI-LogMeasReport, with those on their configuration and cell, if there are any; with that field, or without such a sync, it keeps them. -/
abbrev reconfDropsCsiLogs : Rule (RrcDeed [discardsCsiLogs]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.is reconfCsiLogs ∧ (reconfFull x = false ∨ (reconfHasSync x && !x.message.has "retainLoggedMeasurements") = true)
  demands x := x.done = (reconfHasSync x && !x.message.has "retainLoggedMeasurements")
  respected := reconfAt [("masterCellGroup", present), (generalWithSync, present)] discardsCsiLogs [asSecurityOn, reconfCsiLogs]
  broken := reconfAt [("masterCellGroup", present), (generalWithSync, present), ("retainLoggedMeasurements", "true")] discardsCsiLogs [asSecurityOn, reconfCsiLogs]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfDropsCsiLogs.watch : Watch reconfDropsCsiLogs where read := rrcDeeds [discardsCsiLogs]

/-- RRCReconfigurationComplete has measConfigReportAppLayerAvailable when the UE still stores an application layer measurement configuration with appLayerIdleInactiveConfig that it has not successfully transmitted since it entered RRC_CONNECTED, and not otherwise. -/
abbrev reconfCompleteAppLayer : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := x.sent.has "measConfigReportAppLayerAvailable" = (x.is reestAppLayerUnsent && !x.didEarlier appLayerReleaseWithVariables)
  respected := reconfRich
  broken := reconfAnswer [] [] [reestAppLayerUnsent]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteAppLayer.watch : Watch reconfCompleteAppLayer where read := rrcDeeds [submission rrcReconfigurationComplete]

/-! ## Requirements on gaps and interruptions -/

/-- The UE has to give this information on gaps: it takes itself as configured to provide it, by the message or by an earlier one. -/
def reconfProvides {l : List Act} (x : RrcDeed l) (what : String) : Bool := reconfProvisions.any fun (f, w) => w == what && (if x.message.has f then x.message.says f setupValue else x.is (configuredWith w))
/-- After the message, needForInterruptionConfigNR is enabled. -/
def reconfInterruption {l : List Act} (x : RrcDeed l) : Bool := if x.message.has "needForInterruptionConfigNR" then x.message.says "needForInterruptionConfigNR" "enabled" else x.is resumeInterruptionOn
/-- The information of this kind goes into this answer. -/
def reconfGapDue {l : List Act} (x : RrcDeed l) (what field : String) : Bool :=
  reconfWay x == reconfSrb1 && reconfProvides x what && (x.is (reconfChanged field) || reconfProvisions.any (fun (f, w) => w == what && x.message.has f) ||
    (what == resumeGapsNr && (x.message.says "needForInterruptionConfigNR" "enabled" || (reconfInterruption x && x.is (reconfChanged "needForInterruptionInfoNR")))))

/-- In answer to an RRCReconfiguration on SRB1 that is in no other message, a UE configured to provide its gap requirements for NR bands, its gap and NCSG requirements for NR bands, or those for E-UTRA bands, includes the information of that kind when the message has the field that configures it, or when this information is not what it last reported; the first kind also when the message enables needForInterruptionConfigNR, or when this one is enabled and the interruption requirements are not what it last reported. It does not include it in other cases.
    The two kinds of NR have one entry for intra-frequency measurement on each NR serving cell; all three have one entry for each supported band of that RAT, or, when the filter of requested bands of that kind is configured, for each supported band that is in the filter; each entry has the requirement that the UE has there. -/
abbrev reconfCompleteGaps : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := resumeGapKinds.all fun (what, field, intra, inter, rat, filter) => if reconfGapDue x what field then x.sent.has field && (intra.all fun i => resumeListRight x i (resumeListed x.known (resumeServes ""))) && resumeListRight x inter (resumeBandsDue x.known rat filter) else !x.sent.has field
  respected := reconfRich
  broken := reconfAnswer [] [] [configuredWith resumeGapsNr, reconfChanged "NeedForGapsInfoNR"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteGaps.watch : Watch reconfCompleteGaps where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- When the UE includes NeedForGapsInfoNR and needForInterruptionConfigNR is enabled, it includes needForInterruptionInfoNR, with two lists that have the same number of entries in the same order as the lists of gap requirements for serving cells and for bands; an entry has interruptionIndication, with the interruption requirement, if the corresponding gap requirement is no-gap. Without that, needForInterruptionInfoNR is not there. -/
abbrev reconfCompleteInterruption : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := if reconfGapDue x resumeGapsNr "NeedForGapsInfoNR" && reconfInterruption x then
    x.sent.has "needForInterruptionInfoNR" && resumeInterruptionLists.all fun (own, gap) => x.sent.all own == x.sent.all gap && (x.sent.all gap).all fun e => x.sent.get (resumeEntryOf gap e) != some "no-gap" || ((x.sent.get (resumeEntryOf own e)).isSome && x.sent.get (resumeEntryOf own e) == x.value (resumeEntryOf own e))
    else !x.sent.has "needForInterruptionInfoNR"
  respected := reconfRich
  broken := reconfAnswer [] [("NeedForGapsInfoNR", present)] [configuredWith resumeGapsNr, resumeInterruptionOn, reconfChanged "needForInterruptionInfoNR"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteInterruption.watch : Watch reconfCompleteInterruption where read := rrcDeeds [submission rrcReconfigurationComplete]

/-! ## Flight path, reference locations, applicability -/

def reconfFlightDue {l : List Act} (x : RrcDeed l) : Bool :=
  x.is setupFlightPath && (x.is reconfFlightNever || x.is reconfFlightNew || x.is reconfFlightGone || (x.is reconfFlightDistance && x.is reconfFlightFar) || (x.is reconfFlightTime && x.is reconfFlightLate))
/-- RRCReconfigurationComplete has flightPathInfoAvailable when the UE has flight path information and, since it entered RRC_CONNECTED, has provided none, or has a waypoint or a time that it has not provided, or has to remove one that it has provided, or has a waypoint moved by more than flightPathUpdateDistanceThr or a time changed by more than flightPathUpdateTimeThr, where that threshold is configured. Otherwise it does not have it; but where neither threshold is configured, a UE with flight path information is free. -/
abbrev reconfCompleteFlightPath : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x ∧ (reconfFlightDue x = true ∨ x.isNot setupFlightPath ∨ x.is reconfFlightDistance ∨ x.is reconfFlightTime)
  demands x := x.sent.has "flightPathInfoAvailable" = reconfFlightDue x
  respected := reconfRich
  broken := reconfAnswer [] [] [setupFlightPath, reconfFlightDistance, reconfFlightFar]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteFlightPath.watch : Watch reconfCompleteFlightPath where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- When this RRCReconfiguration configures the UE to provide the closest reference locations for assisted SMTC and measurement gaps, and location information is available, RRCReconfigurationComplete has assisted-SSB-MTC-MG-Report with the reference locations closest to the UE, as closestLocsToReport determines them. -/
abbrev reconfCompleteLocations : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x ∧ x.message.says "assisted-SSB-MTC-MG-Config" setupValue ∧ x.is resumeLocationKnown
  demands x := (x.sent.get "assisted-SSB-MTC-MG-Report").isSome ∧ x.sent.get "assisted-SSB-MTC-MG-Report" = x.value resumeClosest
  respected := reconfRich
  broken := reconfAnswer [("assisted-SSB-MTC-MG-Config", setupValue)] [] [resumeLocationKnown] [(resumeClosest, "2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteLocations.watch : Watch reconfCompleteLocations where read := rrcDeeds [submission rrcReconfigurationComplete]

/-! The configurations whose applicability the UE reports. A CSI-ReportConfig is named by its reportConfigId, an ApplicabilitySetConfigCSI by `reconfSet` of its identity.
The message has those that it adds or modifies in `csi-ReportConfigToAddModList` and `applicabilityConfigToAddModList`: once for each serving cell, and `… of 1` for each one in the serving cell 1. A CSI-ReportConfig there counts as one for prediction unless `reconfNoPrediction` says that it is not. -/
def reconfSet (id : String) : String := "set " ++ id
def reconfPredictLists : List String := ["csi-ReportConfigToAddModList", "applicabilityConfigToAddModList"]
/-- Fact: this CSI-ReportConfig, as the UE has it after the message, has neither csi-InferencePrediction nor configurationForBM-PredictionAndDataCollection with a reportQuantity-r19 of p-CRI, p-SSB-Index, p-CRI-RSRP or p-SSB-Index-RSRP. -/
def reconfNoPrediction (cell id : String) : Act := { verb := "has without any prediction to report the CSI-ReportConfig of the serving cell", name := cell, value := id }
/-- Facts: the UE stores this ApplicabilitySetConfigCSI for the serving cell; the prediction of this CSI-ReportConfig is asked for only by configurationForBM-PredictionAndDataCollection, without csi-InferencePrediction; the applicability status of this one has changed since the last message with applicabilityReportList. -/
def reconfHasSet (cell id : String) : Act := { verb := "stores the ApplicabilitySetConfigCSI of the serving cell", name := cell, value := reconfSet id }
def reconfBmOnly (cell id : String) : Act := { verb := "has without csi-InferencePrediction the CSI-ReportConfig of the serving cell", name := cell, value := id }
def reconfStatusChanged (cell id : String) : Act := { verb := "has a changed applicability status in the serving cell", name := cell, value := id }
def reconfBmDisabled := "disableApplicabilityCSI-ReportConfig"
/-- The pairs of a serving cell and a configuration that the answer reports: those of the message, and those configured whose status has changed; while disableApplicabilityCSI-ReportConfig is configured, without those that only configurationForBM-PredictionAndDataCollection asks for; never a CSI-ReportConfig that is not for prediction. -/
def reconfApplicable {l : List Act} (x : RrcDeed l) : List (String × String) :=
  let here := reconfPredictLists.flatMap fun f => (x.message.all f).flatMap fun c => (x.message.all (resumeEntryOf f c)).map fun id => (c, id)
  let stored := (x.known.filter fun a => (a.verb == (resumePredicts "" "").verb || a.verb == (reconfHasSet "" "").verb) && x.is (reconfStatusChanged a.name a.value)).map fun a => (a.name, a.value)
  (here ++ stored.filter fun p => !here.contains p).filter fun (c, id) => x.isNot (reconfNoPrediction c id) && !((x.message.has reconfBmDisabled || x.is (configuredWith reconfBmDisabled)) && x.is (reconfBmOnly c id))
def reconfApplicabilityRight {l : List Act} (x : RrcDeed l) : Bool :=
  let due := reconfApplicable x
  (due.all fun (c, id) => ((x.sent.all "applicabilityReportList").filter (· == c)).length == 1 && ((x.sent.all (resumeEntryOf "applicabilityInfoReportList" c)).filter (· == id)).length == 1 &&
    (x.sent.get (resumeStatusOf c id)).isSome && x.sent.get (resumeStatusOf c id) == x.value (resumeStatusOf c id) &&
    x.sent.has (resumeEntryOf "releaseConfigurationPreference" (c ++ " " ++ id)) == (x.sent.get (resumeStatusOf c id) == some "inapplicable" && x.is (resumePrefersRelease c id))) &&
  ((x.sent.all "applicabilityReportList").all fun c => (due.map (·.1)).contains c && (x.sent.all (resumeEntryOf "applicabilityInfoReportList" c)).all fun id => due.contains (c, id))
/-- RRCReconfigurationComplete reports in applicabilityReportList each CSI-ReportConfig for prediction and each ApplicabilitySetConfigCSI that the message adds or modifies, or that the UE has and whose applicability status has changed since the last message with that list. A CSI-ReportConfig for prediction is one with csi-InferencePrediction, or, unless disableApplicabilityCSI-ReportConfig is configured, one with configurationForBM-PredictionAndDataCollection and a reportQuantity-r19 of p-CRI, p-SSB-Index, p-CRI-RSRP or p-SSB-Index-RSRP.
    The list has one entry, with applicabilityCellId, for each serving cell that has one of them, and in it one entry for each, with its reportConfigId or its applicabilitySetConfigId, and its applicability status, with releaseConfigurationPreference if that is inapplicable and the UE prefers its release. There is no entry for another cell or configuration, such as a CSI-ReportConfig of the message that is not for prediction. -/
abbrev reconfCompleteApplicability : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := reconfApplicabilityRight x
  respected := reconfRich
  broken := reconfAnswer [("csi-ReportConfigToAddModList", "1"), ("csi-ReportConfigToAddModList of 1", "4")] [("applicabilityReportList", "1"), ("applicabilityInfoReportList of 1", "4"), (resumeStatusOf "1" "4", "applicable")] [reconfNoPrediction "1" "4"] [(resumeStatusOf "1" "4", "applicable")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompleteApplicability.watch : Watch reconfCompleteApplicability where read := rrcDeeds [submission rrcReconfigurationComplete]

/-! ## The subject -/

/-- A UE with logs and reports changes cell by an LTM cell switch, then by a handover that makes it drop its CSI logs; a UE in NR-DC answers on SRB3. -/
def reconfCompleteScenario : List Event := siCourse
  [reconfSaid reconfRich ++ reconfTurn (receivesRrc (reconfMsg [("masterCellGroup", present), (generalWithSync, present)])) [] [[(discardsCsiLogs, siAlways)]],
   reconfSaid reconfPlain]
def reconfCompleteSubject : Subject where
  title := "What RRCReconfigurationComplete says"
  members := [⟨reconfCompleteTxDc.watch⟩, ⟨reconfCompleteScg.watch⟩, ⟨reconfCompleteExecution.watch⟩, ⟨reconfCompleteLogs.watch⟩, ⟨reconfCompleteReports.watch⟩, ⟨reconfCompleteLogsOnlyOnSync.watch⟩, ⟨reconfDropsCsiLogs.watch⟩, ⟨reconfCompleteAppLayer.watch⟩,
    ⟨reconfCompleteGaps.watch⟩, ⟨reconfCompleteInterruption.watch⟩, ⟨reconfCompleteFlightPath.watch⟩, ⟨reconfCompleteLocations.watch⟩, ⟨reconfCompleteApplicability.watch⟩]
  scenario := reconfCompleteScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
