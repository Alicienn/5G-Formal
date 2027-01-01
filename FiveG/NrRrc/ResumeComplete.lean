import FiveG.NrRrc.ResumeReception

/-! What RRCResumeComplete says (38.331 5.3.13.4).

Lists in the message: a field stands once for each entry, in the order of the entries, and its value says what the entry is about; the content of an entry is a field named after the list and this value. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops)
open FiveG.NrIdle (inRrc)
open FiveG.Gtpu (pack unpack)

def resumeCompletes {l : List Act} (x : RrcDeed l) : Bool := x.got rrcResume && x.submits rrcResumeComplete && x.done
/-- To write a situation shortly: RRCResumeComplete with these fields, in answer to RRCResume with those. -/
def resumeAnswer {l : List Act} (asked : List (String × String)) (fields : List (String × String)) (known : List Act := []) : RrcDeed l :=
  gets { name := rrcResume, fields := asked } (submitsRrc { name := rrcResumeComplete, fields := fields }) known

def resumeNasGiven := givenByUpper "NAS PDU"
def resumePlmnGiven := givenByUpper "PLMN"
def resumeCagAccess := fact "allowed or instructed to access the PLMN through a cell broadcasting a CAG ID"
/-- RRCResumeComplete has the NAS message that upper layers give, in dedicatedNAS-Message, and when they give a PLMN a selectedPLMN-Identity: from npn-IdentityInfoList if the UE may or must access this PLMN through a cell that broadcasts a CAG ID, else from plmn-IdentityInfoList. -/
abbrev resumeCompleteNas : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := (x.isNot resumeNasGiven ∨ x.sent.has "dedicatedNAS-Message") ∧ (x.isNot resumePlmnGiven ∨ x.sent.get "selectedPLMN-Identity" = some (if x.is resumeCagAccess then "npn-IdentityInfoList" else "plmn-IdentityInfoList"))
  respected := resumeAnswer [] [("selectedPLMN-Identity", "plmn-IdentityInfoList")] [resumePlmnGiven]
  broken := resumeAnswer [] [("selectedPLMN-Identity", "plmn-IdentityInfoList")] [resumePlmnGiven, resumeCagAccess]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteNas.watch : Watch resumeCompleteNas where read := rrcDeeds [submission rrcResumeComplete]

/-- Facts: this MCG serving cell has an uplink; it is configured with a SUL carrier. -/
def resumeUplinkCell (c : String) : Act := { verb := "has an uplink in the MCG serving cell", value := c }
def resumeSulCell (c : String) : Act := { verb := "has a SUL carrier in the MCG serving cell", value := c }
def resumeListed (known : List Act) (a : Act) : List String := (known.filter fun b => b.verb == a.verb && b.name == a.name).map (·.value)
/-- When the masterCellGroup of RRCResume has reportUplinkTxDirectCurrent, RRCResumeComplete has uplinkTxDirectCurrentList for each MCG serving cell with an uplink, and uplinkDirectCurrentBWP-SUL in it for each one with a SUL carrier; when it has reportUplinkTxDirectCurrentTwoCarrier or reportUplinkTxDirectCurrentMoreCarrier, the list of the same kind, with the locations for the uplink carrier aggregation of the MCG. -/
abbrev resumeCompleteTxDc : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := (x.message.has "reportUplinkTxDirectCurrent" = false ∨ ((resumeListed x.known (resumeUplinkCell "")).all (fun c => (x.sent.all "uplinkTxDirectCurrentList").contains c) ∧ (resumeListed x.known (resumeSulCell "")).all fun c => (x.sent.all "uplinkDirectCurrentBWP-SUL").contains c)) ∧
    (x.message.has "reportUplinkTxDirectCurrentTwoCarrier" = false ∨ x.sent.has "uplinkTxDirectCurrentTwoCarrierList") ∧ (x.message.has "reportUplinkTxDirectCurrentMoreCarrier" = false ∨ x.sent.has "uplinkTxDirectCurrentMoreCarrierList")
  respected := resumeAnswer [("reportUplinkTxDirectCurrent", "true")] [("uplinkTxDirectCurrentList", "0"), ("uplinkTxDirectCurrentList", "1")] [resumeUplinkCell "0", resumeUplinkCell "1"]
  broken := resumeAnswer [("reportUplinkTxDirectCurrent", "true")] [("uplinkTxDirectCurrentList", "0")] [resumeUplinkCell "0", resumeUplinkCell "1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteTxDc.watch : Watch resumeCompleteTxDc where read := rrcDeeds [submission rrcResumeComplete]

/-! ## Measurements made in RRC_IDLE or RRC_INACTIVE -/

def resumeNrIdleResults := hasInfoIn "VarMeasIdleReport" "NR idle/inactive measurements of cells other than the PCell"
def resumeEutraIdleResults := hasInfoIn "VarMeasIdleReport" "E-UTRA idle/inactive measurements"
def resumeIdleDuration := configuredWith "measIdleValidityDuration in VarEnhMeasIdleConfig"
/-- Stored values: the results in VarMeasIdleReport, those of them that are valid, and the two durations of validity. -/
def resumeIdleStored (rat : String) : String := "measReportIdle" ++ rat ++ " of VarMeasIdleReport"
def resumeIdleValid (rat : String) : String := "valid results of measReportIdle" ++ rat ++ " of VarMeasIdleReport"
def resumeIdleDurationValue := "measIdleValidityDuration of VarEnhMeasIdleConfig"
def resumeHasIdleResults {l : List Act} (x : RrcDeed l) : Bool := x.is resumeNrIdleResults || x.is resumeEutraIdleResults
def resumeIdleAsked {l : List Act} (x : RrcDeed l) (m : RrcMessage) : Bool := resumeHasIdleResults x && m.has "idleModeMeasurementReq"
def resumeIdleValidated {l : List Act} (x : RrcDeed l) : Bool := x.message.has "validatedMeasurementsReq" && x.is resumeIdleDuration
/-- The field has this stored value if there is one, with the status of validity beside it where it is asked for. -/
def resumeResultRight {l : List Act} (x : RrcDeed l) (field stored : String) (status : Option String) : Bool :=
  (x.value stored).isNone || (x.sent.get field == x.value stored && (status.all fun d => (x.value d).isSome && x.sent.get ("validityStatus of " ++ field) == x.value d))

/-- When RRCResume has idleModeMeasurementReq and VarMeasIdleReport has measurements of cells other than the PCell, RRCResumeComplete has the results available there, in measResultIdleEUTRA and measResultIdleNR. If the message also has validatedMeasurementsReq and VarEnhMeasIdleConfig has measIdleValidityDuration, these are the valid results, each with a validityStatus equal to that duration. -/
abbrev resumeCompleteIdleResults : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x ∧ resumeIdleAsked x x.message
  demands x := ["EUTRA", "NR"].all fun rat => if resumeIdleValidated x then resumeResultRight x ("measResultIdle" ++ rat) (resumeIdleValid rat) (some resumeIdleDurationValue) else resumeResultRight x ("measResultIdle" ++ rat) (resumeIdleStored rat) none
  respected := siWithValues (resumeAnswer [("idleModeMeasurementReq", "true")] [("measResultIdleNR", "m1")] [resumeNrIdleResults]) [("measReportIdleNR of VarMeasIdleReport", "m1")]
  broken := siWithValues (resumeAnswer [("idleModeMeasurementReq", "true"), ("validatedMeasurementsReq", "true")] [("measResultIdleNR", "m1")] [resumeNrIdleResults, resumeIdleDuration]) [("valid results of measReportIdleNR of VarMeasIdleReport", "m1"), (resumeIdleDurationValue, "s10")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteIdleResults.watch : Watch resumeCompleteIdleResults where read := rrcDeeds [submission rrcResumeComplete]

def resumeForgetsDuration := discarding "measIdleValidityDuration in VarEnhMeasIdleConfig"
/-- On RRCResume the UE removes measIdleValidityDuration from VarEnhMeasIdleConfig, if it is stored there, when the message has idleModeMeasurementReq and VarMeasIdleReport has measurements of cells other than the PCell, and only then. -/
abbrev resumeRemovesDuration : Rule (RrcDeed [resumeForgetsDuration]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeHeeds x
  demands x := x.done = (resumeIdleAsked x x.message && x.is resumeIdleDuration)
  respected := gets { name := rrcResume, fields := [("idleModeMeasurementReq", "true")] } resumeForgetsDuration [resumeNrIdleResults, resumeIdleDuration]
  broken := gets { name := rrcResume } resumeForgetsDuration [resumeNrIdleResults, resumeIdleDuration]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeRemovesDuration.watch : Watch resumeRemovesDuration where read := rrcDeeds [resumeForgetsDuration]

def resumeDelivered := toldByLower "successful delivery of RRCResumeComplete"
def resumeForgetsIdleReport := discarding "VarMeasIdleReport"
/-- The UE discards VarMeasIdleReport once lower layers confirm the delivery of RRCResumeComplete, if the RRCResume that it answered had idleModeMeasurementReq and the variable has measurements of cells other than the PCell; not without these conditions, nor on RRCResume itself, before the delivery. -/
abbrev resumeDropsIdleReport : Rule (RrcDeed [resumeForgetsIdleReport]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after resumeDelivered ∨ resumeHeeds x
  demands x := x.done = (x.after resumeDelivered && x.pending.name == rrcResume && resumeIdleAsked x x.pending)
  respected := gets { name := rrcResume, fields := [("idleModeMeasurementReq", "true")] } resumeForgetsIdleReport [resumeNrIdleResults] (done := false)
  broken := gets { name := rrcResume, fields := [("idleModeMeasurementReq", "true")] } resumeForgetsIdleReport [resumeNrIdleResults]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeDropsIdleReport.watch : Watch resumeDropsIdleReport where read := rrcDeeds [resumeForgetsIdleReport]

def resumeCarrierList := hasInfoIn "VarMeasReselectionConfig" "measReselectionCarrierListNR"
def resumeReselectionDuration := configuredWith "measReselectionValidityDuration in VarMeasReselectionConfig"
def resumeReselectionDurationValue := "measReselectionValidityDuration of VarMeasReselectionConfig"
/-- Stored value: the NR results of cell re-selection, all or the valid ones, all or those of the frequencies of measReselectionCarrierListNR. -/
def resumeReselectionStored (valid listed : Bool) : String :=
  (if valid then "valid " else "") ++ "NR measurement results of cell re-selection" ++ (if listed then " for the frequencies of measReselectionCarrierListNR" else "")
/-- When RRCResume has reselectionMeasurementReq, RRCResumeComplete has in measResultReselectionNR the NR results of cell re-selection that the UE has: only for the frequencies of measReselectionCarrierListNR when VarMeasReselectionConfig has that list. If the message also has validatedMeasurementsReq and the variable has measReselectionValidityDuration, these are the valid results, with a validityStatus equal to that duration. -/
abbrev resumeCompleteReselection : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x ∧ x.message.has "reselectionMeasurementReq"
  demands x := if x.message.has "validatedMeasurementsReq" && x.is resumeReselectionDuration then resumeResultRight x "measResultReselectionNR" (resumeReselectionStored true (x.is resumeCarrierList)) (some resumeReselectionDurationValue)
    else resumeResultRight x "measResultReselectionNR" (resumeReselectionStored false (x.is resumeCarrierList)) none
  respected := siWithValues (resumeAnswer [("reselectionMeasurementReq", "true")] [("measResultReselectionNR", "m1")]) [("NR measurement results of cell re-selection", "m1")]
  broken := siWithValues (resumeAnswer [("reselectionMeasurementReq", "true")] []) [("NR measurement results of cell re-selection", "m1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteReselection.watch : Watch resumeCompleteReselection where read := rrcDeeds [submission rrcResumeComplete]

/-- The fields by which the UE only says that it has measurements, each with the request that makes it give them instead. -/
def resumeMeasAvailable : List (String × String) := [("idleMeasAvailable", "idleModeMeasurementReq"), ("reselectionMeasAvailable", "reselectionMeasurementReq")]
/-- Without idleModeMeasurementReq in RRCResume, RRCResumeComplete has idleMeasAvailable when SIB1 has idleModeMeasurementsNR and the UE has NR measurements of cells other than the PCell, or SIB1 has idleModeMeasurementsEUTRA and it has E-UTRA ones. Without reselectionMeasurementReq, it has reselectionMeasAvailable when SIB1 has reselectionMeasurementsNR and the UE has NR re-selection measurements, for a frequency of measReselectionCarrierListNR if that list is stored. With the request, or when the condition fails, the field is not there. -/
abbrev resumeCompleteMeasAvailable : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := resumeMeasAvailable.all fun (f, request) => x.sent.has f == (!x.message.has request && setupAvailabilityDue x.known f)
  respected := resumeAnswer [] [("idleMeasAvailable", "true")] [sibHas "SIB1" "idleModeMeasurementsNR", resumeNrIdleResults]
  broken := resumeAnswer [("idleModeMeasurementReq", "true")] [("idleMeasAvailable", "true")] [sibHas "SIB1" "idleModeMeasurementsNR", resumeNrIdleResults]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteMeasAvailable.watch : Watch resumeCompleteMeasAvailable where read := rrcDeeds [submission rrcResumeComplete]

/-! ## Answers of the secondary cell group, and what the UE has to report -/

/-- Each response with the kind of secondary cell group that asks for it and the message in it. -/
def resumeScgResponses : List (String × String × String) := [("eutra-SCG-Response", "eutra-SCG", "RRCConnectionReconfigurationComplete"), ("nr-SCG-Response", "nr-SCG", rrcReconfigurationComplete)]
/-- When RRCResume has mrdc-SecondaryCellGroup set to eutra-SCG, RRCResumeComplete has in eutra-SCG-Response the E-UTRA RRCConnectionReconfigurationComplete; when it is set to nr-SCG, it has in nr-SCG-Response the RRCReconfigurationComplete of the SCG. -/
abbrev resumeCompleteScg : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := resumeScgResponses.all fun (f, kind, m) => !x.message.says "mrdc-SecondaryCellGroup" kind || x.sent.get f == some m
  respected := resumeAnswer [("mrdc-SecondaryCellGroup", "nr-SCG")] [("nr-SCG-Response", rrcReconfigurationComplete)]
  broken := resumeAnswer [("mrdc-SecondaryCellGroup", "nr-SCG")] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteScg.watch : Watch resumeCompleteScg where read := rrcDeeds [submission rrcResumeComplete]

/-- RRCResumeComplete has logMeasAvailable when the UE has logged measurements for NR and VarLogMeasReport lists the RPLMN or the registered SNPN, with logMeasAvailableBT and logMeasAvailableWLAN when these include Bluetooth or WLAN results. When a sigLoggedMeasType is stored for NR, or for LTE by a UE with the inter-RAT override protection, sigLogMeasConfigAvailable is true while T330 runs, and false otherwise if the UE has logged measurements of NR or LTE. -/
abbrev resumeCompleteLogs : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := ["logMeasAvailable", "logMeasAvailableBT", "logMeasAvailableWLAN"].all (fun f => !setupLogFieldDue x.known f || x.sent.has f) ∧ (setupSigLogValue x).all fun v => x.sent.get "sigLogMeasConfigAvailable" == some v
  respected := resumeAnswer [] [("sigLogMeasConfigAvailable", "true")] [setupSigLogType, timerRuns t330]
  broken := resumeAnswer [] [("sigLogMeasConfigAvailable", "false")] [setupSigLogType, timerRuns t330]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteLogs.watch : Watch resumeCompleteLogs where read := rrcDeeds [submission rrcResumeComplete]

def resumeReportFields : List String := ["connEstFailInfoAvailable", "rlf-InfoAvailable", "successPSCell-InfoAvailable", "successHO-InfoAvailable", "mobilityHistoryAvail"]
/-- RRCResumeComplete has connEstFailInfoAvailable when the UE has failure information of establishment or resume for the RPLMN or the registered SNPN; rlf-InfoAvailable when VarRLF-Report has information for one of them, or that of 36.331 for the RPLMN if the UE can report RLF across RATs; successPSCell-InfoAvailable and successHO-InfoAvailable when the variable of that report has information for one of them; mobilityHistoryAvail when the UE supports and has mobility history; measConfigReportAppLayerAvailable when it still stores an application layer measurement configuration with appLayerIdleInactiveConfig. -/
abbrev resumeCompleteReports : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := (resumeReportFields.all fun f => !(setupReportFieldDue x.known f || setupAvailabilityDue x.known f) || x.sent.has f) ∧ (x.isNot appLayerWithIdle ∨ x.didEarlier appLayerReleaseWithVariables ∨ x.sent.has "measConfigReportAppLayerAvailable")
  respected := resumeAnswer [] [("rlf-InfoAvailable", present)] [setupRlfHere, setupRplmnInRlf]
  broken := resumeAnswer [] [] [setupCefInfo, setupCefRplmn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteReports.watch : Watch resumeCompleteReports where read := rrcDeeds [submission rrcResumeComplete]

/-- When SIB2 has speedStateReselectionPars, RRCResumeComplete has mobilityState, set to the mobility state of 38.304 just before RRC_CONNECTED. When SIB1 has musim-CapRestrictionAllowed and the UE, which supports it, has determined a temporary capability restriction, the message has musim-CapRestrictionInd, and it has not without that field of SIB1. It has flightPathInfoAvailable when the UE has flight path information. -/
abbrev resumeCompleteStatus : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := (x.isNot setupSpeedPars ∨ ((x.sent.get "mobilityState").isSome ∧ x.sent.get "mobilityState" = x.value setupMobilityBefore)) ∧ x.sent.has "musim-CapRestrictionInd" = (x.is (sibHas "SIB1" "musim-CapRestrictionAllowed") && x.is setupMusimRestriction) ∧ (x.isNot setupFlightPath ∨ x.sent.has "flightPathInfoAvailable")
  respected := resumeAnswer [] [("flightPathInfoAvailable", "true")] [setupFlightPath]
  broken := resumeAnswer [] [("musim-CapRestrictionInd", "true")] [setupMusimRestriction]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteStatus.watch : Watch resumeCompleteStatus where read := rrcDeeds [submission rrcResumeComplete]

/-! ## Gaps, predictions and reference locations -/

/-- Facts: the UE has this NR serving cell; it supports this band of this RAT; this filter of requested bands has this band. -/
def resumeServes (c : String) : Act := { verb := "has the NR serving cell", value := c }
def resumeSupportsBand (rat b : String) : Act := { verb := "supports the band of", name := rat, value := b }
def resumeFilterBand (filter b : String) : Act := { verb := "has in the requested band filter", name := filter, value := b }
/-- After RRCResume the UE is configured to provide this information: the message says so, or it was before and the message does not change it. -/
def resumeProvides {l : List Act} (x : RrcDeed l) (what : String) : Bool := resumeProvisions.any fun (f, w) => w == what && (if x.message.has f then x.message.says f setupValue else x.is (configuredWith w))
/-- The bands of the RAT that have an entry: the supported ones, only those of the filter if it is configured. -/
def resumeBandsDue (known : List Act) (rat filter : String) : List String :=
  let all := resumeListed known (resumeSupportsBand rat "")
  if known.contains (configuredWith filter) then all.filter (resumeListed known (resumeFilterBand filter "")).contains else all
/-- Each information on gaps: what the UE is configured to provide, the field that has it, its list for serving cells if it has one, its list for bands, the RAT of these, and the filter. -/
def resumeGapKinds : List (String × String × Option String × String × String × String) :=
  [(resumeGapsNr, "NeedForGapsInfoNR", some "intraFreq-needForGap", "interFreq-needForGap", "NR", "requestedTargetBandFilterNR"), (resumeNcsgNr, "NeedForGapNCSG-InfoNR", some "intraFreq-needForNCSG", "interFreq-needForNCSG", "NR", "requestedTargetBandFilterNCSG-NR"),
   (resumeNcsgEutra, "NeedForGapNCSG-InfoEUTRA", none, "needForNCSG-EUTRA", "E-UTRA", "requestedTargetBandFilterNCSG-EUTRA")]
def resumeEntryOf (list entry : String) : String := list ++ " of " ++ entry
/-- The list has one entry for each of these and no other, each with the requirement that the UE has as a stored value of the same name. -/
def resumeListRight {l : List Act} (x : RrcDeed l) (list : String) (due : List String) : Bool :=
  let sent := x.sent.all list
  sent.length == due.length && due.all fun e => sent.contains e && (x.value (resumeEntryOf list e)).isSome && x.sent.get (resumeEntryOf list e) == x.value (resumeEntryOf list e)
def resumeGapRight {l : List Act} (x : RrcDeed l) (k : String × String × Option String × String × String × String) : Bool :=
  let (what, field, intra, inter, rat, filter) := k
  !resumeProvides x what || (x.sent.has field && (intra.all fun i => resumeListRight x i (resumeListed x.known (resumeServes ""))) && resumeListRight x inter (resumeBandsDue x.known rat filter))

/-- A UE configured to provide its gap requirements for NR bands, its gap and NCSG requirements for NR bands, or those for E-UTRA bands, includes the information of that kind: for the two of NR, one entry for intra-frequency measurement on each NR serving cell; for all three, one entry for each supported band of that RAT, or, when the filter of requested bands of that kind is configured, for each supported band that is in the filter; each entry with the requirement that the UE has there. -/
abbrev resumeCompleteGaps : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := resumeGapKinds.all (resumeGapRight x)
  respected := siWithValues (resumeAnswer [("needForGapNCSG-ConfigEUTRA", setupValue)] [("NeedForGapNCSG-InfoEUTRA", present), ("needForNCSG-EUTRA", "7"), ("needForNCSG-EUTRA of 7", "ncsg")] [resumeSupportsBand "E-UTRA" "7"]) [("needForNCSG-EUTRA of 7", "ncsg")]
  broken := siWithValues (resumeAnswer [("needForGapNCSG-ConfigEUTRA", setupValue)] [] [resumeSupportsBand "E-UTRA" "7"]) [("needForNCSG-EUTRA of 7", "ncsg")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteGaps.watch : Watch resumeCompleteGaps where read := rrcDeeds [submission rrcResumeComplete]

def resumeInterruptionOn := configuredWith "needForInterruptionConfigNR" "enabled"
/-- Each list of interruption requirements with the list of gap requirements that it follows. -/
def resumeInterruptionLists : List (String × String) := [("intraFreq-needForInterruption", "intraFreq-needForGap"), ("interFreq-needForInterruption", "interFreq-needForGap")]
/-- When the UE provides its gap requirements for NR bands and needForInterruptionConfigNR is enabled, it includes needForInterruptionInfoNR, with two lists that have the same number of entries in the same order as the lists of gap requirements for serving cells and for bands; an entry has interruptionIndication, with the interruption requirement, if the corresponding gap requirement is no-gap. -/
abbrev resumeCompleteInterruption : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x ∧ resumeProvides x resumeGapsNr ∧ (x.message.says "needForInterruptionConfigNR" "enabled" ∨ (x.message.has "needForInterruptionConfigNR" = false ∧ x.is resumeInterruptionOn))
  demands x := x.sent.has "needForInterruptionInfoNR" ∧ resumeInterruptionLists.all fun (own, gap) => x.sent.all own == x.sent.all gap && (x.sent.all gap).all fun e => x.sent.get (resumeEntryOf gap e) != some "no-gap" || ((x.sent.get (resumeEntryOf own e)).isSome && x.sent.get (resumeEntryOf own e) == x.value (resumeEntryOf own e))
  respected := siWithValues (resumeAnswer [("needForGapsConfigNR", setupValue), ("needForInterruptionConfigNR", "enabled")] [("NeedForGapsInfoNR", present), ("intraFreq-needForGap", "0"), ("intraFreq-needForGap of 0", "no-gap"), ("needForInterruptionInfoNR", present), ("intraFreq-needForInterruption", "0"), ("intraFreq-needForInterruption of 0", "no-interruption")] [resumeServes "0"]) [("intraFreq-needForGap of 0", "no-gap"), ("intraFreq-needForInterruption of 0", "no-interruption")]
  broken := siWithValues (resumeAnswer [("needForGapsConfigNR", setupValue), ("needForInterruptionConfigNR", "enabled")] [("NeedForGapsInfoNR", present), ("intraFreq-needForGap", "0"), ("intraFreq-needForGap of 0", "no-gap"), ("needForInterruptionInfoNR", present)]) [("intraFreq-needForInterruption of 0", "no-interruption")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteInterruption.watch : Watch resumeCompleteInterruption where read := rrcDeeds [submission rrcResumeComplete]

/-- Facts: the serving cell, by its index, has this reportConfigId of a CSI-ReportConfig for prediction, that is, one with csi-InferencePrediction, or with configurationForBM-PredictionAndDataCollection and a reportQuantity-r19 of p-CRI, p-SSB-Index, p-CRI-RSRP or p-SSB-Index-RSRP; the UE prefers this one released. -/
def resumePredicts (cell id : String) : Act := { verb := "is configured with the CSI-ReportConfig for prediction in the serving cell", name := cell, value := id }
def resumePrefersRelease (cell id : String) : Act := { verb := "prefers the release of the CSI-ReportConfig of the serving cell", name := cell, value := id }
def resumePredictions (known : List Act) : List (String × String) := (known.filter fun a => a.verb == (resumePredicts "" "").verb).map fun a => (a.name, a.value)
def resumeStatusOf (cell id : String) : String := "applicabilityStatus of " ++ cell ++ " " ++ id
def resumeApplicabilityRight {l : List Act} (x : RrcDeed l) : Bool :=
  let due := resumePredictions x.known
  (due.all fun (c, id) => ((x.sent.all "applicabilityReportList").filter (· == c)).length == 1 && ((x.sent.all (resumeEntryOf "applicabilityInfoReportList" c)).filter (· == id)).length == 1 &&
    (x.sent.get (resumeStatusOf c id)).isSome && x.sent.get (resumeStatusOf c id) == x.value (resumeStatusOf c id) &&
    (!(x.sent.get (resumeStatusOf c id) == some "inapplicable" && x.is (resumePrefersRelease c id)) || x.sent.has (resumeEntryOf "releaseConfigurationPreference" (c ++ " " ++ id)))) &&
  ((x.sent.all "applicabilityReportList").all fun c => (due.map (·.1)).contains c && (x.sent.all (resumeEntryOf "applicabilityInfoReportList" c)).all fun id => due.contains (c, id))
/-- RRCResumeComplete has in applicabilityReportList one entry, with applicabilityCellId, for each serving cell where the UE is configured with a CSI-ReportConfig for prediction, and in it one entry with csi-ReportConfigId for each such configuration, whose applicabilityStatus is its status, with releaseConfigurationPreference if the status is inapplicable and the UE prefers its release. There is no entry for another cell or configuration. -/
abbrev resumeCompleteApplicability : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x
  demands x := resumeApplicabilityRight x
  respected := siWithValues (resumeAnswer [] [("applicabilityReportList", "1"), ("applicabilityInfoReportList of 1", "4"), ("applicabilityStatus of 1 4", "applicable")] [resumePredicts "1" "4"]) [("applicabilityStatus of 1 4", "applicable")]
  broken := siWithValues (resumeAnswer [] [("applicabilityReportList", "1")] [resumePredicts "1" "4"]) [("applicabilityStatus of 1 4", "applicable")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteApplicability.watch : Watch resumeCompleteApplicability where read := rrcDeeds [submission rrcResumeComplete]

def resumeLocationKnown := fact "with location information available"
def resumeClosest := "closest reference locations to the position of the UE, as closestLocsToReport determines"
/-- When this RRCResume configures the UE to provide the closest reference locations for assisted SMTC and measurement gaps, and location information is available, RRCResumeComplete has assisted-SSB-MTC-MG-Report with the reference locations closest to the UE, as closestLocsToReport determines them. -/
abbrev resumeCompleteLocations : Rule (RrcDeed [submission rrcResumeComplete]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeCompletes x ∧ x.message.says "assisted-SSB-MTC-MG-Config" setupValue ∧ x.is resumeLocationKnown
  demands x := (x.sent.get "assisted-SSB-MTC-MG-Report").isSome ∧ x.sent.get "assisted-SSB-MTC-MG-Report" = x.value resumeClosest
  respected := siWithValues (resumeAnswer [("assisted-SSB-MTC-MG-Config", setupValue)] [("assisted-SSB-MTC-MG-Report", "2")] [resumeLocationKnown]) [(resumeClosest, "2")]
  broken := siWithValues (resumeAnswer [("assisted-SSB-MTC-MG-Config", setupValue)] [] [resumeLocationKnown]) [(resumeClosest, "2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCompleteLocations.watch : Watch resumeCompleteLocations where read := rrcDeeds [submission rrcResumeComplete]

end FiveG.NrRrc
