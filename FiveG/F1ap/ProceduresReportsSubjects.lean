import FiveG.F1ap.ProceduresReports

/-! F1AP, the self-optimisation, the reference time, the propagation delay, the QoE and the timing synchronisation: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def accessAndMobilityIndicationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "ACCESS AND MOBILITY INDICATION", ies := [list "RA Report List" [[raw "RA Report Container" [1]]]] },
  does 2 2 "gNB-DU1" 0 "ACCESS AND MOBILITY INDICATION" { what := "takes it into account to optimise the RACH access procedures", ie := ["RA Report List"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "ACCESS AND MOBILITY INDICATION", ies := [list "Successful HO Report Information List" [[raw "Successful HO Report Container" [1]]]] },
  does 4 4 "gNB-DU1" 0 "ACCESS AND MOBILITY INDICATION" { what := "takes it into account to optimise the parameters of mobility", ie := ["Successful HO Report Information List"] },
  knows 5 5 "gNB-CU1" 0 "ACCESS AND MOBILITY INDICATION" { what := "the gNB-DU responsible for the LTM failure is not the one that served the UE at the time of this failure" },
  knows 6 6 "gNB-CU1" 0 "ACCESS AND MOBILITY INDICATION" { what := "the source gNB-DU allocated this C-RNTI", ie := ["RLF Report Information List", "C-RNTI"], place := [1] },
  knows 7 7 "gNB-CU1" 0 "ACCESS AND MOBILITY INDICATION" { what := "this is the cell of the re-establishment or of the recovery", ie := ["Failure Reporting without RLF report", "Re-establishment or Recovery cell ID"] },
  knows 8 8 "gNB-CU1" 0 "ACCESS AND MOBILITY INDICATION" { what := "this is the gNB-DU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] },
  knows 9 9 "gNB-CU1" 0 "ACCESS AND MOBILITY INDICATION" { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 0 { name := "ACCESS AND MOBILITY INDICATION", ies := [num "Transaction ID" 7, list "RA Report List" [[group "RA Report Container" [group "RA-ReportList-r16" []]]], list "RLF Report Information List" [[group "NR UE RLF Report Container" [group "nr-RLF-Report-r16" []], num "C-RNTI" 7]], list "Successful HO Report Information List" [[group "Successful HO Report Container" [group "SuccessHO-Report" []]]], group "Failure Reporting without RLF report" [num "gNB-DU UE F1AP ID" 7, num "Re-establishment or Recovery cell ID" 7, word "Failure Type" "too late LTM"], group "MRO for LTM Information" [num "gNB-CU or gNB-DU UE F1AP ID" 7, num "BFR SSB Index" 1]] }]
def accessAndMobilityIndicationProcedureSubject : Subject where
  title := "F1AP: Access and Mobility Indication"
  members := [⟨accessAndMobilityIndicationSignallingInGeneral.watch⟩, ⟨accessAndMobilityIndicationPasses.watch⟩, ⟨accessAndMobilityIndicationHandling.watch⟩, ⟨accessAndMobilityIndicationHandlingAllowed.watch⟩]
  scenario := accessAndMobilityIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def duCuAccessAndMobilityIndicationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "DU-CU ACCESS AND MOBILITY INDICATION", ies := [list "DL LBT Failure Information List" [[num "DL LBT Failure Information" 7]]] },
  does 2 2 "gNB-CU1" 0 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "takes it into account to optimise the parameters of mobility", ie := ["DL LBT Failure Information List"] },
  knows 3 3 "gNB-DU1" 0 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "this is the gNB-CU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] },
  knows 4 4 "gNB-DU1" 0 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] },
  knows 5 5 "gNB-DU1" 0 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "it is the SSB of the beam of the re-establishment or of the recovery, after the failure of an LTM cell switch", ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"] },
  knows 6 6 "gNB-DU1" 0 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "this TA value of TS 38.213 was used in the successful random access, when the LTM was recovered or the connection re-established in the same cell after the failure of a cell switch", ie := ["MRO for LTM Information", "TA Information"] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 0 { name := "DU-CU ACCESS AND MOBILITY INDICATION", ies := [num "Transaction ID" 7, group "MRO for LTM Information" [num "gNB-CU or gNB-DU UE F1AP ID" 7, num "BFR SSB Index" 1, num "Target SSB Index after Cell Switch Failure" 1, num "TA Information" 1]] }]
def duCuAccessAndMobilityIndicationProcedureSubject : Subject where
  title := "F1AP: DU-CU Access and Mobility Indication"
  members := [⟨duCuAccessAndMobilityIndicationSignallingInGeneral.watch⟩, ⟨duCuAccessAndMobilityIndicationPasses.watch⟩, ⟨duCuAccessAndMobilityIndicationHandling.watch⟩]
  scenario := duCuAccessAndMobilityIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def referenceTimeInformationReportingControlProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "REFERENCE TIME INFORMATION REPORTING CONTROL", ies := [group "Reporting Request Type" [word "Event Type" "on demand"]] },
  finds 2 2 "gNB-DU1" 0 "REFERENCE TIME INFORMATION REPORTING CONTROL" { what := "supports it", ie := ["Reporting Request Type", "Event Type"] },
  does 3 3 "gNB-DU1" 0 "REFERENCE TIME INFORMATION REPORTING CONTROL" { what := "reports the reference time information once, as an answer to this demand", ie := ["Reporting Request Type", "Event Type"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "REFERENCE TIME INFORMATION REPORTING CONTROL", ies := [num "Transaction ID" 7, num "Reporting Request Type" 7] }]
def referenceTimeInformationReportingControlProcedureSubject : Subject where
  title := "F1AP: Reference Time Information Reporting Control"
  members := [⟨referenceTimeInformationReportingControlSignallingInGeneral.watch⟩, ⟨referenceTimeInformationReportingControlPasses.watch⟩, ⟨referenceTimeInformationReportingControlHandling.watch⟩]
  scenario := referenceTimeInformationReportingControlProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def referenceTimeInformationReportProcedureCourse : List Event := [
  knows 1 1 "gNB-DU1" 0 "REFERENCE TIME INFORMATION REPORT" { what := "the gNB-CU has sent a REFERENCE TIME INFORMATION REPORTING CONTROL, to which the report answers" },
  sends 2 2 "gNB-DU1" "gNB-CU1" 0 { name := "REFERENCE TIME INFORMATION REPORT", ies := [num "Transaction ID" 7, num "Time Reference Information" 7] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "REFERENCE TIME INFORMATION REPORT", ies := [num "Transaction ID" 7, num "Time Reference Information" 7] }]
def referenceTimeInformationReportProcedureSubject : Subject where
  title := "F1AP: Reference Time Information Report"
  members := [⟨referenceTimeInformationReportSignallingInGeneral.watch⟩, ⟨referenceTimeInformationReportPasses.watch⟩, ⟨referenceTimeInformationReportAllowedOccasions.watch⟩]
  scenario := referenceTimeInformationReportProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pdcMeasurementInitiationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]] },
  finds 2 2 "gNB-DU1" 1 "PDC MEASUREMENT INITIATION REQUEST" { what := "it can initiate at least one of the requested PDC measurements" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7] },
  does 6 6 "gNB-CU1" 1 "PDC MEASUREMENT INITIATION RESPONSE" { what := "considers that the gNB-DU has ended the PDC measurements for the UE" },
  sends 7 7 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]] },
  finds 8 8 "gNB-DU1" 1 "PDC MEASUREMENT INITIATION REQUEST" { what := "it can initiate at least one of the requested PDC measurements", yes := false },
  sends 9 9 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT INITIATION FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "Periodic", word "PDC Measurement Periodicity" "80ms", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]] },
  sends 11 11 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "Periodic", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]] },
  knows 12 12 "gNB-DU1" 1 "PDC MEASUREMENT INITIATION RESPONSE" { what := "the PDC measurement asked for has begun successfully" },
  sends 13 13 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1] }]
def pdcMeasurementInitiationProcedureSubject : Subject where
  title := "F1AP: PDC Measurement Initiation"
  members := [⟨pdcMeasurementInitiationRequestSignallingInGeneral.watch⟩, ⟨pdcMeasurementInitiationRequestPasses.watch⟩, ⟨pdcMeasurementInitiationRequestHandling.watch⟩, ⟨pdcMeasurementInitiationResponseIncludes.watch⟩, ⟨pdcMeasurementInitiationResponseHandling.watch⟩, ⟨pdcMeasurementInitiationRequestHandlingUnsuccessfully.watch⟩]
  scenario := pdcMeasurementInitiationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pdcMeasurementReportProcedureCourse : List Event := [
  knows 1 1 "gNB-DU1" 1 "PDC MEASUREMENT REPORT" { what := "these are results of the PDC measurement asked for" },
  knows 2 2 "gNB-DU1" 1 "PDC MEASUREMENT REPORT" { what := "the results are those of the measurement configuration of the PDC MEASUREMENT INITIATION REQUEST to which the report belongs", ie := ["PDC Measurement Result"] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT REPORT", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7] }]
def pdcMeasurementReportProcedureSubject : Subject where
  title := "F1AP: PDC Measurement Report"
  members := [⟨pdcMeasurementReportSignallingInGeneral.watch⟩, ⟨pdcMeasurementReportPasses.watch⟩, ⟨pdcMeasurementReportTells.watch⟩]
  scenario := pdcMeasurementReportProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pdcMeasurementTerminationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT TERMINATION COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1] },
  finds 2 2 "gNB-DU1" 1 "PDC MEASUREMENT TERMINATION COMMAND" { what := "it can identify the measurement that was requested before", ie := ["RAN UE PDC Measurement ID"] },
  does 3 3 "gNB-DU1" 1 "PDC MEASUREMENT TERMINATION COMMAND" { what := "ends this PDC measurement", ie := ["RAN UE PDC Measurement ID"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT TERMINATION COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1] },
  finds 5 5 "gNB-DU1" 1 "PDC MEASUREMENT TERMINATION COMMAND" { what := "it can identify the measurement that was requested before", ie := ["RAN UE PDC Measurement ID"] },
  does 6 6 "gNB-DU1" 1 "PDC MEASUREMENT TERMINATION COMMAND" { what := "releases the resources that it had allocated for this measurement", ie := ["RAN UE PDC Measurement ID"] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT TERMINATION COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1] },
  finds 8 8 "gNB-DU1" 1 "PDC MEASUREMENT TERMINATION COMMAND" { what := "it can identify the measurement that was requested before", yes := false },
  does 9 9 "gNB-DU1" 1 "PDC MEASUREMENT TERMINATION COMMAND" { what := "ignores the message" },
  sends 10 10 "gNB-CU1" "gNB-DU1" 1 { name := "PDC MEASUREMENT TERMINATION COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1] }]
def pdcMeasurementTerminationProcedureSubject : Subject where
  title := "F1AP: PDC Measurement Termination"
  members := [⟨pdcMeasurementTerminationCommandSignallingInGeneral.watch⟩, ⟨pdcMeasurementTerminationCommandPasses.watch⟩, ⟨pdcMeasurementTerminationCommandHandling.watch⟩, ⟨pdcMeasurementTerminationCommandHandlingAllowed.watch⟩, ⟨pdcMeasurementTerminationCommandHandlingAbnormally.watch⟩]
  scenario := pdcMeasurementTerminationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pdcMeasurementFailureIndicationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT FAILURE INDICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7] },
  does 2 2 "gNB-CU1" 1 "PDC MEASUREMENT FAILURE INDICATION" { what := "considers that the gNB-DU has ended these PDC measurements", ie := ["RAN UE PDC Measurement ID"] },
  knows 3 3 "gNB-DU1" 1 "PDC MEASUREMENT FAILURE INDICATION" { what := "the PDC measurements asked for before can no longer be reported" },
  knows 4 4 "gNB-DU1" 1 "PDC MEASUREMENT FAILURE INDICATION" { what := "the measurement was requested with the PDC Measurement Initiation procedure and can no longer be reported", ie := ["RAN UE PDC Measurement ID"] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT FAILURE INDICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7] }]
def pdcMeasurementFailureIndicationProcedureSubject : Subject where
  title := "F1AP: PDC Measurement Failure Indication"
  members := [⟨pdcMeasurementFailureIndicationSignallingInGeneral.watch⟩, ⟨pdcMeasurementFailureIndicationTellsInGeneral.watch⟩, ⟨pdcMeasurementFailureIndicationPasses.watch⟩, ⟨pdcMeasurementFailureIndicationHandling.watch⟩]
  scenario := pdcMeasurementFailureIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def qoeInformationTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "QOE INFORMATION TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "QoE Information List" [[]]] },
  does 2 2 "gNB-DU1" 1 "QOE INFORMATION TRANSFER" { what := "takes it into account as TS 38.300 says", ie := ["QoE Information List"] },
  knows 3 3 "gNB-CU1" 1 "QOE INFORMATION TRANSFER" { what := "the QoE information is about these DRBs", ie := ["QoE Information List", "DRB List"], place := [1] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "QOE INFORMATION TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "QoE Information List" [[list "DRB List" [[num "DRB ID" 7]]]]] }]
def qoeInformationTransferProcedureSubject : Subject where
  title := "F1AP: QoE Information Transfer"
  members := [⟨qoeInformationTransferSignallingInGeneral.watch⟩, ⟨qoeInformationTransferPasses.watch⟩, ⟨qoeInformationTransferHandlingAllowed.watch⟩]
  scenario := qoeInformationTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def qoeInformationTransferControlProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "QOE INFORMATION TRANSFER CONTROL", ies := [group "Per UE" [list "Deactivation Indication List" [[num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7]]]] },
  finds 2 2 "gNB-CU1" 0 "QOE INFORMATION TRANSFER CONTROL" { what := "supports it", ie := ["Per UE", "Deactivation Indication List"] },
  does 3 3 "gNB-CU1" 0 "QOE INFORMATION TRANSFER CONTROL" { what := "stops to transfer QoE information to the gNB-DU for the UEs of this list", ie := ["Per UE", "Deactivation Indication List"] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 0 { name := "QOE INFORMATION TRANSFER CONTROL", ies := [num "Transaction ID" 7, group "Deactivate ALL" []] }]
def qoeInformationTransferControlProcedureSubject : Subject where
  title := "F1AP: QoE Information Transfer Control"
  members := [⟨qoeInformationTransferControlSignallingInGeneral.watch⟩, ⟨qoeInformationTransferControlPasses.watch⟩, ⟨qoeInformationTransferControlHandling.watch⟩]
  scenario := qoeInformationTransferControlProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def timingSynchronisationStatusProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "TIMING SYNCHRONISATION STATUS REQUEST", ies := [word "RAN TSS Request Type" "start"] },
  finds 2 2 "gNB-DU1" 0 "TIMING SYNCHRONISATION STATUS REQUEST" { what := "it can report the timing synchronisation status", ie := ["RAN TSS Request Type"] },
  does 3 3 "gNB-DU1" 0 "TIMING SYNCHRONISATION STATUS REQUEST" { what := "starts to report the RAN timing synchronisation status", ie := ["RAN TSS Request Type"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "TIMING SYNCHRONISATION STATUS REQUEST", ies := [word "RAN TSS Request Type" "start"] },
  finds 5 5 "gNB-DU1" 0 "TIMING SYNCHRONISATION STATUS REQUEST" { what := "it can report the timing synchronisation status", yes := false },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "TIMING SYNCHRONISATION STATUS FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "TIMING SYNCHRONISATION STATUS REQUEST", ies := [num "Transaction ID" 7, word "RAN TSS Request Type" "start"] }]
def timingSynchronisationStatusProcedureSubject : Subject where
  title := "F1AP: Timing Synchronisation Status"
  members := [⟨timingSynchronisationStatusRequestSignallingInGeneral.watch⟩, ⟨timingSynchronisationStatusRequestPasses.watch⟩, ⟨timingSynchronisationStatusRequestHandling.watch⟩, ⟨timingSynchronisationStatusRequestHandlingUnsuccessfully.watch⟩]
  scenario := timingSynchronisationStatusProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def timingSynchronisationStatusReportProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "TIMING SYNCHRONISATION STATUS REPORT", ies := [num "Transaction ID" 7, num "RAN Timing Synchronisation Status Information" 7] }]
def timingSynchronisationStatusReportProcedureSubject : Subject where
  title := "F1AP: Timing Synchronisation Status Report"
  members := [⟨timingSynchronisationStatusReportSignallingInGeneral.watch⟩, ⟨timingSynchronisationStatusReportPasses.watch⟩]
  scenario := timingSynchronisationStatusReportProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem accessAndMobilityIndicationHandlingOrAccessAndMobilityIndicationHandlingAllowed : Apart accessAndMobilityIndicationHandling accessAndMobilityIndicationHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem pdcMeasurementInitiationRequestHandlingOrPdcMeasurementInitiationRequestHandlingUnsuccessfully : Apart pdcMeasurementInitiationRequestHandling pdcMeasurementInitiationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem pdcMeasurementTerminationCommandHandlingOrPdcMeasurementTerminationCommandHandlingAllowed : Apart pdcMeasurementTerminationCommandHandling pdcMeasurementTerminationCommandHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem pdcMeasurementTerminationCommandHandlingOrPdcMeasurementTerminationCommandHandlingAbnormally : Apart pdcMeasurementTerminationCommandHandling pdcMeasurementTerminationCommandHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem pdcMeasurementTerminationCommandHandlingAllowedOrPdcMeasurementTerminationCommandHandlingAbnormally : Apart pdcMeasurementTerminationCommandHandlingAllowed pdcMeasurementTerminationCommandHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem timingSynchronisationStatusRequestHandlingOrTimingSynchronisationStatusRequestHandlingUnsuccessfully : Apart timingSynchronisationStatusRequestHandling timingSynchronisationStatusRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
