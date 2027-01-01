import FiveG.F1ap.ProceduresPositioning

/-! F1AP, the positioning measurements, the assistance information and the information on TRPs: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def positioningAssistanceInformationControlProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION CONTROL", ies := [raw "Positioning Assistance Information" [1]] },
  does 2 2 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION CONTROL" { what := "puts it in the place of all the positioning assistance information that it had received before", ie := ["Positioning Assistance Information"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION CONTROL", ies := [raw "Positioning Assistance Information" [1], word "Broadcast" "start"] },
  does 4 4 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION CONTROL" { what := "starts to broadcast the positioning assistance information", ie := ["Broadcast"] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION CONTROL", ies := [word "Broadcast" "start"] },
  does 6 6 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION CONTROL" { what := "considers that the procedure has failed", ie := ["Broadcast"] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION CONTROL", ies := [num "Transaction ID" 7, group "Positioning Assistance Information" [group "Assistance Information" []]] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION CONTROL", ies := [num "Transaction ID" 7, raw "Routing ID" [1]] },
  knows 9 9 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "what the Positioning Assistance Information Failure List IE says is about these cells", ie := ["Positioning Broadcast Cells"] },
  knows 10 10 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "the feedback is on the broadcast that this control message asked for", ie := ["Routing ID"] },
  knows 11 11 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "supports it", ie := ["Routing ID"] },
  sends 12 12 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION FEEDBACK", ies := [num "Transaction ID" 7, group "Positioning Assistance Information Failure List" [group "Assistance Information Failure List" []], num "Positioning Broadcast Cells" 7, raw "Routing ID" [1]] }]
def positioningAssistanceInformationControlProcedureSubject : Subject where
  title := "F1AP: Positioning Assistance Information Control"
  members := [⟨positioningAssistanceInformationControlSignallingInGeneral.watch⟩, ⟨positioningAssistanceInformationControlPasses.watch⟩, ⟨positioningAssistanceInformationControlHandling.watch⟩, ⟨positioningAssistanceInformationControlHandlingAllowed.watch⟩, ⟨positioningAssistanceInformationFeedbackIncludes.watch⟩, ⟨positioningAssistanceInformationControlHandlingAbnormally.watch⟩]
  scenario := positioningAssistanceInformationControlProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningAssistanceInformationFeedbackProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION FEEDBACK", ies := [raw "Positioning Assistance Information Failure List" [1]] },
  does 2 2 "gNB-CU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "considers that the gNB-DU could not configure the broadcast of the information that the list names", ie := ["Positioning Assistance Information Failure List"] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION FEEDBACK", ies := [raw "Routing ID" [1]] },
  does 4 4 "gNB-CU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "uses it to find the broadcast of positioning assistance information to which the feedback belongs", ie := ["Routing ID"] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION CONTROL", ies := [num "Transaction ID" 7, raw "Routing ID" [1]] },
  knows 6 6 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "what the Positioning Assistance Information Failure List IE says is about these cells", ie := ["Positioning Broadcast Cells"] },
  knows 7 7 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "the feedback is on the broadcast that this control message asked for", ie := ["Routing ID"] },
  knows 8 8 "gNB-DU1" 0 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "supports it", ie := ["Routing ID"] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING ASSISTANCE INFORMATION FEEDBACK", ies := [num "Transaction ID" 7, group "Positioning Assistance Information Failure List" [group "Assistance Information Failure List" []], num "Positioning Broadcast Cells" 7, raw "Routing ID" [1]] }]
def positioningAssistanceInformationFeedbackProcedureSubject : Subject where
  title := "F1AP: Positioning Assistance Information Feedback"
  members := [⟨positioningAssistanceInformationFeedbackSignallingInGeneral.watch⟩, ⟨positioningAssistanceInformationFeedbackPasses.watch⟩, ⟨positioningAssistanceInformationFeedbackHandling.watch⟩, ⟨positioningAssistanceInformationFeedbackHandlingAllowed.watch⟩]
  scenario := positioningAssistanceInformationFeedbackProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningMeasurementProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT REQUEST", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]] },
  finds 2 2 "gNB-DU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "the LMF Measurement ID is that of a positioning measurement that goes on", yes := false, ie := ["TRP Measurement Request List"] },
  does 3 3 "gNB-DU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "configures by the information of the message the positioning measurements of these TRPs", ie := ["TRP Measurement Request List"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT REQUEST", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]], word "Measurement Time Occasion" "o1"] },
  does 5 5 "gNB-DU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "takes it as the number of occasions to measure SRS in one instance of a measurement", ie := ["Measurement Time Occasion"] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT REQUEST", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING MEASUREMENT RESPONSE", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7]]] },
  does 8 8 "gNB-CU1" 0 "POSITIONING MEASUREMENT RESPONSE" { what := "considers that the gNB-DU has ended this reporting" },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING MEASUREMENT RESPONSE", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[list "Positioning Measurement Result" [[num "UL Angle of Arrival" 7, num "Time Stamp" 7, num "Measurement Quality" 7]], num "TRP ID" 7]]] },
  does 10 10 "gNB-CU1" 0 "POSITIONING MEASUREMENT RESPONSE" { what := "uses it for the signalling that follows", ie := ["Positioning Measurement Result List", "Positioning Measurement Result", "Measurement Quality"], place := [1, 1] },
  sends 11 11 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT REQUEST", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]] },
  finds 12 12 "gNB-DU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "it can configure at least one of the requested measurements for at least one of the TRPs", yes := false },
  finds 13 13 "gNB-DU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "the LMF Measurement ID is that of a positioning measurement that goes on", yes := false },
  sends 14 14 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING MEASUREMENT FAILURE", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7] },
  knows 15 15 "gNB-CU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["TRP Measurement Request List", "NR CGI"], place := [1] },
  knows 16 16 "gNB-CU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "it is the factor of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], place := [1] },
  knows 17 17 "gNB-CU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "a value -n stands for kminusn of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor Extended"], place := [1] },
  knows 18 18 "gNB-CU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "the periodic reporting has no end", ie := ["Positioning Measurement Amount"] },
  knows 19 19 "gNB-CU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "it is a TRP from which measurements are asked", ie := ["TRP Measurement Request List", "TRP ID"], place := [1] },
  sends 20 20 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT REQUEST", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7, num "NR CGI" 7]], word "Positioning Report Characteristics" "Periodic", word "Positioning Measurement Periodicity" "extended", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "UL SRS-TDCT", num "Timing Reporting Granularity Factor" 1, below "Timing Reporting Granularity Factor Extended" 6, num "Channel Response Information" 7]], word "Measurement Beam Information Request" "true", word "Measurement Periodicity Extended" "160ms", num "Response Time" 7, num "Measurement Characteristics Request Indicator" 7, word "Positioning Measurement Amount" "0"] },
  sends 21 21 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT REQUEST", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "Periodic", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]] },
  knows 22 22 "gNB-DU1" 0 "POSITIONING MEASUREMENT RESPONSE" { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] },
  sends 23 23 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING MEASUREMENT RESPONSE", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] }]
def positioningMeasurementProcedureSubject : Subject where
  title := "F1AP: Positioning Measurement"
  members := [⟨positioningMeasurementRequestSignallingInGeneral.watch⟩, ⟨positioningMeasurementRequestPasses.watch⟩, ⟨positioningMeasurementRequestTells.watch⟩, ⟨positioningMeasurementRequestHandling.watch⟩, ⟨positioningMeasurementRequestHandlingAllowed.watch⟩, ⟨positioningMeasurementResponseIncludes.watch⟩, ⟨positioningMeasurementResponseHandling.watch⟩, ⟨positioningMeasurementResponseHandlingAllowed.watch⟩, ⟨positioningMeasurementRequestHandlingUnsuccessfully.watch⟩]
  scenario := positioningMeasurementProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningMeasurementProcedure2Course : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT REQUEST", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]] },
  finds 2 2 "gNB-DU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "the LMF Measurement ID is that of a positioning measurement that goes on", ie := ["LMF Measurement ID"] },
  does 3 3 "gNB-DU1" 0 "POSITIONING MEASUREMENT REQUEST" { what := "considers that the procedure has failed, and starts the local error handling", ie := ["LMF Measurement ID"] }]
def positioningMeasurementProcedure2Subject : Subject where
  title := "F1AP: Positioning Measurement, part 2"
  members := [⟨positioningMeasurementRequestHandlingAbnormally.watch⟩]
  scenario := positioningMeasurementProcedure2Course
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningMeasurementReportProcedureCourse : List Event := [
  knows 1 1 "gNB-DU1" 0 "POSITIONING MEASUREMENT REPORT" { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] },
  knows 2 2 "gNB-DU1" 0 "POSITIONING MEASUREMENT REPORT" { what := "the results are those of the measurement configuration to which the report belongs", ie := ["Positioning Measurement Result List"] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING MEASUREMENT REPORT", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7, num "NR CGI" 7]]] }]
def positioningMeasurementReportProcedureSubject : Subject where
  title := "F1AP: Positioning Measurement Report"
  members := [⟨positioningMeasurementReportSignallingInGeneral.watch⟩, ⟨positioningMeasurementReportPasses.watch⟩, ⟨positioningMeasurementReportTells.watch⟩]
  scenario := positioningMeasurementReportProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningMeasurementAbortProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT ABORT", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] },
  finds 2 2 "gNB-DU1" 0 "POSITIONING MEASUREMENT ABORT" { what := "it can identify the measurement that was requested before", ie := ["RAN Measurement ID"] },
  does 3 3 "gNB-DU1" 0 "POSITIONING MEASUREMENT ABORT" { what := "ends this measurement", ie := ["RAN Measurement ID"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT ABORT", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] },
  finds 5 5 "gNB-DU1" 0 "POSITIONING MEASUREMENT ABORT" { what := "it can identify the measurement that was requested before", ie := ["RAN Measurement ID"] },
  does 6 6 "gNB-DU1" 0 "POSITIONING MEASUREMENT ABORT" { what := "releases the resources that it had allocated for this measurement", ie := ["RAN Measurement ID"] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT ABORT", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] },
  finds 8 8 "gNB-DU1" 0 "POSITIONING MEASUREMENT ABORT" { what := "it can identify the measurement that was requested before", yes := false },
  does 9 9 "gNB-DU1" 0 "POSITIONING MEASUREMENT ABORT" { what := "ignores the message" },
  sends 10 10 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT ABORT", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] }]
def positioningMeasurementAbortProcedureSubject : Subject where
  title := "F1AP: Positioning Measurement Abort"
  members := [⟨positioningMeasurementAbortSignallingInGeneral.watch⟩, ⟨positioningMeasurementAbortPasses.watch⟩, ⟨positioningMeasurementAbortHandling.watch⟩, ⟨positioningMeasurementAbortHandlingAllowed.watch⟩, ⟨positioningMeasurementAbortHandlingAbnormally.watch⟩]
  scenario := positioningMeasurementAbortProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningMeasurementFailureIndicationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING MEASUREMENT FAILURE INDICATION", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7] },
  does 2 2 "gNB-CU1" 0 "POSITIONING MEASUREMENT FAILURE INDICATION" { what := "considers that the gNB-DU has ended these positioning measurements", ie := ["RAN Measurement ID"] },
  knows 3 3 "gNB-DU1" 0 "POSITIONING MEASUREMENT FAILURE INDICATION" { what := "the positioning measurements asked for before can no longer be reported" },
  knows 4 4 "gNB-DU1" 0 "POSITIONING MEASUREMENT FAILURE INDICATION" { what := "the measurement was requested with the Positioning Measurement procedure and can no longer be reported", ie := ["RAN Measurement ID"] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "POSITIONING MEASUREMENT FAILURE INDICATION", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7] }]
def positioningMeasurementFailureIndicationProcedureSubject : Subject where
  title := "F1AP: Positioning Measurement Failure Indication"
  members := [⟨positioningMeasurementFailureIndicationSignallingInGeneral.watch⟩, ⟨positioningMeasurementFailureIndicationTellsInGeneral.watch⟩, ⟨positioningMeasurementFailureIndicationPasses.watch⟩, ⟨positioningMeasurementFailureIndicationHandling.watch⟩]
  scenario := positioningMeasurementFailureIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningMeasurementUpdateProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT UPDATE", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] },
  finds 2 2 "gNB-DU1" 0 "POSITIONING MEASUREMENT UPDATE" { what := "it can identify the positioning measurements" },
  does 3 3 "gNB-DU1" 0 "POSITIONING MEASUREMENT UPDATE" { what := "overwrites with the message the measurement configuration that it had received for these measurements" },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT UPDATE", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] },
  finds 5 5 "gNB-DU1" 0 "POSITIONING MEASUREMENT UPDATE" { what := "it can identify the positioning measurements", yes := false },
  does 6 6 "gNB-DU1" 0 "POSITIONING MEASUREMENT UPDATE" { what := "considers that the procedure has failed, and starts the local error handling" },
  knows 7 7 "gNB-CU1" 0 "POSITIONING MEASUREMENT UPDATE" { what := "the measurements that it changes are periodic positioning measurements of the gNB-DU" },
  sends 8 8 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING MEASUREMENT UPDATE", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] }]
def positioningMeasurementUpdateProcedureSubject : Subject where
  title := "F1AP: Positioning Measurement Update"
  members := [⟨positioningMeasurementUpdateSignallingInGeneral.watch⟩, ⟨positioningMeasurementUpdateTellsInGeneral.watch⟩, ⟨positioningMeasurementUpdatePasses.watch⟩, ⟨positioningMeasurementUpdateHandling.watch⟩, ⟨positioningMeasurementUpdateHandlingAbnormally.watch⟩]
  scenario := positioningMeasurementUpdateProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def trpInformationExchangeProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "TRP INFORMATION REQUEST", ies := [list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]] },
  finds 2 2 "gNB-DU1" 0 "TRP INFORMATION REQUEST" { what := "it can provide some of the requested information" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "TRP INFORMATION RESPONSE", ies := [num "Transaction ID" 7, list "TRP Information List" [[num "TRP Information" 7]]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 0 { name := "TRP INFORMATION RESPONSE", ies := [list "TRP Information List" [[group "TRP Information" [num "TRP ID" 7, list "TRP Information Type Response List" [[group "PRS Configuration" [list "PRS Resource Set List" [[num "PRS Resource Set ID" 1, word "Subcarrier Spacing" "kHz15", num "PRS bandwidth" 1, num "Start PRB" 1, num "Point A" 1, word "Comb Size" "2", word "CP Type" "normal", word "Resource Set Periodicity" "4", num "Resource Set Slot Offset" 1, word "Resource Repetition Factor" "rf1", word "Resource Time Gap" "tg1", word "Resource Number of Symbols" "n2", group "PRS Muting" [], num "PRS Resource Transmit Power" 1, list "PRS Resource List" [[num "PRS Resource ID" 1, num "Sequence ID" 1, num "RE Offset" 1, num "Resource Slot Offset" 1, num "Resource Symbol Offset" 1]]]]]]]]]]] },
  does 5 5 "gNB-CU1" 0 "TRP INFORMATION RESPONSE" { what := "uses it for the signalling that follows", ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "PRS Configuration", "PRS Resource Set List", "PRS Muting"], place := [1, 1, 1] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "TRP INFORMATION REQUEST", ies := [list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]] },
  finds 7 7 "gNB-DU1" 0 "TRP INFORMATION REQUEST" { what := "it can provide some of the requested information", yes := false },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "TRP INFORMATION FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "TRP INFORMATION REQUEST", ies := [num "Transaction ID" 7, list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 0 { name := "TRP INFORMATION REQUEST", ies := [num "Transaction ID" 7, list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]] },
  knows 11 11 "gNB-DU1" 0 "TRP INFORMATION RESPONSE" { what := "it has the TRP information that was requested", ie := ["TRP Information List"] },
  knows 12 12 "gNB-DU1" 0 "TRP INFORMATION RESPONSE" { what := "it has the requested information for all the TRPs of the TRP list of the request", ie := ["TRP Information List"] },
  knows 13 13 "gNB-DU1" 0 "TRP INFORMATION RESPONSE" { what := "it has the requested information for all the TRPs that the gNB-DU hosts", ie := ["TRP Information List"] },
  sends 14 14 "gNB-DU1" "gNB-CU1" 0 { name := "TRP INFORMATION RESPONSE", ies := [num "Transaction ID" 7, list "TRP Information List" [[num "TRP Information" 7]]] }]
def trpInformationExchangeProcedureSubject : Subject where
  title := "F1AP: TRP Information Exchange"
  members := [⟨trpInformationRequestSignallingInGeneral.watch⟩, ⟨trpInformationRequestPasses.watch⟩, ⟨trpInformationRequestHandling.watch⟩, ⟨trpInformationResponseTells.watch⟩, ⟨trpInformationResponseShouldTell.watch⟩, ⟨trpInformationResponseHandlingAllowed.watch⟩, ⟨trpInformationRequestHandlingUnsuccessfully.watch⟩]
  scenario := trpInformationExchangeProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem positioningAssistanceInformationControlHandlingOrPositioningAssistanceInformationControlHandlingAllowed : Apart positioningAssistanceInformationControlHandling positioningAssistanceInformationControlHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningAssistanceInformationControlHandlingOrPositioningAssistanceInformationControlHandlingAbnormally : Apart positioningAssistanceInformationControlHandling positioningAssistanceInformationControlHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningAssistanceInformationControlHandlingAllowedOrPositioningAssistanceInformationControlHandlingAbnormally : Apart positioningAssistanceInformationControlHandlingAllowed positioningAssistanceInformationControlHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningAssistanceInformationFeedbackHandlingOrPositioningAssistanceInformationFeedbackHandlingAllowed : Apart positioningAssistanceInformationFeedbackHandling positioningAssistanceInformationFeedbackHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementRequestHandlingOrPositioningMeasurementRequestHandlingAllowed : Apart positioningMeasurementRequestHandling positioningMeasurementRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementRequestHandlingOrPositioningMeasurementRequestHandlingUnsuccessfully : Apart positioningMeasurementRequestHandling positioningMeasurementRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementRequestHandlingOrPositioningMeasurementRequestHandlingAbnormally : Apart positioningMeasurementRequestHandling positioningMeasurementRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementRequestHandlingAllowedOrPositioningMeasurementRequestHandlingUnsuccessfully : Apart positioningMeasurementRequestHandlingAllowed positioningMeasurementRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementRequestHandlingAllowedOrPositioningMeasurementRequestHandlingAbnormally : Apart positioningMeasurementRequestHandlingAllowed positioningMeasurementRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementResponseHandlingOrPositioningMeasurementResponseHandlingAllowed : Apart positioningMeasurementResponseHandling positioningMeasurementResponseHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementRequestHandlingUnsuccessfullyOrPositioningMeasurementRequestHandlingAbnormally : Apart positioningMeasurementRequestHandlingUnsuccessfully positioningMeasurementRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementAbortHandlingOrPositioningMeasurementAbortHandlingAllowed : Apart positioningMeasurementAbortHandling positioningMeasurementAbortHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementAbortHandlingOrPositioningMeasurementAbortHandlingAbnormally : Apart positioningMeasurementAbortHandling positioningMeasurementAbortHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementAbortHandlingAllowedOrPositioningMeasurementAbortHandlingAbnormally : Apart positioningMeasurementAbortHandlingAllowed positioningMeasurementAbortHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningMeasurementUpdateHandlingOrPositioningMeasurementUpdateHandlingAbnormally : Apart positioningMeasurementUpdateHandling positioningMeasurementUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem trpInformationRequestHandlingOrTrpInformationRequestHandlingUnsuccessfully : Apart trpInformationRequestHandling trpInformationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
