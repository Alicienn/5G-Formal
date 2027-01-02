import FiveG.Xnap.DualConnectivityReports

/-! XnAP, notifications, coordination of cells, traces and reports of dual connectivity: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The message, and what its two nodes know and do. -/
def notificationControlIndicationCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "NOTIFICATION CONTROL INDICATION" { what := "the QoS requirements of established GBR QoS flows of the UE, for which notification control was asked, are not fulfilled any more or are fulfilled again" },
    knows 4 4 "gNB1" 1 "NOTIFICATION CONTROL INDICATION" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 notificationControlIndicationExample.message]
def notificationControlIndicationSubject : Subject where
  title := "XnAP: NOTIFICATION CONTROL INDICATION"
  members := [⟨notificationControlIndicationPassage.watch⟩, ⟨notificationControlIndicationComposition.watch⟩, ⟨notificationControlIndicationSaysWhatIsSo.watch⟩]
  scenario := notificationControlIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def activityNotificationCourse : List Event := [
    acts 1 1 "gNB1" 1 ["NG-RAN node1"],
    acts 2 2 "gNB2" 1 ["NG-RAN node2"],
    knows 3 3 "gNB1" 1 "ACTIVITY NOTIFICATION" { what := "the sender notifies something of QoS flows or PDU sessions, one or more, that the UE has already" },
    knows 4 4 "gNB1" 1 "ACTIVITY NOTIFICATION" { what := "the M-NG-RAN node allocated this ID: NG-RAN node1 when RAN paging failed, NG-RAN node2 when user data activity is notified", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 activityNotificationExample.message]
def activityNotificationSubject : Subject where
  title := "XnAP: ACTIVITY NOTIFICATION"
  members := [⟨activityNotificationPassage.watch⟩, ⟨activityNotificationComposition.watch⟩, ⟨activityNotificationSaysWhatIsSo.watch⟩]
  scenario := activityNotificationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def eutraNrCellResourceCoordinationRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["ng-eNB"],
    acts 2 2 "gNB2" 1 ["gNB"],
    knows 3 3 "gNB1" 1 "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" { what := "this is the allocation of resources for data traffic that the sender desires, so that E-UTRA and NR cells are coordinated" },
    sends 4 4 "gNB1" "gNB2" 1 eutraNrCellResourceCoordinationRequestExample.message,
    knows 5 5 "gNB2" 1 "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE" { what := "this is the response to the request for the coordination of E-UTRA and NR cells" },
    sends 6 6 "gNB2" "gNB1" 1 eutraNrCellResourceCoordinationResponseExample.message]
def eutraNrCellResourceCoordinationRequestSubject : Subject where
  title := "XnAP: E-UTRA - NR CELL RESOURCE COORDINATION REQUEST, E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE"
  members := [⟨eutraNrCellResourceCoordinationRequestPassage.watch⟩, ⟨eutraNrCellResourceCoordinationRequestComposition.watch⟩, ⟨eutraNrCellResourceCoordinationRequestSaysWhatIsSo.watch⟩, ⟨eutraNrCellResourceCoordinationResponsePassage.watch⟩, ⟨eutraNrCellResourceCoordinationResponseComposition.watch⟩, ⟨eutraNrCellResourceCoordinationResponseSaysWhatIsSo.watch⟩, ⟨eutraNrCellResourceCoordinationResponseAnswers.watch⟩]
  scenario := eutraNrCellResourceCoordinationRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def secondaryRatDataUsageReportCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "SECONDARY RAT DATA USAGE REPORT" { what := "these are the data volumes of the secondary RAT" },
    knows 4 4 "gNB1" 1 "SECONDARY RAT DATA USAGE REPORT" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 secondaryRatDataUsageReportExample.message]
def secondaryRatDataUsageReportSubject : Subject where
  title := "XnAP: SECONDARY RAT DATA USAGE REPORT"
  members := [⟨secondaryRatDataUsageReportPassage.watch⟩, ⟨secondaryRatDataUsageReportComposition.watch⟩, ⟨secondaryRatDataUsageReportSaysWhatIsSo.watch⟩]
  scenario := secondaryRatDataUsageReportCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def traceStartCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "TRACE START" { what := "the sender starts a trace session for the UE" },
    knows 4 4 "gNB1" 1 "TRACE START" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 traceStartExample.message]
def traceStartSubject : Subject where
  title := "XnAP: TRACE START"
  members := [⟨traceStartPassage.watch⟩, ⟨traceStartComposition.watch⟩, ⟨traceStartIesInTheirCase.watch⟩, ⟨traceStartSaysWhatIsSo.watch⟩]
  scenario := traceStartCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def deactivateTraceCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "DEACTIVATE TRACE" { what := "the sender deactivates a trace session" },
    knows 4 4 "gNB1" 1 "DEACTIVATE TRACE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 deactivateTraceExample.message]
def deactivateTraceSubject : Subject where
  title := "XnAP: DEACTIVATE TRACE"
  members := [⟨deactivateTracePassage.watch⟩, ⟨deactivateTraceComposition.watch⟩, ⟨deactivateTraceSaysWhatIsSo.watch⟩]
  scenario := deactivateTraceCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def cellTrafficTraceCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "CELL TRAFFIC TRACE" { what := "this is the information of a trace" },
    knows 4 4 "gNB1" 1 "CELL TRAFFIC TRACE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 cellTrafficTraceExample.message,
    sends 6 6 "gNB1" "gNB2" 1 { name := "CELL TRAFFIC TRACE", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7] },
    does 7 7 "gNB2" 1 "CELL TRAFFIC TRACE" { what := "uses the URI in the place of the Trace Collection Entity IP Address", ie := ["Trace Collection Entity URI"] },
    sends 8 8 "gNB1" "gNB2" 1 { name := "CELL TRAFFIC TRACE", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7] },
    does 9 9 "gNB2" 1 "CELL TRAFFIC TRACE" { what := "uses the IE", yes := false, ie := ["Trace Collection Entity IP Address"] }]
def cellTrafficTraceSubject : Subject where
  title := "XnAP: CELL TRAFFIC TRACE"
  members := [⟨cellTrafficTracePassage.watch⟩, ⟨cellTrafficTraceComposition.watch⟩, ⟨cellTrafficTraceContentAsSaid.watch⟩, ⟨cellTrafficTraceSaysWhatIsSo.watch⟩, ⟨cellTrafficTraceUse.watch⟩, ⟨cellTrafficTraceUseAdvised.watch⟩]
  scenario := cellTrafficTraceCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def scgFailureInformationReportCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "SCG FAILURE INFORMATION REPORT" { what := "the sender reports the failure of a PSCell change" },
    knows 4 4 "gNB1" 1 "SCG FAILURE INFORMATION REPORT" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 scgFailureInformationReportExample.message]
def scgFailureInformationReportSubject : Subject where
  title := "XnAP: SCG FAILURE INFORMATION REPORT"
  members := [⟨scgFailureInformationReportPassage.watch⟩, ⟨scgFailureInformationReportComposition.watch⟩, ⟨scgFailureInformationReportContentAsSaid.watch⟩, ⟨scgFailureInformationReportSaysWhatIsSo.watch⟩]
  scenario := scgFailureInformationReportCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def scgFailureTransferCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "SCG FAILURE TRANSFER" { what := "the root cause of the SCG failure may have occurred in the other nodes" },
    knows 4 4 "gNB1" 1 "SCG FAILURE TRANSFER" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 scgFailureTransferExample.message]
def scgFailureTransferSubject : Subject where
  title := "XnAP: SCG FAILURE TRANSFER"
  members := [⟨scgFailureTransferPassage.watch⟩, ⟨scgFailureTransferComposition.watch⟩, ⟨scgFailureTransferSaysWhatIsSo.watch⟩]
  scenario := scgFailureTransferCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def conditionalPscellChangeCancelCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "CONDITIONAL PSCELL CHANGE CANCEL" { what := "all the PSCells prepared in the target S-NG-RAN node for a conditional PSCell change are cancelled, and the message informs the source S-NG-RAN node" },
    knows 4 4 "gNB1" 1 "CONDITIONAL PSCELL CHANGE CANCEL" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 conditionalPscellChangeCancelExample.message]
def conditionalPscellChangeCancelSubject : Subject where
  title := "XnAP: CONDITIONAL PSCELL CHANGE CANCEL"
  members := [⟨conditionalPscellChangeCancelPassage.watch⟩, ⟨conditionalPscellChangeCancelComposition.watch⟩, ⟨conditionalPscellChangeCancelSaysWhatIsSo.watch⟩]
  scenario := conditionalPscellChangeCancelCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def rachIndicationCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "RACH INDICATION" { what := "RA reports, one or more, are available at the UE" },
    knows 4 4 "gNB1" 1 "RACH INDICATION" { what := "these are UEs from which the S-NG-RAN node is interested in an RA report", ie := ["RA Report Indication List"] },
    sends 5 5 "gNB1" "gNB2" 1 rachIndicationExample.message]
def rachIndicationSubject : Subject where
  title := "XnAP: RACH INDICATION"
  members := [⟨rachIndicationPassage.watch⟩, ⟨rachIndicationComposition.watch⟩, ⟨rachIndicationSaysWhatIsSo.watch⟩]
  scenario := rachIndicationCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
