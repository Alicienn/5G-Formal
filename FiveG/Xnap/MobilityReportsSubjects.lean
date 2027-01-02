import FiveG.Xnap.MobilityReports

/-! XnAP, failures, handover reports, resource status and mobility settings: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The message, and what its two nodes know and do. -/
def failureIndicationCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node2"],
    acts 2 2 "gNB2" 0 ["NG-RAN node1"],
    knows 3 3 "gNB1" 0 "FAILURE INDICATION" { what := "a UE whose connection failed at NG-RAN node1 tried an RRC re-establishment at the sender, or the sender received an RLF Report from it" },
    sends 4 4 "gNB1" "gNB2" 0 failureIndicationExample.message,
    sends 5 5 "gNB1" "gNB2" 0 { name := "FAILURE INDICATION", ies := [group "RRC Setup" [group "RRC Setup Reporting with RLF Report" [num "UE RLF Report Container" 7], num "UE RLF Report Container" 7]] },
    does 6 6 "gNB2" 0 "FAILURE INDICATION" { what := "uses the IE", yes := false, ie := ["RRC Setup", "UE RLF Report Container"] }]
def failureIndicationSubject : Subject where
  title := "XnAP: FAILURE INDICATION"
  members := [⟨failureIndicationPassage.watch⟩, ⟨failureIndicationComposition.watch⟩, ⟨failureIndicationSaysWhatIsSo.watch⟩, ⟨failureIndicationUse.watch⟩]
  scenario := failureIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def handoverReportCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "HANDOVER REPORT" { what := "the sender reports the failure of a handover, or another critical problem of mobility" },
    knows 4 4 "gNB1" 0 "HANDOVER REPORT" { what := "this is the cause that was used for the handover from NG-RAN node2", ie := ["Handover Cause"] },
    sends 5 5 "gNB1" "gNB2" 0 handoverReportExample.message,
    sends 6 6 "gNB1" "gNB2" 0 { name := "HANDOVER REPORT", ies := [word "Handover Report Type" "Too Late CHO with candidate SCG", num "Handover Cause" 7, num "Source cell CGI" 7, num "Target cell CGI" 7] },
    does 7 7 "gNB2" 0 "HANDOVER REPORT" { what := "uses the IE", yes := false, ie := ["Handover Cause"] }]
def handoverReportSubject : Subject where
  title := "XnAP: HANDOVER REPORT"
  members := [⟨handoverReportPassage.watch⟩, ⟨handoverReportComposition.watch⟩, ⟨handoverReportIesInTheirCase.watch⟩, ⟨handoverReportSaysWhatIsSo.watch⟩, ⟨handoverReportUse.watch⟩]
  scenario := handoverReportCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def resourceStatusRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "RESOURCE STATUS REQUEST" { what := "the measurement of this message is to start, with the parameters that it gives" },
    knows 4 4 "gNB1" 0 "RESOURCE STATUS REQUEST" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 5 5 "gNB1" "gNB2" 0 resourceStatusRequestExample.message,
    sends 6 6 "gNB1" "gNB2" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "NG-RAN node1 Measurement ID" 1, word "Registration Request" "start", word "Report Characteristics" "10000000000000000000000000000000"] },
    does 7 7 "gNB2" 0 "RESOURCE STATUS REQUEST" { what := "takes account of a bit after the sixth one", yes := false, ie := ["Report Characteristics"] },
    knows 8 8 "gNB2" 0 "RESOURCE STATUS RESPONSE" { what := "the measurement has started with success for all the measurement objects that it includes" },
    knows 9 9 "gNB2" 0 "RESOURCE STATUS RESPONSE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 10 10 "gNB2" "gNB1" 0 resourceStatusResponseExample.message,
    sends 11 11 "gNB1" "gNB2" 0 resourceStatusRequestExample.message,
    knows 12 12 "gNB2" 0 "RESOURCE STATUS FAILURE" { what := "the measurement cannot start for any measurement object that was asked for" },
    knows 13 13 "gNB2" 0 "RESOURCE STATUS FAILURE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 14 14 "gNB2" "gNB1" 0 resourceStatusFailureExample.message]
def resourceStatusRequestSubject : Subject where
  title := "XnAP: RESOURCE STATUS REQUEST, RESOURCE STATUS RESPONSE, RESOURCE STATUS FAILURE"
  members := [⟨resourceStatusRequestPassage.watch⟩, ⟨resourceStatusRequestComposition.watch⟩, ⟨resourceStatusRequestIesInTheirCase.watch⟩, ⟨resourceStatusRequestSaysWhatIsSo.watch⟩, ⟨resourceStatusRequestUse.watch⟩, ⟨resourceStatusResponsePassage.watch⟩, ⟨resourceStatusResponseComposition.watch⟩, ⟨resourceStatusResponseSaysWhatIsSo.watch⟩, ⟨resourceStatusResponseAnswers.watch⟩, ⟨resourceStatusFailurePassage.watch⟩, ⟨resourceStatusFailureComposition.watch⟩, ⟨resourceStatusFailureSaysWhatIsSo.watch⟩, ⟨resourceStatusFailureAnswers.watch⟩]
  scenario := resourceStatusRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def resourceStatusUpdateCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node2"],
    acts 2 2 "gNB2" 0 ["NG-RAN node1"],
    knows 3 3 "gNB1" 0 "RESOURCE STATUS UPDATE" { what := "these are results of the measurements that were asked for" },
    knows 4 4 "gNB1" 0 "RESOURCE STATUS UPDATE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 5 5 "gNB1" "gNB2" 0 resourceStatusUpdateExample.message]
def resourceStatusUpdateSubject : Subject where
  title := "XnAP: RESOURCE STATUS UPDATE"
  members := [⟨resourceStatusUpdatePassage.watch⟩, ⟨resourceStatusUpdateComposition.watch⟩, ⟨resourceStatusUpdateSaysWhatIsSo.watch⟩]
  scenario := resourceStatusUpdateCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def mobilityChangeRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "MOBILITY CHANGE REQUEST" { what := "the sender starts an adaptation of mobility parameters" },
    knows 4 4 "gNB1" 0 "MOBILITY CHANGE REQUEST" { what := "this is a change of the configuration that the sender proposes for the cell of NG-RAN node2", ie := ["NG-RAN node2 Proposed Mobility Parameters"] },
    sends 5 5 "gNB1" "gNB2" 0 mobilityChangeRequestExample.message,
    knows 6 6 "gNB2" 0 "MOBILITY CHANGE ACKNOWLEDGE" { what := "the mobility parameters that NG-RAN node1 proposed are accepted" },
    sends 7 7 "gNB2" "gNB1" 0 mobilityChangeAcknowledgeExample.message,
    sends 8 8 "gNB1" "gNB2" 0 mobilityChangeRequestExample.message,
    knows 9 9 "gNB2" 0 "MOBILITY CHANGE FAILURE" { what := "the mobility parameters that NG-RAN node1 proposed are refused" },
    sends 10 10 "gNB2" "gNB1" 0 mobilityChangeFailureExample.message]
def mobilityChangeRequestSubject : Subject where
  title := "XnAP: MOBILITY CHANGE REQUEST, MOBILITY CHANGE ACKNOWLEDGE, MOBILITY CHANGE FAILURE"
  members := [⟨mobilityChangeRequestPassage.watch⟩, ⟨mobilityChangeRequestComposition.watch⟩, ⟨mobilityChangeRequestSaysWhatIsSo.watch⟩, ⟨mobilityChangeAcknowledgePassage.watch⟩, ⟨mobilityChangeAcknowledgeComposition.watch⟩, ⟨mobilityChangeAcknowledgeSaysWhatIsSo.watch⟩, ⟨mobilityChangeAcknowledgeAnswers.watch⟩, ⟨mobilityChangeFailurePassage.watch⟩, ⟨mobilityChangeFailureComposition.watch⟩, ⟨mobilityChangeFailureSaysWhatIsSo.watch⟩, ⟨mobilityChangeFailureAnswers.watch⟩]
  scenario := mobilityChangeRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def accessAndMobilityIndicationCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "ACCESS AND MOBILITY INDICATION" { what := "this is information on access and mobility" },
    sends 4 4 "gNB1" "gNB2" 0 accessAndMobilityIndicationExample.message]
def accessAndMobilityIndicationSubject : Subject where
  title := "XnAP: ACCESS AND MOBILITY INDICATION"
  members := [⟨accessAndMobilityIndicationPassage.watch⟩, ⟨accessAndMobilityIndicationComposition.watch⟩, ⟨accessAndMobilityIndicationContentAsSaid.watch⟩, ⟨accessAndMobilityIndicationSaysWhatIsSo.watch⟩]
  scenario := accessAndMobilityIndicationCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
