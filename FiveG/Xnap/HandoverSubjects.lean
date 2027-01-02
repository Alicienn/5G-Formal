import FiveG.Xnap.Handover

/-! XnAP, handover of a UE: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The request and its answers, one after the other. -/
def handoverRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["source NG-RAN node"],
    acts 2 2 "gNB2" 1 ["target NG-RAN node"],
    knows 3 3 "gNB1" 1 "HANDOVER REQUEST" { what := "the target NG-RAN node is an ng-eNB" },
    knows 4 4 "gNB1" 1 "HANDOVER REQUEST" { what := "the sender asks for resources to be prepared for a handover" },
    knows 5 5 "gNB1" 1 "HANDOVER REQUEST" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID reference"] },
    sends 6 6 "gNB1" "gNB2" 1 handoverRequestExample.message,
    sends 7 7 "gNB1" "gNB2" 1 { name := "HANDOVER REQUEST", ies := [num "Source NG-RAN node UE XnAP ID reference" 7, num "Cause" 7, num "Target Cell Global ID" 7, num "GUAMI" 7, group "UE Context Information" [num "NG-C UE associated Signalling reference" 7, num "Signalling TNL association address at source NG-C side" 7, num "UE Security Capabilities" 7, num "AS Security Information" 7, num "UE Aggregate Maximum Bit Rate" 7, num "PDU Session Resources To Be Setup List" 7, raw "RRC Context" [1], num "NR UE Sidelink Aggregate Maximum Bit Rate" 7], num "UE History Information" 7] },
    does 8 8 "gNB2" 1 "HANDOVER REQUEST" { what := "applies the IE though the UE is not authorised for NR V2X services", yes := false, ie := ["UE Context Information", "NR UE Sidelink Aggregate Maximum Bit Rate"] },
    knows 9 9 "gNB2" 1 "HANDOVER REQUEST ACKNOWLEDGE" { what := "the target NG-RAN node is an ng-eNB" },
    knows 10 10 "gNB2" 1 "HANDOVER REQUEST ACKNOWLEDGE" { what := "the sender has prepared these resources for the handover" },
    knows 11 11 "gNB2" 1 "HANDOVER REQUEST ACKNOWLEDGE" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] },
    sends 12 12 "gNB2" "gNB1" 1 handoverRequestAcknowledgeExample.message,
    sends 13 13 "gNB1" "gNB2" 1 handoverRequestExample.message,
    sends 14 14 "gNB2" "gNB1" 1 { name := "HANDOVER REQUEST ACKNOWLEDGE", ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "PDU Session Resources Admitted List" 7, raw "Target NG-RAN node To Source NG-RAN node Transparent Container" [1], group "Conditional Handover Information Acknowledge" [num "Requested Target Cell ID" 7, group "CHO-CPAC Information" [word "CHO-CPAC Configuration Indicator" "cho-only-not-prepared"]]] },
    does 15 15 "gNB1" 1 "HANDOVER REQUEST ACKNOWLEDGE" { what := "uses the IE", yes := false, ie := ["PDU Session Resources Admitted List"] },
    sends 16 16 "gNB1" "gNB2" 1 handoverRequestExample.message,
    knows 17 17 "gNB2" 1 "HANDOVER PREPARATION FAILURE" { what := "the preparation of the handover has failed" },
    knows 18 18 "gNB2" 1 "HANDOVER PREPARATION FAILURE" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] },
    sends 19 19 "gNB2" "gNB1" 1 handoverPreparationFailureExample.message]
def handoverRequestSubject : Subject where
  title := "XnAP: HANDOVER REQUEST, HANDOVER REQUEST ACKNOWLEDGE, HANDOVER PREPARATION FAILURE"
  members := [⟨handoverRequestPassage.watch⟩, ⟨handoverRequestComposition.watch⟩, ⟨handoverRequestIesInTheirCase.watch⟩, ⟨handoverRequestContentAsSaid.watch⟩, ⟨handoverRequestSaysWhatIsSo.watch⟩, ⟨handoverRequestUse.watch⟩, ⟨handoverRequestAcknowledgePassage.watch⟩, ⟨handoverRequestAcknowledgeComposition.watch⟩, ⟨handoverRequestAcknowledgeContentAsSaid.watch⟩, ⟨handoverRequestAcknowledgeSaysWhatIsSo.watch⟩, ⟨handoverRequestAcknowledgeUse.watch⟩, ⟨handoverRequestAcknowledgeAnswers.watch⟩, ⟨handoverPreparationFailurePassage.watch⟩, ⟨handoverPreparationFailureComposition.watch⟩, ⟨handoverPreparationFailureSaysWhatIsSo.watch⟩, ⟨handoverPreparationFailureAnswers.watch⟩]
  scenario := handoverRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def snStatusTransferCourse : List Event := [
    acts 1 1 "gNB1" 1 ["source NG-RAN node"],
    acts 2 2 "gNB2" 1 ["target NG-RAN node"],
    knows 3 3 "gNB1" 1 "SN STATUS TRANSFER" { what := "this is the status of the PDCP SN and of the HFN in UL and DL, and information for MRO, of a handover or of dual connectivity" },
    knows 4 4 "gNB1" 1 "SN STATUS TRANSFER" { what := "the source NG-RAN node allocated this ID for a handover, or for dual connectivity the node from which the DRB context is transferred", ie := ["Source NG-RAN node UE XnAP ID"] },
    knows 5 5 "gNB1" 1 "SN STATUS TRANSFER" { what := "this is for a handover" },
    sends 6 6 "gNB1" "gNB2" 1 snStatusTransferExample.message]
def snStatusTransferSubject : Subject where
  title := "XnAP: SN STATUS TRANSFER"
  members := [⟨snStatusTransferPassage.watch⟩, ⟨snStatusTransferComposition.watch⟩, ⟨snStatusTransferSaysWhatIsSo.watch⟩]
  scenario := snStatusTransferCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def ueContextReleaseCourse : List Event := [
    acts 1 1 "gNB1" 1 ["target NG-RAN node"],
    acts 2 2 "gNB2" 1 ["source NG-RAN node"],
    knows 3 3 "gNB1" 1 "UE CONTEXT RELEASE" { what := "the resources can be released" },
    knows 4 4 "gNB1" 1 "UE CONTEXT RELEASE" { what := "the source NG-RAN node allocated this ID for a handover, or the S-NG-RAN node for dual connectivity", ie := ["Source NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 ueContextReleaseExample.message]
def ueContextReleaseSubject : Subject where
  title := "XnAP: UE CONTEXT RELEASE"
  members := [⟨ueContextReleasePassage.watch⟩, ⟨ueContextReleaseComposition.watch⟩, ⟨ueContextReleaseSaysWhatIsSo.watch⟩]
  scenario := ueContextReleaseCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def handoverCancelCourse : List Event := [
    acts 1 1 "gNB1" 1 ["source NG-RAN node"],
    acts 2 2 "gNB2" 1 ["target NG-RAN node"],
    knows 3 3 "gNB1" 1 "HANDOVER CANCEL" { what := "the sender cancels a handover that is under way" },
    knows 4 4 "gNB1" 1 "HANDOVER CANCEL" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 handoverCancelExample.message]
def handoverCancelSubject : Subject where
  title := "XnAP: HANDOVER CANCEL"
  members := [⟨handoverCancelPassage.watch⟩, ⟨handoverCancelComposition.watch⟩, ⟨handoverCancelSaysWhatIsSo.watch⟩]
  scenario := handoverCancelCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def handoverSuccessCourse : List Event := [
    acts 1 1 "gNB1" 1 ["target NG-RAN node"],
    acts 2 2 "gNB2" 1 ["source NG-RAN node"],
    knows 3 3 "gNB1" 1 "HANDOVER SUCCESS" { what := "the UE has accessed the target NG-RAN node with success" },
    knows 4 4 "gNB1" 1 "HANDOVER SUCCESS" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 handoverSuccessExample.message]
def handoverSuccessSubject : Subject where
  title := "XnAP: HANDOVER SUCCESS"
  members := [⟨handoverSuccessPassage.watch⟩, ⟨handoverSuccessComposition.watch⟩, ⟨handoverSuccessSaysWhatIsSo.watch⟩]
  scenario := handoverSuccessCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def conditionalHandoverCancelCourse : List Event := [
    acts 1 1 "gNB1" 1 ["target NG-RAN node"],
    acts 2 2 "gNB2" 1 ["source NG-RAN node"],
    knows 3 3 "gNB1" 1 "CONDITIONAL HANDOVER CANCEL" { what := "the sender cancels a conditional handover, or a conditional reconfiguration, that is prepared already" },
    knows 4 4 "gNB1" 1 "CONDITIONAL HANDOVER CANCEL" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 conditionalHandoverCancelExample.message]
def conditionalHandoverCancelSubject : Subject where
  title := "XnAP: CONDITIONAL HANDOVER CANCEL"
  members := [⟨conditionalHandoverCancelPassage.watch⟩, ⟨conditionalHandoverCancelComposition.watch⟩, ⟨conditionalHandoverCancelSaysWhatIsSo.watch⟩, ⟨conditionalHandoverCancelAtMostEightInAll.watch⟩]
  scenario := conditionalHandoverCancelCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def earlyStatusTransferCourse : List Event := [
    acts 1 1 "gNB1" 1 ["source NG-RAN node"],
    acts 2 2 "gNB2" 1 ["target NG-RAN node"],
    knows 3 3 "gNB1" 1 "EARLY STATUS TRANSFER" { what := "this is the COUNT value of the DL SDUs forwarded in a DAPS handover, a conditional handover or a CPAC" },
    knows 4 4 "gNB1" 1 "EARLY STATUS TRANSFER" { what := "the source NG-RAN node allocated this ID for a handover", ie := ["Source NG-RAN node UE XnAP ID"] },
    knows 5 5 "gNB1" 1 "EARLY STATUS TRANSFER" { what := "this is a DAPS handover or a conditional handover" },
    sends 6 6 "gNB1" "gNB2" 1 earlyStatusTransferExample.message,
    sends 7 7 "gNB1" "gNB2" 1 { name := "EARLY STATUS TRANSFER", ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, group "DL Discarding" [list "DRBs Subject To DL Discarding List" [[num "DRB ID" 7, group "12 bits" [num "DISCARD DL COUNT Value" 7]]]]] },
    does 8 8 "gNB2" 1 "EARLY STATUS TRANSFER" { what := "discards the forwarded DL SDUs that have a lower COUNT than this value, with its PDCP SN of 12 bits", ie := ["DL Discarding", "DRBs Subject To DL Discarding List", "12 bits", "DISCARD DL COUNT Value"], place := [1] }]
def earlyStatusTransferSubject : Subject where
  title := "XnAP: EARLY STATUS TRANSFER"
  members := [⟨earlyStatusTransferPassage.watch⟩, ⟨earlyStatusTransferComposition.watch⟩, ⟨earlyStatusTransferSaysWhatIsSo.watch⟩, ⟨earlyStatusTransferUseAdvised.watch⟩]
  scenario := earlyStatusTransferCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
