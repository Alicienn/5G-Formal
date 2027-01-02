import FiveG.Xnap.SecondaryNode

/-! XnAP, addition and modification of the S-NG-RAN node: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The request and its answers, one after the other. -/
def sNodeAdditionRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE ADDITION REQUEST" { what := "the sender asks for resources to be prepared for the dual connectivity of this UE" },
    knows 4 4 "gNB1" 1 "S-NODE ADDITION REQUEST" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 sNodeAdditionRequestExample.message,
    sends 6 6 "gNB1" "gNB2" 1 { name := "S-NODE ADDITION REQUEST", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "UE Security Capabilities" 7, num "S-NG-RAN node Security Key" 7, num "S-NG-RAN node UE Aggregate Maximum Bit Rate" 7, list "PDU Session Resources To Be Added List" [[num "PDU Session ID" 7, num "S-NSSAI" 7]], raw "M-NG-RAN node to S-NG-RAN node Container" [1], group "Conditional PSCell Addition Information Request" [num "Maximum Number of PSCells To Prepare" 1, num "S-CPAC Request Information" 7]] },
    does 7 7 "gNB2" 1 "S-NODE ADDITION REQUEST" { what := "uses the IE", yes := false, ie := ["S-NG-RAN node Security Key"] },
    knows 8 8 "gNB2" 1 "S-NODE ADDITION REQUEST ACKNOWLEDGE" { what := "the sender confirms the preparation of the addition of the S-NG-RAN node" },
    knows 9 9 "gNB2" 1 "S-NODE ADDITION REQUEST ACKNOWLEDGE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 10 10 "gNB2" "gNB1" 1 sNodeAdditionRequestAcknowledgeExample.message,
    sends 11 11 "gNB1" "gNB2" 1 sNodeAdditionRequestExample.message,
    sends 12 12 "gNB2" "gNB1" 1 { name := "S-NODE ADDITION REQUEST ACKNOWLEDGE", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]], raw "S-NG-RAN node to M-NG-RAN node Container" [1]] },
    does 13 13 "gNB1" 1 "S-NODE ADDITION REQUEST ACKNOWLEDGE" { what := "applies the abnormal conditions of 8.3.1.4 to the item", ie := ["PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], place := [1] },
    sends 14 14 "gNB1" "gNB2" 1 sNodeAdditionRequestExample.message,
    knows 15 15 "gNB2" 1 "S-NODE ADDITION REQUEST REJECT" { what := "the preparation of the addition of the S-NG-RAN node has failed" },
    knows 16 16 "gNB2" 1 "S-NODE ADDITION REQUEST REJECT" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 17 17 "gNB2" "gNB1" 1 sNodeAdditionRequestRejectExample.message]
def sNodeAdditionRequestSubject : Subject where
  title := "XnAP: S-NODE ADDITION REQUEST, S-NODE ADDITION REQUEST ACKNOWLEDGE, S-NODE ADDITION REQUEST REJECT"
  members := [⟨sNodeAdditionRequestPassage.watch⟩, ⟨sNodeAdditionRequestComposition.watch⟩, ⟨sNodeAdditionRequestIesInTheirCase.watch⟩, ⟨sNodeAdditionRequestContentAsSaid.watch⟩, ⟨sNodeAdditionRequestSaysWhatIsSo.watch⟩, ⟨sNodeAdditionRequestUse.watch⟩, ⟨sNodeAdditionRequestAcknowledgePassage.watch⟩, ⟨sNodeAdditionRequestAcknowledgeComposition.watch⟩, ⟨sNodeAdditionRequestAcknowledgeContentAsSaid.watch⟩, ⟨sNodeAdditionRequestAcknowledgeSaysWhatIsSo.watch⟩, ⟨sNodeAdditionRequestAcknowledgeUse.watch⟩, ⟨sNodeAdditionRequestAcknowledgeAnswers.watch⟩, ⟨sNodeAdditionRequestRejectPassage.watch⟩, ⟨sNodeAdditionRequestRejectComposition.watch⟩, ⟨sNodeAdditionRequestRejectSaysWhatIsSo.watch⟩, ⟨sNodeAdditionRequestRejectAnswers.watch⟩]
  scenario := sNodeAdditionRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def sNodeReconfigurationCompleteCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE RECONFIGURATION COMPLETE" { what := "the message tells whether the UE applied the configuration that the S-NG-RAN node asked for" },
    knows 4 4 "gNB1" 1 "S-NODE RECONFIGURATION COMPLETE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 sNodeReconfigurationCompleteExample.message]
def sNodeReconfigurationCompleteSubject : Subject where
  title := "XnAP: S-NODE RECONFIGURATION COMPLETE"
  members := [⟨sNodeReconfigurationCompletePassage.watch⟩, ⟨sNodeReconfigurationCompleteComposition.watch⟩, ⟨sNodeReconfigurationCompleteContentAsSaid.watch⟩, ⟨sNodeReconfigurationCompleteSaysWhatIsSo.watch⟩]
  scenario := sNodeReconfigurationCompleteCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def sNodeModificationRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE MODIFICATION REQUEST" { what := "the receiver is the candidate SN" },
    knows 4 4 "gNB1" 1 "S-NODE MODIFICATION REQUEST" { what := "the sender asks to prepare a modification of the resources of the S-NG-RAN node for this UE, or asks for the current SCG configuration, or gives information related to an S-RLF" },
    knows 5 5 "gNB1" 1 "S-NODE MODIFICATION REQUEST" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 6 6 "gNB1" "gNB2" 1 sNodeModificationRequestExample.message,
    sends 7 7 "gNB1" "gNB2" 1 { name := "S-NODE MODIFICATION REQUEST", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "UE Context Information" [num "S-NG-RAN node Security Key" 7], group "Conditional PSCell Addition Information Modification Request" [num "S-CPAC Request Information" 7]] },
    does 8 8 "gNB2" 1 "S-NODE MODIFICATION REQUEST" { what := "uses the IE", yes := false, ie := ["UE Context Information", "S-NG-RAN node Security Key"] },
    knows 9 9 "gNB2" 1 "S-NODE MODIFICATION REQUEST ACKNOWLEDGE" { what := "the sender is the target SN" },
    knows 10 10 "gNB2" 1 "S-NODE MODIFICATION REQUEST ACKNOWLEDGE" { what := "the sender confirms the request to modify its resources for this UE" },
    knows 11 11 "gNB2" 1 "S-NODE MODIFICATION REQUEST ACKNOWLEDGE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 12 12 "gNB2" "gNB1" 1 sNodeModificationRequestAcknowledgeExample.message,
    sends 13 13 "gNB1" "gNB2" 1 sNodeModificationRequestExample.message,
    sends 14 14 "gNB2" "gNB1" 1 { name := "S-NODE MODIFICATION REQUEST ACKNOWLEDGE", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "PDU Session Resources Admitted List" [list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]]]] },
    does 15 15 "gNB1" 1 "S-NODE MODIFICATION REQUEST ACKNOWLEDGE" { what := "applies the abnormal conditions of 8.3.3.4 to the item", ie := ["PDU Session Resources Admitted List", "PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], place := [1] },
    sends 16 16 "gNB1" "gNB2" 1 sNodeModificationRequestExample.message,
    knows 17 17 "gNB2" 1 "S-NODE MODIFICATION REQUEST REJECT" { what := "the preparation of the modification of the S-NG-RAN node, which the M-NG-RAN node initiated, has failed" },
    knows 18 18 "gNB2" 1 "S-NODE MODIFICATION REQUEST REJECT" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 19 19 "gNB2" "gNB1" 1 sNodeModificationRequestRejectExample.message]
def sNodeModificationRequestSubject : Subject where
  title := "XnAP: S-NODE MODIFICATION REQUEST, S-NODE MODIFICATION REQUEST ACKNOWLEDGE, S-NODE MODIFICATION REQUEST REJECT"
  members := [⟨sNodeModificationRequestPassage.watch⟩, ⟨sNodeModificationRequestComposition.watch⟩, ⟨sNodeModificationRequestIesAllowed.watch⟩, ⟨sNodeModificationRequestContentAsSaid.watch⟩, ⟨sNodeModificationRequestSaysWhatIsSo.watch⟩, ⟨sNodeModificationRequestUse.watch⟩, ⟨sNodeModificationRequestAcknowledgePassage.watch⟩, ⟨sNodeModificationRequestAcknowledgeComposition.watch⟩, ⟨sNodeModificationRequestAcknowledgeIesAllowed.watch⟩, ⟨sNodeModificationRequestAcknowledgeContentAsSaid.watch⟩, ⟨sNodeModificationRequestAcknowledgeSaysWhatIsSo.watch⟩, ⟨sNodeModificationRequestAcknowledgeUse.watch⟩, ⟨sNodeModificationRequestAcknowledgeAnswers.watch⟩, ⟨sNodeModificationRequestRejectPassage.watch⟩, ⟨sNodeModificationRequestRejectComposition.watch⟩, ⟨sNodeModificationRequestRejectSaysWhatIsSo.watch⟩, ⟨sNodeModificationRequestRejectAnswers.watch⟩]
  scenario := sNodeModificationRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def sNodeModificationRequiredCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE MODIFICATION REQUIRED" { what := "the sender is the candidate SN" },
    knows 4 4 "gNB1" 1 "S-NODE MODIFICATION REQUIRED" { what := "the sender asks for a modification of its resources for this UE" },
    knows 5 5 "gNB1" 1 "S-NODE MODIFICATION REQUIRED" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 6 6 "gNB1" "gNB2" 1 sNodeModificationRequiredExample.message,
    sends 7 7 "gNB1" "gNB2" 1 { name := "S-NODE MODIFICATION REQUIRED", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, list "PDU Session Resources To Be Modified List" [[num "PDU Session ID" 7]]] },
    does 8 8 "gNB2" 1 "S-NODE MODIFICATION REQUIRED" { what := "applies the abnormal conditions of 8.3.4.4 to the item", ie := ["PDU Session Resources To Be Modified List", "PDU Session Resource Modification Required Info - SN terminated"], place := [1] },
    knows 9 9 "gNB2" 1 "S-NODE MODIFICATION CONFIRM" { what := "the modification has succeeded" },
    knows 10 10 "gNB2" 1 "S-NODE MODIFICATION CONFIRM" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 11 11 "gNB2" "gNB1" 1 sNodeModificationConfirmExample.message,
    sends 12 12 "gNB1" "gNB2" 1 sNodeModificationRequiredExample.message,
    sends 13 13 "gNB2" "gNB1" 1 { name := "S-NODE MODIFICATION CONFIRM", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU sessions Admitted To Be Modified List" [[num "PDU Session ID" 7]]] },
    does 14 14 "gNB1" 1 "S-NODE MODIFICATION CONFIRM" { what := "applies the abnormal conditions of 8.3.4.4 to the item", ie := ["PDU sessions Admitted To Be Modified List", "PDU Session Resource Modification Confirm Info - SN terminated"], place := [1] },
    sends 15 15 "gNB1" "gNB2" 1 sNodeModificationRequiredExample.message,
    knows 16 16 "gNB2" 1 "S-NODE MODIFICATION REFUSE" { what := "the modification of the S-NG-RAN node, which this node initiated, has failed" },
    knows 17 17 "gNB2" 1 "S-NODE MODIFICATION REFUSE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 18 18 "gNB2" "gNB1" 1 sNodeModificationRefuseExample.message]
def sNodeModificationRequiredSubject : Subject where
  title := "XnAP: S-NODE MODIFICATION REQUIRED, S-NODE MODIFICATION CONFIRM, S-NODE MODIFICATION REFUSE"
  members := [⟨sNodeModificationRequiredPassage.watch⟩, ⟨sNodeModificationRequiredComposition.watch⟩, ⟨sNodeModificationRequiredIesAllowed.watch⟩, ⟨sNodeModificationRequiredContentAsSaid.watch⟩, ⟨sNodeModificationRequiredSaysWhatIsSo.watch⟩, ⟨sNodeModificationRequiredUse.watch⟩, ⟨sNodeModificationConfirmPassage.watch⟩, ⟨sNodeModificationConfirmComposition.watch⟩, ⟨sNodeModificationConfirmContentAsSaid.watch⟩, ⟨sNodeModificationConfirmSaysWhatIsSo.watch⟩, ⟨sNodeModificationConfirmUse.watch⟩, ⟨sNodeModificationConfirmAnswers.watch⟩, ⟨sNodeModificationRefusePassage.watch⟩, ⟨sNodeModificationRefuseComposition.watch⟩, ⟨sNodeModificationRefuseContentAsSaid.watch⟩, ⟨sNodeModificationRefuseSaysWhatIsSo.watch⟩, ⟨sNodeModificationRefuseAnswers.watch⟩]
  scenario := sNodeModificationRequiredCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
