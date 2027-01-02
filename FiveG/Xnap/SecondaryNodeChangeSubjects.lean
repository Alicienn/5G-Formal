import FiveG.Xnap.SecondaryNodeChange

/-! XnAP, change and release of the S-NG-RAN node, counter check and RRC transfer: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The request and its answers, one after the other. -/
def sNodeChangeRequiredCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE CHANGE REQUIRED" { what := "the sender triggers a change of the S-NG-RAN node" },
    knows 4 4 "gNB1" 1 "S-NODE CHANGE REQUIRED" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 sNodeChangeRequiredExample.message,
    sends 6 6 "gNB1" "gNB2" 1 { name := "S-NODE CHANGE REQUIRED", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Target S-NG-RAN node ID" 7, num "Cause" 7, raw "S-NG-RAN node to M-NG-RAN node Container" [1], group "Conditional PSCell Change Information Required" [list "Multiple Target S-NG-RAN Node List" [[num "Target S-NG-RAN node ID" 7, word "CPC Indicator" "CPC-initiation", num "Maximum Number of PSCells To Prepare" 1, raw "S-NG-RAN node to M-NG-RAN node Container" [1]]]]] },
    does 7 7 "gNB2" 1 "S-NODE CHANGE REQUIRED" { what := "uses the IE", yes := false, ie := ["Target S-NG-RAN node ID"] },
    knows 8 8 "gNB2" 1 "S-NODE CHANGE CONFIRM" { what := "several candidate target SNs are prepared, in an inter-SN CPC or an inter-SN SCG LTM that the SN initiated" },
    knows 9 9 "gNB2" 1 "S-NODE CHANGE CONFIRM" { what := "the preparation of the change of the S-NG-RAN node, which this node initiated, has succeeded" },
    knows 10 10 "gNB2" 1 "S-NODE CHANGE CONFIRM" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 11 11 "gNB2" "gNB1" 1 sNodeChangeConfirmExample.message,
    sends 12 12 "gNB1" "gNB2" 1 sNodeChangeRequiredExample.message,
    sends 13 13 "gNB2" "gNB1" 1 { name := "S-NODE CHANGE CONFIRM", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session SN Change Confirm List" [[num "PDU Session ID" 7]]] },
    does 14 14 "gNB1" 1 "S-NODE CHANGE CONFIRM" { what := "applies the abnormal conditions of 8.3.5.4 to the item", ie := ["PDU Session SN Change Confirm List", "PDU Session Resource Change Confirm Info - SN terminated"], place := [1] },
    sends 15 15 "gNB1" "gNB2" 1 sNodeChangeRequiredExample.message,
    knows 16 16 "gNB2" 1 "S-NODE CHANGE REFUSE" { what := "the preparation of the change of the S-NG-RAN node, which this node initiated, has failed" },
    knows 17 17 "gNB2" 1 "S-NODE CHANGE REFUSE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 18 18 "gNB2" "gNB1" 1 sNodeChangeRefuseExample.message]
def sNodeChangeRequiredSubject : Subject where
  title := "XnAP: S-NODE CHANGE REQUIRED, S-NODE CHANGE CONFIRM, S-NODE CHANGE REFUSE"
  members := [⟨sNodeChangeRequiredPassage.watch⟩, ⟨sNodeChangeRequiredComposition.watch⟩, ⟨sNodeChangeRequiredContentAsSaid.watch⟩, ⟨sNodeChangeRequiredSaysWhatIsSo.watch⟩, ⟨sNodeChangeRequiredUse.watch⟩, ⟨sNodeChangeConfirmPassage.watch⟩, ⟨sNodeChangeConfirmComposition.watch⟩, ⟨sNodeChangeConfirmIesInTheirCase.watch⟩, ⟨sNodeChangeConfirmContentAsSaid.watch⟩, ⟨sNodeChangeConfirmSaysWhatIsSo.watch⟩, ⟨sNodeChangeConfirmUse.watch⟩, ⟨sNodeChangeConfirmAnswers.watch⟩, ⟨sNodeChangeRefusePassage.watch⟩, ⟨sNodeChangeRefuseComposition.watch⟩, ⟨sNodeChangeRefuseSaysWhatIsSo.watch⟩, ⟨sNodeChangeRefuseAnswers.watch⟩]
  scenario := sNodeChangeRequiredCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def sNodeReleaseRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE RELEASE REQUEST" { what := "the sender asks for resources to be released" },
    knows 4 4 "gNB1" 1 "S-NODE RELEASE REQUEST" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 sNodeReleaseRequestExample.message,
    knows 6 6 "gNB2" 1 "S-NODE RELEASE REQUEST ACKNOWLEDGE" { what := "the sender confirms the request to release its resources" },
    knows 7 7 "gNB2" 1 "S-NODE RELEASE REQUEST ACKNOWLEDGE" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 8 8 "gNB2" "gNB1" 1 sNodeReleaseRequestAcknowledgeExample.message,
    sends 9 9 "gNB1" "gNB2" 1 sNodeReleaseRequestExample.message,
    knows 10 10 "gNB2" 1 "S-NODE RELEASE REJECT" { what := "the sender rejects the request to release its resources" },
    knows 11 11 "gNB2" 1 "S-NODE RELEASE REJECT" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 12 12 "gNB2" "gNB1" 1 sNodeReleaseRejectExample.message]
def sNodeReleaseRequestSubject : Subject where
  title := "XnAP: S-NODE RELEASE REQUEST, S-NODE RELEASE REQUEST ACKNOWLEDGE, S-NODE RELEASE REJECT"
  members := [⟨sNodeReleaseRequestPassage.watch⟩, ⟨sNodeReleaseRequestComposition.watch⟩, ⟨sNodeReleaseRequestContentAsSaid.watch⟩, ⟨sNodeReleaseRequestSaysWhatIsSo.watch⟩, ⟨sNodeReleaseRequestAcknowledgePassage.watch⟩, ⟨sNodeReleaseRequestAcknowledgeComposition.watch⟩, ⟨sNodeReleaseRequestAcknowledgeSaysWhatIsSo.watch⟩, ⟨sNodeReleaseRequestAcknowledgeAnswers.watch⟩, ⟨sNodeReleaseRejectPassage.watch⟩, ⟨sNodeReleaseRejectComposition.watch⟩, ⟨sNodeReleaseRejectSaysWhatIsSo.watch⟩, ⟨sNodeReleaseRejectAnswers.watch⟩]
  scenario := sNodeReleaseRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def sNodeReleaseRequiredCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE RELEASE REQUIRED" { what := "the sender asks for the release of all the resources of this UE at the S-NG-RAN node" },
    knows 4 4 "gNB1" 1 "S-NODE RELEASE REQUIRED" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 sNodeReleaseRequiredExample.message,
    knows 6 6 "gNB2" 1 "S-NODE RELEASE CONFIRM" { what := "the sender confirms the release of all the resources of this UE at the S-NG-RAN node" },
    knows 7 7 "gNB2" 1 "S-NODE RELEASE CONFIRM" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 8 8 "gNB2" "gNB1" 1 sNodeReleaseConfirmExample.message]
def sNodeReleaseRequiredSubject : Subject where
  title := "XnAP: S-NODE RELEASE REQUIRED, S-NODE RELEASE CONFIRM"
  members := [⟨sNodeReleaseRequiredPassage.watch⟩, ⟨sNodeReleaseRequiredComposition.watch⟩, ⟨sNodeReleaseRequiredContentAsSaid.watch⟩, ⟨sNodeReleaseRequiredSaysWhatIsSo.watch⟩, ⟨sNodeReleaseConfirmPassage.watch⟩, ⟨sNodeReleaseConfirmComposition.watch⟩, ⟨sNodeReleaseConfirmSaysWhatIsSo.watch⟩, ⟨sNodeReleaseConfirmAnswers.watch⟩]
  scenario := sNodeReleaseRequiredCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def sNodeCounterCheckRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["S-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["M-NG-RAN node"],
    knows 3 3 "gNB1" 1 "S-NODE COUNTER CHECK REQUEST" { what := "the sender asks to verify the PDCP COUNTs of SN-terminated bearers established in the S-NG-RAN node" },
    knows 4 4 "gNB1" 1 "S-NODE COUNTER CHECK REQUEST" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 sNodeCounterCheckRequestExample.message]
def sNodeCounterCheckRequestSubject : Subject where
  title := "XnAP: S-NODE COUNTER CHECK REQUEST"
  members := [⟨sNodeCounterCheckRequestPassage.watch⟩, ⟨sNodeCounterCheckRequestComposition.watch⟩, ⟨sNodeCounterCheckRequestSaysWhatIsSo.watch⟩]
  scenario := sNodeCounterCheckRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def rrcTransferCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "RRC TRANSFER" { what := "the message carries an RRC message, or reports to the M-NG-RAN node whether the DL RRC messages are delivered, or forwards QoE measurement results, RAN visible or not, that the UE gave" },
    knows 4 4 "gNB1" 1 "RRC TRANSFER" { what := "the M-NG-RAN node or the new NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    knows 5 5 "gNB1" 1 "RRC TRANSFER" { what := "this is for dual connectivity" },
    sends 6 6 "gNB1" "gNB2" 1 rrcTransferExample.message,
    sends 7 7 "gNB1" "gNB2" 1 { name := "RRC TRANSFER", ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "SDT SRB between New NG-RAN node and Old NG-RAN node" [raw "RRC Container" [1], num "SRB ID" 2]] },
    does 8 8 "gNB2" 1 "RRC TRANSFER" { what := "uses the IE though its value is not 2", yes := false, ie := ["SDT SRB between New NG-RAN node and Old NG-RAN node", "SRB ID"] }]
def rrcTransferSubject : Subject where
  title := "XnAP: RRC TRANSFER"
  members := [⟨rrcTransferPassage.watch⟩, ⟨rrcTransferComposition.watch⟩, ⟨rrcTransferContentAsSaid.watch⟩, ⟨rrcTransferSaysWhatIsSo.watch⟩, ⟨rrcTransferUse.watch⟩]
  scenario := rrcTransferCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
