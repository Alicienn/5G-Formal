import FiveG.Xnap.UeContext

/-! XnAP, paging, retrieval of the UE context and Xn-U addresses: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The message, and what its two nodes know and do. -/
def ranPagingCourse : List Event := [
    acts 1 1 "gNB1" 1 ["NG-RAN node1"],
    acts 2 2 "gNB2" 1 ["NG-RAN node2"],
    knows 3 3 "gNB1" 1 "RAN PAGING" { what := "a UE is to be paged" },
    knows 4 4 "gNB1" 1 "RAN PAGING" { what := "this is the RAN paging cycle of TS 36.304 and TS 38.304", ie := ["Paging DRX"] },
    sends 5 5 "gNB1" "gNB2" 1 ranPagingExample.message,
    sends 6 6 "gNB1" "gNB2" 1 { name := "RAN PAGING", ies := [group "Length-10" [word "Index Length-10" "1000000000"], num "UE RAN Paging Identity" 7, num "Paging DRX" 7, num "RAN Paging Area" 7, num "Extended UE Identity Index Value" 7, num "Further Extended UE Identity Index Value" 7] },
    does 7 7 "gNB2" 1 "RAN PAGING" { what := "uses the IE", yes := false, ie := ["Extended UE Identity Index Value"] }]
def ranPagingSubject : Subject where
  title := "XnAP: RAN PAGING"
  members := [⟨ranPagingPassage.watch⟩, ⟨ranPagingComposition.watch⟩, ⟨ranPagingSaysWhatIsSo.watch⟩, ⟨ranPagingUse.watch⟩]
  scenario := ranPagingCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def retrieveUeContextRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["new NG-RAN node"],
    acts 2 2 "gNB2" 1 ["old NG-RAN node"],
    knows 3 3 "gNB1" 1 "RETRIEVE UE CONTEXT REQUEST" { what := "the sender asks for the UE context to be transferred to it" },
    knows 4 4 "gNB1" 1 "RETRIEVE UE CONTEXT REQUEST" { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] },
    sends 5 5 "gNB1" "gNB2" 1 retrieveUeContextRequestExample.message,
    knows 6 6 "gNB2" 1 "RETRIEVE UE CONTEXT RESPONSE" { what := "this is the UE context, transferred to the new NG-RAN node" },
    knows 7 7 "gNB2" 1 "RETRIEVE UE CONTEXT RESPONSE" { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] },
    sends 8 8 "gNB2" "gNB1" 1 retrieveUeContextResponseExample.message,
    sends 9 9 "gNB1" "gNB2" 1 retrieveUeContextRequestExample.message,
    sends 10 10 "gNB2" "gNB1" 1 { name := "RETRIEVE UE CONTEXT RESPONSE", ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, num "GUAMI" 7, num "UE Context Information - Retrieve UE Context Response" 7, num "PC5 QoS Parameters" 7] },
    does 11 11 "gNB1" 1 "RETRIEVE UE CONTEXT RESPONSE" { what := "applies the IE though the UE is not authorised for NR V2X services", yes := false, ie := ["PC5 QoS Parameters"] },
    sends 12 12 "gNB1" "gNB2" 1 retrieveUeContextRequestExample.message,
    knows 13 13 "gNB2" 1 "RETRIEVE UE CONTEXT FAILURE" { what := "the retrieval of the UE context has failed" },
    knows 14 14 "gNB2" 1 "RETRIEVE UE CONTEXT FAILURE" { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] },
    sends 15 15 "gNB2" "gNB1" 1 retrieveUeContextFailureExample.message]
def retrieveUeContextRequestSubject : Subject where
  title := "XnAP: RETRIEVE UE CONTEXT REQUEST, RETRIEVE UE CONTEXT RESPONSE, RETRIEVE UE CONTEXT FAILURE"
  members := [⟨retrieveUeContextRequestPassage.watch⟩, ⟨retrieveUeContextRequestComposition.watch⟩, ⟨retrieveUeContextRequestSaysWhatIsSo.watch⟩, ⟨retrieveUeContextResponsePassage.watch⟩, ⟨retrieveUeContextResponseComposition.watch⟩, ⟨retrieveUeContextResponseSaysWhatIsSo.watch⟩, ⟨retrieveUeContextResponseUse.watch⟩, ⟨retrieveUeContextResponseAnswers.watch⟩, ⟨retrieveUeContextFailurePassage.watch⟩, ⟨retrieveUeContextFailureComposition.watch⟩, ⟨retrieveUeContextFailureContentAsSaid.watch⟩, ⟨retrieveUeContextFailureSaysWhatIsSo.watch⟩, ⟨retrieveUeContextFailureAnswers.watch⟩]
  scenario := retrieveUeContextRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def xnuAddressIndicationCourse : List Event := [
    acts 1 1 "gNB1" 1 ["new NG-RAN node"],
    acts 2 2 "gNB2" 1 ["old NG-RAN node"],
    knows 3 3 "gNB1" 1 "XN-U ADDRESS INDICATION" { what := "the target M-NG-RAN node decides to split a PDU session between the MN and the SN" },
    knows 4 4 "gNB1" 1 "XN-U ADDRESS INDICATION" { what := "this is data forwarding information, or, from an M-NG-RAN node, data forwarding or Xn-U bearer address information for SN-terminated bearers" },
    knows 5 5 "gNB1" 1 "XN-U ADDRESS INDICATION" { what := "the new NG-RAN node or the M-NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] },
    sends 6 6 "gNB1" "gNB2" 1 xnuAddressIndicationExample.message,
    sends 7 7 "gNB1" "gNB2" 1 { name := "XN-U ADDRESS INDICATION", ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, list "Xn-U Address Information per PDU Session Resources List" [[num "PDU Session ID" 7]], word "CHO MR-DC Indicator" "coordination-only"] },
    does 8 8 "gNB2" 1 "XN-U ADDRESS INDICATION" { what := "uses the IE", yes := false, ie := ["Xn-U Address Information per PDU Session Resources List"] }]
def xnuAddressIndicationSubject : Subject where
  title := "XnAP: XN-U ADDRESS INDICATION"
  members := [⟨xnuAddressIndicationPassage.watch⟩, ⟨xnuAddressIndicationComposition.watch⟩, ⟨xnuAddressIndicationIesInTheirCase.watch⟩, ⟨xnuAddressIndicationSaysWhatIsSo.watch⟩, ⟨xnuAddressIndicationUse.watch⟩]
  scenario := xnuAddressIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def ranMulticastGroupPagingCourse : List Event := [
    acts 1 1 "gNB1" 1 ["NG-RAN node1"],
    acts 2 2 "gNB2" 1 ["NG-RAN node2"],
    knows 3 3 "gNB1" 1 "RAN MULTICAST GROUP PAGING" { what := "UEs are to be paged for a multicast session" },
    sends 4 4 "gNB1" "gNB2" 1 ranMulticastGroupPagingExample.message]
def ranMulticastGroupPagingSubject : Subject where
  title := "XnAP: RAN MULTICAST GROUP PAGING"
  members := [⟨ranMulticastGroupPagingPassage.watch⟩, ⟨ranMulticastGroupPagingComposition.watch⟩, ⟨ranMulticastGroupPagingSaysWhatIsSo.watch⟩]
  scenario := ranMulticastGroupPagingCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def retrieveUeContextConfirmCourse : List Event := [
    acts 1 1 "gNB1" 1 ["new NG-RAN node"],
    acts 2 2 "gNB2" 1 ["old NG-RAN node"],
    knows 3 3 "gNB1" 1 "RETRIEVE UE CONTEXT CONFIRM" { what := "the message tells whether the new NG-RAN node keeps, when the RRC connection resumes, the S-NG-RAN node that the retrieval of the UE context named, or asks to end an SDT session with RACH without relocation of the UE context" },
    knows 4 4 "gNB1" 1 "RETRIEVE UE CONTEXT CONFIRM" { what := "the old NG-RAN node allocated this ID", ie := ["Old NG-RAN node UE XnAP ID reference"] },
    sends 5 5 "gNB1" "gNB2" 1 retrieveUeContextConfirmExample.message]
def retrieveUeContextConfirmSubject : Subject where
  title := "XnAP: RETRIEVE UE CONTEXT CONFIRM"
  members := [⟨retrieveUeContextConfirmPassage.watch⟩, ⟨retrieveUeContextConfirmComposition.watch⟩, ⟨retrieveUeContextConfirmSaysWhatIsSo.watch⟩]
  scenario := retrieveUeContextConfirmCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def partialUeContextTransferCourse : List Event := [
    acts 1 1 "gNB1" 1 ["old NG-RAN node"],
    acts 2 2 "gNB2" 1 ["new NG-RAN node"],
    knows 3 3 "gNB1" 1 "PARTIAL UE CONTEXT TRANSFER" { what := "this is a part of the UE context, transferred to the new NG-RAN node" },
    knows 4 4 "gNB1" 1 "PARTIAL UE CONTEXT TRANSFER" { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] },
    sends 5 5 "gNB1" "gNB2" 1 partialUeContextTransferExample.message,
    knows 6 6 "gNB2" 1 "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE" { what := "the sender acknowledges the part of the UE context that it was given, and may give data forwarding information for NR SDT" },
    knows 7 7 "gNB2" 1 "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE" { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] },
    sends 8 8 "gNB2" "gNB1" 1 partialUeContextTransferAcknowledgeExample.message,
    sends 9 9 "gNB1" "gNB2" 1 partialUeContextTransferExample.message,
    knows 10 10 "gNB2" 1 "PARTIAL UE CONTEXT TRANSFER FAILURE" { what := "the transfer of a part of the UE context has failed" },
    knows 11 11 "gNB2" 1 "PARTIAL UE CONTEXT TRANSFER FAILURE" { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] },
    sends 12 12 "gNB2" "gNB1" 1 partialUeContextTransferFailureExample.message]
def partialUeContextTransferSubject : Subject where
  title := "XnAP: PARTIAL UE CONTEXT TRANSFER, PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE, PARTIAL UE CONTEXT TRANSFER FAILURE"
  members := [⟨partialUeContextTransferPassage.watch⟩, ⟨partialUeContextTransferComposition.watch⟩, ⟨partialUeContextTransferSaysWhatIsSo.watch⟩, ⟨partialUeContextTransferAcknowledgePassage.watch⟩, ⟨partialUeContextTransferAcknowledgeComposition.watch⟩, ⟨partialUeContextTransferAcknowledgeContentAsSaid.watch⟩, ⟨partialUeContextTransferAcknowledgeSaysWhatIsSo.watch⟩, ⟨partialUeContextTransferAcknowledgeAnswers.watch⟩, ⟨partialUeContextTransferFailurePassage.watch⟩, ⟨partialUeContextTransferFailureComposition.watch⟩, ⟨partialUeContextTransferFailureSaysWhatIsSo.watch⟩, ⟨partialUeContextTransferFailureAnswers.watch⟩]
  scenario := partialUeContextTransferCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
