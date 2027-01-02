import FiveG.Xnap.Ltm

/-! XnAP, L1/L2 triggered mobility: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The request and its answers, one after the other. -/
def ltmConfigurationUpdateCourse : List Event := [
    acts 1 1 "gNB1" 1 ["NG-RAN node1"],
    acts 2 2 "gNB2" 1 ["NG-RAN node2"],
    knows 3 3 "gNB1" 1 "LTM CONFIGURATION UPDATE" { what := "the sender updates LTM configuration data" },
    knows 4 4 "gNB1" 1 "LTM CONFIGURATION UPDATE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node 1 UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 ltmConfigurationUpdateExample.message,
    knows 6 6 "gNB2" 1 "LTM CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the sender acknowledges the update of the information of an LTM configuration" },
    knows 7 7 "gNB2" 1 "LTM CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node 1 UE XnAP ID"] },
    sends 8 8 "gNB2" "gNB1" 1 ltmConfigurationUpdateAcknowledgeExample.message,
    sends 9 9 "gNB1" "gNB2" 1 ltmConfigurationUpdateExample.message,
    knows 10 10 "gNB2" 1 "LTM CONFIGURATION UPDATE FAILURE" { what := "the LTM Configuration Update has failed" },
    knows 11 11 "gNB2" 1 "LTM CONFIGURATION UPDATE FAILURE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node 1 UE XnAP ID"] },
    sends 12 12 "gNB2" "gNB1" 1 ltmConfigurationUpdateFailureExample.message]
def ltmConfigurationUpdateSubject : Subject where
  title := "XnAP: LTM CONFIGURATION UPDATE, LTM CONFIGURATION UPDATE ACKNOWLEDGE, LTM CONFIGURATION UPDATE FAILURE"
  members := [⟨ltmConfigurationUpdatePassage.watch⟩, ⟨ltmConfigurationUpdateComposition.watch⟩, ⟨ltmConfigurationUpdateContentAsSaid.watch⟩, ⟨ltmConfigurationUpdateSaysWhatIsSo.watch⟩, ⟨ltmConfigurationUpdateLastTargetOnce.watch⟩, ⟨ltmConfigurationUpdateAcknowledgePassage.watch⟩, ⟨ltmConfigurationUpdateAcknowledgeComposition.watch⟩, ⟨ltmConfigurationUpdateAcknowledgeContentAsSaid.watch⟩, ⟨ltmConfigurationUpdateAcknowledgeSaysWhatIsSo.watch⟩, ⟨ltmConfigurationUpdateAcknowledgeAnswers.watch⟩, ⟨ltmConfigurationUpdateFailurePassage.watch⟩, ⟨ltmConfigurationUpdateFailureComposition.watch⟩, ⟨ltmConfigurationUpdateFailureSaysWhatIsSo.watch⟩, ⟨ltmConfigurationUpdateFailureAnswers.watch⟩]
  scenario := ltmConfigurationUpdateCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def taInformationTransferCourse : List Event := [
    acts 1 1 "gNB1" 1 ["NG-RAN node1"],
    acts 2 2 "gNB2" 1 ["NG-RAN node2"],
    knows 3 3 "gNB1" 1 "TA INFORMATION TRANSFER" { what := "these are a TA value and the information that goes with it" },
    sends 4 4 "gNB1" "gNB2" 1 taInformationTransferExample.message]
def taInformationTransferSubject : Subject where
  title := "XnAP: TA INFORMATION TRANSFER"
  members := [⟨taInformationTransferPassage.watch⟩, ⟨taInformationTransferComposition.watch⟩, ⟨taInformationTransferContentAsSaid.watch⟩, ⟨taInformationTransferSaysWhatIsSo.watch⟩]
  scenario := taInformationTransferCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def cellSwitchNotificationCourse : List Event := [
    acts 1 1 "gNB1" 1 ["source NG-RAN node"],
    acts 2 2 "gNB2" 1 ["target NG-RAN node"],
    knows 3 3 "gNB1" 1 "CELL SWITCH NOTIFICATION" { what := "the cell switch command to the UE is initiated" },
    knows 4 4 "gNB1" 1 "CELL SWITCH NOTIFICATION" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID reference"] },
    sends 5 5 "gNB1" "gNB2" 1 cellSwitchNotificationExample.message]
def cellSwitchNotificationSubject : Subject where
  title := "XnAP: CELL SWITCH NOTIFICATION"
  members := [⟨cellSwitchNotificationPassage.watch⟩, ⟨cellSwitchNotificationComposition.watch⟩, ⟨cellSwitchNotificationIesInTheirCase.watch⟩, ⟨cellSwitchNotificationContentAsSaid.watch⟩, ⟨cellSwitchNotificationSaysWhatIsSo.watch⟩]
  scenario := cellSwitchNotificationCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def ltmCancelCourse : List Event := [
    acts 1 1 "gNB1" 1 ["target NG-RAN node"],
    acts 2 2 "gNB2" 1 ["source NG-RAN node"],
    knows 3 3 "gNB1" 1 "LTM CANCEL" { what := "the sender cancels an LTM handover that is prepared already" },
    knows 4 4 "gNB1" 1 "LTM CANCEL" { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 ltmCancelExample.message]
def ltmCancelSubject : Subject where
  title := "XnAP: LTM CANCEL"
  members := [⟨ltmCancelPassage.watch⟩, ⟨ltmCancelComposition.watch⟩, ⟨ltmCancelSaysWhatIsSo.watch⟩]
  scenario := ltmCancelCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def csiRsCoordinationRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["NG-RAN node1"],
    acts 2 2 "gNB2" 1 ["NG-RAN node2"],
    knows 3 3 "gNB1" 1 "CSI-RS COORDINATION REQUEST" { what := "the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2 are to be coordinated" },
    knows 4 4 "gNB1" 1 "CSI-RS COORDINATION REQUEST" { what := "the source NG-RAN node allocated this ID", ie := ["NG-RAN node1 UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 csiRsCoordinationRequestExample.message,
    knows 6 6 "gNB2" 1 "CSI-RS COORDINATION RESPONSE" { what := "this coordinates the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2" },
    knows 7 7 "gNB2" 1 "CSI-RS COORDINATION RESPONSE" { what := "the source NG-RAN node allocated this ID", ie := ["NG-RAN node1 UE XnAP ID"] },
    sends 8 8 "gNB2" "gNB1" 1 csiRsCoordinationResponseExample.message]
def csiRsCoordinationRequestSubject : Subject where
  title := "XnAP: CSI-RS COORDINATION REQUEST, CSI-RS COORDINATION RESPONSE"
  members := [⟨csiRsCoordinationRequestPassage.watch⟩, ⟨csiRsCoordinationRequestComposition.watch⟩, ⟨csiRsCoordinationRequestContentAsSaid.watch⟩, ⟨csiRsCoordinationRequestSaysWhatIsSo.watch⟩, ⟨csiRsCoordinationResponsePassage.watch⟩, ⟨csiRsCoordinationResponseComposition.watch⟩, ⟨csiRsCoordinationResponseSaysWhatIsSo.watch⟩, ⟨csiRsCoordinationResponseAnswers.watch⟩]
  scenario := csiRsCoordinationRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
