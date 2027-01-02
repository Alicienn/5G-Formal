import FiveG.Xnap.Iab

/-! XnAP, IAB: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The message, and what its two nodes know and do. -/
def f1cTrafficTransferCourse : List Event := [
    acts 1 1 "gNB1" 1 ["M-NG-RAN node"],
    acts 2 2 "gNB2" 1 ["S-NG-RAN node"],
    knows 3 3 "gNB1" 1 "F1-C TRAFFIC TRANSFER" { what := "this is F1-C traffic to or from an IAB-node in dual connectivity" },
    knows 4 4 "gNB1" 1 "F1-C TRAFFIC TRANSFER" { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 f1cTrafficTransferExample.message]
def f1cTrafficTransferSubject : Subject where
  title := "XnAP: F1-C TRAFFIC TRANSFER"
  members := [⟨f1cTrafficTransferPassage.watch⟩, ⟨f1cTrafficTransferComposition.watch⟩, ⟨f1cTrafficTransferContentAsSaid.watch⟩, ⟨f1cTrafficTransferSaysWhatIsSo.watch⟩]
  scenario := f1cTrafficTransferCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def iabTransportMigrationManagementRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["F1-terminating IAB-donor"],
    acts 2 2 "gNB2" 1 ["non-F1-terminating IAB-donor"],
    knows 3 3 "gNB1" 1 "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST" { what := "the sender has nothing but the BAP address of the mobile IAB-MT, and not the UE XnAP ID that the RRC-terminating IAB-donor assigned for it" },
    knows 4 4 "gNB1" 1 "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST" { what := "the sender sets up, modifies or releases the configuration for the migration of the traffic of the boundary IAB-node and of its descendants between the two IAB-donors" },
    knows 5 5 "gNB1" 1 "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST" { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-donor UE XnAP ID"] },
    sends 6 6 "gNB1" "gNB2" 1 iabTransportMigrationManagementRequestExample.message,
    knows 7 7 "gNB2" 1 "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE" { what := "these are configurations for the transport of the offloaded traffic between the donors of the boundary IAB-node" },
    knows 8 8 "gNB2" 1 "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE" { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-Donor UE XnAP ID"] },
    sends 9 9 "gNB2" "gNB1" 1 iabTransportMigrationManagementResponseExample.message,
    sends 10 10 "gNB1" "gNB2" 1 iabTransportMigrationManagementRequestExample.message,
    knows 11 11 "gNB2" 1 "IAB TRANSPORT MIGRATION MANAGEMENT REJECT" { what := "the IAB Transport Migration Management has failed" },
    knows 12 12 "gNB2" 1 "IAB TRANSPORT MIGRATION MANAGEMENT REJECT" { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-Donor UE XnAP ID"] },
    sends 13 13 "gNB2" "gNB1" 1 iabTransportMigrationManagementRejectExample.message]
def iabTransportMigrationManagementRequestSubject : Subject where
  title := "XnAP: IAB TRANSPORT MIGRATION MANAGEMENT REQUEST, IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE, IAB TRANSPORT MIGRATION MANAGEMENT REJECT"
  members := [⟨iabTransportMigrationManagementRequestPassage.watch⟩, ⟨iabTransportMigrationManagementRequestComposition.watch⟩, ⟨iabTransportMigrationManagementRequestIesInTheirCase.watch⟩, ⟨iabTransportMigrationManagementRequestSaysWhatIsSo.watch⟩, ⟨iabTransportMigrationManagementResponsePassage.watch⟩, ⟨iabTransportMigrationManagementResponseComposition.watch⟩, ⟨iabTransportMigrationManagementResponseSaysWhatIsSo.watch⟩, ⟨iabTransportMigrationManagementResponseAnswers.watch⟩, ⟨iabTransportMigrationManagementRejectPassage.watch⟩, ⟨iabTransportMigrationManagementRejectComposition.watch⟩, ⟨iabTransportMigrationManagementRejectSaysWhatIsSo.watch⟩, ⟨iabTransportMigrationManagementRejectAnswers.watch⟩]
  scenario := iabTransportMigrationManagementRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def iabTransportMigrationModificationRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["non-F1-terminating IAB-donor"],
    acts 2 2 "gNB2" 1 ["F1-terminating IAB-donor"],
    knows 3 3 "gNB1" 1 "IAB TRANSPORT MIGRATION MODIFICATION REQUEST" { what := "the sender modifies or releases the configuration for the migrated traffic of the boundary IAB-node or of a descendant" },
    knows 4 4 "gNB1" 1 "IAB TRANSPORT MIGRATION MODIFICATION REQUEST" { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-donor UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 iabTransportMigrationModificationRequestExample.message,
    knows 6 6 "gNB2" 1 "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE" { what := "the sender acknowledges the update of the configuration that the non-F1-terminating IAB-donor asked for" },
    knows 7 7 "gNB2" 1 "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE" { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-donor UE XnAP ID"] },
    sends 8 8 "gNB2" "gNB1" 1 iabTransportMigrationModificationResponseExample.message]
def iabTransportMigrationModificationRequestSubject : Subject where
  title := "XnAP: IAB TRANSPORT MIGRATION MODIFICATION REQUEST, IAB TRANSPORT MIGRATION MODIFICATION RESPONSE"
  members := [⟨iabTransportMigrationModificationRequestPassage.watch⟩, ⟨iabTransportMigrationModificationRequestComposition.watch⟩, ⟨iabTransportMigrationModificationRequestSaysWhatIsSo.watch⟩, ⟨iabTransportMigrationModificationResponsePassage.watch⟩, ⟨iabTransportMigrationModificationResponseComposition.watch⟩, ⟨iabTransportMigrationModificationResponseSaysWhatIsSo.watch⟩, ⟨iabTransportMigrationModificationResponseAnswers.watch⟩]
  scenario := iabTransportMigrationModificationRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def iabResourceCoordinationRequestCourse : List Event := [
    acts 1 1 "gNB1" 1 ["F1-terminating IAB-donor"],
    acts 2 2 "gNB2" 1 ["non-F1-terminating IAB-donor"],
    knows 3 3 "gNB1" 1 "IAB RESOURCE COORDINATION REQUEST" { what := "the semi-static resources of a boundary IAB-node, with a single or a dual connection, are to be coordinated" },
    knows 4 4 "gNB1" 1 "IAB RESOURCE COORDINATION REQUEST" { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-terminating IAB-Donor UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 iabResourceCoordinationRequestExample.message,
    knows 6 6 "gNB2" 1 "IAB RESOURCE COORDINATION RESPONSE" { what := "this is the response to a request to coordinate the resources of a boundary IAB-node" },
    knows 7 7 "gNB2" 1 "IAB RESOURCE COORDINATION RESPONSE" { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-terminating IAB-Donor node UE XnAP ID"] },
    sends 8 8 "gNB2" "gNB1" 1 iabResourceCoordinationResponseExample.message]
def iabResourceCoordinationRequestSubject : Subject where
  title := "XnAP: IAB RESOURCE COORDINATION REQUEST, IAB RESOURCE COORDINATION RESPONSE"
  members := [⟨iabResourceCoordinationRequestPassage.watch⟩, ⟨iabResourceCoordinationRequestComposition.watch⟩, ⟨iabResourceCoordinationRequestSaysWhatIsSo.watch⟩, ⟨iabResourceCoordinationResponsePassage.watch⟩, ⟨iabResourceCoordinationResponseComposition.watch⟩, ⟨iabResourceCoordinationResponseSaysWhatIsSo.watch⟩, ⟨iabResourceCoordinationResponseAnswers.watch⟩]
  scenario := iabResourceCoordinationRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
