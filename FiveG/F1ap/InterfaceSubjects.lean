import FiveG.F1ap.Interface

/-! F1AP, the interface, its setup, its reset and the updates of the two halves: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def resetCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "RESET" { what := "the sender asks for a reset of the F1 interface, or of parts of it" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 resetExample.message,
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 resetAcknowledgeExample.message]
def resetSubject : Subject where
  title := "F1AP: RESET, RESET ACKNOWLEDGE"
  members := [⟨resetPassage.watch⟩, ⟨resetComposition.watch⟩, ⟨resetSaysWhatIsSo.watch⟩, ⟨resetAcknowledgePassage.watch⟩, ⟨resetAcknowledgeComposition.watch⟩, ⟨resetAcknowledgeAnswers.watch⟩]
  scenario := resetCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def errorIndicationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "ERROR INDICATION" { what := "the sender has detected an error" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 errorIndicationExample.message,
    does 3 3 "gNB-DU1" 1 "ERROR INDICATION" { what := "uses the IE though the message came in UE-associated or MBS-associated signalling", yes := false, ie := ["Transaction ID"] }]
def errorIndicationSubject : Subject where
  title := "F1AP: ERROR INDICATION"
  members := [⟨errorIndicationPassage.watch⟩, ⟨errorIndicationComposition.watch⟩, ⟨errorIndicationSaysWhatIsSo.watch⟩, ⟨errorIndicationUse.watch⟩]
  scenario := errorIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def f1SetupRequestCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "F1 SETUP REQUEST" { what := "the RRC-terminating IAB-donor-CU of the mobile IAB-node is another gNB-CU than the receiver" },
    knows 2 2 "gNB-DU1" 1 "F1 SETUP REQUEST" { what := "these are the cells configured in the gNB-DU", ie := ["gNB-DU Served Cells List"] },
    knows 3 3 "gNB-DU1" 1 "F1 SETUP REQUEST" { what := "it is about a cell configured in the gNB-DU", ie := ["gNB-DU Served Cells List", "Served Cell Information"], place := [1] },
    knows 4 4 "gNB-DU1" 1 "F1 SETUP REQUEST" { what := "it is the RRC container with the system information that the gNB-DU owns", ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], place := [1] },
    knows 5 5 "gNB-DU1" 1 "F1 SETUP REQUEST" { what := "this BAP address is assigned to the IAB-node", ie := ["BAP Address"] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 f1SetupRequestExample.message,
    knows 7 7 "gNB-CU1" 1 "F1 SETUP RESPONSE" { what := "more than 6 available PLMNs are to be signalled" },
    knows 8 8 "gNB-CU1" 1 "F1 SETUP RESPONSE" { what := "people can read it as the name of the gNB-CU", ie := ["gNB-CU Name"] },
    knows 9 9 "gNB-CU1" 1 "F1 SETUP RESPONSE" { what := "these are the cells to activate", ie := ["Cells to be Activated List"] },
    knows 10 10 "gNB-CU1" 1 "F1 SETUP RESPONSE" { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
    knows 11 11 "gNB-CU1" 1 "F1 SETUP RESPONSE" { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
    sends 12 12 "gNB-CU1" "gNB-DU1" 1 f1SetupResponseExample.message,
    does 13 13 "gNB-DU1" 1 "F1 SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] },
    does 14 14 "gNB-DU1" 1 "F1 SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Extended Available PLMN List"], place := [1] },
    does 15 15 "gNB-DU1" 1 "F1 SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "SSBs within the cell to be Activated List"], place := [1] },
    sends 16 16 "gNB-DU1" "gNB-CU1" 1 f1SetupRequestExample.message,
    knows 17 17 "gNB-CU1" 1 "F1 SETUP FAILURE" { what := "the F1 Setup has failed" },
    sends 18 18 "gNB-CU1" "gNB-DU1" 1 f1SetupFailureExample.message]
def f1SetupRequestSubject : Subject where
  title := "F1AP: F1 SETUP REQUEST, F1 SETUP RESPONSE, F1 SETUP FAILURE"
  members := [⟨f1SetupRequestPassage.watch⟩, ⟨f1SetupRequestComposition.watch⟩, ⟨f1SetupRequestIesInTheirCase.watch⟩, ⟨f1SetupRequestSaysWhatIsSo.watch⟩, ⟨f1SetupResponsePassage.watch⟩, ⟨f1SetupResponseComposition.watch⟩, ⟨f1SetupResponseIesInTheirCase.watch⟩, ⟨f1SetupResponseSaysWhatIsSo.watch⟩, ⟨f1SetupResponseUse.watch⟩, ⟨f1SetupFailurePassage.watch⟩, ⟨f1SetupFailureComposition.watch⟩, ⟨f1SetupFailureSaysWhatIsSo.watch⟩, ⟨f1SetupFailureAnswers.watch⟩]
  scenario := f1SetupRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def gnbDuConfigurationUpdateCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] },
    knows 2 2 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] },
    knows 3 3 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] },
    knows 4 4 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE" { what := "it has every active cell", ie := ["Cells Status List"] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 gnbDuConfigurationUpdateExample.message,
    knows 6 6 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "more than 6 available PLMNs are to be signalled" },
    knows 7 7 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the update of the information of the F1-C interface instance is acknowledged" },
    knows 8 8 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "these are the cells to activate", ie := ["Cells to be Activated List"] },
    knows 9 9 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
    knows 10 10 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 gnbDuConfigurationUpdateAcknowledgeExample.message,
    does 12 12 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] },
    does 13 13 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Extended Available PLMN List"], place := [1] },
    does 14 14 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "SSBs within the cell to be Activated List"], place := [1] },
    sends 15 15 "gNB-DU1" "gNB-CU1" 1 gnbDuConfigurationUpdateExample.message,
    knows 16 16 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE FAILURE" { what := "the gNB-DU Configuration Update has failed" },
    sends 17 17 "gNB-CU1" "gNB-DU1" 1 gnbDuConfigurationUpdateFailureExample.message]
def gnbDuConfigurationUpdateSubject : Subject where
  title := "F1AP: GNB-DU CONFIGURATION UPDATE, GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE, GNB-DU CONFIGURATION UPDATE FAILURE"
  members := [⟨gnbDuConfigurationUpdatePassage.watch⟩, ⟨gnbDuConfigurationUpdateComposition.watch⟩, ⟨gnbDuConfigurationUpdateSaysWhatIsSo.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgePassage.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeComposition.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeIesInTheirCase.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeSaysWhatIsSo.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeUse.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeAnswers.watch⟩, ⟨gnbDuConfigurationUpdateFailurePassage.watch⟩, ⟨gnbDuConfigurationUpdateFailureComposition.watch⟩, ⟨gnbDuConfigurationUpdateFailureSaysWhatIsSo.watch⟩, ⟨gnbDuConfigurationUpdateFailureAnswers.watch⟩]
  scenario := gnbDuConfigurationUpdateCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def gnbCuConfigurationUpdateCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "more than 6 available PLMNs are to be signalled" },
    knows 2 2 "gNB-CU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "these are the cells to activate or to modify", ie := ["Cells to be Activated List"] },
    knows 3 3 "gNB-CU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
    knows 4 4 "gNB-CU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
    knows 5 5 "gNB-CU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "the IAB-donor-CU sends this IAB-related configuration", ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], place := [1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 gnbCuConfigurationUpdateExample.message,
    does 7 7 "gNB-DU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] },
    does 8 8 "gNB-DU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Extended Available PLMN List"], place := [1] },
    knows 9 9 "gNB-DU1" 1 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the update of the information of the F1-C interface instance is acknowledged" },
    knows 10 10 "gNB-DU1" 1 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "these are the cells whose activation failed", ie := ["Cells Failed to be Activated List"] },
    knows 11 11 "gNB-DU1" 1 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Setup List", "TNL Association Transport Layer Address"], place := [1] },
    knows 12 12 "gNB-DU1" 1 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Failed to Setup List", "TNL Association Transport Layer Address"], place := [1] },
    sends 13 13 "gNB-DU1" "gNB-CU1" 1 gnbCuConfigurationUpdateAcknowledgeExample.message,
    sends 14 14 "gNB-CU1" "gNB-DU1" 1 gnbCuConfigurationUpdateExample.message,
    knows 15 15 "gNB-DU1" 1 "GNB-CU CONFIGURATION UPDATE FAILURE" { what := "the gNB-CU Configuration Update has failed" },
    sends 16 16 "gNB-DU1" "gNB-CU1" 1 gnbCuConfigurationUpdateFailureExample.message]
def gnbCuConfigurationUpdateSubject : Subject where
  title := "F1AP: GNB-CU CONFIGURATION UPDATE, GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE, GNB-CU CONFIGURATION UPDATE FAILURE"
  members := [⟨gnbCuConfigurationUpdatePassage.watch⟩, ⟨gnbCuConfigurationUpdateComposition.watch⟩, ⟨gnbCuConfigurationUpdateIesInTheirCase.watch⟩, ⟨gnbCuConfigurationUpdateContentAsSaid.watch⟩, ⟨gnbCuConfigurationUpdateSaysWhatIsSo.watch⟩, ⟨gnbCuConfigurationUpdateUse.watch⟩, ⟨gnbCuConfigurationUpdateAcknowledgePassage.watch⟩, ⟨gnbCuConfigurationUpdateAcknowledgeComposition.watch⟩, ⟨gnbCuConfigurationUpdateAcknowledgeSaysWhatIsSo.watch⟩, ⟨gnbCuConfigurationUpdateAcknowledgeAnswers.watch⟩, ⟨gnbCuConfigurationUpdateFailurePassage.watch⟩, ⟨gnbCuConfigurationUpdateFailureComposition.watch⟩, ⟨gnbCuConfigurationUpdateFailureSaysWhatIsSo.watch⟩, ⟨gnbCuConfigurationUpdateFailureAnswers.watch⟩]
  scenario := gnbCuConfigurationUpdateCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
