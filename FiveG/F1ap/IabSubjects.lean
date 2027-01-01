import FiveG.F1ap.Iab

/-! F1AP, IAB: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def bapMappingConfigurationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "the next hop, an IAB-node or an IAB-donor-DU, has this BAP address", ie := ["BH Routing Information Added List", "Next-Hop BAP Address"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "the routing entry applies to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BH Routing Information Added List", "Non-F1-Terminating IAB-donor Topology Indicator"], place := [1] },
    knows 3 3 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "it is the buffer size, in kilobytes, for the local rerouting of DL that hop-by-hop flow control feedback triggers", ie := ["Buffer Size Threshold"] },
    knows 4 4 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "the egress BAP Routing ID of the entry belongs to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BAP Header Rewriting Added List", "Non-F1-terminating IAB-donor Topology Indicator"], place := [1] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 bapMappingConfigurationExample.message,
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 bapMappingConfigurationAcknowledgeExample.message,
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 bapMappingConfigurationExample.message,
    knows 8 8 "gNB-DU1" 1 "BAP MAPPING CONFIGURATION FAILURE" { what := "the BAP mapping configuration has failed" },
    sends 9 9 "gNB-DU1" "gNB-CU1" 1 bapMappingConfigurationFailureExample.message]
def bapMappingConfigurationSubject : Subject where
  title := "F1AP: BAP MAPPING CONFIGURATION, BAP MAPPING CONFIGURATION ACKNOWLEDGE, BAP MAPPING CONFIGURATION FAILURE"
  members := [⟨bapMappingConfigurationPassage.watch⟩, ⟨bapMappingConfigurationComposition.watch⟩, ⟨bapMappingConfigurationSaysWhatIsSo.watch⟩, ⟨bapMappingConfigurationAcknowledgePassage.watch⟩, ⟨bapMappingConfigurationAcknowledgeComposition.watch⟩, ⟨bapMappingConfigurationAcknowledgeAnswers.watch⟩, ⟨bapMappingConfigurationFailurePassage.watch⟩, ⟨bapMappingConfigurationFailureComposition.watch⟩, ⟨bapMappingConfigurationFailureSaysWhatIsSo.watch⟩, ⟨bapMappingConfigurationFailureAnswers.watch⟩]
  scenario := bapMappingConfigurationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def gnbDuResourceConfigurationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "GNB-DU RESOURCE CONFIGURATION" { what := "these are activated cells that the IAB-DU or the IAB-donor-DU serves and whose resource configuration is updated", ie := ["Activated Cells to Be Updated List"] },
    knows 2 2 "gNB-CU1" 1 "GNB-DU RESOURCE CONFIGURATION" { what := "for FDD, it has nothing but the gNB-DU Cell Resource Configuration-FDD-UL and the gNB-DU Cell Resource Configuration-FDD-DL", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] },
    knows 3 3 "gNB-CU1" 1 "GNB-DU RESOURCE CONFIGURATION" { what := "for TDD, it has nothing but the gNB-DU Cell Resource Configuration-TDD", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] },
    knows 4 4 "gNB-CU1" 1 "GNB-DU RESOURCE CONFIGURATION" { what := "these are child IAB-nodes that the IAB-DU or the IAB-donor-DU serves", ie := ["Child-Nodes List"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 gnbDuResourceConfigurationExample.message,
    does 6 6 "gNB-DU1" 1 "GNB-DU RESOURCE CONFIGURATION" { what := "uses the IE", yes := false, ie := ["Serving Cells List", "FDD", "FDD Info", "UL Transmission Bandwidth"], place := [1] },
    does 7 7 "gNB-DU1" 1 "GNB-DU RESOURCE CONFIGURATION" { what := "uses the IE", yes := false, ie := ["Serving Cells List", "FDD", "FDD Info", "DL Transmission Bandwidth"], place := [1] },
    knows 8 8 "gNB-DU1" 1 "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE" { what := "the gNB-DU has received a GNB-DU RESOURCE CONFIGURATION message" },
    sends 9 9 "gNB-DU1" "gNB-CU1" 1 gnbDuResourceConfigurationAcknowledgeExample.message,
    sends 10 10 "gNB-CU1" "gNB-DU1" 1 gnbDuResourceConfigurationExample.message,
    knows 11 11 "gNB-DU1" 1 "GNB-DU RESOURCE CONFIGURATION FAILURE" { what := "the gNB-DU resource configuration has failed" },
    sends 12 12 "gNB-DU1" "gNB-CU1" 1 gnbDuResourceConfigurationFailureExample.message]
def gnbDuResourceConfigurationSubject : Subject where
  title := "F1AP: GNB-DU RESOURCE CONFIGURATION, GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE, GNB-DU RESOURCE CONFIGURATION FAILURE"
  members := [⟨gnbDuResourceConfigurationPassage.watch⟩, ⟨gnbDuResourceConfigurationComposition.watch⟩, ⟨gnbDuResourceConfigurationContentAsSaid.watch⟩, ⟨gnbDuResourceConfigurationSaysWhatIsSo.watch⟩, ⟨gnbDuResourceConfigurationUse.watch⟩, ⟨gnbDuResourceConfigurationAcknowledgePassage.watch⟩, ⟨gnbDuResourceConfigurationAcknowledgeComposition.watch⟩, ⟨gnbDuResourceConfigurationAcknowledgeSaysWhatIsSo.watch⟩, ⟨gnbDuResourceConfigurationAcknowledgeAnswers.watch⟩, ⟨gnbDuResourceConfigurationFailurePassage.watch⟩, ⟨gnbDuResourceConfigurationFailureComposition.watch⟩, ⟨gnbDuResourceConfigurationFailureSaysWhatIsSo.watch⟩, ⟨gnbDuResourceConfigurationFailureAnswers.watch⟩]
  scenario := gnbDuResourceConfigurationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def iabTnlAddressRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 iabTnlAddressRequestExample.message,
    knows 2 2 "gNB-DU1" 1 "IAB TNL ADDRESS RESPONSE" { what := "these TNL addresses are allocated to IAB-nodes" },
    knows 3 3 "gNB-DU1" 1 "IAB TNL ADDRESS RESPONSE" { what := "the address or the prefix that is allocated is for this use", ie := ["IAB Allocated TNL Address List", "IAB TNL Address Usage"], place := [1] },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 iabTnlAddressResponseExample.message,
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 iabTnlAddressRequestExample.message,
    knows 6 6 "gNB-DU1" 1 "IAB TNL ADDRESS FAILURE" { what := "the allocation of TNL addresses for IAB has failed" },
    sends 7 7 "gNB-DU1" "gNB-CU1" 1 iabTnlAddressFailureExample.message]
def iabTnlAddressRequestSubject : Subject where
  title := "F1AP: IAB TNL ADDRESS REQUEST, IAB TNL ADDRESS RESPONSE, IAB TNL ADDRESS FAILURE"
  members := [⟨iabTnlAddressRequestPassage.watch⟩, ⟨iabTnlAddressRequestComposition.watch⟩, ⟨iabTnlAddressResponsePassage.watch⟩, ⟨iabTnlAddressResponseComposition.watch⟩, ⟨iabTnlAddressResponseSaysWhatIsSo.watch⟩, ⟨iabTnlAddressFailurePassage.watch⟩, ⟨iabTnlAddressFailureComposition.watch⟩, ⟨iabTnlAddressFailureSaysWhatIsSo.watch⟩, ⟨iabTnlAddressFailureAnswers.watch⟩]
  scenario := iabTnlAddressRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def iabUpConfigurationUpdateRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "this was in use before the configuration update", ie := ["UL UP TNL Information to Update List", "UL UP TNL Information"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "this is in use after the configuration update", ie := ["UL UP TNL Information to Update List", "New UL UP TNL Information"], place := [1] },
    knows 3 3 "gNB-CU1" 1 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "the gNB-CU had this address for the UL GTP tunnel of F1-U before the update", ie := ["UL UP TNL Address to Update List", "Old TNL Address"], place := [1] },
    knows 4 4 "gNB-CU1" 1 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "this address replaces the old one", ie := ["UL UP TNL Address to Update List", "New TNL Address"], place := [1] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 iabUpConfigurationUpdateRequestExample.message,
    knows 6 6 "gNB-DU1" 1 "IAB UP CONFIGURATION UPDATE RESPONSE" { what := "the gNB-DU had this address for the DL GTP tunnel of F1-U before the update", ie := ["DL UP TNL Address to Update List", "Old TNL Address"], place := [1] },
    knows 7 7 "gNB-DU1" 1 "IAB UP CONFIGURATION UPDATE RESPONSE" { what := "this address replaces the old one", ie := ["DL UP TNL Address to Update List", "New TNL Address"], place := [1] },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 iabUpConfigurationUpdateResponseExample.message,
    sends 9 9 "gNB-CU1" "gNB-DU1" 1 iabUpConfigurationUpdateRequestExample.message,
    knows 10 10 "gNB-DU1" 1 "IAB UP CONFIGURATION UPDATE FAILURE" { what := "the IAB UP configuration update has failed" },
    sends 11 11 "gNB-DU1" "gNB-CU1" 1 iabUpConfigurationUpdateFailureExample.message]
def iabUpConfigurationUpdateRequestSubject : Subject where
  title := "F1AP: IAB UP CONFIGURATION UPDATE REQUEST, IAB UP CONFIGURATION UPDATE RESPONSE, IAB UP CONFIGURATION UPDATE FAILURE"
  members := [⟨iabUpConfigurationUpdateRequestPassage.watch⟩, ⟨iabUpConfigurationUpdateRequestComposition.watch⟩, ⟨iabUpConfigurationUpdateRequestSaysWhatIsSo.watch⟩, ⟨iabUpConfigurationUpdateResponsePassage.watch⟩, ⟨iabUpConfigurationUpdateResponseComposition.watch⟩, ⟨iabUpConfigurationUpdateResponseSaysWhatIsSo.watch⟩, ⟨iabUpConfigurationUpdateFailurePassage.watch⟩, ⟨iabUpConfigurationUpdateFailureComposition.watch⟩, ⟨iabUpConfigurationUpdateFailureSaysWhatIsSo.watch⟩, ⟨iabUpConfigurationUpdateFailureAnswers.watch⟩]
  scenario := iabUpConfigurationUpdateRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def miabF1SetupTriggeringCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 miabF1SetupTriggeringExample.message,
    knows 2 2 "gNB-DU1" 1 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "OAM triggered the migration of the mobile IAB-DU" },
    knows 3 3 "gNB-DU1" 1 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "this is the outcome of the F1 setup between the co-located target logical gNB-DU and a target F1-terminating IAB-donor-CU" },
    knows 4 4 "gNB-DU1" 1 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "these are activated cells", ie := ["Activated Cells Mapping List"] },
    knows 5 5 "gNB-DU1" 1 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "this activated cell belongs to the target logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Target Logical gNB-DU"], place := [1] },
    knows 6 6 "gNB-DU1" 1 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "this activated cell belongs to the source logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Source Logical gNB-DU"], place := [1] },
    sends 7 7 "gNB-DU1" "gNB-CU1" 1 miabF1SetupOutcomeNotificationExample.message]
def miabF1SetupTriggeringSubject : Subject where
  title := "F1AP: MIAB F1 SETUP TRIGGERING, MIAB F1 SETUP OUTCOME NOTIFICATION"
  members := [⟨miabF1SetupTriggeringPassage.watch⟩, ⟨miabF1SetupTriggeringComposition.watch⟩, ⟨miabF1SetupOutcomeNotificationPassage.watch⟩, ⟨miabF1SetupOutcomeNotificationComposition.watch⟩, ⟨miabF1SetupOutcomeNotificationIesInTheirCase.watch⟩, ⟨miabF1SetupOutcomeNotificationSaysWhatIsSo.watch⟩]
  scenario := miabF1SetupTriggeringCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
