import FiveG.F1ap.ProceduresIab

/-! F1AP, the radio information between gNBs and the procedures of IAB: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def duCuRadioInformationTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "DU-CU RADIO INFORMATION TRANSFER", ies := [group "RIM" [group "DU-CU RIM Information" [num "Victim gNB Set ID" 7, word "RIM-RS Detection Status" "RS detected", list "Aggressor Cell List" [[num "Aggressor Cell ID" 7]]]]] },
  does 2 2 "gNB-CU1" 0 "DU-CU RADIO INFORMATION TRANSFER" { what := "considers that it tells whether the RIM-RS is detected in the cells that the Aggressor Cell ID names", ie := ["RIM", "DU-CU RIM Information", "RIM-RS Detection Status"] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "DU-CU RADIO INFORMATION TRANSFER", ies := [num "Transaction ID" 7, group "RIM" [num "DU-CU RIM Information" 7]] }]
def duCuRadioInformationTransferProcedureSubject : Subject where
  title := "F1AP: DU-CU Radio Information Transfer"
  members := [⟨duCuRadioInformationTransferSignallingInGeneral.watch⟩, ⟨duCuRadioInformationTransferPasses.watch⟩, ⟨duCuRadioInformationTransferHandling.watch⟩]
  scenario := duCuRadioInformationTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def cuDuRadioInformationTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "CU-DU RADIO INFORMATION TRANSFER", ies := [group "RIM" [group "CU-DU RIM Information" [num "Victim gNB Set ID" 7, word "RIM-RS Detection Status" "RS detected"]]] },
  does 2 2 "gNB-DU1" 0 "CU-DU RADIO INFORMATION TRANSFER" { what := "considers that it tells whether the RIM-RS of the Victim gNB Set ID is detected", ie := ["RIM", "CU-DU RIM Information", "RIM-RS Detection Status"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "CU-DU RADIO INFORMATION TRANSFER", ies := [num "Transaction ID" 7, group "RIM" [num "CU-DU RIM Information" 7]] }]
def cuDuRadioInformationTransferProcedureSubject : Subject where
  title := "F1AP: CU-DU Radio Information Transfer"
  members := [⟨cuDuRadioInformationTransferSignallingInGeneral.watch⟩, ⟨cuDuRadioInformationTransferPasses.watch⟩, ⟨cuDuRadioInformationTransferHandling.watch⟩]
  scenario := cuDuRadioInformationTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def bapMappingConfigurationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "BAP MAPPING CONFIGURATION", ies := [] },
  finds 2 2 "gNB-DU1" 0 "BAP MAPPING CONFIGURATION" { what := "it can accept the configuration" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "BAP MAPPING CONFIGURATION ACKNOWLEDGE", ies := [num "Transaction ID" 7] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "BAP MAPPING CONFIGURATION", ies := [] },
  finds 5 5 "gNB-DU1" 0 "BAP MAPPING CONFIGURATION" { what := "it can accept the configuration", yes := false },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "BAP MAPPING CONFIGURATION FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 0 { name := "BAP MAPPING CONFIGURATION FAILURE", ies := [num "Cause" 7, num "Time to wait" 7] },
  finds 8 8 "gNB-CU1" 0 "BAP MAPPING CONFIGURATION FAILURE" { what := "the time of the Time To Wait has passed since", yes := false },
  does 9 9 "gNB-CU1" 0 "BAP MAPPING CONFIGURATION FAILURE" { what := "sends BAP MAPPING CONFIGURATION", yes := false },
  finds 10 10 "gNB-CU1" 0 "BAP MAPPING CONFIGURATION FAILURE" { what := "the time of the Time To Wait has passed since" },
  knows 11 11 "gNB-CU1" 0 "BAP MAPPING CONFIGURATION" { what := "the next hop, an IAB-node or an IAB-donor-DU, has this BAP address", ie := ["BH Routing Information Added List", "Next-Hop BAP Address"], place := [1] },
  knows 12 12 "gNB-CU1" 0 "BAP MAPPING CONFIGURATION" { what := "the routing entry applies to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BH Routing Information Added List", "Non-F1-Terminating IAB-donor Topology Indicator"], place := [1] },
  knows 13 13 "gNB-CU1" 0 "BAP MAPPING CONFIGURATION" { what := "it is the buffer size, in kilobytes, for the local rerouting of DL that hop-by-hop flow control feedback triggers", ie := ["Buffer Size Threshold"] },
  knows 14 14 "gNB-CU1" 0 "BAP MAPPING CONFIGURATION" { what := "the egress BAP Routing ID of the entry belongs to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BAP Header Rewriting Added List", "Non-F1-terminating IAB-donor Topology Indicator"], place := [1] },
  sends 15 15 "gNB-CU1" "gNB-DU1" 0 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 7, list "BH Routing Information Added List" [[num "BAP Routing ID" 7, num "Next-Hop BAP Address" 7, word "Non-F1-Terminating IAB-donor Topology Indicator" "true"]], num "Buffer Size Threshold" 1, list "BAP Header Rewriting Added List" [[num "Ingress BAP Routing ID" 7, num "Egress BAP Routing ID" 7, word "Non-F1-terminating IAB-donor Topology Indicator" "true"]]] },
  knows 16 16 "gNB-DU1" 0 "BAP MAPPING CONFIGURATION FAILURE" { what := "the BAP mapping configuration has failed" },
  knows 17 17 "gNB-DU1" 0 "BAP MAPPING CONFIGURATION FAILURE" { what := "it tells why the configuration is not accepted", ie := ["Cause"] },
  sends 18 18 "gNB-DU1" "gNB-CU1" 0 { name := "BAP MAPPING CONFIGURATION FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def bapMappingConfigurationProcedureSubject : Subject where
  title := "F1AP: BAP Mapping Configuration"
  members := [⟨bapMappingConfigurationSignallingInGeneral.watch⟩, ⟨bapMappingConfigurationPasses.watch⟩, ⟨bapMappingConfigurationHandling.watch⟩, ⟨bapMappingConfigurationHandlingUnsuccessfully.watch⟩, ⟨bapMappingConfigurationFailureTellsUnsuccessfully.watch⟩, ⟨bapMappingConfigurationFailureHandlingUnsuccessfully.watch⟩]
  scenario := bapMappingConfigurationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def gnbDuResourceConfigurationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU RESOURCE CONFIGURATION", ies := [] },
  finds 2 2 "gNB-DU1" 0 "GNB-DU RESOURCE CONFIGURATION" { what := "it can accept the configuration" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", ies := [num "Transaction ID" 7] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU RESOURCE CONFIGURATION", ies := [] },
  finds 5 5 "gNB-DU1" 0 "GNB-DU RESOURCE CONFIGURATION" { what := "it can accept the configuration", yes := false },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU RESOURCE CONFIGURATION FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU RESOURCE CONFIGURATION FAILURE", ies := [num "Cause" 7, num "Time to wait" 7] },
  finds 8 8 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION FAILURE" { what := "the time of the Time To Wait has passed since", yes := false },
  does 9 9 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION FAILURE" { what := "sends GNB-DU RESOURCE CONFIGURATION", yes := false },
  finds 10 10 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION FAILURE" { what := "the time of the Time To Wait has passed since" },
  knows 11 11 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION" { what := "these are activated cells that the IAB-DU or the IAB-donor-DU serves and whose resource configuration is updated", ie := ["Activated Cells to Be Updated List"] },
  knows 12 12 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION" { what := "for FDD, it has nothing but the gNB-DU Cell Resource Configuration-FDD-UL and the gNB-DU Cell Resource Configuration-FDD-DL", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] },
  knows 13 13 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION" { what := "for TDD, it has nothing but the gNB-DU Cell Resource Configuration-TDD", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] },
  knows 14 14 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION" { what := "these are child IAB-nodes that the IAB-DU or the IAB-donor-DU serves", ie := ["Child-Nodes List"] },
  knows 15 15 "gNB-CU1" 0 "GNB-DU RESOURCE CONFIGURATION" { what := "it configures resources of IAB" },
  sends 16 16 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU RESOURCE CONFIGURATION", ies := [num "Transaction ID" 7, list "Activated Cells to Be Updated List" [[num "NR CGI" 7, num "IAB-DU Cell Resource Configuration-Mode-Info" 7]], list "Child-Nodes List" [[num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "Child-Node Cells List" [[num "NR CGI" 7, group "RACH Config Common" [group "rach-ConfigCommon" []], group "RACH Config Common IAB" [group "rach-ConfigCommonIAB" []], group "CSI-RS Configuration" [group "NZP-CSI-RS-Resource" []]]]]], list "Serving Cells List" [[num "NR CGI" 7, group "FDD" [group "FDD Info" [num "gNB-DU Cell NA Resource Configuration-FDD-UL" 7, num "gNB-DU Cell NA Resource Configuration-FDD-DL" 7, num "UL Transmission Bandwidth" 7, num "UL Carrier List" 7, num "DL Transmission Bandwidth" 7, num "DL Carrier List" 7]]]]] },
  knows 17 17 "gNB-DU1" 0 "GNB-DU RESOURCE CONFIGURATION FAILURE" { what := "the gNB-DU resource configuration has failed" },
  knows 18 18 "gNB-DU1" 0 "GNB-DU RESOURCE CONFIGURATION FAILURE" { what := "it tells why the configuration is not accepted", ie := ["Cause"] },
  sends 19 19 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU RESOURCE CONFIGURATION FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def gnbDuResourceConfigurationProcedureSubject : Subject where
  title := "F1AP: gNB-DU Resource Configuration"
  members := [⟨gnbDuResourceConfigurationSignallingInGeneral.watch⟩, ⟨gnbDuResourceConfigurationTellsInGeneral.watch⟩, ⟨gnbDuResourceConfigurationPasses.watch⟩, ⟨gnbDuResourceConfigurationHandling.watch⟩, ⟨gnbDuResourceConfigurationHandlingUnsuccessfully.watch⟩, ⟨gnbDuResourceConfigurationFailureTellsUnsuccessfully.watch⟩, ⟨gnbDuResourceConfigurationFailureHandlingUnsuccessfully.watch⟩]
  scenario := gnbDuResourceConfigurationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def iabTnlAddressAllocationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "IAB TNL ADDRESS REQUEST", ies := [] },
  finds 2 2 "gNB-DU1" 0 "IAB TNL ADDRESS REQUEST" { what := "it can accept the request" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "IAB TNL ADDRESS RESPONSE", ies := [num "Transaction ID" 7, list "IAB Allocated TNL Address List" [[num "IAB TNL Address" 7, word "IAB TNL Address Usage" "F1-C"]]] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "IAB TNL ADDRESS REQUEST", ies := [num "Transaction ID" 7, list "IAB TNL Addresses To Remove List" [[num "IAB TNL Address" 7]]] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "IAB TNL ADDRESS RESPONSE", ies := [list "IAB Allocated TNL Address List" [[num "IAB TNL Address" 7]]] },
  does 6 6 "gNB-CU1" 0 "IAB TNL ADDRESS RESPONSE" { what := "ignores it", ie := ["IAB Allocated TNL Address List"] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "IAB TNL ADDRESS REQUEST", ies := [] },
  finds 8 8 "gNB-DU1" 0 "IAB TNL ADDRESS REQUEST" { what := "it can accept the request", yes := false },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "IAB TNL ADDRESS FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 10 10 "gNB-DU1" "gNB-CU1" 0 { name := "IAB TNL ADDRESS FAILURE", ies := [num "Cause" 7, num "Time to wait" 7] },
  finds 11 11 "gNB-CU1" 0 "IAB TNL ADDRESS FAILURE" { what := "the time of the Time To Wait has passed since", yes := false },
  does 12 12 "gNB-CU1" 0 "IAB TNL ADDRESS FAILURE" { what := "sends IAB TNL ADDRESS REQUEST", yes := false },
  finds 13 13 "gNB-CU1" 0 "IAB TNL ADDRESS FAILURE" { what := "the time of the Time To Wait has passed since" },
  sends 14 14 "gNB-CU1" "gNB-DU1" 0 { name := "IAB TNL ADDRESS REQUEST", ies := [num "Transaction ID" 7] },
  sends 15 15 "gNB-CU1" "gNB-DU1" 0 { name := "IAB TNL ADDRESS REQUEST", ies := [num "Transaction ID" 7, num "IAB IPv4 Addresses Requested" 7, group "IPv6 Address" [num "IAB IPv6 Addresses Requested" 7]] },
  knows 16 16 "gNB-DU1" 0 "IAB TNL ADDRESS RESPONSE" { what := "these TNL addresses are allocated to IAB-nodes" },
  knows 17 17 "gNB-DU1" 0 "IAB TNL ADDRESS RESPONSE" { what := "the address or the prefix that is allocated is for this use", ie := ["IAB Allocated TNL Address List", "IAB TNL Address Usage"], place := [1] },
  knows 18 18 "gNB-DU1" 0 "IAB TNL ADDRESS RESPONSE" { what := "it has the IPv4 addresses that the gNB-DU has allocated for the request", ie := ["IAB Allocated TNL Address List"] },
  knows 19 19 "gNB-DU1" 0 "IAB TNL ADDRESS RESPONSE" { what := "it has the IPv6 addresses, or the prefixes, that the gNB-DU has allocated for the request", ie := ["IAB Allocated TNL Address List"] },
  sends 20 20 "gNB-DU1" "gNB-CU1" 0 { name := "IAB TNL ADDRESS RESPONSE", ies := [num "Transaction ID" 7, list "IAB Allocated TNL Address List" [[num "IAB TNL Address" 7, word "IAB TNL Address Usage" "F1-C"]]] },
  knows 21 21 "gNB-DU1" 0 "IAB TNL ADDRESS FAILURE" { what := "the allocation of TNL addresses for IAB has failed" },
  knows 22 22 "gNB-DU1" 0 "IAB TNL ADDRESS FAILURE" { what := "it tells why the request is not accepted", ie := ["Cause"] },
  sends 23 23 "gNB-DU1" "gNB-CU1" 0 { name := "IAB TNL ADDRESS FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def iabTnlAddressAllocationProcedureSubject : Subject where
  title := "F1AP: IAB TNL Address Allocation"
  members := [⟨iabTnlAddressRequestSignallingInGeneral.watch⟩, ⟨iabTnlAddressRequestPasses.watch⟩, ⟨iabTnlAddressRequestHandling.watch⟩, ⟨iabTnlAddressResponseIncludes.watch⟩, ⟨iabTnlAddressResponseTells.watch⟩, ⟨iabTnlAddressResponseHandling.watch⟩, ⟨iabTnlAddressRequestHandlingUnsuccessfully.watch⟩, ⟨iabTnlAddressFailureTellsUnsuccessfully.watch⟩, ⟨iabTnlAddressFailureHandlingUnsuccessfully.watch⟩]
  scenario := iabTnlAddressAllocationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def iabUpConfigurationUpdateProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "IAB UP CONFIGURATION UPDATE REQUEST", ies := [] },
  finds 2 2 "gNB-DU1" 0 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "it can perform at least one of the updates" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "IAB UP CONFIGURATION UPDATE RESPONSE", ies := [num "Transaction ID" 7, list "DL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 0 { name := "IAB UP CONFIGURATION UPDATE RESPONSE", ies := [list "DL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]] },
  does 5 5 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE RESPONSE" { what := "puts it in the place of the Old TNL Address for all the downlink F1-U GTP tunnels that have the old one", ie := ["DL UP TNL Address to Update List", "New TNL Address"], place := [1] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "IAB UP CONFIGURATION UPDATE REQUEST", ies := [] },
  finds 7 7 "gNB-DU1" 0 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "it can perform at least one of the updates", yes := false },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "IAB UP CONFIGURATION UPDATE FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "IAB UP CONFIGURATION UPDATE FAILURE", ies := [num "Cause" 7, num "Time to wait" 7] },
  finds 10 10 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE FAILURE" { what := "the time of the Time To Wait has passed since", yes := false },
  does 11 11 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE FAILURE" { what := "sends IAB UP CONFIGURATION UPDATE REQUEST", yes := false },
  finds 12 12 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE FAILURE" { what := "the time of the Time To Wait has passed since" },
  knows 13 13 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "this was in use before the configuration update", ie := ["UL UP TNL Information to Update List", "UL UP TNL Information"], place := [1] },
  knows 14 14 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "this is in use after the configuration update", ie := ["UL UP TNL Information to Update List", "New UL UP TNL Information"], place := [1] },
  knows 15 15 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "the gNB-CU had this address for the UL GTP tunnel of F1-U before the update", ie := ["UL UP TNL Address to Update List", "Old TNL Address"], place := [1] },
  knows 16 16 "gNB-CU1" 0 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "this address replaces the old one", ie := ["UL UP TNL Address to Update List", "New TNL Address"], place := [1] },
  sends 17 17 "gNB-CU1" "gNB-DU1" 0 { name := "IAB UP CONFIGURATION UPDATE REQUEST", ies := [num "Transaction ID" 7, list "UL UP TNL Information to Update List" [[num "UL UP TNL Information" 7, num "New UL UP TNL Information" 7, num "BH Information" 7]], list "UL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]] },
  knows 18 18 "gNB-DU1" 0 "IAB UP CONFIGURATION UPDATE FAILURE" { what := "the IAB UP configuration update has failed" },
  knows 19 19 "gNB-DU1" 0 "IAB UP CONFIGURATION UPDATE FAILURE" { what := "it tells why no update is performed", ie := ["Cause"] },
  sends 20 20 "gNB-DU1" "gNB-CU1" 0 { name := "IAB UP CONFIGURATION UPDATE FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def iabUpConfigurationUpdateProcedureSubject : Subject where
  title := "F1AP: IAB UP Configuration Update"
  members := [⟨iabUpConfigurationUpdateRequestSignallingInGeneral.watch⟩, ⟨iabUpConfigurationUpdateRequestPasses.watch⟩, ⟨iabUpConfigurationUpdateRequestHandling.watch⟩, ⟨iabUpConfigurationUpdateResponseHandling.watch⟩, ⟨iabUpConfigurationUpdateRequestHandlingUnsuccessfully.watch⟩, ⟨iabUpConfigurationUpdateFailureTellsUnsuccessfully.watch⟩, ⟨iabUpConfigurationUpdateFailureHandlingUnsuccessfully.watch⟩]
  scenario := iabUpConfigurationUpdateProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def mobileIabF1SetupTriggeringProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "MIAB F1 SETUP TRIGGERING", ies := [num "Target gNB ID" 7] },
  finds 2 2 "gNB-DU1" 0 "MIAB F1 SETUP TRIGGERING" { what := "supports it", ie := ["Target gNB ID"] },
  does 3 3 "gNB-DU1" 0 "MIAB F1 SETUP TRIGGERING" { what := "has the target logical gNB-DU in the same place establish the TNL connection and set up F1 with the target IAB-donor-CU that it names", ie := ["Target gNB ID"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "MIAB F1 SETUP TRIGGERING", ies := [num "Transaction ID" 7, num "Target gNB ID" 7] }]
def mobileIabF1SetupTriggeringProcedureSubject : Subject where
  title := "F1AP: Mobile IAB F1 Setup Triggering"
  members := [⟨miabF1SetupTriggeringSignallingInGeneral.watch⟩, ⟨miabF1SetupTriggeringPasses.watch⟩, ⟨miabF1SetupTriggeringHandling.watch⟩]
  scenario := mobileIabF1SetupTriggeringProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def mobileIabF1SetupOutcomeNotificationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "MIAB F1 SETUP OUTCOME NOTIFICATION", ies := [word "F1 Setup Outcome" "success"] },
  finds 2 2 "gNB-CU1" 0 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "supports it", ie := ["F1 Setup Outcome"] },
  does 3 3 "gNB-CU1" 0 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "considers it as the outcome of the F1 setup of the target logical gNB-DU in the same place, for what follows of the migration of the mobile IAB-DU, as in TS 38.401", ie := ["F1 Setup Outcome"] },
  knows 4 4 "gNB-DU1" 0 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "OAM triggered the migration of the mobile IAB-DU" },
  knows 5 5 "gNB-DU1" 0 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "this is the outcome of the F1 setup between the co-located target logical gNB-DU and a target F1-terminating IAB-donor-CU" },
  knows 6 6 "gNB-DU1" 0 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "these are activated cells", ie := ["Activated Cells Mapping List"] },
  knows 7 7 "gNB-DU1" 0 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "this activated cell belongs to the target logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Target Logical gNB-DU"], place := [1] },
  knows 8 8 "gNB-DU1" 0 "MIAB F1 SETUP OUTCOME NOTIFICATION" { what := "this activated cell belongs to the source logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Source Logical gNB-DU"], place := [1] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "MIAB F1 SETUP OUTCOME NOTIFICATION", ies := [num "Transaction ID" 7, word "F1 Setup Outcome" "success", list "Activated Cells Mapping List" [[num "NR CGI for Target Logical gNB-DU" 7, num "NR CGI for Source Logical gNB-DU" 7]], num "Target F1 Terminating IAB-Donor gNB ID" 7] }]
def mobileIabF1SetupOutcomeNotificationProcedureSubject : Subject where
  title := "F1AP: Mobile IAB F1 Setup Outcome Notification"
  members := [⟨miabF1SetupOutcomeNotificationSignallingInGeneral.watch⟩, ⟨miabF1SetupOutcomeNotificationPasses.watch⟩, ⟨miabF1SetupOutcomeNotificationHandling.watch⟩]
  scenario := mobileIabF1SetupOutcomeNotificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem bapMappingConfigurationHandlingOrBapMappingConfigurationHandlingUnsuccessfully : Apart bapMappingConfigurationHandling bapMappingConfigurationHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuResourceConfigurationHandlingOrGnbDuResourceConfigurationHandlingUnsuccessfully : Apart gnbDuResourceConfigurationHandling gnbDuResourceConfigurationHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem iabTnlAddressRequestHandlingOrIabTnlAddressRequestHandlingUnsuccessfully : Apart iabTnlAddressRequestHandling iabTnlAddressRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem iabUpConfigurationUpdateRequestHandlingOrIabUpConfigurationUpdateRequestHandlingUnsuccessfully : Apart iabUpConfigurationUpdateRequestHandling iabUpConfigurationUpdateRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
