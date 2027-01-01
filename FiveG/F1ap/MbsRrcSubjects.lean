import FiveG.F1ap.MbsRrc

/-! F1AP, RRC information of MBS multicast: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def multicastCuToDuRrcInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "this is the RRC information for multicast from the gNB-CU to the gNB-DU", ie := ["Multicast CU to DU RRC Information"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "Multicast CU to DU RRC Information" [list "MBS Multicast MRB List" [[num "MRB ID" 1, group "MRB PDCP Config Broadcast" [group "MRB-PDCP-ConfigBroadcast" []]]]]] },
    knows 3 3 "gNB-DU1" 2 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "this is the RRC information for multicast from the gNB-DU to the gNB-CU", ie := ["Multicast DU to CU RRC Information"] },
    sends 4 4 "gNB-DU1" "gNB-CU1" 2 { name := "MULTICAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7]]]] },
    knows 5 5 "gNB-DU1" 3 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "this is the answer of the gNB-DU to the request for a multicast configuration for reception in RRC_INACTIVE", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"], place := [1] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 3 { name := "MULTICAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [group "MBS Multicast Configuration available" [group "MBS Multicast Configuration" [group "MBSMulticastConfiguration" []]]]]]]] },
    knows 7 7 "gNB-DU1" 4 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "the gNB-DU tells what became of the MBS multicast configuration", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Notification"], place := [1] },
    sends 8 8 "gNB-DU1" "gNB-CU1" 4 { name := "MULTICAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Notification" [group "MBS Multicast Configuration changed" [group "MBSMulticastConfiguration" []]]]]]] }]
def multicastCuToDuRrcInformationIeSubject : Subject where
  title := "F1AP elements: Multicast CU to DU RRC Information, Multicast DU to CU RRC Information, MBS Multicast Configuration Response Information, MBS Multicast Configuration Notification"
  members := [⟨multicastCuToDuRrcInformationIeComposition.watch⟩, ⟨multicastCuToDuRrcInformationIeContentAsSaid.watch⟩, ⟨multicastCuToDuRrcInformationIeSaysWhatIsSo.watch⟩, ⟨multicastDuToCuRrcInformationIeComposition.watch⟩, ⟨multicastDuToCuRrcInformationIeSaysWhatIsSo.watch⟩, ⟨mbsMulticastConfigurationResponseInformationIeComposition.watch⟩, ⟨mbsMulticastConfigurationResponseInformationIeContentAsSaid.watch⟩, ⟨mbsMulticastConfigurationResponseInformationIeSaysWhatIsSo.watch⟩, ⟨mbsMulticastConfigurationNotificationIeComposition.watch⟩, ⟨mbsMulticastConfigurationNotificationIeContentAsSaid.watch⟩, ⟨mbsMulticastConfigurationNotificationIeSaysWhatIsSo.watch⟩]
  scenario := multicastCuToDuRrcInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def multicastCuToDuCommonRrcInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "this is the common RRC information for multicast from the gNB-CU to the gNB-DU", ie := ["Multicast CU to DU Common RRC Information"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST COMMON CONFIGURATION REQUEST", ies := [num "Transaction ID" 1, group "Multicast CU to DU Common RRC Information" [list "Multicast Common CU2DU Cell List" [[num "NR CGI" 7, group "Multicast Common CU2DU Cell Information" []]]]] },
    knows 3 3 "gNB-CU1" 2 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "it is about the MBS multicast neighbour cells, for the multicast MCCH", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List", "Multicast Common CU2DU Cell Information", "MBS Multicast Neighbour Cell List Information provided"], place := [1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "MULTICAST COMMON CONFIGURATION REQUEST", ies := [num "Transaction ID" 1, group "Multicast CU to DU Common RRC Information" [list "Multicast Common CU2DU Cell List" [[num "NR CGI" 7, group "Multicast Common CU2DU Cell Information" [group "MBS Multicast Neighbour Cell List Information provided" [group "MBS-NeighbourCellList" [group "mbs-NeighbourCellList-r18" []], list "MTCH-NeighbourCell Session List" [[num "MBS Session ID" 7, group "MTCH-NeighbourCell provided" [group "mtch-NeighbourCell-r18" []]]]]]]]]] },
    knows 5 5 "gNB-CU1" 3 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "it is about the lists that go with the MBS threshold, for the multicast MCCH", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List", "Multicast Common CU2DU Cell Information", "ThresholdMBS-List Information provided"], place := [1] },
    knows 6 6 "gNB-CU1" 3 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "it has the value of thresholdIndex of TS 38.331", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List", "Multicast Common CU2DU Cell Information", "ThresholdMBS-List Information provided", "ThresholdIndex Session List", "ThresholdIndex"], place := [1, 1] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 3 { name := "MULTICAST COMMON CONFIGURATION REQUEST", ies := [num "Transaction ID" 1, group "Multicast CU to DU Common RRC Information" [list "Multicast Common CU2DU Cell List" [[num "NR CGI" 7, group "Multicast Common CU2DU Cell Information" [group "ThresholdMBS-List Information provided" [group "ThresholdMBS List" [group "thresholdMBS-List" []], list "ThresholdIndex Session List" [[num "MBS Session ID" 7, num "ThresholdIndex" 1]]]]]]]] },
    knows 8 8 "gNB-CU1" 4 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "this is the state of the reception of an MBS multicast session", ie := ["MBS Multicast Session Reception State"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 4 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, word "MBS Multicast Session Reception State" "start monitoring G-RNTI"] }]
def multicastCuToDuCommonRrcInformationIeSubject : Subject where
  title := "F1AP elements: Multicast CU to DU Common RRC Information, Update MBS Multicast Neighbour Cell List Information, Update ThresholdMBS-List Information, MBS Multicast Session Reception State"
  members := [⟨multicastCuToDuCommonRrcInformationIeComposition.watch⟩, ⟨multicastCuToDuCommonRrcInformationIeSaysWhatIsSo.watch⟩, ⟨updateMbsMulticastNeighbourCellListInformationIeComposition.watch⟩, ⟨updateMbsMulticastNeighbourCellListInformationIeContentAsSaid.watch⟩, ⟨updateMbsMulticastNeighbourCellListInformationIeSaysWhatIsSo.watch⟩, ⟨updateThresholdmbsListInformationIeComposition.watch⟩, ⟨updateThresholdmbsListInformationIeContentAsSaid.watch⟩, ⟨updateThresholdmbsListInformationIeSaysWhatIsSo.watch⟩, ⟨mbsMulticastSessionReceptionStateIeComposition.watch⟩, ⟨mbsMulticastSessionReceptionStateIeSaysWhatIsSo.watch⟩]
  scenario := multicastCuToDuCommonRrcInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def multicastRrcInactiveReceptionModeIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "it is about the multicast RRC_INACTIVE reception mode for a multicast MBS session in a cell", ie := ["Multicast CU to DU RRC Information", "MBS Multicast Cell List", "Multicast RRC_INACTIVE Reception Mode"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "the multicast RRC_INACTIVE reception mode is activated", ie := ["Multicast CU to DU RRC Information", "MBS Multicast Cell List", "Multicast RRC_INACTIVE Reception Mode"], place := [1] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "Multicast CU to DU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, word "Multicast RRC_INACTIVE Reception Mode" "activated"]]]] }]
def multicastRrcInactiveReceptionModeIeSubject : Subject where
  title := "F1AP elements: Multicast RRC_INACTIVE Reception Mode"
  members := [⟨multicastRrcInactiveReceptionModeIeComposition.watch⟩, ⟨multicastRrcInactiveReceptionModeIeSaysWhatIsSo.watch⟩]
  scenario := multicastRrcInactiveReceptionModeIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
