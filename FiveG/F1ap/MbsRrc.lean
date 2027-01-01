import FiveG.F1ap.MbsRrcTables

/-! F1AP, RRC information of MBS multicast: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.310 Multicast CU to DU RRC Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multicastCuToDuRrcInformationIeComposition : Rule (ElementSent "Multicast CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.310"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn multicastCuToDuRrcInformationIeTable x.ies = [] ∧ outsideIn multicastCuToDuRrcInformationIeTable x.ies = [] ∧ invalidIn multicastCuToDuRrcInformationIeTable x.ies = [] ∧ misassignedIn multicastCuToDuRrcInformationIeTable x.criticality = []
  respected := multicastCuToDuRrcInformationIeExample
  broken := { multicastCuToDuRrcInformationIeExample with ies := multicastCuToDuRrcInformationIeExample.ies ++ multicastCuToDuRrcInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCuToDuRrcInformationIeComposition.watch : Watch multicastCuToDuRrcInformationIeComposition where read := elements "Multicast CU to DU RRC Information" multicastCuToDuRrcInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev multicastCuToDuRrcInformationIeContentAsSaid : Rule (ElementSent "Multicast CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.310"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ multicastCuToDuRrcInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled multicastCuToDuRrcInformationIeContents = []
  respected := multicastCuToDuRrcInformationIeExample
  broken := { multicastCuToDuRrcInformationIeExample with ies := [list "MBS Multicast MRB List" [[num "MRB ID" 1, group "MRB PDCP Config Broadcast" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCuToDuRrcInformationIeContentAsSaid.watch : Watch multicastCuToDuRrcInformationIeContentAsSaid where read := elements "Multicast CU to DU RRC Information" multicastCuToDuRrcInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multicastCuToDuRrcInformationIeSaysWhatIsSo : Rule (ElementSent "Multicast CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.310"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastCuToDuRrcInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastCuToDuRrcInformationIeMeanings, s.2 = s.1
  respected := multicastCuToDuRrcInformationIeExample
  broken := { multicastCuToDuRrcInformationIeExample with facts := [{ what := "this is the RRC information for multicast from the gNB-CU to the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCuToDuRrcInformationIeSaysWhatIsSo.watch : Watch multicastCuToDuRrcInformationIeSaysWhatIsSo where read := elements "Multicast CU to DU RRC Information" multicastCuToDuRrcInformationIePlaces

/-! ## 9.3.1.311 Multicast DU to CU RRC Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multicastDuToCuRrcInformationIeComposition : Rule (ElementSent "Multicast DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.311"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn multicastDuToCuRrcInformationIeTable x.ies = [] ∧ outsideIn multicastDuToCuRrcInformationIeTable x.ies = [] ∧ invalidIn multicastDuToCuRrcInformationIeTable x.ies = [] ∧ misassignedIn multicastDuToCuRrcInformationIeTable x.criticality = []
  respected := multicastDuToCuRrcInformationIeExample
  broken := { multicastDuToCuRrcInformationIeExample with ies := multicastDuToCuRrcInformationIeExample.ies ++ multicastDuToCuRrcInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDuToCuRrcInformationIeComposition.watch : Watch multicastDuToCuRrcInformationIeComposition where read := elements "Multicast DU to CU RRC Information" multicastDuToCuRrcInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multicastDuToCuRrcInformationIeSaysWhatIsSo : Rule (ElementSent "Multicast DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.311"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastDuToCuRrcInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastDuToCuRrcInformationIeMeanings, s.2 = s.1
  respected := multicastDuToCuRrcInformationIeExample
  broken := { multicastDuToCuRrcInformationIeExample with facts := [{ what := "this is the RRC information for multicast from the gNB-DU to the gNB-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDuToCuRrcInformationIeSaysWhatIsSo.watch : Watch multicastDuToCuRrcInformationIeSaysWhatIsSo where read := elements "Multicast DU to CU RRC Information" multicastDuToCuRrcInformationIePlaces

/-! ## 9.3.1.312 MBS Multicast Configuration Response Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/27 in problems.json. -/
abbrev mbsMulticastConfigurationResponseInformationIeComposition : Rule (ElementSent "MBS Multicast Configuration Response Information") where
  sources := [⟨"38.473", "9.3.1.312"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn mbsMulticastConfigurationResponseInformationIeTable x.ies = [] ∧ outsideIn mbsMulticastConfigurationResponseInformationIeTable x.ies = [] ∧ invalidIn mbsMulticastConfigurationResponseInformationIeTable x.ies = [] ∧ misassignedIn mbsMulticastConfigurationResponseInformationIeTable x.criticality = []
  respected := mbsMulticastConfigurationResponseInformationIeExample
  broken := { mbsMulticastConfigurationResponseInformationIeExample with ies := mbsMulticastConfigurationResponseInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastConfigurationResponseInformationIeComposition.watch : Watch mbsMulticastConfigurationResponseInformationIeComposition where read := elements "MBS Multicast Configuration Response Information" mbsMulticastConfigurationResponseInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev mbsMulticastConfigurationResponseInformationIeContentAsSaid : Rule (ElementSent "MBS Multicast Configuration Response Information") where
  sources := [⟨"38.473", "9.3.1.312"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ mbsMulticastConfigurationResponseInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled mbsMulticastConfigurationResponseInformationIeContents = []
  respected := mbsMulticastConfigurationResponseInformationIeExample
  broken := { mbsMulticastConfigurationResponseInformationIeExample with ies := [group "MBS Multicast Configuration available" [group "MBS Multicast Configuration" [group "something else" []]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastConfigurationResponseInformationIeContentAsSaid.watch : Watch mbsMulticastConfigurationResponseInformationIeContentAsSaid where read := elements "MBS Multicast Configuration Response Information" mbsMulticastConfigurationResponseInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsMulticastConfigurationResponseInformationIeSaysWhatIsSo : Rule (ElementSent "MBS Multicast Configuration Response Information") where
  sources := [⟨"38.473", "9.3.1.312"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said mbsMulticastConfigurationResponseInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsMulticastConfigurationResponseInformationIeMeanings, s.2 = s.1
  respected := mbsMulticastConfigurationResponseInformationIeExample
  broken := { mbsMulticastConfigurationResponseInformationIeExample with facts := [{ what := "this is the answer of the gNB-DU to the request for a multicast configuration for reception in RRC_INACTIVE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastConfigurationResponseInformationIeSaysWhatIsSo.watch : Watch mbsMulticastConfigurationResponseInformationIeSaysWhatIsSo where read := elements "MBS Multicast Configuration Response Information" mbsMulticastConfigurationResponseInformationIePlaces

/-! ## 9.3.1.313 MBS Multicast Configuration Notification -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsMulticastConfigurationNotificationIeComposition : Rule (ElementSent "MBS Multicast Configuration Notification") where
  sources := [⟨"38.473", "9.3.1.313"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn mbsMulticastConfigurationNotificationIeTable x.ies = [] ∧ outsideIn mbsMulticastConfigurationNotificationIeTable x.ies = [] ∧ invalidIn mbsMulticastConfigurationNotificationIeTable x.ies = [] ∧ misassignedIn mbsMulticastConfigurationNotificationIeTable x.criticality = []
  respected := mbsMulticastConfigurationNotificationIeExample
  broken := { mbsMulticastConfigurationNotificationIeExample with ies := mbsMulticastConfigurationNotificationIeExample.ies ++ mbsMulticastConfigurationNotificationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastConfigurationNotificationIeComposition.watch : Watch mbsMulticastConfigurationNotificationIeComposition where read := elements "MBS Multicast Configuration Notification" mbsMulticastConfigurationNotificationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev mbsMulticastConfigurationNotificationIeContentAsSaid : Rule (ElementSent "MBS Multicast Configuration Notification") where
  sources := [⟨"38.473", "9.3.1.313"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ mbsMulticastConfigurationNotificationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled mbsMulticastConfigurationNotificationIeContents = []
  respected := mbsMulticastConfigurationNotificationIeExample
  broken := { mbsMulticastConfigurationNotificationIeExample with ies := [group "MBS Multicast Configuration changed" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastConfigurationNotificationIeContentAsSaid.watch : Watch mbsMulticastConfigurationNotificationIeContentAsSaid where read := elements "MBS Multicast Configuration Notification" mbsMulticastConfigurationNotificationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsMulticastConfigurationNotificationIeSaysWhatIsSo : Rule (ElementSent "MBS Multicast Configuration Notification") where
  sources := [⟨"38.473", "9.3.1.313"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said mbsMulticastConfigurationNotificationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsMulticastConfigurationNotificationIeMeanings, s.2 = s.1
  respected := mbsMulticastConfigurationNotificationIeExample
  broken := { mbsMulticastConfigurationNotificationIeExample with facts := [{ what := "the gNB-DU tells what became of the MBS multicast configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastConfigurationNotificationIeSaysWhatIsSo.watch : Watch mbsMulticastConfigurationNotificationIeSaysWhatIsSo where read := elements "MBS Multicast Configuration Notification" mbsMulticastConfigurationNotificationIePlaces

/-! ## 9.3.1.314 Multicast CU to DU Common RRC Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multicastCuToDuCommonRrcInformationIeComposition : Rule (ElementSent "Multicast CU to DU Common RRC Information") where
  sources := [⟨"38.473", "9.3.1.314"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn multicastCuToDuCommonRrcInformationIeTable x.ies = [] ∧ outsideIn multicastCuToDuCommonRrcInformationIeTable x.ies = [] ∧ invalidIn multicastCuToDuCommonRrcInformationIeTable x.ies = [] ∧ misassignedIn multicastCuToDuCommonRrcInformationIeTable x.criticality = []
  respected := multicastCuToDuCommonRrcInformationIeExample
  broken := { multicastCuToDuCommonRrcInformationIeExample with ies := multicastCuToDuCommonRrcInformationIeExample.ies ++ multicastCuToDuCommonRrcInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCuToDuCommonRrcInformationIeComposition.watch : Watch multicastCuToDuCommonRrcInformationIeComposition where read := elements "Multicast CU to DU Common RRC Information" multicastCuToDuCommonRrcInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multicastCuToDuCommonRrcInformationIeSaysWhatIsSo : Rule (ElementSent "Multicast CU to DU Common RRC Information") where
  sources := [⟨"38.473", "9.3.1.314"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastCuToDuCommonRrcInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastCuToDuCommonRrcInformationIeMeanings, s.2 = s.1
  respected := multicastCuToDuCommonRrcInformationIeExample
  broken := { multicastCuToDuCommonRrcInformationIeExample with facts := [{ what := "this is the common RRC information for multicast from the gNB-CU to the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCuToDuCommonRrcInformationIeSaysWhatIsSo.watch : Watch multicastCuToDuCommonRrcInformationIeSaysWhatIsSo where read := elements "Multicast CU to DU Common RRC Information" multicastCuToDuCommonRrcInformationIePlaces

/-! ## 9.3.1.315 Update MBS Multicast Neighbour Cell List Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev updateMbsMulticastNeighbourCellListInformationIeComposition : Rule (ElementSent "Update MBS Multicast Neighbour Cell List Information") where
  sources := [⟨"38.473", "9.3.1.315"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn updateMbsMulticastNeighbourCellListInformationIeTable x.ies = [] ∧ outsideIn updateMbsMulticastNeighbourCellListInformationIeTable x.ies = [] ∧ invalidIn updateMbsMulticastNeighbourCellListInformationIeTable x.ies = [] ∧ misassignedIn updateMbsMulticastNeighbourCellListInformationIeTable x.criticality = []
  respected := updateMbsMulticastNeighbourCellListInformationIeExample
  broken := { updateMbsMulticastNeighbourCellListInformationIeExample with ies := updateMbsMulticastNeighbourCellListInformationIeExample.ies ++ updateMbsMulticastNeighbourCellListInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMbsMulticastNeighbourCellListInformationIeComposition.watch : Watch updateMbsMulticastNeighbourCellListInformationIeComposition where read := elements "Update MBS Multicast Neighbour Cell List Information" updateMbsMulticastNeighbourCellListInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev updateMbsMulticastNeighbourCellListInformationIeContentAsSaid : Rule (ElementSent "Update MBS Multicast Neighbour Cell List Information") where
  sources := [⟨"38.473", "9.3.1.315"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ updateMbsMulticastNeighbourCellListInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled updateMbsMulticastNeighbourCellListInformationIeContents = []
  respected := updateMbsMulticastNeighbourCellListInformationIeExample
  broken := { updateMbsMulticastNeighbourCellListInformationIeExample with ies := [list "MTCH-NeighbourCell Session List" [[num "MBS Session ID" 7, group "MTCH-NeighbourCell provided" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMbsMulticastNeighbourCellListInformationIeContentAsSaid.watch : Watch updateMbsMulticastNeighbourCellListInformationIeContentAsSaid where read := elements "Update MBS Multicast Neighbour Cell List Information" updateMbsMulticastNeighbourCellListInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev updateMbsMulticastNeighbourCellListInformationIeSaysWhatIsSo : Rule (ElementSent "Update MBS Multicast Neighbour Cell List Information") where
  sources := [⟨"38.473", "9.3.1.315"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said updateMbsMulticastNeighbourCellListInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said updateMbsMulticastNeighbourCellListInformationIeMeanings, s.2 = s.1
  respected := updateMbsMulticastNeighbourCellListInformationIeExample
  broken := { updateMbsMulticastNeighbourCellListInformationIeExample with facts := [{ what := "it is about the MBS multicast neighbour cells, for the multicast MCCH", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMbsMulticastNeighbourCellListInformationIeSaysWhatIsSo.watch : Watch updateMbsMulticastNeighbourCellListInformationIeSaysWhatIsSo where read := elements "Update MBS Multicast Neighbour Cell List Information" updateMbsMulticastNeighbourCellListInformationIePlaces

/-! ## 9.3.1.316 Update ThresholdMBS-List Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev updateThresholdmbsListInformationIeComposition : Rule (ElementSent "Update ThresholdMBS-List Information") where
  sources := [⟨"38.473", "9.3.1.316"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn updateThresholdmbsListInformationIeTable x.ies = [] ∧ outsideIn updateThresholdmbsListInformationIeTable x.ies = [] ∧ invalidIn updateThresholdmbsListInformationIeTable x.ies = [] ∧ misassignedIn updateThresholdmbsListInformationIeTable x.criticality = []
  respected := updateThresholdmbsListInformationIeExample
  broken := { updateThresholdmbsListInformationIeExample with ies := updateThresholdmbsListInformationIeExample.ies ++ updateThresholdmbsListInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateThresholdmbsListInformationIeComposition.watch : Watch updateThresholdmbsListInformationIeComposition where read := elements "Update ThresholdMBS-List Information" updateThresholdmbsListInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev updateThresholdmbsListInformationIeContentAsSaid : Rule (ElementSent "Update ThresholdMBS-List Information") where
  sources := [⟨"38.473", "9.3.1.316"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ updateThresholdmbsListInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled updateThresholdmbsListInformationIeContents = []
  respected := updateThresholdmbsListInformationIeExample
  broken := { updateThresholdmbsListInformationIeExample with ies := [group "ThresholdMBS List" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateThresholdmbsListInformationIeContentAsSaid.watch : Watch updateThresholdmbsListInformationIeContentAsSaid where read := elements "Update ThresholdMBS-List Information" updateThresholdmbsListInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev updateThresholdmbsListInformationIeSaysWhatIsSo : Rule (ElementSent "Update ThresholdMBS-List Information") where
  sources := [⟨"38.473", "9.3.1.316"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said updateThresholdmbsListInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said updateThresholdmbsListInformationIeMeanings, s.2 = s.1
  respected := updateThresholdmbsListInformationIeExample
  broken := { updateThresholdmbsListInformationIeExample with facts := [{ what := "it is about the lists that go with the MBS threshold, for the multicast MCCH", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateThresholdmbsListInformationIeSaysWhatIsSo.watch : Watch updateThresholdmbsListInformationIeSaysWhatIsSo where read := elements "Update ThresholdMBS-List Information" updateThresholdmbsListInformationIePlaces

/-! ## 9.3.1.317 MBS Multicast Session Reception State -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsMulticastSessionReceptionStateIeComposition : Rule (ElementSent "MBS Multicast Session Reception State") where
  sources := [⟨"38.473", "9.3.1.317"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mbsMulticastSessionReceptionStateIeTable x.ies = [] ∧ outsideIn mbsMulticastSessionReceptionStateIeTable x.ies = [] ∧ invalidIn mbsMulticastSessionReceptionStateIeTable x.ies = [] ∧ misassignedIn mbsMulticastSessionReceptionStateIeTable x.criticality = []
  respected := mbsMulticastSessionReceptionStateIeExample
  broken := { mbsMulticastSessionReceptionStateIeExample with ies := mbsMulticastSessionReceptionStateIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastSessionReceptionStateIeComposition.watch : Watch mbsMulticastSessionReceptionStateIeComposition where read := elements "MBS Multicast Session Reception State" mbsMulticastSessionReceptionStateIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsMulticastSessionReceptionStateIeSaysWhatIsSo : Rule (ElementSent "MBS Multicast Session Reception State") where
  sources := [⟨"38.473", "9.3.1.317"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mbsMulticastSessionReceptionStateIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsMulticastSessionReceptionStateIeMeanings, s.2 = s.1
  respected := mbsMulticastSessionReceptionStateIeExample
  broken := { mbsMulticastSessionReceptionStateIeExample with facts := [{ what := "this is the state of the reception of an MBS multicast session", yes := false, ie := ["MBS Multicast Session Reception State"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastSessionReceptionStateIeSaysWhatIsSo.watch : Watch mbsMulticastSessionReceptionStateIeSaysWhatIsSo where read := elements "MBS Multicast Session Reception State" mbsMulticastSessionReceptionStateIePlaces

/-! ## 9.3.1.318 Multicast RRC_INACTIVE Reception Mode -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multicastRrcInactiveReceptionModeIeComposition : Rule (ElementSent "Multicast RRC_INACTIVE Reception Mode") where
  sources := [⟨"38.473", "9.3.1.318"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn multicastRrcInactiveReceptionModeIeTable x.ies = [] ∧ outsideIn multicastRrcInactiveReceptionModeIeTable x.ies = [] ∧ invalidIn multicastRrcInactiveReceptionModeIeTable x.ies = [] ∧ misassignedIn multicastRrcInactiveReceptionModeIeTable x.criticality = []
  respected := multicastRrcInactiveReceptionModeIeExample
  broken := { multicastRrcInactiveReceptionModeIeExample with ies := multicastRrcInactiveReceptionModeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRrcInactiveReceptionModeIeComposition.watch : Watch multicastRrcInactiveReceptionModeIeComposition where read := elements "Multicast RRC_INACTIVE Reception Mode" multicastRrcInactiveReceptionModeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multicastRrcInactiveReceptionModeIeSaysWhatIsSo : Rule (ElementSent "Multicast RRC_INACTIVE Reception Mode") where
  sources := [⟨"38.473", "9.3.1.318"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastRrcInactiveReceptionModeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastRrcInactiveReceptionModeIeMeanings, s.2 = s.1
  respected := multicastRrcInactiveReceptionModeIeExample
  broken := { multicastRrcInactiveReceptionModeIeExample with facts := [{ what := "it is about the multicast RRC_INACTIVE reception mode for a multicast MBS session in a cell", yes := false, ie := ["Multicast RRC_INACTIVE Reception Mode"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRrcInactiveReceptionModeIeSaysWhatIsSo.watch : Watch multicastRrcInactiveReceptionModeIeSaysWhatIsSo where read := elements "Multicast RRC_INACTIVE Reception Mode" multicastRrcInactiveReceptionModeIePlaces

end FiveG.F1ap
