import FiveG.F1ap.MbsTables

/-! F1AP, MBS sessions: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.218 MBS Session ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsSessionIdIeComposition : Rule (ElementSent "MBS Session ID") where
  sources := [⟨"38.473", "9.3.1.218"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mbsSessionIdIeTable x.ies = [] ∧ outsideIn mbsSessionIdIeTable x.ies = [] ∧ invalidIn mbsSessionIdIeTable x.ies = [] ∧ misassignedIn mbsSessionIdIeTable x.criticality = []
  respected := mbsSessionIdIeExample
  broken := { mbsSessionIdIeExample with ies := mbsSessionIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSessionIdIeComposition.watch : Watch mbsSessionIdIeComposition where read := elements "MBS Session ID" mbsSessionIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsSessionIdIeSaysWhatIsSo : Rule (ElementSent "MBS Session ID") where
  sources := [⟨"38.473", "9.3.1.218"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mbsSessionIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsSessionIdIeMeanings, s.2 = s.1
  respected := mbsSessionIdIeExample
  broken := { mbsSessionIdIeExample with facts := [{ what := "it identifies an MBS session, and no other", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSessionIdIeSaysWhatIsSo.watch : Watch mbsSessionIdIeSaysWhatIsSo where read := elements "MBS Session ID" mbsSessionIdIePlaces

/-! ## 9.3.1.219 gNB-CU MBS F1AP ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbCuMbsF1apIdIeComposition : Rule (ElementSent "gNB-CU MBS F1AP ID") where
  sources := [⟨"38.473", "9.3.1.219"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gnbCuMbsF1apIdIeTable x.ies = [] ∧ outsideIn gnbCuMbsF1apIdIeTable x.ies = [] ∧ invalidIn gnbCuMbsF1apIdIeTable x.ies = [] ∧ misassignedIn gnbCuMbsF1apIdIeTable x.criticality = []
  respected := gnbCuMbsF1apIdIeExample
  broken := { gnbCuMbsF1apIdIeExample with ies := gnbCuMbsF1apIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuMbsF1apIdIeComposition.watch : Watch gnbCuMbsF1apIdIeComposition where read := elements "gNB-CU MBS F1AP ID" gnbCuMbsF1apIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbCuMbsF1apIdIeSaysWhatIsSo : Rule (ElementSent "gNB-CU MBS F1AP ID") where
  sources := [⟨"38.473", "9.3.1.219"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gnbCuMbsF1apIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbCuMbsF1apIdIeMeanings, s.2 = s.1
  respected := gnbCuMbsF1apIdIeExample
  broken := { gnbCuMbsF1apIdIeExample with facts := [{ what := "it is the one number of this MBS association over the F1 interface within the gNB-CU", yes := false, ie := ["gNB-CU MBS F1AP ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuMbsF1apIdIeSaysWhatIsSo.watch : Watch gnbCuMbsF1apIdIeSaysWhatIsSo where read := elements "gNB-CU MBS F1AP ID" gnbCuMbsF1apIdIePlaces

/-! ## 9.3.1.220 gNB-DU MBS F1AP ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbDuMbsF1apIdIeComposition : Rule (ElementSent "gNB-DU MBS F1AP ID") where
  sources := [⟨"38.473", "9.3.1.220"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gnbDuMbsF1apIdIeTable x.ies = [] ∧ outsideIn gnbDuMbsF1apIdIeTable x.ies = [] ∧ invalidIn gnbDuMbsF1apIdIeTable x.ies = [] ∧ misassignedIn gnbDuMbsF1apIdIeTable x.criticality = []
  respected := gnbDuMbsF1apIdIeExample
  broken := { gnbDuMbsF1apIdIeExample with ies := gnbDuMbsF1apIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuMbsF1apIdIeComposition.watch : Watch gnbDuMbsF1apIdIeComposition where read := elements "gNB-DU MBS F1AP ID" gnbDuMbsF1apIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbDuMbsF1apIdIeSaysWhatIsSo : Rule (ElementSent "gNB-DU MBS F1AP ID") where
  sources := [⟨"38.473", "9.3.1.220"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gnbDuMbsF1apIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuMbsF1apIdIeMeanings, s.2 = s.1
  respected := gnbDuMbsF1apIdIeExample
  broken := { gnbDuMbsF1apIdIeExample with facts := [{ what := "it is the one number of this MBS association over the F1 interface within the gNB-DU", yes := false, ie := ["gNB-DU MBS F1AP ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuMbsF1apIdIeSaysWhatIsSo.watch : Watch gnbDuMbsF1apIdIeSaysWhatIsSo where read := elements "gNB-DU MBS F1AP ID" gnbDuMbsF1apIdIePlaces

/-! ## 9.3.1.221 MBS Area Session ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsAreaSessionIdIeComposition : Rule (ElementSent "MBS Area Session ID") where
  sources := [⟨"38.473", "9.3.1.221"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn mbsAreaSessionIdIeTable x.ies = [] ∧ outsideIn mbsAreaSessionIdIeTable x.ies = [] ∧ invalidIn mbsAreaSessionIdIeTable x.ies = [] ∧ misassignedIn mbsAreaSessionIdIeTable x.criticality = []
  respected := mbsAreaSessionIdIeExample
  broken := { mbsAreaSessionIdIeExample with ies := mbsAreaSessionIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAreaSessionIdIeComposition.watch : Watch mbsAreaSessionIdIeComposition where read := elements "MBS Area Session ID" mbsAreaSessionIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsAreaSessionIdIeSaysWhatIsSo : Rule (ElementSent "MBS Area Session ID") where
  sources := [⟨"38.473", "9.3.1.221"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said mbsAreaSessionIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsAreaSessionIdIeMeanings, s.2 = s.1
  respected := mbsAreaSessionIdIeExample
  broken := { mbsAreaSessionIdIeExample with facts := [{ what := "this is the Area Session ID of an MBS session whose content depends on the location", yes := false, ie := ["MBS Area Session ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAreaSessionIdIeSaysWhatIsSo.watch : Watch mbsAreaSessionIdIeSaysWhatIsSo where read := elements "MBS Area Session ID" mbsAreaSessionIdIePlaces

/-! ## 9.3.1.222 MBS Service Area -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsServiceAreaIeComposition : Rule (ElementSent "MBS Service Area") where
  sources := [⟨"38.473", "9.3.1.222"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mbsServiceAreaIeTable x.ies = [] ∧ outsideIn mbsServiceAreaIeTable x.ies = [] ∧ invalidIn mbsServiceAreaIeTable x.ies = [] ∧ misassignedIn mbsServiceAreaIeTable x.criticality = []
  respected := mbsServiceAreaIeExample
  broken := { mbsServiceAreaIeExample with ies := mbsServiceAreaIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsServiceAreaIeComposition.watch : Watch mbsServiceAreaIeComposition where read := elements "MBS Service Area" mbsServiceAreaIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsServiceAreaIeSaysWhatIsSo : Rule (ElementSent "MBS Service Area") where
  sources := [⟨"38.473", "9.3.1.222"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mbsServiceAreaIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsServiceAreaIeMeanings, s.2 = s.1
  respected := mbsServiceAreaIeExample
  broken := { mbsServiceAreaIeExample with facts := [{ what := "this is the MBS service area", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsServiceAreaIeSaysWhatIsSo.watch : Watch mbsServiceAreaIeSaysWhatIsSo where read := elements "MBS Service Area" mbsServiceAreaIePlaces

/-! ## 9.3.1.223 MBS Service Area Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsServiceAreaInformationIeComposition : Rule (ElementSent "MBS Service Area Information") where
  sources := [⟨"38.473", "9.3.1.223"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mbsServiceAreaInformationIeTable x.ies = [] ∧ outsideIn mbsServiceAreaInformationIeTable x.ies = [] ∧ invalidIn mbsServiceAreaInformationIeTable x.ies = [] ∧ misassignedIn mbsServiceAreaInformationIeTable x.criticality = []
  respected := mbsServiceAreaInformationIeExample
  broken := { mbsServiceAreaInformationIeExample with ies := mbsServiceAreaInformationIeExample.ies ++ mbsServiceAreaInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsServiceAreaInformationIeComposition.watch : Watch mbsServiceAreaInformationIeComposition where read := elements "MBS Service Area Information" mbsServiceAreaInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsServiceAreaInformationIeSaysWhatIsSo : Rule (ElementSent "MBS Service Area Information") where
  sources := [⟨"38.473", "9.3.1.223"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mbsServiceAreaInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsServiceAreaInformationIeMeanings, s.2 = s.1
  respected := mbsServiceAreaInformationIeExample
  broken := { mbsServiceAreaInformationIeExample with facts := [{ what := "it is about the MBS service area", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsServiceAreaInformationIeSaysWhatIsSo.watch : Watch mbsServiceAreaInformationIeSaysWhatIsSo where read := elements "MBS Service Area Information" mbsServiceAreaInformationIePlaces

/-! ## 9.3.1.224 MRB ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mrbIdIeComposition : Rule (ElementSent "MRB ID") where
  sources := [⟨"38.473", "9.3.1.224"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn mrbIdIeTable x.ies = [] ∧ outsideIn mrbIdIeTable x.ies = [] ∧ invalidIn mrbIdIeTable x.ies = [] ∧ misassignedIn mrbIdIeTable x.criticality = []
  respected := mrbIdIeExample
  broken := { mrbIdIeExample with ies := mrbIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mrbIdIeComposition.watch : Watch mrbIdIeComposition where read := elements "MRB ID" mrbIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mrbIdIeSaysWhatIsSo : Rule (ElementSent "MRB ID") where
  sources := [⟨"38.473", "9.3.1.224"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said mrbIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mrbIdIeMeanings, s.2 = s.1
  respected := mrbIdIeExample
  broken := { mrbIdIeExample with facts := [{ what := "it is the MRB ID of TS 38.401", yes := false, ie := ["MRB ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mrbIdIeSaysWhatIsSo.watch : Watch mrbIdIeSaysWhatIsSo where read := elements "MRB ID" mrbIdIePlaces

/-! ## 9.3.1.225 MBS CU to DU RRC Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsCuToDuRrcInformationIeComposition : Rule (ElementSent "MBS CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.225"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mbsCuToDuRrcInformationIeTable x.ies = [] ∧ outsideIn mbsCuToDuRrcInformationIeTable x.ies = [] ∧ invalidIn mbsCuToDuRrcInformationIeTable x.ies = [] ∧ misassignedIn mbsCuToDuRrcInformationIeTable x.criticality = []
  respected := mbsCuToDuRrcInformationIeExample
  broken := { mbsCuToDuRrcInformationIeExample with ies := mbsCuToDuRrcInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsCuToDuRrcInformationIeComposition.watch : Watch mbsCuToDuRrcInformationIeComposition where read := elements "MBS CU to DU RRC Information" mbsCuToDuRrcInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev mbsCuToDuRrcInformationIeContentAsSaid : Rule (ElementSent "MBS CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.225"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ mbsCuToDuRrcInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled mbsCuToDuRrcInformationIeContents = []
  respected := mbsCuToDuRrcInformationIeExample
  broken := { mbsCuToDuRrcInformationIeExample with ies := [list "MBS Broadcast Cell List" [[num "NR CGI" 7, group "mtch-neighbourCell" [group "something else" []]]], list "MBS Broadcast MRB List" [[num "MRB ID" 1, raw "MRB PDCP Config Broadcast" [1]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsCuToDuRrcInformationIeContentAsSaid.watch : Watch mbsCuToDuRrcInformationIeContentAsSaid where read := elements "MBS CU to DU RRC Information" mbsCuToDuRrcInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsCuToDuRrcInformationIeSaysWhatIsSo : Rule (ElementSent "MBS CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.225"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mbsCuToDuRrcInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsCuToDuRrcInformationIeMeanings, s.2 = s.1
  respected := mbsCuToDuRrcInformationIeExample
  broken := { mbsCuToDuRrcInformationIeExample with facts := [{ what := "this is the RRC information for MBS from the gNB-CU to the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsCuToDuRrcInformationIeSaysWhatIsSo.watch : Watch mbsCuToDuRrcInformationIeSaysWhatIsSo where read := elements "MBS CU to DU RRC Information" mbsCuToDuRrcInformationIePlaces

/-! ## 9.3.1.226 MBS Broadcast Neighbour Cell List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsBroadcastNeighbourCellListIeComposition : Rule (ElementSent "MBS Broadcast Neighbour Cell List") where
  sources := [⟨"38.473", "9.3.1.226"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mbsBroadcastNeighbourCellListIeTable x.ies = [] ∧ outsideIn mbsBroadcastNeighbourCellListIeTable x.ies = [] ∧ invalidIn mbsBroadcastNeighbourCellListIeTable x.ies = [] ∧ misassignedIn mbsBroadcastNeighbourCellListIeTable x.criticality = []
  respected := mbsBroadcastNeighbourCellListIeExample
  broken := { mbsBroadcastNeighbourCellListIeExample with ies := mbsBroadcastNeighbourCellListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsBroadcastNeighbourCellListIeComposition.watch : Watch mbsBroadcastNeighbourCellListIeComposition where read := elements "MBS Broadcast Neighbour Cell List" mbsBroadcastNeighbourCellListIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev mbsBroadcastNeighbourCellListIeContentAsSaid : Rule (ElementSent "MBS Broadcast Neighbour Cell List") where
  sources := [⟨"38.473", "9.3.1.226"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ mbsBroadcastNeighbourCellListIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled mbsBroadcastNeighbourCellListIeContents = []
  respected := mbsBroadcastNeighbourCellListIeExample
  broken := { mbsBroadcastNeighbourCellListIeExample with ies := [group "MBS Broadcast Neighbour Cell List" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsBroadcastNeighbourCellListIeContentAsSaid.watch : Watch mbsBroadcastNeighbourCellListIeContentAsSaid where read := elements "MBS Broadcast Neighbour Cell List" mbsBroadcastNeighbourCellListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsBroadcastNeighbourCellListIeSaysWhatIsSo : Rule (ElementSent "MBS Broadcast Neighbour Cell List") where
  sources := [⟨"38.473", "9.3.1.226"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mbsBroadcastNeighbourCellListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsBroadcastNeighbourCellListIeMeanings, s.2 = s.1
  respected := mbsBroadcastNeighbourCellListIeExample
  broken := { mbsBroadcastNeighbourCellListIeExample with facts := [{ what := "these neighbour cells provide too the MBS sessions that go on over broadcast MRBs in the present cells", yes := false, ie := ["MBS Broadcast Neighbour Cell List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsBroadcastNeighbourCellListIeSaysWhatIsSo.watch : Watch mbsBroadcastNeighbourCellListIeSaysWhatIsSo where read := elements "MBS Broadcast Neighbour Cell List" mbsBroadcastNeighbourCellListIePlaces

/-! ## 9.3.1.272 Multicast MBS Session List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multicastMbsSessionListIeComposition : Rule (ElementSent "Multicast MBS Session List") where
  sources := [⟨"38.473", "9.3.1.272"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn multicastMbsSessionListIeTable x.ies = [] ∧ outsideIn multicastMbsSessionListIeTable x.ies = [] ∧ invalidIn multicastMbsSessionListIeTable x.ies = [] ∧ misassignedIn multicastMbsSessionListIeTable x.criticality = []
  respected := multicastMbsSessionListIeExample
  broken := { multicastMbsSessionListIeExample with ies := multicastMbsSessionListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMbsSessionListIeComposition.watch : Watch multicastMbsSessionListIeComposition where read := elements "Multicast MBS Session List" multicastMbsSessionListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multicastMbsSessionListIeSaysWhatIsSo : Rule (ElementSent "Multicast MBS Session List") where
  sources := [⟨"38.473", "9.3.1.272"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastMbsSessionListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastMbsSessionListIeMeanings, s.2 = s.1
  respected := multicastMbsSessionListIeExample
  broken := { multicastMbsSessionListIeExample with facts := [{ what := "the UE has joined these multicast MBS sessions", yes := false, ie := ["Multicast MBS Session Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMbsSessionListIeSaysWhatIsSo.watch : Watch multicastMbsSessionListIeSaysWhatIsSo where read := elements "Multicast MBS Session List" multicastMbsSessionListIePlaces

/-! ## 9.3.1.275 MRB RLC Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mrbRlcConfigurationIeComposition : Rule (ElementSent "MRB RLC Configuration") where
  sources := [⟨"38.473", "9.3.1.275"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn mrbRlcConfigurationIeTable x.ies = [] ∧ outsideIn mrbRlcConfigurationIeTable x.ies = [] ∧ invalidIn mrbRlcConfigurationIeTable x.ies = [] ∧ misassignedIn mrbRlcConfigurationIeTable x.criticality = []
  respected := mrbRlcConfigurationIeExample
  broken := { mrbRlcConfigurationIeExample with ies := mrbRlcConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mrbRlcConfigurationIeComposition.watch : Watch mrbRlcConfigurationIeComposition where read := elements "MRB RLC Configuration" mrbRlcConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mrbRlcConfigurationIeSaysWhatIsSo : Rule (ElementSent "MRB RLC Configuration") where
  sources := [⟨"38.473", "9.3.1.275"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said mrbRlcConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mrbRlcConfigurationIeMeanings, s.2 = s.1
  respected := mrbRlcConfigurationIeExample
  broken := { mrbRlcConfigurationIeExample with facts := [{ what := "the gNB-DU tells how the RLC of the MRB is configured", yes := false, ie := ["MRB RLC Configuration"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mrbRlcConfigurationIeSaysWhatIsSo.watch : Watch mrbRlcConfigurationIeSaysWhatIsSo where read := elements "MRB RLC Configuration" mrbRlcConfigurationIePlaces

/-! ## 9.3.1.287 Broadcast Area Scope -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev broadcastAreaScopeIeComposition : Rule (ElementSent "Broadcast Area Scope") where
  sources := [⟨"38.473", "9.3.1.287"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn broadcastAreaScopeIeTable x.ies = [] ∧ outsideIn broadcastAreaScopeIeTable x.ies = [] ∧ invalidIn broadcastAreaScopeIeTable x.ies = [] ∧ misassignedIn broadcastAreaScopeIeTable x.criticality = []
  respected := broadcastAreaScopeIeExample
  broken := { broadcastAreaScopeIeExample with ies := broadcastAreaScopeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastAreaScopeIeComposition.watch : Watch broadcastAreaScopeIeComposition where read := elements "Broadcast Area Scope" broadcastAreaScopeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev broadcastAreaScopeIeSaysWhatIsSo : Rule (ElementSent "Broadcast Area Scope") where
  sources := [⟨"38.473", "9.3.1.287"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastAreaScopeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastAreaScopeIeMeanings, s.2 = s.1
  respected := broadcastAreaScopeIeExample
  broken := { broadcastAreaScopeIeExample with facts := [{ what := "the broadcast session is delivered in this area", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastAreaScopeIeSaysWhatIsSo.watch : Watch broadcastAreaScopeIeSaysWhatIsSo where read := elements "Broadcast Area Scope" broadcastAreaScopeIePlaces

/-! ## 9.3.1.290 Supported UE Type List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev supportedUeTypeListIeComposition : Rule (ElementSent "Supported UE Type List") where
  sources := [⟨"38.473", "9.3.1.290"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn supportedUeTypeListIeTable x.ies = [] ∧ outsideIn supportedUeTypeListIeTable x.ies = [] ∧ invalidIn supportedUeTypeListIeTable x.ies = [] ∧ misassignedIn supportedUeTypeListIeTable x.criticality = []
  respected := supportedUeTypeListIeExample
  broken := { supportedUeTypeListIeExample with ies := supportedUeTypeListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedUeTypeListIeComposition.watch : Watch supportedUeTypeListIeComposition where read := elements "Supported UE Type List" supportedUeTypeListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev supportedUeTypeListIeSaysWhatIsSo : Rule (ElementSent "Supported UE Type List") where
  sources := [⟨"38.473", "9.3.1.290"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said supportedUeTypeListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said supportedUeTypeListIeMeanings, s.2 = s.1
  respected := supportedUeTypeListIeExample
  broken := { supportedUeTypeListIeExample with facts := [{ what := "these types of UE are supported for the MBS session", yes := false, ie := ["Supported UE Type List Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedUeTypeListIeSaysWhatIsSo.watch : Watch supportedUeTypeListIeSaysWhatIsSo where read := elements "Supported UE Type List" supportedUeTypeListIePlaces

/-! ## 9.3.1.309 Associated Session ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev associatedSessionIdIeComposition : Rule (ElementSent "Associated Session ID") where
  sources := [⟨"38.473", "9.3.1.309"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn associatedSessionIdIeTable x.ies = [] ∧ outsideIn associatedSessionIdIeTable x.ies = [] ∧ invalidIn associatedSessionIdIeTable x.ies = [] ∧ misassignedIn associatedSessionIdIeTable x.criticality = []
  respected := associatedSessionIdIeExample
  broken := { associatedSessionIdIeExample with ies := associatedSessionIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatedSessionIdIeComposition.watch : Watch associatedSessionIdIeComposition where read := elements "Associated Session ID" associatedSessionIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev associatedSessionIdIeSaysWhatIsSo : Rule (ElementSent "Associated Session ID") where
  sources := [⟨"38.473", "9.3.1.309"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said associatedSessionIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said associatedSessionIdIeMeanings, s.2 = s.1
  respected := associatedSessionIdIeExample
  broken := { associatedSessionIdIeExample with facts := [{ what := "the MBS Session IDs with it provide the same user data", yes := false, ie := ["Associated Session ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatedSessionIdIeSaysWhatIsSo.watch : Watch associatedSessionIdIeSaysWhatIsSo where read := elements "Associated Session ID" associatedSessionIdIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev associatedSessionIdIeUse : Rule (ElementHandled "Associated Session ID") where
  sources := [⟨"38.473", "9.3.1.309"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due associatedSessionIdIeDuties ≠ []
  demands x := ∀ yes ∈ x.due associatedSessionIdIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := associatedSessionIdIeExample.ies, deed := { what := "interprets the content of the IE", yes := false, ie := ["Associated Session ID"] } }
  broken := { receiver := "gNB-DU", ies := associatedSessionIdIeExample.ies, deed := { what := "interprets the content of the IE", ie := ["Associated Session ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatedSessionIdIeUse.watch : Watch associatedSessionIdIeUse where read := elementsHandled "Associated Session ID" associatedSessionIdIePlaces

/-! ## 9.3.2.7 BC Bearer Context F1-U TNL Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bcBearerContextF1UTnlInfoIeComposition : Rule (ElementSent "BC Bearer Context F1-U TNL Info") where
  sources := [⟨"38.473", "9.3.2.7"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn bcBearerContextF1UTnlInfoIeTable x.ies = [] ∧ outsideIn bcBearerContextF1UTnlInfoIeTable x.ies = [] ∧ invalidIn bcBearerContextF1UTnlInfoIeTable x.ies = [] ∧ misassignedIn bcBearerContextF1UTnlInfoIeTable x.criticality = []
  respected := bcBearerContextF1UTnlInfoIeExample
  broken := { bcBearerContextF1UTnlInfoIeExample with ies := bcBearerContextF1UTnlInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bcBearerContextF1UTnlInfoIeComposition.watch : Watch bcBearerContextF1UTnlInfoIeComposition where read := elements "BC Bearer Context F1-U TNL Info" bcBearerContextF1UTnlInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bcBearerContextF1UTnlInfoIeSaysWhatIsSo : Rule (ElementSent "BC Bearer Context F1-U TNL Info") where
  sources := [⟨"38.473", "9.3.2.7"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said bcBearerContextF1UTnlInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bcBearerContextF1UTnlInfoIeMeanings, s.2 = s.1
  respected := bcBearerContextF1UTnlInfoIeExample
  broken := { bcBearerContextF1UTnlInfoIeExample with facts := [{ what := "it is about the F1-U TNL of an MBS session, for each Area Session ID if the session depends on the location", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bcBearerContextF1UTnlInfoIeSaysWhatIsSo.watch : Watch bcBearerContextF1UTnlInfoIeSaysWhatIsSo where read := elements "BC Bearer Context F1-U TNL Info" bcBearerContextF1UTnlInfoIePlaces

/-! ## 9.3.2.8 MBS Multicast F1-U Context Descriptor -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsMulticastF1UContextDescriptorIeComposition : Rule (ElementSent "MBS Multicast F1-U Context Descriptor") where
  sources := [⟨"38.473", "9.3.2.8"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn mbsMulticastF1UContextDescriptorIeTable x.ies = [] ∧ outsideIn mbsMulticastF1UContextDescriptorIeTable x.ies = [] ∧ invalidIn mbsMulticastF1UContextDescriptorIeTable x.ies = [] ∧ misassignedIn mbsMulticastF1UContextDescriptorIeTable x.criticality = []
  respected := mbsMulticastF1UContextDescriptorIeExample
  broken := { mbsMulticastF1UContextDescriptorIeExample with ies := mbsMulticastF1UContextDescriptorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastF1UContextDescriptorIeComposition.watch : Watch mbsMulticastF1UContextDescriptorIeComposition where read := elements "MBS Multicast F1-U Context Descriptor" mbsMulticastF1UContextDescriptorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsMulticastF1UContextDescriptorIeSaysWhatIsSo : Rule (ElementSent "MBS Multicast F1-U Context Descriptor") where
  sources := [⟨"38.473", "9.3.2.8"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said mbsMulticastF1UContextDescriptorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsMulticastF1UContextDescriptorIeMeanings, s.2 = s.1
  respected := mbsMulticastF1UContextDescriptorIeExample
  broken := { mbsMulticastF1UContextDescriptorIeExample with facts := [{ what := "it refers to a Multicast F1-U Context and tells what this context is used for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMulticastF1UContextDescriptorIeSaysWhatIsSo.watch : Watch mbsMulticastF1UContextDescriptorIeSaysWhatIsSo where read := elements "MBS Multicast F1-U Context Descriptor" mbsMulticastF1UContextDescriptorIePlaces

/-! ## 9.3.2.10 MBS PTP Retransmission Tunnel Required -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mbsPtpRetransmissionTunnelRequiredIeComposition : Rule (ElementSent "MBS PTP Retransmission Tunnel Required") where
  sources := [⟨"38.473", "9.3.2.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mbsPtpRetransmissionTunnelRequiredIeTable x.ies = [] ∧ outsideIn mbsPtpRetransmissionTunnelRequiredIeTable x.ies = [] ∧ invalidIn mbsPtpRetransmissionTunnelRequiredIeTable x.ies = [] ∧ misassignedIn mbsPtpRetransmissionTunnelRequiredIeTable x.criticality = []
  respected := mbsPtpRetransmissionTunnelRequiredIeExample
  broken := { mbsPtpRetransmissionTunnelRequiredIeExample with ies := mbsPtpRetransmissionTunnelRequiredIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsPtpRetransmissionTunnelRequiredIeComposition.watch : Watch mbsPtpRetransmissionTunnelRequiredIeComposition where read := elements "MBS PTP Retransmission Tunnel Required" mbsPtpRetransmissionTunnelRequiredIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mbsPtpRetransmissionTunnelRequiredIeSaysWhatIsSo : Rule (ElementSent "MBS PTP Retransmission Tunnel Required") where
  sources := [⟨"38.473", "9.3.2.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mbsPtpRetransmissionTunnelRequiredIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mbsPtpRetransmissionTunnelRequiredIeMeanings, s.2 = s.1
  respected := mbsPtpRetransmissionTunnelRequiredIeExample
  broken := { mbsPtpRetransmissionTunnelRequiredIeExample with facts := [{ what := "a PTP retransmission F1-U tunnel is asked for, to send user data of a multicast MBS session again", yes := false, ie := ["MBS PTP Retransmission Tunnel Required"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsPtpRetransmissionTunnelRequiredIeSaysWhatIsSo.watch : Watch mbsPtpRetransmissionTunnelRequiredIeSaysWhatIsSo where read := elements "MBS PTP Retransmission Tunnel Required" mbsPtpRetransmissionTunnelRequiredIePlaces

/-! ## 9.3.2.11 Multicast F1-U Context Reference F1 -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multicastF1UContextReferenceF1IeComposition : Rule (ElementSent "Multicast F1-U Context Reference F1") where
  sources := [⟨"38.473", "9.3.2.11"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn multicastF1UContextReferenceF1IeTable x.ies = [] ∧ outsideIn multicastF1UContextReferenceF1IeTable x.ies = [] ∧ invalidIn multicastF1UContextReferenceF1IeTable x.ies = [] ∧ misassignedIn multicastF1UContextReferenceF1IeTable x.criticality = []
  respected := multicastF1UContextReferenceF1IeExample
  broken := { multicastF1UContextReferenceF1IeExample with ies := multicastF1UContextReferenceF1IeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastF1UContextReferenceF1IeComposition.watch : Watch multicastF1UContextReferenceF1IeComposition where read := elements "Multicast F1-U Context Reference F1" multicastF1UContextReferenceF1IePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multicastF1UContextReferenceF1IeSaysWhatIsSo : Rule (ElementSent "Multicast F1-U Context Reference F1") where
  sources := [⟨"38.473", "9.3.2.11"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said multicastF1UContextReferenceF1IeMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastF1UContextReferenceF1IeMeanings, s.2 = s.1
  respected := multicastF1UContextReferenceF1IeExample
  broken := { multicastF1UContextReferenceF1IeExample with facts := [{ what := "it refers to a Multicast F1-U Context that goes with an MBS session context in a gNB-DU", yes := false, ie := ["Multicast F1-U Bearer Context Reference"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastF1UContextReferenceF1IeSaysWhatIsSo.watch : Watch multicastF1UContextReferenceF1IeSaysWhatIsSo where read := elements "Multicast F1-U Context Reference F1" multicastF1UContextReferenceF1IePlaces

/-! ## 9.3.2.12 MRB Progress Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mrbProgressInformationIeComposition : Rule (ElementSent "MRB Progress Information") where
  sources := [⟨"38.473", "9.3.2.12"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn mrbProgressInformationIeTable x.ies = [] ∧ outsideIn mrbProgressInformationIeTable x.ies = [] ∧ invalidIn mrbProgressInformationIeTable x.ies = [] ∧ misassignedIn mrbProgressInformationIeTable x.criticality = []
  respected := mrbProgressInformationIeExample
  broken := { mrbProgressInformationIeExample with ies := mrbProgressInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mrbProgressInformationIeComposition.watch : Watch mrbProgressInformationIeComposition where read := elements "MRB Progress Information" mrbProgressInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mrbProgressInformationIeSaysWhatIsSo : Rule (ElementSent "MRB Progress Information") where
  sources := [⟨"38.473", "9.3.2.12"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said mrbProgressInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mrbProgressInformationIeMeanings, s.2 = s.1
  respected := mrbProgressInformationIeExample
  broken := { mrbProgressInformationIeExample with facts := [{ what := "this is the progress of the MRB", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mrbProgressInformationIeSaysWhatIsSo.watch : Watch mrbProgressInformationIeSaysWhatIsSo where read := elements "MRB Progress Information" mrbProgressInformationIePlaces

/-! ## 9.3.2.13 Multicast F1-U Context Reference CU -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multicastF1UContextReferenceCuIeComposition : Rule (ElementSent "Multicast F1-U Context Reference CU") where
  sources := [⟨"38.473", "9.3.2.13"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn multicastF1UContextReferenceCuIeTable x.ies = [] ∧ outsideIn multicastF1UContextReferenceCuIeTable x.ies = [] ∧ invalidIn multicastF1UContextReferenceCuIeTable x.ies = [] ∧ misassignedIn multicastF1UContextReferenceCuIeTable x.criticality = []
  respected := multicastF1UContextReferenceCuIeExample
  broken := { multicastF1UContextReferenceCuIeExample with ies := multicastF1UContextReferenceCuIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastF1UContextReferenceCuIeComposition.watch : Watch multicastF1UContextReferenceCuIeComposition where read := elements "Multicast F1-U Context Reference CU" multicastF1UContextReferenceCuIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multicastF1UContextReferenceCuIeSaysWhatIsSo : Rule (ElementSent "Multicast F1-U Context Reference CU") where
  sources := [⟨"38.473", "9.3.2.13"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said multicastF1UContextReferenceCuIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastF1UContextReferenceCuIeMeanings, s.2 = s.1
  respected := multicastF1UContextReferenceCuIeExample
  broken := { multicastF1UContextReferenceCuIeExample with facts := [{ what := "it refers to a Multicast F1-U Context that goes with the MBS session resources allocated in the gNB-CU", yes := false, ie := ["Multicast F1-U Bearer Context Reference CU"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastF1UContextReferenceCuIeSaysWhatIsSo.watch : Watch multicastF1UContextReferenceCuIeSaysWhatIsSo where read := elements "Multicast F1-U Context Reference CU" multicastF1UContextReferenceCuIePlaces

end FiveG.F1ap
