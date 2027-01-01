import FiveG.F1ap.RadioTables

/-! F1AP, RRC information and the radio configuration of a UE: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.6 RRC-Container -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rrcContainerIeComposition : Rule (ElementSent "RRC-Container") where
  sources := [⟨"38.473", "9.3.1.6"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn rrcContainerIeTable x.ies = [] ∧ outsideIn rrcContainerIeTable x.ies = [] ∧ invalidIn rrcContainerIeTable x.ies = [] ∧ misassignedIn rrcContainerIeTable x.criticality = []
  respected := rrcContainerIeExample
  broken := { rrcContainerIeExample with ies := rrcContainerIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcContainerIeComposition.watch : Watch rrcContainerIeComposition where read := elements "RRC-Container" rrcContainerIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rrcContainerIeSaysWhatIsSo : Rule (ElementSent "RRC-Container") where
  sources := [⟨"38.473", "9.3.1.6"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said rrcContainerIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rrcContainerIeMeanings, s.2 = s.1
  respected := rrcContainerIeExample
  broken := { rrcContainerIeExample with facts := [{ what := "it holds a message between the gNB-CU and the UE", yes := false, ie := ["RRC-Container"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcContainerIeSaysWhatIsSo.watch : Watch rrcContainerIeSaysWhatIsSo where read := elements "RRC-Container" rrcContainerIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev rrcContainerIeUse : Rule (ElementHandled "RRC-Container") where
  sources := [⟨"38.473", "9.3.1.6"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due rrcContainerIeDuties ≠ []
  demands x := ∀ yes ∈ x.due rrcContainerIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := rrcContainerIeExample.ies, deed := { what := "interprets what the container holds while it transfers it, as a gNB-DU", yes := false, ie := ["RRC-Container"] } }
  broken := { receiver := "gNB-DU", ies := rrcContainerIeExample.ies, deed := { what := "interprets what the container holds while it transfers it, as a gNB-DU", ie := ["RRC-Container"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcContainerIeUse.watch : Watch rrcContainerIeUse where read := elementsHandled "RRC-Container" rrcContainerIePlaces

/-! ## 9.3.1.11 Transmission Action Indicator -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev transmissionActionIndicatorIeComposition : Rule (ElementSent "Transmission Action Indicator") where
  sources := [⟨"38.473", "9.3.1.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn transmissionActionIndicatorIeTable x.ies = [] ∧ outsideIn transmissionActionIndicatorIeTable x.ies = [] ∧ invalidIn transmissionActionIndicatorIeTable x.ies = [] ∧ misassignedIn transmissionActionIndicatorIeTable x.criticality = []
  respected := transmissionActionIndicatorIeExample
  broken := { transmissionActionIndicatorIeExample with ies := transmissionActionIndicatorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionActionIndicatorIeComposition.watch : Watch transmissionActionIndicatorIeComposition where read := elements "Transmission Action Indicator" transmissionActionIndicatorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev transmissionActionIndicatorIeSaysWhatIsSo : Rule (ElementSent "Transmission Action Indicator") where
  sources := [⟨"38.473", "9.3.1.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said transmissionActionIndicatorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said transmissionActionIndicatorIeMeanings, s.2 = s.1
  respected := transmissionActionIndicatorIeExample
  broken := { transmissionActionIndicatorIeExample with facts := [{ what := "the gNB-DU is to do this with the sending of data to the UE", yes := false, ie := ["Transmission Action Indicator"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionActionIndicatorIeSaysWhatIsSo.watch : Watch transmissionActionIndicatorIeSaysWhatIsSo where read := elements "Transmission Action Indicator" transmissionActionIndicatorIePlaces

/-! ## 9.3.1.18 gNB-DU System Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbDuSystemInformationIeComposition : Rule (ElementSent "gNB-DU System Information") where
  sources := [⟨"38.473", "9.3.1.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn gnbDuSystemInformationIeTable x.ies = [] ∧ outsideIn gnbDuSystemInformationIeTable x.ies = [] ∧ invalidIn gnbDuSystemInformationIeTable x.ies = [] ∧ misassignedIn gnbDuSystemInformationIeTable x.criticality = []
  respected := gnbDuSystemInformationIeExample
  broken := { gnbDuSystemInformationIeExample with ies := gnbDuSystemInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuSystemInformationIeComposition.watch : Watch gnbDuSystemInformationIeComposition where read := elements "gNB-DU System Information" gnbDuSystemInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev gnbDuSystemInformationIeContentAsSaid : Rule (ElementSent "gNB-DU System Information") where
  sources := [⟨"38.473", "9.3.1.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ gnbDuSystemInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled gnbDuSystemInformationIeContents = []
  respected := gnbDuSystemInformationIeExample
  broken := { gnbDuSystemInformationIeExample with ies := [group "MIB message" [group "something else" []], raw "SIB1 message" [1]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuSystemInformationIeContentAsSaid.watch : Watch gnbDuSystemInformationIeContentAsSaid where read := elements "gNB-DU System Information" gnbDuSystemInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbDuSystemInformationIeSaysWhatIsSo : Rule (ElementSent "gNB-DU System Information") where
  sources := [⟨"38.473", "9.3.1.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbDuSystemInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuSystemInformationIeMeanings, s.2 = s.1
  respected := gnbDuSystemInformationIeExample
  broken := { gnbDuSystemInformationIeExample with facts := [{ what := "this system information was generated by the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuSystemInformationIeSaysWhatIsSo.watch : Watch gnbDuSystemInformationIeSaysWhatIsSo where read := elements "gNB-DU System Information" gnbDuSystemInformationIePlaces

/-! ## 9.3.1.24 DRX Cycle -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev drxCycleIeComposition : Rule (ElementSent "DRX Cycle") where
  sources := [⟨"38.473", "9.3.1.24"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn drxCycleIeTable x.ies = [] ∧ outsideIn drxCycleIeTable x.ies = [] ∧ invalidIn drxCycleIeTable x.ies = [] ∧ misassignedIn drxCycleIeTable x.criticality = []
  respected := drxCycleIeExample
  broken := { drxCycleIeExample with ies := drxCycleIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxCycleIeComposition.watch : Watch drxCycleIeComposition where read := elements "DRX Cycle" drxCycleIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev drxCycleIeSaysWhatIsSo : Rule (ElementSent "DRX Cycle") where
  sources := [⟨"38.473", "9.3.1.24"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said drxCycleIeMeanings ≠ []
  demands x := ∀ s ∈ x.said drxCycleIeMeanings, s.2 = s.1
  respected := drxCycleIeExample
  broken := { drxCycleIeExample with facts := [{ what := "this is the DRX cycle that is wished for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxCycleIeSaysWhatIsSo.watch : Watch drxCycleIeSaysWhatIsSo where read := elements "DRX Cycle" drxCycleIePlaces

/-! ## 9.3.1.25 CU to DU RRC Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cuToDuRrcInformationIeComposition : Rule (ElementSent "CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn cuToDuRrcInformationIeTable x.ies = [] ∧ outsideIn cuToDuRrcInformationIeTable x.ies = [] ∧ invalidIn cuToDuRrcInformationIeTable x.ies = [] ∧ misassignedIn cuToDuRrcInformationIeTable x.criticality = []
  respected := cuToDuRrcInformationIeExample
  broken := { cuToDuRrcInformationIeExample with ies := cuToDuRrcInformationIeExample.ies ++ cuToDuRrcInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuToDuRrcInformationIeComposition.watch : Watch cuToDuRrcInformationIeComposition where read := elements "CU to DU RRC Information" cuToDuRrcInformationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev cuToDuRrcInformationIeIesInTheirCase : Rule (ElementSent "CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ cuToDuRrcInformationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld cuToDuRrcInformationIeConditions = [] ∧ x.uncalled cuToDuRrcInformationIeConditions = []
  respected := cuToDuRrcInformationIeExample
  broken := { cuToDuRrcInformationIeExample with ies := [raw "UE-CapabilityRAT-ContainerList" [1]], facts := [{ what := "this is in the NG-RAN", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuToDuRrcInformationIeIesInTheirCase.watch : Watch cuToDuRrcInformationIeIesInTheirCase where read := elements "CU to DU RRC Information" cuToDuRrcInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev cuToDuRrcInformationIeContentAsSaid : Rule (ElementSent "CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ cuToDuRrcInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled cuToDuRrcInformationIeContents = []
  respected := cuToDuRrcInformationIeExample
  broken := { cuToDuRrcInformationIeExample with ies := [group "UE-CapabilityRAT-ContainerList" [group "something else" []]], facts := [{ what := "this is in the NG-RAN" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuToDuRrcInformationIeContentAsSaid.watch : Watch cuToDuRrcInformationIeContentAsSaid where read := elements "CU to DU RRC Information" cuToDuRrcInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cuToDuRrcInformationIeSaysWhatIsSo : Rule (ElementSent "CU to DU RRC Information") where
  sources := [⟨"38.473", "9.3.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuToDuRrcInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cuToDuRrcInformationIeMeanings, s.2 = s.1
  respected := cuToDuRrcInformationIeExample
  broken := { cuToDuRrcInformationIeExample with facts := [{ what := "this is RRC information that the gNB-CU sends to the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuToDuRrcInformationIeSaysWhatIsSo.watch : Watch cuToDuRrcInformationIeSaysWhatIsSo where read := elements "CU to DU RRC Information" cuToDuRrcInformationIePlaces

/-! ## 9.3.1.26 DU to CU RRC Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev duToCuRrcInformationIeComposition : Rule (ElementSent "DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn duToCuRrcInformationIeTable x.ies = [] ∧ outsideIn duToCuRrcInformationIeTable x.ies = [] ∧ invalidIn duToCuRrcInformationIeTable x.ies = [] ∧ misassignedIn duToCuRrcInformationIeTable x.criticality = []
  respected := duToCuRrcInformationIeExample
  broken := { duToCuRrcInformationIeExample with ies := duToCuRrcInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duToCuRrcInformationIeComposition.watch : Watch duToCuRrcInformationIeComposition where read := elements "DU to CU RRC Information" duToCuRrcInformationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev duToCuRrcInformationIeIesInTheirCase : Rule (ElementSent "DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ duToCuRrcInformationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld duToCuRrcInformationIeConditions = [] ∧ x.uncalled duToCuRrcInformationIeConditions = []
  respected := duToCuRrcInformationIeExample
  broken := { duToCuRrcInformationIeExample with ies := [raw "CellGroupConfig" [1], num "DRX Long Cycle Start Offset" 1], facts := [{ what := "this is NR-DC" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duToCuRrcInformationIeIesInTheirCase.watch : Watch duToCuRrcInformationIeIesInTheirCase where read := elements "DU to CU RRC Information" duToCuRrcInformationIePlaces

/-- The IE that the clause recommends in this case is there. -/
abbrev duToCuRrcInformationIeIesAdvised : Rule (ElementSent "DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.26"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ duToCuRrcInformationIeRecommended, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := x.withheld duToCuRrcInformationIeRecommended = []
  respected := duToCuRrcInformationIeExample
  broken := { duToCuRrcInformationIeExample with ies := [raw "CellGroupConfig" [1], raw "Selected BandCombinationIndex" [1], raw "Selected FeatureSetEntryIndex" [1]], facts := [{ what := "this is EN-DC, NGEN-DC or NR-DC" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duToCuRrcInformationIeIesAdvised.watch : Watch duToCuRrcInformationIeIesAdvised where read := elements "DU to CU RRC Information" duToCuRrcInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev duToCuRrcInformationIeContentAsSaid : Rule (ElementSent "DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ duToCuRrcInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled duToCuRrcInformationIeContents = []
  respected := duToCuRrcInformationIeExample
  broken := { duToCuRrcInformationIeExample with ies := [raw "CellGroupConfig" [1], group "MeasGapConfig" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duToCuRrcInformationIeContentAsSaid.watch : Watch duToCuRrcInformationIeContentAsSaid where read := elements "DU to CU RRC Information" duToCuRrcInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev duToCuRrcInformationIeSaysWhatIsSo : Rule (ElementSent "DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duToCuRrcInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said duToCuRrcInformationIeMeanings, s.2 = s.1
  respected := duToCuRrcInformationIeExample
  broken := { duToCuRrcInformationIeExample with facts := [{ what := "this is RRC information that the gNB-DU sends to the gNB-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duToCuRrcInformationIeSaysWhatIsSo.watch : Watch duToCuRrcInformationIeSaysWhatIsSo where read := elements "DU to CU RRC Information" duToCuRrcInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev duToCuRrcInformationIeUse : Rule (ElementHandled "DU to CU RRC Information") where
  sources := [⟨"38.473", "9.3.1.26"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due duToCuRrcInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due duToCuRrcInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := duToCuRrcInformationIeExample.ies, deed := { what := "uses the IE though this is NR-DC", yes := false, ie := ["DRX Long Cycle Start Offset"] } }
  broken := { receiver := "gNB-CU", ies := duToCuRrcInformationIeExample.ies, deed := { what := "uses the IE though this is NR-DC", ie := ["DRX Long Cycle Start Offset"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duToCuRrcInformationIeUse.watch : Watch duToCuRrcInformationIeUse where read := elementsHandled "DU to CU RRC Information" duToCuRrcInformationIePlaces

/-! ## 9.3.1.27 RLC Mode -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rlcModeIeComposition : Rule (ElementSent "RLC Mode") where
  sources := [⟨"38.473", "9.3.1.27"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn rlcModeIeTable x.ies = [] ∧ outsideIn rlcModeIeTable x.ies = [] ∧ invalidIn rlcModeIeTable x.ies = [] ∧ misassignedIn rlcModeIeTable x.criticality = []
  respected := rlcModeIeExample
  broken := { rlcModeIeExample with ies := rlcModeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcModeIeComposition.watch : Watch rlcModeIeComposition where read := elements "RLC Mode" rlcModeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rlcModeIeSaysWhatIsSo : Rule (ElementSent "RLC Mode") where
  sources := [⟨"38.473", "9.3.1.27"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said rlcModeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rlcModeIeMeanings, s.2 = s.1
  respected := rlcModeIeExample
  broken := { rlcModeIeExample with facts := [{ what := "this is the RLC mode of a DRB, of a BH RLC channel, of a Uu Relay RLC channel or of a PC5 Relay RLC channel", yes := false, ie := ["RLC Mode"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcModeIeSaysWhatIsSo.watch : Watch rlcModeIeSaysWhatIsSo where read := elements "RLC Mode" rlcModeIePlaces

/-! ## 9.3.1.30 RRC Reconfiguration Complete Indicator -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rrcReconfigurationCompleteIndicatorIeComposition : Rule (ElementSent "RRC Reconfiguration Complete Indicator") where
  sources := [⟨"38.473", "9.3.1.30"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn rrcReconfigurationCompleteIndicatorIeTable x.ies = [] ∧ outsideIn rrcReconfigurationCompleteIndicatorIeTable x.ies = [] ∧ invalidIn rrcReconfigurationCompleteIndicatorIeTable x.ies = [] ∧ misassignedIn rrcReconfigurationCompleteIndicatorIeTable x.criticality = []
  respected := rrcReconfigurationCompleteIndicatorIeExample
  broken := { rrcReconfigurationCompleteIndicatorIeExample with ies := rrcReconfigurationCompleteIndicatorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcReconfigurationCompleteIndicatorIeComposition.watch : Watch rrcReconfigurationCompleteIndicatorIeComposition where read := elements "RRC Reconfiguration Complete Indicator" rrcReconfigurationCompleteIndicatorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rrcReconfigurationCompleteIndicatorIeSaysWhatIsSo : Rule (ElementSent "RRC Reconfiguration Complete Indicator") where
  sources := [⟨"38.473", "9.3.1.30"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said rrcReconfigurationCompleteIndicatorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rrcReconfigurationCompleteIndicatorIeMeanings, s.2 = s.1
  respected := rrcReconfigurationCompleteIndicatorIeExample
  broken := { rrcReconfigurationCompleteIndicatorIeExample with facts := [{ what := "this is how the reconfiguration of the UE ended", yes := false, ie := ["RRC Reconfiguration Complete Indicator"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcReconfigurationCompleteIndicatorIeSaysWhatIsSo.watch : Watch rrcReconfigurationCompleteIndicatorIeSaysWhatIsSo where read := elements "RRC Reconfiguration Complete Indicator" rrcReconfigurationCompleteIndicatorIePlaces

/-! ## 9.3.1.31 UL Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulConfigurationIeComposition : Rule (ElementSent "UL Configuration") where
  sources := [⟨"38.473", "9.3.1.31"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ulConfigurationIeTable x.ies = [] ∧ outsideIn ulConfigurationIeTable x.ies = [] ∧ invalidIn ulConfigurationIeTable x.ies = [] ∧ misassignedIn ulConfigurationIeTable x.criticality = []
  respected := ulConfigurationIeExample
  broken := { ulConfigurationIeExample with ies := ulConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulConfigurationIeComposition.watch : Watch ulConfigurationIeComposition where read := elements "UL Configuration" ulConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulConfigurationIeSaysWhatIsSo : Rule (ElementSent "UL Configuration") where
  sources := [⟨"38.473", "9.3.1.31"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ulConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulConfigurationIeMeanings, s.2 = s.1
  respected := ulConfigurationIeExample
  broken := { ulConfigurationIeExample with facts := [{ what := "this is how the UL scheduling is configured at the gNB-DU", yes := false, ie := ["UL UE Configuration"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulConfigurationIeSaysWhatIsSo.watch : Watch ulConfigurationIeSaysWhatIsSo where read := elements "UL Configuration" ulConfigurationIePlaces

/-! ## 9.3.1.36 Duplication Activation -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev duplicationActivationIeComposition : Rule (ElementSent "Duplication Activation") where
  sources := [⟨"38.473", "9.3.1.36"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn duplicationActivationIeTable x.ies = [] ∧ outsideIn duplicationActivationIeTable x.ies = [] ∧ invalidIn duplicationActivationIeTable x.ies = [] ∧ misassignedIn duplicationActivationIeTable x.criticality = []
  respected := duplicationActivationIeExample
  broken := { duplicationActivationIeExample with ies := duplicationActivationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationActivationIeComposition.watch : Watch duplicationActivationIeComposition where read := elements "Duplication Activation" duplicationActivationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev duplicationActivationIeSaysWhatIsSo : Rule (ElementSent "Duplication Activation") where
  sources := [⟨"38.473", "9.3.1.36"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said duplicationActivationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said duplicationActivationIeMeanings, s.2 = s.1
  respected := duplicationActivationIeExample
  broken := { duplicationActivationIeExample with facts := [{ what := "UL PDCP duplication is activated", yes := false, ie := ["Duplication Activation"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationActivationIeSaysWhatIsSo.watch : Watch duplicationActivationIeSaysWhatIsSo where read := elements "Duplication Activation" duplicationActivationIePlaces

/-! ## 9.3.1.42 gNB-CU System Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbCuSystemInformationIeComposition : Rule (ElementSent "gNB-CU System Information") where
  sources := [⟨"38.473", "9.3.1.42"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn gnbCuSystemInformationIeTable x.ies = [] ∧ outsideIn gnbCuSystemInformationIeTable x.ies = [] ∧ invalidIn gnbCuSystemInformationIeTable x.ies = [] ∧ misassignedIn gnbCuSystemInformationIeTable x.criticality = []
  respected := gnbCuSystemInformationIeExample
  broken := { gnbCuSystemInformationIeExample with ies := gnbCuSystemInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuSystemInformationIeComposition.watch : Watch gnbCuSystemInformationIeComposition where read := elements "gNB-CU System Information" gnbCuSystemInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev gnbCuSystemInformationIeContentAsSaid : Rule (ElementSent "gNB-CU System Information") where
  sources := [⟨"38.473", "9.3.1.42"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gnbCuSystemInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled gnbCuSystemInformationIeContents = []
  respected := gnbCuSystemInformationIeExample
  broken := { gnbCuSystemInformationIeExample with ies := [list "SIB type to Be Updated List" [[num "SIB type" 6, raw "SIB message" [1], num "Value Tag" 1]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuSystemInformationIeContentAsSaid.watch : Watch gnbCuSystemInformationIeContentAsSaid where read := elements "gNB-CU System Information" gnbCuSystemInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbCuSystemInformationIeSaysWhatIsSo : Rule (ElementSent "gNB-CU System Information") where
  sources := [⟨"38.473", "9.3.1.42"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbCuSystemInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbCuSystemInformationIeMeanings, s.2 = s.1
  respected := gnbCuSystemInformationIeExample
  broken := { gnbCuSystemInformationIeExample with facts := [{ what := "the gNB-CU encoded this system information", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuSystemInformationIeSaysWhatIsSo.watch : Watch gnbCuSystemInformationIeSaysWhatIsSo where read := elements "gNB-CU System Information" gnbCuSystemInformationIePlaces

/-! ## 9.3.1.66 RLC Failure Indication -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rlcFailureIndicationIeComposition : Rule (ElementSent "RLC Failure Indication") where
  sources := [⟨"38.473", "9.3.1.66"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn rlcFailureIndicationIeTable x.ies = [] ∧ outsideIn rlcFailureIndicationIeTable x.ies = [] ∧ invalidIn rlcFailureIndicationIeTable x.ies = [] ∧ misassignedIn rlcFailureIndicationIeTable x.criticality = []
  respected := rlcFailureIndicationIeExample
  broken := { rlcFailureIndicationIeExample with ies := rlcFailureIndicationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcFailureIndicationIeComposition.watch : Watch rlcFailureIndicationIeComposition where read := elements "RLC Failure Indication" rlcFailureIndicationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rlcFailureIndicationIeSaysWhatIsSo : Rule (ElementSent "RLC Failure Indication") where
  sources := [⟨"38.473", "9.3.1.66"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said rlcFailureIndicationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rlcFailureIndicationIeMeanings, s.2 = s.1
  respected := rlcFailureIndicationIeExample
  broken := { rlcFailureIndicationIeExample with facts := [{ what := "this is the LCID of the RLC entity that needs to be re-established", yes := false, ie := ["Associated LCID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcFailureIndicationIeSaysWhatIsSo.watch : Watch rlcFailureIndicationIeSaysWhatIsSo where read := elements "RLC Failure Indication" rlcFailureIndicationIePlaces

/-! ## 9.3.1.67 Uplink TxDirectCurrentList Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uplinkTxdirectcurrentlistInformationIeComposition : Rule (ElementSent "Uplink TxDirectCurrentList Information") where
  sources := [⟨"38.473", "9.3.1.67"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uplinkTxdirectcurrentlistInformationIeTable x.ies = [] ∧ outsideIn uplinkTxdirectcurrentlistInformationIeTable x.ies = [] ∧ invalidIn uplinkTxdirectcurrentlistInformationIeTable x.ies = [] ∧ misassignedIn uplinkTxdirectcurrentlistInformationIeTable x.criticality = []
  respected := uplinkTxdirectcurrentlistInformationIeExample
  broken := { uplinkTxdirectcurrentlistInformationIeExample with ies := uplinkTxdirectcurrentlistInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrentlistInformationIeComposition.watch : Watch uplinkTxdirectcurrentlistInformationIeComposition where read := elements "Uplink TxDirectCurrentList Information" uplinkTxdirectcurrentlistInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev uplinkTxdirectcurrentlistInformationIeContentAsSaid : Rule (ElementSent "Uplink TxDirectCurrentList Information") where
  sources := [⟨"38.473", "9.3.1.67"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ uplinkTxdirectcurrentlistInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled uplinkTxdirectcurrentlistInformationIeContents = []
  respected := uplinkTxdirectcurrentlistInformationIeExample
  broken := { uplinkTxdirectcurrentlistInformationIeExample with ies := [group "Uplink TxDirectCurrentList Information" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrentlistInformationIeContentAsSaid.watch : Watch uplinkTxdirectcurrentlistInformationIeContentAsSaid where read := elements "Uplink TxDirectCurrentList Information" uplinkTxdirectcurrentlistInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uplinkTxdirectcurrentlistInformationIeSaysWhatIsSo : Rule (ElementSent "Uplink TxDirectCurrentList Information") where
  sources := [⟨"38.473", "9.3.1.67"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uplinkTxdirectcurrentlistInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uplinkTxdirectcurrentlistInformationIeMeanings, s.2 = s.1
  respected := uplinkTxdirectcurrentlistInformationIeExample
  broken := { uplinkTxdirectcurrentlistInformationIeExample with facts := [{ what := "the UE configured this Uplink TxDirectCurrentList information", yes := false, ie := ["Uplink TxDirectCurrentList Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrentlistInformationIeSaysWhatIsSo.watch : Watch uplinkTxdirectcurrentlistInformationIeSaysWhatIsSo where read := elements "Uplink TxDirectCurrentList Information" uplinkTxdirectcurrentlistInformationIePlaces

/-! ## 9.3.1.69 RLC Status -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rlcStatusIeComposition : Rule (ElementSent "RLC Status") where
  sources := [⟨"38.473", "9.3.1.69"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn rlcStatusIeTable x.ies = [] ∧ outsideIn rlcStatusIeTable x.ies = [] ∧ invalidIn rlcStatusIeTable x.ies = [] ∧ misassignedIn rlcStatusIeTable x.criticality = []
  respected := rlcStatusIeExample
  broken := { rlcStatusIeExample with ies := rlcStatusIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcStatusIeComposition.watch : Watch rlcStatusIeComposition where read := elements "RLC Status" rlcStatusIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rlcStatusIeSaysWhatIsSo : Rule (ElementSent "RLC Status") where
  sources := [⟨"38.473", "9.3.1.69"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said rlcStatusIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rlcStatusIeMeanings, s.2 = s.1
  respected := rlcStatusIeExample
  broken := { rlcStatusIeExample with facts := [{ what := "it is about a change of the RLC configuration in the container to the UE", yes := false, ie := ["Reestablishment Indication"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcStatusIeSaysWhatIsSo.watch : Watch rlcStatusIeSaysWhatIsSo where read := elements "RLC Status" rlcStatusIePlaces

/-! ## 9.3.1.70 RRC Version -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rrcVersionIeComposition : Rule (ElementSent "RRC Version") where
  sources := [⟨"38.473", "9.3.1.70"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn rrcVersionIeTable x.ies = [] ∧ outsideIn rrcVersionIeTable x.ies = [] ∧ invalidIn rrcVersionIeTable x.ies = [] ∧ misassignedIn rrcVersionIeTable x.criticality = []
  respected := rrcVersionIeExample
  broken := { rrcVersionIeExample with ies := rrcVersionIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcVersionIeComposition.watch : Watch rrcVersionIeComposition where read := elements "RRC Version" rrcVersionIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev rrcVersionIeContentAsSaid : Rule (ElementSent "RRC Version") where
  sources := [⟨"38.473", "9.3.1.70"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ rrcVersionIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled rrcVersionIeContents = []
  respected := rrcVersionIeExample
  broken := { rrcVersionIeExample with ies := [word "Latest RRC Version" "000", raw "Latest RRC Version Enhanced" [1, 1, 1]], facts := [{ what := "the gNB-DU does not support the RRC protocol" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcVersionIeContentAsSaid.watch : Watch rrcVersionIeContentAsSaid where read := elements "RRC Version" rrcVersionIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rrcVersionIeSaysWhatIsSo : Rule (ElementSent "RRC Version") where
  sources := [⟨"38.473", "9.3.1.70"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said rrcVersionIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rrcVersionIeMeanings, s.2 = s.1
  respected := rrcVersionIeExample
  broken := { rrcVersionIeExample with facts := [{ what := "it is about the version of RRC, as TS 38.331 has it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcVersionIeSaysWhatIsSo.watch : Watch rrcVersionIeSaysWhatIsSo where read := elements "RRC Version" rrcVersionIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev rrcVersionIeUse : Rule (ElementHandled "RRC Version") where
  sources := [⟨"38.473", "9.3.1.70"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due rrcVersionIeDuties ≠ []
  demands x := ∀ yes ∈ x.due rrcVersionIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := rrcVersionIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Latest RRC Version"] } }
  broken := { receiver := "gNB-DU", ies := rrcVersionIeExample.ies, deed := { what := "uses the IE", ie := ["Latest RRC Version"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcVersionIeUse.watch : Watch rrcVersionIeUse where read := elementsHandled "RRC Version" rrcVersionIePlaces

/-! ## 9.3.1.71 RRC Delivery Status -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rrcDeliveryStatusIeComposition : Rule (ElementSent "RRC Delivery Status") where
  sources := [⟨"38.473", "9.3.1.71"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn rrcDeliveryStatusIeTable x.ies = [] ∧ outsideIn rrcDeliveryStatusIeTable x.ies = [] ∧ invalidIn rrcDeliveryStatusIeTable x.ies = [] ∧ misassignedIn rrcDeliveryStatusIeTable x.criticality = []
  respected := rrcDeliveryStatusIeExample
  broken := { rrcDeliveryStatusIeExample with ies := rrcDeliveryStatusIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryStatusIeComposition.watch : Watch rrcDeliveryStatusIeComposition where read := elements "RRC Delivery Status" rrcDeliveryStatusIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rrcDeliveryStatusIeSaysWhatIsSo : Rule (ElementSent "RRC Delivery Status") where
  sources := [⟨"38.473", "9.3.1.71"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said rrcDeliveryStatusIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rrcDeliveryStatusIeMeanings, s.2 = s.1
  respected := rrcDeliveryStatusIeExample
  broken := { rrcDeliveryStatusIeExample with facts := [{ what := "it is about the delivery of RRC messages to the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryStatusIeSaysWhatIsSo.watch : Watch rrcDeliveryStatusIeSaysWhatIsSo where read := elements "RRC Delivery Status" rrcDeliveryStatusIePlaces

/-! ## 9.3.1.77 Associated SCell List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/28 in problems.json. -/
abbrev associatedScellListIeComposition : Rule (ElementSent "Associated SCell List") where
  sources := [⟨"38.473", "9.3.1.77"⟩, ⟨"38.473", "9.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn associatedScellListIeTable x.ies = [] ∧ outsideIn associatedScellListIeTable x.ies = [] ∧ invalidIn associatedScellListIeTable x.ies = [] ∧ misassignedIn associatedScellListIeTable x.criticality = []
  respected := associatedScellListIeExample
  broken := { associatedScellListIeExample with ies := associatedScellListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatedScellListIeComposition.watch : Watch associatedScellListIeComposition where read := elements "Associated SCell List" associatedScellListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev associatedScellListIeSaysWhatIsSo : Rule (ElementSent "Associated SCell List") where
  sources := [⟨"38.473", "9.3.1.77"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said associatedScellListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said associatedScellListIeMeanings, s.2 = s.1
  respected := associatedScellListIeExample
  broken := { associatedScellListIeExample with facts := [{ what := "these SCells go with the RLC entity that the RLC Failure Indication names", yes := false, ie := ["Associated SCell Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatedScellListIeSaysWhatIsSo.watch : Watch associatedScellListIeSaysWhatIsSo where read := elements "Associated SCell List" associatedScellListIePlaces

/-! ## 9.3.1.94 Lower Layer Presence Status Change -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lowerLayerPresenceStatusChangeIeComposition : Rule (ElementSent "Lower Layer Presence Status Change") where
  sources := [⟨"38.473", "9.3.1.94"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn lowerLayerPresenceStatusChangeIeTable x.ies = [] ∧ outsideIn lowerLayerPresenceStatusChangeIeTable x.ies = [] ∧ invalidIn lowerLayerPresenceStatusChangeIeTable x.ies = [] ∧ misassignedIn lowerLayerPresenceStatusChangeIeTable x.criticality = []
  respected := lowerLayerPresenceStatusChangeIeExample
  broken := { lowerLayerPresenceStatusChangeIeExample with ies := lowerLayerPresenceStatusChangeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLayerPresenceStatusChangeIeComposition.watch : Watch lowerLayerPresenceStatusChangeIeComposition where read := elements "Lower Layer Presence Status Change" lowerLayerPresenceStatusChangeIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev lowerLayerPresenceStatusChangeIeContentAsSaid : Rule (ElementSent "Lower Layer Presence Status Change") where
  sources := [⟨"38.473", "9.3.1.94"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ lowerLayerPresenceStatusChangeIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled lowerLayerPresenceStatusChangeIeContents = []
  respected := lowerLayerPresenceStatusChangeIeExample
  broken := { lowerLayerPresenceStatusChangeIeExample with ies := [word "Lower Layer Presence Status Change" "resume lower layers"], facts := [{ what := "suspend lower layers has been indicated before", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLayerPresenceStatusChangeIeContentAsSaid.watch : Watch lowerLayerPresenceStatusChangeIeContentAsSaid where read := elements "Lower Layer Presence Status Change" lowerLayerPresenceStatusChangeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lowerLayerPresenceStatusChangeIeSaysWhatIsSo : Rule (ElementSent "Lower Layer Presence Status Change") where
  sources := [⟨"38.473", "9.3.1.94"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said lowerLayerPresenceStatusChangeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lowerLayerPresenceStatusChangeIeMeanings, s.2 = s.1
  respected := lowerLayerPresenceStatusChangeIeExample
  broken := { lowerLayerPresenceStatusChangeIeExample with facts := [{ what := "the presence of the resources of the lower layers is to change", yes := false, ie := ["Lower Layer Presence Status Change"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLayerPresenceStatusChangeIeSaysWhatIsSo.watch : Watch lowerLayerPresenceStatusChangeIeSaysWhatIsSo where read := elements "Lower Layer Presence Status Change" lowerLayerPresenceStatusChangeIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev lowerLayerPresenceStatusChangeIeUse : Rule (ElementHandled "Lower Layer Presence Status Change") where
  sources := [⟨"38.473", "9.3.1.94"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due lowerLayerPresenceStatusChangeIeDuties ≠ []
  demands x := ∀ yes ∈ x.due lowerLayerPresenceStatusChangeIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := lowerLayerPresenceStatusChangeIeExample.ies, deed := { what := "stores the CellGroupConfig", ie := ["Lower Layer Presence Status Change"] } }
  broken := { receiver := "gNB-DU", ies := lowerLayerPresenceStatusChangeIeExample.ies, deed := { what := "stores the CellGroupConfig", yes := false, ie := ["Lower Layer Presence Status Change"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLayerPresenceStatusChangeIeUse.watch : Watch lowerLayerPresenceStatusChangeIeUse where read := elementsHandled "Lower Layer Presence Status Change" lowerLayerPresenceStatusChangeIePlaces

/-! ## 9.3.1.209 Transmission Stop Indicator -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev transmissionStopIndicatorIeComposition : Rule (ElementSent "Transmission Stop Indicator") where
  sources := [⟨"38.473", "9.3.1.209"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn transmissionStopIndicatorIeTable x.ies = [] ∧ outsideIn transmissionStopIndicatorIeTable x.ies = [] ∧ invalidIn transmissionStopIndicatorIeTable x.ies = [] ∧ misassignedIn transmissionStopIndicatorIeTable x.criticality = []
  respected := transmissionStopIndicatorIeExample
  broken := { transmissionStopIndicatorIeExample with ies := transmissionStopIndicatorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionStopIndicatorIeComposition.watch : Watch transmissionStopIndicatorIeComposition where read := elements "Transmission Stop Indicator" transmissionStopIndicatorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev transmissionStopIndicatorIeSaysWhatIsSo : Rule (ElementSent "Transmission Stop Indicator") where
  sources := [⟨"38.473", "9.3.1.209"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said transmissionStopIndicatorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said transmissionStopIndicatorIeMeanings, s.2 = s.1
  respected := transmissionStopIndicatorIeExample
  broken := { transmissionStopIndicatorIeExample with facts := [{ what := "the gNB-DU is to stop sending data for this DRB, which is under no DAPS handover", yes := false, ie := ["Transmission Stop Indicator"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionStopIndicatorIeSaysWhatIsSo.watch : Watch transmissionStopIndicatorIeSaysWhatIsSo where read := elements "Transmission Stop Indicator" transmissionStopIndicatorIePlaces

end FiveG.F1ap
