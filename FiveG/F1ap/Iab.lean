import FiveG.F1ap.IabTables

/-! F1AP, IAB: the rules of 38.473 9.2.9.1 to 9.2.9.11. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.9.1 BAP MAPPING CONFIGURATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev bapMappingConfigurationPassage : Rule (MessageSent "BAP MAPPING CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := bapMappingConfigurationExample
  broken := { bapMappingConfigurationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationPassage.watch : Watch bapMappingConfigurationPassage where read := sent "BAP MAPPING CONFIGURATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev bapMappingConfigurationComposition : Rule (MessageSent "BAP MAPPING CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := bapMappingConfigurationTable.missing x.ies = [] ∧ bapMappingConfigurationTable.outside x.ies = [] ∧ bapMappingConfigurationTable.invalid x.ies = [] ∧ bapMappingConfigurationTable.misassigned x.criticality = []
  respected := bapMappingConfigurationExample
  broken := { bapMappingConfigurationExample with ies := bapMappingConfigurationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationComposition.watch : Watch bapMappingConfigurationComposition where read := sent "BAP MAPPING CONFIGURATION"

/-- What the message says is so for its sender. -/
abbrev bapMappingConfigurationSaysWhatIsSo : Rule (MessageSent "BAP MAPPING CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said bapMappingConfigurationMeanings ≠ []
  demands x := ∀ s ∈ x.said bapMappingConfigurationMeanings, s.2 = s.1
  respected := bapMappingConfigurationExample
  broken := { bapMappingConfigurationExample with facts := [{ what := "the next hop, an IAB-node or an IAB-donor-DU, has this BAP address", yes := false, ie := ["BH Routing Information Added List", "Next-Hop BAP Address"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationSaysWhatIsSo.watch : Watch bapMappingConfigurationSaysWhatIsSo where read := sent "BAP MAPPING CONFIGURATION"

/-! ## 9.2.9.2 BAP MAPPING CONFIGURATION ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev bapMappingConfigurationAcknowledgePassage : Rule (MessageSent "BAP MAPPING CONFIGURATION ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := bapMappingConfigurationAcknowledgeExample
  broken := { bapMappingConfigurationAcknowledgeExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationAcknowledgePassage.watch : Watch bapMappingConfigurationAcknowledgePassage where read := sent "BAP MAPPING CONFIGURATION ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev bapMappingConfigurationAcknowledgeComposition : Rule (MessageSent "BAP MAPPING CONFIGURATION ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := bapMappingConfigurationAcknowledgeTable.missing x.ies = [] ∧ bapMappingConfigurationAcknowledgeTable.outside x.ies = [] ∧ bapMappingConfigurationAcknowledgeTable.invalid x.ies = [] ∧ bapMappingConfigurationAcknowledgeTable.misassigned x.criticality = []
  respected := bapMappingConfigurationAcknowledgeExample
  broken := { bapMappingConfigurationAcknowledgeExample with ies := bapMappingConfigurationAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationAcknowledgeComposition.watch : Watch bapMappingConfigurationAcknowledgeComposition where read := sent "BAP MAPPING CONFIGURATION ACKNOWLEDGE"

/-- This message is sent for a BAP MAPPING CONFIGURATION that the other node sent and that nothing has answered yet. -/
abbrev bapMappingConfigurationAcknowledgeAnswers : Rule (Reply "BAP MAPPING CONFIGURATION ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "BAP MAPPING CONFIGURATION" ∈ x.asked
  respected := ⟨["BAP MAPPING CONFIGURATION"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationAcknowledgeAnswers.watch : Watch bapMappingConfigurationAcknowledgeAnswers where read := answers "BAP MAPPING CONFIGURATION ACKNOWLEDGE" ["BAP MAPPING CONFIGURATION"] ["BAP MAPPING CONFIGURATION ACKNOWLEDGE", "BAP MAPPING CONFIGURATION FAILURE"]

/-! ## 9.2.9.2A BAP MAPPING CONFIGURATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev bapMappingConfigurationFailurePassage : Rule (MessageSent "BAP MAPPING CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.2A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := bapMappingConfigurationFailureExample
  broken := { bapMappingConfigurationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationFailurePassage.watch : Watch bapMappingConfigurationFailurePassage where read := sent "BAP MAPPING CONFIGURATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev bapMappingConfigurationFailureComposition : Rule (MessageSent "BAP MAPPING CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.2A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := bapMappingConfigurationFailureTable.missing x.ies = [] ∧ bapMappingConfigurationFailureTable.outside x.ies = [] ∧ bapMappingConfigurationFailureTable.invalid x.ies = [] ∧ bapMappingConfigurationFailureTable.misassigned x.criticality = []
  respected := bapMappingConfigurationFailureExample
  broken := { bapMappingConfigurationFailureExample with ies := bapMappingConfigurationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationFailureComposition.watch : Watch bapMappingConfigurationFailureComposition where read := sent "BAP MAPPING CONFIGURATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev bapMappingConfigurationFailureSaysWhatIsSo : Rule (MessageSent "BAP MAPPING CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.2A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said bapMappingConfigurationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said bapMappingConfigurationFailureMeanings, s.2 = s.1
  respected := bapMappingConfigurationFailureExample
  broken := { bapMappingConfigurationFailureExample with facts := [{ what := "the BAP mapping configuration has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationFailureSaysWhatIsSo.watch : Watch bapMappingConfigurationFailureSaysWhatIsSo where read := sent "BAP MAPPING CONFIGURATION FAILURE"

/-- This message is sent for a BAP MAPPING CONFIGURATION that the other node sent and that nothing has answered yet. -/
abbrev bapMappingConfigurationFailureAnswers : Rule (Reply "BAP MAPPING CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.2A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "BAP MAPPING CONFIGURATION" ∈ x.asked
  respected := ⟨["BAP MAPPING CONFIGURATION"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationFailureAnswers.watch : Watch bapMappingConfigurationFailureAnswers where read := answers "BAP MAPPING CONFIGURATION FAILURE" ["BAP MAPPING CONFIGURATION"] ["BAP MAPPING CONFIGURATION ACKNOWLEDGE", "BAP MAPPING CONFIGURATION FAILURE"]

/-! ## 9.2.9.3 GNB-DU RESOURCE CONFIGURATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuResourceConfigurationPassage : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbDuResourceConfigurationExample
  broken := { gnbDuResourceConfigurationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationPassage.watch : Watch gnbDuResourceConfigurationPassage where read := sent "GNB-DU RESOURCE CONFIGURATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/22, 38.473/26 in problems.json. -/
abbrev gnbDuResourceConfigurationComposition : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.3"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := gnbDuResourceConfigurationTable.missing x.ies = [] ∧ gnbDuResourceConfigurationTable.outside x.ies = [] ∧ gnbDuResourceConfigurationTable.invalid x.ies = [] ∧ gnbDuResourceConfigurationTable.misassigned x.criticality = []
  respected := gnbDuResourceConfigurationExample
  broken := { gnbDuResourceConfigurationExample with ies := gnbDuResourceConfigurationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationComposition.watch : Watch gnbDuResourceConfigurationComposition where read := sent "GNB-DU RESOURCE CONFIGURATION"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev gnbDuResourceConfigurationContentAsSaid : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gnbDuResourceConfigurationContents, c.cases x ≠ []
  demands x := x.misfilled gnbDuResourceConfigurationContents = []
  respected := gnbDuResourceConfigurationExample
  broken := { gnbDuResourceConfigurationExample with ies := [num "Transaction ID" 7, list "Child-Nodes List" [[num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "Child-Node Cells List" [[num "NR CGI" 7, group "RACH Config Common" [group "something else" []]]]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationContentAsSaid.watch : Watch gnbDuResourceConfigurationContentAsSaid where read := sent "GNB-DU RESOURCE CONFIGURATION"

/-- What the message says is so for its sender. -/
abbrev gnbDuResourceConfigurationSaysWhatIsSo : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbDuResourceConfigurationMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuResourceConfigurationMeanings, s.2 = s.1
  respected := gnbDuResourceConfigurationExample
  broken := { gnbDuResourceConfigurationExample with facts := [{ what := "these are activated cells that the IAB-DU or the IAB-donor-DU serves and whose resource configuration is updated", yes := false, ie := ["Activated Cells to Be Updated List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationSaysWhatIsSo.watch : Watch gnbDuResourceConfigurationSaysWhatIsSo where read := sent "GNB-DU RESOURCE CONFIGURATION"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev gnbDuResourceConfigurationUse : Rule (Handled "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due gnbDuResourceConfigurationDuties ≠ []
  demands x := ∀ yes ∈ x.due gnbDuResourceConfigurationDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", gnbDuResourceConfigurationExample.ies, { what := "uses the IE", yes := false, ie := ["Serving Cells List", "FDD", "FDD Info", "UL Transmission Bandwidth"], place := [1] }⟩
  broken := ⟨"gNB-DU", gnbDuResourceConfigurationExample.ies, { what := "uses the IE", ie := ["Serving Cells List", "FDD", "FDD Info", "UL Transmission Bandwidth"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationUse.watch : Watch gnbDuResourceConfigurationUse where read := handled "GNB-DU RESOURCE CONFIGURATION"

/-! ## 9.2.9.4 GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuResourceConfigurationAcknowledgePassage : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.9.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbDuResourceConfigurationAcknowledgeExample
  broken := { gnbDuResourceConfigurationAcknowledgeExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationAcknowledgePassage.watch : Watch gnbDuResourceConfigurationAcknowledgePassage where read := sent "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuResourceConfigurationAcknowledgeComposition : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.9.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := gnbDuResourceConfigurationAcknowledgeTable.missing x.ies = [] ∧ gnbDuResourceConfigurationAcknowledgeTable.outside x.ies = [] ∧ gnbDuResourceConfigurationAcknowledgeTable.invalid x.ies = [] ∧ gnbDuResourceConfigurationAcknowledgeTable.misassigned x.criticality = []
  respected := gnbDuResourceConfigurationAcknowledgeExample
  broken := { gnbDuResourceConfigurationAcknowledgeExample with ies := gnbDuResourceConfigurationAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationAcknowledgeComposition.watch : Watch gnbDuResourceConfigurationAcknowledgeComposition where read := sent "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev gnbDuResourceConfigurationAcknowledgeSaysWhatIsSo : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.9.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbDuResourceConfigurationAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuResourceConfigurationAcknowledgeMeanings, s.2 = s.1
  respected := gnbDuResourceConfigurationAcknowledgeExample
  broken := { gnbDuResourceConfigurationAcknowledgeExample with facts := [{ what := "the gNB-DU has received a GNB-DU RESOURCE CONFIGURATION message", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationAcknowledgeSaysWhatIsSo.watch : Watch gnbDuResourceConfigurationAcknowledgeSaysWhatIsSo where read := sent "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE"

/-- This message is sent for a GNB-DU RESOURCE CONFIGURATION that the other node sent and that nothing has answered yet. -/
abbrev gnbDuResourceConfigurationAcknowledgeAnswers : Rule (Reply "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.9.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "GNB-DU RESOURCE CONFIGURATION" ∈ x.asked
  respected := ⟨["GNB-DU RESOURCE CONFIGURATION"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationAcknowledgeAnswers.watch : Watch gnbDuResourceConfigurationAcknowledgeAnswers where read := answers "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE" ["GNB-DU RESOURCE CONFIGURATION"] ["GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", "GNB-DU RESOURCE CONFIGURATION FAILURE"]

/-! ## 9.2.9.4A GNB-DU RESOURCE CONFIGURATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuResourceConfigurationFailurePassage : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.4A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbDuResourceConfigurationFailureExample
  broken := { gnbDuResourceConfigurationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationFailurePassage.watch : Watch gnbDuResourceConfigurationFailurePassage where read := sent "GNB-DU RESOURCE CONFIGURATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuResourceConfigurationFailureComposition : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.4A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := gnbDuResourceConfigurationFailureTable.missing x.ies = [] ∧ gnbDuResourceConfigurationFailureTable.outside x.ies = [] ∧ gnbDuResourceConfigurationFailureTable.invalid x.ies = [] ∧ gnbDuResourceConfigurationFailureTable.misassigned x.criticality = []
  respected := gnbDuResourceConfigurationFailureExample
  broken := { gnbDuResourceConfigurationFailureExample with ies := gnbDuResourceConfigurationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationFailureComposition.watch : Watch gnbDuResourceConfigurationFailureComposition where read := sent "GNB-DU RESOURCE CONFIGURATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev gnbDuResourceConfigurationFailureSaysWhatIsSo : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.4A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbDuResourceConfigurationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuResourceConfigurationFailureMeanings, s.2 = s.1
  respected := gnbDuResourceConfigurationFailureExample
  broken := { gnbDuResourceConfigurationFailureExample with facts := [{ what := "the gNB-DU resource configuration has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationFailureSaysWhatIsSo.watch : Watch gnbDuResourceConfigurationFailureSaysWhatIsSo where read := sent "GNB-DU RESOURCE CONFIGURATION FAILURE"

/-- This message is sent for a GNB-DU RESOURCE CONFIGURATION that the other node sent and that nothing has answered yet. -/
abbrev gnbDuResourceConfigurationFailureAnswers : Rule (Reply "GNB-DU RESOURCE CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.9.4A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "GNB-DU RESOURCE CONFIGURATION" ∈ x.asked
  respected := ⟨["GNB-DU RESOURCE CONFIGURATION"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationFailureAnswers.watch : Watch gnbDuResourceConfigurationFailureAnswers where read := answers "GNB-DU RESOURCE CONFIGURATION FAILURE" ["GNB-DU RESOURCE CONFIGURATION"] ["GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", "GNB-DU RESOURCE CONFIGURATION FAILURE"]

/-! ## 9.2.9.5 IAB TNL ADDRESS REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTnlAddressRequestPassage : Rule (MessageSent "IAB TNL ADDRESS REQUEST") where
  sources := [⟨"38.473", "9.2.9.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := iabTnlAddressRequestExample
  broken := { iabTnlAddressRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressRequestPassage.watch : Watch iabTnlAddressRequestPassage where read := sent "IAB TNL ADDRESS REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTnlAddressRequestComposition : Rule (MessageSent "IAB TNL ADDRESS REQUEST") where
  sources := [⟨"38.473", "9.2.9.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := iabTnlAddressRequestTable.missing x.ies = [] ∧ iabTnlAddressRequestTable.outside x.ies = [] ∧ iabTnlAddressRequestTable.invalid x.ies = [] ∧ iabTnlAddressRequestTable.misassigned x.criticality = []
  respected := iabTnlAddressRequestExample
  broken := { iabTnlAddressRequestExample with ies := iabTnlAddressRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressRequestComposition.watch : Watch iabTnlAddressRequestComposition where read := sent "IAB TNL ADDRESS REQUEST"

/-! ## 9.2.9.6 IAB TNL ADDRESS RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTnlAddressResponsePassage : Rule (MessageSent "IAB TNL ADDRESS RESPONSE") where
  sources := [⟨"38.473", "9.2.9.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := iabTnlAddressResponseExample
  broken := { iabTnlAddressResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressResponsePassage.watch : Watch iabTnlAddressResponsePassage where read := sent "IAB TNL ADDRESS RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTnlAddressResponseComposition : Rule (MessageSent "IAB TNL ADDRESS RESPONSE") where
  sources := [⟨"38.473", "9.2.9.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := iabTnlAddressResponseTable.missing x.ies = [] ∧ iabTnlAddressResponseTable.outside x.ies = [] ∧ iabTnlAddressResponseTable.invalid x.ies = [] ∧ iabTnlAddressResponseTable.misassigned x.criticality = []
  respected := iabTnlAddressResponseExample
  broken := { iabTnlAddressResponseExample with ies := iabTnlAddressResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressResponseComposition.watch : Watch iabTnlAddressResponseComposition where read := sent "IAB TNL ADDRESS RESPONSE"

/-- What the message says is so for its sender. -/
abbrev iabTnlAddressResponseSaysWhatIsSo : Rule (MessageSent "IAB TNL ADDRESS RESPONSE") where
  sources := [⟨"38.473", "9.2.9.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said iabTnlAddressResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTnlAddressResponseMeanings, s.2 = s.1
  respected := iabTnlAddressResponseExample
  broken := { iabTnlAddressResponseExample with facts := [{ what := "these TNL addresses are allocated to IAB-nodes", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressResponseSaysWhatIsSo.watch : Watch iabTnlAddressResponseSaysWhatIsSo where read := sent "IAB TNL ADDRESS RESPONSE"

/-! ## 9.2.9.6A IAB TNL ADDRESS FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTnlAddressFailurePassage : Rule (MessageSent "IAB TNL ADDRESS FAILURE") where
  sources := [⟨"38.473", "9.2.9.6A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := iabTnlAddressFailureExample
  broken := { iabTnlAddressFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressFailurePassage.watch : Watch iabTnlAddressFailurePassage where read := sent "IAB TNL ADDRESS FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTnlAddressFailureComposition : Rule (MessageSent "IAB TNL ADDRESS FAILURE") where
  sources := [⟨"38.473", "9.2.9.6A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := iabTnlAddressFailureTable.missing x.ies = [] ∧ iabTnlAddressFailureTable.outside x.ies = [] ∧ iabTnlAddressFailureTable.invalid x.ies = [] ∧ iabTnlAddressFailureTable.misassigned x.criticality = []
  respected := iabTnlAddressFailureExample
  broken := { iabTnlAddressFailureExample with ies := iabTnlAddressFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressFailureComposition.watch : Watch iabTnlAddressFailureComposition where read := sent "IAB TNL ADDRESS FAILURE"

/-- What the message says is so for its sender. -/
abbrev iabTnlAddressFailureSaysWhatIsSo : Rule (MessageSent "IAB TNL ADDRESS FAILURE") where
  sources := [⟨"38.473", "9.2.9.6A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said iabTnlAddressFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTnlAddressFailureMeanings, s.2 = s.1
  respected := iabTnlAddressFailureExample
  broken := { iabTnlAddressFailureExample with facts := [{ what := "the allocation of TNL addresses for IAB has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressFailureSaysWhatIsSo.watch : Watch iabTnlAddressFailureSaysWhatIsSo where read := sent "IAB TNL ADDRESS FAILURE"

/-- This message is sent for a IAB TNL ADDRESS REQUEST that the other node sent and that nothing has answered yet. -/
abbrev iabTnlAddressFailureAnswers : Rule (Reply "IAB TNL ADDRESS FAILURE") where
  sources := [⟨"38.473", "9.2.9.6A"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "IAB TNL ADDRESS REQUEST" ∈ x.asked
  respected := ⟨["IAB TNL ADDRESS REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressFailureAnswers.watch : Watch iabTnlAddressFailureAnswers where read := answers "IAB TNL ADDRESS FAILURE" ["IAB TNL ADDRESS REQUEST"] ["IAB TNL ADDRESS RESPONSE", "IAB TNL ADDRESS FAILURE"]

/-! ## 9.2.9.7 IAB UP CONFIGURATION UPDATE REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabUpConfigurationUpdateRequestPassage : Rule (MessageSent "IAB UP CONFIGURATION UPDATE REQUEST") where
  sources := [⟨"38.473", "9.2.9.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := iabUpConfigurationUpdateRequestExample
  broken := { iabUpConfigurationUpdateRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestPassage.watch : Watch iabUpConfigurationUpdateRequestPassage where read := sent "IAB UP CONFIGURATION UPDATE REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/14 in problems.json. -/
abbrev iabUpConfigurationUpdateRequestComposition : Rule (MessageSent "IAB UP CONFIGURATION UPDATE REQUEST") where
  sources := [⟨"38.473", "9.2.9.7"⟩, ⟨"38.473", "9.4.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := iabUpConfigurationUpdateRequestTable.missing x.ies = [] ∧ iabUpConfigurationUpdateRequestTable.outside x.ies = [] ∧ iabUpConfigurationUpdateRequestTable.invalid x.ies = [] ∧ iabUpConfigurationUpdateRequestTable.misassigned x.criticality = []
  respected := iabUpConfigurationUpdateRequestExample
  broken := { iabUpConfigurationUpdateRequestExample with ies := iabUpConfigurationUpdateRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestComposition.watch : Watch iabUpConfigurationUpdateRequestComposition where read := sent "IAB UP CONFIGURATION UPDATE REQUEST"

/-- What the message says is so for its sender. -/
abbrev iabUpConfigurationUpdateRequestSaysWhatIsSo : Rule (MessageSent "IAB UP CONFIGURATION UPDATE REQUEST") where
  sources := [⟨"38.473", "9.2.9.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said iabUpConfigurationUpdateRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said iabUpConfigurationUpdateRequestMeanings, s.2 = s.1
  respected := iabUpConfigurationUpdateRequestExample
  broken := { iabUpConfigurationUpdateRequestExample with facts := [{ what := "this was in use before the configuration update", yes := false, ie := ["UL UP TNL Information to Update List", "UL UP TNL Information"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestSaysWhatIsSo.watch : Watch iabUpConfigurationUpdateRequestSaysWhatIsSo where read := sent "IAB UP CONFIGURATION UPDATE REQUEST"

/-! ## 9.2.9.8 IAB UP CONFIGURATION UPDATE RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabUpConfigurationUpdateResponsePassage : Rule (MessageSent "IAB UP CONFIGURATION UPDATE RESPONSE") where
  sources := [⟨"38.473", "9.2.9.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := iabUpConfigurationUpdateResponseExample
  broken := { iabUpConfigurationUpdateResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateResponsePassage.watch : Watch iabUpConfigurationUpdateResponsePassage where read := sent "IAB UP CONFIGURATION UPDATE RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/6 in problems.json. -/
abbrev iabUpConfigurationUpdateResponseComposition : Rule (MessageSent "IAB UP CONFIGURATION UPDATE RESPONSE") where
  sources := [⟨"38.473", "9.2.9.8"⟩, ⟨"38.473", "9.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := iabUpConfigurationUpdateResponseTable.missing x.ies = [] ∧ iabUpConfigurationUpdateResponseTable.outside x.ies = [] ∧ iabUpConfigurationUpdateResponseTable.invalid x.ies = [] ∧ iabUpConfigurationUpdateResponseTable.misassigned x.criticality = []
  respected := iabUpConfigurationUpdateResponseExample
  broken := { iabUpConfigurationUpdateResponseExample with ies := iabUpConfigurationUpdateResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateResponseComposition.watch : Watch iabUpConfigurationUpdateResponseComposition where read := sent "IAB UP CONFIGURATION UPDATE RESPONSE"

/-- What the message says is so for its sender. -/
abbrev iabUpConfigurationUpdateResponseSaysWhatIsSo : Rule (MessageSent "IAB UP CONFIGURATION UPDATE RESPONSE") where
  sources := [⟨"38.473", "9.2.9.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said iabUpConfigurationUpdateResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said iabUpConfigurationUpdateResponseMeanings, s.2 = s.1
  respected := iabUpConfigurationUpdateResponseExample
  broken := { iabUpConfigurationUpdateResponseExample with facts := [{ what := "the gNB-DU had this address for the DL GTP tunnel of F1-U before the update", yes := false, ie := ["DL UP TNL Address to Update List", "Old TNL Address"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateResponseSaysWhatIsSo.watch : Watch iabUpConfigurationUpdateResponseSaysWhatIsSo where read := sent "IAB UP CONFIGURATION UPDATE RESPONSE"

/-! ## 9.2.9.9 IAB UP CONFIGURATION UPDATE FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabUpConfigurationUpdateFailurePassage : Rule (MessageSent "IAB UP CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.9.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := iabUpConfigurationUpdateFailureExample
  broken := { iabUpConfigurationUpdateFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateFailurePassage.watch : Watch iabUpConfigurationUpdateFailurePassage where read := sent "IAB UP CONFIGURATION UPDATE FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabUpConfigurationUpdateFailureComposition : Rule (MessageSent "IAB UP CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.9.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := iabUpConfigurationUpdateFailureTable.missing x.ies = [] ∧ iabUpConfigurationUpdateFailureTable.outside x.ies = [] ∧ iabUpConfigurationUpdateFailureTable.invalid x.ies = [] ∧ iabUpConfigurationUpdateFailureTable.misassigned x.criticality = []
  respected := iabUpConfigurationUpdateFailureExample
  broken := { iabUpConfigurationUpdateFailureExample with ies := iabUpConfigurationUpdateFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateFailureComposition.watch : Watch iabUpConfigurationUpdateFailureComposition where read := sent "IAB UP CONFIGURATION UPDATE FAILURE"

/-- What the message says is so for its sender. -/
abbrev iabUpConfigurationUpdateFailureSaysWhatIsSo : Rule (MessageSent "IAB UP CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.9.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said iabUpConfigurationUpdateFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said iabUpConfigurationUpdateFailureMeanings, s.2 = s.1
  respected := iabUpConfigurationUpdateFailureExample
  broken := { iabUpConfigurationUpdateFailureExample with facts := [{ what := "the IAB UP configuration update has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateFailureSaysWhatIsSo.watch : Watch iabUpConfigurationUpdateFailureSaysWhatIsSo where read := sent "IAB UP CONFIGURATION UPDATE FAILURE"

/-- This message is sent for a IAB UP CONFIGURATION UPDATE REQUEST that the other node sent and that nothing has answered yet. -/
abbrev iabUpConfigurationUpdateFailureAnswers : Rule (Reply "IAB UP CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.9.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "IAB UP CONFIGURATION UPDATE REQUEST" ∈ x.asked
  respected := ⟨["IAB UP CONFIGURATION UPDATE REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateFailureAnswers.watch : Watch iabUpConfigurationUpdateFailureAnswers where read := answers "IAB UP CONFIGURATION UPDATE FAILURE" ["IAB UP CONFIGURATION UPDATE REQUEST"] ["IAB UP CONFIGURATION UPDATE RESPONSE", "IAB UP CONFIGURATION UPDATE FAILURE"]

/-! ## 9.2.9.10 MIAB F1 SETUP TRIGGERING -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev miabF1SetupTriggeringPassage : Rule (MessageSent "MIAB F1 SETUP TRIGGERING") where
  sources := [⟨"38.473", "9.2.9.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := miabF1SetupTriggeringExample
  broken := { miabF1SetupTriggeringExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupTriggeringPassage.watch : Watch miabF1SetupTriggeringPassage where read := sent "MIAB F1 SETUP TRIGGERING"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev miabF1SetupTriggeringComposition : Rule (MessageSent "MIAB F1 SETUP TRIGGERING") where
  sources := [⟨"38.473", "9.2.9.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := miabF1SetupTriggeringTable.missing x.ies = [] ∧ miabF1SetupTriggeringTable.outside x.ies = [] ∧ miabF1SetupTriggeringTable.invalid x.ies = [] ∧ miabF1SetupTriggeringTable.misassigned x.criticality = []
  respected := miabF1SetupTriggeringExample
  broken := { miabF1SetupTriggeringExample with ies := miabF1SetupTriggeringExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupTriggeringComposition.watch : Watch miabF1SetupTriggeringComposition where read := sent "MIAB F1 SETUP TRIGGERING"

/-! ## 9.2.9.11 MIAB F1 SETUP OUTCOME NOTIFICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev miabF1SetupOutcomeNotificationPassage : Rule (MessageSent "MIAB F1 SETUP OUTCOME NOTIFICATION") where
  sources := [⟨"38.473", "9.2.9.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := miabF1SetupOutcomeNotificationExample
  broken := { miabF1SetupOutcomeNotificationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupOutcomeNotificationPassage.watch : Watch miabF1SetupOutcomeNotificationPassage where read := sent "MIAB F1 SETUP OUTCOME NOTIFICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev miabF1SetupOutcomeNotificationComposition : Rule (MessageSent "MIAB F1 SETUP OUTCOME NOTIFICATION") where
  sources := [⟨"38.473", "9.2.9.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := miabF1SetupOutcomeNotificationTable.missing x.ies = [] ∧ miabF1SetupOutcomeNotificationTable.outside x.ies = [] ∧ miabF1SetupOutcomeNotificationTable.invalid x.ies = [] ∧ miabF1SetupOutcomeNotificationTable.misassigned x.criticality = []
  respected := miabF1SetupOutcomeNotificationExample
  broken := { miabF1SetupOutcomeNotificationExample with ies := miabF1SetupOutcomeNotificationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupOutcomeNotificationComposition.watch : Watch miabF1SetupOutcomeNotificationComposition where read := sent "MIAB F1 SETUP OUTCOME NOTIFICATION"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev miabF1SetupOutcomeNotificationIesInTheirCase : Rule (MessageSent "MIAB F1 SETUP OUTCOME NOTIFICATION") where
  sources := [⟨"38.473", "9.2.9.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ miabF1SetupOutcomeNotificationConditions, c.cases x ≠ []
  demands x := x.withheld miabF1SetupOutcomeNotificationConditions = [] ∧ x.uncalled miabF1SetupOutcomeNotificationConditions = []
  respected := miabF1SetupOutcomeNotificationExample
  broken := { miabF1SetupOutcomeNotificationExample with ies := [num "Transaction ID" 7, word "F1 Setup Outcome" "success"], facts := [{ what := "OAM triggered the migration of the mobile IAB-DU" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupOutcomeNotificationIesInTheirCase.watch : Watch miabF1SetupOutcomeNotificationIesInTheirCase where read := sent "MIAB F1 SETUP OUTCOME NOTIFICATION"

/-- What the message says is so for its sender. -/
abbrev miabF1SetupOutcomeNotificationSaysWhatIsSo : Rule (MessageSent "MIAB F1 SETUP OUTCOME NOTIFICATION") where
  sources := [⟨"38.473", "9.2.9.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said miabF1SetupOutcomeNotificationMeanings ≠ []
  demands x := ∀ s ∈ x.said miabF1SetupOutcomeNotificationMeanings, s.2 = s.1
  respected := miabF1SetupOutcomeNotificationExample
  broken := { miabF1SetupOutcomeNotificationExample with facts := [{ what := "this is the outcome of the F1 setup between the co-located target logical gNB-DU and a target F1-terminating IAB-donor-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupOutcomeNotificationSaysWhatIsSo.watch : Watch miabF1SetupOutcomeNotificationSaysWhatIsSo where read := sent "MIAB F1 SETUP OUTCOME NOTIFICATION"

end FiveG.F1ap
