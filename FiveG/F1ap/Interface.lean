import FiveG.F1ap.InterfaceTables

/-! F1AP, the interface, its setup, its reset and the updates of the two halves: the rules of 38.473 9.2.1.1 to 9.2.1.12. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.1.1 RESET -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resetPassage : Rule (MessageSent "RESET") where
  sources := [⟨"38.473", "9.2.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU" ∨ x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := resetExample
  broken := { resetExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetPassage.watch : Watch resetPassage where read := sent "RESET"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resetComposition : Rule (MessageSent "RESET") where
  sources := [⟨"38.473", "9.2.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := resetTable.missing x.ies = [] ∧ resetTable.outside x.ies = [] ∧ resetTable.invalid x.ies = [] ∧ resetTable.misassigned x.criticality = []
  respected := resetExample
  broken := { resetExample with ies := resetExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetComposition.watch : Watch resetComposition where read := sent "RESET"

/-- What the message says is so for its sender. -/
abbrev resetSaysWhatIsSo : Rule (MessageSent "RESET") where
  sources := [⟨"38.473", "9.2.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said resetMeanings ≠ []
  demands x := ∀ s ∈ x.said resetMeanings, s.2 = s.1
  respected := resetExample
  broken := { resetExample with facts := [{ what := "the sender asks for a reset of the F1 interface, or of parts of it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetSaysWhatIsSo.watch : Watch resetSaysWhatIsSo where read := sent "RESET"

/-! ## 9.2.1.2 RESET ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resetAcknowledgePassage : Rule (MessageSent "RESET ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU" ∨ x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := resetAcknowledgeExample
  broken := { resetAcknowledgeExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetAcknowledgePassage.watch : Watch resetAcknowledgePassage where read := sent "RESET ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resetAcknowledgeComposition : Rule (MessageSent "RESET ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := resetAcknowledgeTable.missing x.ies = [] ∧ resetAcknowledgeTable.outside x.ies = [] ∧ resetAcknowledgeTable.invalid x.ies = [] ∧ resetAcknowledgeTable.misassigned x.criticality = []
  respected := resetAcknowledgeExample
  broken := { resetAcknowledgeExample with ies := resetAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetAcknowledgeComposition.watch : Watch resetAcknowledgeComposition where read := sent "RESET ACKNOWLEDGE"

/-- This message is sent for a RESET that the other node sent and that nothing has answered yet. -/
abbrev resetAcknowledgeAnswers : Rule (Reply "RESET ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := "RESET" ∈ x.asked
  respected := ⟨["RESET"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetAcknowledgeAnswers.watch : Watch resetAcknowledgeAnswers where read := answers "RESET ACKNOWLEDGE" ["RESET"] ["RESET ACKNOWLEDGE"]

/-! ## 9.2.1.3 ERROR INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev errorIndicationPassage : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.473", "9.2.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU" ∨ x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := errorIndicationExample
  broken := { errorIndicationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationPassage.watch : Watch errorIndicationPassage where read := sent "ERROR INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev errorIndicationComposition : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.473", "9.2.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := errorIndicationTable.missing x.ies = [] ∧ errorIndicationTable.outside x.ies = [] ∧ errorIndicationTable.invalid x.ies = [] ∧ errorIndicationTable.misassigned x.criticality = []
  respected := errorIndicationExample
  broken := { errorIndicationExample with ies := errorIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationComposition.watch : Watch errorIndicationComposition where read := sent "ERROR INDICATION"

/-- What the message says is so for its sender. -/
abbrev errorIndicationSaysWhatIsSo : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.473", "9.2.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said errorIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said errorIndicationMeanings, s.2 = s.1
  respected := errorIndicationExample
  broken := { errorIndicationExample with facts := [{ what := "the sender has detected an error", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationSaysWhatIsSo.watch : Watch errorIndicationSaysWhatIsSo where read := sent "ERROR INDICATION"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev errorIndicationUse : Rule (Handled "ERROR INDICATION") where
  sources := [⟨"38.473", "9.2.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due errorIndicationDuties ≠ []
  demands x := ∀ yes ∈ x.due errorIndicationDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", errorIndicationExample.ies, { what := "uses the IE though the message came in UE-associated or MBS-associated signalling", yes := false, ie := ["Transaction ID"] }⟩
  broken := ⟨"gNB-DU", errorIndicationExample.ies, { what := "uses the IE though the message came in UE-associated or MBS-associated signalling", ie := ["Transaction ID"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationUse.watch : Watch errorIndicationUse where read := handled "ERROR INDICATION"

/-! ## 9.2.1.4 F1 SETUP REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev f1SetupRequestPassage : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.1.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := f1SetupRequestExample
  broken := { f1SetupRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestPassage.watch : Watch f1SetupRequestPassage where read := sent "F1 SETUP REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev f1SetupRequestComposition : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.1.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := f1SetupRequestTable.missing x.ies = [] ∧ f1SetupRequestTable.outside x.ies = [] ∧ f1SetupRequestTable.invalid x.ies = [] ∧ f1SetupRequestTable.misassigned x.criticality = []
  respected := f1SetupRequestExample
  broken := { f1SetupRequestExample with ies := f1SetupRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestComposition.watch : Watch f1SetupRequestComposition where read := sent "F1 SETUP REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev f1SetupRequestIesInTheirCase : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.1.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ f1SetupRequestConditions, c.cases x ≠ []
  demands x := x.withheld f1SetupRequestConditions = [] ∧ x.uncalled f1SetupRequestConditions = []
  respected := f1SetupRequestExample
  broken := { f1SetupRequestExample with ies := [num "Transaction ID" 7, num "gNB-DU ID" 7, num "gNB-DU RRC version" 7, num "RRC Terminating IAB-Donor gNB-ID" 7], facts := [{ what := "the RRC-terminating IAB-donor-CU of the mobile IAB-node is another gNB-CU than the receiver", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestIesInTheirCase.watch : Watch f1SetupRequestIesInTheirCase where read := sent "F1 SETUP REQUEST"

/-- What the message says is so for its sender. -/
abbrev f1SetupRequestSaysWhatIsSo : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.1.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said f1SetupRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said f1SetupRequestMeanings, s.2 = s.1
  respected := f1SetupRequestExample
  broken := { f1SetupRequestExample with facts := [{ what := "these are the cells configured in the gNB-DU", yes := false, ie := ["gNB-DU Served Cells List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestSaysWhatIsSo.watch : Watch f1SetupRequestSaysWhatIsSo where read := sent "F1 SETUP REQUEST"

/-! ## 9.2.1.5 F1 SETUP RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev f1SetupResponsePassage : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.1.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := f1SetupResponseExample
  broken := { f1SetupResponseExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponsePassage.watch : Watch f1SetupResponsePassage where read := sent "F1 SETUP RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev f1SetupResponseComposition : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.1.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := f1SetupResponseTable.missing x.ies = [] ∧ f1SetupResponseTable.outside x.ies = [] ∧ f1SetupResponseTable.invalid x.ies = [] ∧ f1SetupResponseTable.misassigned x.criticality = []
  respected := f1SetupResponseExample
  broken := { f1SetupResponseExample with ies := f1SetupResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseComposition.watch : Watch f1SetupResponseComposition where read := sent "F1 SETUP RESPONSE"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev f1SetupResponseIesInTheirCase : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.1.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ f1SetupResponseConditions, c.cases x ≠ []
  demands x := x.withheld f1SetupResponseConditions = [] ∧ x.uncalled f1SetupResponseConditions = []
  respected := f1SetupResponseExample
  broken := { f1SetupResponseExample with ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "Available PLMN List" 7]], num "gNB-CU RRC version" 7], facts := [{ what := "more than 6 available PLMNs are to be signalled" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseIesInTheirCase.watch : Watch f1SetupResponseIesInTheirCase where read := sent "F1 SETUP RESPONSE"

/-- What the message says is so for its sender. -/
abbrev f1SetupResponseSaysWhatIsSo : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.1.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said f1SetupResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said f1SetupResponseMeanings, s.2 = s.1
  respected := f1SetupResponseExample
  broken := { f1SetupResponseExample with facts := [{ what := "people can read it as the name of the gNB-CU", yes := false, ie := ["gNB-CU Name"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseSaysWhatIsSo.watch : Watch f1SetupResponseSaysWhatIsSo where read := sent "F1 SETUP RESPONSE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev f1SetupResponseUse : Rule (Handled "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.1.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due f1SetupResponseDuties ≠ []
  demands x := ∀ yes ∈ x.due f1SetupResponseDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", f1SetupResponseExample.ies, { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] }⟩
  broken := ⟨"gNB-DU", f1SetupResponseExample.ies, { what := "uses the IE", ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseUse.watch : Watch f1SetupResponseUse where read := handled "F1 SETUP RESPONSE"

/-! ## 9.2.1.6 F1 SETUP FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev f1SetupFailurePassage : Rule (MessageSent "F1 SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.1.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := f1SetupFailureExample
  broken := { f1SetupFailureExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupFailurePassage.watch : Watch f1SetupFailurePassage where read := sent "F1 SETUP FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev f1SetupFailureComposition : Rule (MessageSent "F1 SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.1.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := f1SetupFailureTable.missing x.ies = [] ∧ f1SetupFailureTable.outside x.ies = [] ∧ f1SetupFailureTable.invalid x.ies = [] ∧ f1SetupFailureTable.misassigned x.criticality = []
  respected := f1SetupFailureExample
  broken := { f1SetupFailureExample with ies := f1SetupFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupFailureComposition.watch : Watch f1SetupFailureComposition where read := sent "F1 SETUP FAILURE"

/-- What the message says is so for its sender. -/
abbrev f1SetupFailureSaysWhatIsSo : Rule (MessageSent "F1 SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.1.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said f1SetupFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said f1SetupFailureMeanings, s.2 = s.1
  respected := f1SetupFailureExample
  broken := { f1SetupFailureExample with facts := [{ what := "the F1 Setup has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupFailureSaysWhatIsSo.watch : Watch f1SetupFailureSaysWhatIsSo where read := sent "F1 SETUP FAILURE"

/-- This message is sent for a F1 SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev f1SetupFailureAnswers : Rule (Reply "F1 SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.1.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "F1 SETUP REQUEST" ∈ x.asked
  respected := ⟨["F1 SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupFailureAnswers.watch : Watch f1SetupFailureAnswers where read := answers "F1 SETUP FAILURE" ["F1 SETUP REQUEST"] ["F1 SETUP RESPONSE", "F1 SETUP FAILURE"]

/-! ## 9.2.1.7 GNB-DU CONFIGURATION UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuConfigurationUpdatePassage : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbDuConfigurationUpdateExample
  broken := { gnbDuConfigurationUpdateExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdatePassage.watch : Watch gnbDuConfigurationUpdatePassage where read := sent "GNB-DU CONFIGURATION UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuConfigurationUpdateComposition : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := gnbDuConfigurationUpdateTable.missing x.ies = [] ∧ gnbDuConfigurationUpdateTable.outside x.ies = [] ∧ gnbDuConfigurationUpdateTable.invalid x.ies = [] ∧ gnbDuConfigurationUpdateTable.misassigned x.criticality = []
  respected := gnbDuConfigurationUpdateExample
  broken := { gnbDuConfigurationUpdateExample with ies := gnbDuConfigurationUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateComposition.watch : Watch gnbDuConfigurationUpdateComposition where read := sent "GNB-DU CONFIGURATION UPDATE"

/-- What the message says is so for its sender. -/
abbrev gnbDuConfigurationUpdateSaysWhatIsSo : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbDuConfigurationUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuConfigurationUpdateMeanings, s.2 = s.1
  respected := gnbDuConfigurationUpdateExample
  broken := { gnbDuConfigurationUpdateExample with facts := [{ what := "it has every cell that the gNB-DU serves and that was added", yes := false, ie := ["Served Cells To Add List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateSaysWhatIsSo.watch : Watch gnbDuConfigurationUpdateSaysWhatIsSo where read := sent "GNB-DU CONFIGURATION UPDATE"

/-! ## 9.2.1.8 GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuConfigurationUpdateAcknowledgePassage : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.8"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbDuConfigurationUpdateAcknowledgeExample
  broken := { gnbDuConfigurationUpdateAcknowledgeExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgePassage.watch : Watch gnbDuConfigurationUpdateAcknowledgePassage where read := sent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuConfigurationUpdateAcknowledgeComposition : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.8"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := gnbDuConfigurationUpdateAcknowledgeTable.missing x.ies = [] ∧ gnbDuConfigurationUpdateAcknowledgeTable.outside x.ies = [] ∧ gnbDuConfigurationUpdateAcknowledgeTable.invalid x.ies = [] ∧ gnbDuConfigurationUpdateAcknowledgeTable.misassigned x.criticality = []
  respected := gnbDuConfigurationUpdateAcknowledgeExample
  broken := { gnbDuConfigurationUpdateAcknowledgeExample with ies := gnbDuConfigurationUpdateAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeComposition.watch : Watch gnbDuConfigurationUpdateAcknowledgeComposition where read := sent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev gnbDuConfigurationUpdateAcknowledgeIesInTheirCase : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.8"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gnbDuConfigurationUpdateAcknowledgeConditions, c.cases x ≠ []
  demands x := x.withheld gnbDuConfigurationUpdateAcknowledgeConditions = [] ∧ x.uncalled gnbDuConfigurationUpdateAcknowledgeConditions = []
  respected := gnbDuConfigurationUpdateAcknowledgeExample
  broken := { gnbDuConfigurationUpdateAcknowledgeExample with ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "Available PLMN List" 7]]], facts := [{ what := "more than 6 available PLMNs are to be signalled" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeIesInTheirCase.watch : Watch gnbDuConfigurationUpdateAcknowledgeIesInTheirCase where read := sent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev gnbDuConfigurationUpdateAcknowledgeSaysWhatIsSo : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.8"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbDuConfigurationUpdateAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuConfigurationUpdateAcknowledgeMeanings, s.2 = s.1
  respected := gnbDuConfigurationUpdateAcknowledgeExample
  broken := { gnbDuConfigurationUpdateAcknowledgeExample with facts := [{ what := "the update of the information of the F1-C interface instance is acknowledged", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeSaysWhatIsSo.watch : Watch gnbDuConfigurationUpdateAcknowledgeSaysWhatIsSo where read := sent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev gnbDuConfigurationUpdateAcknowledgeUse : Rule (Handled "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due gnbDuConfigurationUpdateAcknowledgeDuties ≠ []
  demands x := ∀ yes ∈ x.due gnbDuConfigurationUpdateAcknowledgeDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", gnbDuConfigurationUpdateAcknowledgeExample.ies, { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] }⟩
  broken := ⟨"gNB-DU", gnbDuConfigurationUpdateAcknowledgeExample.ies, { what := "uses the IE", ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeUse.watch : Watch gnbDuConfigurationUpdateAcknowledgeUse where read := handled "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- This message is sent for a GNB-DU CONFIGURATION UPDATE that the other node sent and that nothing has answered yet. -/
abbrev gnbDuConfigurationUpdateAcknowledgeAnswers : Rule (Reply "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.8"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "GNB-DU CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["GNB-DU CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeAnswers.watch : Watch gnbDuConfigurationUpdateAcknowledgeAnswers where read := answers "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" ["GNB-DU CONFIGURATION UPDATE"] ["GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-DU CONFIGURATION UPDATE FAILURE"]

/-! ## 9.2.1.9 GNB-DU CONFIGURATION UPDATE FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuConfigurationUpdateFailurePassage : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.9"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbDuConfigurationUpdateFailureExample
  broken := { gnbDuConfigurationUpdateFailureExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateFailurePassage.watch : Watch gnbDuConfigurationUpdateFailurePassage where read := sent "GNB-DU CONFIGURATION UPDATE FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuConfigurationUpdateFailureComposition : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.9"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := gnbDuConfigurationUpdateFailureTable.missing x.ies = [] ∧ gnbDuConfigurationUpdateFailureTable.outside x.ies = [] ∧ gnbDuConfigurationUpdateFailureTable.invalid x.ies = [] ∧ gnbDuConfigurationUpdateFailureTable.misassigned x.criticality = []
  respected := gnbDuConfigurationUpdateFailureExample
  broken := { gnbDuConfigurationUpdateFailureExample with ies := gnbDuConfigurationUpdateFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateFailureComposition.watch : Watch gnbDuConfigurationUpdateFailureComposition where read := sent "GNB-DU CONFIGURATION UPDATE FAILURE"

/-- What the message says is so for its sender. -/
abbrev gnbDuConfigurationUpdateFailureSaysWhatIsSo : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.9"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbDuConfigurationUpdateFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuConfigurationUpdateFailureMeanings, s.2 = s.1
  respected := gnbDuConfigurationUpdateFailureExample
  broken := { gnbDuConfigurationUpdateFailureExample with facts := [{ what := "the gNB-DU Configuration Update has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateFailureSaysWhatIsSo.watch : Watch gnbDuConfigurationUpdateFailureSaysWhatIsSo where read := sent "GNB-DU CONFIGURATION UPDATE FAILURE"

/-- This message is sent for a GNB-DU CONFIGURATION UPDATE that the other node sent and that nothing has answered yet. -/
abbrev gnbDuConfigurationUpdateFailureAnswers : Rule (Reply "GNB-DU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.9"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "GNB-DU CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["GNB-DU CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateFailureAnswers.watch : Watch gnbDuConfigurationUpdateFailureAnswers where read := answers "GNB-DU CONFIGURATION UPDATE FAILURE" ["GNB-DU CONFIGURATION UPDATE"] ["GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-DU CONFIGURATION UPDATE FAILURE"]

/-! ## 9.2.1.10 GNB-CU CONFIGURATION UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbCuConfigurationUpdatePassage : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbCuConfigurationUpdateExample
  broken := { gnbCuConfigurationUpdateExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdatePassage.watch : Watch gnbCuConfigurationUpdatePassage where read := sent "GNB-CU CONFIGURATION UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/23 in problems.json. -/
abbrev gnbCuConfigurationUpdateComposition : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.10"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := gnbCuConfigurationUpdateTable.missing x.ies = [] ∧ gnbCuConfigurationUpdateTable.outside x.ies = [] ∧ gnbCuConfigurationUpdateTable.invalid x.ies = [] ∧ gnbCuConfigurationUpdateTable.misassigned x.criticality = []
  respected := gnbCuConfigurationUpdateExample
  broken := { gnbCuConfigurationUpdateExample with ies := gnbCuConfigurationUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateComposition.watch : Watch gnbCuConfigurationUpdateComposition where read := sent "GNB-CU CONFIGURATION UPDATE"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev gnbCuConfigurationUpdateIesInTheirCase : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gnbCuConfigurationUpdateConditions, c.cases x ≠ []
  demands x := x.withheld gnbCuConfigurationUpdateConditions = [] ∧ x.uncalled gnbCuConfigurationUpdateConditions = []
  respected := gnbCuConfigurationUpdateExample
  broken := { gnbCuConfigurationUpdateExample with ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "Available PLMN List" 7]]], facts := [{ what := "more than 6 available PLMNs are to be signalled" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateIesInTheirCase.watch : Watch gnbCuConfigurationUpdateIesInTheirCase where read := sent "GNB-CU CONFIGURATION UPDATE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev gnbCuConfigurationUpdateContentAsSaid : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gnbCuConfigurationUpdateContents, c.cases x ≠ []
  demands x := x.misfilled gnbCuConfigurationUpdateContents = []
  respected := gnbCuConfigurationUpdateExample
  broken := { gnbCuConfigurationUpdateExample with ies := [num "Transaction ID" 7, list "Neighbour Cell Information List" [[num "NR CGI" 7, group "SBFD Frequency Configuration" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateContentAsSaid.watch : Watch gnbCuConfigurationUpdateContentAsSaid where read := sent "GNB-CU CONFIGURATION UPDATE"

/-- What the message says is so for its sender. -/
abbrev gnbCuConfigurationUpdateSaysWhatIsSo : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbCuConfigurationUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbCuConfigurationUpdateMeanings, s.2 = s.1
  respected := gnbCuConfigurationUpdateExample
  broken := { gnbCuConfigurationUpdateExample with facts := [{ what := "these are the cells to activate or to modify", yes := false, ie := ["Cells to be Activated List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateSaysWhatIsSo.watch : Watch gnbCuConfigurationUpdateSaysWhatIsSo where read := sent "GNB-CU CONFIGURATION UPDATE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev gnbCuConfigurationUpdateUse : Rule (Handled "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due gnbCuConfigurationUpdateDuties ≠ []
  demands x := ∀ yes ∈ x.due gnbCuConfigurationUpdateDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", gnbCuConfigurationUpdateExample.ies, { what := "uses the IE", yes := false, ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] }⟩
  broken := ⟨"gNB-DU", gnbCuConfigurationUpdateExample.ies, { what := "uses the IE", ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateUse.watch : Watch gnbCuConfigurationUpdateUse where read := handled "GNB-CU CONFIGURATION UPDATE"

/-! ## 9.2.1.11 GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbCuConfigurationUpdateAcknowledgePassage : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbCuConfigurationUpdateAcknowledgeExample
  broken := { gnbCuConfigurationUpdateAcknowledgeExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgePassage.watch : Watch gnbCuConfigurationUpdateAcknowledgePassage where read := sent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbCuConfigurationUpdateAcknowledgeComposition : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := gnbCuConfigurationUpdateAcknowledgeTable.missing x.ies = [] ∧ gnbCuConfigurationUpdateAcknowledgeTable.outside x.ies = [] ∧ gnbCuConfigurationUpdateAcknowledgeTable.invalid x.ies = [] ∧ gnbCuConfigurationUpdateAcknowledgeTable.misassigned x.criticality = []
  respected := gnbCuConfigurationUpdateAcknowledgeExample
  broken := { gnbCuConfigurationUpdateAcknowledgeExample with ies := gnbCuConfigurationUpdateAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgeComposition.watch : Watch gnbCuConfigurationUpdateAcknowledgeComposition where read := sent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev gnbCuConfigurationUpdateAcknowledgeSaysWhatIsSo : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbCuConfigurationUpdateAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbCuConfigurationUpdateAcknowledgeMeanings, s.2 = s.1
  respected := gnbCuConfigurationUpdateAcknowledgeExample
  broken := { gnbCuConfigurationUpdateAcknowledgeExample with facts := [{ what := "the update of the information of the F1-C interface instance is acknowledged", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgeSaysWhatIsSo.watch : Watch gnbCuConfigurationUpdateAcknowledgeSaysWhatIsSo where read := sent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- This message is sent for a GNB-CU CONFIGURATION UPDATE that the other node sent and that nothing has answered yet. -/
abbrev gnbCuConfigurationUpdateAcknowledgeAnswers : Rule (Reply "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "9.2.1.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "GNB-CU CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["GNB-CU CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgeAnswers.watch : Watch gnbCuConfigurationUpdateAcknowledgeAnswers where read := answers "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" ["GNB-CU CONFIGURATION UPDATE"] ["GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-CU CONFIGURATION UPDATE FAILURE"]

/-! ## 9.2.1.12 GNB-CU CONFIGURATION UPDATE FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbCuConfigurationUpdateFailurePassage : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbCuConfigurationUpdateFailureExample
  broken := { gnbCuConfigurationUpdateFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateFailurePassage.watch : Watch gnbCuConfigurationUpdateFailurePassage where read := sent "GNB-CU CONFIGURATION UPDATE FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbCuConfigurationUpdateFailureComposition : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := gnbCuConfigurationUpdateFailureTable.missing x.ies = [] ∧ gnbCuConfigurationUpdateFailureTable.outside x.ies = [] ∧ gnbCuConfigurationUpdateFailureTable.invalid x.ies = [] ∧ gnbCuConfigurationUpdateFailureTable.misassigned x.criticality = []
  respected := gnbCuConfigurationUpdateFailureExample
  broken := { gnbCuConfigurationUpdateFailureExample with ies := gnbCuConfigurationUpdateFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateFailureComposition.watch : Watch gnbCuConfigurationUpdateFailureComposition where read := sent "GNB-CU CONFIGURATION UPDATE FAILURE"

/-- What the message says is so for its sender. -/
abbrev gnbCuConfigurationUpdateFailureSaysWhatIsSo : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbCuConfigurationUpdateFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbCuConfigurationUpdateFailureMeanings, s.2 = s.1
  respected := gnbCuConfigurationUpdateFailureExample
  broken := { gnbCuConfigurationUpdateFailureExample with facts := [{ what := "the gNB-CU Configuration Update has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateFailureSaysWhatIsSo.watch : Watch gnbCuConfigurationUpdateFailureSaysWhatIsSo where read := sent "GNB-CU CONFIGURATION UPDATE FAILURE"

/-- This message is sent for a GNB-CU CONFIGURATION UPDATE that the other node sent and that nothing has answered yet. -/
abbrev gnbCuConfigurationUpdateFailureAnswers : Rule (Reply "GNB-CU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "9.2.1.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "GNB-CU CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["GNB-CU CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateFailureAnswers.watch : Watch gnbCuConfigurationUpdateFailureAnswers where read := answers "GNB-CU CONFIGURATION UPDATE FAILURE" ["GNB-CU CONFIGURATION UPDATE"] ["GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-CU CONFIGURATION UPDATE FAILURE"]

end FiveG.F1ap
