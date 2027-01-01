import FiveG.F1ap.SrsPositioningTables

/-! F1AP, SRS for positioning: the rules of 38.473 9.2.12.13 to 9.2.12.19. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.12.13 POSITIONING INFORMATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningInformationRequestPassage : Rule (MessageSent "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningInformationRequestExample
  broken := { positioningInformationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestPassage.watch : Watch positioningInformationRequestPassage where read := sent "POSITIONING INFORMATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningInformationRequestComposition : Rule (MessageSent "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningInformationRequestTable.missing x.ies = [] ∧ positioningInformationRequestTable.outside x.ies = [] ∧ positioningInformationRequestTable.invalid x.ies = [] ∧ positioningInformationRequestTable.misassigned x.criticality = []
  respected := positioningInformationRequestExample
  broken := { positioningInformationRequestExample with ies := positioningInformationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestComposition.watch : Watch positioningInformationRequestComposition where read := sent "POSITIONING INFORMATION REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev positioningInformationRequestIesInTheirCase : Rule (MessageSent "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ positioningInformationRequestConditions, c.cases x ≠ []
  demands x := x.withheld positioningInformationRequestConditions = [] ∧ x.uncalled positioningInformationRequestConditions = []
  respected := positioningInformationRequestExample
  broken := { positioningInformationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "SRS Positioning INACTIVE Query Indication" "true"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestIesInTheirCase.watch : Watch positioningInformationRequestIesInTheirCase where read := sent "POSITIONING INFORMATION REQUEST"

/-! ## 9.2.12.14 POSITIONING INFORMATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningInformationResponsePassage : Rule (MessageSent "POSITIONING INFORMATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningInformationResponseExample
  broken := { positioningInformationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationResponsePassage.watch : Watch positioningInformationResponsePassage where read := sent "POSITIONING INFORMATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningInformationResponseComposition : Rule (MessageSent "POSITIONING INFORMATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningInformationResponseTable.missing x.ies = [] ∧ positioningInformationResponseTable.outside x.ies = [] ∧ positioningInformationResponseTable.invalid x.ies = [] ∧ positioningInformationResponseTable.misassigned x.criticality = []
  respected := positioningInformationResponseExample
  broken := { positioningInformationResponseExample with ies := positioningInformationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationResponseComposition.watch : Watch positioningInformationResponseComposition where read := sent "POSITIONING INFORMATION RESPONSE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev positioningInformationResponseContentAsSaid : Rule (MessageSent "POSITIONING INFORMATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ positioningInformationResponseContents, c.cases x ≠ []
  demands x := x.misfilled positioningInformationResponseContents = []
  respected := positioningInformationResponseExample
  broken := { positioningInformationResponseExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "SRS-PosRRC-InactiveConfig" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationResponseContentAsSaid.watch : Watch positioningInformationResponseContentAsSaid where read := sent "POSITIONING INFORMATION RESPONSE"

/-! ## 9.2.12.15 POSITIONING INFORMATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningInformationFailurePassage : Rule (MessageSent "POSITIONING INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningInformationFailureExample
  broken := { positioningInformationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationFailurePassage.watch : Watch positioningInformationFailurePassage where read := sent "POSITIONING INFORMATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningInformationFailureComposition : Rule (MessageSent "POSITIONING INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningInformationFailureTable.missing x.ies = [] ∧ positioningInformationFailureTable.outside x.ies = [] ∧ positioningInformationFailureTable.invalid x.ies = [] ∧ positioningInformationFailureTable.misassigned x.criticality = []
  respected := positioningInformationFailureExample
  broken := { positioningInformationFailureExample with ies := positioningInformationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationFailureComposition.watch : Watch positioningInformationFailureComposition where read := sent "POSITIONING INFORMATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev positioningInformationFailureSaysWhatIsSo : Rule (MessageSent "POSITIONING INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningInformationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningInformationFailureMeanings, s.2 = s.1
  respected := positioningInformationFailureExample
  broken := { positioningInformationFailureExample with facts := [{ what := "no SRS transmission could be configured for the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationFailureSaysWhatIsSo.watch : Watch positioningInformationFailureSaysWhatIsSo where read := sent "POSITIONING INFORMATION FAILURE"

/-- This message is sent for a POSITIONING INFORMATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev positioningInformationFailureAnswers : Rule (Reply "POSITIONING INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "POSITIONING INFORMATION REQUEST" ∈ x.asked
  respected := ⟨["POSITIONING INFORMATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationFailureAnswers.watch : Watch positioningInformationFailureAnswers where read := answers "POSITIONING INFORMATION FAILURE" ["POSITIONING INFORMATION REQUEST"] ["POSITIONING INFORMATION RESPONSE", "POSITIONING INFORMATION FAILURE"]

/-! ## 9.2.12.16 POSITIONING ACTIVATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningActivationRequestPassage : Rule (MessageSent "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningActivationRequestExample
  broken := { positioningActivationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestPassage.watch : Watch positioningActivationRequestPassage where read := sent "POSITIONING ACTIVATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningActivationRequestComposition : Rule (MessageSent "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningActivationRequestTable.missing x.ies = [] ∧ positioningActivationRequestTable.outside x.ies = [] ∧ positioningActivationRequestTable.invalid x.ies = [] ∧ positioningActivationRequestTable.misassigned x.criticality = []
  respected := positioningActivationRequestExample
  broken := { positioningActivationRequestExample with ies := positioningActivationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestComposition.watch : Watch positioningActivationRequestComposition where read := sent "POSITIONING ACTIVATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev positioningActivationRequestSaysWhatIsSo : Rule (MessageSent "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningActivationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningActivationRequestMeanings, s.2 = s.1
  respected := positioningActivationRequestExample
  broken := { positioningActivationRequestExample with facts := [{ what := "the SRS activation is asked to start at this time", yes := false, ie := ["Activation Time"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestSaysWhatIsSo.watch : Watch positioningActivationRequestSaysWhatIsSo where read := sent "POSITIONING ACTIVATION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev positioningActivationRequestUse : Rule (Handled "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.16"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due positioningActivationRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due positioningActivationRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", positioningActivationRequestExample.ies, { what := "uses the IE", yes := false, ie := ["Semi-persistent", "SRS Resource Set ID"] }⟩
  broken := ⟨"gNB-DU", positioningActivationRequestExample.ies, { what := "uses the IE", ie := ["Semi-persistent", "SRS Resource Set ID"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestUse.watch : Watch positioningActivationRequestUse where read := handled "POSITIONING ACTIVATION REQUEST"

/-! ## 9.2.12.17 POSITIONING ACTIVATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningActivationResponsePassage : Rule (MessageSent "POSITIONING ACTIVATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.17"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningActivationResponseExample
  broken := { positioningActivationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationResponsePassage.watch : Watch positioningActivationResponsePassage where read := sent "POSITIONING ACTIVATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningActivationResponseComposition : Rule (MessageSent "POSITIONING ACTIVATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.17"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningActivationResponseTable.missing x.ies = [] ∧ positioningActivationResponseTable.outside x.ies = [] ∧ positioningActivationResponseTable.invalid x.ies = [] ∧ positioningActivationResponseTable.misassigned x.criticality = []
  respected := positioningActivationResponseExample
  broken := { positioningActivationResponseExample with ies := positioningActivationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationResponseComposition.watch : Watch positioningActivationResponseComposition where read := sent "POSITIONING ACTIVATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev positioningActivationResponseSaysWhatIsSo : Rule (MessageSent "POSITIONING ACTIVATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.17"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningActivationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningActivationResponseMeanings, s.2 = s.1
  respected := positioningActivationResponseExample
  broken := { positioningActivationResponseExample with facts := [{ what := "the UL SRS is activated in the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationResponseSaysWhatIsSo.watch : Watch positioningActivationResponseSaysWhatIsSo where read := sent "POSITIONING ACTIVATION RESPONSE"

/-- This message is sent for a POSITIONING ACTIVATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev positioningActivationResponseAnswers : Rule (Reply "POSITIONING ACTIVATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.17"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "POSITIONING ACTIVATION REQUEST" ∈ x.asked
  respected := ⟨["POSITIONING ACTIVATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationResponseAnswers.watch : Watch positioningActivationResponseAnswers where read := answers "POSITIONING ACTIVATION RESPONSE" ["POSITIONING ACTIVATION REQUEST"] ["POSITIONING ACTIVATION RESPONSE", "POSITIONING ACTIVATION FAILURE"]

/-! ## 9.2.12.18 POSITIONING ACTIVATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningActivationFailurePassage : Rule (MessageSent "POSITIONING ACTIVATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningActivationFailureExample
  broken := { positioningActivationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationFailurePassage.watch : Watch positioningActivationFailurePassage where read := sent "POSITIONING ACTIVATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningActivationFailureComposition : Rule (MessageSent "POSITIONING ACTIVATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningActivationFailureTable.missing x.ies = [] ∧ positioningActivationFailureTable.outside x.ies = [] ∧ positioningActivationFailureTable.invalid x.ies = [] ∧ positioningActivationFailureTable.misassigned x.criticality = []
  respected := positioningActivationFailureExample
  broken := { positioningActivationFailureExample with ies := positioningActivationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationFailureComposition.watch : Watch positioningActivationFailureComposition where read := sent "POSITIONING ACTIVATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev positioningActivationFailureSaysWhatIsSo : Rule (MessageSent "POSITIONING ACTIVATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningActivationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningActivationFailureMeanings, s.2 = s.1
  respected := positioningActivationFailureExample
  broken := { positioningActivationFailureExample with facts := [{ what := "the activation of the UL SRS transmission in the UE was unsuccessful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationFailureSaysWhatIsSo.watch : Watch positioningActivationFailureSaysWhatIsSo where read := sent "POSITIONING ACTIVATION FAILURE"

/-- This message is sent for a POSITIONING ACTIVATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev positioningActivationFailureAnswers : Rule (Reply "POSITIONING ACTIVATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "POSITIONING ACTIVATION REQUEST" ∈ x.asked
  respected := ⟨["POSITIONING ACTIVATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationFailureAnswers.watch : Watch positioningActivationFailureAnswers where read := answers "POSITIONING ACTIVATION FAILURE" ["POSITIONING ACTIVATION REQUEST"] ["POSITIONING ACTIVATION RESPONSE", "POSITIONING ACTIVATION FAILURE"]

/-! ## 9.2.12.19 POSITIONING DEACTIVATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningDeactivationPassage : Rule (MessageSent "POSITIONING DEACTIVATION") where
  sources := [⟨"38.473", "9.2.12.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningDeactivationExample
  broken := { positioningDeactivationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningDeactivationPassage.watch : Watch positioningDeactivationPassage where read := sent "POSITIONING DEACTIVATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningDeactivationComposition : Rule (MessageSent "POSITIONING DEACTIVATION") where
  sources := [⟨"38.473", "9.2.12.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningDeactivationTable.missing x.ies = [] ∧ positioningDeactivationTable.outside x.ies = [] ∧ positioningDeactivationTable.invalid x.ies = [] ∧ positioningDeactivationTable.misassigned x.criticality = []
  respected := positioningDeactivationExample
  broken := { positioningDeactivationExample with ies := positioningDeactivationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningDeactivationComposition.watch : Watch positioningDeactivationComposition where read := sent "POSITIONING DEACTIVATION"

end FiveG.F1ap
