import FiveG.F1ap.DistributionTables

/-! F1AP, the multicast distribution and its notifications: the rules of 38.473 9.2.14.10 to 9.2.14.20. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.14.10 MULTICAST DISTRIBUTION SETUP REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastDistributionSetupRequestPassage : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastDistributionSetupRequestExample
  broken := { multicastDistributionSetupRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestPassage.watch : Watch multicastDistributionSetupRequestPassage where read := sent "MULTICAST DISTRIBUTION SETUP REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastDistributionSetupRequestComposition : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastDistributionSetupRequestTable.missing x.ies = [] ∧ multicastDistributionSetupRequestTable.outside x.ies = [] ∧ multicastDistributionSetupRequestTable.invalid x.ies = [] ∧ multicastDistributionSetupRequestTable.misassigned x.criticality = []
  respected := multicastDistributionSetupRequestExample
  broken := { multicastDistributionSetupRequestExample with ies := multicastDistributionSetupRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestComposition.watch : Watch multicastDistributionSetupRequestComposition where read := sent "MULTICAST DISTRIBUTION SETUP REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev multicastDistributionSetupRequestIesInTheirCase : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ multicastDistributionSetupRequestConditions, c.cases x ≠ []
  demands x := x.withheld multicastDistributionSetupRequestConditions = [] ∧ x.uncalled multicastDistributionSetupRequestConditions = []
  respected := multicastDistributionSetupRequestExample
  broken := { multicastDistributionSetupRequestExample with ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, group "MBS Multicast F1-U Context Descriptor" [word "MC F1-U Context usage" "ptp forwarding"], list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestIesInTheirCase.watch : Watch multicastDistributionSetupRequestIesInTheirCase where read := sent "MULTICAST DISTRIBUTION SETUP REQUEST"

/-- What the message says is so for its sender. -/
abbrev multicastDistributionSetupRequestSaysWhatIsSo : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastDistributionSetupRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastDistributionSetupRequestMeanings, s.2 = s.1
  respected := multicastDistributionSetupRequestExample
  broken := { multicastDistributionSetupRequestExample with facts := [{ what := "it is the endpoint of the gNB-DU for the F1-U transport bearer", yes := false, ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestSaysWhatIsSo.watch : Watch multicastDistributionSetupRequestSaysWhatIsSo where read := sent "MULTICAST DISTRIBUTION SETUP REQUEST"

/-! ## 9.2.14.11 MULTICAST DISTRIBUTION SETUP RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastDistributionSetupResponsePassage : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastDistributionSetupResponseExample
  broken := { multicastDistributionSetupResponseExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupResponsePassage.watch : Watch multicastDistributionSetupResponsePassage where read := sent "MULTICAST DISTRIBUTION SETUP RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastDistributionSetupResponseComposition : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastDistributionSetupResponseTable.missing x.ies = [] ∧ multicastDistributionSetupResponseTable.outside x.ies = [] ∧ multicastDistributionSetupResponseTable.invalid x.ies = [] ∧ multicastDistributionSetupResponseTable.misassigned x.criticality = []
  respected := multicastDistributionSetupResponseExample
  broken := { multicastDistributionSetupResponseExample with ies := multicastDistributionSetupResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupResponseComposition.watch : Watch multicastDistributionSetupResponseComposition where read := sent "MULTICAST DISTRIBUTION SETUP RESPONSE"

/-- What the message says is so for its sender. -/
abbrev multicastDistributionSetupResponseSaysWhatIsSo : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastDistributionSetupResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastDistributionSetupResponseMeanings, s.2 = s.1
  respected := multicastDistributionSetupResponseExample
  broken := { multicastDistributionSetupResponseExample with facts := [{ what := "the Multicast F1-U Context is set up", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupResponseSaysWhatIsSo.watch : Watch multicastDistributionSetupResponseSaysWhatIsSo where read := sent "MULTICAST DISTRIBUTION SETUP RESPONSE"

/-- This message is sent for a MULTICAST DISTRIBUTION SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastDistributionSetupResponseAnswers : Rule (Reply "MULTICAST DISTRIBUTION SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "MULTICAST DISTRIBUTION SETUP REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST DISTRIBUTION SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupResponseAnswers.watch : Watch multicastDistributionSetupResponseAnswers where read := answers "MULTICAST DISTRIBUTION SETUP RESPONSE" ["MULTICAST DISTRIBUTION SETUP REQUEST"] ["MULTICAST DISTRIBUTION SETUP RESPONSE", "MULTICAST DISTRIBUTION SETUP FAILURE"]

/-! ## 9.2.14.12 MULTICAST DISTRIBUTION SETUP FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastDistributionSetupFailurePassage : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.12"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastDistributionSetupFailureExample
  broken := { multicastDistributionSetupFailureExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupFailurePassage.watch : Watch multicastDistributionSetupFailurePassage where read := sent "MULTICAST DISTRIBUTION SETUP FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastDistributionSetupFailureComposition : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.12"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastDistributionSetupFailureTable.missing x.ies = [] ∧ multicastDistributionSetupFailureTable.outside x.ies = [] ∧ multicastDistributionSetupFailureTable.invalid x.ies = [] ∧ multicastDistributionSetupFailureTable.misassigned x.criticality = []
  respected := multicastDistributionSetupFailureExample
  broken := { multicastDistributionSetupFailureExample with ies := multicastDistributionSetupFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupFailureComposition.watch : Watch multicastDistributionSetupFailureComposition where read := sent "MULTICAST DISTRIBUTION SETUP FAILURE"

/-- What the message says is so for its sender. -/
abbrev multicastDistributionSetupFailureSaysWhatIsSo : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.12"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastDistributionSetupFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastDistributionSetupFailureMeanings, s.2 = s.1
  respected := multicastDistributionSetupFailureExample
  broken := { multicastDistributionSetupFailureExample with facts := [{ what := "the setup of the Multicast F1-U Context was unsuccessful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupFailureSaysWhatIsSo.watch : Watch multicastDistributionSetupFailureSaysWhatIsSo where read := sent "MULTICAST DISTRIBUTION SETUP FAILURE"

/-- This message is sent for a MULTICAST DISTRIBUTION SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastDistributionSetupFailureAnswers : Rule (Reply "MULTICAST DISTRIBUTION SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.12"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "MULTICAST DISTRIBUTION SETUP REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST DISTRIBUTION SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupFailureAnswers.watch : Watch multicastDistributionSetupFailureAnswers where read := answers "MULTICAST DISTRIBUTION SETUP FAILURE" ["MULTICAST DISTRIBUTION SETUP REQUEST"] ["MULTICAST DISTRIBUTION SETUP RESPONSE", "MULTICAST DISTRIBUTION SETUP FAILURE"]

/-! ## 9.2.14.13 MULTICAST DISTRIBUTION RELEASE COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastDistributionReleaseCommandPassage : Rule (MessageSent "MULTICAST DISTRIBUTION RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.14.13"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastDistributionReleaseCommandExample
  broken := { multicastDistributionReleaseCommandExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCommandPassage.watch : Watch multicastDistributionReleaseCommandPassage where read := sent "MULTICAST DISTRIBUTION RELEASE COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastDistributionReleaseCommandComposition : Rule (MessageSent "MULTICAST DISTRIBUTION RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.14.13"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastDistributionReleaseCommandTable.missing x.ies = [] ∧ multicastDistributionReleaseCommandTable.outside x.ies = [] ∧ multicastDistributionReleaseCommandTable.invalid x.ies = [] ∧ multicastDistributionReleaseCommandTable.misassigned x.criticality = []
  respected := multicastDistributionReleaseCommandExample
  broken := { multicastDistributionReleaseCommandExample with ies := multicastDistributionReleaseCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCommandComposition.watch : Watch multicastDistributionReleaseCommandComposition where read := sent "MULTICAST DISTRIBUTION RELEASE COMMAND"

/-! ## 9.2.14.14 MULTICAST DISTRIBUTION RELEASE COMPLETE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastDistributionReleaseCompletePassage : Rule (MessageSent "MULTICAST DISTRIBUTION RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.14"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastDistributionReleaseCompleteExample
  broken := { multicastDistributionReleaseCompleteExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCompletePassage.watch : Watch multicastDistributionReleaseCompletePassage where read := sent "MULTICAST DISTRIBUTION RELEASE COMPLETE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastDistributionReleaseCompleteComposition : Rule (MessageSent "MULTICAST DISTRIBUTION RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.14"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastDistributionReleaseCompleteTable.missing x.ies = [] ∧ multicastDistributionReleaseCompleteTable.outside x.ies = [] ∧ multicastDistributionReleaseCompleteTable.invalid x.ies = [] ∧ multicastDistributionReleaseCompleteTable.misassigned x.criticality = []
  respected := multicastDistributionReleaseCompleteExample
  broken := { multicastDistributionReleaseCompleteExample with ies := multicastDistributionReleaseCompleteExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCompleteComposition.watch : Watch multicastDistributionReleaseCompleteComposition where read := sent "MULTICAST DISTRIBUTION RELEASE COMPLETE"

/-- What the message says is so for its sender. -/
abbrev multicastDistributionReleaseCompleteSaysWhatIsSo : Rule (MessageSent "MULTICAST DISTRIBUTION RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.14"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastDistributionReleaseCompleteMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastDistributionReleaseCompleteMeanings, s.2 = s.1
  respected := multicastDistributionReleaseCompleteExample
  broken := { multicastDistributionReleaseCompleteExample with facts := [{ what := "the Multicast F1-U Context is released", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCompleteSaysWhatIsSo.watch : Watch multicastDistributionReleaseCompleteSaysWhatIsSo where read := sent "MULTICAST DISTRIBUTION RELEASE COMPLETE"

/-- This message is sent for a MULTICAST DISTRIBUTION RELEASE COMMAND that the other node sent and that nothing has answered yet. -/
abbrev multicastDistributionReleaseCompleteAnswers : Rule (Reply "MULTICAST DISTRIBUTION RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.14"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "MULTICAST DISTRIBUTION RELEASE COMMAND" ∈ x.asked
  respected := ⟨["MULTICAST DISTRIBUTION RELEASE COMMAND"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCompleteAnswers.watch : Watch multicastDistributionReleaseCompleteAnswers where read := answers "MULTICAST DISTRIBUTION RELEASE COMPLETE" ["MULTICAST DISTRIBUTION RELEASE COMMAND"] ["MULTICAST DISTRIBUTION RELEASE COMPLETE"]

/-! ## 9.2.14.15 MULTICAST CONTEXT NOTIFICATION INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextNotificationIndicationPassage : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION INDICATION") where
  sources := [⟨"38.473", "9.2.14.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextNotificationIndicationExample
  broken := { multicastContextNotificationIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationIndicationPassage.watch : Watch multicastContextNotificationIndicationPassage where read := sent "MULTICAST CONTEXT NOTIFICATION INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextNotificationIndicationComposition : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION INDICATION") where
  sources := [⟨"38.473", "9.2.14.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastContextNotificationIndicationTable.missing x.ies = [] ∧ multicastContextNotificationIndicationTable.outside x.ies = [] ∧ multicastContextNotificationIndicationTable.invalid x.ies = [] ∧ multicastContextNotificationIndicationTable.misassigned x.criticality = []
  respected := multicastContextNotificationIndicationExample
  broken := { multicastContextNotificationIndicationExample with ies := multicastContextNotificationIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationIndicationComposition.watch : Watch multicastContextNotificationIndicationComposition where read := sent "MULTICAST CONTEXT NOTIFICATION INDICATION"

/-- What the message says is so for its sender. -/
abbrev multicastContextNotificationIndicationSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION INDICATION") where
  sources := [⟨"38.473", "9.2.14.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastContextNotificationIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextNotificationIndicationMeanings, s.2 = s.1
  respected := multicastContextNotificationIndicationExample
  broken := { multicastContextNotificationIndicationExample with facts := [{ what := "the multicast context has changed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationIndicationSaysWhatIsSo.watch : Watch multicastContextNotificationIndicationSaysWhatIsSo where read := sent "MULTICAST CONTEXT NOTIFICATION INDICATION"

/-! ## 9.2.14.16 MULTICAST CONTEXT NOTIFICATION CONFIRM -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextNotificationConfirmPassage : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.14.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextNotificationConfirmExample
  broken := { multicastContextNotificationConfirmExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationConfirmPassage.watch : Watch multicastContextNotificationConfirmPassage where read := sent "MULTICAST CONTEXT NOTIFICATION CONFIRM"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextNotificationConfirmComposition : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.14.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastContextNotificationConfirmTable.missing x.ies = [] ∧ multicastContextNotificationConfirmTable.outside x.ies = [] ∧ multicastContextNotificationConfirmTable.invalid x.ies = [] ∧ multicastContextNotificationConfirmTable.misassigned x.criticality = []
  respected := multicastContextNotificationConfirmExample
  broken := { multicastContextNotificationConfirmExample with ies := multicastContextNotificationConfirmExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationConfirmComposition.watch : Watch multicastContextNotificationConfirmComposition where read := sent "MULTICAST CONTEXT NOTIFICATION CONFIRM"

/-- What the message says is so for its sender. -/
abbrev multicastContextNotificationConfirmSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.14.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastContextNotificationConfirmMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextNotificationConfirmMeanings, s.2 = s.1
  respected := multicastContextNotificationConfirmExample
  broken := { multicastContextNotificationConfirmExample with facts := [{ what := "the functions asked for are executed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationConfirmSaysWhatIsSo.watch : Watch multicastContextNotificationConfirmSaysWhatIsSo where read := sent "MULTICAST CONTEXT NOTIFICATION CONFIRM"

/-- This message is sent for a MULTICAST CONTEXT NOTIFICATION INDICATION that the other node sent and that nothing has answered yet. -/
abbrev multicastContextNotificationConfirmAnswers : Rule (Reply "MULTICAST CONTEXT NOTIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.14.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "MULTICAST CONTEXT NOTIFICATION INDICATION" ∈ x.asked
  respected := ⟨["MULTICAST CONTEXT NOTIFICATION INDICATION"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationConfirmAnswers.watch : Watch multicastContextNotificationConfirmAnswers where read := answers "MULTICAST CONTEXT NOTIFICATION CONFIRM" ["MULTICAST CONTEXT NOTIFICATION INDICATION"] ["MULTICAST CONTEXT NOTIFICATION CONFIRM", "MULTICAST CONTEXT NOTIFICATION REFUSE"]

/-! ## 9.2.14.17 MULTICAST CONTEXT NOTIFICATION REFUSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextNotificationRefusePassage : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextNotificationRefuseExample
  broken := { multicastContextNotificationRefuseExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationRefusePassage.watch : Watch multicastContextNotificationRefusePassage where read := sent "MULTICAST CONTEXT NOTIFICATION REFUSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextNotificationRefuseComposition : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastContextNotificationRefuseTable.missing x.ies = [] ∧ multicastContextNotificationRefuseTable.outside x.ies = [] ∧ multicastContextNotificationRefuseTable.invalid x.ies = [] ∧ multicastContextNotificationRefuseTable.misassigned x.criticality = []
  respected := multicastContextNotificationRefuseExample
  broken := { multicastContextNotificationRefuseExample with ies := multicastContextNotificationRefuseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationRefuseComposition.watch : Watch multicastContextNotificationRefuseComposition where read := sent "MULTICAST CONTEXT NOTIFICATION REFUSE"

/-- What the message says is so for its sender. -/
abbrev multicastContextNotificationRefuseSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastContextNotificationRefuseMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextNotificationRefuseMeanings, s.2 = s.1
  respected := multicastContextNotificationRefuseExample
  broken := { multicastContextNotificationRefuseExample with facts := [{ what := "the execution of the functions asked for was not successful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationRefuseSaysWhatIsSo.watch : Watch multicastContextNotificationRefuseSaysWhatIsSo where read := sent "MULTICAST CONTEXT NOTIFICATION REFUSE"

/-- This message is sent for a MULTICAST CONTEXT NOTIFICATION INDICATION that the other node sent and that nothing has answered yet. -/
abbrev multicastContextNotificationRefuseAnswers : Rule (Reply "MULTICAST CONTEXT NOTIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "MULTICAST CONTEXT NOTIFICATION INDICATION" ∈ x.asked
  respected := ⟨["MULTICAST CONTEXT NOTIFICATION INDICATION"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationRefuseAnswers.watch : Watch multicastContextNotificationRefuseAnswers where read := answers "MULTICAST CONTEXT NOTIFICATION REFUSE" ["MULTICAST CONTEXT NOTIFICATION INDICATION"] ["MULTICAST CONTEXT NOTIFICATION CONFIRM", "MULTICAST CONTEXT NOTIFICATION REFUSE"]

/-! ## 9.2.14.18 MULTICAST COMMON CONFIGURATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastCommonConfigurationRequestPassage : Rule (MessageSent "MULTICAST COMMON CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "9.2.14.18"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastCommonConfigurationRequestExample
  broken := { multicastCommonConfigurationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRequestPassage.watch : Watch multicastCommonConfigurationRequestPassage where read := sent "MULTICAST COMMON CONFIGURATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastCommonConfigurationRequestComposition : Rule (MessageSent "MULTICAST COMMON CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "9.2.14.18"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastCommonConfigurationRequestTable.missing x.ies = [] ∧ multicastCommonConfigurationRequestTable.outside x.ies = [] ∧ multicastCommonConfigurationRequestTable.invalid x.ies = [] ∧ multicastCommonConfigurationRequestTable.misassigned x.criticality = []
  respected := multicastCommonConfigurationRequestExample
  broken := { multicastCommonConfigurationRequestExample with ies := multicastCommonConfigurationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRequestComposition.watch : Watch multicastCommonConfigurationRequestComposition where read := sent "MULTICAST COMMON CONFIGURATION REQUEST"

/-! ## 9.2.14.19 MULTICAST COMMON CONFIGURATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastCommonConfigurationResponsePassage : Rule (MessageSent "MULTICAST COMMON CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.19"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastCommonConfigurationResponseExample
  broken := { multicastCommonConfigurationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationResponsePassage.watch : Watch multicastCommonConfigurationResponsePassage where read := sent "MULTICAST COMMON CONFIGURATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastCommonConfigurationResponseComposition : Rule (MessageSent "MULTICAST COMMON CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.19"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastCommonConfigurationResponseTable.missing x.ies = [] ∧ multicastCommonConfigurationResponseTable.outside x.ies = [] ∧ multicastCommonConfigurationResponseTable.invalid x.ies = [] ∧ multicastCommonConfigurationResponseTable.misassigned x.criticality = []
  respected := multicastCommonConfigurationResponseExample
  broken := { multicastCommonConfigurationResponseExample with ies := multicastCommonConfigurationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationResponseComposition.watch : Watch multicastCommonConfigurationResponseComposition where read := sent "MULTICAST COMMON CONFIGURATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev multicastCommonConfigurationResponseSaysWhatIsSo : Rule (MessageSent "MULTICAST COMMON CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.19"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastCommonConfigurationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastCommonConfigurationResponseMeanings, s.2 = s.1
  respected := multicastCommonConfigurationResponseExample
  broken := { multicastCommonConfigurationResponseExample with facts := [{ what := "the functions asked for are executed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationResponseSaysWhatIsSo.watch : Watch multicastCommonConfigurationResponseSaysWhatIsSo where read := sent "MULTICAST COMMON CONFIGURATION RESPONSE"

/-- This message is sent for a MULTICAST COMMON CONFIGURATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastCommonConfigurationResponseAnswers : Rule (Reply "MULTICAST COMMON CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.19"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MULTICAST COMMON CONFIGURATION REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST COMMON CONFIGURATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationResponseAnswers.watch : Watch multicastCommonConfigurationResponseAnswers where read := answers "MULTICAST COMMON CONFIGURATION RESPONSE" ["MULTICAST COMMON CONFIGURATION REQUEST"] ["MULTICAST COMMON CONFIGURATION RESPONSE", "MULTICAST COMMON CONFIGURATION REFUSE"]

/-! ## 9.2.14.20 MULTICAST COMMON CONFIGURATION REFUSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastCommonConfigurationRefusePassage : Rule (MessageSent "MULTICAST COMMON CONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastCommonConfigurationRefuseExample
  broken := { multicastCommonConfigurationRefuseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRefusePassage.watch : Watch multicastCommonConfigurationRefusePassage where read := sent "MULTICAST COMMON CONFIGURATION REFUSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastCommonConfigurationRefuseComposition : Rule (MessageSent "MULTICAST COMMON CONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastCommonConfigurationRefuseTable.missing x.ies = [] ∧ multicastCommonConfigurationRefuseTable.outside x.ies = [] ∧ multicastCommonConfigurationRefuseTable.invalid x.ies = [] ∧ multicastCommonConfigurationRefuseTable.misassigned x.criticality = []
  respected := multicastCommonConfigurationRefuseExample
  broken := { multicastCommonConfigurationRefuseExample with ies := multicastCommonConfigurationRefuseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRefuseComposition.watch : Watch multicastCommonConfigurationRefuseComposition where read := sent "MULTICAST COMMON CONFIGURATION REFUSE"

/-- What the message says is so for its sender. -/
abbrev multicastCommonConfigurationRefuseSaysWhatIsSo : Rule (MessageSent "MULTICAST COMMON CONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastCommonConfigurationRefuseMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastCommonConfigurationRefuseMeanings, s.2 = s.1
  respected := multicastCommonConfigurationRefuseExample
  broken := { multicastCommonConfigurationRefuseExample with facts := [{ what := "the execution of the functions asked for was not successful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRefuseSaysWhatIsSo.watch : Watch multicastCommonConfigurationRefuseSaysWhatIsSo where read := sent "MULTICAST COMMON CONFIGURATION REFUSE"

/-- This message is sent for a MULTICAST COMMON CONFIGURATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastCommonConfigurationRefuseAnswers : Rule (Reply "MULTICAST COMMON CONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.14.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MULTICAST COMMON CONFIGURATION REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST COMMON CONFIGURATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRefuseAnswers.watch : Watch multicastCommonConfigurationRefuseAnswers where read := answers "MULTICAST COMMON CONFIGURATION REFUSE" ["MULTICAST COMMON CONFIGURATION REQUEST"] ["MULTICAST COMMON CONFIGURATION RESPONSE", "MULTICAST COMMON CONFIGURATION REFUSE"]

end FiveG.F1ap
