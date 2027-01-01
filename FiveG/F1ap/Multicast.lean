import FiveG.F1ap.MulticastTables

/-! F1AP, the MBS multicast context: the rules of 38.473 9.2.14.1 to 9.2.14.9. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.14.1 MULTICAST GROUP PAGING -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastGroupPagingPassage : Rule (MessageSent "MULTICAST GROUP PAGING") where
  sources := [⟨"38.473", "9.2.14.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastGroupPagingExample
  broken := { multicastGroupPagingExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGroupPagingPassage.watch : Watch multicastGroupPagingPassage where read := sent "MULTICAST GROUP PAGING"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastGroupPagingComposition : Rule (MessageSent "MULTICAST GROUP PAGING") where
  sources := [⟨"38.473", "9.2.14.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastGroupPagingTable.missing x.ies = [] ∧ multicastGroupPagingTable.outside x.ies = [] ∧ multicastGroupPagingTable.invalid x.ies = [] ∧ multicastGroupPagingTable.misassigned x.criticality = []
  respected := multicastGroupPagingExample
  broken := { multicastGroupPagingExample with ies := multicastGroupPagingExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGroupPagingComposition.watch : Watch multicastGroupPagingComposition where read := sent "MULTICAST GROUP PAGING"

/-- What the message says is so for its sender. -/
abbrev multicastGroupPagingSaysWhatIsSo : Rule (MessageSent "MULTICAST GROUP PAGING") where
  sources := [⟨"38.473", "9.2.14.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastGroupPagingMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastGroupPagingMeanings, s.2 = s.1
  respected := multicastGroupPagingExample
  broken := { multicastGroupPagingExample with facts := [{ what := "it says what the inactiveReceptionAllowed of TS 38.331 says", yes := false, ie := ["Indication for Multicast RRC_INACTIVE Reception"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGroupPagingSaysWhatIsSo.watch : Watch multicastGroupPagingSaysWhatIsSo where read := sent "MULTICAST GROUP PAGING"

/-! ## 9.2.14.2 MULTICAST CONTEXT SETUP REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextSetupRequestPassage : Rule (MessageSent "MULTICAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextSetupRequestExample
  broken := { multicastContextSetupRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupRequestPassage.watch : Watch multicastContextSetupRequestPassage where read := sent "MULTICAST CONTEXT SETUP REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextSetupRequestComposition : Rule (MessageSent "MULTICAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastContextSetupRequestTable.missing x.ies = [] ∧ multicastContextSetupRequestTable.outside x.ies = [] ∧ multicastContextSetupRequestTable.invalid x.ies = [] ∧ multicastContextSetupRequestTable.misassigned x.criticality = []
  respected := multicastContextSetupRequestExample
  broken := { multicastContextSetupRequestExample with ies := multicastContextSetupRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupRequestComposition.watch : Watch multicastContextSetupRequestComposition where read := sent "MULTICAST CONTEXT SETUP REQUEST"

/-! ## 9.2.14.3 MULTICAST CONTEXT SETUP RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextSetupResponsePassage : Rule (MessageSent "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextSetupResponseExample
  broken := { multicastContextSetupResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponsePassage.watch : Watch multicastContextSetupResponsePassage where read := sent "MULTICAST CONTEXT SETUP RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextSetupResponseComposition : Rule (MessageSent "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastContextSetupResponseTable.missing x.ies = [] ∧ multicastContextSetupResponseTable.outside x.ies = [] ∧ multicastContextSetupResponseTable.invalid x.ies = [] ∧ multicastContextSetupResponseTable.misassigned x.criticality = []
  respected := multicastContextSetupResponseExample
  broken := { multicastContextSetupResponseExample with ies := multicastContextSetupResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponseComposition.watch : Watch multicastContextSetupResponseComposition where read := sent "MULTICAST CONTEXT SETUP RESPONSE"

/-- What the message says is so for its sender. -/
abbrev multicastContextSetupResponseSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastContextSetupResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextSetupResponseMeanings, s.2 = s.1
  respected := multicastContextSetupResponseExample
  broken := { multicastContextSetupResponseExample with facts := [{ what := "the multicast context is set up", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponseSaysWhatIsSo.watch : Watch multicastContextSetupResponseSaysWhatIsSo where read := sent "MULTICAST CONTEXT SETUP RESPONSE"

/-- This message is sent for a MULTICAST CONTEXT SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastContextSetupResponseAnswers : Rule (Reply "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.14.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MULTICAST CONTEXT SETUP REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST CONTEXT SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponseAnswers.watch : Watch multicastContextSetupResponseAnswers where read := answers "MULTICAST CONTEXT SETUP RESPONSE" ["MULTICAST CONTEXT SETUP REQUEST"] ["MULTICAST CONTEXT SETUP RESPONSE", "MULTICAST CONTEXT SETUP FAILURE"]

/-! ## 9.2.14.4 MULTICAST CONTEXT SETUP FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextSetupFailurePassage : Rule (MessageSent "MULTICAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextSetupFailureExample
  broken := { multicastContextSetupFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupFailurePassage.watch : Watch multicastContextSetupFailurePassage where read := sent "MULTICAST CONTEXT SETUP FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextSetupFailureComposition : Rule (MessageSent "MULTICAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastContextSetupFailureTable.missing x.ies = [] ∧ multicastContextSetupFailureTable.outside x.ies = [] ∧ multicastContextSetupFailureTable.invalid x.ies = [] ∧ multicastContextSetupFailureTable.misassigned x.criticality = []
  respected := multicastContextSetupFailureExample
  broken := { multicastContextSetupFailureExample with ies := multicastContextSetupFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupFailureComposition.watch : Watch multicastContextSetupFailureComposition where read := sent "MULTICAST CONTEXT SETUP FAILURE"

/-- What the message says is so for its sender. -/
abbrev multicastContextSetupFailureSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastContextSetupFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextSetupFailureMeanings, s.2 = s.1
  respected := multicastContextSetupFailureExample
  broken := { multicastContextSetupFailureExample with facts := [{ what := "the setup of the multicast context was unsuccessful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupFailureSaysWhatIsSo.watch : Watch multicastContextSetupFailureSaysWhatIsSo where read := sent "MULTICAST CONTEXT SETUP FAILURE"

/-- This message is sent for a MULTICAST CONTEXT SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastContextSetupFailureAnswers : Rule (Reply "MULTICAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.14.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MULTICAST CONTEXT SETUP REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST CONTEXT SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupFailureAnswers.watch : Watch multicastContextSetupFailureAnswers where read := answers "MULTICAST CONTEXT SETUP FAILURE" ["MULTICAST CONTEXT SETUP REQUEST"] ["MULTICAST CONTEXT SETUP RESPONSE", "MULTICAST CONTEXT SETUP FAILURE"]

/-! ## 9.2.14.5 MULTICAST CONTEXT RELEASE COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextReleaseCommandPassage : Rule (MessageSent "MULTICAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.14.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextReleaseCommandExample
  broken := { multicastContextReleaseCommandExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCommandPassage.watch : Watch multicastContextReleaseCommandPassage where read := sent "MULTICAST CONTEXT RELEASE COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextReleaseCommandComposition : Rule (MessageSent "MULTICAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.14.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastContextReleaseCommandTable.missing x.ies = [] ∧ multicastContextReleaseCommandTable.outside x.ies = [] ∧ multicastContextReleaseCommandTable.invalid x.ies = [] ∧ multicastContextReleaseCommandTable.misassigned x.criticality = []
  respected := multicastContextReleaseCommandExample
  broken := { multicastContextReleaseCommandExample with ies := multicastContextReleaseCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCommandComposition.watch : Watch multicastContextReleaseCommandComposition where read := sent "MULTICAST CONTEXT RELEASE COMMAND"

/-! ## 9.2.14.6 MULTICAST CONTEXT RELEASE COMPLETE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextReleaseCompletePassage : Rule (MessageSent "MULTICAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextReleaseCompleteExample
  broken := { multicastContextReleaseCompleteExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCompletePassage.watch : Watch multicastContextReleaseCompletePassage where read := sent "MULTICAST CONTEXT RELEASE COMPLETE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextReleaseCompleteComposition : Rule (MessageSent "MULTICAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastContextReleaseCompleteTable.missing x.ies = [] ∧ multicastContextReleaseCompleteTable.outside x.ies = [] ∧ multicastContextReleaseCompleteTable.invalid x.ies = [] ∧ multicastContextReleaseCompleteTable.misassigned x.criticality = []
  respected := multicastContextReleaseCompleteExample
  broken := { multicastContextReleaseCompleteExample with ies := multicastContextReleaseCompleteExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCompleteComposition.watch : Watch multicastContextReleaseCompleteComposition where read := sent "MULTICAST CONTEXT RELEASE COMPLETE"

/-- What the message says is so for its sender. -/
abbrev multicastContextReleaseCompleteSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastContextReleaseCompleteMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextReleaseCompleteMeanings, s.2 = s.1
  respected := multicastContextReleaseCompleteExample
  broken := { multicastContextReleaseCompleteExample with facts := [{ what := "the multicast context is released", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCompleteSaysWhatIsSo.watch : Watch multicastContextReleaseCompleteSaysWhatIsSo where read := sent "MULTICAST CONTEXT RELEASE COMPLETE"

/-- This message is sent for a MULTICAST CONTEXT RELEASE COMMAND that the other node sent and that nothing has answered yet. -/
abbrev multicastContextReleaseCompleteAnswers : Rule (Reply "MULTICAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.14.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MULTICAST CONTEXT RELEASE COMMAND" ∈ x.asked
  respected := ⟨["MULTICAST CONTEXT RELEASE COMMAND"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCompleteAnswers.watch : Watch multicastContextReleaseCompleteAnswers where read := answers "MULTICAST CONTEXT RELEASE COMPLETE" ["MULTICAST CONTEXT RELEASE COMMAND"] ["MULTICAST CONTEXT RELEASE COMPLETE"]

/-! ## 9.2.14.6a MULTICAST CONTEXT RELEASE REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextReleaseRequestPassage : Rule (MessageSent "MULTICAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.14.6a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextReleaseRequestExample
  broken := { multicastContextReleaseRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseRequestPassage.watch : Watch multicastContextReleaseRequestPassage where read := sent "MULTICAST CONTEXT RELEASE REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextReleaseRequestComposition : Rule (MessageSent "MULTICAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.14.6a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastContextReleaseRequestTable.missing x.ies = [] ∧ multicastContextReleaseRequestTable.outside x.ies = [] ∧ multicastContextReleaseRequestTable.invalid x.ies = [] ∧ multicastContextReleaseRequestTable.misassigned x.criticality = []
  respected := multicastContextReleaseRequestExample
  broken := { multicastContextReleaseRequestExample with ies := multicastContextReleaseRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseRequestComposition.watch : Watch multicastContextReleaseRequestComposition where read := sent "MULTICAST CONTEXT RELEASE REQUEST"

/-! ## 9.2.14.7 MULTICAST CONTEXT MODIFICATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextModificationRequestPassage : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.14.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextModificationRequestExample
  broken := { multicastContextModificationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationRequestPassage.watch : Watch multicastContextModificationRequestPassage where read := sent "MULTICAST CONTEXT MODIFICATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextModificationRequestComposition : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.14.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := multicastContextModificationRequestTable.missing x.ies = [] ∧ multicastContextModificationRequestTable.outside x.ies = [] ∧ multicastContextModificationRequestTable.invalid x.ies = [] ∧ multicastContextModificationRequestTable.misassigned x.criticality = []
  respected := multicastContextModificationRequestExample
  broken := { multicastContextModificationRequestExample with ies := multicastContextModificationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationRequestComposition.watch : Watch multicastContextModificationRequestComposition where read := sent "MULTICAST CONTEXT MODIFICATION REQUEST"

/-! ## 9.2.14.8 MULTICAST CONTEXT MODIFICATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextModificationResponsePassage : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextModificationResponseExample
  broken := { multicastContextModificationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponsePassage.watch : Watch multicastContextModificationResponsePassage where read := sent "MULTICAST CONTEXT MODIFICATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextModificationResponseComposition : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastContextModificationResponseTable.missing x.ies = [] ∧ multicastContextModificationResponseTable.outside x.ies = [] ∧ multicastContextModificationResponseTable.invalid x.ies = [] ∧ multicastContextModificationResponseTable.misassigned x.criticality = []
  respected := multicastContextModificationResponseExample
  broken := { multicastContextModificationResponseExample with ies := multicastContextModificationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponseComposition.watch : Watch multicastContextModificationResponseComposition where read := sent "MULTICAST CONTEXT MODIFICATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev multicastContextModificationResponseSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastContextModificationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextModificationResponseMeanings, s.2 = s.1
  respected := multicastContextModificationResponseExample
  broken := { multicastContextModificationResponseExample with facts := [{ what := "the multicast context is modified", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponseSaysWhatIsSo.watch : Watch multicastContextModificationResponseSaysWhatIsSo where read := sent "MULTICAST CONTEXT MODIFICATION RESPONSE"

/-- This message is sent for a MULTICAST CONTEXT MODIFICATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastContextModificationResponseAnswers : Rule (Reply "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.14.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MULTICAST CONTEXT MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST CONTEXT MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponseAnswers.watch : Watch multicastContextModificationResponseAnswers where read := answers "MULTICAST CONTEXT MODIFICATION RESPONSE" ["MULTICAST CONTEXT MODIFICATION REQUEST"] ["MULTICAST CONTEXT MODIFICATION RESPONSE", "MULTICAST CONTEXT MODIFICATION FAILURE"]

/-! ## 9.2.14.9 MULTICAST CONTEXT MODIFICATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev multicastContextModificationFailurePassage : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.14.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextModificationFailureExample
  broken := { multicastContextModificationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationFailurePassage.watch : Watch multicastContextModificationFailurePassage where read := sent "MULTICAST CONTEXT MODIFICATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev multicastContextModificationFailureComposition : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.14.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := multicastContextModificationFailureTable.missing x.ies = [] ∧ multicastContextModificationFailureTable.outside x.ies = [] ∧ multicastContextModificationFailureTable.invalid x.ies = [] ∧ multicastContextModificationFailureTable.misassigned x.criticality = []
  respected := multicastContextModificationFailureExample
  broken := { multicastContextModificationFailureExample with ies := multicastContextModificationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationFailureComposition.watch : Watch multicastContextModificationFailureComposition where read := sent "MULTICAST CONTEXT MODIFICATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev multicastContextModificationFailureSaysWhatIsSo : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.14.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastContextModificationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said multicastContextModificationFailureMeanings, s.2 = s.1
  respected := multicastContextModificationFailureExample
  broken := { multicastContextModificationFailureExample with facts := [{ what := "the modification of the multicast context has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationFailureSaysWhatIsSo.watch : Watch multicastContextModificationFailureSaysWhatIsSo where read := sent "MULTICAST CONTEXT MODIFICATION FAILURE"

/-- This message is sent for a MULTICAST CONTEXT MODIFICATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev multicastContextModificationFailureAnswers : Rule (Reply "MULTICAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.14.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MULTICAST CONTEXT MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["MULTICAST CONTEXT MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationFailureAnswers.watch : Watch multicastContextModificationFailureAnswers where read := answers "MULTICAST CONTEXT MODIFICATION FAILURE" ["MULTICAST CONTEXT MODIFICATION REQUEST"] ["MULTICAST CONTEXT MODIFICATION RESPONSE", "MULTICAST CONTEXT MODIFICATION FAILURE"]

end FiveG.F1ap
