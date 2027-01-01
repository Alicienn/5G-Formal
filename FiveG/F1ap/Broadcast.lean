import FiveG.F1ap.BroadcastTables

/-! F1AP, the MBS broadcast context: the rules of 38.473 9.2.13.1 to 9.2.13.9. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.13.1 BROADCAST CONTEXT SETUP REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextSetupRequestPassage : Rule (MessageSent "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.13.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := broadcastContextSetupRequestExample
  broken := { broadcastContextSetupRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestPassage.watch : Watch broadcastContextSetupRequestPassage where read := sent "BROADCAST CONTEXT SETUP REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextSetupRequestComposition : Rule (MessageSent "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.13.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := broadcastContextSetupRequestTable.missing x.ies = [] ∧ broadcastContextSetupRequestTable.outside x.ies = [] ∧ broadcastContextSetupRequestTable.invalid x.ies = [] ∧ broadcastContextSetupRequestTable.misassigned x.criticality = []
  respected := broadcastContextSetupRequestExample
  broken := { broadcastContextSetupRequestExample with ies := broadcastContextSetupRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestComposition.watch : Watch broadcastContextSetupRequestComposition where read := sent "BROADCAST CONTEXT SETUP REQUEST"

/-- What the message says is so for its sender. -/
abbrev broadcastContextSetupRequestSaysWhatIsSo : Rule (MessageSent "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.13.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said broadcastContextSetupRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastContextSetupRequestMeanings, s.2 = s.1
  respected := broadcastContextSetupRequestExample
  broken := { broadcastContextSetupRequestExample with facts := [{ what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", yes := false, ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestSaysWhatIsSo.watch : Watch broadcastContextSetupRequestSaysWhatIsSo where read := sent "BROADCAST CONTEXT SETUP REQUEST"

/-! ## 9.2.13.2 BROADCAST CONTEXT SETUP RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextSetupResponsePassage : Rule (MessageSent "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastContextSetupResponseExample
  broken := { broadcastContextSetupResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponsePassage.watch : Watch broadcastContextSetupResponsePassage where read := sent "BROADCAST CONTEXT SETUP RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextSetupResponseComposition : Rule (MessageSent "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := broadcastContextSetupResponseTable.missing x.ies = [] ∧ broadcastContextSetupResponseTable.outside x.ies = [] ∧ broadcastContextSetupResponseTable.invalid x.ies = [] ∧ broadcastContextSetupResponseTable.misassigned x.criticality = []
  respected := broadcastContextSetupResponseExample
  broken := { broadcastContextSetupResponseExample with ies := broadcastContextSetupResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponseComposition.watch : Watch broadcastContextSetupResponseComposition where read := sent "BROADCAST CONTEXT SETUP RESPONSE"

/-- What the message says is so for its sender. -/
abbrev broadcastContextSetupResponseSaysWhatIsSo : Rule (MessageSent "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastContextSetupResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastContextSetupResponseMeanings, s.2 = s.1
  respected := broadcastContextSetupResponseExample
  broken := { broadcastContextSetupResponseExample with facts := [{ what := "the broadcast context is set up", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponseSaysWhatIsSo.watch : Watch broadcastContextSetupResponseSaysWhatIsSo where read := sent "BROADCAST CONTEXT SETUP RESPONSE"

/-- This message is sent for a BROADCAST CONTEXT SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev broadcastContextSetupResponseAnswers : Rule (Reply "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "BROADCAST CONTEXT SETUP REQUEST" ∈ x.asked
  respected := ⟨["BROADCAST CONTEXT SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponseAnswers.watch : Watch broadcastContextSetupResponseAnswers where read := answers "BROADCAST CONTEXT SETUP RESPONSE" ["BROADCAST CONTEXT SETUP REQUEST"] ["BROADCAST CONTEXT SETUP RESPONSE", "BROADCAST CONTEXT SETUP FAILURE"]

/-! ## 9.2.13.3 BROADCAST CONTEXT SETUP FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextSetupFailurePassage : Rule (MessageSent "BROADCAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.13.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastContextSetupFailureExample
  broken := { broadcastContextSetupFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupFailurePassage.watch : Watch broadcastContextSetupFailurePassage where read := sent "BROADCAST CONTEXT SETUP FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextSetupFailureComposition : Rule (MessageSent "BROADCAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.13.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := broadcastContextSetupFailureTable.missing x.ies = [] ∧ broadcastContextSetupFailureTable.outside x.ies = [] ∧ broadcastContextSetupFailureTable.invalid x.ies = [] ∧ broadcastContextSetupFailureTable.misassigned x.criticality = []
  respected := broadcastContextSetupFailureExample
  broken := { broadcastContextSetupFailureExample with ies := broadcastContextSetupFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupFailureComposition.watch : Watch broadcastContextSetupFailureComposition where read := sent "BROADCAST CONTEXT SETUP FAILURE"

/-- What the message says is so for its sender. -/
abbrev broadcastContextSetupFailureSaysWhatIsSo : Rule (MessageSent "BROADCAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.13.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastContextSetupFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastContextSetupFailureMeanings, s.2 = s.1
  respected := broadcastContextSetupFailureExample
  broken := { broadcastContextSetupFailureExample with facts := [{ what := "the setup of the broadcast context was unsuccessful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupFailureSaysWhatIsSo.watch : Watch broadcastContextSetupFailureSaysWhatIsSo where read := sent "BROADCAST CONTEXT SETUP FAILURE"

/-- This message is sent for a BROADCAST CONTEXT SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev broadcastContextSetupFailureAnswers : Rule (Reply "BROADCAST CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.13.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "BROADCAST CONTEXT SETUP REQUEST" ∈ x.asked
  respected := ⟨["BROADCAST CONTEXT SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupFailureAnswers.watch : Watch broadcastContextSetupFailureAnswers where read := answers "BROADCAST CONTEXT SETUP FAILURE" ["BROADCAST CONTEXT SETUP REQUEST"] ["BROADCAST CONTEXT SETUP RESPONSE", "BROADCAST CONTEXT SETUP FAILURE"]

/-! ## 9.2.13.4 BROADCAST CONTEXT RELEASE COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextReleaseCommandPassage : Rule (MessageSent "BROADCAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.13.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := broadcastContextReleaseCommandExample
  broken := { broadcastContextReleaseCommandExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCommandPassage.watch : Watch broadcastContextReleaseCommandPassage where read := sent "BROADCAST CONTEXT RELEASE COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextReleaseCommandComposition : Rule (MessageSent "BROADCAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.13.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := broadcastContextReleaseCommandTable.missing x.ies = [] ∧ broadcastContextReleaseCommandTable.outside x.ies = [] ∧ broadcastContextReleaseCommandTable.invalid x.ies = [] ∧ broadcastContextReleaseCommandTable.misassigned x.criticality = []
  respected := broadcastContextReleaseCommandExample
  broken := { broadcastContextReleaseCommandExample with ies := broadcastContextReleaseCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCommandComposition.watch : Watch broadcastContextReleaseCommandComposition where read := sent "BROADCAST CONTEXT RELEASE COMMAND"

/-! ## 9.2.13.5 BROADCAST CONTEXT RELEASE COMPLETE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextReleaseCompletePassage : Rule (MessageSent "BROADCAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.13.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastContextReleaseCompleteExample
  broken := { broadcastContextReleaseCompleteExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCompletePassage.watch : Watch broadcastContextReleaseCompletePassage where read := sent "BROADCAST CONTEXT RELEASE COMPLETE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextReleaseCompleteComposition : Rule (MessageSent "BROADCAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.13.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := broadcastContextReleaseCompleteTable.missing x.ies = [] ∧ broadcastContextReleaseCompleteTable.outside x.ies = [] ∧ broadcastContextReleaseCompleteTable.invalid x.ies = [] ∧ broadcastContextReleaseCompleteTable.misassigned x.criticality = []
  respected := broadcastContextReleaseCompleteExample
  broken := { broadcastContextReleaseCompleteExample with ies := broadcastContextReleaseCompleteExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCompleteComposition.watch : Watch broadcastContextReleaseCompleteComposition where read := sent "BROADCAST CONTEXT RELEASE COMPLETE"

/-- What the message says is so for its sender. -/
abbrev broadcastContextReleaseCompleteSaysWhatIsSo : Rule (MessageSent "BROADCAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.13.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastContextReleaseCompleteMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastContextReleaseCompleteMeanings, s.2 = s.1
  respected := broadcastContextReleaseCompleteExample
  broken := { broadcastContextReleaseCompleteExample with facts := [{ what := "the broadcast context is released", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCompleteSaysWhatIsSo.watch : Watch broadcastContextReleaseCompleteSaysWhatIsSo where read := sent "BROADCAST CONTEXT RELEASE COMPLETE"

/-- This message is sent for a BROADCAST CONTEXT RELEASE COMMAND that the other node sent and that nothing has answered yet. -/
abbrev broadcastContextReleaseCompleteAnswers : Rule (Reply "BROADCAST CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.13.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "BROADCAST CONTEXT RELEASE COMMAND" ∈ x.asked
  respected := ⟨["BROADCAST CONTEXT RELEASE COMMAND"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCompleteAnswers.watch : Watch broadcastContextReleaseCompleteAnswers where read := answers "BROADCAST CONTEXT RELEASE COMPLETE" ["BROADCAST CONTEXT RELEASE COMMAND"] ["BROADCAST CONTEXT RELEASE COMPLETE"]

/-! ## 9.2.13.5a BROADCAST CONTEXT RELEASE REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextReleaseRequestPassage : Rule (MessageSent "BROADCAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.13.5a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastContextReleaseRequestExample
  broken := { broadcastContextReleaseRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseRequestPassage.watch : Watch broadcastContextReleaseRequestPassage where read := sent "BROADCAST CONTEXT RELEASE REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextReleaseRequestComposition : Rule (MessageSent "BROADCAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.13.5a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := broadcastContextReleaseRequestTable.missing x.ies = [] ∧ broadcastContextReleaseRequestTable.outside x.ies = [] ∧ broadcastContextReleaseRequestTable.invalid x.ies = [] ∧ broadcastContextReleaseRequestTable.misassigned x.criticality = []
  respected := broadcastContextReleaseRequestExample
  broken := { broadcastContextReleaseRequestExample with ies := broadcastContextReleaseRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseRequestComposition.watch : Watch broadcastContextReleaseRequestComposition where read := sent "BROADCAST CONTEXT RELEASE REQUEST"

/-! ## 9.2.13.6 BROADCAST CONTEXT MODIFICATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextModificationRequestPassage : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.13.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := broadcastContextModificationRequestExample
  broken := { broadcastContextModificationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestPassage.watch : Watch broadcastContextModificationRequestPassage where read := sent "BROADCAST CONTEXT MODIFICATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextModificationRequestComposition : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.13.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := broadcastContextModificationRequestTable.missing x.ies = [] ∧ broadcastContextModificationRequestTable.outside x.ies = [] ∧ broadcastContextModificationRequestTable.invalid x.ies = [] ∧ broadcastContextModificationRequestTable.misassigned x.criticality = []
  respected := broadcastContextModificationRequestExample
  broken := { broadcastContextModificationRequestExample with ies := broadcastContextModificationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestComposition.watch : Watch broadcastContextModificationRequestComposition where read := sent "BROADCAST CONTEXT MODIFICATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev broadcastContextModificationRequestSaysWhatIsSo : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.13.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said broadcastContextModificationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastContextModificationRequestMeanings, s.2 = s.1
  respected := broadcastContextModificationRequestExample
  broken := { broadcastContextModificationRequestExample with facts := [{ what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", yes := false, ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestSaysWhatIsSo.watch : Watch broadcastContextModificationRequestSaysWhatIsSo where read := sent "BROADCAST CONTEXT MODIFICATION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev broadcastContextModificationRequestUse : Rule (Handled "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.13.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due broadcastContextModificationRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due broadcastContextModificationRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", broadcastContextModificationRequestExample.ies, { what := "lets the IE replace all the MBS Service Area information that it received before", ie := ["MBS Service Area"] }⟩
  broken := ⟨"gNB-DU", broadcastContextModificationRequestExample.ies, { what := "lets the IE replace all the MBS Service Area information that it received before", yes := false, ie := ["MBS Service Area"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestUse.watch : Watch broadcastContextModificationRequestUse where read := handled "BROADCAST CONTEXT MODIFICATION REQUEST"

/-! ## 9.2.13.7 BROADCAST CONTEXT MODIFICATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextModificationResponsePassage : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.13.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastContextModificationResponseExample
  broken := { broadcastContextModificationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponsePassage.watch : Watch broadcastContextModificationResponsePassage where read := sent "BROADCAST CONTEXT MODIFICATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextModificationResponseComposition : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.13.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := broadcastContextModificationResponseTable.missing x.ies = [] ∧ broadcastContextModificationResponseTable.outside x.ies = [] ∧ broadcastContextModificationResponseTable.invalid x.ies = [] ∧ broadcastContextModificationResponseTable.misassigned x.criticality = []
  respected := broadcastContextModificationResponseExample
  broken := { broadcastContextModificationResponseExample with ies := broadcastContextModificationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponseComposition.watch : Watch broadcastContextModificationResponseComposition where read := sent "BROADCAST CONTEXT MODIFICATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev broadcastContextModificationResponseSaysWhatIsSo : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.13.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastContextModificationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastContextModificationResponseMeanings, s.2 = s.1
  respected := broadcastContextModificationResponseExample
  broken := { broadcastContextModificationResponseExample with facts := [{ what := "the broadcast context is modified", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponseSaysWhatIsSo.watch : Watch broadcastContextModificationResponseSaysWhatIsSo where read := sent "BROADCAST CONTEXT MODIFICATION RESPONSE"

/-- This message is sent for a BROADCAST CONTEXT MODIFICATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev broadcastContextModificationResponseAnswers : Rule (Reply "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.13.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "BROADCAST CONTEXT MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["BROADCAST CONTEXT MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponseAnswers.watch : Watch broadcastContextModificationResponseAnswers where read := answers "BROADCAST CONTEXT MODIFICATION RESPONSE" ["BROADCAST CONTEXT MODIFICATION REQUEST"] ["BROADCAST CONTEXT MODIFICATION RESPONSE", "BROADCAST CONTEXT MODIFICATION FAILURE"]

/-! ## 9.2.13.8 BROADCAST CONTEXT MODIFICATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastContextModificationFailurePassage : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.13.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastContextModificationFailureExample
  broken := { broadcastContextModificationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationFailurePassage.watch : Watch broadcastContextModificationFailurePassage where read := sent "BROADCAST CONTEXT MODIFICATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastContextModificationFailureComposition : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.13.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := broadcastContextModificationFailureTable.missing x.ies = [] ∧ broadcastContextModificationFailureTable.outside x.ies = [] ∧ broadcastContextModificationFailureTable.invalid x.ies = [] ∧ broadcastContextModificationFailureTable.misassigned x.criticality = []
  respected := broadcastContextModificationFailureExample
  broken := { broadcastContextModificationFailureExample with ies := broadcastContextModificationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationFailureComposition.watch : Watch broadcastContextModificationFailureComposition where read := sent "BROADCAST CONTEXT MODIFICATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev broadcastContextModificationFailureSaysWhatIsSo : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.13.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastContextModificationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastContextModificationFailureMeanings, s.2 = s.1
  respected := broadcastContextModificationFailureExample
  broken := { broadcastContextModificationFailureExample with facts := [{ what := "the modification of the broadcast context has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationFailureSaysWhatIsSo.watch : Watch broadcastContextModificationFailureSaysWhatIsSo where read := sent "BROADCAST CONTEXT MODIFICATION FAILURE"

/-- This message is sent for a BROADCAST CONTEXT MODIFICATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev broadcastContextModificationFailureAnswers : Rule (Reply "BROADCAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.13.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "BROADCAST CONTEXT MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["BROADCAST CONTEXT MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationFailureAnswers.watch : Watch broadcastContextModificationFailureAnswers where read := answers "BROADCAST CONTEXT MODIFICATION FAILURE" ["BROADCAST CONTEXT MODIFICATION REQUEST"] ["BROADCAST CONTEXT MODIFICATION RESPONSE", "BROADCAST CONTEXT MODIFICATION FAILURE"]

/-! ## 9.2.13.9 BROADCAST TRANSPORT RESOURCE REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev broadcastTransportResourceRequestPassage : Rule (MessageSent "BROADCAST TRANSPORT RESOURCE REQUEST") where
  sources := [⟨"38.473", "9.2.13.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastTransportResourceRequestExample
  broken := { broadcastTransportResourceRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestPassage.watch : Watch broadcastTransportResourceRequestPassage where read := sent "BROADCAST TRANSPORT RESOURCE REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev broadcastTransportResourceRequestComposition : Rule (MessageSent "BROADCAST TRANSPORT RESOURCE REQUEST") where
  sources := [⟨"38.473", "9.2.13.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := broadcastTransportResourceRequestTable.missing x.ies = [] ∧ broadcastTransportResourceRequestTable.outside x.ies = [] ∧ broadcastTransportResourceRequestTable.invalid x.ies = [] ∧ broadcastTransportResourceRequestTable.misassigned x.criticality = []
  respected := broadcastTransportResourceRequestExample
  broken := { broadcastTransportResourceRequestExample with ies := broadcastTransportResourceRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestComposition.watch : Watch broadcastTransportResourceRequestComposition where read := sent "BROADCAST TRANSPORT RESOURCE REQUEST"

/-- What the message says is so for its sender. -/
abbrev broadcastTransportResourceRequestSaysWhatIsSo : Rule (MessageSent "BROADCAST TRANSPORT RESOURCE REQUEST") where
  sources := [⟨"38.473", "9.2.13.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastTransportResourceRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastTransportResourceRequestMeanings, s.2 = s.1
  respected := broadcastTransportResourceRequestExample
  broken := { broadcastTransportResourceRequestExample with facts := [{ what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", yes := false, ie := ["Broadcast MRB Transport Request List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestSaysWhatIsSo.watch : Watch broadcastTransportResourceRequestSaysWhatIsSo where read := sent "BROADCAST TRANSPORT RESOURCE REQUEST"

end FiveG.F1ap
