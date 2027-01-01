import FiveG.F1ap.ModificationTables

/-! F1AP, modification of the UE context: the rules of 38.473 9.2.2.7 to 9.2.2.11A. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.2.7 UE CONTEXT MODIFICATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextModificationRequestPassage : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestPassage.watch : Watch ueContextModificationRequestPassage where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/22, 38.473/23, 38.473/24, 38.473/25 in problems.json. -/
abbrev ueContextModificationRequestComposition : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩, ⟨"38.473", "9.4.4"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := ueContextModificationRequestTable.missing x.ies = [] ∧ ueContextModificationRequestTable.outside x.ies = [] ∧ ueContextModificationRequestTable.invalid x.ies = [] ∧ ueContextModificationRequestTable.misassigned x.criticality = []
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with ies := ueContextModificationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestComposition.watch : Watch ueContextModificationRequestComposition where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev ueContextModificationRequestIesInTheirCase : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextModificationRequestConditions, c.cases x ≠ []
  demands x := x.withheld ueContextModificationRequestConditions = [] ∧ x.uncalled ueContextModificationRequestConditions = []
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7]]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestIesInTheirCase.watch : Watch ueContextModificationRequestIesInTheirCase where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- In this case the IE may be there. -/
abbrev ueContextModificationRequestIesAllowed : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextModificationRequestAllowed, ∃ k ∈ c.cases x, k.1 = true
  demands x := ∃ c ∈ ueContextModificationRequestAllowed, (true, true) ∈ c.cases x
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "CPAC MCG Information" [word "CPAC Trigger" "CPAC-cancel", num "PSCell ID" 7]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestIesAllowed.watch : Watch ueContextModificationRequestIesAllowed where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ueContextModificationRequestContentAsSaid : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextModificationRequestContents, c.cases x ≠ []
  demands x := x.misfilled ueContextModificationRequestContents = []
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "something else" []]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestContentAsSaid.watch : Watch ueContextModificationRequestContentAsSaid where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- The value that the semantics column recommends. -/
abbrev ueContextModificationRequestContentAsAdvised : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextModificationRequestAdvised, c.cases x ≠ []
  demands x := x.misfilled ueContextModificationRequestAdvised = []
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DC Based Duplication Configured" "false"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestContentAsAdvised.watch : Watch ueContextModificationRequestContentAsAdvised where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- At most 8 DRBs have this value. -/
abbrev ueContextModificationRequestAtMostEightDrbs : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := 0 < x.countOf [["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"], ["DRB to Be Modified List", "DRB Information", "PSI based SDU Discard UL"]] "start"
  demands x := x.countOf [["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"], ["DRB to Be Modified List", "DRB Information", "PSI based SDU Discard UL"]] "start" ≤ 8
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, .mk "DRB to Be Setup List" .none_ (List.replicate 9 (.mk "Item" .none_ [num "DRB ID" 7, group "DRB Information" [num "DRB QoS" 7, num "S-NSSAI" 7, list "Flows Mapped to DRB Item" [[num "QoS Flow Identifier" 7, num "QoS Flow Level QoS Parameters" 7]], word "PSI based SDU Discard UL" "start"], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7]))], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestAtMostEightDrbs.watch : Watch ueContextModificationRequestAtMostEightDrbs where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev ueContextModificationRequestSaysWhatIsSo : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextModificationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationRequestMeanings, s.2 = s.1
  respected := ueContextModificationRequestExample
  broken := { ueContextModificationRequestExample with facts := [{ what := "this is the Special Cell of TS 38.321", yes := false, ie := ["SpCell ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestSaysWhatIsSo.watch : Watch ueContextModificationRequestSaysWhatIsSo where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ueContextModificationRequestUse : Rule (Handled "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due ueContextModificationRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due ueContextModificationRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", ueContextModificationRequestExample.ies, { what := "uses the IE", yes := false, ie := ["SRB to Be Setup List", "Duplication Indication"], place := [1] }⟩
  broken := ⟨"gNB-DU", ueContextModificationRequestExample.ies, { what := "uses the IE", ie := ["SRB to Be Setup List", "Duplication Indication"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestUse.watch : Watch ueContextModificationRequestUse where read := handled "UE CONTEXT MODIFICATION REQUEST"

/-! ## 9.2.2.8 UE CONTEXT MODIFICATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextModificationResponsePassage : Rule (MessageSent "UE CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextModificationResponseExample
  broken := { ueContextModificationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationResponsePassage.watch : Watch ueContextModificationResponsePassage where read := sent "UE CONTEXT MODIFICATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/25 in problems.json. -/
abbrev ueContextModificationResponseComposition : Rule (MessageSent "UE CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueContextModificationResponseTable.missing x.ies = [] ∧ ueContextModificationResponseTable.outside x.ies = [] ∧ ueContextModificationResponseTable.invalid x.ies = [] ∧ ueContextModificationResponseTable.misassigned x.criticality = []
  respected := ueContextModificationResponseExample
  broken := { ueContextModificationResponseExample with ies := ueContextModificationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationResponseComposition.watch : Watch ueContextModificationResponseComposition where read := sent "UE CONTEXT MODIFICATION RESPONSE"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev ueContextModificationResponseIesInTheirCase : Rule (MessageSent "UE CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ueContextModificationResponseConditions, c.cases x ≠ []
  demands x := x.withheld ueContextModificationResponseConditions = [] ∧ x.uncalled ueContextModificationResponseConditions = []
  respected := ueContextModificationResponseExample
  broken := { ueContextModificationResponseExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 7]]], facts := [{ what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationResponseIesInTheirCase.watch : Watch ueContextModificationResponseIesInTheirCase where read := sent "UE CONTEXT MODIFICATION RESPONSE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ueContextModificationResponseContentAsSaid : Rule (MessageSent "UE CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ueContextModificationResponseContents, c.cases x ≠ []
  demands x := x.misfilled ueContextModificationResponseContents = []
  respected := ueContextModificationResponseExample
  broken := { ueContextModificationResponseExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "something else" []]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationResponseContentAsSaid.watch : Watch ueContextModificationResponseContentAsSaid where read := sent "UE CONTEXT MODIFICATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev ueContextModificationResponseSaysWhatIsSo : Rule (MessageSent "UE CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextModificationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationResponseMeanings, s.2 = s.1
  respected := ueContextModificationResponseExample
  broken := { ueContextModificationResponseExample with facts := [{ what := "the UE context is modified", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationResponseSaysWhatIsSo.watch : Watch ueContextModificationResponseSaysWhatIsSo where read := sent "UE CONTEXT MODIFICATION RESPONSE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ueContextModificationResponseUse : Rule (Handled "UE CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.8"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due ueContextModificationResponseDuties ≠ []
  demands x := ∀ yes ∈ x.due ueContextModificationResponseDuties, x.deed.yes = yes
  respected := ⟨"gNB-CU", ueContextModificationResponseExample.ies, { what := "uses the IE", yes := false, ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] }⟩
  broken := ⟨"gNB-CU", ueContextModificationResponseExample.ies, { what := "uses the IE", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationResponseUse.watch : Watch ueContextModificationResponseUse where read := handled "UE CONTEXT MODIFICATION RESPONSE"

/-- This message is sent for a UE CONTEXT MODIFICATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev ueContextModificationResponseAnswers : Rule (Reply "UE CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "UE CONTEXT MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["UE CONTEXT MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationResponseAnswers.watch : Watch ueContextModificationResponseAnswers where read := answers "UE CONTEXT MODIFICATION RESPONSE" ["UE CONTEXT MODIFICATION REQUEST"] ["UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE"]

/-! ## 9.2.2.9 UE CONTEXT MODIFICATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextModificationFailurePassage : Rule (MessageSent "UE CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.2.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextModificationFailureExample
  broken := { ueContextModificationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationFailurePassage.watch : Watch ueContextModificationFailurePassage where read := sent "UE CONTEXT MODIFICATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueContextModificationFailureComposition : Rule (MessageSent "UE CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.2.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueContextModificationFailureTable.missing x.ies = [] ∧ ueContextModificationFailureTable.outside x.ies = [] ∧ ueContextModificationFailureTable.invalid x.ies = [] ∧ ueContextModificationFailureTable.misassigned x.criticality = []
  respected := ueContextModificationFailureExample
  broken := { ueContextModificationFailureExample with ies := ueContextModificationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationFailureComposition.watch : Watch ueContextModificationFailureComposition where read := sent "UE CONTEXT MODIFICATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev ueContextModificationFailureSaysWhatIsSo : Rule (MessageSent "UE CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.2.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextModificationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationFailureMeanings, s.2 = s.1
  respected := ueContextModificationFailureExample
  broken := { ueContextModificationFailureExample with facts := [{ what := "the modification of the UE context has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationFailureSaysWhatIsSo.watch : Watch ueContextModificationFailureSaysWhatIsSo where read := sent "UE CONTEXT MODIFICATION FAILURE"

/-- This message is sent for a UE CONTEXT MODIFICATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev ueContextModificationFailureAnswers : Rule (Reply "UE CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "9.2.2.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "UE CONTEXT MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["UE CONTEXT MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationFailureAnswers.watch : Watch ueContextModificationFailureAnswers where read := answers "UE CONTEXT MODIFICATION FAILURE" ["UE CONTEXT MODIFICATION REQUEST"] ["UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE"]

/-! ## 9.2.2.10 UE CONTEXT MODIFICATION REQUIRED -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextModificationRequiredPassage : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "9.2.2.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextModificationRequiredExample
  broken := { ueContextModificationRequiredExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredPassage.watch : Watch ueContextModificationRequiredPassage where read := sent "UE CONTEXT MODIFICATION REQUIRED"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev ueContextModificationRequiredComposition : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "9.2.2.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueContextModificationRequiredTable.missing x.ies = [] ∧ ueContextModificationRequiredTable.outside x.ies = [] ∧ ueContextModificationRequiredTable.invalid x.ies = [] ∧ ueContextModificationRequiredTable.misassigned x.criticality = []
  respected := ueContextModificationRequiredExample
  broken := { ueContextModificationRequiredExample with ies := ueContextModificationRequiredExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredComposition.watch : Watch ueContextModificationRequiredComposition where read := sent "UE CONTEXT MODIFICATION REQUIRED"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev ueContextModificationRequiredIesInTheirCase : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "9.2.2.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ueContextModificationRequiredConditions, c.cases x ≠ []
  demands x := x.withheld ueContextModificationRequiredConditions = [] ∧ x.uncalled ueContextModificationRequiredConditions = []
  respected := ueContextModificationRequiredExample
  broken := { ueContextModificationRequiredExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "PC5 RLC Channel Required to be Modified List" [[num "PC5 RLC Channel ID" 7]]], facts := [{ what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredIesInTheirCase.watch : Watch ueContextModificationRequiredIesInTheirCase where read := sent "UE CONTEXT MODIFICATION REQUIRED"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ueContextModificationRequiredContentAsSaid : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "9.2.2.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ueContextModificationRequiredContents, c.cases x ≠ []
  demands x := x.misfilled ueContextModificationRequiredContents = []
  respected := ueContextModificationRequiredExample
  broken := { ueContextModificationRequiredExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "something else" []], num "Cause" 7], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredContentAsSaid.watch : Watch ueContextModificationRequiredContentAsSaid where read := sent "UE CONTEXT MODIFICATION REQUIRED"

/-- What the message says is so for its sender. -/
abbrev ueContextModificationRequiredSaysWhatIsSo : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "9.2.2.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextModificationRequiredMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationRequiredMeanings, s.2 = s.1
  respected := ueContextModificationRequiredExample
  broken := { ueContextModificationRequiredExample with facts := [{ what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs", yes := false, ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], place := [1, 1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredSaysWhatIsSo.watch : Watch ueContextModificationRequiredSaysWhatIsSo where read := sent "UE CONTEXT MODIFICATION REQUIRED"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ueContextModificationRequiredUse : Rule (Handled "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "9.2.2.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due ueContextModificationRequiredDuties ≠ []
  demands x := ∀ yes ∈ x.due ueContextModificationRequiredDuties, x.deed.yes = yes
  respected := ⟨"gNB-CU", ueContextModificationRequiredExample.ies, { what := "uses the IE", yes := false, ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] }⟩
  broken := ⟨"gNB-CU", ueContextModificationRequiredExample.ies, { what := "uses the IE", ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredUse.watch : Watch ueContextModificationRequiredUse where read := handled "UE CONTEXT MODIFICATION REQUIRED"

/-! ## 9.2.2.11 UE CONTEXT MODIFICATION CONFIRM -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextModificationConfirmPassage : Rule (MessageSent "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.2.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := ueContextModificationConfirmExample
  broken := { ueContextModificationConfirmExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmPassage.watch : Watch ueContextModificationConfirmPassage where read := sent "UE CONTEXT MODIFICATION CONFIRM"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/24 in problems.json. -/
abbrev ueContextModificationConfirmComposition : Rule (MessageSent "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.2.11"⟩, ⟨"38.473", "9.4.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := ueContextModificationConfirmTable.missing x.ies = [] ∧ ueContextModificationConfirmTable.outside x.ies = [] ∧ ueContextModificationConfirmTable.invalid x.ies = [] ∧ ueContextModificationConfirmTable.misassigned x.criticality = []
  respected := ueContextModificationConfirmExample
  broken := { ueContextModificationConfirmExample with ies := ueContextModificationConfirmExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmComposition.watch : Watch ueContextModificationConfirmComposition where read := sent "UE CONTEXT MODIFICATION CONFIRM"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev ueContextModificationConfirmIesInTheirCase : Rule (MessageSent "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.2.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextModificationConfirmConditions, c.cases x ≠ []
  demands x := x.withheld ueContextModificationConfirmConditions = [] ∧ x.uncalled ueContextModificationConfirmConditions = []
  respected := ueContextModificationConfirmExample
  broken := { ueContextModificationConfirmExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true"], facts := [{ what := "duplication is configured for the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmIesInTheirCase.watch : Watch ueContextModificationConfirmIesInTheirCase where read := sent "UE CONTEXT MODIFICATION CONFIRM"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ueContextModificationConfirmContentAsSaid : Rule (MessageSent "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.2.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextModificationConfirmContents, c.cases x ≠ []
  demands x := x.misfilled ueContextModificationConfirmContents = []
  respected := ueContextModificationConfirmExample
  broken := { ueContextModificationConfirmExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "something else" []]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmContentAsSaid.watch : Watch ueContextModificationConfirmContentAsSaid where read := sent "UE CONTEXT MODIFICATION CONFIRM"

/-- What the message says is so for its sender. -/
abbrev ueContextModificationConfirmSaysWhatIsSo : Rule (MessageSent "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.2.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextModificationConfirmMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationConfirmMeanings, s.2 = s.1
  respected := ueContextModificationConfirmExample
  broken := { ueContextModificationConfirmExample with facts := [{ what := "the modification was successful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmSaysWhatIsSo.watch : Watch ueContextModificationConfirmSaysWhatIsSo where read := sent "UE CONTEXT MODIFICATION CONFIRM"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ueContextModificationConfirmUse : Rule (Handled "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.2.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due ueContextModificationConfirmDuties ≠ []
  demands x := ∀ yes ∈ x.due ueContextModificationConfirmDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", ueContextModificationConfirmExample.ies, { what := "uses the IE", yes := false, ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], place := [1, 1] }⟩
  broken := ⟨"gNB-DU", ueContextModificationConfirmExample.ies, { what := "uses the IE", ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], place := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmUse.watch : Watch ueContextModificationConfirmUse where read := handled "UE CONTEXT MODIFICATION CONFIRM"

/-- This message is sent for a UE CONTEXT MODIFICATION REQUIRED that the other node sent and that nothing has answered yet. -/
abbrev ueContextModificationConfirmAnswers : Rule (Reply "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "9.2.2.11"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "UE CONTEXT MODIFICATION REQUIRED" ∈ x.asked
  respected := ⟨["UE CONTEXT MODIFICATION REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmAnswers.watch : Watch ueContextModificationConfirmAnswers where read := answers "UE CONTEXT MODIFICATION CONFIRM" ["UE CONTEXT MODIFICATION REQUIRED"] ["UE CONTEXT MODIFICATION CONFIRM", "UE CONTEXT MODIFICATION REFUSE"]

/-! ## 9.2.2.11A UE CONTEXT MODIFICATION REFUSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextModificationRefusePassage : Rule (MessageSent "UE CONTEXT MODIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.2.11A"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := ueContextModificationRefuseExample
  broken := { ueContextModificationRefuseExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRefusePassage.watch : Watch ueContextModificationRefusePassage where read := sent "UE CONTEXT MODIFICATION REFUSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueContextModificationRefuseComposition : Rule (MessageSent "UE CONTEXT MODIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.2.11A"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := ueContextModificationRefuseTable.missing x.ies = [] ∧ ueContextModificationRefuseTable.outside x.ies = [] ∧ ueContextModificationRefuseTable.invalid x.ies = [] ∧ ueContextModificationRefuseTable.misassigned x.criticality = []
  respected := ueContextModificationRefuseExample
  broken := { ueContextModificationRefuseExample with ies := ueContextModificationRefuseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRefuseComposition.watch : Watch ueContextModificationRefuseComposition where read := sent "UE CONTEXT MODIFICATION REFUSE"

/-- What the message says is so for its sender. -/
abbrev ueContextModificationRefuseSaysWhatIsSo : Rule (MessageSent "UE CONTEXT MODIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.2.11A"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextModificationRefuseMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationRefuseMeanings, s.2 = s.1
  respected := ueContextModificationRefuseExample
  broken := { ueContextModificationRefuseExample with facts := [{ what := "the modification of the UE context was unsuccessful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRefuseSaysWhatIsSo.watch : Watch ueContextModificationRefuseSaysWhatIsSo where read := sent "UE CONTEXT MODIFICATION REFUSE"

/-- This message is sent for a UE CONTEXT MODIFICATION REQUIRED that the other node sent and that nothing has answered yet. -/
abbrev ueContextModificationRefuseAnswers : Rule (Reply "UE CONTEXT MODIFICATION REFUSE") where
  sources := [⟨"38.473", "9.2.2.11A"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := "UE CONTEXT MODIFICATION REQUIRED" ∈ x.asked
  respected := ⟨["UE CONTEXT MODIFICATION REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRefuseAnswers.watch : Watch ueContextModificationRefuseAnswers where read := answers "UE CONTEXT MODIFICATION REFUSE" ["UE CONTEXT MODIFICATION REQUIRED"] ["UE CONTEXT MODIFICATION CONFIRM", "UE CONTEXT MODIFICATION REFUSE"]

end FiveG.F1ap
