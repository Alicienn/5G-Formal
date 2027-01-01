import FiveG.F1ap.ContextTables

/-! F1AP, setup and release of the UE context: the rules of 38.473 9.2.2.1 to 9.2.2.6. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.2.1 UE CONTEXT SETUP REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextSetupRequestPassage : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := ueContextSetupRequestExample
  broken := { ueContextSetupRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestPassage.watch : Watch ueContextSetupRequestPassage where read := sent "UE CONTEXT SETUP REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/22, 38.473/23, 38.473/24 in problems.json. -/
abbrev ueContextSetupRequestComposition : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩, ⟨"38.473", "9.4.4"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := ueContextSetupRequestTable.missing x.ies = [] ∧ ueContextSetupRequestTable.outside x.ies = [] ∧ ueContextSetupRequestTable.invalid x.ies = [] ∧ ueContextSetupRequestTable.misassigned x.criticality = []
  respected := ueContextSetupRequestExample
  broken := { ueContextSetupRequestExample with ies := ueContextSetupRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestComposition.watch : Watch ueContextSetupRequestComposition where read := sent "UE CONTEXT SETUP REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev ueContextSetupRequestIesInTheirCase : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextSetupRequestConditions, c.cases x ≠ []
  demands x := x.withheld ueContextSetupRequestConditions = [] ∧ x.uncalled ueContextSetupRequestConditions = []
  respected := ueContextSetupRequestExample
  broken := { ueContextSetupRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestIesInTheirCase.watch : Watch ueContextSetupRequestIesInTheirCase where read := sent "UE CONTEXT SETUP REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ueContextSetupRequestContentAsSaid : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextSetupRequestContents, c.cases x ≠ []
  demands x := x.misfilled ueContextSetupRequestContents = []
  respected := ueContextSetupRequestExample
  broken := { ueContextSetupRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, group "Resource Coordination Transfer Container" [group "something else" []]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestContentAsSaid.watch : Watch ueContextSetupRequestContentAsSaid where read := sent "UE CONTEXT SETUP REQUEST"

/-- The value that the semantics column recommends. -/
abbrev ueContextSetupRequestContentAsAdvised : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextSetupRequestAdvised, c.cases x ≠ []
  demands x := x.misfilled ueContextSetupRequestAdvised = []
  respected := ueContextSetupRequestExample
  broken := { ueContextSetupRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "SRB to Be Setup List" [[num "SRB ID" 7, word "Duplication Indication" "false"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestContentAsAdvised.watch : Watch ueContextSetupRequestContentAsAdvised where read := sent "UE CONTEXT SETUP REQUEST"

/-- At most 8 DRBs have this value. -/
abbrev ueContextSetupRequestAtMostEightDrbs : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := 0 < x.countOf [["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"]] "start"
  demands x := x.countOf [["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"]] "start" ≤ 8
  respected := ueContextSetupRequestExample
  broken := { ueContextSetupRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, .mk "DRB to Be Setup List" .none_ (List.replicate 9 (.mk "Item" .none_ [num "DRB ID" 7, group "DRB Information" [num "DRB QoS" 7, num "S-NSSAI" 7, list "Flows Mapped to DRB Item" [[num "QoS Flow Identifier" 7, num "QoS Flow Level QoS Parameters" 7]], word "PSI based SDU Discard UL" "start"], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]))], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestAtMostEightDrbs.watch : Watch ueContextSetupRequestAtMostEightDrbs where read := sent "UE CONTEXT SETUP REQUEST"

/-- What the message says is so for its sender. -/
abbrev ueContextSetupRequestSaysWhatIsSo : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextSetupRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextSetupRequestMeanings, s.2 = s.1
  respected := ueContextSetupRequestExample
  broken := { ueContextSetupRequestExample with facts := [{ what := "this is the Special Cell of TS 38.321", yes := false, ie := ["SpCell ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestSaysWhatIsSo.watch : Watch ueContextSetupRequestSaysWhatIsSo where read := sent "UE CONTEXT SETUP REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ueContextSetupRequestUse : Rule (Handled "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due ueContextSetupRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due ueContextSetupRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", ueContextSetupRequestExample.ies, { what := "uses the IE", yes := false, ie := ["SRB to Be Setup List", "Duplication Indication"], place := [1] }⟩
  broken := ⟨"gNB-DU", ueContextSetupRequestExample.ies, { what := "uses the IE", ie := ["SRB to Be Setup List", "Duplication Indication"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestUse.watch : Watch ueContextSetupRequestUse where read := handled "UE CONTEXT SETUP REQUEST"

/-! ## 9.2.2.2 UE CONTEXT SETUP RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextSetupResponsePassage : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextSetupResponseExample
  broken := { ueContextSetupResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponsePassage.watch : Watch ueContextSetupResponsePassage where read := sent "UE CONTEXT SETUP RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/25 in problems.json. -/
abbrev ueContextSetupResponseComposition : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueContextSetupResponseTable.missing x.ies = [] ∧ ueContextSetupResponseTable.outside x.ies = [] ∧ ueContextSetupResponseTable.invalid x.ies = [] ∧ ueContextSetupResponseTable.misassigned x.criticality = []
  respected := ueContextSetupResponseExample
  broken := { ueContextSetupResponseExample with ies := ueContextSetupResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseComposition.watch : Watch ueContextSetupResponseComposition where read := sent "UE CONTEXT SETUP RESPONSE"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev ueContextSetupResponseIesInTheirCase : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ueContextSetupResponseConditions, c.cases x ≠ []
  demands x := x.withheld ueContextSetupResponseConditions = [] ∧ x.uncalled ueContextSetupResponseConditions = []
  respected := ueContextSetupResponseExample
  broken := { ueContextSetupResponseExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7], facts := [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseIesInTheirCase.watch : Watch ueContextSetupResponseIesInTheirCase where read := sent "UE CONTEXT SETUP RESPONSE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ueContextSetupResponseContentAsSaid : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ueContextSetupResponseContents, c.cases x ≠ []
  demands x := x.misfilled ueContextSetupResponseContents = []
  respected := ueContextSetupResponseExample
  broken := { ueContextSetupResponseExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7, group "Resource Coordination Transfer Container" [group "something else" []]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseContentAsSaid.watch : Watch ueContextSetupResponseContentAsSaid where read := sent "UE CONTEXT SETUP RESPONSE"

/-- What the message says is so for its sender. -/
abbrev ueContextSetupResponseSaysWhatIsSo : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextSetupResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextSetupResponseMeanings, s.2 = s.1
  respected := ueContextSetupResponseExample
  broken := { ueContextSetupResponseExample with facts := [{ what := "the UE context is set up", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseSaysWhatIsSo.watch : Watch ueContextSetupResponseSaysWhatIsSo where read := sent "UE CONTEXT SETUP RESPONSE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ueContextSetupResponseUse : Rule (Handled "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due ueContextSetupResponseDuties ≠ []
  demands x := ∀ yes ∈ x.due ueContextSetupResponseDuties, x.deed.yes = yes
  respected := ⟨"gNB-CU", ueContextSetupResponseExample.ies, { what := "uses the IE", yes := false, ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] }⟩
  broken := ⟨"gNB-CU", ueContextSetupResponseExample.ies, { what := "uses the IE", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseUse.watch : Watch ueContextSetupResponseUse where read := handled "UE CONTEXT SETUP RESPONSE"

/-- This message is sent for a UE CONTEXT SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev ueContextSetupResponseAnswers : Rule (Reply "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "UE CONTEXT SETUP REQUEST" ∈ x.asked
  respected := ⟨["UE CONTEXT SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseAnswers.watch : Watch ueContextSetupResponseAnswers where read := answers "UE CONTEXT SETUP RESPONSE" ["UE CONTEXT SETUP REQUEST"] ["UE CONTEXT SETUP RESPONSE", "UE CONTEXT SETUP FAILURE"]

/-! ## 9.2.2.3 UE CONTEXT SETUP FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextSetupFailurePassage : Rule (MessageSent "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.2.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextSetupFailureExample
  broken := { ueContextSetupFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupFailurePassage.watch : Watch ueContextSetupFailurePassage where read := sent "UE CONTEXT SETUP FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueContextSetupFailureComposition : Rule (MessageSent "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.2.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueContextSetupFailureTable.missing x.ies = [] ∧ ueContextSetupFailureTable.outside x.ies = [] ∧ ueContextSetupFailureTable.invalid x.ies = [] ∧ ueContextSetupFailureTable.misassigned x.criticality = []
  respected := ueContextSetupFailureExample
  broken := { ueContextSetupFailureExample with ies := ueContextSetupFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupFailureComposition.watch : Watch ueContextSetupFailureComposition where read := sent "UE CONTEXT SETUP FAILURE"

/-- What the message says is so for its sender. -/
abbrev ueContextSetupFailureSaysWhatIsSo : Rule (MessageSent "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.2.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextSetupFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextSetupFailureMeanings, s.2 = s.1
  respected := ueContextSetupFailureExample
  broken := { ueContextSetupFailureExample with facts := [{ what := "the setup of the UE context was unsuccessful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupFailureSaysWhatIsSo.watch : Watch ueContextSetupFailureSaysWhatIsSo where read := sent "UE CONTEXT SETUP FAILURE"

/-- This message is sent for a UE CONTEXT SETUP REQUEST that the other node sent and that nothing has answered yet. -/
abbrev ueContextSetupFailureAnswers : Rule (Reply "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "9.2.2.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "UE CONTEXT SETUP REQUEST" ∈ x.asked
  respected := ⟨["UE CONTEXT SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupFailureAnswers.watch : Watch ueContextSetupFailureAnswers where read := answers "UE CONTEXT SETUP FAILURE" ["UE CONTEXT SETUP REQUEST"] ["UE CONTEXT SETUP RESPONSE", "UE CONTEXT SETUP FAILURE"]

/-! ## 9.2.2.4 UE CONTEXT RELEASE REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextReleaseRequestPassage : Rule (MessageSent "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.2.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextReleaseRequestExample
  broken := { ueContextReleaseRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestPassage.watch : Watch ueContextReleaseRequestPassage where read := sent "UE CONTEXT RELEASE REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueContextReleaseRequestComposition : Rule (MessageSent "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.2.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueContextReleaseRequestTable.missing x.ies = [] ∧ ueContextReleaseRequestTable.outside x.ies = [] ∧ ueContextReleaseRequestTable.invalid x.ies = [] ∧ ueContextReleaseRequestTable.misassigned x.criticality = []
  respected := ueContextReleaseRequestExample
  broken := { ueContextReleaseRequestExample with ies := ueContextReleaseRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestComposition.watch : Watch ueContextReleaseRequestComposition where read := sent "UE CONTEXT RELEASE REQUEST"

/-! ## 9.2.2.5 UE CONTEXT RELEASE COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextReleaseCommandPassage : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.2.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := ueContextReleaseCommandExample
  broken := { ueContextReleaseCommandExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandPassage.watch : Watch ueContextReleaseCommandPassage where read := sent "UE CONTEXT RELEASE COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueContextReleaseCommandComposition : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.2.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := ueContextReleaseCommandTable.missing x.ies = [] ∧ ueContextReleaseCommandTable.outside x.ies = [] ∧ ueContextReleaseCommandTable.invalid x.ies = [] ∧ ueContextReleaseCommandTable.misassigned x.criticality = []
  respected := ueContextReleaseCommandExample
  broken := { ueContextReleaseCommandExample with ies := ueContextReleaseCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandComposition.watch : Watch ueContextReleaseCommandComposition where read := sent "UE CONTEXT RELEASE COMMAND"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev ueContextReleaseCommandIesInTheirCase : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.2.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextReleaseCommandConditions, c.cases x ≠ []
  demands x := x.withheld ueContextReleaseCommandConditions = [] ∧ x.uncalled ueContextReleaseCommandConditions = []
  respected := ueContextReleaseCommandExample
  broken := { ueContextReleaseCommandExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, num "RRC-Container" 7], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandIesInTheirCase.watch : Watch ueContextReleaseCommandIesInTheirCase where read := sent "UE CONTEXT RELEASE COMMAND"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ueContextReleaseCommandContentAsSaid : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.2.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextReleaseCommandContents, c.cases x ≠ []
  demands x := x.misfilled ueContextReleaseCommandContents = []
  respected := ueContextReleaseCommandExample
  broken := { ueContextReleaseCommandExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, group "RRC-Container" [group "something else" []], num "SRB ID" 7], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandContentAsSaid.watch : Watch ueContextReleaseCommandContentAsSaid where read := sent "UE CONTEXT RELEASE COMMAND"

/-- What the message says is so for its sender. -/
abbrev ueContextReleaseCommandSaysWhatIsSo : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.2.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextReleaseCommandMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextReleaseCommandMeanings, s.2 = s.1
  respected := ueContextReleaseCommandExample
  broken := { ueContextReleaseCommandExample with facts := [{ what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", yes := false, ie := ["RRC-Container"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandSaysWhatIsSo.watch : Watch ueContextReleaseCommandSaysWhatIsSo where read := sent "UE CONTEXT RELEASE COMMAND"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ueContextReleaseCommandUse : Rule (Handled "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.2.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due ueContextReleaseCommandDuties ≠ []
  demands x := ∀ yes ∈ x.due ueContextReleaseCommandDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", ueContextReleaseCommandExample.ies, { what := "sends the RRC message on this SRB", ie := ["SRB ID"] }⟩
  broken := ⟨"gNB-DU", ueContextReleaseCommandExample.ies, { what := "sends the RRC message on this SRB", yes := false, ie := ["SRB ID"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandUse.watch : Watch ueContextReleaseCommandUse where read := handled "UE CONTEXT RELEASE COMMAND"

/-! ## 9.2.2.6 UE CONTEXT RELEASE COMPLETE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextReleaseCompletePassage : Rule (MessageSent "UE CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.2.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextReleaseCompleteExample
  broken := { ueContextReleaseCompleteExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCompletePassage.watch : Watch ueContextReleaseCompletePassage where read := sent "UE CONTEXT RELEASE COMPLETE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueContextReleaseCompleteComposition : Rule (MessageSent "UE CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.2.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueContextReleaseCompleteTable.missing x.ies = [] ∧ ueContextReleaseCompleteTable.outside x.ies = [] ∧ ueContextReleaseCompleteTable.invalid x.ies = [] ∧ ueContextReleaseCompleteTable.misassigned x.criticality = []
  respected := ueContextReleaseCompleteExample
  broken := { ueContextReleaseCompleteExample with ies := ueContextReleaseCompleteExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCompleteComposition.watch : Watch ueContextReleaseCompleteComposition where read := sent "UE CONTEXT RELEASE COMPLETE"

/-- What the message says is so for its sender. -/
abbrev ueContextReleaseCompleteSaysWhatIsSo : Rule (MessageSent "UE CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.2.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextReleaseCompleteMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextReleaseCompleteMeanings, s.2 = s.1
  respected := ueContextReleaseCompleteExample
  broken := { ueContextReleaseCompleteExample with facts := [{ what := "the release asked for is done", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCompleteSaysWhatIsSo.watch : Watch ueContextReleaseCompleteSaysWhatIsSo where read := sent "UE CONTEXT RELEASE COMPLETE"

/-- This message is sent for a UE CONTEXT RELEASE COMMAND that the other node sent and that nothing has answered yet. -/
abbrev ueContextReleaseCompleteAnswers : Rule (Reply "UE CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "9.2.2.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "UE CONTEXT RELEASE COMMAND" ∈ x.asked
  respected := ⟨["UE CONTEXT RELEASE COMMAND"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCompleteAnswers.watch : Watch ueContextReleaseCompleteAnswers where read := answers "UE CONTEXT RELEASE COMPLETE" ["UE CONTEXT RELEASE COMMAND"] ["UE CONTEXT RELEASE COMPLETE"]

end FiveG.F1ap
