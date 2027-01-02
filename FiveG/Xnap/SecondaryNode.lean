import FiveG.Xnap.SecondaryNodeTables

/-! XnAP, addition and modification of the S-NG-RAN node: the rules of 38.423 9.1.2.1 to 9.1.2.10. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.2.1 S-NODE ADDITION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeAdditionRequestPassage : Rule (BetweenRoles "S-NODE ADDITION REQUEST") where
  sources := [⟨"38.423", "9.1.2.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestPassage.watch : Watch sNodeAdditionRequestPassage where read := passages "S-NODE ADDITION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeAdditionRequestComposition : Rule (MessageSent "S-NODE ADDITION REQUEST") where
  sources := [⟨"38.423", "9.1.2.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeAdditionRequestTable.missing x.ies = [] ∧ sNodeAdditionRequestTable.outside x.ies = [] ∧ sNodeAdditionRequestTable.invalid x.ies = [] ∧ sNodeAdditionRequestTable.misassigned x.criticality = []
  respected := sNodeAdditionRequestExample
  broken := { sNodeAdditionRequestExample with ies := sNodeAdditionRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestComposition.watch : Watch sNodeAdditionRequestComposition where read := sent "S-NODE ADDITION REQUEST"

/-- An IE with a condition is there when the condition holds and is not there when it does not hold. -/
abbrev sNodeAdditionRequestIesInTheirCase : Rule (MessageSent "S-NODE ADDITION REQUEST") where
  sources := [⟨"38.423", "9.1.2.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.cases sNodeAdditionRequestConditions ≠ []
  demands x := x.withheld sNodeAdditionRequestConditions = [] ∧ x.uncalled sNodeAdditionRequestConditions = []
  respected := sNodeAdditionRequestExample
  broken := { sNodeAdditionRequestExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "UE Security Capabilities" 7, num "S-NG-RAN node Security Key" 7, num "S-NG-RAN node UE Aggregate Maximum Bit Rate" 7, list "PDU Session Resources To Be Added List" [[num "PDU Session ID" 7, num "S-NSSAI" 7, num "PDU Session Resource Setup Info - SN terminated" 7]], raw "M-NG-RAN node to S-NG-RAN node Container" [1]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestIesInTheirCase.watch : Watch sNodeAdditionRequestIesInTheirCase where read := sent "S-NODE ADDITION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeAdditionRequestContentAsSaid : Rule (MessageSent "S-NODE ADDITION REQUEST") where
  sources := [⟨"38.423", "9.1.2.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled sNodeAdditionRequestContents ≠ []
  demands x := x.misfilled sNodeAdditionRequestContents = []
  respected := sNodeAdditionRequestExample
  broken := { sNodeAdditionRequestExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "UE Security Capabilities" 7, num "S-NG-RAN node Security Key" 7, num "S-NG-RAN node UE Aggregate Maximum Bit Rate" 7, list "PDU Session Resources To Be Added List" [[num "PDU Session ID" 7, num "S-NSSAI" 7]], group "M-NG-RAN node to S-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestContentAsSaid.watch : Watch sNodeAdditionRequestContentAsSaid where read := sent "S-NODE ADDITION REQUEST"

/-- What the message says is so for its sender. -/
abbrev sNodeAdditionRequestSaysWhatIsSo : Rule (MessageSent "S-NODE ADDITION REQUEST") where
  sources := [⟨"38.423", "9.1.2.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeAdditionRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeAdditionRequestMeanings, s.2 = s.1
  respected := sNodeAdditionRequestExample
  broken := { sNodeAdditionRequestExample with facts := [{ what := "the sender asks for resources to be prepared for the dual connectivity of this UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestSaysWhatIsSo.watch : Watch sNodeAdditionRequestSaysWhatIsSo where read := sent "S-NODE ADDITION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeAdditionRequestUse : Rule (Handled "S-NODE ADDITION REQUEST") where
  sources := [⟨"38.423", "9.1.2.1"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.due sNodeAdditionRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeAdditionRequestDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "UE Security Capabilities" 7, num "S-NG-RAN node Security Key" 7, num "S-NG-RAN node UE Aggregate Maximum Bit Rate" 7, list "PDU Session Resources To Be Added List" [[num "PDU Session ID" 7, num "S-NSSAI" 7]], raw "M-NG-RAN node to S-NG-RAN node Container" [1], group "Conditional PSCell Addition Information Request" [num "Maximum Number of PSCells To Prepare" 1, num "S-CPAC Request Information" 7]], { what := "uses the IE", yes := false, ie := ["S-NG-RAN node Security Key"] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "UE Security Capabilities" 7, num "S-NG-RAN node Security Key" 7, num "S-NG-RAN node UE Aggregate Maximum Bit Rate" 7, list "PDU Session Resources To Be Added List" [[num "PDU Session ID" 7, num "S-NSSAI" 7]], raw "M-NG-RAN node to S-NG-RAN node Container" [1], group "Conditional PSCell Addition Information Request" [num "Maximum Number of PSCells To Prepare" 1, num "S-CPAC Request Information" 7]], { what := "uses the IE", ie := ["S-NG-RAN node Security Key"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestUse.watch : Watch sNodeAdditionRequestUse where read := handled "S-NODE ADDITION REQUEST"

/-! ## 9.1.2.2 S-NODE ADDITION REQUEST ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeAdditionRequestAcknowledgePassage : Rule (BetweenRoles "S-NODE ADDITION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.2"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestAcknowledgePassage.watch : Watch sNodeAdditionRequestAcknowledgePassage where read := passages "S-NODE ADDITION REQUEST ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeAdditionRequestAcknowledgeComposition : Rule (MessageSent "S-NODE ADDITION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.2"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeAdditionRequestAcknowledgeTable.missing x.ies = [] ∧ sNodeAdditionRequestAcknowledgeTable.outside x.ies = [] ∧ sNodeAdditionRequestAcknowledgeTable.invalid x.ies = [] ∧ sNodeAdditionRequestAcknowledgeTable.misassigned x.criticality = []
  respected := sNodeAdditionRequestAcknowledgeExample
  broken := { sNodeAdditionRequestAcknowledgeExample with ies := sNodeAdditionRequestAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestAcknowledgeComposition.watch : Watch sNodeAdditionRequestAcknowledgeComposition where read := sent "S-NODE ADDITION REQUEST ACKNOWLEDGE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeAdditionRequestAcknowledgeContentAsSaid : Rule (MessageSent "S-NODE ADDITION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.2"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.filled sNodeAdditionRequestAcknowledgeContents ≠ []
  demands x := x.misfilled sNodeAdditionRequestAcknowledgeContents = []
  respected := sNodeAdditionRequestAcknowledgeExample
  broken := { sNodeAdditionRequestAcknowledgeExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]], group "S-NG-RAN node to M-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestAcknowledgeContentAsSaid.watch : Watch sNodeAdditionRequestAcknowledgeContentAsSaid where read := sent "S-NODE ADDITION REQUEST ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev sNodeAdditionRequestAcknowledgeSaysWhatIsSo : Rule (MessageSent "S-NODE ADDITION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.2"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeAdditionRequestAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeAdditionRequestAcknowledgeMeanings, s.2 = s.1
  respected := sNodeAdditionRequestAcknowledgeExample
  broken := { sNodeAdditionRequestAcknowledgeExample with facts := [{ what := "the sender confirms the preparation of the addition of the S-NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestAcknowledgeSaysWhatIsSo.watch : Watch sNodeAdditionRequestAcknowledgeSaysWhatIsSo where read := sent "S-NODE ADDITION REQUEST ACKNOWLEDGE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeAdditionRequestAcknowledgeUse : Rule (Handled "S-NODE ADDITION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.2"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.due sNodeAdditionRequestAcknowledgeDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeAdditionRequestAcknowledgeDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]], raw "S-NG-RAN node to M-NG-RAN node Container" [1]], { what := "applies the abnormal conditions of 8.3.1.4 to the item", ie := ["PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], place := [1] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]], raw "S-NG-RAN node to M-NG-RAN node Container" [1]], { what := "applies the abnormal conditions of 8.3.1.4 to the item", yes := false, ie := ["PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestAcknowledgeUse.watch : Watch sNodeAdditionRequestAcknowledgeUse where read := handled "S-NODE ADDITION REQUEST ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, S-NODE ADDITION REQUEST, and that nothing has answered yet. -/
abbrev sNodeAdditionRequestAcknowledgeAnswers : Rule (Reply "S-NODE ADDITION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.2"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE ADDITION REQUEST" ∈ x.asked
  respected := ⟨["S-NODE ADDITION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestAcknowledgeAnswers.watch : Watch sNodeAdditionRequestAcknowledgeAnswers where read := answers "S-NODE ADDITION REQUEST ACKNOWLEDGE" ["S-NODE ADDITION REQUEST"] ["S-NODE ADDITION REQUEST ACKNOWLEDGE", "S-NODE ADDITION REQUEST REJECT"]

/-! ## 9.1.2.3 S-NODE ADDITION REQUEST REJECT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeAdditionRequestRejectPassage : Rule (BetweenRoles "S-NODE ADDITION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.3"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestRejectPassage.watch : Watch sNodeAdditionRequestRejectPassage where read := passages "S-NODE ADDITION REQUEST REJECT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeAdditionRequestRejectComposition : Rule (MessageSent "S-NODE ADDITION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.3"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeAdditionRequestRejectTable.missing x.ies = [] ∧ sNodeAdditionRequestRejectTable.outside x.ies = [] ∧ sNodeAdditionRequestRejectTable.invalid x.ies = [] ∧ sNodeAdditionRequestRejectTable.misassigned x.criticality = []
  respected := sNodeAdditionRequestRejectExample
  broken := { sNodeAdditionRequestRejectExample with ies := sNodeAdditionRequestRejectExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestRejectComposition.watch : Watch sNodeAdditionRequestRejectComposition where read := sent "S-NODE ADDITION REQUEST REJECT"

/-- What the message says is so for its sender. -/
abbrev sNodeAdditionRequestRejectSaysWhatIsSo : Rule (MessageSent "S-NODE ADDITION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.3"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeAdditionRequestRejectMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeAdditionRequestRejectMeanings, s.2 = s.1
  respected := sNodeAdditionRequestRejectExample
  broken := { sNodeAdditionRequestRejectExample with facts := [{ what := "the preparation of the addition of the S-NG-RAN node has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestRejectSaysWhatIsSo.watch : Watch sNodeAdditionRequestRejectSaysWhatIsSo where read := sent "S-NODE ADDITION REQUEST REJECT"

/-- This message is sent for a request that the other node sent, S-NODE ADDITION REQUEST, and that nothing has answered yet. -/
abbrev sNodeAdditionRequestRejectAnswers : Rule (Reply "S-NODE ADDITION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.3"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE ADDITION REQUEST" ∈ x.asked
  respected := ⟨["S-NODE ADDITION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeAdditionRequestRejectAnswers.watch : Watch sNodeAdditionRequestRejectAnswers where read := answers "S-NODE ADDITION REQUEST REJECT" ["S-NODE ADDITION REQUEST"] ["S-NODE ADDITION REQUEST ACKNOWLEDGE", "S-NODE ADDITION REQUEST REJECT"]

/-! ## 9.1.2.4 S-NODE RECONFIGURATION COMPLETE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeReconfigurationCompletePassage : Rule (BetweenRoles "S-NODE RECONFIGURATION COMPLETE") where
  sources := [⟨"38.423", "9.1.2.4"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReconfigurationCompletePassage.watch : Watch sNodeReconfigurationCompletePassage where read := passages "S-NODE RECONFIGURATION COMPLETE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeReconfigurationCompleteComposition : Rule (MessageSent "S-NODE RECONFIGURATION COMPLETE") where
  sources := [⟨"38.423", "9.1.2.4"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeReconfigurationCompleteTable.missing x.ies = [] ∧ sNodeReconfigurationCompleteTable.outside x.ies = [] ∧ sNodeReconfigurationCompleteTable.invalid x.ies = [] ∧ sNodeReconfigurationCompleteTable.misassigned x.criticality = []
  respected := sNodeReconfigurationCompleteExample
  broken := { sNodeReconfigurationCompleteExample with ies := sNodeReconfigurationCompleteExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReconfigurationCompleteComposition.watch : Watch sNodeReconfigurationCompleteComposition where read := sent "S-NODE RECONFIGURATION COMPLETE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeReconfigurationCompleteContentAsSaid : Rule (MessageSent "S-NODE RECONFIGURATION COMPLETE") where
  sources := [⟨"38.423", "9.1.2.4"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled sNodeReconfigurationCompleteContents ≠ []
  demands x := x.misfilled sNodeReconfigurationCompleteContents = []
  respected := sNodeReconfigurationCompleteExample
  broken := { sNodeReconfigurationCompleteExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "Response Information" [group "Configuration successfully applied" [group "M-NG-RAN node to S-NG-RAN node Container" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReconfigurationCompleteContentAsSaid.watch : Watch sNodeReconfigurationCompleteContentAsSaid where read := sent "S-NODE RECONFIGURATION COMPLETE"

/-- What the message says is so for its sender. -/
abbrev sNodeReconfigurationCompleteSaysWhatIsSo : Rule (MessageSent "S-NODE RECONFIGURATION COMPLETE") where
  sources := [⟨"38.423", "9.1.2.4"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeReconfigurationCompleteMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeReconfigurationCompleteMeanings, s.2 = s.1
  respected := sNodeReconfigurationCompleteExample
  broken := { sNodeReconfigurationCompleteExample with facts := [{ what := "the message tells whether the UE applied the configuration that the S-NG-RAN node asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReconfigurationCompleteSaysWhatIsSo.watch : Watch sNodeReconfigurationCompleteSaysWhatIsSo where read := sent "S-NODE RECONFIGURATION COMPLETE"

/-! ## 9.1.2.5 S-NODE MODIFICATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeModificationRequestPassage : Rule (BetweenRoles "S-NODE MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.5"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestPassage.watch : Watch sNodeModificationRequestPassage where read := passages "S-NODE MODIFICATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeModificationRequestComposition : Rule (MessageSent "S-NODE MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.5"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeModificationRequestTable.missing x.ies = [] ∧ sNodeModificationRequestTable.outside x.ies = [] ∧ sNodeModificationRequestTable.invalid x.ies = [] ∧ sNodeModificationRequestTable.misassigned x.criticality = []
  respected := sNodeModificationRequestExample
  broken := { sNodeModificationRequestExample with ies := sNodeModificationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestComposition.watch : Watch sNodeModificationRequestComposition where read := sent "S-NODE MODIFICATION REQUEST"

/-- In this case the IE may be there. -/
abbrev sNodeModificationRequestIesAllowed : Rule (MessageSent "S-NODE MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.5"⟩]
  strength := .may
  actors := ["M-NG-RAN node"]
  applies x := ∃ c ∈ x.cases sNodeModificationRequestAllowed, c.1 = true
  demands x := (true, true) ∈ x.cases sNodeModificationRequestAllowed
  respected := sNodeModificationRequestExample
  broken := { sNodeModificationRequestExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7], facts := [{ what := "the receiver is the candidate SN" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestIesAllowed.watch : Watch sNodeModificationRequestIesAllowed where read := sent "S-NODE MODIFICATION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeModificationRequestContentAsSaid : Rule (MessageSent "S-NODE MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.5"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled sNodeModificationRequestContents ≠ []
  demands x := x.misfilled sNodeModificationRequestContents = []
  respected := sNodeModificationRequestExample
  broken := { sNodeModificationRequestExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestContentAsSaid.watch : Watch sNodeModificationRequestContentAsSaid where read := sent "S-NODE MODIFICATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev sNodeModificationRequestSaysWhatIsSo : Rule (MessageSent "S-NODE MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.5"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeModificationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeModificationRequestMeanings, s.2 = s.1
  respected := sNodeModificationRequestExample
  broken := { sNodeModificationRequestExample with facts := [{ what := "the sender asks to prepare a modification of the resources of the S-NG-RAN node for this UE, or asks for the current SCG configuration, or gives information related to an S-RLF", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestSaysWhatIsSo.watch : Watch sNodeModificationRequestSaysWhatIsSo where read := sent "S-NODE MODIFICATION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeModificationRequestUse : Rule (Handled "S-NODE MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.5"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.due sNodeModificationRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeModificationRequestDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "UE Context Information" [num "S-NG-RAN node Security Key" 7], group "Conditional PSCell Addition Information Modification Request" [num "S-CPAC Request Information" 7]], { what := "uses the IE", yes := false, ie := ["UE Context Information", "S-NG-RAN node Security Key"] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "UE Context Information" [num "S-NG-RAN node Security Key" 7], group "Conditional PSCell Addition Information Modification Request" [num "S-CPAC Request Information" 7]], { what := "uses the IE", ie := ["UE Context Information", "S-NG-RAN node Security Key"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestUse.watch : Watch sNodeModificationRequestUse where read := handled "S-NODE MODIFICATION REQUEST"

/-! ## 9.1.2.6 S-NODE MODIFICATION REQUEST ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeModificationRequestAcknowledgePassage : Rule (BetweenRoles "S-NODE MODIFICATION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.6"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestAcknowledgePassage.watch : Watch sNodeModificationRequestAcknowledgePassage where read := passages "S-NODE MODIFICATION REQUEST ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeModificationRequestAcknowledgeComposition : Rule (MessageSent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.6"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeModificationRequestAcknowledgeTable.missing x.ies = [] ∧ sNodeModificationRequestAcknowledgeTable.outside x.ies = [] ∧ sNodeModificationRequestAcknowledgeTable.invalid x.ies = [] ∧ sNodeModificationRequestAcknowledgeTable.misassigned x.criticality = []
  respected := sNodeModificationRequestAcknowledgeExample
  broken := { sNodeModificationRequestAcknowledgeExample with ies := sNodeModificationRequestAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestAcknowledgeComposition.watch : Watch sNodeModificationRequestAcknowledgeComposition where read := sent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE"

/-- In this case the IE may be there. -/
abbrev sNodeModificationRequestAcknowledgeIesAllowed : Rule (MessageSent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.6"⟩]
  strength := .may
  actors := ["S-NG-RAN node"]
  applies x := ∃ c ∈ x.cases sNodeModificationRequestAcknowledgeAllowed, c.1 = true
  demands x := (true, true) ∈ x.cases sNodeModificationRequestAcknowledgeAllowed
  respected := sNodeModificationRequestAcknowledgeExample
  broken := { sNodeModificationRequestAcknowledgeExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7], facts := [{ what := "the sender is the target SN" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestAcknowledgeIesAllowed.watch : Watch sNodeModificationRequestAcknowledgeIesAllowed where read := sent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeModificationRequestAcknowledgeContentAsSaid : Rule (MessageSent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.6"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.filled sNodeModificationRequestAcknowledgeContents ≠ []
  demands x := x.misfilled sNodeModificationRequestAcknowledgeContents = []
  respected := sNodeModificationRequestAcknowledgeExample
  broken := { sNodeModificationRequestAcknowledgeExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestAcknowledgeContentAsSaid.watch : Watch sNodeModificationRequestAcknowledgeContentAsSaid where read := sent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev sNodeModificationRequestAcknowledgeSaysWhatIsSo : Rule (MessageSent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.6"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeModificationRequestAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeModificationRequestAcknowledgeMeanings, s.2 = s.1
  respected := sNodeModificationRequestAcknowledgeExample
  broken := { sNodeModificationRequestAcknowledgeExample with facts := [{ what := "the sender confirms the request to modify its resources for this UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestAcknowledgeSaysWhatIsSo.watch : Watch sNodeModificationRequestAcknowledgeSaysWhatIsSo where read := sent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeModificationRequestAcknowledgeUse : Rule (Handled "S-NODE MODIFICATION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.6"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.due sNodeModificationRequestAcknowledgeDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeModificationRequestAcknowledgeDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "PDU Session Resources Admitted List" [list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]]]], { what := "applies the abnormal conditions of 8.3.3.4 to the item", ie := ["PDU Session Resources Admitted List", "PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], place := [1] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "PDU Session Resources Admitted List" [list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]]]], { what := "applies the abnormal conditions of 8.3.3.4 to the item", yes := false, ie := ["PDU Session Resources Admitted List", "PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestAcknowledgeUse.watch : Watch sNodeModificationRequestAcknowledgeUse where read := handled "S-NODE MODIFICATION REQUEST ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, S-NODE MODIFICATION REQUEST, and that nothing has answered yet. -/
abbrev sNodeModificationRequestAcknowledgeAnswers : Rule (Reply "S-NODE MODIFICATION REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.6"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["S-NODE MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestAcknowledgeAnswers.watch : Watch sNodeModificationRequestAcknowledgeAnswers where read := answers "S-NODE MODIFICATION REQUEST ACKNOWLEDGE" ["S-NODE MODIFICATION REQUEST"] ["S-NODE MODIFICATION REQUEST ACKNOWLEDGE", "S-NODE MODIFICATION REQUEST REJECT"]

/-! ## 9.1.2.7 S-NODE MODIFICATION REQUEST REJECT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeModificationRequestRejectPassage : Rule (BetweenRoles "S-NODE MODIFICATION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.7"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestRejectPassage.watch : Watch sNodeModificationRequestRejectPassage where read := passages "S-NODE MODIFICATION REQUEST REJECT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeModificationRequestRejectComposition : Rule (MessageSent "S-NODE MODIFICATION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.7"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeModificationRequestRejectTable.missing x.ies = [] ∧ sNodeModificationRequestRejectTable.outside x.ies = [] ∧ sNodeModificationRequestRejectTable.invalid x.ies = [] ∧ sNodeModificationRequestRejectTable.misassigned x.criticality = []
  respected := sNodeModificationRequestRejectExample
  broken := { sNodeModificationRequestRejectExample with ies := sNodeModificationRequestRejectExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestRejectComposition.watch : Watch sNodeModificationRequestRejectComposition where read := sent "S-NODE MODIFICATION REQUEST REJECT"

/-- What the message says is so for its sender. -/
abbrev sNodeModificationRequestRejectSaysWhatIsSo : Rule (MessageSent "S-NODE MODIFICATION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.7"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeModificationRequestRejectMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeModificationRequestRejectMeanings, s.2 = s.1
  respected := sNodeModificationRequestRejectExample
  broken := { sNodeModificationRequestRejectExample with facts := [{ what := "the preparation of the modification of the S-NG-RAN node, which the M-NG-RAN node initiated, has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestRejectSaysWhatIsSo.watch : Watch sNodeModificationRequestRejectSaysWhatIsSo where read := sent "S-NODE MODIFICATION REQUEST REJECT"

/-- This message is sent for a request that the other node sent, S-NODE MODIFICATION REQUEST, and that nothing has answered yet. -/
abbrev sNodeModificationRequestRejectAnswers : Rule (Reply "S-NODE MODIFICATION REQUEST REJECT") where
  sources := [⟨"38.423", "9.1.2.7"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["S-NODE MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequestRejectAnswers.watch : Watch sNodeModificationRequestRejectAnswers where read := answers "S-NODE MODIFICATION REQUEST REJECT" ["S-NODE MODIFICATION REQUEST"] ["S-NODE MODIFICATION REQUEST ACKNOWLEDGE", "S-NODE MODIFICATION REQUEST REJECT"]

/-! ## 9.1.2.8 S-NODE MODIFICATION REQUIRED -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeModificationRequiredPassage : Rule (BetweenRoles "S-NODE MODIFICATION REQUIRED") where
  sources := [⟨"38.423", "9.1.2.8"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequiredPassage.watch : Watch sNodeModificationRequiredPassage where read := passages "S-NODE MODIFICATION REQUIRED"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeModificationRequiredComposition : Rule (MessageSent "S-NODE MODIFICATION REQUIRED") where
  sources := [⟨"38.423", "9.1.2.8"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeModificationRequiredTable.missing x.ies = [] ∧ sNodeModificationRequiredTable.outside x.ies = [] ∧ sNodeModificationRequiredTable.invalid x.ies = [] ∧ sNodeModificationRequiredTable.misassigned x.criticality = []
  respected := sNodeModificationRequiredExample
  broken := { sNodeModificationRequiredExample with ies := sNodeModificationRequiredExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequiredComposition.watch : Watch sNodeModificationRequiredComposition where read := sent "S-NODE MODIFICATION REQUIRED"

/-- In this case the IE may be there. -/
abbrev sNodeModificationRequiredIesAllowed : Rule (MessageSent "S-NODE MODIFICATION REQUIRED") where
  sources := [⟨"38.423", "9.1.2.8"⟩]
  strength := .may
  actors := ["S-NG-RAN node"]
  applies x := ∃ c ∈ x.cases sNodeModificationRequiredAllowed, c.1 = true
  demands x := (true, true) ∈ x.cases sNodeModificationRequiredAllowed
  respected := sNodeModificationRequiredExample
  broken := { sNodeModificationRequiredExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7], facts := [{ what := "the sender is the candidate SN" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequiredIesAllowed.watch : Watch sNodeModificationRequiredIesAllowed where read := sent "S-NODE MODIFICATION REQUIRED"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeModificationRequiredContentAsSaid : Rule (MessageSent "S-NODE MODIFICATION REQUIRED") where
  sources := [⟨"38.423", "9.1.2.8"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.filled sNodeModificationRequiredContents ≠ []
  demands x := x.misfilled sNodeModificationRequiredContents = []
  respected := sNodeModificationRequiredExample
  broken := { sNodeModificationRequiredExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequiredContentAsSaid.watch : Watch sNodeModificationRequiredContentAsSaid where read := sent "S-NODE MODIFICATION REQUIRED"

/-- What the message says is so for its sender. -/
abbrev sNodeModificationRequiredSaysWhatIsSo : Rule (MessageSent "S-NODE MODIFICATION REQUIRED") where
  sources := [⟨"38.423", "9.1.2.8"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeModificationRequiredMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeModificationRequiredMeanings, s.2 = s.1
  respected := sNodeModificationRequiredExample
  broken := { sNodeModificationRequiredExample with facts := [{ what := "the sender asks for a modification of its resources for this UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequiredSaysWhatIsSo.watch : Watch sNodeModificationRequiredSaysWhatIsSo where read := sent "S-NODE MODIFICATION REQUIRED"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeModificationRequiredUse : Rule (Handled "S-NODE MODIFICATION REQUIRED") where
  sources := [⟨"38.423", "9.1.2.8"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.due sNodeModificationRequiredDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeModificationRequiredDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, list "PDU Session Resources To Be Modified List" [[num "PDU Session ID" 7]]], { what := "applies the abnormal conditions of 8.3.4.4 to the item", ie := ["PDU Session Resources To Be Modified List", "PDU Session Resource Modification Required Info - SN terminated"], place := [1] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, list "PDU Session Resources To Be Modified List" [[num "PDU Session ID" 7]]], { what := "applies the abnormal conditions of 8.3.4.4 to the item", yes := false, ie := ["PDU Session Resources To Be Modified List", "PDU Session Resource Modification Required Info - SN terminated"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRequiredUse.watch : Watch sNodeModificationRequiredUse where read := handled "S-NODE MODIFICATION REQUIRED"

/-! ## 9.1.2.9 S-NODE MODIFICATION CONFIRM -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeModificationConfirmPassage : Rule (BetweenRoles "S-NODE MODIFICATION CONFIRM") where
  sources := [⟨"38.423", "9.1.2.9"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationConfirmPassage.watch : Watch sNodeModificationConfirmPassage where read := passages "S-NODE MODIFICATION CONFIRM"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeModificationConfirmComposition : Rule (MessageSent "S-NODE MODIFICATION CONFIRM") where
  sources := [⟨"38.423", "9.1.2.9"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeModificationConfirmTable.missing x.ies = [] ∧ sNodeModificationConfirmTable.outside x.ies = [] ∧ sNodeModificationConfirmTable.invalid x.ies = [] ∧ sNodeModificationConfirmTable.misassigned x.criticality = []
  respected := sNodeModificationConfirmExample
  broken := { sNodeModificationConfirmExample with ies := sNodeModificationConfirmExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationConfirmComposition.watch : Watch sNodeModificationConfirmComposition where read := sent "S-NODE MODIFICATION CONFIRM"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeModificationConfirmContentAsSaid : Rule (MessageSent "S-NODE MODIFICATION CONFIRM") where
  sources := [⟨"38.423", "9.1.2.9"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled sNodeModificationConfirmContents ≠ []
  demands x := x.misfilled sNodeModificationConfirmContents = []
  respected := sNodeModificationConfirmExample
  broken := { sNodeModificationConfirmExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationConfirmContentAsSaid.watch : Watch sNodeModificationConfirmContentAsSaid where read := sent "S-NODE MODIFICATION CONFIRM"

/-- What the message says is so for its sender. -/
abbrev sNodeModificationConfirmSaysWhatIsSo : Rule (MessageSent "S-NODE MODIFICATION CONFIRM") where
  sources := [⟨"38.423", "9.1.2.9"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeModificationConfirmMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeModificationConfirmMeanings, s.2 = s.1
  respected := sNodeModificationConfirmExample
  broken := { sNodeModificationConfirmExample with facts := [{ what := "the modification has succeeded", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationConfirmSaysWhatIsSo.watch : Watch sNodeModificationConfirmSaysWhatIsSo where read := sent "S-NODE MODIFICATION CONFIRM"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeModificationConfirmUse : Rule (Handled "S-NODE MODIFICATION CONFIRM") where
  sources := [⟨"38.423", "9.1.2.9"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.due sNodeModificationConfirmDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeModificationConfirmDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU sessions Admitted To Be Modified List" [[num "PDU Session ID" 7]]], { what := "applies the abnormal conditions of 8.3.4.4 to the item", ie := ["PDU sessions Admitted To Be Modified List", "PDU Session Resource Modification Confirm Info - SN terminated"], place := [1] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU sessions Admitted To Be Modified List" [[num "PDU Session ID" 7]]], { what := "applies the abnormal conditions of 8.3.4.4 to the item", yes := false, ie := ["PDU sessions Admitted To Be Modified List", "PDU Session Resource Modification Confirm Info - SN terminated"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationConfirmUse.watch : Watch sNodeModificationConfirmUse where read := handled "S-NODE MODIFICATION CONFIRM"

/-- This message is sent for a request that the other node sent, S-NODE MODIFICATION REQUIRED, and that nothing has answered yet. -/
abbrev sNodeModificationConfirmAnswers : Rule (Reply "S-NODE MODIFICATION CONFIRM") where
  sources := [⟨"38.423", "9.1.2.9"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE MODIFICATION REQUIRED" ∈ x.asked
  respected := ⟨["S-NODE MODIFICATION REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationConfirmAnswers.watch : Watch sNodeModificationConfirmAnswers where read := answers "S-NODE MODIFICATION CONFIRM" ["S-NODE MODIFICATION REQUIRED"] ["S-NODE MODIFICATION CONFIRM", "S-NODE MODIFICATION REFUSE"]

/-! ## 9.1.2.10 S-NODE MODIFICATION REFUSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeModificationRefusePassage : Rule (BetweenRoles "S-NODE MODIFICATION REFUSE") where
  sources := [⟨"38.423", "9.1.2.10"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRefusePassage.watch : Watch sNodeModificationRefusePassage where read := passages "S-NODE MODIFICATION REFUSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeModificationRefuseComposition : Rule (MessageSent "S-NODE MODIFICATION REFUSE") where
  sources := [⟨"38.423", "9.1.2.10"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeModificationRefuseTable.missing x.ies = [] ∧ sNodeModificationRefuseTable.outside x.ies = [] ∧ sNodeModificationRefuseTable.invalid x.ies = [] ∧ sNodeModificationRefuseTable.misassigned x.criticality = []
  respected := sNodeModificationRefuseExample
  broken := { sNodeModificationRefuseExample with ies := sNodeModificationRefuseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRefuseComposition.watch : Watch sNodeModificationRefuseComposition where read := sent "S-NODE MODIFICATION REFUSE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeModificationRefuseContentAsSaid : Rule (MessageSent "S-NODE MODIFICATION REFUSE") where
  sources := [⟨"38.423", "9.1.2.10"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled sNodeModificationRefuseContents ≠ []
  demands x := x.misfilled sNodeModificationRefuseContents = []
  respected := sNodeModificationRefuseExample
  broken := { sNodeModificationRefuseExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRefuseContentAsSaid.watch : Watch sNodeModificationRefuseContentAsSaid where read := sent "S-NODE MODIFICATION REFUSE"

/-- What the message says is so for its sender. -/
abbrev sNodeModificationRefuseSaysWhatIsSo : Rule (MessageSent "S-NODE MODIFICATION REFUSE") where
  sources := [⟨"38.423", "9.1.2.10"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeModificationRefuseMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeModificationRefuseMeanings, s.2 = s.1
  respected := sNodeModificationRefuseExample
  broken := { sNodeModificationRefuseExample with facts := [{ what := "the modification of the S-NG-RAN node, which this node initiated, has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRefuseSaysWhatIsSo.watch : Watch sNodeModificationRefuseSaysWhatIsSo where read := sent "S-NODE MODIFICATION REFUSE"

/-- This message is sent for a request that the other node sent, S-NODE MODIFICATION REQUIRED, and that nothing has answered yet. -/
abbrev sNodeModificationRefuseAnswers : Rule (Reply "S-NODE MODIFICATION REFUSE") where
  sources := [⟨"38.423", "9.1.2.10"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE MODIFICATION REQUIRED" ∈ x.asked
  respected := ⟨["S-NODE MODIFICATION REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeModificationRefuseAnswers.watch : Watch sNodeModificationRefuseAnswers where read := answers "S-NODE MODIFICATION REFUSE" ["S-NODE MODIFICATION REQUIRED"] ["S-NODE MODIFICATION CONFIRM", "S-NODE MODIFICATION REFUSE"]

end FiveG.Xnap
