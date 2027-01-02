import FiveG.Xnap.SecondaryNodeChangeTables

/-! XnAP, change and release of the S-NG-RAN node, counter check and RRC transfer: the rules of 38.423 9.1.2.11 to 9.1.2.20. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.2.11 S-NODE CHANGE REQUIRED -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeChangeRequiredPassage : Rule (BetweenRoles "S-NODE CHANGE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.11"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRequiredPassage.watch : Watch sNodeChangeRequiredPassage where read := passages "S-NODE CHANGE REQUIRED"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeChangeRequiredComposition : Rule (MessageSent "S-NODE CHANGE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.11"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeChangeRequiredTable.missing x.ies = [] ∧ sNodeChangeRequiredTable.outside x.ies = [] ∧ sNodeChangeRequiredTable.invalid x.ies = [] ∧ sNodeChangeRequiredTable.misassigned x.criticality = []
  respected := sNodeChangeRequiredExample
  broken := { sNodeChangeRequiredExample with ies := sNodeChangeRequiredExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRequiredComposition.watch : Watch sNodeChangeRequiredComposition where read := sent "S-NODE CHANGE REQUIRED"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeChangeRequiredContentAsSaid : Rule (MessageSent "S-NODE CHANGE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.11"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.filled sNodeChangeRequiredContents ≠ []
  demands x := x.misfilled sNodeChangeRequiredContents = []
  respected := sNodeChangeRequiredExample
  broken := { sNodeChangeRequiredExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Target S-NG-RAN node ID" 7, num "Cause" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRequiredContentAsSaid.watch : Watch sNodeChangeRequiredContentAsSaid where read := sent "S-NODE CHANGE REQUIRED"

/-- What the message says is so for its sender. -/
abbrev sNodeChangeRequiredSaysWhatIsSo : Rule (MessageSent "S-NODE CHANGE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.11"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeChangeRequiredMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeChangeRequiredMeanings, s.2 = s.1
  respected := sNodeChangeRequiredExample
  broken := { sNodeChangeRequiredExample with facts := [{ what := "the sender triggers a change of the S-NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRequiredSaysWhatIsSo.watch : Watch sNodeChangeRequiredSaysWhatIsSo where read := sent "S-NODE CHANGE REQUIRED"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeChangeRequiredUse : Rule (Handled "S-NODE CHANGE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.11"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.due sNodeChangeRequiredDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeChangeRequiredDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Target S-NG-RAN node ID" 7, num "Cause" 7, raw "S-NG-RAN node to M-NG-RAN node Container" [1], group "Conditional PSCell Change Information Required" [list "Multiple Target S-NG-RAN Node List" [[num "Target S-NG-RAN node ID" 7, word "CPC Indicator" "CPC-initiation", num "Maximum Number of PSCells To Prepare" 1, raw "S-NG-RAN node to M-NG-RAN node Container" [1]]]]], { what := "uses the IE", yes := false, ie := ["Target S-NG-RAN node ID"] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Target S-NG-RAN node ID" 7, num "Cause" 7, raw "S-NG-RAN node to M-NG-RAN node Container" [1], group "Conditional PSCell Change Information Required" [list "Multiple Target S-NG-RAN Node List" [[num "Target S-NG-RAN node ID" 7, word "CPC Indicator" "CPC-initiation", num "Maximum Number of PSCells To Prepare" 1, raw "S-NG-RAN node to M-NG-RAN node Container" [1]]]]], { what := "uses the IE", ie := ["Target S-NG-RAN node ID"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRequiredUse.watch : Watch sNodeChangeRequiredUse where read := handled "S-NODE CHANGE REQUIRED"

/-! ## 9.1.2.12 S-NODE CHANGE CONFIRM -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeChangeConfirmPassage : Rule (BetweenRoles "S-NODE CHANGE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.12"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeConfirmPassage.watch : Watch sNodeChangeConfirmPassage where read := passages "S-NODE CHANGE CONFIRM"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeChangeConfirmComposition : Rule (MessageSent "S-NODE CHANGE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.12"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeChangeConfirmTable.missing x.ies = [] ∧ sNodeChangeConfirmTable.outside x.ies = [] ∧ sNodeChangeConfirmTable.invalid x.ies = [] ∧ sNodeChangeConfirmTable.misassigned x.criticality = []
  respected := sNodeChangeConfirmExample
  broken := { sNodeChangeConfirmExample with ies := sNodeChangeConfirmExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeConfirmComposition.watch : Watch sNodeChangeConfirmComposition where read := sent "S-NODE CHANGE CONFIRM"

/-- An IE is not there but in the case that the clause names for it. -/
abbrev sNodeChangeConfirmIesInTheirCase : Rule (MessageSent "S-NODE CHANGE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.12"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.cases sNodeChangeConfirmConditions ≠ []
  demands x := x.withheld sNodeChangeConfirmConditions = [] ∧ x.uncalled sNodeChangeConfirmConditions = []
  respected := sNodeChangeConfirmExample
  broken := { sNodeChangeConfirmExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session SN Change Confirm List" [[num "PDU Session ID" 7, list "Additional List of PDU Session Resource Change Confirm Info - SN Terminated" [[num "PDU Session Resource Change Confirm Info - SN terminated" 7]]]]], facts := [{ what := "several candidate target SNs are prepared, in an inter-SN CPC or an inter-SN SCG LTM that the SN initiated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeConfirmIesInTheirCase.watch : Watch sNodeChangeConfirmIesInTheirCase where read := sent "S-NODE CHANGE CONFIRM"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeChangeConfirmContentAsSaid : Rule (MessageSent "S-NODE CHANGE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.12"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled sNodeChangeConfirmContents ≠ []
  demands x := x.misfilled sNodeChangeConfirmContents = []
  respected := sNodeChangeConfirmExample
  broken := { sNodeChangeConfirmExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeConfirmContentAsSaid.watch : Watch sNodeChangeConfirmContentAsSaid where read := sent "S-NODE CHANGE CONFIRM"

/-- What the message says is so for its sender. -/
abbrev sNodeChangeConfirmSaysWhatIsSo : Rule (MessageSent "S-NODE CHANGE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.12"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeChangeConfirmMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeChangeConfirmMeanings, s.2 = s.1
  respected := sNodeChangeConfirmExample
  broken := { sNodeChangeConfirmExample with facts := [{ what := "the preparation of the change of the S-NG-RAN node, which this node initiated, has succeeded", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeConfirmSaysWhatIsSo.watch : Watch sNodeChangeConfirmSaysWhatIsSo where read := sent "S-NODE CHANGE CONFIRM"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev sNodeChangeConfirmUse : Rule (Handled "S-NODE CHANGE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.12"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.due sNodeChangeConfirmDuties ≠ []
  demands x := ∀ yes ∈ x.due sNodeChangeConfirmDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session SN Change Confirm List" [[num "PDU Session ID" 7]]], { what := "applies the abnormal conditions of 8.3.5.4 to the item", ie := ["PDU Session SN Change Confirm List", "PDU Session Resource Change Confirm Info - SN terminated"], place := [1] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session SN Change Confirm List" [[num "PDU Session ID" 7]]], { what := "applies the abnormal conditions of 8.3.5.4 to the item", yes := false, ie := ["PDU Session SN Change Confirm List", "PDU Session Resource Change Confirm Info - SN terminated"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeConfirmUse.watch : Watch sNodeChangeConfirmUse where read := handled "S-NODE CHANGE CONFIRM"

/-- This message is sent for a request that the other node sent, S-NODE CHANGE REQUIRED, and that nothing has answered yet. -/
abbrev sNodeChangeConfirmAnswers : Rule (Reply "S-NODE CHANGE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.12"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE CHANGE REQUIRED" ∈ x.asked
  respected := ⟨["S-NODE CHANGE REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeConfirmAnswers.watch : Watch sNodeChangeConfirmAnswers where read := answers "S-NODE CHANGE CONFIRM" ["S-NODE CHANGE REQUIRED"] ["S-NODE CHANGE CONFIRM", "S-NODE CHANGE REFUSE"]

/-! ## 9.1.2.13 S-NODE CHANGE REFUSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeChangeRefusePassage : Rule (BetweenRoles "S-NODE CHANGE REFUSE") where
  sources := [⟨"38.423", "9.1.2.13"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRefusePassage.watch : Watch sNodeChangeRefusePassage where read := passages "S-NODE CHANGE REFUSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeChangeRefuseComposition : Rule (MessageSent "S-NODE CHANGE REFUSE") where
  sources := [⟨"38.423", "9.1.2.13"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeChangeRefuseTable.missing x.ies = [] ∧ sNodeChangeRefuseTable.outside x.ies = [] ∧ sNodeChangeRefuseTable.invalid x.ies = [] ∧ sNodeChangeRefuseTable.misassigned x.criticality = []
  respected := sNodeChangeRefuseExample
  broken := { sNodeChangeRefuseExample with ies := sNodeChangeRefuseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRefuseComposition.watch : Watch sNodeChangeRefuseComposition where read := sent "S-NODE CHANGE REFUSE"

/-- What the message says is so for its sender. -/
abbrev sNodeChangeRefuseSaysWhatIsSo : Rule (MessageSent "S-NODE CHANGE REFUSE") where
  sources := [⟨"38.423", "9.1.2.13"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeChangeRefuseMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeChangeRefuseMeanings, s.2 = s.1
  respected := sNodeChangeRefuseExample
  broken := { sNodeChangeRefuseExample with facts := [{ what := "the preparation of the change of the S-NG-RAN node, which this node initiated, has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRefuseSaysWhatIsSo.watch : Watch sNodeChangeRefuseSaysWhatIsSo where read := sent "S-NODE CHANGE REFUSE"

/-- This message is sent for a request that the other node sent, S-NODE CHANGE REQUIRED, and that nothing has answered yet. -/
abbrev sNodeChangeRefuseAnswers : Rule (Reply "S-NODE CHANGE REFUSE") where
  sources := [⟨"38.423", "9.1.2.13"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE CHANGE REQUIRED" ∈ x.asked
  respected := ⟨["S-NODE CHANGE REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeChangeRefuseAnswers.watch : Watch sNodeChangeRefuseAnswers where read := answers "S-NODE CHANGE REFUSE" ["S-NODE CHANGE REQUIRED"] ["S-NODE CHANGE CONFIRM", "S-NODE CHANGE REFUSE"]

/-! ## 9.1.2.14 S-NODE RELEASE REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeReleaseRequestPassage : Rule (BetweenRoles "S-NODE RELEASE REQUEST") where
  sources := [⟨"38.423", "9.1.2.14"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestPassage.watch : Watch sNodeReleaseRequestPassage where read := passages "S-NODE RELEASE REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeReleaseRequestComposition : Rule (MessageSent "S-NODE RELEASE REQUEST") where
  sources := [⟨"38.423", "9.1.2.14"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeReleaseRequestTable.missing x.ies = [] ∧ sNodeReleaseRequestTable.outside x.ies = [] ∧ sNodeReleaseRequestTable.invalid x.ies = [] ∧ sNodeReleaseRequestTable.misassigned x.criticality = []
  respected := sNodeReleaseRequestExample
  broken := { sNodeReleaseRequestExample with ies := sNodeReleaseRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestComposition.watch : Watch sNodeReleaseRequestComposition where read := sent "S-NODE RELEASE REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeReleaseRequestContentAsSaid : Rule (MessageSent "S-NODE RELEASE REQUEST") where
  sources := [⟨"38.423", "9.1.2.14"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled sNodeReleaseRequestContents ≠ []
  demands x := x.misfilled sNodeReleaseRequestContents = []
  respected := sNodeReleaseRequestExample
  broken := { sNodeReleaseRequestExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestContentAsSaid.watch : Watch sNodeReleaseRequestContentAsSaid where read := sent "S-NODE RELEASE REQUEST"

/-- What the message says is so for its sender. -/
abbrev sNodeReleaseRequestSaysWhatIsSo : Rule (MessageSent "S-NODE RELEASE REQUEST") where
  sources := [⟨"38.423", "9.1.2.14"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeReleaseRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeReleaseRequestMeanings, s.2 = s.1
  respected := sNodeReleaseRequestExample
  broken := { sNodeReleaseRequestExample with facts := [{ what := "the sender asks for resources to be released", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestSaysWhatIsSo.watch : Watch sNodeReleaseRequestSaysWhatIsSo where read := sent "S-NODE RELEASE REQUEST"

/-! ## 9.1.2.15 S-NODE RELEASE REQUEST ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeReleaseRequestAcknowledgePassage : Rule (BetweenRoles "S-NODE RELEASE REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.15"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestAcknowledgePassage.watch : Watch sNodeReleaseRequestAcknowledgePassage where read := passages "S-NODE RELEASE REQUEST ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeReleaseRequestAcknowledgeComposition : Rule (MessageSent "S-NODE RELEASE REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.15"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeReleaseRequestAcknowledgeTable.missing x.ies = [] ∧ sNodeReleaseRequestAcknowledgeTable.outside x.ies = [] ∧ sNodeReleaseRequestAcknowledgeTable.invalid x.ies = [] ∧ sNodeReleaseRequestAcknowledgeTable.misassigned x.criticality = []
  respected := sNodeReleaseRequestAcknowledgeExample
  broken := { sNodeReleaseRequestAcknowledgeExample with ies := sNodeReleaseRequestAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestAcknowledgeComposition.watch : Watch sNodeReleaseRequestAcknowledgeComposition where read := sent "S-NODE RELEASE REQUEST ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev sNodeReleaseRequestAcknowledgeSaysWhatIsSo : Rule (MessageSent "S-NODE RELEASE REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.15"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeReleaseRequestAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeReleaseRequestAcknowledgeMeanings, s.2 = s.1
  respected := sNodeReleaseRequestAcknowledgeExample
  broken := { sNodeReleaseRequestAcknowledgeExample with facts := [{ what := "the sender confirms the request to release its resources", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestAcknowledgeSaysWhatIsSo.watch : Watch sNodeReleaseRequestAcknowledgeSaysWhatIsSo where read := sent "S-NODE RELEASE REQUEST ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, S-NODE RELEASE REQUEST, and that nothing has answered yet. -/
abbrev sNodeReleaseRequestAcknowledgeAnswers : Rule (Reply "S-NODE RELEASE REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.2.15"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE RELEASE REQUEST" ∈ x.asked
  respected := ⟨["S-NODE RELEASE REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequestAcknowledgeAnswers.watch : Watch sNodeReleaseRequestAcknowledgeAnswers where read := answers "S-NODE RELEASE REQUEST ACKNOWLEDGE" ["S-NODE RELEASE REQUEST"] ["S-NODE RELEASE REQUEST ACKNOWLEDGE", "S-NODE RELEASE REJECT"]

/-! ## 9.1.2.16 S-NODE RELEASE REJECT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeReleaseRejectPassage : Rule (BetweenRoles "S-NODE RELEASE REJECT") where
  sources := [⟨"38.423", "9.1.2.16"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRejectPassage.watch : Watch sNodeReleaseRejectPassage where read := passages "S-NODE RELEASE REJECT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeReleaseRejectComposition : Rule (MessageSent "S-NODE RELEASE REJECT") where
  sources := [⟨"38.423", "9.1.2.16"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeReleaseRejectTable.missing x.ies = [] ∧ sNodeReleaseRejectTable.outside x.ies = [] ∧ sNodeReleaseRejectTable.invalid x.ies = [] ∧ sNodeReleaseRejectTable.misassigned x.criticality = []
  respected := sNodeReleaseRejectExample
  broken := { sNodeReleaseRejectExample with ies := sNodeReleaseRejectExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRejectComposition.watch : Watch sNodeReleaseRejectComposition where read := sent "S-NODE RELEASE REJECT"

/-- What the message says is so for its sender. -/
abbrev sNodeReleaseRejectSaysWhatIsSo : Rule (MessageSent "S-NODE RELEASE REJECT") where
  sources := [⟨"38.423", "9.1.2.16"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeReleaseRejectMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeReleaseRejectMeanings, s.2 = s.1
  respected := sNodeReleaseRejectExample
  broken := { sNodeReleaseRejectExample with facts := [{ what := "the sender rejects the request to release its resources", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRejectSaysWhatIsSo.watch : Watch sNodeReleaseRejectSaysWhatIsSo where read := sent "S-NODE RELEASE REJECT"

/-- This message is sent for a request that the other node sent, S-NODE RELEASE REQUEST, and that nothing has answered yet. -/
abbrev sNodeReleaseRejectAnswers : Rule (Reply "S-NODE RELEASE REJECT") where
  sources := [⟨"38.423", "9.1.2.16"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE RELEASE REQUEST" ∈ x.asked
  respected := ⟨["S-NODE RELEASE REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRejectAnswers.watch : Watch sNodeReleaseRejectAnswers where read := answers "S-NODE RELEASE REJECT" ["S-NODE RELEASE REQUEST"] ["S-NODE RELEASE REQUEST ACKNOWLEDGE", "S-NODE RELEASE REJECT"]

/-! ## 9.1.2.17 S-NODE RELEASE REQUIRED -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeReleaseRequiredPassage : Rule (BetweenRoles "S-NODE RELEASE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.17"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequiredPassage.watch : Watch sNodeReleaseRequiredPassage where read := passages "S-NODE RELEASE REQUIRED"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeReleaseRequiredComposition : Rule (MessageSent "S-NODE RELEASE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.17"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeReleaseRequiredTable.missing x.ies = [] ∧ sNodeReleaseRequiredTable.outside x.ies = [] ∧ sNodeReleaseRequiredTable.invalid x.ies = [] ∧ sNodeReleaseRequiredTable.misassigned x.criticality = []
  respected := sNodeReleaseRequiredExample
  broken := { sNodeReleaseRequiredExample with ies := sNodeReleaseRequiredExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequiredComposition.watch : Watch sNodeReleaseRequiredComposition where read := sent "S-NODE RELEASE REQUIRED"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev sNodeReleaseRequiredContentAsSaid : Rule (MessageSent "S-NODE RELEASE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.17"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.filled sNodeReleaseRequiredContents ≠ []
  demands x := x.misfilled sNodeReleaseRequiredContents = []
  respected := sNodeReleaseRequiredExample
  broken := { sNodeReleaseRequiredExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequiredContentAsSaid.watch : Watch sNodeReleaseRequiredContentAsSaid where read := sent "S-NODE RELEASE REQUIRED"

/-- What the message says is so for its sender. -/
abbrev sNodeReleaseRequiredSaysWhatIsSo : Rule (MessageSent "S-NODE RELEASE REQUIRED") where
  sources := [⟨"38.423", "9.1.2.17"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeReleaseRequiredMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeReleaseRequiredMeanings, s.2 = s.1
  respected := sNodeReleaseRequiredExample
  broken := { sNodeReleaseRequiredExample with facts := [{ what := "the sender asks for the release of all the resources of this UE at the S-NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseRequiredSaysWhatIsSo.watch : Watch sNodeReleaseRequiredSaysWhatIsSo where read := sent "S-NODE RELEASE REQUIRED"

/-! ## 9.1.2.18 S-NODE RELEASE CONFIRM -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeReleaseConfirmPassage : Rule (BetweenRoles "S-NODE RELEASE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.18"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseConfirmPassage.watch : Watch sNodeReleaseConfirmPassage where read := passages "S-NODE RELEASE CONFIRM"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeReleaseConfirmComposition : Rule (MessageSent "S-NODE RELEASE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.18"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := sNodeReleaseConfirmTable.missing x.ies = [] ∧ sNodeReleaseConfirmTable.outside x.ies = [] ∧ sNodeReleaseConfirmTable.invalid x.ies = [] ∧ sNodeReleaseConfirmTable.misassigned x.criticality = []
  respected := sNodeReleaseConfirmExample
  broken := { sNodeReleaseConfirmExample with ies := sNodeReleaseConfirmExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseConfirmComposition.watch : Watch sNodeReleaseConfirmComposition where read := sent "S-NODE RELEASE CONFIRM"

/-- What the message says is so for its sender. -/
abbrev sNodeReleaseConfirmSaysWhatIsSo : Rule (MessageSent "S-NODE RELEASE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.18"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said sNodeReleaseConfirmMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeReleaseConfirmMeanings, s.2 = s.1
  respected := sNodeReleaseConfirmExample
  broken := { sNodeReleaseConfirmExample with facts := [{ what := "the sender confirms the release of all the resources of this UE at the S-NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseConfirmSaysWhatIsSo.watch : Watch sNodeReleaseConfirmSaysWhatIsSo where read := sent "S-NODE RELEASE CONFIRM"

/-- This message is sent for a request that the other node sent, S-NODE RELEASE REQUIRED, and that nothing has answered yet. -/
abbrev sNodeReleaseConfirmAnswers : Rule (Reply "S-NODE RELEASE CONFIRM") where
  sources := [⟨"38.423", "9.1.2.18"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := "S-NODE RELEASE REQUIRED" ∈ x.asked
  respected := ⟨["S-NODE RELEASE REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeReleaseConfirmAnswers.watch : Watch sNodeReleaseConfirmAnswers where read := answers "S-NODE RELEASE CONFIRM" ["S-NODE RELEASE REQUIRED"] ["S-NODE RELEASE CONFIRM"]

/-! ## 9.1.2.19 S-NODE COUNTER CHECK REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev sNodeCounterCheckRequestPassage : Rule (BetweenRoles "S-NODE COUNTER CHECK REQUEST") where
  sources := [⟨"38.423", "9.1.2.19"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeCounterCheckRequestPassage.watch : Watch sNodeCounterCheckRequestPassage where read := passages "S-NODE COUNTER CHECK REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev sNodeCounterCheckRequestComposition : Rule (MessageSent "S-NODE COUNTER CHECK REQUEST") where
  sources := [⟨"38.423", "9.1.2.19"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := sNodeCounterCheckRequestTable.missing x.ies = [] ∧ sNodeCounterCheckRequestTable.outside x.ies = [] ∧ sNodeCounterCheckRequestTable.invalid x.ies = [] ∧ sNodeCounterCheckRequestTable.misassigned x.criticality = []
  respected := sNodeCounterCheckRequestExample
  broken := { sNodeCounterCheckRequestExample with ies := sNodeCounterCheckRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeCounterCheckRequestComposition.watch : Watch sNodeCounterCheckRequestComposition where read := sent "S-NODE COUNTER CHECK REQUEST"

/-- What the message says is so for its sender. -/
abbrev sNodeCounterCheckRequestSaysWhatIsSo : Rule (MessageSent "S-NODE COUNTER CHECK REQUEST") where
  sources := [⟨"38.423", "9.1.2.19"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said sNodeCounterCheckRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said sNodeCounterCheckRequestMeanings, s.2 = s.1
  respected := sNodeCounterCheckRequestExample
  broken := { sNodeCounterCheckRequestExample with facts := [{ what := "the sender asks to verify the PDCP COUNTs of SN-terminated bearers established in the S-NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNodeCounterCheckRequestSaysWhatIsSo.watch : Watch sNodeCounterCheckRequestSaysWhatIsSo where read := sent "S-NODE COUNTER CHECK REQUEST"

/-! ## 9.1.2.20 RRC TRANSFER -/

/-- Between which nodes this message goes, and in which direction, in each of the cases that the clause names. -/
abbrev rrcTransferPassage : Rule (BetweenRoles "RRC TRANSFER") where
  sources := [⟨"38.423", "9.1.2.20"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node", "new NG-RAN node", "old NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node", case := "this is for dual connectivity" }, { sender := "S-NG-RAN node", receiver := "M-NG-RAN node", case := "this is for dual connectivity" }, { sender := "new NG-RAN node", receiver := "old NG-RAN node", case := "this is for an SDT" }, { sender := "old NG-RAN node", receiver := "new NG-RAN node", case := "this is for an SDT" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"], facts := [{ what := "this is for dual connectivity" }] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"], facts := [{ what := "this is for dual connectivity" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcTransferPassage.watch : Watch rrcTransferPassage where read := passages "RRC TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev rrcTransferComposition : Rule (MessageSent "RRC TRANSFER") where
  sources := [⟨"38.423", "9.1.2.20"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node", "new NG-RAN node", "old NG-RAN node"]
  applies _ := True
  demands x := rrcTransferTable.missing x.ies = [] ∧ rrcTransferTable.outside x.ies = [] ∧ rrcTransferTable.invalid x.ies = [] ∧ rrcTransferTable.misassigned x.criticality = []
  respected := rrcTransferExample
  broken := { rrcTransferExample with ies := rrcTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcTransferComposition.watch : Watch rrcTransferComposition where read := sent "RRC TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev rrcTransferContentAsSaid : Rule (MessageSent "RRC TRANSFER") where
  sources := [⟨"38.423", "9.1.2.20"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node", "new NG-RAN node", "old NG-RAN node"]
  applies x := x.filled rrcTransferContents ≠ []
  demands x := x.misfilled rrcTransferContents = []
  respected := rrcTransferExample
  broken := { rrcTransferExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "Split SRB" [group "RRC Container" [group "something else" []], word "SRB Type" "srb1"]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcTransferContentAsSaid.watch : Watch rrcTransferContentAsSaid where read := sent "RRC TRANSFER"

/-- What the message says is so for its sender. -/
abbrev rrcTransferSaysWhatIsSo : Rule (MessageSent "RRC TRANSFER") where
  sources := [⟨"38.423", "9.1.2.20"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node", "new NG-RAN node", "old NG-RAN node"]
  applies x := x.said rrcTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said rrcTransferMeanings, s.2 = s.1
  respected := rrcTransferExample
  broken := { rrcTransferExample with facts := [{ what := "the message carries an RRC message, or reports to the M-NG-RAN node whether the DL RRC messages are delivered, or forwards QoE measurement results, RAN visible or not, that the UE gave", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcTransferSaysWhatIsSo.watch : Watch rrcTransferSaysWhatIsSo where read := sent "RRC TRANSFER"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev rrcTransferUse : Rule (Handled "RRC TRANSFER") where
  sources := [⟨"38.423", "9.1.2.20"⟩]
  strength := .must
  actors := ["S-NG-RAN node", "M-NG-RAN node", "old NG-RAN node", "new NG-RAN node"]
  applies x := x.due rrcTransferDuties ≠ []
  demands x := ∀ yes ∈ x.due rrcTransferDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "SDT SRB between New NG-RAN node and Old NG-RAN node" [raw "RRC Container" [1], num "SRB ID" 7]], { what := "uses the IE though its value is not 2", yes := false, ie := ["SDT SRB between New NG-RAN node and Old NG-RAN node", "SRB ID"] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "SDT SRB between New NG-RAN node and Old NG-RAN node" [raw "RRC Container" [1], num "SRB ID" 7]], { what := "uses the IE though its value is not 2", ie := ["SDT SRB between New NG-RAN node and Old NG-RAN node", "SRB ID"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcTransferUse.watch : Watch rrcTransferUse where read := handled "RRC TRANSFER"

end FiveG.Xnap
