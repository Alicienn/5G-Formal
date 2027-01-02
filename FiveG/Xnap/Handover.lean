import FiveG.Xnap.HandoverTables

/-! XnAP, handover of a UE: the rules of 38.423 9.1.1.1, 9.1.1.2, 9.1.1.3, 9.1.1.4, 9.1.1.5, 9.1.1.6, 9.1.1.12, 9.1.1.13 and 9.1.1.14. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.1.1 HANDOVER REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev handoverRequestPassage : Rule (BetweenRoles "HANDOVER REQUEST") where
  sources := [⟨"38.423", "9.1.1.1"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "source NG-RAN node", receiver := "target NG-RAN node" }] = true
  respected := { sender := ["source NG-RAN node"], receiver := ["target NG-RAN node"] }
  broken := { sender := ["target NG-RAN node"], receiver := ["target NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestPassage.watch : Watch handoverRequestPassage where read := passages "HANDOVER REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev handoverRequestComposition : Rule (MessageSent "HANDOVER REQUEST") where
  sources := [⟨"38.423", "9.1.1.1"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies _ := True
  demands x := handoverRequestTable.missing x.ies = [] ∧ handoverRequestTable.outside x.ies = [] ∧ handoverRequestTable.invalid x.ies = [] ∧ handoverRequestTable.misassigned x.criticality = []
  respected := handoverRequestExample
  broken := { handoverRequestExample with ies := handoverRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestComposition.watch : Watch handoverRequestComposition where read := sent "HANDOVER REQUEST"

/-- An IE with a condition is there when the condition holds and is not there when it does not hold. -/
abbrev handoverRequestIesInTheirCase : Rule (MessageSent "HANDOVER REQUEST") where
  sources := [⟨"38.423", "9.1.1.1"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies x := x.cases handoverRequestConditions ≠ []
  demands x := x.withheld handoverRequestConditions = [] ∧ x.uncalled handoverRequestConditions = []
  respected := handoverRequestExample
  broken := { handoverRequestExample with ies := [num "Source NG-RAN node UE XnAP ID reference" 7, num "Cause" 7, num "Target Cell Global ID" 7, num "GUAMI" 7, group "UE Context Information" [num "NG-C UE associated Signalling reference" 7, num "Signalling TNL association address at source NG-C side" 7, num "UE Security Capabilities" 7, num "AS Security Information" 7, num "UE Aggregate Maximum Bit Rate" 7, num "PDU Session Resources To Be Setup List" 7, raw "RRC Context" [1]], num "UE History Information" 7, group "Conditional Handover Information Request" [word "CHO Trigger" "CHO-replace"]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestIesInTheirCase.watch : Watch handoverRequestIesInTheirCase where read := sent "HANDOVER REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev handoverRequestContentAsSaid : Rule (MessageSent "HANDOVER REQUEST") where
  sources := [⟨"38.423", "9.1.1.1"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies x := x.filled handoverRequestContents ≠ []
  demands x := x.misfilled handoverRequestContents = []
  respected := handoverRequestExample
  broken := { handoverRequestExample with ies := [num "Source NG-RAN node UE XnAP ID reference" 7, num "Cause" 7, num "Target Cell Global ID" 7, num "GUAMI" 7, group "UE Context Information" [num "NG-C UE associated Signalling reference" 7, num "Signalling TNL association address at source NG-C side" 7, num "UE Security Capabilities" 7, num "AS Security Information" 7, num "UE Aggregate Maximum Bit Rate" 7, num "PDU Session Resources To Be Setup List" 7, group "RRC Context" [group "something else" []]], num "UE History Information" 7], facts := [{ what := "the target NG-RAN node is an ng-eNB" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestContentAsSaid.watch : Watch handoverRequestContentAsSaid where read := sent "HANDOVER REQUEST"

/-- What the message says is so for its sender. -/
abbrev handoverRequestSaysWhatIsSo : Rule (MessageSent "HANDOVER REQUEST") where
  sources := [⟨"38.423", "9.1.1.1"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies x := x.said handoverRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said handoverRequestMeanings, s.2 = s.1
  respected := handoverRequestExample
  broken := { handoverRequestExample with facts := [{ what := "the sender asks for resources to be prepared for a handover", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestSaysWhatIsSo.watch : Watch handoverRequestSaysWhatIsSo where read := sent "HANDOVER REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev handoverRequestUse : Rule (Handled "HANDOVER REQUEST") where
  sources := [⟨"38.423", "9.1.1.1"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies x := x.due handoverRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due handoverRequestDuties, x.deed.yes = yes
  respected := ⟨[num "Source NG-RAN node UE XnAP ID reference" 7, num "Cause" 7, num "Target Cell Global ID" 7, num "GUAMI" 7, group "UE Context Information" [num "NG-C UE associated Signalling reference" 7, num "Signalling TNL association address at source NG-C side" 7, num "UE Security Capabilities" 7, num "AS Security Information" 7, num "UE Aggregate Maximum Bit Rate" 7, num "PDU Session Resources To Be Setup List" 7, raw "RRC Context" [1], num "NR UE Sidelink Aggregate Maximum Bit Rate" 7], num "UE History Information" 7], { what := "applies the IE though the UE is not authorised for NR V2X services", yes := false, ie := ["UE Context Information", "NR UE Sidelink Aggregate Maximum Bit Rate"] }⟩
  broken := ⟨[num "Source NG-RAN node UE XnAP ID reference" 7, num "Cause" 7, num "Target Cell Global ID" 7, num "GUAMI" 7, group "UE Context Information" [num "NG-C UE associated Signalling reference" 7, num "Signalling TNL association address at source NG-C side" 7, num "UE Security Capabilities" 7, num "AS Security Information" 7, num "UE Aggregate Maximum Bit Rate" 7, num "PDU Session Resources To Be Setup List" 7, raw "RRC Context" [1], num "NR UE Sidelink Aggregate Maximum Bit Rate" 7], num "UE History Information" 7], { what := "applies the IE though the UE is not authorised for NR V2X services", ie := ["UE Context Information", "NR UE Sidelink Aggregate Maximum Bit Rate"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestUse.watch : Watch handoverRequestUse where read := handled "HANDOVER REQUEST"

/-! ## 9.1.1.2 HANDOVER REQUEST ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev handoverRequestAcknowledgePassage : Rule (BetweenRoles "HANDOVER REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.2"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "target NG-RAN node", receiver := "source NG-RAN node" }] = true
  respected := { sender := ["target NG-RAN node"], receiver := ["source NG-RAN node"] }
  broken := { sender := ["source NG-RAN node"], receiver := ["source NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestAcknowledgePassage.watch : Watch handoverRequestAcknowledgePassage where read := passages "HANDOVER REQUEST ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev handoverRequestAcknowledgeComposition : Rule (MessageSent "HANDOVER REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.2"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := handoverRequestAcknowledgeTable.missing x.ies = [] ∧ handoverRequestAcknowledgeTable.outside x.ies = [] ∧ handoverRequestAcknowledgeTable.invalid x.ies = [] ∧ handoverRequestAcknowledgeTable.misassigned x.criticality = []
  respected := handoverRequestAcknowledgeExample
  broken := { handoverRequestAcknowledgeExample with ies := handoverRequestAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestAcknowledgeComposition.watch : Watch handoverRequestAcknowledgeComposition where read := sent "HANDOVER REQUEST ACKNOWLEDGE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev handoverRequestAcknowledgeContentAsSaid : Rule (MessageSent "HANDOVER REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.2"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies x := x.filled handoverRequestAcknowledgeContents ≠ []
  demands x := x.misfilled handoverRequestAcknowledgeContents = []
  respected := handoverRequestAcknowledgeExample
  broken := { handoverRequestAcknowledgeExample with ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "PDU Session Resources Admitted List" 7, group "Target NG-RAN node To Source NG-RAN node Transparent Container" [group "something else" []]], facts := [{ what := "the target NG-RAN node is an ng-eNB" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestAcknowledgeContentAsSaid.watch : Watch handoverRequestAcknowledgeContentAsSaid where read := sent "HANDOVER REQUEST ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev handoverRequestAcknowledgeSaysWhatIsSo : Rule (MessageSent "HANDOVER REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.2"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies x := x.said handoverRequestAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said handoverRequestAcknowledgeMeanings, s.2 = s.1
  respected := handoverRequestAcknowledgeExample
  broken := { handoverRequestAcknowledgeExample with facts := [{ what := "the sender has prepared these resources for the handover", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestAcknowledgeSaysWhatIsSo.watch : Watch handoverRequestAcknowledgeSaysWhatIsSo where read := sent "HANDOVER REQUEST ACKNOWLEDGE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev handoverRequestAcknowledgeUse : Rule (Handled "HANDOVER REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.2"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies x := x.due handoverRequestAcknowledgeDuties ≠ []
  demands x := ∀ yes ∈ x.due handoverRequestAcknowledgeDuties, x.deed.yes = yes
  respected := ⟨[num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "PDU Session Resources Admitted List" 7, raw "Target NG-RAN node To Source NG-RAN node Transparent Container" [1], group "Conditional Handover Information Acknowledge" [num "Requested Target Cell ID" 7, group "CHO-CPAC Information" [word "CHO-CPAC Configuration Indicator" "cho-only-not-prepared"]]], { what := "uses the IE", yes := false, ie := ["PDU Session Resources Admitted List"] }⟩
  broken := ⟨[num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "PDU Session Resources Admitted List" 7, raw "Target NG-RAN node To Source NG-RAN node Transparent Container" [1], group "Conditional Handover Information Acknowledge" [num "Requested Target Cell ID" 7, group "CHO-CPAC Information" [word "CHO-CPAC Configuration Indicator" "cho-only-not-prepared"]]], { what := "uses the IE", ie := ["PDU Session Resources Admitted List"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestAcknowledgeUse.watch : Watch handoverRequestAcknowledgeUse where read := handled "HANDOVER REQUEST ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, HANDOVER REQUEST, and that nothing has answered yet. -/
abbrev handoverRequestAcknowledgeAnswers : Rule (Reply "HANDOVER REQUEST ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.2"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := "HANDOVER REQUEST" ∈ x.asked
  respected := ⟨["HANDOVER REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestAcknowledgeAnswers.watch : Watch handoverRequestAcknowledgeAnswers where read := answers "HANDOVER REQUEST ACKNOWLEDGE" ["HANDOVER REQUEST"] ["HANDOVER REQUEST ACKNOWLEDGE", "HANDOVER PREPARATION FAILURE"]

/-! ## 9.1.1.3 HANDOVER PREPARATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev handoverPreparationFailurePassage : Rule (BetweenRoles "HANDOVER PREPARATION FAILURE") where
  sources := [⟨"38.423", "9.1.1.3"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "target NG-RAN node", receiver := "source NG-RAN node" }] = true
  respected := { sender := ["target NG-RAN node"], receiver := ["source NG-RAN node"] }
  broken := { sender := ["source NG-RAN node"], receiver := ["source NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverPreparationFailurePassage.watch : Watch handoverPreparationFailurePassage where read := passages "HANDOVER PREPARATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev handoverPreparationFailureComposition : Rule (MessageSent "HANDOVER PREPARATION FAILURE") where
  sources := [⟨"38.423", "9.1.1.3"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := handoverPreparationFailureTable.missing x.ies = [] ∧ handoverPreparationFailureTable.outside x.ies = [] ∧ handoverPreparationFailureTable.invalid x.ies = [] ∧ handoverPreparationFailureTable.misassigned x.criticality = []
  respected := handoverPreparationFailureExample
  broken := { handoverPreparationFailureExample with ies := handoverPreparationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverPreparationFailureComposition.watch : Watch handoverPreparationFailureComposition where read := sent "HANDOVER PREPARATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev handoverPreparationFailureSaysWhatIsSo : Rule (MessageSent "HANDOVER PREPARATION FAILURE") where
  sources := [⟨"38.423", "9.1.1.3"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies x := x.said handoverPreparationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said handoverPreparationFailureMeanings, s.2 = s.1
  respected := handoverPreparationFailureExample
  broken := { handoverPreparationFailureExample with facts := [{ what := "the preparation of the handover has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverPreparationFailureSaysWhatIsSo.watch : Watch handoverPreparationFailureSaysWhatIsSo where read := sent "HANDOVER PREPARATION FAILURE"

/-- This message is sent for a request that the other node sent, HANDOVER REQUEST, and that nothing has answered yet. -/
abbrev handoverPreparationFailureAnswers : Rule (Reply "HANDOVER PREPARATION FAILURE") where
  sources := [⟨"38.423", "9.1.1.3"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := "HANDOVER REQUEST" ∈ x.asked
  respected := ⟨["HANDOVER REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverPreparationFailureAnswers.watch : Watch handoverPreparationFailureAnswers where read := answers "HANDOVER PREPARATION FAILURE" ["HANDOVER REQUEST"] ["HANDOVER REQUEST ACKNOWLEDGE", "HANDOVER PREPARATION FAILURE"]

/-! ## 9.1.1.4 SN STATUS TRANSFER -/

/-- Between which nodes this message goes, and in which direction, in each of the cases that the clause names. -/
abbrev snStatusTransferPassage : Rule (BetweenRoles "SN STATUS TRANSFER") where
  sources := [⟨"38.423", "9.1.1.4"⟩]
  strength := .must
  actors := ["source NG-RAN node", "NG-RAN node from which the DRB context is transferred"]
  applies _ := True
  demands x := x.follows [{ sender := "source NG-RAN node", receiver := "target NG-RAN node", case := "this is for a handover" }, { sender := "NG-RAN node from which the DRB context is transferred", receiver := "NG-RAN node to which the DRB context is transferred", case := "this is for an RRC connection re-establishment or for dual connectivity" }] = true
  respected := { sender := ["source NG-RAN node"], receiver := ["target NG-RAN node"], facts := [{ what := "this is for a handover" }] }
  broken := { sender := ["target NG-RAN node"], receiver := ["target NG-RAN node"], facts := [{ what := "this is for a handover" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snStatusTransferPassage.watch : Watch snStatusTransferPassage where read := passages "SN STATUS TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev snStatusTransferComposition : Rule (MessageSent "SN STATUS TRANSFER") where
  sources := [⟨"38.423", "9.1.1.4"⟩]
  strength := .must
  actors := ["source NG-RAN node", "NG-RAN node from which the DRB context is transferred"]
  applies _ := True
  demands x := snStatusTransferTable.missing x.ies = [] ∧ snStatusTransferTable.outside x.ies = [] ∧ snStatusTransferTable.invalid x.ies = [] ∧ snStatusTransferTable.misassigned x.criticality = []
  respected := snStatusTransferExample
  broken := { snStatusTransferExample with ies := snStatusTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snStatusTransferComposition.watch : Watch snStatusTransferComposition where read := sent "SN STATUS TRANSFER"

/-- What the message says is so for its sender. -/
abbrev snStatusTransferSaysWhatIsSo : Rule (MessageSent "SN STATUS TRANSFER") where
  sources := [⟨"38.423", "9.1.1.4"⟩]
  strength := .must
  actors := ["source NG-RAN node", "NG-RAN node from which the DRB context is transferred"]
  applies x := x.said snStatusTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said snStatusTransferMeanings, s.2 = s.1
  respected := snStatusTransferExample
  broken := { snStatusTransferExample with facts := [{ what := "this is the status of the PDCP SN and of the HFN in UL and DL, and information for MRO, of a handover or of dual connectivity", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snStatusTransferSaysWhatIsSo.watch : Watch snStatusTransferSaysWhatIsSo where read := sent "SN STATUS TRANSFER"

/-! ## 9.1.1.5 UE CONTEXT RELEASE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueContextReleasePassage : Rule (BetweenRoles "UE CONTEXT RELEASE") where
  sources := [⟨"38.423", "9.1.1.5"⟩]
  strength := .must
  actors := ["target NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "target NG-RAN node", receiver := "source NG-RAN node" }, { sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["target NG-RAN node"], receiver := ["source NG-RAN node"] }
  broken := { sender := ["source NG-RAN node"], receiver := ["source NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleasePassage.watch : Watch ueContextReleasePassage where read := passages "UE CONTEXT RELEASE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueContextReleaseComposition : Rule (MessageSent "UE CONTEXT RELEASE") where
  sources := [⟨"38.423", "9.1.1.5"⟩]
  strength := .must
  actors := ["target NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := ueContextReleaseTable.missing x.ies = [] ∧ ueContextReleaseTable.outside x.ies = [] ∧ ueContextReleaseTable.invalid x.ies = [] ∧ ueContextReleaseTable.misassigned x.criticality = []
  respected := ueContextReleaseExample
  broken := { ueContextReleaseExample with ies := ueContextReleaseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseComposition.watch : Watch ueContextReleaseComposition where read := sent "UE CONTEXT RELEASE"

/-- What the message says is so for its sender. -/
abbrev ueContextReleaseSaysWhatIsSo : Rule (MessageSent "UE CONTEXT RELEASE") where
  sources := [⟨"38.423", "9.1.1.5"⟩]
  strength := .must
  actors := ["target NG-RAN node", "M-NG-RAN node"]
  applies x := x.said ueContextReleaseMeanings ≠ []
  demands x := ∀ s ∈ x.said ueContextReleaseMeanings, s.2 = s.1
  respected := ueContextReleaseExample
  broken := { ueContextReleaseExample with facts := [{ what := "the resources can be released", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseSaysWhatIsSo.watch : Watch ueContextReleaseSaysWhatIsSo where read := sent "UE CONTEXT RELEASE"

/-! ## 9.1.1.6 HANDOVER CANCEL -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev handoverCancelPassage : Rule (BetweenRoles "HANDOVER CANCEL") where
  sources := [⟨"38.423", "9.1.1.6"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "source NG-RAN node", receiver := "target NG-RAN node" }] = true
  respected := { sender := ["source NG-RAN node"], receiver := ["target NG-RAN node"] }
  broken := { sender := ["target NG-RAN node"], receiver := ["target NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverCancelPassage.watch : Watch handoverCancelPassage where read := passages "HANDOVER CANCEL"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev handoverCancelComposition : Rule (MessageSent "HANDOVER CANCEL") where
  sources := [⟨"38.423", "9.1.1.6"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies _ := True
  demands x := handoverCancelTable.missing x.ies = [] ∧ handoverCancelTable.outside x.ies = [] ∧ handoverCancelTable.invalid x.ies = [] ∧ handoverCancelTable.misassigned x.criticality = []
  respected := handoverCancelExample
  broken := { handoverCancelExample with ies := handoverCancelExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverCancelComposition.watch : Watch handoverCancelComposition where read := sent "HANDOVER CANCEL"

/-- What the message says is so for its sender. -/
abbrev handoverCancelSaysWhatIsSo : Rule (MessageSent "HANDOVER CANCEL") where
  sources := [⟨"38.423", "9.1.1.6"⟩]
  strength := .must
  actors := ["source NG-RAN node"]
  applies x := x.said handoverCancelMeanings ≠ []
  demands x := ∀ s ∈ x.said handoverCancelMeanings, s.2 = s.1
  respected := handoverCancelExample
  broken := { handoverCancelExample with facts := [{ what := "the sender cancels a handover that is under way", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverCancelSaysWhatIsSo.watch : Watch handoverCancelSaysWhatIsSo where read := sent "HANDOVER CANCEL"

/-! ## 9.1.1.12 HANDOVER SUCCESS -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev handoverSuccessPassage : Rule (BetweenRoles "HANDOVER SUCCESS") where
  sources := [⟨"38.423", "9.1.1.12"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "target NG-RAN node", receiver := "source NG-RAN node" }] = true
  respected := { sender := ["target NG-RAN node"], receiver := ["source NG-RAN node"] }
  broken := { sender := ["source NG-RAN node"], receiver := ["source NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverSuccessPassage.watch : Watch handoverSuccessPassage where read := passages "HANDOVER SUCCESS"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev handoverSuccessComposition : Rule (MessageSent "HANDOVER SUCCESS") where
  sources := [⟨"38.423", "9.1.1.12"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := handoverSuccessTable.missing x.ies = [] ∧ handoverSuccessTable.outside x.ies = [] ∧ handoverSuccessTable.invalid x.ies = [] ∧ handoverSuccessTable.misassigned x.criticality = []
  respected := handoverSuccessExample
  broken := { handoverSuccessExample with ies := handoverSuccessExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverSuccessComposition.watch : Watch handoverSuccessComposition where read := sent "HANDOVER SUCCESS"

/-- What the message says is so for its sender. -/
abbrev handoverSuccessSaysWhatIsSo : Rule (MessageSent "HANDOVER SUCCESS") where
  sources := [⟨"38.423", "9.1.1.12"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies x := x.said handoverSuccessMeanings ≠ []
  demands x := ∀ s ∈ x.said handoverSuccessMeanings, s.2 = s.1
  respected := handoverSuccessExample
  broken := { handoverSuccessExample with facts := [{ what := "the UE has accessed the target NG-RAN node with success", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverSuccessSaysWhatIsSo.watch : Watch handoverSuccessSaysWhatIsSo where read := sent "HANDOVER SUCCESS"

/-! ## 9.1.1.13 CONDITIONAL HANDOVER CANCEL -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev conditionalHandoverCancelPassage : Rule (BetweenRoles "CONDITIONAL HANDOVER CANCEL") where
  sources := [⟨"38.423", "9.1.1.13"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "target NG-RAN node", receiver := "source NG-RAN node" }] = true
  respected := { sender := ["target NG-RAN node"], receiver := ["source NG-RAN node"] }
  broken := { sender := ["source NG-RAN node"], receiver := ["source NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalHandoverCancelPassage.watch : Watch conditionalHandoverCancelPassage where read := passages "CONDITIONAL HANDOVER CANCEL"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev conditionalHandoverCancelComposition : Rule (MessageSent "CONDITIONAL HANDOVER CANCEL") where
  sources := [⟨"38.423", "9.1.1.13"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := conditionalHandoverCancelTable.missing x.ies = [] ∧ conditionalHandoverCancelTable.outside x.ies = [] ∧ conditionalHandoverCancelTable.invalid x.ies = [] ∧ conditionalHandoverCancelTable.misassigned x.criticality = []
  respected := conditionalHandoverCancelExample
  broken := { conditionalHandoverCancelExample with ies := conditionalHandoverCancelExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalHandoverCancelComposition.watch : Watch conditionalHandoverCancelComposition where read := sent "CONDITIONAL HANDOVER CANCEL"

/-- What the message says is so for its sender. -/
abbrev conditionalHandoverCancelSaysWhatIsSo : Rule (MessageSent "CONDITIONAL HANDOVER CANCEL") where
  sources := [⟨"38.423", "9.1.1.13"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies x := x.said conditionalHandoverCancelMeanings ≠ []
  demands x := ∀ s ∈ x.said conditionalHandoverCancelMeanings, s.2 = s.1
  respected := conditionalHandoverCancelExample
  broken := { conditionalHandoverCancelExample with facts := [{ what := "the sender cancels a conditional handover, or a conditional reconfiguration, that is prepared already", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalHandoverCancelSaysWhatIsSo.watch : Watch conditionalHandoverCancelSaysWhatIsSo where read := sent "CONDITIONAL HANDOVER CANCEL"

/-- The cells and the conditional reconfigurations to cancel are not more than 8 together. The text says it of the two bounds of the lists, each of which is 8 already: see problem 38.423/8. -/
abbrev conditionalHandoverCancelAtMostEightInAll : Rule (MessageSent "CONDITIONAL HANDOVER CANCEL") where
  sources := [⟨"38.423", "9.1.1.13"⟩]
  strength := .should
  actors := ["target NG-RAN node"]
  applies x := x.itemsIn ["Candidate Cells To Be Cancelled List"] ≠ 0 ∧ x.itemsIn ["Conditional Reconfigurations To Be Cancelled List"] ≠ 0
  demands x := x.itemsIn ["Candidate Cells To Be Cancelled List"] + x.itemsIn ["Conditional Reconfigurations To Be Cancelled List"] ≤ 8
  respected := conditionalHandoverCancelExample
  broken := { conditionalHandoverCancelExample with ies := conditionalHandoverCancelExample.ies.take 3 ++ [list "Candidate Cells To Be Cancelled List" (List.replicate 4 [num "Target Cell ID" 7]), list "Conditional Reconfigurations To Be Cancelled List" (List.replicate 5 [num "Target PCell ID" 7])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalHandoverCancelAtMostEightInAll.watch : Watch conditionalHandoverCancelAtMostEightInAll where read := sent "CONDITIONAL HANDOVER CANCEL"

/-! ## 9.1.1.14 EARLY STATUS TRANSFER -/

/-- Between which nodes this message goes, and in which direction, in each of the cases that the clause names. -/
abbrev earlyStatusTransferPassage : Rule (BetweenRoles "EARLY STATUS TRANSFER") where
  sources := [⟨"38.423", "9.1.1.14"⟩]
  strength := .must
  actors := ["source NG-RAN node", "source S-NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "source NG-RAN node", receiver := "target NG-RAN node", case := "this is a DAPS handover or a conditional handover" }, { sender := "source S-NG-RAN node", receiver := "source M-NG-RAN node", case := "this is a conditional handover" }, { sender := "M-NG-RAN node", receiver := "S-NG-RAN node", case := "this is a conditional PSCell addition" }, { sender := "source S-NG-RAN node", receiver := "M-NG-RAN node", case := "this is a conditional PSCell change" }, { sender := "M-NG-RAN node", receiver := "target S-NG-RAN node", case := "this is a conditional PSCell change" }] = true
  respected := { sender := ["source NG-RAN node"], receiver := ["target NG-RAN node"], facts := [{ what := "this is a DAPS handover or a conditional handover" }] }
  broken := { sender := ["target NG-RAN node"], receiver := ["target NG-RAN node"], facts := [{ what := "this is a DAPS handover or a conditional handover" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyStatusTransferPassage.watch : Watch earlyStatusTransferPassage where read := passages "EARLY STATUS TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev earlyStatusTransferComposition : Rule (MessageSent "EARLY STATUS TRANSFER") where
  sources := [⟨"38.423", "9.1.1.14"⟩]
  strength := .must
  actors := ["source NG-RAN node", "source S-NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := earlyStatusTransferTable.missing x.ies = [] ∧ earlyStatusTransferTable.outside x.ies = [] ∧ earlyStatusTransferTable.invalid x.ies = [] ∧ earlyStatusTransferTable.misassigned x.criticality = []
  respected := earlyStatusTransferExample
  broken := { earlyStatusTransferExample with ies := earlyStatusTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyStatusTransferComposition.watch : Watch earlyStatusTransferComposition where read := sent "EARLY STATUS TRANSFER"

/-- What the message says is so for its sender. -/
abbrev earlyStatusTransferSaysWhatIsSo : Rule (MessageSent "EARLY STATUS TRANSFER") where
  sources := [⟨"38.423", "9.1.1.14"⟩]
  strength := .must
  actors := ["source NG-RAN node", "source S-NG-RAN node", "M-NG-RAN node"]
  applies x := x.said earlyStatusTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said earlyStatusTransferMeanings, s.2 = s.1
  respected := earlyStatusTransferExample
  broken := { earlyStatusTransferExample with facts := [{ what := "this is the COUNT value of the DL SDUs forwarded in a DAPS handover, a conditional handover or a CPAC", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyStatusTransferSaysWhatIsSo.watch : Watch earlyStatusTransferSaysWhatIsSo where read := sent "EARLY STATUS TRANSFER"

/-- What the receiver should do with an IE, or should not do. -/
abbrev earlyStatusTransferUseAdvised : Rule (Handled "EARLY STATUS TRANSFER") where
  sources := [⟨"38.423", "9.1.1.14"⟩]
  strength := .should
  actors := ["target NG-RAN node", "source M-NG-RAN node", "S-NG-RAN node", "M-NG-RAN node", "target S-NG-RAN node"]
  applies x := x.due earlyStatusTransferAdvice ≠ []
  demands x := ∀ yes ∈ x.due earlyStatusTransferAdvice, x.deed.yes = yes
  respected := ⟨[num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, group "DL Discarding" [list "DRBs Subject To DL Discarding List" [[num "DRB ID" 7, group "12 bits" [num "DISCARD DL COUNT Value" 7]]]]], { what := "discards the forwarded DL SDUs that have a lower COUNT than this value, with its PDCP SN of 12 bits", ie := ["DL Discarding", "DRBs Subject To DL Discarding List", "12 bits", "DISCARD DL COUNT Value"], place := [1] }⟩
  broken := ⟨[num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, group "DL Discarding" [list "DRBs Subject To DL Discarding List" [[num "DRB ID" 7, group "12 bits" [num "DISCARD DL COUNT Value" 7]]]]], { what := "discards the forwarded DL SDUs that have a lower COUNT than this value, with its PDCP SN of 12 bits", yes := false, ie := ["DL Discarding", "DRBs Subject To DL Discarding List", "12 bits", "DISCARD DL COUNT Value"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyStatusTransferUseAdvised.watch : Watch earlyStatusTransferUseAdvised where read := handled "EARLY STATUS TRANSFER"

end FiveG.Xnap
