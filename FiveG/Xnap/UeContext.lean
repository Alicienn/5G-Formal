import FiveG.Xnap.UeContextTables

/-! XnAP, paging, retrieval of the UE context and Xn-U addresses: the rules of 38.423 9.1.1.7, 9.1.1.8, 9.1.1.9, 9.1.1.10, 9.1.1.11, 9.1.1.15, 9.1.1.16, 9.1.1.17, 9.1.1.18 and 9.1.1.19. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.1.7 RAN PAGING -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ranPagingPassage : Rule (BetweenRoles "RAN PAGING") where
  sources := [⟨"38.423", "9.1.1.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranPagingPassage.watch : Watch ranPagingPassage where read := passages "RAN PAGING"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ranPagingComposition : Rule (MessageSent "RAN PAGING") where
  sources := [⟨"38.423", "9.1.1.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := ranPagingTable.missing x.ies = [] ∧ ranPagingTable.outside x.ies = [] ∧ ranPagingTable.invalid x.ies = [] ∧ ranPagingTable.misassigned x.criticality = []
  respected := ranPagingExample
  broken := { ranPagingExample with ies := ranPagingExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranPagingComposition.watch : Watch ranPagingComposition where read := sent "RAN PAGING"

/-- What the message says is so for its sender. -/
abbrev ranPagingSaysWhatIsSo : Rule (MessageSent "RAN PAGING") where
  sources := [⟨"38.423", "9.1.1.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said ranPagingMeanings ≠ []
  demands x := ∀ s ∈ x.said ranPagingMeanings, s.2 = s.1
  respected := ranPagingExample
  broken := { ranPagingExample with facts := [{ what := "a UE is to be paged", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranPagingSaysWhatIsSo.watch : Watch ranPagingSaysWhatIsSo where read := sent "RAN PAGING"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev ranPagingUse : Rule (Handled "RAN PAGING") where
  sources := [⟨"38.423", "9.1.1.7"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.due ranPagingDuties ≠ []
  demands x := ∀ yes ∈ x.due ranPagingDuties, x.deed.yes = yes
  respected := ⟨[group "Length-10" [word "Index Length-10" "1000000000"], num "UE RAN Paging Identity" 7, num "Paging DRX" 7, num "RAN Paging Area" 7, num "Extended UE Identity Index Value" 7, num "Further Extended UE Identity Index Value" 7], { what := "uses the IE", yes := false, ie := ["Extended UE Identity Index Value"] }⟩
  broken := ⟨[group "Length-10" [word "Index Length-10" "1000000000"], num "UE RAN Paging Identity" 7, num "Paging DRX" 7, num "RAN Paging Area" 7, num "Extended UE Identity Index Value" 7, num "Further Extended UE Identity Index Value" 7], { what := "uses the IE", ie := ["Extended UE Identity Index Value"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranPagingUse.watch : Watch ranPagingUse where read := handled "RAN PAGING"

/-! ## 9.1.1.8 RETRIEVE UE CONTEXT REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev retrieveUeContextRequestPassage : Rule (BetweenRoles "RETRIEVE UE CONTEXT REQUEST") where
  sources := [⟨"38.423", "9.1.1.8"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "new NG-RAN node", receiver := "old NG-RAN node" }] = true
  respected := { sender := ["new NG-RAN node"], receiver := ["old NG-RAN node"] }
  broken := { sender := ["old NG-RAN node"], receiver := ["old NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextRequestPassage.watch : Watch retrieveUeContextRequestPassage where read := passages "RETRIEVE UE CONTEXT REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev retrieveUeContextRequestComposition : Rule (MessageSent "RETRIEVE UE CONTEXT REQUEST") where
  sources := [⟨"38.423", "9.1.1.8"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := retrieveUeContextRequestTable.missing x.ies = [] ∧ retrieveUeContextRequestTable.outside x.ies = [] ∧ retrieveUeContextRequestTable.invalid x.ies = [] ∧ retrieveUeContextRequestTable.misassigned x.criticality = []
  respected := retrieveUeContextRequestExample
  broken := { retrieveUeContextRequestExample with ies := retrieveUeContextRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextRequestComposition.watch : Watch retrieveUeContextRequestComposition where read := sent "RETRIEVE UE CONTEXT REQUEST"

/-- What the message says is so for its sender. -/
abbrev retrieveUeContextRequestSaysWhatIsSo : Rule (MessageSent "RETRIEVE UE CONTEXT REQUEST") where
  sources := [⟨"38.423", "9.1.1.8"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies x := x.said retrieveUeContextRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said retrieveUeContextRequestMeanings, s.2 = s.1
  respected := retrieveUeContextRequestExample
  broken := { retrieveUeContextRequestExample with facts := [{ what := "the sender asks for the UE context to be transferred to it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextRequestSaysWhatIsSo.watch : Watch retrieveUeContextRequestSaysWhatIsSo where read := sent "RETRIEVE UE CONTEXT REQUEST"

/-! ## 9.1.1.9 RETRIEVE UE CONTEXT RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev retrieveUeContextResponsePassage : Rule (BetweenRoles "RETRIEVE UE CONTEXT RESPONSE") where
  sources := [⟨"38.423", "9.1.1.9"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "old NG-RAN node", receiver := "new NG-RAN node" }] = true
  respected := { sender := ["old NG-RAN node"], receiver := ["new NG-RAN node"] }
  broken := { sender := ["new NG-RAN node"], receiver := ["new NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextResponsePassage.watch : Watch retrieveUeContextResponsePassage where read := passages "RETRIEVE UE CONTEXT RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev retrieveUeContextResponseComposition : Rule (MessageSent "RETRIEVE UE CONTEXT RESPONSE") where
  sources := [⟨"38.423", "9.1.1.9"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := retrieveUeContextResponseTable.missing x.ies = [] ∧ retrieveUeContextResponseTable.outside x.ies = [] ∧ retrieveUeContextResponseTable.invalid x.ies = [] ∧ retrieveUeContextResponseTable.misassigned x.criticality = []
  respected := retrieveUeContextResponseExample
  broken := { retrieveUeContextResponseExample with ies := retrieveUeContextResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextResponseComposition.watch : Watch retrieveUeContextResponseComposition where read := sent "RETRIEVE UE CONTEXT RESPONSE"

/-- What the message says is so for its sender. -/
abbrev retrieveUeContextResponseSaysWhatIsSo : Rule (MessageSent "RETRIEVE UE CONTEXT RESPONSE") where
  sources := [⟨"38.423", "9.1.1.9"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies x := x.said retrieveUeContextResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said retrieveUeContextResponseMeanings, s.2 = s.1
  respected := retrieveUeContextResponseExample
  broken := { retrieveUeContextResponseExample with facts := [{ what := "this is the UE context, transferred to the new NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextResponseSaysWhatIsSo.watch : Watch retrieveUeContextResponseSaysWhatIsSo where read := sent "RETRIEVE UE CONTEXT RESPONSE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev retrieveUeContextResponseUse : Rule (Handled "RETRIEVE UE CONTEXT RESPONSE") where
  sources := [⟨"38.423", "9.1.1.9"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies x := x.due retrieveUeContextResponseDuties ≠ []
  demands x := ∀ yes ∈ x.due retrieveUeContextResponseDuties, x.deed.yes = yes
  respected := ⟨[num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, num "GUAMI" 7, num "UE Context Information - Retrieve UE Context Response" 7, num "PC5 QoS Parameters" 7], { what := "applies the IE though the UE is not authorised for NR V2X services", yes := false, ie := ["PC5 QoS Parameters"] }⟩
  broken := ⟨[num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, num "GUAMI" 7, num "UE Context Information - Retrieve UE Context Response" 7, num "PC5 QoS Parameters" 7], { what := "applies the IE though the UE is not authorised for NR V2X services", ie := ["PC5 QoS Parameters"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextResponseUse.watch : Watch retrieveUeContextResponseUse where read := handled "RETRIEVE UE CONTEXT RESPONSE"

/-- This message is sent for a request that the other node sent, RETRIEVE UE CONTEXT REQUEST, and that nothing has answered yet. -/
abbrev retrieveUeContextResponseAnswers : Rule (Reply "RETRIEVE UE CONTEXT RESPONSE") where
  sources := [⟨"38.423", "9.1.1.9"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := "RETRIEVE UE CONTEXT REQUEST" ∈ x.asked
  respected := ⟨["RETRIEVE UE CONTEXT REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextResponseAnswers.watch : Watch retrieveUeContextResponseAnswers where read := answers "RETRIEVE UE CONTEXT RESPONSE" ["RETRIEVE UE CONTEXT REQUEST"] ["RETRIEVE UE CONTEXT RESPONSE", "RETRIEVE UE CONTEXT FAILURE"]

/-! ## 9.1.1.10 RETRIEVE UE CONTEXT FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev retrieveUeContextFailurePassage : Rule (BetweenRoles "RETRIEVE UE CONTEXT FAILURE") where
  sources := [⟨"38.423", "9.1.1.10"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "old NG-RAN node", receiver := "new NG-RAN node" }] = true
  respected := { sender := ["old NG-RAN node"], receiver := ["new NG-RAN node"] }
  broken := { sender := ["new NG-RAN node"], receiver := ["new NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextFailurePassage.watch : Watch retrieveUeContextFailurePassage where read := passages "RETRIEVE UE CONTEXT FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev retrieveUeContextFailureComposition : Rule (MessageSent "RETRIEVE UE CONTEXT FAILURE") where
  sources := [⟨"38.423", "9.1.1.10"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := retrieveUeContextFailureTable.missing x.ies = [] ∧ retrieveUeContextFailureTable.outside x.ies = [] ∧ retrieveUeContextFailureTable.invalid x.ies = [] ∧ retrieveUeContextFailureTable.misassigned x.criticality = []
  respected := retrieveUeContextFailureExample
  broken := { retrieveUeContextFailureExample with ies := retrieveUeContextFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextFailureComposition.watch : Watch retrieveUeContextFailureComposition where read := sent "RETRIEVE UE CONTEXT FAILURE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev retrieveUeContextFailureContentAsSaid : Rule (MessageSent "RETRIEVE UE CONTEXT FAILURE") where
  sources := [⟨"38.423", "9.1.1.10"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies x := x.filled retrieveUeContextFailureContents ≠ []
  demands x := x.misfilled retrieveUeContextFailureContents = []
  respected := retrieveUeContextFailureExample
  broken := { retrieveUeContextFailureExample with ies := [num "New NG-RAN node UE XnAP ID reference" 7, group "Old NG-RAN node To New NG-RAN node Resume Container" [group "something else" []], num "Cause" 7], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextFailureContentAsSaid.watch : Watch retrieveUeContextFailureContentAsSaid where read := sent "RETRIEVE UE CONTEXT FAILURE"

/-- What the message says is so for its sender. -/
abbrev retrieveUeContextFailureSaysWhatIsSo : Rule (MessageSent "RETRIEVE UE CONTEXT FAILURE") where
  sources := [⟨"38.423", "9.1.1.10"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies x := x.said retrieveUeContextFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said retrieveUeContextFailureMeanings, s.2 = s.1
  respected := retrieveUeContextFailureExample
  broken := { retrieveUeContextFailureExample with facts := [{ what := "the retrieval of the UE context has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextFailureSaysWhatIsSo.watch : Watch retrieveUeContextFailureSaysWhatIsSo where read := sent "RETRIEVE UE CONTEXT FAILURE"

/-- This message is sent for a request that the other node sent, RETRIEVE UE CONTEXT REQUEST, and that nothing has answered yet. -/
abbrev retrieveUeContextFailureAnswers : Rule (Reply "RETRIEVE UE CONTEXT FAILURE") where
  sources := [⟨"38.423", "9.1.1.10"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := "RETRIEVE UE CONTEXT REQUEST" ∈ x.asked
  respected := ⟨["RETRIEVE UE CONTEXT REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextFailureAnswers.watch : Watch retrieveUeContextFailureAnswers where read := answers "RETRIEVE UE CONTEXT FAILURE" ["RETRIEVE UE CONTEXT REQUEST"] ["RETRIEVE UE CONTEXT RESPONSE", "RETRIEVE UE CONTEXT FAILURE"]

/-! ## 9.1.1.11 XN-U ADDRESS INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev xnuAddressIndicationPassage : Rule (BetweenRoles "XN-U ADDRESS INDICATION") where
  sources := [⟨"38.423", "9.1.1.11"⟩]
  strength := .must
  actors := ["new NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "new NG-RAN node", receiver := "old NG-RAN node" }, { sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["new NG-RAN node"], receiver := ["old NG-RAN node"] }
  broken := { sender := ["old NG-RAN node"], receiver := ["old NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnuAddressIndicationPassage.watch : Watch xnuAddressIndicationPassage where read := passages "XN-U ADDRESS INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev xnuAddressIndicationComposition : Rule (MessageSent "XN-U ADDRESS INDICATION") where
  sources := [⟨"38.423", "9.1.1.11"⟩]
  strength := .must
  actors := ["new NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := xnuAddressIndicationTable.missing x.ies = [] ∧ xnuAddressIndicationTable.outside x.ies = [] ∧ xnuAddressIndicationTable.invalid x.ies = [] ∧ xnuAddressIndicationTable.misassigned x.criticality = []
  respected := xnuAddressIndicationExample
  broken := { xnuAddressIndicationExample with ies := xnuAddressIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnuAddressIndicationComposition.watch : Watch xnuAddressIndicationComposition where read := sent "XN-U ADDRESS INDICATION"

/-- An IE is not there but in the case that the clause names for it. -/
abbrev xnuAddressIndicationIesInTheirCase : Rule (MessageSent "XN-U ADDRESS INDICATION") where
  sources := [⟨"38.423", "9.1.1.11"⟩]
  strength := .must
  actors := ["new NG-RAN node", "M-NG-RAN node"]
  applies x := x.cases xnuAddressIndicationConditions ≠ []
  demands x := x.withheld xnuAddressIndicationConditions = [] ∧ x.uncalled xnuAddressIndicationConditions = []
  respected := xnuAddressIndicationExample
  broken := { xnuAddressIndicationExample with ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, list "Xn-U Address Information per PDU Session Resources List" [[num "PDU Session ID" 7, num "Secondary Data Forwarding Info from target NG-RAN node List" 7]]], facts := [{ what := "the target M-NG-RAN node decides to split a PDU session between the MN and the SN", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnuAddressIndicationIesInTheirCase.watch : Watch xnuAddressIndicationIesInTheirCase where read := sent "XN-U ADDRESS INDICATION"

/-- What the message says is so for its sender. -/
abbrev xnuAddressIndicationSaysWhatIsSo : Rule (MessageSent "XN-U ADDRESS INDICATION") where
  sources := [⟨"38.423", "9.1.1.11"⟩]
  strength := .must
  actors := ["new NG-RAN node", "M-NG-RAN node"]
  applies x := x.said xnuAddressIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said xnuAddressIndicationMeanings, s.2 = s.1
  respected := xnuAddressIndicationExample
  broken := { xnuAddressIndicationExample with facts := [{ what := "this is data forwarding information, or, from an M-NG-RAN node, data forwarding or Xn-U bearer address information for SN-terminated bearers", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnuAddressIndicationSaysWhatIsSo.watch : Watch xnuAddressIndicationSaysWhatIsSo where read := sent "XN-U ADDRESS INDICATION"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev xnuAddressIndicationUse : Rule (Handled "XN-U ADDRESS INDICATION") where
  sources := [⟨"38.423", "9.1.1.11"⟩]
  strength := .must
  actors := ["old NG-RAN node", "S-NG-RAN node"]
  applies x := x.due xnuAddressIndicationDuties ≠ []
  demands x := ∀ yes ∈ x.due xnuAddressIndicationDuties, x.deed.yes = yes
  respected := ⟨[num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, list "Xn-U Address Information per PDU Session Resources List" [[num "PDU Session ID" 7]], word "CHO MR-DC Indicator" "coordination-only"], { what := "uses the IE", yes := false, ie := ["Xn-U Address Information per PDU Session Resources List"] }⟩
  broken := ⟨[num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, list "Xn-U Address Information per PDU Session Resources List" [[num "PDU Session ID" 7]], word "CHO MR-DC Indicator" "coordination-only"], { what := "uses the IE", ie := ["Xn-U Address Information per PDU Session Resources List"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnuAddressIndicationUse.watch : Watch xnuAddressIndicationUse where read := handled "XN-U ADDRESS INDICATION"

/-! ## 9.1.1.15 RAN MULTICAST GROUP PAGING -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ranMulticastGroupPagingPassage : Rule (BetweenRoles "RAN MULTICAST GROUP PAGING") where
  sources := [⟨"38.423", "9.1.1.15"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranMulticastGroupPagingPassage.watch : Watch ranMulticastGroupPagingPassage where read := passages "RAN MULTICAST GROUP PAGING"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ranMulticastGroupPagingComposition : Rule (MessageSent "RAN MULTICAST GROUP PAGING") where
  sources := [⟨"38.423", "9.1.1.15"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := ranMulticastGroupPagingTable.missing x.ies = [] ∧ ranMulticastGroupPagingTable.outside x.ies = [] ∧ ranMulticastGroupPagingTable.invalid x.ies = [] ∧ ranMulticastGroupPagingTable.misassigned x.criticality = []
  respected := ranMulticastGroupPagingExample
  broken := { ranMulticastGroupPagingExample with ies := ranMulticastGroupPagingExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranMulticastGroupPagingComposition.watch : Watch ranMulticastGroupPagingComposition where read := sent "RAN MULTICAST GROUP PAGING"

/-- What the message says is so for its sender. -/
abbrev ranMulticastGroupPagingSaysWhatIsSo : Rule (MessageSent "RAN MULTICAST GROUP PAGING") where
  sources := [⟨"38.423", "9.1.1.15"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said ranMulticastGroupPagingMeanings ≠ []
  demands x := ∀ s ∈ x.said ranMulticastGroupPagingMeanings, s.2 = s.1
  respected := ranMulticastGroupPagingExample
  broken := { ranMulticastGroupPagingExample with facts := [{ what := "UEs are to be paged for a multicast session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranMulticastGroupPagingSaysWhatIsSo.watch : Watch ranMulticastGroupPagingSaysWhatIsSo where read := sent "RAN MULTICAST GROUP PAGING"

/-! ## 9.1.1.16 RETRIEVE UE CONTEXT CONFIRM -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev retrieveUeContextConfirmPassage : Rule (BetweenRoles "RETRIEVE UE CONTEXT CONFIRM") where
  sources := [⟨"38.423", "9.1.1.16"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "new NG-RAN node", receiver := "old NG-RAN node" }] = true
  respected := { sender := ["new NG-RAN node"], receiver := ["old NG-RAN node"] }
  broken := { sender := ["old NG-RAN node"], receiver := ["old NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextConfirmPassage.watch : Watch retrieveUeContextConfirmPassage where read := passages "RETRIEVE UE CONTEXT CONFIRM"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev retrieveUeContextConfirmComposition : Rule (MessageSent "RETRIEVE UE CONTEXT CONFIRM") where
  sources := [⟨"38.423", "9.1.1.16"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := retrieveUeContextConfirmTable.missing x.ies = [] ∧ retrieveUeContextConfirmTable.outside x.ies = [] ∧ retrieveUeContextConfirmTable.invalid x.ies = [] ∧ retrieveUeContextConfirmTable.misassigned x.criticality = []
  respected := retrieveUeContextConfirmExample
  broken := { retrieveUeContextConfirmExample with ies := retrieveUeContextConfirmExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextConfirmComposition.watch : Watch retrieveUeContextConfirmComposition where read := sent "RETRIEVE UE CONTEXT CONFIRM"

/-- What the message says is so for its sender. -/
abbrev retrieveUeContextConfirmSaysWhatIsSo : Rule (MessageSent "RETRIEVE UE CONTEXT CONFIRM") where
  sources := [⟨"38.423", "9.1.1.16"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies x := x.said retrieveUeContextConfirmMeanings ≠ []
  demands x := ∀ s ∈ x.said retrieveUeContextConfirmMeanings, s.2 = s.1
  respected := retrieveUeContextConfirmExample
  broken := { retrieveUeContextConfirmExample with facts := [{ what := "the message tells whether the new NG-RAN node keeps, when the RRC connection resumes, the S-NG-RAN node that the retrieval of the UE context named, or asks to end an SDT session with RACH without relocation of the UE context", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrieveUeContextConfirmSaysWhatIsSo.watch : Watch retrieveUeContextConfirmSaysWhatIsSo where read := sent "RETRIEVE UE CONTEXT CONFIRM"

/-! ## 9.1.1.17 PARTIAL UE CONTEXT TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev partialUeContextTransferPassage : Rule (BetweenRoles "PARTIAL UE CONTEXT TRANSFER") where
  sources := [⟨"38.423", "9.1.1.17"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "old NG-RAN node", receiver := "new NG-RAN node" }] = true
  respected := { sender := ["old NG-RAN node"], receiver := ["new NG-RAN node"] }
  broken := { sender := ["new NG-RAN node"], receiver := ["new NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferPassage.watch : Watch partialUeContextTransferPassage where read := passages "PARTIAL UE CONTEXT TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev partialUeContextTransferComposition : Rule (MessageSent "PARTIAL UE CONTEXT TRANSFER") where
  sources := [⟨"38.423", "9.1.1.17"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies _ := True
  demands x := partialUeContextTransferTable.missing x.ies = [] ∧ partialUeContextTransferTable.outside x.ies = [] ∧ partialUeContextTransferTable.invalid x.ies = [] ∧ partialUeContextTransferTable.misassigned x.criticality = []
  respected := partialUeContextTransferExample
  broken := { partialUeContextTransferExample with ies := partialUeContextTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferComposition.watch : Watch partialUeContextTransferComposition where read := sent "PARTIAL UE CONTEXT TRANSFER"

/-- What the message says is so for its sender. -/
abbrev partialUeContextTransferSaysWhatIsSo : Rule (MessageSent "PARTIAL UE CONTEXT TRANSFER") where
  sources := [⟨"38.423", "9.1.1.17"⟩]
  strength := .must
  actors := ["old NG-RAN node"]
  applies x := x.said partialUeContextTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said partialUeContextTransferMeanings, s.2 = s.1
  respected := partialUeContextTransferExample
  broken := { partialUeContextTransferExample with facts := [{ what := "this is a part of the UE context, transferred to the new NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferSaysWhatIsSo.watch : Watch partialUeContextTransferSaysWhatIsSo where read := sent "PARTIAL UE CONTEXT TRANSFER"

/-! ## 9.1.1.18 PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev partialUeContextTransferAcknowledgePassage : Rule (BetweenRoles "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.18"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "new NG-RAN node", receiver := "old NG-RAN node" }] = true
  respected := { sender := ["new NG-RAN node"], receiver := ["old NG-RAN node"] }
  broken := { sender := ["old NG-RAN node"], receiver := ["old NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferAcknowledgePassage.watch : Watch partialUeContextTransferAcknowledgePassage where read := passages "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev partialUeContextTransferAcknowledgeComposition : Rule (MessageSent "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.18"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := partialUeContextTransferAcknowledgeTable.missing x.ies = [] ∧ partialUeContextTransferAcknowledgeTable.outside x.ies = [] ∧ partialUeContextTransferAcknowledgeTable.invalid x.ies = [] ∧ partialUeContextTransferAcknowledgeTable.misassigned x.criticality = []
  respected := partialUeContextTransferAcknowledgeExample
  broken := { partialUeContextTransferAcknowledgeExample with ies := partialUeContextTransferAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferAcknowledgeComposition.watch : Watch partialUeContextTransferAcknowledgeComposition where read := sent "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev partialUeContextTransferAcknowledgeContentAsSaid : Rule (MessageSent "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.18"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies x := x.filled partialUeContextTransferAcknowledgeContents ≠ []
  demands x := x.misfilled partialUeContextTransferAcknowledgeContents = []
  respected := partialUeContextTransferAcknowledgeExample
  broken := { partialUeContextTransferAcknowledgeExample with ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, group "SRS Configuration" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferAcknowledgeContentAsSaid.watch : Watch partialUeContextTransferAcknowledgeContentAsSaid where read := sent "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev partialUeContextTransferAcknowledgeSaysWhatIsSo : Rule (MessageSent "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.18"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies x := x.said partialUeContextTransferAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said partialUeContextTransferAcknowledgeMeanings, s.2 = s.1
  respected := partialUeContextTransferAcknowledgeExample
  broken := { partialUeContextTransferAcknowledgeExample with facts := [{ what := "the sender acknowledges the part of the UE context that it was given, and may give data forwarding information for NR SDT", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferAcknowledgeSaysWhatIsSo.watch : Watch partialUeContextTransferAcknowledgeSaysWhatIsSo where read := sent "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, PARTIAL UE CONTEXT TRANSFER, and that nothing has answered yet. -/
abbrev partialUeContextTransferAcknowledgeAnswers : Rule (Reply "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.1.18"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := "PARTIAL UE CONTEXT TRANSFER" ∈ x.asked
  respected := ⟨["PARTIAL UE CONTEXT TRANSFER"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferAcknowledgeAnswers.watch : Watch partialUeContextTransferAcknowledgeAnswers where read := answers "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE" ["PARTIAL UE CONTEXT TRANSFER"] ["PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE", "PARTIAL UE CONTEXT TRANSFER FAILURE"]

/-! ## 9.1.1.19 PARTIAL UE CONTEXT TRANSFER FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev partialUeContextTransferFailurePassage : Rule (BetweenRoles "PARTIAL UE CONTEXT TRANSFER FAILURE") where
  sources := [⟨"38.423", "9.1.1.19"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "new NG-RAN node", receiver := "old NG-RAN node" }] = true
  respected := { sender := ["new NG-RAN node"], receiver := ["old NG-RAN node"] }
  broken := { sender := ["old NG-RAN node"], receiver := ["old NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferFailurePassage.watch : Watch partialUeContextTransferFailurePassage where read := passages "PARTIAL UE CONTEXT TRANSFER FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev partialUeContextTransferFailureComposition : Rule (MessageSent "PARTIAL UE CONTEXT TRANSFER FAILURE") where
  sources := [⟨"38.423", "9.1.1.19"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := partialUeContextTransferFailureTable.missing x.ies = [] ∧ partialUeContextTransferFailureTable.outside x.ies = [] ∧ partialUeContextTransferFailureTable.invalid x.ies = [] ∧ partialUeContextTransferFailureTable.misassigned x.criticality = []
  respected := partialUeContextTransferFailureExample
  broken := { partialUeContextTransferFailureExample with ies := partialUeContextTransferFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferFailureComposition.watch : Watch partialUeContextTransferFailureComposition where read := sent "PARTIAL UE CONTEXT TRANSFER FAILURE"

/-- What the message says is so for its sender. -/
abbrev partialUeContextTransferFailureSaysWhatIsSo : Rule (MessageSent "PARTIAL UE CONTEXT TRANSFER FAILURE") where
  sources := [⟨"38.423", "9.1.1.19"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies x := x.said partialUeContextTransferFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said partialUeContextTransferFailureMeanings, s.2 = s.1
  respected := partialUeContextTransferFailureExample
  broken := { partialUeContextTransferFailureExample with facts := [{ what := "the transfer of a part of the UE context has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferFailureSaysWhatIsSo.watch : Watch partialUeContextTransferFailureSaysWhatIsSo where read := sent "PARTIAL UE CONTEXT TRANSFER FAILURE"

/-- This message is sent for a request that the other node sent, PARTIAL UE CONTEXT TRANSFER, and that nothing has answered yet. -/
abbrev partialUeContextTransferFailureAnswers : Rule (Reply "PARTIAL UE CONTEXT TRANSFER FAILURE") where
  sources := [⟨"38.423", "9.1.1.19"⟩]
  strength := .must
  actors := ["new NG-RAN node"]
  applies _ := True
  demands x := "PARTIAL UE CONTEXT TRANSFER" ∈ x.asked
  respected := ⟨["PARTIAL UE CONTEXT TRANSFER"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialUeContextTransferFailureAnswers.watch : Watch partialUeContextTransferFailureAnswers where read := answers "PARTIAL UE CONTEXT TRANSFER FAILURE" ["PARTIAL UE CONTEXT TRANSFER"] ["PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE", "PARTIAL UE CONTEXT TRANSFER FAILURE"]

end FiveG.Xnap
