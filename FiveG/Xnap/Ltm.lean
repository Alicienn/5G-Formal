import FiveG.Xnap.LtmTables

/-! XnAP, L1/L2 triggered mobility: the rules of 38.423 9.1.5.1 to 9.1.5.8. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.5.1 LTM CONFIGURATION UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ltmConfigurationUpdatePassage : Rule (BetweenRoles "LTM CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.5.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdatePassage.watch : Watch ltmConfigurationUpdatePassage where read := passages "LTM CONFIGURATION UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ltmConfigurationUpdateComposition : Rule (MessageSent "LTM CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.5.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := ltmConfigurationUpdateTable.missing x.ies = [] ∧ ltmConfigurationUpdateTable.outside x.ies = [] ∧ ltmConfigurationUpdateTable.invalid x.ies = [] ∧ ltmConfigurationUpdateTable.misassigned x.criticality = []
  respected := ltmConfigurationUpdateExample
  broken := { ltmConfigurationUpdateExample with ies := ltmConfigurationUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateComposition.watch : Watch ltmConfigurationUpdateComposition where read := sent "LTM CONFIGURATION UPDATE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ltmConfigurationUpdateContentAsSaid : Rule (MessageSent "LTM CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.5.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.filled ltmConfigurationUpdateContents ≠ []
  demands x := x.misfilled ltmConfigurationUpdateContents = []
  respected := ltmConfigurationUpdateExample
  broken := { ltmConfigurationUpdateExample with ies := [num "NG-RAN node 1 UE XnAP ID" 7, group "LTM Updates to Candidate Node Information" [group "Reference Configuration" [group "something else" []]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateContentAsSaid.watch : Watch ltmConfigurationUpdateContentAsSaid where read := sent "LTM CONFIGURATION UPDATE"

/-- What the message says is so for its sender. -/
abbrev ltmConfigurationUpdateSaysWhatIsSo : Rule (MessageSent "LTM CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.5.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said ltmConfigurationUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmConfigurationUpdateMeanings, s.2 = s.1
  respected := ltmConfigurationUpdateExample
  broken := { ltmConfigurationUpdateExample with facts := [{ what := "the sender updates LTM configuration data", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateSaysWhatIsSo.watch : Watch ltmConfigurationUpdateSaysWhatIsSo where read := sent "LTM CONFIGURATION UPDATE"

/-- The Last Target NG-RAN node UE XnAP ID is in one item of the list at most. -/
abbrev ltmConfigurationUpdateLastTargetOnce : Rule (MessageSent "LTM CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.5.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.timesOf ["LTM Updates to Candidate Cell Information List", "Last Target NG-RAN node UE XnAP ID"] ≠ 0
  demands x := x.timesOf ["LTM Updates to Candidate Cell Information List", "Last Target NG-RAN node UE XnAP ID"] = 1
  respected := ltmConfigurationUpdateExample
  broken := { ltmConfigurationUpdateExample with ies := [num "NG-RAN node 1 UE XnAP ID" 7, list "LTM Updates to Candidate Cell Information List" (List.replicate 2 [num "Candidate Cell ID" 7, num "Last Target NG-RAN node UE XnAP ID" 7])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateLastTargetOnce.watch : Watch ltmConfigurationUpdateLastTargetOnce where read := sent "LTM CONFIGURATION UPDATE"

/-! ## 9.1.5.2 LTM CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ltmConfigurationUpdateAcknowledgePassage : Rule (BetweenRoles "LTM CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateAcknowledgePassage.watch : Watch ltmConfigurationUpdateAcknowledgePassage where read := passages "LTM CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ltmConfigurationUpdateAcknowledgeComposition : Rule (MessageSent "LTM CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := ltmConfigurationUpdateAcknowledgeTable.missing x.ies = [] ∧ ltmConfigurationUpdateAcknowledgeTable.outside x.ies = [] ∧ ltmConfigurationUpdateAcknowledgeTable.invalid x.ies = [] ∧ ltmConfigurationUpdateAcknowledgeTable.misassigned x.criticality = []
  respected := ltmConfigurationUpdateAcknowledgeExample
  broken := { ltmConfigurationUpdateAcknowledgeExample with ies := ltmConfigurationUpdateAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateAcknowledgeComposition.watch : Watch ltmConfigurationUpdateAcknowledgeComposition where read := sent "LTM CONFIGURATION UPDATE ACKNOWLEDGE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ltmConfigurationUpdateAcknowledgeContentAsSaid : Rule (MessageSent "LTM CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.filled ltmConfigurationUpdateAcknowledgeContents ≠ []
  demands x := x.misfilled ltmConfigurationUpdateAcknowledgeContents = []
  respected := ltmConfigurationUpdateAcknowledgeExample
  broken := { ltmConfigurationUpdateAcknowledgeExample with ies := [num "NG-RAN node 1 UE XnAP ID" 7, num "NG-RAN node 2 UE XnAP ID" 7, list "LTM Updates from Candidate Cell Information List" [[num "Candidate Cell ID" 7, group "LTM Candidate Configuration" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateAcknowledgeContentAsSaid.watch : Watch ltmConfigurationUpdateAcknowledgeContentAsSaid where read := sent "LTM CONFIGURATION UPDATE ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev ltmConfigurationUpdateAcknowledgeSaysWhatIsSo : Rule (MessageSent "LTM CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said ltmConfigurationUpdateAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmConfigurationUpdateAcknowledgeMeanings, s.2 = s.1
  respected := ltmConfigurationUpdateAcknowledgeExample
  broken := { ltmConfigurationUpdateAcknowledgeExample with facts := [{ what := "the sender acknowledges the update of the information of an LTM configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateAcknowledgeSaysWhatIsSo.watch : Watch ltmConfigurationUpdateAcknowledgeSaysWhatIsSo where read := sent "LTM CONFIGURATION UPDATE ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, LTM CONFIGURATION UPDATE, and that nothing has answered yet. -/
abbrev ltmConfigurationUpdateAcknowledgeAnswers : Rule (Reply "LTM CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "LTM CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["LTM CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateAcknowledgeAnswers.watch : Watch ltmConfigurationUpdateAcknowledgeAnswers where read := answers "LTM CONFIGURATION UPDATE ACKNOWLEDGE" ["LTM CONFIGURATION UPDATE"] ["LTM CONFIGURATION UPDATE ACKNOWLEDGE", "LTM CONFIGURATION UPDATE FAILURE"]

/-! ## 9.1.5.3 LTM CONFIGURATION UPDATE FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ltmConfigurationUpdateFailurePassage : Rule (BetweenRoles "LTM CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.5.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateFailurePassage.watch : Watch ltmConfigurationUpdateFailurePassage where read := passages "LTM CONFIGURATION UPDATE FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ltmConfigurationUpdateFailureComposition : Rule (MessageSent "LTM CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.5.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := ltmConfigurationUpdateFailureTable.missing x.ies = [] ∧ ltmConfigurationUpdateFailureTable.outside x.ies = [] ∧ ltmConfigurationUpdateFailureTable.invalid x.ies = [] ∧ ltmConfigurationUpdateFailureTable.misassigned x.criticality = []
  respected := ltmConfigurationUpdateFailureExample
  broken := { ltmConfigurationUpdateFailureExample with ies := ltmConfigurationUpdateFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateFailureComposition.watch : Watch ltmConfigurationUpdateFailureComposition where read := sent "LTM CONFIGURATION UPDATE FAILURE"

/-- What the message says is so for its sender. -/
abbrev ltmConfigurationUpdateFailureSaysWhatIsSo : Rule (MessageSent "LTM CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.5.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said ltmConfigurationUpdateFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmConfigurationUpdateFailureMeanings, s.2 = s.1
  respected := ltmConfigurationUpdateFailureExample
  broken := { ltmConfigurationUpdateFailureExample with facts := [{ what := "the LTM Configuration Update has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateFailureSaysWhatIsSo.watch : Watch ltmConfigurationUpdateFailureSaysWhatIsSo where read := sent "LTM CONFIGURATION UPDATE FAILURE"

/-- This message is sent for a request that the other node sent, LTM CONFIGURATION UPDATE, and that nothing has answered yet. -/
abbrev ltmConfigurationUpdateFailureAnswers : Rule (Reply "LTM CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.5.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "LTM CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["LTM CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationUpdateFailureAnswers.watch : Watch ltmConfigurationUpdateFailureAnswers where read := answers "LTM CONFIGURATION UPDATE FAILURE" ["LTM CONFIGURATION UPDATE"] ["LTM CONFIGURATION UPDATE ACKNOWLEDGE", "LTM CONFIGURATION UPDATE FAILURE"]

/-! ## 9.1.5.4 TA INFORMATION TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev taInformationTransferPassage : Rule (BetweenRoles "TA INFORMATION TRANSFER") where
  sources := [⟨"38.423", "9.1.5.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taInformationTransferPassage.watch : Watch taInformationTransferPassage where read := passages "TA INFORMATION TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev taInformationTransferComposition : Rule (MessageSent "TA INFORMATION TRANSFER") where
  sources := [⟨"38.423", "9.1.5.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := taInformationTransferTable.missing x.ies = [] ∧ taInformationTransferTable.outside x.ies = [] ∧ taInformationTransferTable.invalid x.ies = [] ∧ taInformationTransferTable.misassigned x.criticality = []
  respected := taInformationTransferExample
  broken := { taInformationTransferExample with ies := taInformationTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taInformationTransferComposition.watch : Watch taInformationTransferComposition where read := sent "TA INFORMATION TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev taInformationTransferContentAsSaid : Rule (MessageSent "TA INFORMATION TRANSFER") where
  sources := [⟨"38.423", "9.1.5.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.filled taInformationTransferContents ≠ []
  demands x := x.misfilled taInformationTransferContents = []
  respected := taInformationTransferExample
  broken := { taInformationTransferExample with ies := [list "TA Information List" [[num "Early RACH Resources Requester ID" 7, num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, group "Tag ID Pointer" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taInformationTransferContentAsSaid.watch : Watch taInformationTransferContentAsSaid where read := sent "TA INFORMATION TRANSFER"

/-- What the message says is so for its sender. -/
abbrev taInformationTransferSaysWhatIsSo : Rule (MessageSent "TA INFORMATION TRANSFER") where
  sources := [⟨"38.423", "9.1.5.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said taInformationTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said taInformationTransferMeanings, s.2 = s.1
  respected := taInformationTransferExample
  broken := { taInformationTransferExample with facts := [{ what := "these are a TA value and the information that goes with it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taInformationTransferSaysWhatIsSo.watch : Watch taInformationTransferSaysWhatIsSo where read := sent "TA INFORMATION TRANSFER"

/-! ## 9.1.5.5 CELL SWITCH NOTIFICATION -/

/-- Between which nodes this message goes, and in which direction, in each of the cases that the clause names. -/
abbrev cellSwitchNotificationPassage : Rule (BetweenRoles "CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.423", "9.1.5.5"⟩]
  strength := .must
  actors := ["source NG-RAN node", "M-NG-RAN node", "source S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "source NG-RAN node", receiver := "target NG-RAN node" }, { sender := "M-NG-RAN node", receiver := "target S-NG-RAN node", case := "this is for dual connectivity" }, { sender := "source S-NG-RAN node", receiver := "M-NG-RAN node", case := "this is for dual connectivity" }] = true
  respected := { sender := ["source NG-RAN node"], receiver := ["target NG-RAN node"] }
  broken := { sender := ["target NG-RAN node"], receiver := ["target NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellSwitchNotificationPassage.watch : Watch cellSwitchNotificationPassage where read := passages "CELL SWITCH NOTIFICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cellSwitchNotificationComposition : Rule (MessageSent "CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.423", "9.1.5.5"⟩]
  strength := .must
  actors := ["source NG-RAN node", "M-NG-RAN node", "source S-NG-RAN node"]
  applies _ := True
  demands x := cellSwitchNotificationTable.missing x.ies = [] ∧ cellSwitchNotificationTable.outside x.ies = [] ∧ cellSwitchNotificationTable.invalid x.ies = [] ∧ cellSwitchNotificationTable.misassigned x.criticality = []
  respected := cellSwitchNotificationExample
  broken := { cellSwitchNotificationExample with ies := cellSwitchNotificationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellSwitchNotificationComposition.watch : Watch cellSwitchNotificationComposition where read := sent "CELL SWITCH NOTIFICATION"

/-- These parts are not in the message: the clause excludes them. -/
abbrev cellSwitchNotificationIesInTheirCase : Rule (MessageSent "CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.423", "9.1.5.5"⟩]
  strength := .must
  actors := ["source NG-RAN node", "M-NG-RAN node", "source S-NG-RAN node"]
  applies x := x.cases cellSwitchNotificationConditions ≠ []
  demands x := x.withheld cellSwitchNotificationConditions = [] ∧ x.uncalled cellSwitchNotificationConditions = []
  respected := cellSwitchNotificationExample
  broken := { cellSwitchNotificationExample with ies := [num "Source NG-RAN node UE XnAP ID reference" 7, num "Target NG-RAN node UE XnAP ID reference" 7, group "Target Cell Global ID" [num "E-UTRA" 7]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellSwitchNotificationIesInTheirCase.watch : Watch cellSwitchNotificationIesInTheirCase where read := sent "CELL SWITCH NOTIFICATION"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev cellSwitchNotificationContentAsSaid : Rule (MessageSent "CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.423", "9.1.5.5"⟩]
  strength := .must
  actors := ["source NG-RAN node", "M-NG-RAN node", "source S-NG-RAN node"]
  applies x := x.filled cellSwitchNotificationContents ≠ []
  demands x := x.misfilled cellSwitchNotificationContents = []
  respected := cellSwitchNotificationExample
  broken := { cellSwitchNotificationExample with ies := [num "Source NG-RAN node UE XnAP ID reference" 7, num "Target NG-RAN node UE XnAP ID reference" 7, num "Target Cell Global ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "something else" []]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellSwitchNotificationContentAsSaid.watch : Watch cellSwitchNotificationContentAsSaid where read := sent "CELL SWITCH NOTIFICATION"

/-- What the message says is so for its sender. -/
abbrev cellSwitchNotificationSaysWhatIsSo : Rule (MessageSent "CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.423", "9.1.5.5"⟩]
  strength := .must
  actors := ["source NG-RAN node", "M-NG-RAN node", "source S-NG-RAN node"]
  applies x := x.said cellSwitchNotificationMeanings ≠ []
  demands x := ∀ s ∈ x.said cellSwitchNotificationMeanings, s.2 = s.1
  respected := cellSwitchNotificationExample
  broken := { cellSwitchNotificationExample with facts := [{ what := "the cell switch command to the UE is initiated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellSwitchNotificationSaysWhatIsSo.watch : Watch cellSwitchNotificationSaysWhatIsSo where read := sent "CELL SWITCH NOTIFICATION"

/-! ## 9.1.5.6 LTM CANCEL -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ltmCancelPassage : Rule (BetweenRoles "LTM CANCEL") where
  sources := [⟨"38.423", "9.1.5.6"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "target NG-RAN node", receiver := "source NG-RAN node" }] = true
  respected := { sender := ["target NG-RAN node"], receiver := ["source NG-RAN node"] }
  broken := { sender := ["source NG-RAN node"], receiver := ["source NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmCancelPassage.watch : Watch ltmCancelPassage where read := passages "LTM CANCEL"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ltmCancelComposition : Rule (MessageSent "LTM CANCEL") where
  sources := [⟨"38.423", "9.1.5.6"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies _ := True
  demands x := ltmCancelTable.missing x.ies = [] ∧ ltmCancelTable.outside x.ies = [] ∧ ltmCancelTable.invalid x.ies = [] ∧ ltmCancelTable.misassigned x.criticality = []
  respected := ltmCancelExample
  broken := { ltmCancelExample with ies := ltmCancelExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmCancelComposition.watch : Watch ltmCancelComposition where read := sent "LTM CANCEL"

/-- What the message says is so for its sender. -/
abbrev ltmCancelSaysWhatIsSo : Rule (MessageSent "LTM CANCEL") where
  sources := [⟨"38.423", "9.1.5.6"⟩]
  strength := .must
  actors := ["target NG-RAN node"]
  applies x := x.said ltmCancelMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmCancelMeanings, s.2 = s.1
  respected := ltmCancelExample
  broken := { ltmCancelExample with facts := [{ what := "the sender cancels an LTM handover that is prepared already", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmCancelSaysWhatIsSo.watch : Watch ltmCancelSaysWhatIsSo where read := sent "LTM CANCEL"

/-! ## 9.1.5.7 CSI-RS COORDINATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev csiRsCoordinationRequestPassage : Rule (BetweenRoles "CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.5.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationRequestPassage.watch : Watch csiRsCoordinationRequestPassage where read := passages "CSI-RS COORDINATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev csiRsCoordinationRequestComposition : Rule (MessageSent "CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.5.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := csiRsCoordinationRequestTable.missing x.ies = [] ∧ csiRsCoordinationRequestTable.outside x.ies = [] ∧ csiRsCoordinationRequestTable.invalid x.ies = [] ∧ csiRsCoordinationRequestTable.misassigned x.criticality = []
  respected := csiRsCoordinationRequestExample
  broken := { csiRsCoordinationRequestExample with ies := csiRsCoordinationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationRequestComposition.watch : Watch csiRsCoordinationRequestComposition where read := sent "CSI-RS COORDINATION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev csiRsCoordinationRequestContentAsSaid : Rule (MessageSent "CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.5.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.filled csiRsCoordinationRequestContents ≠ []
  demands x := x.misfilled csiRsCoordinationRequestContents = []
  respected := csiRsCoordinationRequestExample
  broken := { csiRsCoordinationRequestExample with ies := [num "NG-RAN node1 UE XnAP ID" 7, num "NG-RAN node2 UE XnAP ID" 7, list "CSI-RS Coordination Request List" [[word "Transmission Request" "activate", num "CSI Resource Configuration ID" 1, list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "something else" []]]]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationRequestContentAsSaid.watch : Watch csiRsCoordinationRequestContentAsSaid where read := sent "CSI-RS COORDINATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev csiRsCoordinationRequestSaysWhatIsSo : Rule (MessageSent "CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.5.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said csiRsCoordinationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said csiRsCoordinationRequestMeanings, s.2 = s.1
  respected := csiRsCoordinationRequestExample
  broken := { csiRsCoordinationRequestExample with facts := [{ what := "the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2 are to be coordinated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationRequestSaysWhatIsSo.watch : Watch csiRsCoordinationRequestSaysWhatIsSo where read := sent "CSI-RS COORDINATION REQUEST"

/-! ## 9.1.5.8 CSI-RS COORDINATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev csiRsCoordinationResponsePassage : Rule (BetweenRoles "CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.5.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationResponsePassage.watch : Watch csiRsCoordinationResponsePassage where read := passages "CSI-RS COORDINATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev csiRsCoordinationResponseComposition : Rule (MessageSent "CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.5.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := csiRsCoordinationResponseTable.missing x.ies = [] ∧ csiRsCoordinationResponseTable.outside x.ies = [] ∧ csiRsCoordinationResponseTable.invalid x.ies = [] ∧ csiRsCoordinationResponseTable.misassigned x.criticality = []
  respected := csiRsCoordinationResponseExample
  broken := { csiRsCoordinationResponseExample with ies := csiRsCoordinationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationResponseComposition.watch : Watch csiRsCoordinationResponseComposition where read := sent "CSI-RS COORDINATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev csiRsCoordinationResponseSaysWhatIsSo : Rule (MessageSent "CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.5.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said csiRsCoordinationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said csiRsCoordinationResponseMeanings, s.2 = s.1
  respected := csiRsCoordinationResponseExample
  broken := { csiRsCoordinationResponseExample with facts := [{ what := "this coordinates the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationResponseSaysWhatIsSo.watch : Watch csiRsCoordinationResponseSaysWhatIsSo where read := sent "CSI-RS COORDINATION RESPONSE"

/-- This message is sent for a request that the other node sent, CSI-RS COORDINATION REQUEST, and that nothing has answered yet. -/
abbrev csiRsCoordinationResponseAnswers : Rule (Reply "CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.5.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "CSI-RS COORDINATION REQUEST" ∈ x.asked
  respected := ⟨["CSI-RS COORDINATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsCoordinationResponseAnswers.watch : Watch csiRsCoordinationResponseAnswers where read := answers "CSI-RS COORDINATION RESPONSE" ["CSI-RS COORDINATION REQUEST"] ["CSI-RS COORDINATION RESPONSE"]

end FiveG.Xnap
