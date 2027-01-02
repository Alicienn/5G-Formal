import FiveG.Xnap.InterfaceTables

/-! XnAP, setup, update, reset and removal of the interface, and activation of cells: the rules of 38.423 9.1.3.1 to 9.1.3.15. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.3.1 XN SETUP REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev xnSetupRequestPassage : Rule (BetweenRoles "XN SETUP REQUEST") where
  sources := [⟨"38.423", "9.1.3.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupRequestPassage.watch : Watch xnSetupRequestPassage where read := passages "XN SETUP REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev xnSetupRequestComposition : Rule (MessageSent "XN SETUP REQUEST") where
  sources := [⟨"38.423", "9.1.3.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := xnSetupRequestTable.missing x.ies = [] ∧ xnSetupRequestTable.outside x.ies = [] ∧ xnSetupRequestTable.invalid x.ies = [] ∧ xnSetupRequestTable.misassigned x.criticality = []
  respected := xnSetupRequestExample
  broken := { xnSetupRequestExample with ies := xnSetupRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupRequestComposition.watch : Watch xnSetupRequestComposition where read := sent "XN SETUP REQUEST"

/-- What the message says is so for its sender. -/
abbrev xnSetupRequestSaysWhatIsSo : Rule (MessageSent "XN SETUP REQUEST") where
  sources := [⟨"38.423", "9.1.3.1"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said xnSetupRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said xnSetupRequestMeanings, s.2 = s.1
  respected := xnSetupRequestExample
  broken := { xnSetupRequestExample with facts := [{ what := "this is the application data of the sender for an Xn-C interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupRequestSaysWhatIsSo.watch : Watch xnSetupRequestSaysWhatIsSo where read := sent "XN SETUP REQUEST"

/-! ## 9.1.3.2 XN SETUP RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev xnSetupResponsePassage : Rule (BetweenRoles "XN SETUP RESPONSE") where
  sources := [⟨"38.423", "9.1.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupResponsePassage.watch : Watch xnSetupResponsePassage where read := passages "XN SETUP RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev xnSetupResponseComposition : Rule (MessageSent "XN SETUP RESPONSE") where
  sources := [⟨"38.423", "9.1.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := xnSetupResponseTable.missing x.ies = [] ∧ xnSetupResponseTable.outside x.ies = [] ∧ xnSetupResponseTable.invalid x.ies = [] ∧ xnSetupResponseTable.misassigned x.criticality = []
  respected := xnSetupResponseExample
  broken := { xnSetupResponseExample with ies := xnSetupResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupResponseComposition.watch : Watch xnSetupResponseComposition where read := sent "XN SETUP RESPONSE"

/-- What the message says is so for its sender. -/
abbrev xnSetupResponseSaysWhatIsSo : Rule (MessageSent "XN SETUP RESPONSE") where
  sources := [⟨"38.423", "9.1.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said xnSetupResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said xnSetupResponseMeanings, s.2 = s.1
  respected := xnSetupResponseExample
  broken := { xnSetupResponseExample with facts := [{ what := "this is the application data of the sender for an Xn-C interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupResponseSaysWhatIsSo.watch : Watch xnSetupResponseSaysWhatIsSo where read := sent "XN SETUP RESPONSE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev xnSetupResponseUse : Rule (Handled "XN SETUP RESPONSE") where
  sources := [⟨"38.423", "9.1.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.due xnSetupResponseDuties ≠ []
  demands x := ∀ yes ∈ x.due xnSetupResponseDuties, x.deed.yes = yes
  respected := ⟨[num "Global NG-RAN Node ID" 7, num "TAI Support List" 7, list "List of Served Cells NR" [[num "Served Cell Information NR" 7, num "Served Cell Specific Info Request" 7]]], { what := "uses the IE", yes := false, ie := ["List of Served Cells NR", "Served Cell Specific Info Request"], place := [1] }⟩
  broken := ⟨[num "Global NG-RAN Node ID" 7, num "TAI Support List" 7, list "List of Served Cells NR" [[num "Served Cell Information NR" 7, num "Served Cell Specific Info Request" 7]]], { what := "uses the IE", ie := ["List of Served Cells NR", "Served Cell Specific Info Request"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupResponseUse.watch : Watch xnSetupResponseUse where read := handled "XN SETUP RESPONSE"

/-- This message is sent for a request that the other node sent, XN SETUP REQUEST, and that nothing has answered yet. -/
abbrev xnSetupResponseAnswers : Rule (Reply "XN SETUP RESPONSE") where
  sources := [⟨"38.423", "9.1.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "XN SETUP REQUEST" ∈ x.asked
  respected := ⟨["XN SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupResponseAnswers.watch : Watch xnSetupResponseAnswers where read := answers "XN SETUP RESPONSE" ["XN SETUP REQUEST"] ["XN SETUP RESPONSE", "XN SETUP FAILURE"]

/-! ## 9.1.3.3 XN SETUP FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev xnSetupFailurePassage : Rule (BetweenRoles "XN SETUP FAILURE") where
  sources := [⟨"38.423", "9.1.3.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupFailurePassage.watch : Watch xnSetupFailurePassage where read := passages "XN SETUP FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev xnSetupFailureComposition : Rule (MessageSent "XN SETUP FAILURE") where
  sources := [⟨"38.423", "9.1.3.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := xnSetupFailureTable.missing x.ies = [] ∧ xnSetupFailureTable.outside x.ies = [] ∧ xnSetupFailureTable.invalid x.ies = [] ∧ xnSetupFailureTable.misassigned x.criticality = []
  respected := xnSetupFailureExample
  broken := { xnSetupFailureExample with ies := xnSetupFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupFailureComposition.watch : Watch xnSetupFailureComposition where read := sent "XN SETUP FAILURE"

/-- What the message says is so for its sender. -/
abbrev xnSetupFailureSaysWhatIsSo : Rule (MessageSent "XN SETUP FAILURE") where
  sources := [⟨"38.423", "9.1.3.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said xnSetupFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said xnSetupFailureMeanings, s.2 = s.1
  respected := xnSetupFailureExample
  broken := { xnSetupFailureExample with facts := [{ what := "the Xn Setup has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupFailureSaysWhatIsSo.watch : Watch xnSetupFailureSaysWhatIsSo where read := sent "XN SETUP FAILURE"

/-- This message is sent for a request that the other node sent, XN SETUP REQUEST, and that nothing has answered yet. -/
abbrev xnSetupFailureAnswers : Rule (Reply "XN SETUP FAILURE") where
  sources := [⟨"38.423", "9.1.3.3"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "XN SETUP REQUEST" ∈ x.asked
  respected := ⟨["XN SETUP REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSetupFailureAnswers.watch : Watch xnSetupFailureAnswers where read := answers "XN SETUP FAILURE" ["XN SETUP REQUEST"] ["XN SETUP RESPONSE", "XN SETUP FAILURE"]

/-! ## 9.1.3.4 NG-RAN NODE CONFIGURATION UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ngRanNodeConfigurationUpdatePassage : Rule (BetweenRoles "NG-RAN NODE CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdatePassage.watch : Watch ngRanNodeConfigurationUpdatePassage where read := passages "NG-RAN NODE CONFIGURATION UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ngRanNodeConfigurationUpdateComposition : Rule (MessageSent "NG-RAN NODE CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := ngRanNodeConfigurationUpdateTable.missing x.ies = [] ∧ ngRanNodeConfigurationUpdateTable.outside x.ies = [] ∧ ngRanNodeConfigurationUpdateTable.invalid x.ies = [] ∧ ngRanNodeConfigurationUpdateTable.misassigned x.criticality = []
  respected := ngRanNodeConfigurationUpdateExample
  broken := { ngRanNodeConfigurationUpdateExample with ies := ngRanNodeConfigurationUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateComposition.watch : Watch ngRanNodeConfigurationUpdateComposition where read := sent "NG-RAN NODE CONFIGURATION UPDATE"

/-- An IE with a condition is there when the condition holds and is not there when it does not hold. -/
abbrev ngRanNodeConfigurationUpdateIesInTheirCase : Rule (MessageSent "NG-RAN NODE CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.cases ngRanNodeConfigurationUpdateConditions ≠ []
  demands x := x.withheld ngRanNodeConfigurationUpdateConditions = [] ∧ x.uncalled ngRanNodeConfigurationUpdateConditions = []
  respected := ngRanNodeConfigurationUpdateExample
  broken := { ngRanNodeConfigurationUpdateExample with ies := [group "gNB" [], list "Coverage Modification List" [[group "Global NG-RAN Cell Identity" [num "E-UTRAN" 7], num "Cell Coverage State" 1, list "SSB Coverage Modification List" [[num "SSB Index" 1, num "SSB Coverage State" 1]]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateIesInTheirCase.watch : Watch ngRanNodeConfigurationUpdateIesInTheirCase where read := sent "NG-RAN NODE CONFIGURATION UPDATE"

/-- What the message says is so for its sender. -/
abbrev ngRanNodeConfigurationUpdateSaysWhatIsSo : Rule (MessageSent "NG-RAN NODE CONFIGURATION UPDATE") where
  sources := [⟨"38.423", "9.1.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said ngRanNodeConfigurationUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said ngRanNodeConfigurationUpdateMeanings, s.2 = s.1
  respected := ngRanNodeConfigurationUpdateExample
  broken := { ngRanNodeConfigurationUpdateExample with facts := [{ what := "this is updated information of the sender for an Xn-C interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateSaysWhatIsSo.watch : Watch ngRanNodeConfigurationUpdateSaysWhatIsSo where read := sent "NG-RAN NODE CONFIGURATION UPDATE"

/-! ## 9.1.3.5 NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ngRanNodeConfigurationUpdateAcknowledgePassage : Rule (BetweenRoles "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.5"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateAcknowledgePassage.watch : Watch ngRanNodeConfigurationUpdateAcknowledgePassage where read := passages "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ngRanNodeConfigurationUpdateAcknowledgeComposition : Rule (MessageSent "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.5"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := ngRanNodeConfigurationUpdateAcknowledgeTable.missing x.ies = [] ∧ ngRanNodeConfigurationUpdateAcknowledgeTable.outside x.ies = [] ∧ ngRanNodeConfigurationUpdateAcknowledgeTable.invalid x.ies = [] ∧ ngRanNodeConfigurationUpdateAcknowledgeTable.misassigned x.criticality = []
  respected := ngRanNodeConfigurationUpdateAcknowledgeExample
  broken := { ngRanNodeConfigurationUpdateAcknowledgeExample with ies := ngRanNodeConfigurationUpdateAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateAcknowledgeComposition.watch : Watch ngRanNodeConfigurationUpdateAcknowledgeComposition where read := sent "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev ngRanNodeConfigurationUpdateAcknowledgeSaysWhatIsSo : Rule (MessageSent "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.5"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said ngRanNodeConfigurationUpdateAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said ngRanNodeConfigurationUpdateAcknowledgeMeanings, s.2 = s.1
  respected := ngRanNodeConfigurationUpdateAcknowledgeExample
  broken := { ngRanNodeConfigurationUpdateAcknowledgeExample with facts := [{ what := "the sender acknowledges the update of the information for a TNL association", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateAcknowledgeSaysWhatIsSo.watch : Watch ngRanNodeConfigurationUpdateAcknowledgeSaysWhatIsSo where read := sent "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, NG-RAN NODE CONFIGURATION UPDATE, and that nothing has answered yet. -/
abbrev ngRanNodeConfigurationUpdateAcknowledgeAnswers : Rule (Reply "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.5"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "NG-RAN NODE CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["NG-RAN NODE CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateAcknowledgeAnswers.watch : Watch ngRanNodeConfigurationUpdateAcknowledgeAnswers where read := answers "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE" ["NG-RAN NODE CONFIGURATION UPDATE"] ["NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE", "NG-RAN NODE CONFIGURATION UPDATE FAILURE"]

/-! ## 9.1.3.6 NG-RAN NODE CONFIGURATION UPDATE FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ngRanNodeConfigurationUpdateFailurePassage : Rule (BetweenRoles "NG-RAN NODE CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.3.6"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateFailurePassage.watch : Watch ngRanNodeConfigurationUpdateFailurePassage where read := passages "NG-RAN NODE CONFIGURATION UPDATE FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ngRanNodeConfigurationUpdateFailureComposition : Rule (MessageSent "NG-RAN NODE CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.3.6"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := ngRanNodeConfigurationUpdateFailureTable.missing x.ies = [] ∧ ngRanNodeConfigurationUpdateFailureTable.outside x.ies = [] ∧ ngRanNodeConfigurationUpdateFailureTable.invalid x.ies = [] ∧ ngRanNodeConfigurationUpdateFailureTable.misassigned x.criticality = []
  respected := ngRanNodeConfigurationUpdateFailureExample
  broken := { ngRanNodeConfigurationUpdateFailureExample with ies := ngRanNodeConfigurationUpdateFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateFailureComposition.watch : Watch ngRanNodeConfigurationUpdateFailureComposition where read := sent "NG-RAN NODE CONFIGURATION UPDATE FAILURE"

/-- What the message says is so for its sender. -/
abbrev ngRanNodeConfigurationUpdateFailureSaysWhatIsSo : Rule (MessageSent "NG-RAN NODE CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.3.6"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said ngRanNodeConfigurationUpdateFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said ngRanNodeConfigurationUpdateFailureMeanings, s.2 = s.1
  respected := ngRanNodeConfigurationUpdateFailureExample
  broken := { ngRanNodeConfigurationUpdateFailureExample with facts := [{ what := "the NG-RAN node Configuration Update has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateFailureSaysWhatIsSo.watch : Watch ngRanNodeConfigurationUpdateFailureSaysWhatIsSo where read := sent "NG-RAN NODE CONFIGURATION UPDATE FAILURE"

/-- This message is sent for a request that the other node sent, NG-RAN NODE CONFIGURATION UPDATE, and that nothing has answered yet. -/
abbrev ngRanNodeConfigurationUpdateFailureAnswers : Rule (Reply "NG-RAN NODE CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.423", "9.1.3.6"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "NG-RAN NODE CONFIGURATION UPDATE" ∈ x.asked
  respected := ⟨["NG-RAN NODE CONFIGURATION UPDATE"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanNodeConfigurationUpdateFailureAnswers.watch : Watch ngRanNodeConfigurationUpdateFailureAnswers where read := answers "NG-RAN NODE CONFIGURATION UPDATE FAILURE" ["NG-RAN NODE CONFIGURATION UPDATE"] ["NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE", "NG-RAN NODE CONFIGURATION UPDATE FAILURE"]

/-! ## 9.1.3.7 CELL ACTIVATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cellActivationRequestPassage : Rule (BetweenRoles "CELL ACTIVATION REQUEST") where
  sources := [⟨"38.423", "9.1.3.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationRequestPassage.watch : Watch cellActivationRequestPassage where read := passages "CELL ACTIVATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cellActivationRequestComposition : Rule (MessageSent "CELL ACTIVATION REQUEST") where
  sources := [⟨"38.423", "9.1.3.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := cellActivationRequestTable.missing x.ies = [] ∧ cellActivationRequestTable.outside x.ies = [] ∧ cellActivationRequestTable.invalid x.ies = [] ∧ cellActivationRequestTable.misassigned x.criticality = []
  respected := cellActivationRequestExample
  broken := { cellActivationRequestExample with ies := cellActivationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationRequestComposition.watch : Watch cellActivationRequestComposition where read := sent "CELL ACTIVATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev cellActivationRequestSaysWhatIsSo : Rule (MessageSent "CELL ACTIVATION REQUEST") where
  sources := [⟨"38.423", "9.1.3.7"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said cellActivationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said cellActivationRequestMeanings, s.2 = s.1
  respected := cellActivationRequestExample
  broken := { cellActivationRequestExample with facts := [{ what := "the sender asks to activate again cells or SSB beams, one or more, that were switched off before", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationRequestSaysWhatIsSo.watch : Watch cellActivationRequestSaysWhatIsSo where read := sent "CELL ACTIVATION REQUEST"

/-! ## 9.1.3.8 CELL ACTIVATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cellActivationResponsePassage : Rule (BetweenRoles "CELL ACTIVATION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationResponsePassage.watch : Watch cellActivationResponsePassage where read := passages "CELL ACTIVATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cellActivationResponseComposition : Rule (MessageSent "CELL ACTIVATION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := cellActivationResponseTable.missing x.ies = [] ∧ cellActivationResponseTable.outside x.ies = [] ∧ cellActivationResponseTable.invalid x.ies = [] ∧ cellActivationResponseTable.misassigned x.criticality = []
  respected := cellActivationResponseExample
  broken := { cellActivationResponseExample with ies := cellActivationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationResponseComposition.watch : Watch cellActivationResponseComposition where read := sent "CELL ACTIVATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev cellActivationResponseSaysWhatIsSo : Rule (MessageSent "CELL ACTIVATION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said cellActivationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said cellActivationResponseMeanings, s.2 = s.1
  respected := cellActivationResponseExample
  broken := { cellActivationResponseExample with facts := [{ what := "cells, one or more, that were switched off before are activated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationResponseSaysWhatIsSo.watch : Watch cellActivationResponseSaysWhatIsSo where read := sent "CELL ACTIVATION RESPONSE"

/-- This message is sent for a request that the other node sent, CELL ACTIVATION REQUEST, and that nothing has answered yet. -/
abbrev cellActivationResponseAnswers : Rule (Reply "CELL ACTIVATION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.8"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "CELL ACTIVATION REQUEST" ∈ x.asked
  respected := ⟨["CELL ACTIVATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationResponseAnswers.watch : Watch cellActivationResponseAnswers where read := answers "CELL ACTIVATION RESPONSE" ["CELL ACTIVATION REQUEST"] ["CELL ACTIVATION RESPONSE", "CELL ACTIVATION FAILURE"]

/-! ## 9.1.3.9 CELL ACTIVATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cellActivationFailurePassage : Rule (BetweenRoles "CELL ACTIVATION FAILURE") where
  sources := [⟨"38.423", "9.1.3.9"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationFailurePassage.watch : Watch cellActivationFailurePassage where read := passages "CELL ACTIVATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cellActivationFailureComposition : Rule (MessageSent "CELL ACTIVATION FAILURE") where
  sources := [⟨"38.423", "9.1.3.9"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := cellActivationFailureTable.missing x.ies = [] ∧ cellActivationFailureTable.outside x.ies = [] ∧ cellActivationFailureTable.invalid x.ies = [] ∧ cellActivationFailureTable.misassigned x.criticality = []
  respected := cellActivationFailureExample
  broken := { cellActivationFailureExample with ies := cellActivationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationFailureComposition.watch : Watch cellActivationFailureComposition where read := sent "CELL ACTIVATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev cellActivationFailureSaysWhatIsSo : Rule (MessageSent "CELL ACTIVATION FAILURE") where
  sources := [⟨"38.423", "9.1.3.9"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said cellActivationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said cellActivationFailureMeanings, s.2 = s.1
  respected := cellActivationFailureExample
  broken := { cellActivationFailureExample with facts := [{ what := "the activation of the cells has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationFailureSaysWhatIsSo.watch : Watch cellActivationFailureSaysWhatIsSo where read := sent "CELL ACTIVATION FAILURE"

/-- This message is sent for a request that the other node sent, CELL ACTIVATION REQUEST, and that nothing has answered yet. -/
abbrev cellActivationFailureAnswers : Rule (Reply "CELL ACTIVATION FAILURE") where
  sources := [⟨"38.423", "9.1.3.9"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "CELL ACTIVATION REQUEST" ∈ x.asked
  respected := ⟨["CELL ACTIVATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellActivationFailureAnswers.watch : Watch cellActivationFailureAnswers where read := answers "CELL ACTIVATION FAILURE" ["CELL ACTIVATION REQUEST"] ["CELL ACTIVATION RESPONSE", "CELL ACTIVATION FAILURE"]

/-! ## 9.1.3.10 RESET REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resetRequestPassage : Rule (BetweenRoles "RESET REQUEST") where
  sources := [⟨"38.423", "9.1.3.10"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetRequestPassage.watch : Watch resetRequestPassage where read := passages "RESET REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resetRequestComposition : Rule (MessageSent "RESET REQUEST") where
  sources := [⟨"38.423", "9.1.3.10"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := resetRequestTable.missing x.ies = [] ∧ resetRequestTable.outside x.ies = [] ∧ resetRequestTable.invalid x.ies = [] ∧ resetRequestTable.misassigned x.criticality = []
  respected := resetRequestExample
  broken := { resetRequestExample with ies := resetRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetRequestComposition.watch : Watch resetRequestComposition where read := sent "RESET REQUEST"

/-- What the message says is so for its sender. -/
abbrev resetRequestSaysWhatIsSo : Rule (MessageSent "RESET REQUEST") where
  sources := [⟨"38.423", "9.1.3.10"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said resetRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said resetRequestMeanings, s.2 = s.1
  respected := resetRequestExample
  broken := { resetRequestExample with facts := [{ what := "the sender asks for the Xn interface to be reset", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetRequestSaysWhatIsSo.watch : Watch resetRequestSaysWhatIsSo where read := sent "RESET REQUEST"

/-! ## 9.1.3.11 RESET RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resetResponsePassage : Rule (BetweenRoles "RESET RESPONSE") where
  sources := [⟨"38.423", "9.1.3.11"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetResponsePassage.watch : Watch resetResponsePassage where read := passages "RESET RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resetResponseComposition : Rule (MessageSent "RESET RESPONSE") where
  sources := [⟨"38.423", "9.1.3.11"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := resetResponseTable.missing x.ies = [] ∧ resetResponseTable.outside x.ies = [] ∧ resetResponseTable.invalid x.ies = [] ∧ resetResponseTable.misassigned x.criticality = []
  respected := resetResponseExample
  broken := { resetResponseExample with ies := resetResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetResponseComposition.watch : Watch resetResponseComposition where read := sent "RESET RESPONSE"

/-- What the message says is so for its sender. -/
abbrev resetResponseSaysWhatIsSo : Rule (MessageSent "RESET RESPONSE") where
  sources := [⟨"38.423", "9.1.3.11"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said resetResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said resetResponseMeanings, s.2 = s.1
  respected := resetResponseExample
  broken := { resetResponseExample with facts := [{ what := "this is the response to a request to reset the Xn interface", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetResponseSaysWhatIsSo.watch : Watch resetResponseSaysWhatIsSo where read := sent "RESET RESPONSE"

/-- This message is sent for a request that the other node sent, RESET REQUEST, and that nothing has answered yet. -/
abbrev resetResponseAnswers : Rule (Reply "RESET RESPONSE") where
  sources := [⟨"38.423", "9.1.3.11"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "RESET REQUEST" ∈ x.asked
  respected := ⟨["RESET REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetResponseAnswers.watch : Watch resetResponseAnswers where read := answers "RESET RESPONSE" ["RESET REQUEST"] ["RESET RESPONSE"]

/-! ## 9.1.3.12 ERROR INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev errorIndicationPassage : Rule (BetweenRoles "ERROR INDICATION") where
  sources := [⟨"38.423", "9.1.3.12"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationPassage.watch : Watch errorIndicationPassage where read := passages "ERROR INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev errorIndicationComposition : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.423", "9.1.3.12"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := errorIndicationTable.missing x.ies = [] ∧ errorIndicationTable.outside x.ies = [] ∧ errorIndicationTable.invalid x.ies = [] ∧ errorIndicationTable.misassigned x.criticality = []
  respected := errorIndicationExample
  broken := { errorIndicationExample with ies := [num "Old NG-RAN node UE XnAP ID" 7, num "Old NG-RAN node UE XnAP ID" 7] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationComposition.watch : Watch errorIndicationComposition where read := sent "ERROR INDICATION"

/-- What the message says is so for its sender. -/
abbrev errorIndicationSaysWhatIsSo : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.423", "9.1.3.12"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said errorIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said errorIndicationMeanings, s.2 = s.1
  respected := errorIndicationExample
  broken := { errorIndicationExample with facts := [{ what := "an error was detected in the NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationSaysWhatIsSo.watch : Watch errorIndicationSaysWhatIsSo where read := sent "ERROR INDICATION"

/-! ## 9.1.3.13 XN REMOVAL REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev xnRemovalRequestPassage : Rule (BetweenRoles "XN REMOVAL REQUEST") where
  sources := [⟨"38.423", "9.1.3.13"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalRequestPassage.watch : Watch xnRemovalRequestPassage where read := passages "XN REMOVAL REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev xnRemovalRequestComposition : Rule (MessageSent "XN REMOVAL REQUEST") where
  sources := [⟨"38.423", "9.1.3.13"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := xnRemovalRequestTable.missing x.ies = [] ∧ xnRemovalRequestTable.outside x.ies = [] ∧ xnRemovalRequestTable.invalid x.ies = [] ∧ xnRemovalRequestTable.misassigned x.criticality = []
  respected := xnRemovalRequestExample
  broken := { xnRemovalRequestExample with ies := xnRemovalRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalRequestComposition.watch : Watch xnRemovalRequestComposition where read := sent "XN REMOVAL REQUEST"

/-- What the message says is so for its sender. -/
abbrev xnRemovalRequestSaysWhatIsSo : Rule (MessageSent "XN REMOVAL REQUEST") where
  sources := [⟨"38.423", "9.1.3.13"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said xnRemovalRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said xnRemovalRequestMeanings, s.2 = s.1
  respected := xnRemovalRequestExample
  broken := { xnRemovalRequestExample with facts := [{ what := "the sender starts the removal of the interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalRequestSaysWhatIsSo.watch : Watch xnRemovalRequestSaysWhatIsSo where read := sent "XN REMOVAL REQUEST"

/-! ## 9.1.3.14 XN REMOVAL RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev xnRemovalResponsePassage : Rule (BetweenRoles "XN REMOVAL RESPONSE") where
  sources := [⟨"38.423", "9.1.3.14"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalResponsePassage.watch : Watch xnRemovalResponsePassage where read := passages "XN REMOVAL RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev xnRemovalResponseComposition : Rule (MessageSent "XN REMOVAL RESPONSE") where
  sources := [⟨"38.423", "9.1.3.14"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := xnRemovalResponseTable.missing x.ies = [] ∧ xnRemovalResponseTable.outside x.ies = [] ∧ xnRemovalResponseTable.invalid x.ies = [] ∧ xnRemovalResponseTable.misassigned x.criticality = []
  respected := xnRemovalResponseExample
  broken := { xnRemovalResponseExample with ies := xnRemovalResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalResponseComposition.watch : Watch xnRemovalResponseComposition where read := sent "XN REMOVAL RESPONSE"

/-- What the message says is so for its sender. -/
abbrev xnRemovalResponseSaysWhatIsSo : Rule (MessageSent "XN REMOVAL RESPONSE") where
  sources := [⟨"38.423", "9.1.3.14"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said xnRemovalResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said xnRemovalResponseMeanings, s.2 = s.1
  respected := xnRemovalResponseExample
  broken := { xnRemovalResponseExample with facts := [{ what := "the sender acknowledges that the removal of the interface instance begins", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalResponseSaysWhatIsSo.watch : Watch xnRemovalResponseSaysWhatIsSo where read := sent "XN REMOVAL RESPONSE"

/-- This message is sent for a request that the other node sent, XN REMOVAL REQUEST, and that nothing has answered yet. -/
abbrev xnRemovalResponseAnswers : Rule (Reply "XN REMOVAL RESPONSE") where
  sources := [⟨"38.423", "9.1.3.14"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "XN REMOVAL REQUEST" ∈ x.asked
  respected := ⟨["XN REMOVAL REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalResponseAnswers.watch : Watch xnRemovalResponseAnswers where read := answers "XN REMOVAL RESPONSE" ["XN REMOVAL REQUEST"] ["XN REMOVAL RESPONSE", "XN REMOVAL FAILURE"]

/-! ## 9.1.3.15 XN REMOVAL FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev xnRemovalFailurePassage : Rule (BetweenRoles "XN REMOVAL FAILURE") where
  sources := [⟨"38.423", "9.1.3.15"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalFailurePassage.watch : Watch xnRemovalFailurePassage where read := passages "XN REMOVAL FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev xnRemovalFailureComposition : Rule (MessageSent "XN REMOVAL FAILURE") where
  sources := [⟨"38.423", "9.1.3.15"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := xnRemovalFailureTable.missing x.ies = [] ∧ xnRemovalFailureTable.outside x.ies = [] ∧ xnRemovalFailureTable.invalid x.ies = [] ∧ xnRemovalFailureTable.misassigned x.criticality = []
  respected := xnRemovalFailureExample
  broken := { xnRemovalFailureExample with ies := xnRemovalFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalFailureComposition.watch : Watch xnRemovalFailureComposition where read := sent "XN REMOVAL FAILURE"

/-- What the message says is so for its sender. -/
abbrev xnRemovalFailureSaysWhatIsSo : Rule (MessageSent "XN REMOVAL FAILURE") where
  sources := [⟨"38.423", "9.1.3.15"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said xnRemovalFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said xnRemovalFailureMeanings, s.2 = s.1
  respected := xnRemovalFailureExample
  broken := { xnRemovalFailureExample with facts := [{ what := "the sender cannot accept the removal of the interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalFailureSaysWhatIsSo.watch : Watch xnRemovalFailureSaysWhatIsSo where read := sent "XN REMOVAL FAILURE"

/-- This message is sent for a request that the other node sent, XN REMOVAL REQUEST, and that nothing has answered yet. -/
abbrev xnRemovalFailureAnswers : Rule (Reply "XN REMOVAL FAILURE") where
  sources := [⟨"38.423", "9.1.3.15"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "XN REMOVAL REQUEST" ∈ x.asked
  respected := ⟨["XN REMOVAL REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnRemovalFailureAnswers.watch : Watch xnRemovalFailureAnswers where read := answers "XN REMOVAL FAILURE" ["XN REMOVAL REQUEST"] ["XN REMOVAL RESPONSE", "XN REMOVAL FAILURE"]

end FiveG.Xnap
