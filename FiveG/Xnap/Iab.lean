import FiveG.Xnap.IabTables

/-! XnAP, IAB: the rules of 38.423 9.1.4.1 to 9.1.4.7. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.4.1 F1-C TRAFFIC TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev f1cTrafficTransferPassage : Rule (BetweenRoles "F1-C TRAFFIC TRANSFER") where
  sources := [⟨"38.423", "9.1.4.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }, { sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1cTrafficTransferPassage.watch : Watch f1cTrafficTransferPassage where read := passages "F1-C TRAFFIC TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev f1cTrafficTransferComposition : Rule (MessageSent "F1-C TRAFFIC TRANSFER") where
  sources := [⟨"38.423", "9.1.4.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node"]
  applies _ := True
  demands x := f1cTrafficTransferTable.missing x.ies = [] ∧ f1cTrafficTransferTable.outside x.ies = [] ∧ f1cTrafficTransferTable.invalid x.ies = [] ∧ f1cTrafficTransferTable.misassigned x.criticality = []
  respected := f1cTrafficTransferExample
  broken := { f1cTrafficTransferExample with ies := f1cTrafficTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1cTrafficTransferComposition.watch : Watch f1cTrafficTransferComposition where read := sent "F1-C TRAFFIC TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev f1cTrafficTransferContentAsSaid : Rule (MessageSent "F1-C TRAFFIC TRANSFER") where
  sources := [⟨"38.423", "9.1.4.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node"]
  applies x := x.filled f1cTrafficTransferContents ≠ []
  demands x := x.misfilled f1cTrafficTransferContents = []
  respected := f1cTrafficTransferExample
  broken := { f1cTrafficTransferExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "F1-C Traffic Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1cTrafficTransferContentAsSaid.watch : Watch f1cTrafficTransferContentAsSaid where read := sent "F1-C TRAFFIC TRANSFER"

/-- What the message says is so for its sender. -/
abbrev f1cTrafficTransferSaysWhatIsSo : Rule (MessageSent "F1-C TRAFFIC TRANSFER") where
  sources := [⟨"38.423", "9.1.4.1"⟩]
  strength := .must
  actors := ["M-NG-RAN node", "S-NG-RAN node"]
  applies x := x.said f1cTrafficTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said f1cTrafficTransferMeanings, s.2 = s.1
  respected := f1cTrafficTransferExample
  broken := { f1cTrafficTransferExample with facts := [{ what := "this is F1-C traffic to or from an IAB-node in dual connectivity", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1cTrafficTransferSaysWhatIsSo.watch : Watch f1cTrafficTransferSaysWhatIsSo where read := sent "F1-C TRAFFIC TRANSFER"

/-! ## 9.1.4.2 IAB TRANSPORT MIGRATION MANAGEMENT REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTransportMigrationManagementRequestPassage : Rule (BetweenRoles "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST") where
  sources := [⟨"38.423", "9.1.4.2"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies _ := True
  demands x := x.follows [{ sender := "F1-terminating IAB-donor", receiver := "non-F1-terminating IAB-donor" }] = true
  respected := { sender := ["F1-terminating IAB-donor"], receiver := ["non-F1-terminating IAB-donor"] }
  broken := { sender := ["non-F1-terminating IAB-donor"], receiver := ["non-F1-terminating IAB-donor"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRequestPassage.watch : Watch iabTransportMigrationManagementRequestPassage where read := passages "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTransportMigrationManagementRequestComposition : Rule (MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST") where
  sources := [⟨"38.423", "9.1.4.2"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies _ := True
  demands x := iabTransportMigrationManagementRequestTable.missing x.ies = [] ∧ iabTransportMigrationManagementRequestTable.outside x.ies = [] ∧ iabTransportMigrationManagementRequestTable.invalid x.ies = [] ∧ iabTransportMigrationManagementRequestTable.misassigned x.criticality = []
  respected := iabTransportMigrationManagementRequestExample
  broken := { iabTransportMigrationManagementRequestExample with ies := iabTransportMigrationManagementRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRequestComposition.watch : Watch iabTransportMigrationManagementRequestComposition where read := sent "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"

/-- An IE is not there but in the case that the clause names for it. -/
abbrev iabTransportMigrationManagementRequestIesInTheirCase : Rule (MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST") where
  sources := [⟨"38.423", "9.1.4.2"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies x := x.cases iabTransportMigrationManagementRequestConditions ≠ []
  demands x := x.withheld iabTransportMigrationManagementRequestConditions = [] ∧ x.uncalled iabTransportMigrationManagementRequestConditions = []
  respected := iabTransportMigrationManagementRequestExample
  broken := { iabTransportMigrationManagementRequestExample with ies := [num "F1-Terminating IAB-donor UE XnAP ID" 7, num "Non-F1-Terminating IAB-donor UE XnAP ID" 7, num "Mobile IAB-MT BAP Address" 7], facts := [{ what := "the sender has nothing but the BAP address of the mobile IAB-MT, and not the UE XnAP ID that the RRC-terminating IAB-donor assigned for it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRequestIesInTheirCase.watch : Watch iabTransportMigrationManagementRequestIesInTheirCase where read := sent "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"

/-- What the message says is so for its sender. -/
abbrev iabTransportMigrationManagementRequestSaysWhatIsSo : Rule (MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST") where
  sources := [⟨"38.423", "9.1.4.2"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies x := x.said iabTransportMigrationManagementRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTransportMigrationManagementRequestMeanings, s.2 = s.1
  respected := iabTransportMigrationManagementRequestExample
  broken := { iabTransportMigrationManagementRequestExample with facts := [{ what := "the sender sets up, modifies or releases the configuration for the migration of the traffic of the boundary IAB-node and of its descendants between the two IAB-donors", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRequestSaysWhatIsSo.watch : Watch iabTransportMigrationManagementRequestSaysWhatIsSo where read := sent "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"

/-! ## 9.1.4.3 IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTransportMigrationManagementResponsePassage : Rule (BetweenRoles "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE") where
  sources := [⟨"38.423", "9.1.4.3"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := x.follows [{ sender := "non-F1-terminating IAB-donor", receiver := "F1-terminating IAB-donor" }] = true
  respected := { sender := ["non-F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  broken := { sender := ["F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementResponsePassage.watch : Watch iabTransportMigrationManagementResponsePassage where read := passages "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTransportMigrationManagementResponseComposition : Rule (MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE") where
  sources := [⟨"38.423", "9.1.4.3"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := iabTransportMigrationManagementResponseTable.missing x.ies = [] ∧ iabTransportMigrationManagementResponseTable.outside x.ies = [] ∧ iabTransportMigrationManagementResponseTable.invalid x.ies = [] ∧ iabTransportMigrationManagementResponseTable.misassigned x.criticality = []
  respected := iabTransportMigrationManagementResponseExample
  broken := { iabTransportMigrationManagementResponseExample with ies := iabTransportMigrationManagementResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementResponseComposition.watch : Watch iabTransportMigrationManagementResponseComposition where read := sent "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE"

/-- What the message says is so for its sender. -/
abbrev iabTransportMigrationManagementResponseSaysWhatIsSo : Rule (MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE") where
  sources := [⟨"38.423", "9.1.4.3"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies x := x.said iabTransportMigrationManagementResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTransportMigrationManagementResponseMeanings, s.2 = s.1
  respected := iabTransportMigrationManagementResponseExample
  broken := { iabTransportMigrationManagementResponseExample with facts := [{ what := "these are configurations for the transport of the offloaded traffic between the donors of the boundary IAB-node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementResponseSaysWhatIsSo.watch : Watch iabTransportMigrationManagementResponseSaysWhatIsSo where read := sent "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE"

/-- This message is sent for a request that the other node sent, IAB TRANSPORT MIGRATION MANAGEMENT REQUEST, and that nothing has answered yet. -/
abbrev iabTransportMigrationManagementResponseAnswers : Rule (Reply "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE") where
  sources := [⟨"38.423", "9.1.4.3"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST" ∈ x.asked
  respected := ⟨["IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementResponseAnswers.watch : Watch iabTransportMigrationManagementResponseAnswers where read := answers "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE" ["IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"] ["IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE", "IAB TRANSPORT MIGRATION MANAGEMENT REJECT"]

/-! ## 9.1.4.3a IAB TRANSPORT MIGRATION MANAGEMENT REJECT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTransportMigrationManagementRejectPassage : Rule (BetweenRoles "IAB TRANSPORT MIGRATION MANAGEMENT REJECT") where
  sources := [⟨"38.423", "9.1.4.3a"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := x.follows [{ sender := "non-F1-terminating IAB-donor", receiver := "F1-terminating IAB-donor" }] = true
  respected := { sender := ["non-F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  broken := { sender := ["F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRejectPassage.watch : Watch iabTransportMigrationManagementRejectPassage where read := passages "IAB TRANSPORT MIGRATION MANAGEMENT REJECT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTransportMigrationManagementRejectComposition : Rule (MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT REJECT") where
  sources := [⟨"38.423", "9.1.4.3a"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := iabTransportMigrationManagementRejectTable.missing x.ies = [] ∧ iabTransportMigrationManagementRejectTable.outside x.ies = [] ∧ iabTransportMigrationManagementRejectTable.invalid x.ies = [] ∧ iabTransportMigrationManagementRejectTable.misassigned x.criticality = []
  respected := iabTransportMigrationManagementRejectExample
  broken := { iabTransportMigrationManagementRejectExample with ies := iabTransportMigrationManagementRejectExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRejectComposition.watch : Watch iabTransportMigrationManagementRejectComposition where read := sent "IAB TRANSPORT MIGRATION MANAGEMENT REJECT"

/-- What the message says is so for its sender. -/
abbrev iabTransportMigrationManagementRejectSaysWhatIsSo : Rule (MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT REJECT") where
  sources := [⟨"38.423", "9.1.4.3a"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies x := x.said iabTransportMigrationManagementRejectMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTransportMigrationManagementRejectMeanings, s.2 = s.1
  respected := iabTransportMigrationManagementRejectExample
  broken := { iabTransportMigrationManagementRejectExample with facts := [{ what := "the IAB Transport Migration Management has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRejectSaysWhatIsSo.watch : Watch iabTransportMigrationManagementRejectSaysWhatIsSo where read := sent "IAB TRANSPORT MIGRATION MANAGEMENT REJECT"

/-- This message is sent for a request that the other node sent, IAB TRANSPORT MIGRATION MANAGEMENT REQUEST, and that nothing has answered yet. -/
abbrev iabTransportMigrationManagementRejectAnswers : Rule (Reply "IAB TRANSPORT MIGRATION MANAGEMENT REJECT") where
  sources := [⟨"38.423", "9.1.4.3a"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST" ∈ x.asked
  respected := ⟨["IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationManagementRejectAnswers.watch : Watch iabTransportMigrationManagementRejectAnswers where read := answers "IAB TRANSPORT MIGRATION MANAGEMENT REJECT" ["IAB TRANSPORT MIGRATION MANAGEMENT REQUEST"] ["IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE", "IAB TRANSPORT MIGRATION MANAGEMENT REJECT"]

/-! ## 9.1.4.4 IAB TRANSPORT MIGRATION MODIFICATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTransportMigrationModificationRequestPassage : Rule (BetweenRoles "IAB TRANSPORT MIGRATION MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.4.4"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := x.follows [{ sender := "non-F1-terminating IAB-donor", receiver := "F1-terminating IAB-donor" }] = true
  respected := { sender := ["non-F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  broken := { sender := ["F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationModificationRequestPassage.watch : Watch iabTransportMigrationModificationRequestPassage where read := passages "IAB TRANSPORT MIGRATION MODIFICATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTransportMigrationModificationRequestComposition : Rule (MessageSent "IAB TRANSPORT MIGRATION MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.4.4"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := iabTransportMigrationModificationRequestTable.missing x.ies = [] ∧ iabTransportMigrationModificationRequestTable.outside x.ies = [] ∧ iabTransportMigrationModificationRequestTable.invalid x.ies = [] ∧ iabTransportMigrationModificationRequestTable.misassigned x.criticality = []
  respected := iabTransportMigrationModificationRequestExample
  broken := { iabTransportMigrationModificationRequestExample with ies := iabTransportMigrationModificationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationModificationRequestComposition.watch : Watch iabTransportMigrationModificationRequestComposition where read := sent "IAB TRANSPORT MIGRATION MODIFICATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev iabTransportMigrationModificationRequestSaysWhatIsSo : Rule (MessageSent "IAB TRANSPORT MIGRATION MODIFICATION REQUEST") where
  sources := [⟨"38.423", "9.1.4.4"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor"]
  applies x := x.said iabTransportMigrationModificationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTransportMigrationModificationRequestMeanings, s.2 = s.1
  respected := iabTransportMigrationModificationRequestExample
  broken := { iabTransportMigrationModificationRequestExample with facts := [{ what := "the sender modifies or releases the configuration for the migrated traffic of the boundary IAB-node or of a descendant", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationModificationRequestSaysWhatIsSo.watch : Watch iabTransportMigrationModificationRequestSaysWhatIsSo where read := sent "IAB TRANSPORT MIGRATION MODIFICATION REQUEST"

/-! ## 9.1.4.5 IAB TRANSPORT MIGRATION MODIFICATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabTransportMigrationModificationResponsePassage : Rule (BetweenRoles "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.5"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies _ := True
  demands x := x.follows [{ sender := "F1-terminating IAB-donor", receiver := "non-F1-terminating IAB-donor" }] = true
  respected := { sender := ["F1-terminating IAB-donor"], receiver := ["non-F1-terminating IAB-donor"] }
  broken := { sender := ["non-F1-terminating IAB-donor"], receiver := ["non-F1-terminating IAB-donor"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationModificationResponsePassage.watch : Watch iabTransportMigrationModificationResponsePassage where read := passages "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabTransportMigrationModificationResponseComposition : Rule (MessageSent "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.5"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies _ := True
  demands x := iabTransportMigrationModificationResponseTable.missing x.ies = [] ∧ iabTransportMigrationModificationResponseTable.outside x.ies = [] ∧ iabTransportMigrationModificationResponseTable.invalid x.ies = [] ∧ iabTransportMigrationModificationResponseTable.misassigned x.criticality = []
  respected := iabTransportMigrationModificationResponseExample
  broken := { iabTransportMigrationModificationResponseExample with ies := iabTransportMigrationModificationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationModificationResponseComposition.watch : Watch iabTransportMigrationModificationResponseComposition where read := sent "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev iabTransportMigrationModificationResponseSaysWhatIsSo : Rule (MessageSent "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.5"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies x := x.said iabTransportMigrationModificationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTransportMigrationModificationResponseMeanings, s.2 = s.1
  respected := iabTransportMigrationModificationResponseExample
  broken := { iabTransportMigrationModificationResponseExample with facts := [{ what := "the sender acknowledges the update of the configuration that the non-F1-terminating IAB-donor asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationModificationResponseSaysWhatIsSo.watch : Watch iabTransportMigrationModificationResponseSaysWhatIsSo where read := sent "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE"

/-- This message is sent for a request that the other node sent, IAB TRANSPORT MIGRATION MODIFICATION REQUEST, and that nothing has answered yet. -/
abbrev iabTransportMigrationModificationResponseAnswers : Rule (Reply "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.5"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor"]
  applies _ := True
  demands x := "IAB TRANSPORT MIGRATION MODIFICATION REQUEST" ∈ x.asked
  respected := ⟨["IAB TRANSPORT MIGRATION MODIFICATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTransportMigrationModificationResponseAnswers.watch : Watch iabTransportMigrationModificationResponseAnswers where read := answers "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE" ["IAB TRANSPORT MIGRATION MODIFICATION REQUEST"] ["IAB TRANSPORT MIGRATION MODIFICATION RESPONSE"]

/-! ## 9.1.4.6 IAB RESOURCE COORDINATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabResourceCoordinationRequestPassage : Rule (BetweenRoles "IAB RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.4.6"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor", "non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := x.follows [{ sender := "F1-terminating IAB-donor", receiver := "non-F1-terminating IAB-donor" }, { sender := "non-F1-terminating IAB-donor", receiver := "F1-terminating IAB-donor" }] = true
  respected := { sender := ["F1-terminating IAB-donor"], receiver := ["non-F1-terminating IAB-donor"] }
  broken := { sender := ["non-F1-terminating IAB-donor"], receiver := ["non-F1-terminating IAB-donor"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabResourceCoordinationRequestPassage.watch : Watch iabResourceCoordinationRequestPassage where read := passages "IAB RESOURCE COORDINATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabResourceCoordinationRequestComposition : Rule (MessageSent "IAB RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.4.6"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor", "non-F1-terminating IAB-donor"]
  applies _ := True
  demands x := iabResourceCoordinationRequestTable.missing x.ies = [] ∧ iabResourceCoordinationRequestTable.outside x.ies = [] ∧ iabResourceCoordinationRequestTable.invalid x.ies = [] ∧ iabResourceCoordinationRequestTable.misassigned x.criticality = []
  respected := iabResourceCoordinationRequestExample
  broken := { iabResourceCoordinationRequestExample with ies := iabResourceCoordinationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabResourceCoordinationRequestComposition.watch : Watch iabResourceCoordinationRequestComposition where read := sent "IAB RESOURCE COORDINATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev iabResourceCoordinationRequestSaysWhatIsSo : Rule (MessageSent "IAB RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.4.6"⟩]
  strength := .must
  actors := ["F1-terminating IAB-donor", "non-F1-terminating IAB-donor"]
  applies x := x.said iabResourceCoordinationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said iabResourceCoordinationRequestMeanings, s.2 = s.1
  respected := iabResourceCoordinationRequestExample
  broken := { iabResourceCoordinationRequestExample with facts := [{ what := "the semi-static resources of a boundary IAB-node, with a single or a dual connection, are to be coordinated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabResourceCoordinationRequestSaysWhatIsSo.watch : Watch iabResourceCoordinationRequestSaysWhatIsSo where read := sent "IAB RESOURCE COORDINATION REQUEST"

/-! ## 9.1.4.7 IAB RESOURCE COORDINATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev iabResourceCoordinationResponsePassage : Rule (BetweenRoles "IAB RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.7"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor", "F1-terminating IAB-donor"]
  applies _ := True
  demands x := x.follows [{ sender := "non-F1-terminating IAB-donor", receiver := "F1-terminating IAB-donor" }, { sender := "F1-terminating IAB-donor", receiver := "non-F1-terminating IAB-donor" }] = true
  respected := { sender := ["non-F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  broken := { sender := ["F1-terminating IAB-donor"], receiver := ["F1-terminating IAB-donor"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabResourceCoordinationResponsePassage.watch : Watch iabResourceCoordinationResponsePassage where read := passages "IAB RESOURCE COORDINATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev iabResourceCoordinationResponseComposition : Rule (MessageSent "IAB RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.7"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor", "F1-terminating IAB-donor"]
  applies _ := True
  demands x := iabResourceCoordinationResponseTable.missing x.ies = [] ∧ iabResourceCoordinationResponseTable.outside x.ies = [] ∧ iabResourceCoordinationResponseTable.invalid x.ies = [] ∧ iabResourceCoordinationResponseTable.misassigned x.criticality = []
  respected := iabResourceCoordinationResponseExample
  broken := { iabResourceCoordinationResponseExample with ies := iabResourceCoordinationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabResourceCoordinationResponseComposition.watch : Watch iabResourceCoordinationResponseComposition where read := sent "IAB RESOURCE COORDINATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev iabResourceCoordinationResponseSaysWhatIsSo : Rule (MessageSent "IAB RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.7"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor", "F1-terminating IAB-donor"]
  applies x := x.said iabResourceCoordinationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said iabResourceCoordinationResponseMeanings, s.2 = s.1
  respected := iabResourceCoordinationResponseExample
  broken := { iabResourceCoordinationResponseExample with facts := [{ what := "this is the response to a request to coordinate the resources of a boundary IAB-node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabResourceCoordinationResponseSaysWhatIsSo.watch : Watch iabResourceCoordinationResponseSaysWhatIsSo where read := sent "IAB RESOURCE COORDINATION RESPONSE"

/-- This message is sent for a request that the other node sent, IAB RESOURCE COORDINATION REQUEST, and that nothing has answered yet. -/
abbrev iabResourceCoordinationResponseAnswers : Rule (Reply "IAB RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.4.7"⟩]
  strength := .must
  actors := ["non-F1-terminating IAB-donor", "F1-terminating IAB-donor"]
  applies _ := True
  demands x := "IAB RESOURCE COORDINATION REQUEST" ∈ x.asked
  respected := ⟨["IAB RESOURCE COORDINATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabResourceCoordinationResponseAnswers.watch : Watch iabResourceCoordinationResponseAnswers where read := answers "IAB RESOURCE COORDINATION RESPONSE" ["IAB RESOURCE COORDINATION REQUEST"] ["IAB RESOURCE COORDINATION RESPONSE"]

end FiveG.Xnap
