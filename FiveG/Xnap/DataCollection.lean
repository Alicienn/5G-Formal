import FiveG.Xnap.DataCollectionTables

/-! XnAP, data collection, OD-SIB1, CLI and SCG failures: the rules of 38.423 9.1.3.26 to 9.1.3.35. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.3.26 DATA COLLECTION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev dataCollectionRequestPassage : Rule (BetweenRoles "DATA COLLECTION REQUEST") where
  sources := [⟨"38.423", "9.1.3.26"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionRequestPassage.watch : Watch dataCollectionRequestPassage where read := passages "DATA COLLECTION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev dataCollectionRequestComposition : Rule (MessageSent "DATA COLLECTION REQUEST") where
  sources := [⟨"38.423", "9.1.3.26"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := dataCollectionRequestTable.missing x.ies = [] ∧ dataCollectionRequestTable.outside x.ies = [] ∧ dataCollectionRequestTable.invalid x.ies = [] ∧ dataCollectionRequestTable.misassigned x.criticality = []
  respected := dataCollectionRequestExample
  broken := { dataCollectionRequestExample with ies := dataCollectionRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionRequestComposition.watch : Watch dataCollectionRequestComposition where read := sent "DATA COLLECTION REQUEST"

/-- An IE with a condition is there when the condition holds and is not there when it does not hold. -/
abbrev dataCollectionRequestIesInTheirCase : Rule (MessageSent "DATA COLLECTION REQUEST") where
  sources := [⟨"38.423", "9.1.3.26"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.cases dataCollectionRequestConditions ≠ []
  demands x := x.withheld dataCollectionRequestConditions = [] ∧ x.uncalled dataCollectionRequestConditions = []
  respected := dataCollectionRequestExample
  broken := { dataCollectionRequestExample with ies := [num "NG-RAN node1 Measurement ID" 1, word "Registration Request for Data Collection" "stop"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionRequestIesInTheirCase.watch : Watch dataCollectionRequestIesInTheirCase where read := sent "DATA COLLECTION REQUEST"

/-- What the message says is so for its sender. -/
abbrev dataCollectionRequestSaysWhatIsSo : Rule (MessageSent "DATA COLLECTION REQUEST") where
  sources := [⟨"38.423", "9.1.3.26"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said dataCollectionRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said dataCollectionRequestMeanings, s.2 = s.1
  respected := dataCollectionRequestExample
  broken := { dataCollectionRequestExample with facts := [{ what := "the reporting of the information of this message is to start, with the parameters that it gives", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionRequestSaysWhatIsSo.watch : Watch dataCollectionRequestSaysWhatIsSo where read := sent "DATA COLLECTION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev dataCollectionRequestUse : Rule (Handled "DATA COLLECTION REQUEST") where
  sources := [⟨"38.423", "9.1.3.26"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.due dataCollectionRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due dataCollectionRequestDuties, x.deed.yes = yes
  respected := ⟨[num "NG-RAN node1 Measurement ID" 1, word "Registration Request for Data Collection" "start", word "Report Characteristics for Data Collection" "10000000000000000000000000000000"], { what := "takes account of a bit after the sixteenth one", yes := false, ie := ["Report Characteristics for Data Collection"] }⟩
  broken := ⟨[num "NG-RAN node1 Measurement ID" 1, word "Registration Request for Data Collection" "start", word "Report Characteristics for Data Collection" "10000000000000000000000000000000"], { what := "takes account of a bit after the sixteenth one", ie := ["Report Characteristics for Data Collection"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionRequestUse.watch : Watch dataCollectionRequestUse where read := handled "DATA COLLECTION REQUEST"

/-! ## 9.1.3.27 DATA COLLECTION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev dataCollectionResponsePassage : Rule (BetweenRoles "DATA COLLECTION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.27"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionResponsePassage.watch : Watch dataCollectionResponsePassage where read := passages "DATA COLLECTION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev dataCollectionResponseComposition : Rule (MessageSent "DATA COLLECTION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.27"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := dataCollectionResponseTable.missing x.ies = [] ∧ dataCollectionResponseTable.outside x.ies = [] ∧ dataCollectionResponseTable.invalid x.ies = [] ∧ dataCollectionResponseTable.misassigned x.criticality = []
  respected := dataCollectionResponseExample
  broken := { dataCollectionResponseExample with ies := dataCollectionResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionResponseComposition.watch : Watch dataCollectionResponseComposition where read := sent "DATA COLLECTION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev dataCollectionResponseSaysWhatIsSo : Rule (MessageSent "DATA COLLECTION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.27"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said dataCollectionResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said dataCollectionResponseMeanings, s.2 = s.1
  respected := dataCollectionResponseExample
  broken := { dataCollectionResponseExample with facts := [{ what := "the reporting has started with success for all the measurement objects that it includes, or for a part of them", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionResponseSaysWhatIsSo.watch : Watch dataCollectionResponseSaysWhatIsSo where read := sent "DATA COLLECTION RESPONSE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev dataCollectionResponseUse : Rule (Handled "DATA COLLECTION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.27"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.due dataCollectionResponseDuties ≠ []
  demands x := ∀ yes ∈ x.due dataCollectionResponseDuties, x.deed.yes = yes
  respected := ⟨[num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, list "Node Measurement Initiation Result List" [[word "Node Measurement Failed Report Characteristics" "10000000000000000000000000000000", num "Cause" 7]]], { what := "takes account of a bit after the twelfth one", yes := false, ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], place := [1] }⟩
  broken := ⟨[num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, list "Node Measurement Initiation Result List" [[word "Node Measurement Failed Report Characteristics" "10000000000000000000000000000000", num "Cause" 7]]], { what := "takes account of a bit after the twelfth one", ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionResponseUse.watch : Watch dataCollectionResponseUse where read := handled "DATA COLLECTION RESPONSE"

/-- This message is sent for a request that the other node sent, DATA COLLECTION REQUEST, and that nothing has answered yet. -/
abbrev dataCollectionResponseAnswers : Rule (Reply "DATA COLLECTION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.27"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "DATA COLLECTION REQUEST" ∈ x.asked
  respected := ⟨["DATA COLLECTION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionResponseAnswers.watch : Watch dataCollectionResponseAnswers where read := answers "DATA COLLECTION RESPONSE" ["DATA COLLECTION REQUEST"] ["DATA COLLECTION RESPONSE", "DATA COLLECTION FAILURE"]

/-! ## 9.1.3.28 DATA COLLECTION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev dataCollectionFailurePassage : Rule (BetweenRoles "DATA COLLECTION FAILURE") where
  sources := [⟨"38.423", "9.1.3.28"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionFailurePassage.watch : Watch dataCollectionFailurePassage where read := passages "DATA COLLECTION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev dataCollectionFailureComposition : Rule (MessageSent "DATA COLLECTION FAILURE") where
  sources := [⟨"38.423", "9.1.3.28"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := dataCollectionFailureTable.missing x.ies = [] ∧ dataCollectionFailureTable.outside x.ies = [] ∧ dataCollectionFailureTable.invalid x.ies = [] ∧ dataCollectionFailureTable.misassigned x.criticality = []
  respected := dataCollectionFailureExample
  broken := { dataCollectionFailureExample with ies := dataCollectionFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionFailureComposition.watch : Watch dataCollectionFailureComposition where read := sent "DATA COLLECTION FAILURE"

/-- What the message says is so for its sender. -/
abbrev dataCollectionFailureSaysWhatIsSo : Rule (MessageSent "DATA COLLECTION FAILURE") where
  sources := [⟨"38.423", "9.1.3.28"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said dataCollectionFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said dataCollectionFailureMeanings, s.2 = s.1
  respected := dataCollectionFailureExample
  broken := { dataCollectionFailureExample with facts := [{ what := "the reporting cannot start for any object that was asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionFailureSaysWhatIsSo.watch : Watch dataCollectionFailureSaysWhatIsSo where read := sent "DATA COLLECTION FAILURE"

/-- This message is sent for a request that the other node sent, DATA COLLECTION REQUEST, and that nothing has answered yet. -/
abbrev dataCollectionFailureAnswers : Rule (Reply "DATA COLLECTION FAILURE") where
  sources := [⟨"38.423", "9.1.3.28"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "DATA COLLECTION REQUEST" ∈ x.asked
  respected := ⟨["DATA COLLECTION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionFailureAnswers.watch : Watch dataCollectionFailureAnswers where read := answers "DATA COLLECTION FAILURE" ["DATA COLLECTION REQUEST"] ["DATA COLLECTION RESPONSE", "DATA COLLECTION FAILURE"]

/-! ## 9.1.3.29 DATA COLLECTION UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev dataCollectionUpdatePassage : Rule (BetweenRoles "DATA COLLECTION UPDATE") where
  sources := [⟨"38.423", "9.1.3.29"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionUpdatePassage.watch : Watch dataCollectionUpdatePassage where read := passages "DATA COLLECTION UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev dataCollectionUpdateComposition : Rule (MessageSent "DATA COLLECTION UPDATE") where
  sources := [⟨"38.423", "9.1.3.29"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := dataCollectionUpdateTable.missing x.ies = [] ∧ dataCollectionUpdateTable.outside x.ies = [] ∧ dataCollectionUpdateTable.invalid x.ies = [] ∧ dataCollectionUpdateTable.misassigned x.criticality = []
  respected := dataCollectionUpdateExample
  broken := { dataCollectionUpdateExample with ies := dataCollectionUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionUpdateComposition.watch : Watch dataCollectionUpdateComposition where read := sent "DATA COLLECTION UPDATE"

/-- These parts are not in the message: the clause excludes them. -/
abbrev dataCollectionUpdateIesInTheirCase : Rule (MessageSent "DATA COLLECTION UPDATE") where
  sources := [⟨"38.423", "9.1.3.29"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.cases dataCollectionUpdateConditions ≠ []
  demands x := x.withheld dataCollectionUpdateConditions = [] ∧ x.uncalled dataCollectionUpdateConditions = []
  respected := dataCollectionUpdateExample
  broken := { dataCollectionUpdateExample with ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, list "Cell Measurement Result for Data Collection List" [[num "Cell ID" 7, group "Predicted Radio Resource Status" [num "ng-eNB" 7]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionUpdateIesInTheirCase.watch : Watch dataCollectionUpdateIesInTheirCase where read := sent "DATA COLLECTION UPDATE"

/-- What the message says is so for its sender. -/
abbrev dataCollectionUpdateSaysWhatIsSo : Rule (MessageSent "DATA COLLECTION UPDATE") where
  sources := [⟨"38.423", "9.1.3.29"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said dataCollectionUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said dataCollectionUpdateMeanings, s.2 = s.1
  respected := dataCollectionUpdateExample
  broken := { dataCollectionUpdateExample with facts := [{ what := "this is the information that was asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataCollectionUpdateSaysWhatIsSo.watch : Watch dataCollectionUpdateSaysWhatIsSo where read := sent "DATA COLLECTION UPDATE"

/-! ## 9.1.3.30 OD-SIB1 CONFIGURATION PROVISION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev odSib1ConfigurationProvisionRequestPassage : Rule (BetweenRoles "OD-SIB1 CONFIGURATION PROVISION REQUEST") where
  sources := [⟨"38.423", "9.1.3.30"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionRequestPassage.watch : Watch odSib1ConfigurationProvisionRequestPassage where read := passages "OD-SIB1 CONFIGURATION PROVISION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev odSib1ConfigurationProvisionRequestComposition : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION REQUEST") where
  sources := [⟨"38.423", "9.1.3.30"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := odSib1ConfigurationProvisionRequestTable.missing x.ies = [] ∧ odSib1ConfigurationProvisionRequestTable.outside x.ies = [] ∧ odSib1ConfigurationProvisionRequestTable.invalid x.ies = [] ∧ odSib1ConfigurationProvisionRequestTable.misassigned x.criticality = []
  respected := odSib1ConfigurationProvisionRequestExample
  broken := { odSib1ConfigurationProvisionRequestExample with ies := odSib1ConfigurationProvisionRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionRequestComposition.watch : Watch odSib1ConfigurationProvisionRequestComposition where read := sent "OD-SIB1 CONFIGURATION PROVISION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev odSib1ConfigurationProvisionRequestContentAsSaid : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION REQUEST") where
  sources := [⟨"38.423", "9.1.3.30"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.filled odSib1ConfigurationProvisionRequestContents ≠ []
  demands x := x.misfilled odSib1ConfigurationProvisionRequestContents = []
  respected := odSib1ConfigurationProvisionRequestExample
  broken := { odSib1ConfigurationProvisionRequestExample with ies := [group "Start" [group "OD-SIB1 Configuration" [group "something else" []], num "NES Cell ID" 7]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionRequestContentAsSaid.watch : Watch odSib1ConfigurationProvisionRequestContentAsSaid where read := sent "OD-SIB1 CONFIGURATION PROVISION REQUEST"

/-- What the message says is so for its sender. -/
abbrev odSib1ConfigurationProvisionRequestSaysWhatIsSo : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION REQUEST") where
  sources := [⟨"38.423", "9.1.3.30"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said odSib1ConfigurationProvisionRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said odSib1ConfigurationProvisionRequestMeanings, s.2 = s.1
  respected := odSib1ConfigurationProvisionRequestExample
  broken := { odSib1ConfigurationProvisionRequestExample with facts := [{ what := "the sender asks to start or to stop the provision of an OD-SIB1 configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionRequestSaysWhatIsSo.watch : Watch odSib1ConfigurationProvisionRequestSaysWhatIsSo where read := sent "OD-SIB1 CONFIGURATION PROVISION REQUEST"

/-! ## 9.1.3.31 OD-SIB1 CONFIGURATION PROVISION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev odSib1ConfigurationProvisionResponsePassage : Rule (BetweenRoles "OD-SIB1 CONFIGURATION PROVISION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.31"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionResponsePassage.watch : Watch odSib1ConfigurationProvisionResponsePassage where read := passages "OD-SIB1 CONFIGURATION PROVISION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev odSib1ConfigurationProvisionResponseComposition : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.31"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := odSib1ConfigurationProvisionResponseTable.missing x.ies = [] ∧ odSib1ConfigurationProvisionResponseTable.outside x.ies = [] ∧ odSib1ConfigurationProvisionResponseTable.invalid x.ies = [] ∧ odSib1ConfigurationProvisionResponseTable.misassigned x.criticality = []
  respected := odSib1ConfigurationProvisionResponseExample
  broken := { odSib1ConfigurationProvisionResponseExample with ies := odSib1ConfigurationProvisionResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionResponseComposition.watch : Watch odSib1ConfigurationProvisionResponseComposition where read := sent "OD-SIB1 CONFIGURATION PROVISION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev odSib1ConfigurationProvisionResponseSaysWhatIsSo : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.31"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said odSib1ConfigurationProvisionResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said odSib1ConfigurationProvisionResponseMeanings, s.2 = s.1
  respected := odSib1ConfigurationProvisionResponseExample
  broken := { odSib1ConfigurationProvisionResponseExample with facts := [{ what := "NG-RAN node2 will provide the OD-SIB1 configuration as NG-RAN node1 asked", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionResponseSaysWhatIsSo.watch : Watch odSib1ConfigurationProvisionResponseSaysWhatIsSo where read := sent "OD-SIB1 CONFIGURATION PROVISION RESPONSE"

/-- This message is sent for a request that the other node sent, OD-SIB1 CONFIGURATION PROVISION REQUEST, and that nothing has answered yet. -/
abbrev odSib1ConfigurationProvisionResponseAnswers : Rule (Reply "OD-SIB1 CONFIGURATION PROVISION RESPONSE") where
  sources := [⟨"38.423", "9.1.3.31"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "OD-SIB1 CONFIGURATION PROVISION REQUEST" ∈ x.asked
  respected := ⟨["OD-SIB1 CONFIGURATION PROVISION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionResponseAnswers.watch : Watch odSib1ConfigurationProvisionResponseAnswers where read := answers "OD-SIB1 CONFIGURATION PROVISION RESPONSE" ["OD-SIB1 CONFIGURATION PROVISION REQUEST"] ["OD-SIB1 CONFIGURATION PROVISION RESPONSE", "OD-SIB1 CONFIGURATION PROVISION FAILURE"]

/-! ## 9.1.3.32 OD-SIB1 CONFIGURATION PROVISION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev odSib1ConfigurationProvisionFailurePassage : Rule (BetweenRoles "OD-SIB1 CONFIGURATION PROVISION FAILURE") where
  sources := [⟨"38.423", "9.1.3.32"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionFailurePassage.watch : Watch odSib1ConfigurationProvisionFailurePassage where read := passages "OD-SIB1 CONFIGURATION PROVISION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev odSib1ConfigurationProvisionFailureComposition : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION FAILURE") where
  sources := [⟨"38.423", "9.1.3.32"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := odSib1ConfigurationProvisionFailureTable.missing x.ies = [] ∧ odSib1ConfigurationProvisionFailureTable.outside x.ies = [] ∧ odSib1ConfigurationProvisionFailureTable.invalid x.ies = [] ∧ odSib1ConfigurationProvisionFailureTable.misassigned x.criticality = []
  respected := odSib1ConfigurationProvisionFailureExample
  broken := { odSib1ConfigurationProvisionFailureExample with ies := odSib1ConfigurationProvisionFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionFailureComposition.watch : Watch odSib1ConfigurationProvisionFailureComposition where read := sent "OD-SIB1 CONFIGURATION PROVISION FAILURE"

/-- What the message says is so for its sender. -/
abbrev odSib1ConfigurationProvisionFailureSaysWhatIsSo : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION FAILURE") where
  sources := [⟨"38.423", "9.1.3.32"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said odSib1ConfigurationProvisionFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said odSib1ConfigurationProvisionFailureMeanings, s.2 = s.1
  respected := odSib1ConfigurationProvisionFailureExample
  broken := { odSib1ConfigurationProvisionFailureExample with facts := [{ what := "NG-RAN node2 cannot provide the OD-SIB1 configuration as NG-RAN node1 asked", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionFailureSaysWhatIsSo.watch : Watch odSib1ConfigurationProvisionFailureSaysWhatIsSo where read := sent "OD-SIB1 CONFIGURATION PROVISION FAILURE"

/-- This message is sent for a request that the other node sent, OD-SIB1 CONFIGURATION PROVISION REQUEST, and that nothing has answered yet. -/
abbrev odSib1ConfigurationProvisionFailureAnswers : Rule (Reply "OD-SIB1 CONFIGURATION PROVISION FAILURE") where
  sources := [⟨"38.423", "9.1.3.32"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "OD-SIB1 CONFIGURATION PROVISION REQUEST" ∈ x.asked
  respected := ⟨["OD-SIB1 CONFIGURATION PROVISION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionFailureAnswers.watch : Watch odSib1ConfigurationProvisionFailureAnswers where read := answers "OD-SIB1 CONFIGURATION PROVISION FAILURE" ["OD-SIB1 CONFIGURATION PROVISION REQUEST"] ["OD-SIB1 CONFIGURATION PROVISION RESPONSE", "OD-SIB1 CONFIGURATION PROVISION FAILURE"]

/-! ## 9.1.3.33 OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev odSib1ConfigurationProvisionStatusUpdatePassage : Rule (BetweenRoles "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE") where
  sources := [⟨"38.423", "9.1.3.33"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionStatusUpdatePassage.watch : Watch odSib1ConfigurationProvisionStatusUpdatePassage where read := passages "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev odSib1ConfigurationProvisionStatusUpdateComposition : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE") where
  sources := [⟨"38.423", "9.1.3.33"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := odSib1ConfigurationProvisionStatusUpdateTable.missing x.ies = [] ∧ odSib1ConfigurationProvisionStatusUpdateTable.outside x.ies = [] ∧ odSib1ConfigurationProvisionStatusUpdateTable.invalid x.ies = [] ∧ odSib1ConfigurationProvisionStatusUpdateTable.misassigned x.criticality = []
  respected := odSib1ConfigurationProvisionStatusUpdateExample
  broken := { odSib1ConfigurationProvisionStatusUpdateExample with ies := odSib1ConfigurationProvisionStatusUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionStatusUpdateComposition.watch : Watch odSib1ConfigurationProvisionStatusUpdateComposition where read := sent "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE"

/-- What the message says is so for its sender. -/
abbrev odSib1ConfigurationProvisionStatusUpdateSaysWhatIsSo : Rule (MessageSent "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE") where
  sources := [⟨"38.423", "9.1.3.33"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said odSib1ConfigurationProvisionStatusUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said odSib1ConfigurationProvisionStatusUpdateMeanings, s.2 = s.1
  respected := odSib1ConfigurationProvisionStatusUpdateExample
  broken := { odSib1ConfigurationProvisionStatusUpdateExample with facts := [{ what := "the provision of an OD-SIB1 configuration, admitted before, is being stopped", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1ConfigurationProvisionStatusUpdateSaysWhatIsSo.watch : Watch odSib1ConfigurationProvisionStatusUpdateSaysWhatIsSo where read := sent "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE"

/-! ## 9.1.3.34 CLI INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cliIndicationPassage : Rule (BetweenRoles "CLI INDICATION") where
  sources := [⟨"38.423", "9.1.3.34"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationPassage.watch : Watch cliIndicationPassage where read := passages "CLI INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cliIndicationComposition : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.423", "9.1.3.34"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := cliIndicationTable.missing x.ies = [] ∧ cliIndicationTable.outside x.ies = [] ∧ cliIndicationTable.invalid x.ies = [] ∧ cliIndicationTable.misassigned x.criticality = []
  respected := cliIndicationExample
  broken := { cliIndicationExample with ies := [list "CLI Measurement Result List" [[num "Cell ID" 7]], list "CLI Measurement Result List" [[num "Cell ID" 7]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationComposition.watch : Watch cliIndicationComposition where read := sent "CLI INDICATION"

/-- What the message says is so for its sender. -/
abbrev cliIndicationSaysWhatIsSo : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.423", "9.1.3.34"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said cliIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said cliIndicationMeanings, s.2 = s.1
  respected := cliIndicationExample
  broken := { cliIndicationExample with facts := [{ what := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationSaysWhatIsSo.watch : Watch cliIndicationSaysWhatIsSo where read := sent "CLI INDICATION"

/-! ## 9.1.3.35 SCG FAILURE INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev scgFailureIndicationPassage : Rule (BetweenRoles "SCG FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.35"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureIndicationPassage.watch : Watch scgFailureIndicationPassage where read := passages "SCG FAILURE INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev scgFailureIndicationComposition : Rule (MessageSent "SCG FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.35"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := scgFailureIndicationTable.missing x.ies = [] ∧ scgFailureIndicationTable.outside x.ies = [] ∧ scgFailureIndicationTable.invalid x.ies = [] ∧ scgFailureIndicationTable.misassigned x.criticality = []
  respected := scgFailureIndicationExample
  broken := { scgFailureIndicationExample with ies := scgFailureIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureIndicationComposition.watch : Watch scgFailureIndicationComposition where read := sent "SCG FAILURE INDICATION"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev scgFailureIndicationContentAsSaid : Rule (MessageSent "SCG FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.35"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.filled scgFailureIndicationContents ≠ []
  demands x := x.misfilled scgFailureIndicationContents = []
  respected := scgFailureIndicationExample
  broken := { scgFailureIndicationExample with ies := [num "Target NG-RAN node UE XnAP ID" 7, group "SCG Failure Report Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureIndicationContentAsSaid.watch : Watch scgFailureIndicationContentAsSaid where read := sent "SCG FAILURE INDICATION"

/-- What the message says is so for its sender. -/
abbrev scgFailureIndicationSaysWhatIsSo : Rule (MessageSent "SCG FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.35"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said scgFailureIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said scgFailureIndicationMeanings, s.2 = s.1
  respected := scgFailureIndicationExample
  broken := { scgFailureIndicationExample with facts := [{ what := "an SCG failure occurred while a CHO with a candidate SCG was configured", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureIndicationSaysWhatIsSo.watch : Watch scgFailureIndicationSaysWhatIsSo where read := sent "SCG FAILURE INDICATION"

end FiveG.Xnap
