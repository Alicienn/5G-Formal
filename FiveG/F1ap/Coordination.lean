import FiveG.F1ap.CoordinationTables

/-! F1AP, coordination, status, removal and TA information: the rules of 38.473 9.2.1.13 to 9.2.1.26. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.1.13 GNB-DU RESOURCE COORDINATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuResourceCoordinationRequestPassage : Rule (MessageSent "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.1.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbDuResourceCoordinationRequestExample
  broken := { gnbDuResourceCoordinationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestPassage.watch : Watch gnbDuResourceCoordinationRequestPassage where read := sent "GNB-DU RESOURCE COORDINATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuResourceCoordinationRequestComposition : Rule (MessageSent "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.1.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := gnbDuResourceCoordinationRequestTable.missing x.ies = [] ∧ gnbDuResourceCoordinationRequestTable.outside x.ies = [] ∧ gnbDuResourceCoordinationRequestTable.invalid x.ies = [] ∧ gnbDuResourceCoordinationRequestTable.misassigned x.criticality = []
  respected := gnbDuResourceCoordinationRequestExample
  broken := { gnbDuResourceCoordinationRequestExample with ies := gnbDuResourceCoordinationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestComposition.watch : Watch gnbDuResourceCoordinationRequestComposition where read := sent "GNB-DU RESOURCE COORDINATION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev gnbDuResourceCoordinationRequestContentAsSaid : Rule (MessageSent "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.1.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gnbDuResourceCoordinationRequestContents, c.cases x ≠ []
  demands x := x.misfilled gnbDuResourceCoordinationRequestContents = []
  respected := gnbDuResourceCoordinationRequestExample
  broken := { gnbDuResourceCoordinationRequestExample with ies := [num "Transaction ID" 7, word "Request type" "offer", group "E-UTRA - NR Cell Resource Coordination Request Container" [group "something else" []]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestContentAsSaid.watch : Watch gnbDuResourceCoordinationRequestContentAsSaid where read := sent "GNB-DU RESOURCE COORDINATION REQUEST"

/-! ## 9.2.1.14 GNB-DU RESOURCE COORDINATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuResourceCoordinationResponsePassage : Rule (MessageSent "GNB-DU RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.1.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbDuResourceCoordinationResponseExample
  broken := { gnbDuResourceCoordinationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationResponsePassage.watch : Watch gnbDuResourceCoordinationResponsePassage where read := sent "GNB-DU RESOURCE COORDINATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuResourceCoordinationResponseComposition : Rule (MessageSent "GNB-DU RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.1.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := gnbDuResourceCoordinationResponseTable.missing x.ies = [] ∧ gnbDuResourceCoordinationResponseTable.outside x.ies = [] ∧ gnbDuResourceCoordinationResponseTable.invalid x.ies = [] ∧ gnbDuResourceCoordinationResponseTable.misassigned x.criticality = []
  respected := gnbDuResourceCoordinationResponseExample
  broken := { gnbDuResourceCoordinationResponseExample with ies := gnbDuResourceCoordinationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationResponseComposition.watch : Watch gnbDuResourceCoordinationResponseComposition where read := sent "GNB-DU RESOURCE COORDINATION RESPONSE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev gnbDuResourceCoordinationResponseContentAsSaid : Rule (MessageSent "GNB-DU RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.1.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ gnbDuResourceCoordinationResponseContents, c.cases x ≠ []
  demands x := x.misfilled gnbDuResourceCoordinationResponseContents = []
  respected := gnbDuResourceCoordinationResponseExample
  broken := { gnbDuResourceCoordinationResponseExample with ies := [num "Transaction ID" 7, group "E-UTRA - NR Cell Resource Coordination Response Container" [group "something else" []]], facts := [{ what := "this is the EN-DC case" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationResponseContentAsSaid.watch : Watch gnbDuResourceCoordinationResponseContentAsSaid where read := sent "GNB-DU RESOURCE COORDINATION RESPONSE"

/-- This message is sent for a GNB-DU RESOURCE COORDINATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev gnbDuResourceCoordinationResponseAnswers : Rule (Reply "GNB-DU RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.1.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "GNB-DU RESOURCE COORDINATION REQUEST" ∈ x.asked
  respected := ⟨["GNB-DU RESOURCE COORDINATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationResponseAnswers.watch : Watch gnbDuResourceCoordinationResponseAnswers where read := answers "GNB-DU RESOURCE COORDINATION RESPONSE" ["GNB-DU RESOURCE COORDINATION REQUEST"] ["GNB-DU RESOURCE COORDINATION RESPONSE"]

/-! ## 9.2.1.15 GNB-DU STATUS INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev gnbDuStatusIndicationPassage : Rule (MessageSent "GNB-DU STATUS INDICATION") where
  sources := [⟨"38.473", "9.2.1.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbDuStatusIndicationExample
  broken := { gnbDuStatusIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuStatusIndicationPassage.watch : Watch gnbDuStatusIndicationPassage where read := sent "GNB-DU STATUS INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev gnbDuStatusIndicationComposition : Rule (MessageSent "GNB-DU STATUS INDICATION") where
  sources := [⟨"38.473", "9.2.1.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := gnbDuStatusIndicationTable.missing x.ies = [] ∧ gnbDuStatusIndicationTable.outside x.ies = [] ∧ gnbDuStatusIndicationTable.invalid x.ies = [] ∧ gnbDuStatusIndicationTable.misassigned x.criticality = []
  respected := gnbDuStatusIndicationExample
  broken := { gnbDuStatusIndicationExample with ies := gnbDuStatusIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuStatusIndicationComposition.watch : Watch gnbDuStatusIndicationComposition where read := sent "GNB-DU STATUS INDICATION"

/-- What the message says is so for its sender. -/
abbrev gnbDuStatusIndicationSaysWhatIsSo : Rule (MessageSent "GNB-DU STATUS INDICATION") where
  sources := [⟨"38.473", "9.2.1.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbDuStatusIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuStatusIndicationMeanings, s.2 = s.1
  respected := gnbDuStatusIndicationExample
  broken := { gnbDuStatusIndicationExample with facts := [{ what := "this is the overload status of the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuStatusIndicationSaysWhatIsSo.watch : Watch gnbDuStatusIndicationSaysWhatIsSo where read := sent "GNB-DU STATUS INDICATION"

/-! ## 9.2.1.16 F1 REMOVAL REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev f1RemovalRequestPassage : Rule (MessageSent "F1 REMOVAL REQUEST") where
  sources := [⟨"38.473", "9.2.1.16"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU" ∨ x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := f1RemovalRequestExample
  broken := { f1RemovalRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalRequestPassage.watch : Watch f1RemovalRequestPassage where read := sent "F1 REMOVAL REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev f1RemovalRequestComposition : Rule (MessageSent "F1 REMOVAL REQUEST") where
  sources := [⟨"38.473", "9.2.1.16"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := f1RemovalRequestTable.missing x.ies = [] ∧ f1RemovalRequestTable.outside x.ies = [] ∧ f1RemovalRequestTable.invalid x.ies = [] ∧ f1RemovalRequestTable.misassigned x.criticality = []
  respected := f1RemovalRequestExample
  broken := { f1RemovalRequestExample with ies := f1RemovalRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalRequestComposition.watch : Watch f1RemovalRequestComposition where read := sent "F1 REMOVAL REQUEST"

/-! ## 9.2.1.17 F1 REMOVAL RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev f1RemovalResponsePassage : Rule (MessageSent "F1 REMOVAL RESPONSE") where
  sources := [⟨"38.473", "9.2.1.17"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU" ∨ x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := f1RemovalResponseExample
  broken := { f1RemovalResponseExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalResponsePassage.watch : Watch f1RemovalResponsePassage where read := sent "F1 REMOVAL RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev f1RemovalResponseComposition : Rule (MessageSent "F1 REMOVAL RESPONSE") where
  sources := [⟨"38.473", "9.2.1.17"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := f1RemovalResponseTable.missing x.ies = [] ∧ f1RemovalResponseTable.outside x.ies = [] ∧ f1RemovalResponseTable.invalid x.ies = [] ∧ f1RemovalResponseTable.misassigned x.criticality = []
  respected := f1RemovalResponseExample
  broken := { f1RemovalResponseExample with ies := f1RemovalResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalResponseComposition.watch : Watch f1RemovalResponseComposition where read := sent "F1 REMOVAL RESPONSE"

/-- What the message says is so for its sender. -/
abbrev f1RemovalResponseSaysWhatIsSo : Rule (MessageSent "F1 REMOVAL RESPONSE") where
  sources := [⟨"38.473", "9.2.1.17"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said f1RemovalResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said f1RemovalResponseMeanings, s.2 = s.1
  respected := f1RemovalResponseExample
  broken := { f1RemovalResponseExample with facts := [{ what := "the sender acknowledges that the removal of the interface instance begins", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalResponseSaysWhatIsSo.watch : Watch f1RemovalResponseSaysWhatIsSo where read := sent "F1 REMOVAL RESPONSE"

/-- This message is sent for a F1 REMOVAL REQUEST that the other node sent and that nothing has answered yet. -/
abbrev f1RemovalResponseAnswers : Rule (Reply "F1 REMOVAL RESPONSE") where
  sources := [⟨"38.473", "9.2.1.17"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := "F1 REMOVAL REQUEST" ∈ x.asked
  respected := ⟨["F1 REMOVAL REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalResponseAnswers.watch : Watch f1RemovalResponseAnswers where read := answers "F1 REMOVAL RESPONSE" ["F1 REMOVAL REQUEST"] ["F1 REMOVAL RESPONSE", "F1 REMOVAL FAILURE"]

/-! ## 9.2.1.18 F1 REMOVAL FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev f1RemovalFailurePassage : Rule (MessageSent "F1 REMOVAL FAILURE") where
  sources := [⟨"38.473", "9.2.1.18"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU" ∨ x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := f1RemovalFailureExample
  broken := { f1RemovalFailureExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalFailurePassage.watch : Watch f1RemovalFailurePassage where read := sent "F1 REMOVAL FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev f1RemovalFailureComposition : Rule (MessageSent "F1 REMOVAL FAILURE") where
  sources := [⟨"38.473", "9.2.1.18"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := f1RemovalFailureTable.missing x.ies = [] ∧ f1RemovalFailureTable.outside x.ies = [] ∧ f1RemovalFailureTable.invalid x.ies = [] ∧ f1RemovalFailureTable.misassigned x.criticality = []
  respected := f1RemovalFailureExample
  broken := { f1RemovalFailureExample with ies := f1RemovalFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalFailureComposition.watch : Watch f1RemovalFailureComposition where read := sent "F1 REMOVAL FAILURE"

/-- What the message says is so for its sender. -/
abbrev f1RemovalFailureSaysWhatIsSo : Rule (MessageSent "F1 REMOVAL FAILURE") where
  sources := [⟨"38.473", "9.2.1.18"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said f1RemovalFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said f1RemovalFailureMeanings, s.2 = s.1
  respected := f1RemovalFailureExample
  broken := { f1RemovalFailureExample with facts := [{ what := "the sender cannot accept the removal of the interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalFailureSaysWhatIsSo.watch : Watch f1RemovalFailureSaysWhatIsSo where read := sent "F1 REMOVAL FAILURE"

/-- This message is sent for a F1 REMOVAL REQUEST that the other node sent and that nothing has answered yet. -/
abbrev f1RemovalFailureAnswers : Rule (Reply "F1 REMOVAL FAILURE") where
  sources := [⟨"38.473", "9.2.1.18"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := "F1 REMOVAL REQUEST" ∈ x.asked
  respected := ⟨["F1 REMOVAL REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalFailureAnswers.watch : Watch f1RemovalFailureAnswers where read := answers "F1 REMOVAL FAILURE" ["F1 REMOVAL REQUEST"] ["F1 REMOVAL RESPONSE", "F1 REMOVAL FAILURE"]

/-! ## 9.2.1.19 NETWORK ACCESS RATE REDUCTION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev networkAccessRateReductionPassage : Rule (MessageSent "NETWORK ACCESS RATE REDUCTION") where
  sources := [⟨"38.473", "9.2.1.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := networkAccessRateReductionExample
  broken := { networkAccessRateReductionExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAccessRateReductionPassage.watch : Watch networkAccessRateReductionPassage where read := sent "NETWORK ACCESS RATE REDUCTION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev networkAccessRateReductionComposition : Rule (MessageSent "NETWORK ACCESS RATE REDUCTION") where
  sources := [⟨"38.473", "9.2.1.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := networkAccessRateReductionTable.missing x.ies = [] ∧ networkAccessRateReductionTable.outside x.ies = [] ∧ networkAccessRateReductionTable.invalid x.ies = [] ∧ networkAccessRateReductionTable.misassigned x.criticality = []
  respected := networkAccessRateReductionExample
  broken := { networkAccessRateReductionExample with ies := networkAccessRateReductionExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAccessRateReductionComposition.watch : Watch networkAccessRateReductionComposition where read := sent "NETWORK ACCESS RATE REDUCTION"

/-- What the message says is so for its sender. -/
abbrev networkAccessRateReductionSaysWhatIsSo : Rule (MessageSent "NETWORK ACCESS RATE REDUCTION") where
  sources := [⟨"38.473", "9.2.1.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said networkAccessRateReductionMeanings ≠ []
  demands x := ∀ s ∈ x.said networkAccessRateReductionMeanings, s.2 = s.1
  respected := networkAccessRateReductionExample
  broken := { networkAccessRateReductionExample with facts := [{ what := "UEs have to access the network at a lower rate", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAccessRateReductionSaysWhatIsSo.watch : Watch networkAccessRateReductionSaysWhatIsSo where read := sent "NETWORK ACCESS RATE REDUCTION"

/-! ## 9.2.1.20 RESOURCE STATUS REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusRequestPassage : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.1.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := resourceStatusRequestExample
  broken := { resourceStatusRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestPassage.watch : Watch resourceStatusRequestPassage where read := sent "RESOURCE STATUS REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusRequestComposition : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.1.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := resourceStatusRequestTable.missing x.ies = [] ∧ resourceStatusRequestTable.outside x.ies = [] ∧ resourceStatusRequestTable.invalid x.ies = [] ∧ resourceStatusRequestTable.misassigned x.criticality = []
  respected := resourceStatusRequestExample
  broken := { resourceStatusRequestExample with ies := resourceStatusRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestComposition.watch : Watch resourceStatusRequestComposition where read := sent "RESOURCE STATUS REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev resourceStatusRequestIesInTheirCase : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.1.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ resourceStatusRequestConditions, c.cases x ≠ []
  demands x := x.withheld resourceStatusRequestConditions = [] ∧ x.uncalled resourceStatusRequestConditions = []
  respected := resourceStatusRequestExample
  broken := { resourceStatusRequestExample with ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, word "Registration Request" "stop"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestIesInTheirCase.watch : Watch resourceStatusRequestIesInTheirCase where read := sent "RESOURCE STATUS REQUEST"

/-- What the message says is so for its sender. -/
abbrev resourceStatusRequestSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.1.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said resourceStatusRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusRequestMeanings, s.2 = s.1
  respected := resourceStatusRequestExample
  broken := { resourceStatusRequestExample with facts := [{ what := "the gNB-CU allocated this ID", yes := false, ie := ["gNB-CU Measurement ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestSaysWhatIsSo.watch : Watch resourceStatusRequestSaysWhatIsSo where read := sent "RESOURCE STATUS REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev resourceStatusRequestUse : Rule (Handled "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.1.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due resourceStatusRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due resourceStatusRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", resourceStatusRequestExample.ies, { what := "takes account of a bit after the seventh one", yes := false, ie := ["Report Characteristics"] }⟩
  broken := ⟨"gNB-DU", resourceStatusRequestExample.ies, { what := "takes account of a bit after the seventh one", ie := ["Report Characteristics"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestUse.watch : Watch resourceStatusRequestUse where read := handled "RESOURCE STATUS REQUEST"

/-! ## 9.2.1.21 RESOURCE STATUS RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusResponsePassage : Rule (MessageSent "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.1.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := resourceStatusResponseExample
  broken := { resourceStatusResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponsePassage.watch : Watch resourceStatusResponsePassage where read := sent "RESOURCE STATUS RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusResponseComposition : Rule (MessageSent "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.1.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := resourceStatusResponseTable.missing x.ies = [] ∧ resourceStatusResponseTable.outside x.ies = [] ∧ resourceStatusResponseTable.invalid x.ies = [] ∧ resourceStatusResponseTable.misassigned x.criticality = []
  respected := resourceStatusResponseExample
  broken := { resourceStatusResponseExample with ies := resourceStatusResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponseComposition.watch : Watch resourceStatusResponseComposition where read := sent "RESOURCE STATUS RESPONSE"

/-- What the message says is so for its sender. -/
abbrev resourceStatusResponseSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.1.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said resourceStatusResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusResponseMeanings, s.2 = s.1
  respected := resourceStatusResponseExample
  broken := { resourceStatusResponseExample with facts := [{ what := "the measurement asked for has begun successfully", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponseSaysWhatIsSo.watch : Watch resourceStatusResponseSaysWhatIsSo where read := sent "RESOURCE STATUS RESPONSE"

/-- This message is sent for a RESOURCE STATUS REQUEST that the other node sent and that nothing has answered yet. -/
abbrev resourceStatusResponseAnswers : Rule (Reply "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.1.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "RESOURCE STATUS REQUEST" ∈ x.asked
  respected := ⟨["RESOURCE STATUS REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponseAnswers.watch : Watch resourceStatusResponseAnswers where read := answers "RESOURCE STATUS RESPONSE" ["RESOURCE STATUS REQUEST"] ["RESOURCE STATUS RESPONSE", "RESOURCE STATUS FAILURE"]

/-! ## 9.2.1.22 RESOURCE STATUS FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusFailurePassage : Rule (MessageSent "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := resourceStatusFailureExample
  broken := { resourceStatusFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailurePassage.watch : Watch resourceStatusFailurePassage where read := sent "RESOURCE STATUS FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusFailureComposition : Rule (MessageSent "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := resourceStatusFailureTable.missing x.ies = [] ∧ resourceStatusFailureTable.outside x.ies = [] ∧ resourceStatusFailureTable.invalid x.ies = [] ∧ resourceStatusFailureTable.misassigned x.criticality = []
  respected := resourceStatusFailureExample
  broken := { resourceStatusFailureExample with ies := resourceStatusFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailureComposition.watch : Watch resourceStatusFailureComposition where read := sent "RESOURCE STATUS FAILURE"

/-- What the message says is so for its sender. -/
abbrev resourceStatusFailureSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said resourceStatusFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusFailureMeanings, s.2 = s.1
  respected := resourceStatusFailureExample
  broken := { resourceStatusFailureExample with facts := [{ what := "there is a measurement object asked for whose measurement cannot be started", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailureSaysWhatIsSo.watch : Watch resourceStatusFailureSaysWhatIsSo where read := sent "RESOURCE STATUS FAILURE"

/-- This message is sent for a RESOURCE STATUS REQUEST that the other node sent and that nothing has answered yet. -/
abbrev resourceStatusFailureAnswers : Rule (Reply "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "RESOURCE STATUS REQUEST" ∈ x.asked
  respected := ⟨["RESOURCE STATUS REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailureAnswers.watch : Watch resourceStatusFailureAnswers where read := answers "RESOURCE STATUS FAILURE" ["RESOURCE STATUS REQUEST"] ["RESOURCE STATUS RESPONSE", "RESOURCE STATUS FAILURE"]

/-! ## 9.2.1.23 RESOURCE STATUS UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusUpdatePassage : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := resourceStatusUpdateExample
  broken := { resourceStatusUpdateExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdatePassage.watch : Watch resourceStatusUpdatePassage where read := sent "RESOURCE STATUS UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusUpdateComposition : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := resourceStatusUpdateTable.missing x.ies = [] ∧ resourceStatusUpdateTable.outside x.ies = [] ∧ resourceStatusUpdateTable.invalid x.ies = [] ∧ resourceStatusUpdateTable.misassigned x.criticality = []
  respected := resourceStatusUpdateExample
  broken := { resourceStatusUpdateExample with ies := resourceStatusUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateComposition.watch : Watch resourceStatusUpdateComposition where read := sent "RESOURCE STATUS UPDATE"

/-- What the message says is so for its sender. -/
abbrev resourceStatusUpdateSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said resourceStatusUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusUpdateMeanings, s.2 = s.1
  respected := resourceStatusUpdateExample
  broken := { resourceStatusUpdateExample with facts := [{ what := "these are results of the measurements asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateSaysWhatIsSo.watch : Watch resourceStatusUpdateSaysWhatIsSo where read := sent "RESOURCE STATUS UPDATE"

/-! ## 9.2.1.24 DU-CU TA INFORMATION TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev duCuTaInformationTransferPassage : Rule (MessageSent "DU-CU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuTaInformationTransferExample
  broken := { duCuTaInformationTransferExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferPassage.watch : Watch duCuTaInformationTransferPassage where read := sent "DU-CU TA INFORMATION TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev duCuTaInformationTransferComposition : Rule (MessageSent "DU-CU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := duCuTaInformationTransferTable.missing x.ies = [] ∧ duCuTaInformationTransferTable.outside x.ies = [] ∧ duCuTaInformationTransferTable.invalid x.ies = [] ∧ duCuTaInformationTransferTable.misassigned x.criticality = []
  respected := duCuTaInformationTransferExample
  broken := { duCuTaInformationTransferExample with ies := duCuTaInformationTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferComposition.watch : Watch duCuTaInformationTransferComposition where read := sent "DU-CU TA INFORMATION TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev duCuTaInformationTransferContentAsSaid : Rule (MessageSent "DU-CU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ duCuTaInformationTransferContents, c.cases x ≠ []
  demands x := x.misfilled duCuTaInformationTransferContents = []
  respected := duCuTaInformationTransferExample
  broken := { duCuTaInformationTransferExample with ies := [num "Transaction ID" 7, list "DU to CU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, num "Source gNB-DU ID" 7, group "Tag ID Pointer" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferContentAsSaid.watch : Watch duCuTaInformationTransferContentAsSaid where read := sent "DU-CU TA INFORMATION TRANSFER"

/-- What the message says is so for its sender. -/
abbrev duCuTaInformationTransferSaysWhatIsSo : Rule (MessageSent "DU-CU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuTaInformationTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said duCuTaInformationTransferMeanings, s.2 = s.1
  respected := duCuTaInformationTransferExample
  broken := { duCuTaInformationTransferExample with facts := [{ what := "this is the TA value that TS 38.213 defines", yes := false, ie := ["DU to CU TA Information List", "TA Value"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferSaysWhatIsSo.watch : Watch duCuTaInformationTransferSaysWhatIsSo where read := sent "DU-CU TA INFORMATION TRANSFER"

/-! ## 9.2.1.25 CU-DU TA INFORMATION TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cuDuTaInformationTransferPassage : Rule (MessageSent "CU-DU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuTaInformationTransferExample
  broken := { cuDuTaInformationTransferExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferPassage.watch : Watch cuDuTaInformationTransferPassage where read := sent "CU-DU TA INFORMATION TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev cuDuTaInformationTransferComposition : Rule (MessageSent "CU-DU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := cuDuTaInformationTransferTable.missing x.ies = [] ∧ cuDuTaInformationTransferTable.outside x.ies = [] ∧ cuDuTaInformationTransferTable.invalid x.ies = [] ∧ cuDuTaInformationTransferTable.misassigned x.criticality = []
  respected := cuDuTaInformationTransferExample
  broken := { cuDuTaInformationTransferExample with ies := cuDuTaInformationTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferComposition.watch : Watch cuDuTaInformationTransferComposition where read := sent "CU-DU TA INFORMATION TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev cuDuTaInformationTransferContentAsSaid : Rule (MessageSent "CU-DU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ cuDuTaInformationTransferContents, c.cases x ≠ []
  demands x := x.misfilled cuDuTaInformationTransferContents = []
  respected := cuDuTaInformationTransferExample
  broken := { cuDuTaInformationTransferExample with ies := [num "Transaction ID" 7, list "CU to DU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, group "Tag ID Pointer" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferContentAsSaid.watch : Watch cuDuTaInformationTransferContentAsSaid where read := sent "CU-DU TA INFORMATION TRANSFER"

/-- What the message says is so for its sender. -/
abbrev cuDuTaInformationTransferSaysWhatIsSo : Rule (MessageSent "CU-DU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuTaInformationTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said cuDuTaInformationTransferMeanings, s.2 = s.1
  respected := cuDuTaInformationTransferExample
  broken := { cuDuTaInformationTransferExample with facts := [{ what := "this is the TA value that TS 38.213 defines", yes := false, ie := ["CU to DU TA Information List", "TA Value"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferSaysWhatIsSo.watch : Watch cuDuTaInformationTransferSaysWhatIsSo where read := sent "CU-DU TA INFORMATION TRANSFER"

/-! ## 9.2.1.26 RACH INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev rachIndicationPassage : Rule (MessageSent "RACH INDICATION") where
  sources := [⟨"38.473", "9.2.1.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := rachIndicationExample
  broken := { rachIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationPassage.watch : Watch rachIndicationPassage where read := sent "RACH INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev rachIndicationComposition : Rule (MessageSent "RACH INDICATION") where
  sources := [⟨"38.473", "9.2.1.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := rachIndicationTable.missing x.ies = [] ∧ rachIndicationTable.outside x.ies = [] ∧ rachIndicationTable.invalid x.ies = [] ∧ rachIndicationTable.misassigned x.criticality = []
  respected := rachIndicationExample
  broken := { rachIndicationExample with ies := rachIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationComposition.watch : Watch rachIndicationComposition where read := sent "RACH INDICATION"

/-- What the message says is so for its sender. -/
abbrev rachIndicationSaysWhatIsSo : Rule (MessageSent "RACH INDICATION") where
  sources := [⟨"38.473", "9.2.1.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said rachIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said rachIndicationMeanings, s.2 = s.1
  respected := rachIndicationExample
  broken := { rachIndicationExample with facts := [{ what := "the gNB-DU has performed these random access procedures", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationSaysWhatIsSo.watch : Watch rachIndicationSaysWhatIsSo where read := sent "RACH INDICATION"

end FiveG.F1ap
