import FiveG.F1ap.PositioningTables

/-! F1AP, positioning measurements and TRP information: the rules of 38.473 9.2.12.1 to 9.2.12.12. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.12.1 POSITIONING ASSISTANCE INFORMATION CONTROL -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningAssistanceInformationControlPassage : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "9.2.12.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningAssistanceInformationControlExample
  broken := { positioningAssistanceInformationControlExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlPassage.watch : Watch positioningAssistanceInformationControlPassage where read := sent "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningAssistanceInformationControlComposition : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "9.2.12.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningAssistanceInformationControlTable.missing x.ies = [] ∧ positioningAssistanceInformationControlTable.outside x.ies = [] ∧ positioningAssistanceInformationControlTable.invalid x.ies = [] ∧ positioningAssistanceInformationControlTable.misassigned x.criticality = []
  respected := positioningAssistanceInformationControlExample
  broken := { positioningAssistanceInformationControlExample with ies := positioningAssistanceInformationControlExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlComposition.watch : Watch positioningAssistanceInformationControlComposition where read := sent "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev positioningAssistanceInformationControlContentAsSaid : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "9.2.12.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ positioningAssistanceInformationControlContents, c.cases x ≠ []
  demands x := x.misfilled positioningAssistanceInformationControlContents = []
  respected := positioningAssistanceInformationControlExample
  broken := { positioningAssistanceInformationControlExample with ies := [num "Transaction ID" 7, group "Positioning Assistance Information" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlContentAsSaid.watch : Watch positioningAssistanceInformationControlContentAsSaid where read := sent "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-! ## 9.2.12.2 POSITIONING ASSISTANCE INFORMATION FEEDBACK -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningAssistanceInformationFeedbackPassage : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "9.2.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningAssistanceInformationFeedbackExample
  broken := { positioningAssistanceInformationFeedbackExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackPassage.watch : Watch positioningAssistanceInformationFeedbackPassage where read := sent "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningAssistanceInformationFeedbackComposition : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "9.2.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningAssistanceInformationFeedbackTable.missing x.ies = [] ∧ positioningAssistanceInformationFeedbackTable.outside x.ies = [] ∧ positioningAssistanceInformationFeedbackTable.invalid x.ies = [] ∧ positioningAssistanceInformationFeedbackTable.misassigned x.criticality = []
  respected := positioningAssistanceInformationFeedbackExample
  broken := { positioningAssistanceInformationFeedbackExample with ies := positioningAssistanceInformationFeedbackExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackComposition.watch : Watch positioningAssistanceInformationFeedbackComposition where read := sent "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev positioningAssistanceInformationFeedbackContentAsSaid : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "9.2.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ positioningAssistanceInformationFeedbackContents, c.cases x ≠ []
  demands x := x.misfilled positioningAssistanceInformationFeedbackContents = []
  respected := positioningAssistanceInformationFeedbackExample
  broken := { positioningAssistanceInformationFeedbackExample with ies := [num "Transaction ID" 7, group "Positioning Assistance Information Failure List" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackContentAsSaid.watch : Watch positioningAssistanceInformationFeedbackContentAsSaid where read := sent "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-- What the message says is so for its sender. -/
abbrev positioningAssistanceInformationFeedbackSaysWhatIsSo : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "9.2.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningAssistanceInformationFeedbackMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningAssistanceInformationFeedbackMeanings, s.2 = s.1
  respected := positioningAssistanceInformationFeedbackExample
  broken := { positioningAssistanceInformationFeedbackExample with facts := [{ what := "what the Positioning Assistance Information Failure List IE says is about these cells", yes := false, ie := ["Positioning Broadcast Cells"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackSaysWhatIsSo.watch : Watch positioningAssistanceInformationFeedbackSaysWhatIsSo where read := sent "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-! ## 9.2.12.3 POSITIONING MEASUREMENT REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningMeasurementRequestPassage : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningMeasurementRequestExample
  broken := { positioningMeasurementRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestPassage.watch : Watch positioningMeasurementRequestPassage where read := sent "POSITIONING MEASUREMENT REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningMeasurementRequestComposition : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningMeasurementRequestTable.missing x.ies = [] ∧ positioningMeasurementRequestTable.outside x.ies = [] ∧ positioningMeasurementRequestTable.invalid x.ies = [] ∧ positioningMeasurementRequestTable.misassigned x.criticality = []
  respected := positioningMeasurementRequestExample
  broken := { positioningMeasurementRequestExample with ies := positioningMeasurementRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestComposition.watch : Watch positioningMeasurementRequestComposition where read := sent "POSITIONING MEASUREMENT REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev positioningMeasurementRequestIesInTheirCase : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ positioningMeasurementRequestConditions, c.cases x ≠ []
  demands x := x.withheld positioningMeasurementRequestConditions = [] ∧ x.uncalled positioningMeasurementRequestConditions = []
  respected := positioningMeasurementRequestExample
  broken := { positioningMeasurementRequestExample with ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "Periodic", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestIesInTheirCase.watch : Watch positioningMeasurementRequestIesInTheirCase where read := sent "POSITIONING MEASUREMENT REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev positioningMeasurementRequestContentAsSaid : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ positioningMeasurementRequestContents, c.cases x ≠ []
  demands x := x.misfilled positioningMeasurementRequestContents = []
  respected := positioningMeasurementRequestExample
  broken := { positioningMeasurementRequestExample with ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "Periodic", word "Positioning Measurement Periodicity" "120ms", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestContentAsSaid.watch : Watch positioningMeasurementRequestContentAsSaid where read := sent "POSITIONING MEASUREMENT REQUEST"

/-- What the message says is so for its sender. -/
abbrev positioningMeasurementRequestSaysWhatIsSo : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningMeasurementRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementRequestMeanings, s.2 = s.1
  respected := positioningMeasurementRequestExample
  broken := { positioningMeasurementRequestExample with facts := [{ what := "the TRP that the TRP ID IE gives is in this cell", yes := false, ie := ["TRP Measurement Request List", "NR CGI"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestSaysWhatIsSo.watch : Watch positioningMeasurementRequestSaysWhatIsSo where read := sent "POSITIONING MEASUREMENT REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev positioningMeasurementRequestUse : Rule (Handled "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due positioningMeasurementRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due positioningMeasurementRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", positioningMeasurementRequestExample.ies, { what := "uses the IE", yes := false, ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], place := [1] }⟩
  broken := ⟨"gNB-DU", positioningMeasurementRequestExample.ies, { what := "uses the IE", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestUse.watch : Watch positioningMeasurementRequestUse where read := handled "POSITIONING MEASUREMENT REQUEST"

/-- What the semantics column allows to do. -/
abbrev positioningMeasurementRequestUseAllowed : Rule (Handled "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .may
  actors := ["TRP"]
  applies x := x.due positioningMeasurementRequestLiberties ≠ []
  demands x := ∀ yes ∈ x.due positioningMeasurementRequestLiberties, x.deed.yes = yes
  respected := ⟨"gNB-DU", positioningMeasurementRequestExample.ies, { what := "takes its own SFN initialisation time for the value of the IE", ie := ["SFN Initialisation Time"] }⟩
  broken := ⟨"gNB-DU", positioningMeasurementRequestExample.ies, { what := "takes its own SFN initialisation time for the value of the IE", yes := false, ie := ["SFN Initialisation Time"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestUseAllowed.watch : Watch positioningMeasurementRequestUseAllowed where read := handled "POSITIONING MEASUREMENT REQUEST"

/-! ## 9.2.12.4 POSITIONING MEASUREMENT RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningMeasurementResponsePassage : Rule (MessageSent "POSITIONING MEASUREMENT RESPONSE") where
  sources := [⟨"38.473", "9.2.12.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningMeasurementResponseExample
  broken := { positioningMeasurementResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResponsePassage.watch : Watch positioningMeasurementResponsePassage where read := sent "POSITIONING MEASUREMENT RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningMeasurementResponseComposition : Rule (MessageSent "POSITIONING MEASUREMENT RESPONSE") where
  sources := [⟨"38.473", "9.2.12.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningMeasurementResponseTable.missing x.ies = [] ∧ positioningMeasurementResponseTable.outside x.ies = [] ∧ positioningMeasurementResponseTable.invalid x.ies = [] ∧ positioningMeasurementResponseTable.misassigned x.criticality = []
  respected := positioningMeasurementResponseExample
  broken := { positioningMeasurementResponseExample with ies := positioningMeasurementResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResponseComposition.watch : Watch positioningMeasurementResponseComposition where read := sent "POSITIONING MEASUREMENT RESPONSE"

/-- What the message says is so for its sender. -/
abbrev positioningMeasurementResponseSaysWhatIsSo : Rule (MessageSent "POSITIONING MEASUREMENT RESPONSE") where
  sources := [⟨"38.473", "9.2.12.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningMeasurementResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementResponseMeanings, s.2 = s.1
  respected := positioningMeasurementResponseExample
  broken := { positioningMeasurementResponseExample with facts := [{ what := "the TRP that the TRP ID IE gives is in this cell", yes := false, ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResponseSaysWhatIsSo.watch : Watch positioningMeasurementResponseSaysWhatIsSo where read := sent "POSITIONING MEASUREMENT RESPONSE"

/-! ## 9.2.12.5 POSITIONING MEASUREMENT FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningMeasurementFailurePassage : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE") where
  sources := [⟨"38.473", "9.2.12.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningMeasurementFailureExample
  broken := { positioningMeasurementFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailurePassage.watch : Watch positioningMeasurementFailurePassage where read := sent "POSITIONING MEASUREMENT FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningMeasurementFailureComposition : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE") where
  sources := [⟨"38.473", "9.2.12.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningMeasurementFailureTable.missing x.ies = [] ∧ positioningMeasurementFailureTable.outside x.ies = [] ∧ positioningMeasurementFailureTable.invalid x.ies = [] ∧ positioningMeasurementFailureTable.misassigned x.criticality = []
  respected := positioningMeasurementFailureExample
  broken := { positioningMeasurementFailureExample with ies := positioningMeasurementFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureComposition.watch : Watch positioningMeasurementFailureComposition where read := sent "POSITIONING MEASUREMENT FAILURE"

/-- What the message says is so for its sender. -/
abbrev positioningMeasurementFailureSaysWhatIsSo : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE") where
  sources := [⟨"38.473", "9.2.12.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningMeasurementFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementFailureMeanings, s.2 = s.1
  respected := positioningMeasurementFailureExample
  broken := { positioningMeasurementFailureExample with facts := [{ what := "the measurement has failed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureSaysWhatIsSo.watch : Watch positioningMeasurementFailureSaysWhatIsSo where read := sent "POSITIONING MEASUREMENT FAILURE"

/-- This message is sent for a POSITIONING MEASUREMENT REQUEST that the other node sent and that nothing has answered yet. -/
abbrev positioningMeasurementFailureAnswers : Rule (Reply "POSITIONING MEASUREMENT FAILURE") where
  sources := [⟨"38.473", "9.2.12.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "POSITIONING MEASUREMENT REQUEST" ∈ x.asked
  respected := ⟨["POSITIONING MEASUREMENT REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureAnswers.watch : Watch positioningMeasurementFailureAnswers where read := answers "POSITIONING MEASUREMENT FAILURE" ["POSITIONING MEASUREMENT REQUEST"] ["POSITIONING MEASUREMENT RESPONSE", "POSITIONING MEASUREMENT FAILURE"]

/-! ## 9.2.12.6 POSITIONING MEASUREMENT REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningMeasurementReportPassage : Rule (MessageSent "POSITIONING MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.12.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningMeasurementReportExample
  broken := { positioningMeasurementReportExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementReportPassage.watch : Watch positioningMeasurementReportPassage where read := sent "POSITIONING MEASUREMENT REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningMeasurementReportComposition : Rule (MessageSent "POSITIONING MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.12.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningMeasurementReportTable.missing x.ies = [] ∧ positioningMeasurementReportTable.outside x.ies = [] ∧ positioningMeasurementReportTable.invalid x.ies = [] ∧ positioningMeasurementReportTable.misassigned x.criticality = []
  respected := positioningMeasurementReportExample
  broken := { positioningMeasurementReportExample with ies := positioningMeasurementReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementReportComposition.watch : Watch positioningMeasurementReportComposition where read := sent "POSITIONING MEASUREMENT REPORT"

/-- What the message says is so for its sender. -/
abbrev positioningMeasurementReportSaysWhatIsSo : Rule (MessageSent "POSITIONING MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.12.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningMeasurementReportMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementReportMeanings, s.2 = s.1
  respected := positioningMeasurementReportExample
  broken := { positioningMeasurementReportExample with facts := [{ what := "the TRP that the TRP ID IE gives is in this cell", yes := false, ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementReportSaysWhatIsSo.watch : Watch positioningMeasurementReportSaysWhatIsSo where read := sent "POSITIONING MEASUREMENT REPORT"

/-! ## 9.2.12.7 POSITIONING MEASUREMENT ABORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningMeasurementAbortPassage : Rule (MessageSent "POSITIONING MEASUREMENT ABORT") where
  sources := [⟨"38.473", "9.2.12.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningMeasurementAbortExample
  broken := { positioningMeasurementAbortExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortPassage.watch : Watch positioningMeasurementAbortPassage where read := sent "POSITIONING MEASUREMENT ABORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningMeasurementAbortComposition : Rule (MessageSent "POSITIONING MEASUREMENT ABORT") where
  sources := [⟨"38.473", "9.2.12.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningMeasurementAbortTable.missing x.ies = [] ∧ positioningMeasurementAbortTable.outside x.ies = [] ∧ positioningMeasurementAbortTable.invalid x.ies = [] ∧ positioningMeasurementAbortTable.misassigned x.criticality = []
  respected := positioningMeasurementAbortExample
  broken := { positioningMeasurementAbortExample with ies := positioningMeasurementAbortExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortComposition.watch : Watch positioningMeasurementAbortComposition where read := sent "POSITIONING MEASUREMENT ABORT"

/-! ## 9.2.12.8 POSITIONING MEASUREMENT FAILURE INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningMeasurementFailureIndicationPassage : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.12.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningMeasurementFailureIndicationExample
  broken := { positioningMeasurementFailureIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureIndicationPassage.watch : Watch positioningMeasurementFailureIndicationPassage where read := sent "POSITIONING MEASUREMENT FAILURE INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningMeasurementFailureIndicationComposition : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.12.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningMeasurementFailureIndicationTable.missing x.ies = [] ∧ positioningMeasurementFailureIndicationTable.outside x.ies = [] ∧ positioningMeasurementFailureIndicationTable.invalid x.ies = [] ∧ positioningMeasurementFailureIndicationTable.misassigned x.criticality = []
  respected := positioningMeasurementFailureIndicationExample
  broken := { positioningMeasurementFailureIndicationExample with ies := positioningMeasurementFailureIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureIndicationComposition.watch : Watch positioningMeasurementFailureIndicationComposition where read := sent "POSITIONING MEASUREMENT FAILURE INDICATION"

/-- What the message says is so for its sender. -/
abbrev positioningMeasurementFailureIndicationSaysWhatIsSo : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.12.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningMeasurementFailureIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementFailureIndicationMeanings, s.2 = s.1
  respected := positioningMeasurementFailureIndicationExample
  broken := { positioningMeasurementFailureIndicationExample with facts := [{ what := "the positioning measurements asked for before can no longer be reported", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureIndicationSaysWhatIsSo.watch : Watch positioningMeasurementFailureIndicationSaysWhatIsSo where read := sent "POSITIONING MEASUREMENT FAILURE INDICATION"

/-! ## 9.2.12.9 POSITIONING MEASUREMENT UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningMeasurementUpdatePassage : Rule (MessageSent "POSITIONING MEASUREMENT UPDATE") where
  sources := [⟨"38.473", "9.2.12.9"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningMeasurementUpdateExample
  broken := { positioningMeasurementUpdateExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdatePassage.watch : Watch positioningMeasurementUpdatePassage where read := sent "POSITIONING MEASUREMENT UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev positioningMeasurementUpdateComposition : Rule (MessageSent "POSITIONING MEASUREMENT UPDATE") where
  sources := [⟨"38.473", "9.2.12.9"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningMeasurementUpdateTable.missing x.ies = [] ∧ positioningMeasurementUpdateTable.outside x.ies = [] ∧ positioningMeasurementUpdateTable.invalid x.ies = [] ∧ positioningMeasurementUpdateTable.misassigned x.criticality = []
  respected := positioningMeasurementUpdateExample
  broken := { positioningMeasurementUpdateExample with ies := positioningMeasurementUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdateComposition.watch : Watch positioningMeasurementUpdateComposition where read := sent "POSITIONING MEASUREMENT UPDATE"

/-! ## 9.2.12.10 TRP INFORMATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev trpInformationRequestPassage : Rule (MessageSent "TRP INFORMATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := trpInformationRequestExample
  broken := { trpInformationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationRequestPassage.watch : Watch trpInformationRequestPassage where read := sent "TRP INFORMATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev trpInformationRequestComposition : Rule (MessageSent "TRP INFORMATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := trpInformationRequestTable.missing x.ies = [] ∧ trpInformationRequestTable.outside x.ies = [] ∧ trpInformationRequestTable.invalid x.ies = [] ∧ trpInformationRequestTable.misassigned x.criticality = []
  respected := trpInformationRequestExample
  broken := { trpInformationRequestExample with ies := trpInformationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationRequestComposition.watch : Watch trpInformationRequestComposition where read := sent "TRP INFORMATION REQUEST"

/-! ## 9.2.12.11 TRP INFORMATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev trpInformationResponsePassage : Rule (MessageSent "TRP INFORMATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := trpInformationResponseExample
  broken := { trpInformationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationResponsePassage.watch : Watch trpInformationResponsePassage where read := sent "TRP INFORMATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev trpInformationResponseComposition : Rule (MessageSent "TRP INFORMATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := trpInformationResponseTable.missing x.ies = [] ∧ trpInformationResponseTable.outside x.ies = [] ∧ trpInformationResponseTable.invalid x.ies = [] ∧ trpInformationResponseTable.misassigned x.criticality = []
  respected := trpInformationResponseExample
  broken := { trpInformationResponseExample with ies := trpInformationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationResponseComposition.watch : Watch trpInformationResponseComposition where read := sent "TRP INFORMATION RESPONSE"

/-! ## 9.2.12.12 TRP INFORMATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev trpInformationFailurePassage : Rule (MessageSent "TRP INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := trpInformationFailureExample
  broken := { trpInformationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationFailurePassage.watch : Watch trpInformationFailurePassage where read := sent "TRP INFORMATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev trpInformationFailureComposition : Rule (MessageSent "TRP INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := trpInformationFailureTable.missing x.ies = [] ∧ trpInformationFailureTable.outside x.ies = [] ∧ trpInformationFailureTable.invalid x.ies = [] ∧ trpInformationFailureTable.misassigned x.criticality = []
  respected := trpInformationFailureExample
  broken := { trpInformationFailureExample with ies := trpInformationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationFailureComposition.watch : Watch trpInformationFailureComposition where read := sent "TRP INFORMATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev trpInformationFailureSaysWhatIsSo : Rule (MessageSent "TRP INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpInformationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said trpInformationFailureMeanings, s.2 = s.1
  respected := trpInformationFailureExample
  broken := { trpInformationFailureExample with facts := [{ what := "the TRP information asked for cannot be given", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationFailureSaysWhatIsSo.watch : Watch trpInformationFailureSaysWhatIsSo where read := sent "TRP INFORMATION FAILURE"

/-- This message is sent for a TRP INFORMATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev trpInformationFailureAnswers : Rule (Reply "TRP INFORMATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "TRP INFORMATION REQUEST" ∈ x.asked
  respected := ⟨["TRP INFORMATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationFailureAnswers.watch : Watch trpInformationFailureAnswers where read := answers "TRP INFORMATION FAILURE" ["TRP INFORMATION REQUEST"] ["TRP INFORMATION RESPONSE", "TRP INFORMATION FAILURE"]

end FiveG.F1ap
