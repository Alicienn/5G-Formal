import FiveG.F1ap.TimingTables

/-! F1AP, delay measurements, QoE, timing synchronisation and cross-link interference: the rules of 38.473 9.2.15.1 to 9.2.18.1. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.15.1 PDC MEASUREMENT INITIATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pdcMeasurementInitiationRequestPassage : Rule (MessageSent "PDC MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.15.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pdcMeasurementInitiationRequestExample
  broken := { pdcMeasurementInitiationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestPassage.watch : Watch pdcMeasurementInitiationRequestPassage where read := sent "PDC MEASUREMENT INITIATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pdcMeasurementInitiationRequestComposition : Rule (MessageSent "PDC MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.15.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := pdcMeasurementInitiationRequestTable.missing x.ies = [] ∧ pdcMeasurementInitiationRequestTable.outside x.ies = [] ∧ pdcMeasurementInitiationRequestTable.invalid x.ies = [] ∧ pdcMeasurementInitiationRequestTable.misassigned x.criticality = []
  respected := pdcMeasurementInitiationRequestExample
  broken := { pdcMeasurementInitiationRequestExample with ies := pdcMeasurementInitiationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestComposition.watch : Watch pdcMeasurementInitiationRequestComposition where read := sent "PDC MEASUREMENT INITIATION REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev pdcMeasurementInitiationRequestIesInTheirCase : Rule (MessageSent "PDC MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.15.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ pdcMeasurementInitiationRequestConditions, c.cases x ≠ []
  demands x := x.withheld pdcMeasurementInitiationRequestConditions = [] ∧ x.uncalled pdcMeasurementInitiationRequestConditions = []
  respected := pdcMeasurementInitiationRequestExample
  broken := { pdcMeasurementInitiationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "Periodic", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestIesInTheirCase.watch : Watch pdcMeasurementInitiationRequestIesInTheirCase where read := sent "PDC MEASUREMENT INITIATION REQUEST"

/-! ## 9.2.15.2 PDC MEASUREMENT INITIATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pdcMeasurementInitiationResponsePassage : Rule (MessageSent "PDC MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.15.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pdcMeasurementInitiationResponseExample
  broken := { pdcMeasurementInitiationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationResponsePassage.watch : Watch pdcMeasurementInitiationResponsePassage where read := sent "PDC MEASUREMENT INITIATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pdcMeasurementInitiationResponseComposition : Rule (MessageSent "PDC MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.15.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := pdcMeasurementInitiationResponseTable.missing x.ies = [] ∧ pdcMeasurementInitiationResponseTable.outside x.ies = [] ∧ pdcMeasurementInitiationResponseTable.invalid x.ies = [] ∧ pdcMeasurementInitiationResponseTable.misassigned x.criticality = []
  respected := pdcMeasurementInitiationResponseExample
  broken := { pdcMeasurementInitiationResponseExample with ies := pdcMeasurementInitiationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationResponseComposition.watch : Watch pdcMeasurementInitiationResponseComposition where read := sent "PDC MEASUREMENT INITIATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev pdcMeasurementInitiationResponseSaysWhatIsSo : Rule (MessageSent "PDC MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.15.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pdcMeasurementInitiationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said pdcMeasurementInitiationResponseMeanings, s.2 = s.1
  respected := pdcMeasurementInitiationResponseExample
  broken := { pdcMeasurementInitiationResponseExample with facts := [{ what := "the PDC measurement asked for has begun successfully", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationResponseSaysWhatIsSo.watch : Watch pdcMeasurementInitiationResponseSaysWhatIsSo where read := sent "PDC MEASUREMENT INITIATION RESPONSE"

/-- This message is sent for a PDC MEASUREMENT INITIATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev pdcMeasurementInitiationResponseAnswers : Rule (Reply "PDC MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.15.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "PDC MEASUREMENT INITIATION REQUEST" ∈ x.asked
  respected := ⟨["PDC MEASUREMENT INITIATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationResponseAnswers.watch : Watch pdcMeasurementInitiationResponseAnswers where read := answers "PDC MEASUREMENT INITIATION RESPONSE" ["PDC MEASUREMENT INITIATION REQUEST"] ["PDC MEASUREMENT INITIATION RESPONSE", "PDC MEASUREMENT INITIATION FAILURE"]

/-! ## 9.2.15.3 PDC MEASUREMENT INITIATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pdcMeasurementInitiationFailurePassage : Rule (MessageSent "PDC MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.15.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pdcMeasurementInitiationFailureExample
  broken := { pdcMeasurementInitiationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationFailurePassage.watch : Watch pdcMeasurementInitiationFailurePassage where read := sent "PDC MEASUREMENT INITIATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pdcMeasurementInitiationFailureComposition : Rule (MessageSent "PDC MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.15.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := pdcMeasurementInitiationFailureTable.missing x.ies = [] ∧ pdcMeasurementInitiationFailureTable.outside x.ies = [] ∧ pdcMeasurementInitiationFailureTable.invalid x.ies = [] ∧ pdcMeasurementInitiationFailureTable.misassigned x.criticality = []
  respected := pdcMeasurementInitiationFailureExample
  broken := { pdcMeasurementInitiationFailureExample with ies := pdcMeasurementInitiationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationFailureComposition.watch : Watch pdcMeasurementInitiationFailureComposition where read := sent "PDC MEASUREMENT INITIATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev pdcMeasurementInitiationFailureSaysWhatIsSo : Rule (MessageSent "PDC MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.15.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pdcMeasurementInitiationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said pdcMeasurementInitiationFailureMeanings, s.2 = s.1
  respected := pdcMeasurementInitiationFailureExample
  broken := { pdcMeasurementInitiationFailureExample with facts := [{ what := "the PDC measurement asked for cannot be started", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationFailureSaysWhatIsSo.watch : Watch pdcMeasurementInitiationFailureSaysWhatIsSo where read := sent "PDC MEASUREMENT INITIATION FAILURE"

/-- This message is sent for a PDC MEASUREMENT INITIATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev pdcMeasurementInitiationFailureAnswers : Rule (Reply "PDC MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.15.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "PDC MEASUREMENT INITIATION REQUEST" ∈ x.asked
  respected := ⟨["PDC MEASUREMENT INITIATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationFailureAnswers.watch : Watch pdcMeasurementInitiationFailureAnswers where read := answers "PDC MEASUREMENT INITIATION FAILURE" ["PDC MEASUREMENT INITIATION REQUEST"] ["PDC MEASUREMENT INITIATION RESPONSE", "PDC MEASUREMENT INITIATION FAILURE"]

/-! ## 9.2.15.4 PDC MEASUREMENT REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pdcMeasurementReportPassage : Rule (MessageSent "PDC MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.15.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pdcMeasurementReportExample
  broken := { pdcMeasurementReportExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementReportPassage.watch : Watch pdcMeasurementReportPassage where read := sent "PDC MEASUREMENT REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pdcMeasurementReportComposition : Rule (MessageSent "PDC MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.15.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := pdcMeasurementReportTable.missing x.ies = [] ∧ pdcMeasurementReportTable.outside x.ies = [] ∧ pdcMeasurementReportTable.invalid x.ies = [] ∧ pdcMeasurementReportTable.misassigned x.criticality = []
  respected := pdcMeasurementReportExample
  broken := { pdcMeasurementReportExample with ies := pdcMeasurementReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementReportComposition.watch : Watch pdcMeasurementReportComposition where read := sent "PDC MEASUREMENT REPORT"

/-- What the message says is so for its sender. -/
abbrev pdcMeasurementReportSaysWhatIsSo : Rule (MessageSent "PDC MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.15.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pdcMeasurementReportMeanings ≠ []
  demands x := ∀ s ∈ x.said pdcMeasurementReportMeanings, s.2 = s.1
  respected := pdcMeasurementReportExample
  broken := { pdcMeasurementReportExample with facts := [{ what := "these are results of the PDC measurement asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementReportSaysWhatIsSo.watch : Watch pdcMeasurementReportSaysWhatIsSo where read := sent "PDC MEASUREMENT REPORT"

/-! ## 9.2.15.5 PDC MEASUREMENT TERMINATION COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pdcMeasurementTerminationCommandPassage : Rule (MessageSent "PDC MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "9.2.15.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pdcMeasurementTerminationCommandExample
  broken := { pdcMeasurementTerminationCommandExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandPassage.watch : Watch pdcMeasurementTerminationCommandPassage where read := sent "PDC MEASUREMENT TERMINATION COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pdcMeasurementTerminationCommandComposition : Rule (MessageSent "PDC MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "9.2.15.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := pdcMeasurementTerminationCommandTable.missing x.ies = [] ∧ pdcMeasurementTerminationCommandTable.outside x.ies = [] ∧ pdcMeasurementTerminationCommandTable.invalid x.ies = [] ∧ pdcMeasurementTerminationCommandTable.misassigned x.criticality = []
  respected := pdcMeasurementTerminationCommandExample
  broken := { pdcMeasurementTerminationCommandExample with ies := pdcMeasurementTerminationCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandComposition.watch : Watch pdcMeasurementTerminationCommandComposition where read := sent "PDC MEASUREMENT TERMINATION COMMAND"

/-! ## 9.2.15.6 PDC MEASUREMENT FAILURE INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pdcMeasurementFailureIndicationPassage : Rule (MessageSent "PDC MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.15.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pdcMeasurementFailureIndicationExample
  broken := { pdcMeasurementFailureIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementFailureIndicationPassage.watch : Watch pdcMeasurementFailureIndicationPassage where read := sent "PDC MEASUREMENT FAILURE INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pdcMeasurementFailureIndicationComposition : Rule (MessageSent "PDC MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.15.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := pdcMeasurementFailureIndicationTable.missing x.ies = [] ∧ pdcMeasurementFailureIndicationTable.outside x.ies = [] ∧ pdcMeasurementFailureIndicationTable.invalid x.ies = [] ∧ pdcMeasurementFailureIndicationTable.misassigned x.criticality = []
  respected := pdcMeasurementFailureIndicationExample
  broken := { pdcMeasurementFailureIndicationExample with ies := pdcMeasurementFailureIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementFailureIndicationComposition.watch : Watch pdcMeasurementFailureIndicationComposition where read := sent "PDC MEASUREMENT FAILURE INDICATION"

/-- What the message says is so for its sender. -/
abbrev pdcMeasurementFailureIndicationSaysWhatIsSo : Rule (MessageSent "PDC MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.15.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pdcMeasurementFailureIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said pdcMeasurementFailureIndicationMeanings, s.2 = s.1
  respected := pdcMeasurementFailureIndicationExample
  broken := { pdcMeasurementFailureIndicationExample with facts := [{ what := "the PDC measurements asked for before can no longer be reported", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementFailureIndicationSaysWhatIsSo.watch : Watch pdcMeasurementFailureIndicationSaysWhatIsSo where read := sent "PDC MEASUREMENT FAILURE INDICATION"

/-! ## 9.2.16.1 QOE INFORMATION TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev qoeInformationTransferPassage : Rule (MessageSent "QOE INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.16.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := qoeInformationTransferExample
  broken := { qoeInformationTransferExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferPassage.watch : Watch qoeInformationTransferPassage where read := sent "QOE INFORMATION TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev qoeInformationTransferComposition : Rule (MessageSent "QOE INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.16.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := qoeInformationTransferTable.missing x.ies = [] ∧ qoeInformationTransferTable.outside x.ies = [] ∧ qoeInformationTransferTable.invalid x.ies = [] ∧ qoeInformationTransferTable.misassigned x.criticality = []
  respected := qoeInformationTransferExample
  broken := { qoeInformationTransferExample with ies := qoeInformationTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferComposition.watch : Watch qoeInformationTransferComposition where read := sent "QOE INFORMATION TRANSFER"

/-- What the message says is so for its sender. -/
abbrev qoeInformationTransferSaysWhatIsSo : Rule (MessageSent "QOE INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.16.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said qoeInformationTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said qoeInformationTransferMeanings, s.2 = s.1
  respected := qoeInformationTransferExample
  broken := { qoeInformationTransferExample with facts := [{ what := "the QoE information is about these DRBs", yes := false, ie := ["QoE Information List", "DRB List"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferSaysWhatIsSo.watch : Watch qoeInformationTransferSaysWhatIsSo where read := sent "QOE INFORMATION TRANSFER"

/-! ## 9.2.16.2 QOE INFORMATION TRANSFER CONTROL -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev qoeInformationTransferControlPassage : Rule (MessageSent "QOE INFORMATION TRANSFER CONTROL") where
  sources := [⟨"38.473", "9.2.16.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := qoeInformationTransferControlExample
  broken := { qoeInformationTransferControlExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferControlPassage.watch : Watch qoeInformationTransferControlPassage where read := sent "QOE INFORMATION TRANSFER CONTROL"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/22 in problems.json. -/
abbrev qoeInformationTransferControlComposition : Rule (MessageSent "QOE INFORMATION TRANSFER CONTROL") where
  sources := [⟨"38.473", "9.2.16.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := qoeInformationTransferControlTable.missing x.ies = [] ∧ qoeInformationTransferControlTable.outside x.ies = [] ∧ qoeInformationTransferControlTable.invalid x.ies = [] ∧ qoeInformationTransferControlTable.misassigned x.criticality = []
  respected := qoeInformationTransferControlExample
  broken := { qoeInformationTransferControlExample with ies := qoeInformationTransferControlExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferControlComposition.watch : Watch qoeInformationTransferControlComposition where read := sent "QOE INFORMATION TRANSFER CONTROL"

/-- What the receiver should do with an IE, or should not do. -/
abbrev qoeInformationTransferControlUseAdvised : Rule (Handled "QOE INFORMATION TRANSFER CONTROL") where
  sources := [⟨"38.473", "9.2.16.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.due qoeInformationTransferControlAdvice ≠ []
  demands x := ∀ yes ∈ x.due qoeInformationTransferControlAdvice, x.deed.yes = yes
  respected := ⟨"gNB-CU", qoeInformationTransferControlExample.ies, { what := "deactivates the RAN visible QoE reporting of all the UEs that the gNB-DU serves", ie := ["Deactivate ALL"] }⟩
  broken := ⟨"gNB-CU", qoeInformationTransferControlExample.ies, { what := "deactivates the RAN visible QoE reporting of all the UEs that the gNB-DU serves", yes := false, ie := ["Deactivate ALL"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferControlUseAdvised.watch : Watch qoeInformationTransferControlUseAdvised where read := handled "QOE INFORMATION TRANSFER CONTROL"

/-! ## 9.2.17.1 TIMING SYNCHRONISATION STATUS REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev timingSynchronisationStatusRequestPassage : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.17.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := timingSynchronisationStatusRequestExample
  broken := { timingSynchronisationStatusRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusRequestPassage.watch : Watch timingSynchronisationStatusRequestPassage where read := sent "TIMING SYNCHRONISATION STATUS REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev timingSynchronisationStatusRequestComposition : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.17.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := timingSynchronisationStatusRequestTable.missing x.ies = [] ∧ timingSynchronisationStatusRequestTable.outside x.ies = [] ∧ timingSynchronisationStatusRequestTable.invalid x.ies = [] ∧ timingSynchronisationStatusRequestTable.misassigned x.criticality = []
  respected := timingSynchronisationStatusRequestExample
  broken := { timingSynchronisationStatusRequestExample with ies := timingSynchronisationStatusRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusRequestComposition.watch : Watch timingSynchronisationStatusRequestComposition where read := sent "TIMING SYNCHRONISATION STATUS REQUEST"

/-! ## 9.2.17.2 TIMING SYNCHRONISATION STATUS RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev timingSynchronisationStatusResponsePassage : Rule (MessageSent "TIMING SYNCHRONISATION STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.17.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := timingSynchronisationStatusResponseExample
  broken := { timingSynchronisationStatusResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusResponsePassage.watch : Watch timingSynchronisationStatusResponsePassage where read := sent "TIMING SYNCHRONISATION STATUS RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev timingSynchronisationStatusResponseComposition : Rule (MessageSent "TIMING SYNCHRONISATION STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.17.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := timingSynchronisationStatusResponseTable.missing x.ies = [] ∧ timingSynchronisationStatusResponseTable.outside x.ies = [] ∧ timingSynchronisationStatusResponseTable.invalid x.ies = [] ∧ timingSynchronisationStatusResponseTable.misassigned x.criticality = []
  respected := timingSynchronisationStatusResponseExample
  broken := { timingSynchronisationStatusResponseExample with ies := timingSynchronisationStatusResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusResponseComposition.watch : Watch timingSynchronisationStatusResponseComposition where read := sent "TIMING SYNCHRONISATION STATUS RESPONSE"

/-- What the message says is so for its sender. -/
abbrev timingSynchronisationStatusResponseSaysWhatIsSo : Rule (MessageSent "TIMING SYNCHRONISATION STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.17.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said timingSynchronisationStatusResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said timingSynchronisationStatusResponseMeanings, s.2 = s.1
  respected := timingSynchronisationStatusResponseExample
  broken := { timingSynchronisationStatusResponseExample with facts := [{ what := "the request to start or to stop the reporting of the RAN timing synchronisation status is confirmed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusResponseSaysWhatIsSo.watch : Watch timingSynchronisationStatusResponseSaysWhatIsSo where read := sent "TIMING SYNCHRONISATION STATUS RESPONSE"

/-- This message is sent for a TIMING SYNCHRONISATION STATUS REQUEST that the other node sent and that nothing has answered yet. -/
abbrev timingSynchronisationStatusResponseAnswers : Rule (Reply "TIMING SYNCHRONISATION STATUS RESPONSE") where
  sources := [⟨"38.473", "9.2.17.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "TIMING SYNCHRONISATION STATUS REQUEST" ∈ x.asked
  respected := ⟨["TIMING SYNCHRONISATION STATUS REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusResponseAnswers.watch : Watch timingSynchronisationStatusResponseAnswers where read := answers "TIMING SYNCHRONISATION STATUS RESPONSE" ["TIMING SYNCHRONISATION STATUS REQUEST"] ["TIMING SYNCHRONISATION STATUS RESPONSE", "TIMING SYNCHRONISATION STATUS FAILURE"]

/-! ## 9.2.17.3 TIMING SYNCHRONISATION STATUS FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev timingSynchronisationStatusFailurePassage : Rule (MessageSent "TIMING SYNCHRONISATION STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.17.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := timingSynchronisationStatusFailureExample
  broken := { timingSynchronisationStatusFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusFailurePassage.watch : Watch timingSynchronisationStatusFailurePassage where read := sent "TIMING SYNCHRONISATION STATUS FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev timingSynchronisationStatusFailureComposition : Rule (MessageSent "TIMING SYNCHRONISATION STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.17.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := timingSynchronisationStatusFailureTable.missing x.ies = [] ∧ timingSynchronisationStatusFailureTable.outside x.ies = [] ∧ timingSynchronisationStatusFailureTable.invalid x.ies = [] ∧ timingSynchronisationStatusFailureTable.misassigned x.criticality = []
  respected := timingSynchronisationStatusFailureExample
  broken := { timingSynchronisationStatusFailureExample with ies := timingSynchronisationStatusFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusFailureComposition.watch : Watch timingSynchronisationStatusFailureComposition where read := sent "TIMING SYNCHRONISATION STATUS FAILURE"

/-- What the message says is so for its sender. -/
abbrev timingSynchronisationStatusFailureSaysWhatIsSo : Rule (MessageSent "TIMING SYNCHRONISATION STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.17.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said timingSynchronisationStatusFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said timingSynchronisationStatusFailureMeanings, s.2 = s.1
  respected := timingSynchronisationStatusFailureExample
  broken := { timingSynchronisationStatusFailureExample with facts := [{ what := "the reporting of the RAN timing synchronisation status cannot be started", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusFailureSaysWhatIsSo.watch : Watch timingSynchronisationStatusFailureSaysWhatIsSo where read := sent "TIMING SYNCHRONISATION STATUS FAILURE"

/-- This message is sent for a TIMING SYNCHRONISATION STATUS REQUEST that the other node sent and that nothing has answered yet. -/
abbrev timingSynchronisationStatusFailureAnswers : Rule (Reply "TIMING SYNCHRONISATION STATUS FAILURE") where
  sources := [⟨"38.473", "9.2.17.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "TIMING SYNCHRONISATION STATUS REQUEST" ∈ x.asked
  respected := ⟨["TIMING SYNCHRONISATION STATUS REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusFailureAnswers.watch : Watch timingSynchronisationStatusFailureAnswers where read := answers "TIMING SYNCHRONISATION STATUS FAILURE" ["TIMING SYNCHRONISATION STATUS REQUEST"] ["TIMING SYNCHRONISATION STATUS RESPONSE", "TIMING SYNCHRONISATION STATUS FAILURE"]

/-! ## 9.2.17.4 TIMING SYNCHRONISATION STATUS REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev timingSynchronisationStatusReportPassage : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REPORT") where
  sources := [⟨"38.473", "9.2.17.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := timingSynchronisationStatusReportExample
  broken := { timingSynchronisationStatusReportExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusReportPassage.watch : Watch timingSynchronisationStatusReportPassage where read := sent "TIMING SYNCHRONISATION STATUS REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev timingSynchronisationStatusReportComposition : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REPORT") where
  sources := [⟨"38.473", "9.2.17.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := timingSynchronisationStatusReportTable.missing x.ies = [] ∧ timingSynchronisationStatusReportTable.outside x.ies = [] ∧ timingSynchronisationStatusReportTable.invalid x.ies = [] ∧ timingSynchronisationStatusReportTable.misassigned x.criticality = []
  respected := timingSynchronisationStatusReportExample
  broken := { timingSynchronisationStatusReportExample with ies := timingSynchronisationStatusReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusReportComposition.watch : Watch timingSynchronisationStatusReportComposition where read := sent "TIMING SYNCHRONISATION STATUS REPORT"

/-! ## 9.2.18.1 CLI INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cliIndicationPassage : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.473", "9.2.18.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU" ∨ x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cliIndicationExample
  broken := { cliIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationPassage.watch : Watch cliIndicationPassage where read := sent "CLI INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cliIndicationComposition : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.473", "9.2.18.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := cliIndicationTable.missing x.ies = [] ∧ cliIndicationTable.outside x.ies = [] ∧ cliIndicationTable.invalid x.ies = [] ∧ cliIndicationTable.misassigned x.criticality = []
  respected := cliIndicationExample
  broken := { cliIndicationExample with ies := cliIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationComposition.watch : Watch cliIndicationComposition where read := sent "CLI INDICATION"

/-- What the message says is so for its sender. -/
abbrev cliIndicationSaysWhatIsSo : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.473", "9.2.18.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said cliIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said cliIndicationMeanings, s.2 = s.1
  respected := cliIndicationExample
  broken := { cliIndicationExample with facts := [{ what := "it is the strongest DL SSB beam", yes := false, ie := ["CLI Measurement Result List", "SSB Index"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationSaysWhatIsSo.watch : Watch cliIndicationSaysWhatIsSo where read := sent "CLI INDICATION"

end FiveG.F1ap
