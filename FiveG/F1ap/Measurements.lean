import FiveG.F1ap.MeasurementsTables

/-! F1AP, E-CID measurements, PRS and measurement gaps: the rules of 38.473 9.2.12.20 to 9.2.12.35. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.12.20 E-CID MEASUREMENT INITIATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eCidMeasurementInitiationRequestPassage : Rule (MessageSent "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := eCidMeasurementInitiationRequestExample
  broken := { eCidMeasurementInitiationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestPassage.watch : Watch eCidMeasurementInitiationRequestPassage where read := sent "E-CID MEASUREMENT INITIATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eCidMeasurementInitiationRequestComposition : Rule (MessageSent "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := eCidMeasurementInitiationRequestTable.missing x.ies = [] ∧ eCidMeasurementInitiationRequestTable.outside x.ies = [] ∧ eCidMeasurementInitiationRequestTable.invalid x.ies = [] ∧ eCidMeasurementInitiationRequestTable.misassigned x.criticality = []
  respected := eCidMeasurementInitiationRequestExample
  broken := { eCidMeasurementInitiationRequestExample with ies := eCidMeasurementInitiationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestComposition.watch : Watch eCidMeasurementInitiationRequestComposition where read := sent "E-CID MEASUREMENT INITIATION REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev eCidMeasurementInitiationRequestIesInTheirCase : Rule (MessageSent "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ eCidMeasurementInitiationRequestConditions, c.cases x ≠ []
  demands x := x.withheld eCidMeasurementInitiationRequestConditions = [] ∧ x.uncalled eCidMeasurementInitiationRequestConditions = []
  respected := eCidMeasurementInitiationRequestExample
  broken := { eCidMeasurementInitiationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestIesInTheirCase.watch : Watch eCidMeasurementInitiationRequestIesInTheirCase where read := sent "E-CID MEASUREMENT INITIATION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev eCidMeasurementInitiationRequestContentAsSaid : Rule (MessageSent "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ eCidMeasurementInitiationRequestContents, c.cases x ≠ []
  demands x := x.misfilled eCidMeasurementInitiationRequestContents = []
  respected := eCidMeasurementInitiationRequestExample
  broken := { eCidMeasurementInitiationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", word "E-CID Measurement Periodicity" "extended", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestContentAsSaid.watch : Watch eCidMeasurementInitiationRequestContentAsSaid where read := sent "E-CID MEASUREMENT INITIATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev eCidMeasurementInitiationRequestSaysWhatIsSo : Rule (MessageSent "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said eCidMeasurementInitiationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementInitiationRequestMeanings, s.2 = s.1
  respected := eCidMeasurementInitiationRequestExample
  broken := { eCidMeasurementInitiationRequestExample with facts := [{ what := "the Measured Results List can be left out of the responses and of the reports, if no other quantity is asked for", yes := false, ie := ["E-CID Measurement Quantities", "E-CID Measurement Quantities Item"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestSaysWhatIsSo.watch : Watch eCidMeasurementInitiationRequestSaysWhatIsSo where read := sent "E-CID MEASUREMENT INITIATION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev eCidMeasurementInitiationRequestUse : Rule (Handled "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due eCidMeasurementInitiationRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due eCidMeasurementInitiationRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", eCidMeasurementInitiationRequestExample.ies, { what := "applies the period to the measurement of the NR Angle of Arrival", yes := false, ie := ["E-CID Measurement Periodicity"] }⟩
  broken := ⟨"gNB-DU", eCidMeasurementInitiationRequestExample.ies, { what := "applies the period to the measurement of the NR Angle of Arrival", ie := ["E-CID Measurement Periodicity"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestUse.watch : Watch eCidMeasurementInitiationRequestUse where read := handled "E-CID MEASUREMENT INITIATION REQUEST"

/-! ## 9.2.12.21 E-CID MEASUREMENT INITIATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eCidMeasurementInitiationResponsePassage : Rule (MessageSent "E-CID MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := eCidMeasurementInitiationResponseExample
  broken := { eCidMeasurementInitiationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationResponsePassage.watch : Watch eCidMeasurementInitiationResponsePassage where read := sent "E-CID MEASUREMENT INITIATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eCidMeasurementInitiationResponseComposition : Rule (MessageSent "E-CID MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := eCidMeasurementInitiationResponseTable.missing x.ies = [] ∧ eCidMeasurementInitiationResponseTable.outside x.ies = [] ∧ eCidMeasurementInitiationResponseTable.invalid x.ies = [] ∧ eCidMeasurementInitiationResponseTable.misassigned x.criticality = []
  respected := eCidMeasurementInitiationResponseExample
  broken := { eCidMeasurementInitiationResponseExample with ies := eCidMeasurementInitiationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationResponseComposition.watch : Watch eCidMeasurementInitiationResponseComposition where read := sent "E-CID MEASUREMENT INITIATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev eCidMeasurementInitiationResponseSaysWhatIsSo : Rule (MessageSent "E-CID MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said eCidMeasurementInitiationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementInitiationResponseMeanings, s.2 = s.1
  respected := eCidMeasurementInitiationResponseExample
  broken := { eCidMeasurementInitiationResponseExample with facts := [{ what := "the E-CID measurement asked for has begun successfully", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationResponseSaysWhatIsSo.watch : Watch eCidMeasurementInitiationResponseSaysWhatIsSo where read := sent "E-CID MEASUREMENT INITIATION RESPONSE"

/-- This message is sent for a E-CID MEASUREMENT INITIATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev eCidMeasurementInitiationResponseAnswers : Rule (Reply "E-CID MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "E-CID MEASUREMENT INITIATION REQUEST" ∈ x.asked
  respected := ⟨["E-CID MEASUREMENT INITIATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationResponseAnswers.watch : Watch eCidMeasurementInitiationResponseAnswers where read := answers "E-CID MEASUREMENT INITIATION RESPONSE" ["E-CID MEASUREMENT INITIATION REQUEST"] ["E-CID MEASUREMENT INITIATION RESPONSE", "E-CID MEASUREMENT INITIATION FAILURE"]

/-! ## 9.2.12.22 E-CID MEASUREMENT INITIATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eCidMeasurementInitiationFailurePassage : Rule (MessageSent "E-CID MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := eCidMeasurementInitiationFailureExample
  broken := { eCidMeasurementInitiationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationFailurePassage.watch : Watch eCidMeasurementInitiationFailurePassage where read := sent "E-CID MEASUREMENT INITIATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eCidMeasurementInitiationFailureComposition : Rule (MessageSent "E-CID MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := eCidMeasurementInitiationFailureTable.missing x.ies = [] ∧ eCidMeasurementInitiationFailureTable.outside x.ies = [] ∧ eCidMeasurementInitiationFailureTable.invalid x.ies = [] ∧ eCidMeasurementInitiationFailureTable.misassigned x.criticality = []
  respected := eCidMeasurementInitiationFailureExample
  broken := { eCidMeasurementInitiationFailureExample with ies := eCidMeasurementInitiationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationFailureComposition.watch : Watch eCidMeasurementInitiationFailureComposition where read := sent "E-CID MEASUREMENT INITIATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev eCidMeasurementInitiationFailureSaysWhatIsSo : Rule (MessageSent "E-CID MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said eCidMeasurementInitiationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementInitiationFailureMeanings, s.2 = s.1
  respected := eCidMeasurementInitiationFailureExample
  broken := { eCidMeasurementInitiationFailureExample with facts := [{ what := "the E-CID measurement asked for cannot be started", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationFailureSaysWhatIsSo.watch : Watch eCidMeasurementInitiationFailureSaysWhatIsSo where read := sent "E-CID MEASUREMENT INITIATION FAILURE"

/-- This message is sent for a E-CID MEASUREMENT INITIATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev eCidMeasurementInitiationFailureAnswers : Rule (Reply "E-CID MEASUREMENT INITIATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.22"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "E-CID MEASUREMENT INITIATION REQUEST" ∈ x.asked
  respected := ⟨["E-CID MEASUREMENT INITIATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationFailureAnswers.watch : Watch eCidMeasurementInitiationFailureAnswers where read := answers "E-CID MEASUREMENT INITIATION FAILURE" ["E-CID MEASUREMENT INITIATION REQUEST"] ["E-CID MEASUREMENT INITIATION RESPONSE", "E-CID MEASUREMENT INITIATION FAILURE"]

/-! ## 9.2.12.23 E-CID MEASUREMENT FAILURE INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eCidMeasurementFailureIndicationPassage : Rule (MessageSent "E-CID MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.12.23"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := eCidMeasurementFailureIndicationExample
  broken := { eCidMeasurementFailureIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementFailureIndicationPassage.watch : Watch eCidMeasurementFailureIndicationPassage where read := sent "E-CID MEASUREMENT FAILURE INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eCidMeasurementFailureIndicationComposition : Rule (MessageSent "E-CID MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.12.23"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := eCidMeasurementFailureIndicationTable.missing x.ies = [] ∧ eCidMeasurementFailureIndicationTable.outside x.ies = [] ∧ eCidMeasurementFailureIndicationTable.invalid x.ies = [] ∧ eCidMeasurementFailureIndicationTable.misassigned x.criticality = []
  respected := eCidMeasurementFailureIndicationExample
  broken := { eCidMeasurementFailureIndicationExample with ies := eCidMeasurementFailureIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementFailureIndicationComposition.watch : Watch eCidMeasurementFailureIndicationComposition where read := sent "E-CID MEASUREMENT FAILURE INDICATION"

/-- What the message says is so for its sender. -/
abbrev eCidMeasurementFailureIndicationSaysWhatIsSo : Rule (MessageSent "E-CID MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.12.23"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said eCidMeasurementFailureIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementFailureIndicationMeanings, s.2 = s.1
  respected := eCidMeasurementFailureIndicationExample
  broken := { eCidMeasurementFailureIndicationExample with facts := [{ what := "the E-CID measurement asked for before can no longer be reported", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementFailureIndicationSaysWhatIsSo.watch : Watch eCidMeasurementFailureIndicationSaysWhatIsSo where read := sent "E-CID MEASUREMENT FAILURE INDICATION"

/-! ## 9.2.12.24 E-CID MEASUREMENT REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eCidMeasurementReportPassage : Rule (MessageSent "E-CID MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.12.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := eCidMeasurementReportExample
  broken := { eCidMeasurementReportExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementReportPassage.watch : Watch eCidMeasurementReportPassage where read := sent "E-CID MEASUREMENT REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eCidMeasurementReportComposition : Rule (MessageSent "E-CID MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.12.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := eCidMeasurementReportTable.missing x.ies = [] ∧ eCidMeasurementReportTable.outside x.ies = [] ∧ eCidMeasurementReportTable.invalid x.ies = [] ∧ eCidMeasurementReportTable.misassigned x.criticality = []
  respected := eCidMeasurementReportExample
  broken := { eCidMeasurementReportExample with ies := eCidMeasurementReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementReportComposition.watch : Watch eCidMeasurementReportComposition where read := sent "E-CID MEASUREMENT REPORT"

/-- What the message says is so for its sender. -/
abbrev eCidMeasurementReportSaysWhatIsSo : Rule (MessageSent "E-CID MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.12.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said eCidMeasurementReportMeanings ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementReportMeanings, s.2 = s.1
  respected := eCidMeasurementReportExample
  broken := { eCidMeasurementReportExample with facts := [{ what := "these are results of the E-CID measurement asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementReportSaysWhatIsSo.watch : Watch eCidMeasurementReportSaysWhatIsSo where read := sent "E-CID MEASUREMENT REPORT"

/-! ## 9.2.12.25 E-CID MEASUREMENT TERMINATION COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eCidMeasurementTerminationCommandPassage : Rule (MessageSent "E-CID MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "9.2.12.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := eCidMeasurementTerminationCommandExample
  broken := { eCidMeasurementTerminationCommandExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementTerminationCommandPassage.watch : Watch eCidMeasurementTerminationCommandPassage where read := sent "E-CID MEASUREMENT TERMINATION COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eCidMeasurementTerminationCommandComposition : Rule (MessageSent "E-CID MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "9.2.12.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := eCidMeasurementTerminationCommandTable.missing x.ies = [] ∧ eCidMeasurementTerminationCommandTable.outside x.ies = [] ∧ eCidMeasurementTerminationCommandTable.invalid x.ies = [] ∧ eCidMeasurementTerminationCommandTable.misassigned x.criticality = []
  respected := eCidMeasurementTerminationCommandExample
  broken := { eCidMeasurementTerminationCommandExample with ies := eCidMeasurementTerminationCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementTerminationCommandComposition.watch : Watch eCidMeasurementTerminationCommandComposition where read := sent "E-CID MEASUREMENT TERMINATION COMMAND"

/-! ## 9.2.12.26 POSITIONING INFORMATION UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningInformationUpdatePassage : Rule (MessageSent "POSITIONING INFORMATION UPDATE") where
  sources := [⟨"38.473", "9.2.12.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningInformationUpdateExample
  broken := { positioningInformationUpdateExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationUpdatePassage.watch : Watch positioningInformationUpdatePassage where read := sent "POSITIONING INFORMATION UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningInformationUpdateComposition : Rule (MessageSent "POSITIONING INFORMATION UPDATE") where
  sources := [⟨"38.473", "9.2.12.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := positioningInformationUpdateTable.missing x.ies = [] ∧ positioningInformationUpdateTable.outside x.ies = [] ∧ positioningInformationUpdateTable.invalid x.ies = [] ∧ positioningInformationUpdateTable.misassigned x.criticality = []
  respected := positioningInformationUpdateExample
  broken := { positioningInformationUpdateExample with ies := positioningInformationUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationUpdateComposition.watch : Watch positioningInformationUpdateComposition where read := sent "POSITIONING INFORMATION UPDATE"

/-- What the message says is so for its sender. -/
abbrev positioningInformationUpdateSaysWhatIsSo : Rule (MessageSent "POSITIONING INFORMATION UPDATE") where
  sources := [⟨"38.473", "9.2.12.26"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningInformationUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningInformationUpdateMeanings, s.2 = s.1
  respected := positioningInformationUpdateExample
  broken := { positioningInformationUpdateExample with facts := [{ what := "the SRS configuration has changed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationUpdateSaysWhatIsSo.watch : Watch positioningInformationUpdateSaysWhatIsSo where read := sent "POSITIONING INFORMATION UPDATE"

/-! ## 9.2.12.27 PRS CONFIGURATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev prsConfigurationRequestPassage : Rule (MessageSent "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.27"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := prsConfigurationRequestExample
  broken := { prsConfigurationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestPassage.watch : Watch prsConfigurationRequestPassage where read := sent "PRS CONFIGURATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev prsConfigurationRequestComposition : Rule (MessageSent "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.27"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := prsConfigurationRequestTable.missing x.ies = [] ∧ prsConfigurationRequestTable.outside x.ies = [] ∧ prsConfigurationRequestTable.invalid x.ies = [] ∧ prsConfigurationRequestTable.misassigned x.criticality = []
  respected := prsConfigurationRequestExample
  broken := { prsConfigurationRequestExample with ies := prsConfigurationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestComposition.watch : Watch prsConfigurationRequestComposition where read := sent "PRS CONFIGURATION REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev prsConfigurationRequestIesInTheirCase : Rule (MessageSent "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.27"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ prsConfigurationRequestConditions, c.cases x ≠ []
  demands x := x.withheld prsConfigurationRequestConditions = [] ∧ x.uncalled prsConfigurationRequestConditions = []
  respected := prsConfigurationRequestExample
  broken := { prsConfigurationRequestExample with ies := [num "Transaction ID" 7, word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestIesInTheirCase.watch : Watch prsConfigurationRequestIesInTheirCase where read := sent "PRS CONFIGURATION REQUEST"

/-! ## 9.2.12.28 PRS CONFIGURATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev prsConfigurationResponsePassage : Rule (MessageSent "PRS CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.28"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := prsConfigurationResponseExample
  broken := { prsConfigurationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationResponsePassage.watch : Watch prsConfigurationResponsePassage where read := sent "PRS CONFIGURATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev prsConfigurationResponseComposition : Rule (MessageSent "PRS CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.28"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := prsConfigurationResponseTable.missing x.ies = [] ∧ prsConfigurationResponseTable.outside x.ies = [] ∧ prsConfigurationResponseTable.invalid x.ies = [] ∧ prsConfigurationResponseTable.misassigned x.criticality = []
  respected := prsConfigurationResponseExample
  broken := { prsConfigurationResponseExample with ies := prsConfigurationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationResponseComposition.watch : Watch prsConfigurationResponseComposition where read := sent "PRS CONFIGURATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev prsConfigurationResponseSaysWhatIsSo : Rule (MessageSent "PRS CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.28"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said prsConfigurationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said prsConfigurationResponseMeanings, s.2 = s.1
  respected := prsConfigurationResponseExample
  broken := { prsConfigurationResponseExample with facts := [{ what := "the PRS transmissions are configured or updated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationResponseSaysWhatIsSo.watch : Watch prsConfigurationResponseSaysWhatIsSo where read := sent "PRS CONFIGURATION RESPONSE"

/-- This message is sent for a PRS CONFIGURATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev prsConfigurationResponseAnswers : Rule (Reply "PRS CONFIGURATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.28"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "PRS CONFIGURATION REQUEST" ∈ x.asked
  respected := ⟨["PRS CONFIGURATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationResponseAnswers.watch : Watch prsConfigurationResponseAnswers where read := answers "PRS CONFIGURATION RESPONSE" ["PRS CONFIGURATION REQUEST"] ["PRS CONFIGURATION RESPONSE", "PRS CONFIGURATION FAILURE"]

/-! ## 9.2.12.29 PRS CONFIGURATION FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev prsConfigurationFailurePassage : Rule (MessageSent "PRS CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.29"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := prsConfigurationFailureExample
  broken := { prsConfigurationFailureExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationFailurePassage.watch : Watch prsConfigurationFailurePassage where read := sent "PRS CONFIGURATION FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev prsConfigurationFailureComposition : Rule (MessageSent "PRS CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.29"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := prsConfigurationFailureTable.missing x.ies = [] ∧ prsConfigurationFailureTable.outside x.ies = [] ∧ prsConfigurationFailureTable.invalid x.ies = [] ∧ prsConfigurationFailureTable.misassigned x.criticality = []
  respected := prsConfigurationFailureExample
  broken := { prsConfigurationFailureExample with ies := prsConfigurationFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationFailureComposition.watch : Watch prsConfigurationFailureComposition where read := sent "PRS CONFIGURATION FAILURE"

/-- What the message says is so for its sender. -/
abbrev prsConfigurationFailureSaysWhatIsSo : Rule (MessageSent "PRS CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.29"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said prsConfigurationFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said prsConfigurationFailureMeanings, s.2 = s.1
  respected := prsConfigurationFailureExample
  broken := { prsConfigurationFailureExample with facts := [{ what := "the gNB-DU can configure no PRS transmission", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationFailureSaysWhatIsSo.watch : Watch prsConfigurationFailureSaysWhatIsSo where read := sent "PRS CONFIGURATION FAILURE"

/-- This message is sent for a PRS CONFIGURATION REQUEST that the other node sent and that nothing has answered yet. -/
abbrev prsConfigurationFailureAnswers : Rule (Reply "PRS CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "9.2.12.29"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "PRS CONFIGURATION REQUEST" ∈ x.asked
  respected := ⟨["PRS CONFIGURATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationFailureAnswers.watch : Watch prsConfigurationFailureAnswers where read := answers "PRS CONFIGURATION FAILURE" ["PRS CONFIGURATION REQUEST"] ["PRS CONFIGURATION RESPONSE", "PRS CONFIGURATION FAILURE"]

/-! ## 9.2.12.30 MEASUREMENT PRECONFIGURATION REQUIRED -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev measurementPreconfigurationRequiredPassage : Rule (MessageSent "MEASUREMENT PRECONFIGURATION REQUIRED") where
  sources := [⟨"38.473", "9.2.12.30"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := measurementPreconfigurationRequiredExample
  broken := { measurementPreconfigurationRequiredExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRequiredPassage.watch : Watch measurementPreconfigurationRequiredPassage where read := sent "MEASUREMENT PRECONFIGURATION REQUIRED"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev measurementPreconfigurationRequiredComposition : Rule (MessageSent "MEASUREMENT PRECONFIGURATION REQUIRED") where
  sources := [⟨"38.473", "9.2.12.30"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := measurementPreconfigurationRequiredTable.missing x.ies = [] ∧ measurementPreconfigurationRequiredTable.outside x.ies = [] ∧ measurementPreconfigurationRequiredTable.invalid x.ies = [] ∧ measurementPreconfigurationRequiredTable.misassigned x.criticality = []
  respected := measurementPreconfigurationRequiredExample
  broken := { measurementPreconfigurationRequiredExample with ies := measurementPreconfigurationRequiredExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRequiredComposition.watch : Watch measurementPreconfigurationRequiredComposition where read := sent "MEASUREMENT PRECONFIGURATION REQUIRED"

/-! ## 9.2.12.31 MEASUREMENT PRECONFIGURATION CONFIRM -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev measurementPreconfigurationConfirmPassage : Rule (MessageSent "MEASUREMENT PRECONFIGURATION CONFIRM") where
  sources := [⟨"38.473", "9.2.12.31"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := measurementPreconfigurationConfirmExample
  broken := { measurementPreconfigurationConfirmExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationConfirmPassage.watch : Watch measurementPreconfigurationConfirmPassage where read := sent "MEASUREMENT PRECONFIGURATION CONFIRM"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/22 in problems.json. -/
abbrev measurementPreconfigurationConfirmComposition : Rule (MessageSent "MEASUREMENT PRECONFIGURATION CONFIRM") where
  sources := [⟨"38.473", "9.2.12.31"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := measurementPreconfigurationConfirmTable.missing x.ies = [] ∧ measurementPreconfigurationConfirmTable.outside x.ies = [] ∧ measurementPreconfigurationConfirmTable.invalid x.ies = [] ∧ measurementPreconfigurationConfirmTable.misassigned x.criticality = []
  respected := measurementPreconfigurationConfirmExample
  broken := { measurementPreconfigurationConfirmExample with ies := measurementPreconfigurationConfirmExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationConfirmComposition.watch : Watch measurementPreconfigurationConfirmComposition where read := sent "MEASUREMENT PRECONFIGURATION CONFIRM"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev measurementPreconfigurationConfirmContentAsSaid : Rule (MessageSent "MEASUREMENT PRECONFIGURATION CONFIRM") where
  sources := [⟨"38.473", "9.2.12.31"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ measurementPreconfigurationConfirmContents, c.cases x ≠ []
  demands x := x.misfilled measurementPreconfigurationConfirmContents = []
  respected := measurementPreconfigurationConfirmExample
  broken := { measurementPreconfigurationConfirmExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "PosMeasGapPreConfigList" [group "PosMeasGapPreConfigToAddModList" [group "something else" []]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationConfirmContentAsSaid.watch : Watch measurementPreconfigurationConfirmContentAsSaid where read := sent "MEASUREMENT PRECONFIGURATION CONFIRM"

/-- What the message says is so for its sender. -/
abbrev measurementPreconfigurationConfirmSaysWhatIsSo : Rule (MessageSent "MEASUREMENT PRECONFIGURATION CONFIRM") where
  sources := [⟨"38.473", "9.2.12.31"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said measurementPreconfigurationConfirmMeanings ≠ []
  demands x := ∀ s ∈ x.said measurementPreconfigurationConfirmMeanings, s.2 = s.1
  respected := measurementPreconfigurationConfirmExample
  broken := { measurementPreconfigurationConfirmExample with facts := [{ what := "the measurement gap or the PRS processing window of the UE is configured", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationConfirmSaysWhatIsSo.watch : Watch measurementPreconfigurationConfirmSaysWhatIsSo where read := sent "MEASUREMENT PRECONFIGURATION CONFIRM"

/-- This message is sent for a MEASUREMENT PRECONFIGURATION REQUIRED that the other node sent and that nothing has answered yet. -/
abbrev measurementPreconfigurationConfirmAnswers : Rule (Reply "MEASUREMENT PRECONFIGURATION CONFIRM") where
  sources := [⟨"38.473", "9.2.12.31"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MEASUREMENT PRECONFIGURATION REQUIRED" ∈ x.asked
  respected := ⟨["MEASUREMENT PRECONFIGURATION REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationConfirmAnswers.watch : Watch measurementPreconfigurationConfirmAnswers where read := answers "MEASUREMENT PRECONFIGURATION CONFIRM" ["MEASUREMENT PRECONFIGURATION REQUIRED"] ["MEASUREMENT PRECONFIGURATION CONFIRM", "MEASUREMENT PRECONFIGURATION REFUSE"]

/-! ## 9.2.12.32 MEASUREMENT PRECONFIGURATION REFUSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev measurementPreconfigurationRefusePassage : Rule (MessageSent "MEASUREMENT PRECONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.12.32"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := measurementPreconfigurationRefuseExample
  broken := { measurementPreconfigurationRefuseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRefusePassage.watch : Watch measurementPreconfigurationRefusePassage where read := sent "MEASUREMENT PRECONFIGURATION REFUSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev measurementPreconfigurationRefuseComposition : Rule (MessageSent "MEASUREMENT PRECONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.12.32"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := measurementPreconfigurationRefuseTable.missing x.ies = [] ∧ measurementPreconfigurationRefuseTable.outside x.ies = [] ∧ measurementPreconfigurationRefuseTable.invalid x.ies = [] ∧ measurementPreconfigurationRefuseTable.misassigned x.criticality = []
  respected := measurementPreconfigurationRefuseExample
  broken := { measurementPreconfigurationRefuseExample with ies := measurementPreconfigurationRefuseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRefuseComposition.watch : Watch measurementPreconfigurationRefuseComposition where read := sent "MEASUREMENT PRECONFIGURATION REFUSE"

/-- What the message says is so for its sender. -/
abbrev measurementPreconfigurationRefuseSaysWhatIsSo : Rule (MessageSent "MEASUREMENT PRECONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.12.32"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said measurementPreconfigurationRefuseMeanings ≠ []
  demands x := ∀ s ∈ x.said measurementPreconfigurationRefuseMeanings, s.2 = s.1
  respected := measurementPreconfigurationRefuseExample
  broken := { measurementPreconfigurationRefuseExample with facts := [{ what := "the configuration of the measurement gap or of the PRS processing window of the UE was unsuccessful", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRefuseSaysWhatIsSo.watch : Watch measurementPreconfigurationRefuseSaysWhatIsSo where read := sent "MEASUREMENT PRECONFIGURATION REFUSE"

/-- This message is sent for a MEASUREMENT PRECONFIGURATION REQUIRED that the other node sent and that nothing has answered yet. -/
abbrev measurementPreconfigurationRefuseAnswers : Rule (Reply "MEASUREMENT PRECONFIGURATION REFUSE") where
  sources := [⟨"38.473", "9.2.12.32"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "MEASUREMENT PRECONFIGURATION REQUIRED" ∈ x.asked
  respected := ⟨["MEASUREMENT PRECONFIGURATION REQUIRED"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRefuseAnswers.watch : Watch measurementPreconfigurationRefuseAnswers where read := answers "MEASUREMENT PRECONFIGURATION REFUSE" ["MEASUREMENT PRECONFIGURATION REQUIRED"] ["MEASUREMENT PRECONFIGURATION CONFIRM", "MEASUREMENT PRECONFIGURATION REFUSE"]

/-! ## 9.2.12.33 MEASUREMENT ACTIVATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev measurementActivationPassage : Rule (MessageSent "MEASUREMENT ACTIVATION") where
  sources := [⟨"38.473", "9.2.12.33"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := measurementActivationExample
  broken := { measurementActivationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementActivationPassage.watch : Watch measurementActivationPassage where read := sent "MEASUREMENT ACTIVATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev measurementActivationComposition : Rule (MessageSent "MEASUREMENT ACTIVATION") where
  sources := [⟨"38.473", "9.2.12.33"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := measurementActivationTable.missing x.ies = [] ∧ measurementActivationTable.outside x.ies = [] ∧ measurementActivationTable.invalid x.ies = [] ∧ measurementActivationTable.misassigned x.criticality = []
  respected := measurementActivationExample
  broken := { measurementActivationExample with ies := measurementActivationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementActivationComposition.watch : Watch measurementActivationComposition where read := sent "MEASUREMENT ACTIVATION"

/-- What the message says is so for its sender. -/
abbrev measurementActivationSaysWhatIsSo : Rule (MessageSent "MEASUREMENT ACTIVATION") where
  sources := [⟨"38.473", "9.2.12.33"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said measurementActivationMeanings ≠ []
  demands x := ∀ s ∈ x.said measurementActivationMeanings, s.2 = s.1
  respected := measurementActivationExample
  broken := { measurementActivationExample with facts := [{ what := "the measurement gap comes with this period, in ms", yes := false, ie := ["PRS Measurement Info List", "MeasPRS Periodicity"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementActivationSaysWhatIsSo.watch : Watch measurementActivationSaysWhatIsSo where read := sent "MEASUREMENT ACTIVATION"

/-! ## 9.2.12.34 POSITIONING SYSTEM INFORMATION DELIVERY COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev positioningSystemInformationDeliveryCommandPassage : Rule (MessageSent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.12.34"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningSystemInformationDeliveryCommandExample
  broken := { positioningSystemInformationDeliveryCommandExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandPassage.watch : Watch positioningSystemInformationDeliveryCommandPassage where read := sent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev positioningSystemInformationDeliveryCommandComposition : Rule (MessageSent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.12.34"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := positioningSystemInformationDeliveryCommandTable.missing x.ies = [] ∧ positioningSystemInformationDeliveryCommandTable.outside x.ies = [] ∧ positioningSystemInformationDeliveryCommandTable.invalid x.ies = [] ∧ positioningSystemInformationDeliveryCommandTable.misassigned x.criticality = []
  respected := positioningSystemInformationDeliveryCommandExample
  broken := { positioningSystemInformationDeliveryCommandExample with ies := positioningSystemInformationDeliveryCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandComposition.watch : Watch positioningSystemInformationDeliveryCommandComposition where read := sent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"

/-- What the message says is so for its sender. -/
abbrev positioningSystemInformationDeliveryCommandSaysWhatIsSo : Rule (MessageSent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.12.34"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningSystemInformationDeliveryCommandMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningSystemInformationDeliveryCommandMeanings, s.2 = s.1
  respected := positioningSystemInformationDeliveryCommandExample
  broken := { positioningSystemInformationDeliveryCommandExample with facts := [{ what := "this identifies the NR cell", yes := false, ie := ["NR CGI"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandSaysWhatIsSo.watch : Watch positioningSystemInformationDeliveryCommandSaysWhatIsSo where read := sent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"

/-! ## 9.2.12.35 SRS INFORMATION RESERVATION NOTIFICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev srsInformationReservationNotificationPassage : Rule (MessageSent "SRS INFORMATION RESERVATION NOTIFICATION") where
  sources := [⟨"38.473", "9.2.12.35"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := srsInformationReservationNotificationExample
  broken := { srsInformationReservationNotificationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsInformationReservationNotificationPassage.watch : Watch srsInformationReservationNotificationPassage where read := sent "SRS INFORMATION RESERVATION NOTIFICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/7 in problems.json. -/
abbrev srsInformationReservationNotificationComposition : Rule (MessageSent "SRS INFORMATION RESERVATION NOTIFICATION") where
  sources := [⟨"38.473", "9.2.12.35"⟩, ⟨"38.473", "9.4.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := srsInformationReservationNotificationTable.missing x.ies = [] ∧ srsInformationReservationNotificationTable.outside x.ies = [] ∧ srsInformationReservationNotificationTable.invalid x.ies = [] ∧ srsInformationReservationNotificationTable.misassigned x.criticality = []
  respected := srsInformationReservationNotificationExample
  broken := { srsInformationReservationNotificationExample with ies := srsInformationReservationNotificationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsInformationReservationNotificationComposition.watch : Watch srsInformationReservationNotificationComposition where read := sent "SRS INFORMATION RESERVATION NOTIFICATION"

end FiveG.F1ap
