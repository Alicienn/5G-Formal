import FiveG.F1ap.PagingTables

/-! F1AP, paging, traces, radio information, access and mobility, reference time: the rules of 38.473 9.2.6.1 to 9.2.11.2. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.6.1 PAGING -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pagingPassage : Rule (MessageSent "PAGING") where
  sources := [⟨"38.473", "9.2.6.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pagingExample
  broken := { pagingExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingPassage.watch : Watch pagingPassage where read := sent "PAGING"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev pagingComposition : Rule (MessageSent "PAGING") where
  sources := [⟨"38.473", "9.2.6.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := pagingTable.missing x.ies = [] ∧ pagingTable.outside x.ies = [] ∧ pagingTable.invalid x.ies = [] ∧ pagingTable.misassigned x.criticality = []
  respected := pagingExample
  broken := { pagingExample with ies := pagingExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingComposition.watch : Watch pagingComposition where read := sent "PAGING"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev pagingIesInTheirCase : Rule (MessageSent "PAGING") where
  sources := [⟨"38.473", "9.2.6.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ pagingConditions, c.cases x ≠ []
  demands x := x.withheld pagingConditions = [] ∧ x.uncalled pagingConditions = []
  respected := pagingExample
  broken := { pagingExample with ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, list "Paging Cell List" [[num "NR CGI" 7, word "LP-WUS Subgrouping Support Indication" "true"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingIesInTheirCase.watch : Watch pagingIesInTheirCase where read := sent "PAGING"

/-- What the message says is so for its sender. -/
abbrev pagingSaysWhatIsSo : Rule (MessageSent "PAGING") where
  sources := [⟨"38.473", "9.2.6.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pagingMeanings ≠ []
  demands x := ∀ s ∈ x.said pagingMeanings, s.2 = s.1
  respected := pagingExample
  broken := { pagingExample with facts := [{ what := "it is the smaller one of the RAN UE Paging DRX and of the CN UE Paging DRX", yes := false, ie := ["Paging DRX"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingSaysWhatIsSo.watch : Watch pagingSaysWhatIsSo where read := sent "PAGING"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev pagingUse : Rule (Handled "PAGING") where
  sources := [⟨"38.473", "9.2.6.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due pagingDuties ≠ []
  demands x := ∀ yes ∈ x.due pagingDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", pagingExample.ies, { what := "uses the IE", yes := false, ie := ["Extended UE Identity Index Value"] }⟩
  broken := ⟨"gNB-DU", pagingExample.ies, { what := "uses the IE", ie := ["Extended UE Identity Index Value"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingUse.watch : Watch pagingUse where read := handled "PAGING"

/-! ## 9.2.7.1 TRACE START -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev traceStartPassage : Rule (MessageSent "TRACE START") where
  sources := [⟨"38.473", "9.2.7.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := traceStartExample
  broken := { traceStartExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartPassage.watch : Watch traceStartPassage where read := sent "TRACE START"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev traceStartComposition : Rule (MessageSent "TRACE START") where
  sources := [⟨"38.473", "9.2.7.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := traceStartTable.missing x.ies = [] ∧ traceStartTable.outside x.ies = [] ∧ traceStartTable.invalid x.ies = [] ∧ traceStartTable.misassigned x.criticality = []
  respected := traceStartExample
  broken := { traceStartExample with ies := traceStartExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartComposition.watch : Watch traceStartComposition where read := sent "TRACE START"

/-! ## 9.2.7.2 DEACTIVATE TRACE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev deactivateTracePassage : Rule (MessageSent "DEACTIVATE TRACE") where
  sources := [⟨"38.473", "9.2.7.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := deactivateTraceExample
  broken := { deactivateTraceExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTracePassage.watch : Watch deactivateTracePassage where read := sent "DEACTIVATE TRACE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev deactivateTraceComposition : Rule (MessageSent "DEACTIVATE TRACE") where
  sources := [⟨"38.473", "9.2.7.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := deactivateTraceTable.missing x.ies = [] ∧ deactivateTraceTable.outside x.ies = [] ∧ deactivateTraceTable.invalid x.ies = [] ∧ deactivateTraceTable.misassigned x.criticality = []
  respected := deactivateTraceExample
  broken := { deactivateTraceExample with ies := deactivateTraceExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTraceComposition.watch : Watch deactivateTraceComposition where read := sent "DEACTIVATE TRACE"

/-- What the message says is so for its sender. -/
abbrev deactivateTraceSaysWhatIsSo : Rule (MessageSent "DEACTIVATE TRACE") where
  sources := [⟨"38.473", "9.2.7.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said deactivateTraceMeanings ≠ []
  demands x := ∀ s ∈ x.said deactivateTraceMeanings, s.2 = s.1
  respected := deactivateTraceExample
  broken := { deactivateTraceExample with facts := [{ what := "it is the Trace ID that the Trace Activation IE gave", yes := false, ie := ["Trace ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTraceSaysWhatIsSo.watch : Watch deactivateTraceSaysWhatIsSo where read := sent "DEACTIVATE TRACE"

/-! ## 9.2.7.3 CELL TRAFFIC TRACE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cellTrafficTracePassage : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "9.2.7.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := cellTrafficTraceExample
  broken := { cellTrafficTraceExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTracePassage.watch : Watch cellTrafficTracePassage where read := sent "CELL TRAFFIC TRACE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cellTrafficTraceComposition : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "9.2.7.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := cellTrafficTraceTable.missing x.ies = [] ∧ cellTrafficTraceTable.outside x.ies = [] ∧ cellTrafficTraceTable.invalid x.ies = [] ∧ cellTrafficTraceTable.misassigned x.criticality = []
  respected := cellTrafficTraceExample
  broken := { cellTrafficTraceExample with ies := cellTrafficTraceExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceComposition.watch : Watch cellTrafficTraceComposition where read := sent "CELL TRAFFIC TRACE"

/-- What the message says is so for its sender. -/
abbrev cellTrafficTraceSaysWhatIsSo : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "9.2.7.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cellTrafficTraceMeanings ≠ []
  demands x := ∀ s ∈ x.said cellTrafficTraceMeanings, s.2 = s.1
  respected := cellTrafficTraceExample
  broken := { cellTrafficTraceExample with facts := [{ what := "its first 6 octets are the Trace Reference of TS 32.422, with the PLMN encoded as in 9.3.1.14, and its last 2 octets the Trace Recording Session Reference", yes := false, ie := ["Trace ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceSaysWhatIsSo.watch : Watch cellTrafficTraceSaysWhatIsSo where read := sent "CELL TRAFFIC TRACE"

/-- What the receiver should do with an IE, or should not do. -/
abbrev cellTrafficTraceUseAdvised : Rule (Handled "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "9.2.7.3"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.due cellTrafficTraceAdvice ≠ []
  demands x := ∀ yes ∈ x.due cellTrafficTraceAdvice, x.deed.yes = yes
  respected := ⟨"gNB-CU", cellTrafficTraceExample.ies, { what := "uses the IE", yes := false, ie := ["Trace Collection Entity IP Address"] }⟩
  broken := ⟨"gNB-CU", cellTrafficTraceExample.ies, { what := "uses the IE", ie := ["Trace Collection Entity IP Address"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceUseAdvised.watch : Watch cellTrafficTraceUseAdvised where read := handled "CELL TRAFFIC TRACE"

/-! ## 9.2.8.1 DU-CU RADIO INFORMATION TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev duCuRadioInformationTransferPassage : Rule (MessageSent "DU-CU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.8.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuRadioInformationTransferExample
  broken := { duCuRadioInformationTransferExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRadioInformationTransferPassage.watch : Watch duCuRadioInformationTransferPassage where read := sent "DU-CU RADIO INFORMATION TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev duCuRadioInformationTransferComposition : Rule (MessageSent "DU-CU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.8.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := duCuRadioInformationTransferTable.missing x.ies = [] ∧ duCuRadioInformationTransferTable.outside x.ies = [] ∧ duCuRadioInformationTransferTable.invalid x.ies = [] ∧ duCuRadioInformationTransferTable.misassigned x.criticality = []
  respected := duCuRadioInformationTransferExample
  broken := { duCuRadioInformationTransferExample with ies := duCuRadioInformationTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRadioInformationTransferComposition.watch : Watch duCuRadioInformationTransferComposition where read := sent "DU-CU RADIO INFORMATION TRANSFER"

/-! ## 9.2.8.2 CU-DU RADIO INFORMATION TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cuDuRadioInformationTransferPassage : Rule (MessageSent "CU-DU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.8.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuRadioInformationTransferExample
  broken := { cuDuRadioInformationTransferExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRadioInformationTransferPassage.watch : Watch cuDuRadioInformationTransferPassage where read := sent "CU-DU RADIO INFORMATION TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cuDuRadioInformationTransferComposition : Rule (MessageSent "CU-DU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.8.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := cuDuRadioInformationTransferTable.missing x.ies = [] ∧ cuDuRadioInformationTransferTable.outside x.ies = [] ∧ cuDuRadioInformationTransferTable.invalid x.ies = [] ∧ cuDuRadioInformationTransferTable.misassigned x.criticality = []
  respected := cuDuRadioInformationTransferExample
  broken := { cuDuRadioInformationTransferExample with ies := cuDuRadioInformationTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRadioInformationTransferComposition.watch : Watch cuDuRadioInformationTransferComposition where read := sent "CU-DU RADIO INFORMATION TRANSFER"

/-! ## 9.2.10.1 ACCESS AND MOBILITY INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev accessAndMobilityIndicationPassage : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationPassage.watch : Watch accessAndMobilityIndicationPassage where read := sent "ACCESS AND MOBILITY INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev accessAndMobilityIndicationComposition : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := accessAndMobilityIndicationTable.missing x.ies = [] ∧ accessAndMobilityIndicationTable.outside x.ies = [] ∧ accessAndMobilityIndicationTable.invalid x.ies = [] ∧ accessAndMobilityIndicationTable.misassigned x.criticality = []
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with ies := accessAndMobilityIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationComposition.watch : Watch accessAndMobilityIndicationComposition where read := sent "ACCESS AND MOBILITY INDICATION"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev accessAndMobilityIndicationIesInTheirCase : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ accessAndMobilityIndicationConditions, c.cases x ≠ []
  demands x := x.withheld accessAndMobilityIndicationConditions = [] ∧ x.uncalled accessAndMobilityIndicationConditions = []
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with ies := [num "Transaction ID" 7, list "RLF Report Information List" [[raw "NR UE RLF Report Container" [1]]]], facts := [{ what := "the gNB-DU responsible for the LTM failure is not the one that served the UE at the time of this failure" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationIesInTheirCase.watch : Watch accessAndMobilityIndicationIesInTheirCase where read := sent "ACCESS AND MOBILITY INDICATION"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev accessAndMobilityIndicationContentAsSaid : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ accessAndMobilityIndicationContents, c.cases x ≠ []
  demands x := x.misfilled accessAndMobilityIndicationContents = []
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with ies := [num "Transaction ID" 7, list "RA Report List" [[group "RA Report Container" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationContentAsSaid.watch : Watch accessAndMobilityIndicationContentAsSaid where read := sent "ACCESS AND MOBILITY INDICATION"

/-- What the message says is so for its sender. -/
abbrev accessAndMobilityIndicationSaysWhatIsSo : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said accessAndMobilityIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said accessAndMobilityIndicationMeanings, s.2 = s.1
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with facts := [{ what := "the source gNB-DU allocated this C-RNTI", yes := false, ie := ["RLF Report Information List", "C-RNTI"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationSaysWhatIsSo.watch : Watch accessAndMobilityIndicationSaysWhatIsSo where read := sent "ACCESS AND MOBILITY INDICATION"

/-! ## 9.2.10.2 DU-CU ACCESS AND MOBILITY INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev duCuAccessAndMobilityIndicationPassage : Rule (MessageSent "DU-CU ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuAccessAndMobilityIndicationExample
  broken := { duCuAccessAndMobilityIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuAccessAndMobilityIndicationPassage.watch : Watch duCuAccessAndMobilityIndicationPassage where read := sent "DU-CU ACCESS AND MOBILITY INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev duCuAccessAndMobilityIndicationComposition : Rule (MessageSent "DU-CU ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := duCuAccessAndMobilityIndicationTable.missing x.ies = [] ∧ duCuAccessAndMobilityIndicationTable.outside x.ies = [] ∧ duCuAccessAndMobilityIndicationTable.invalid x.ies = [] ∧ duCuAccessAndMobilityIndicationTable.misassigned x.criticality = []
  respected := duCuAccessAndMobilityIndicationExample
  broken := { duCuAccessAndMobilityIndicationExample with ies := duCuAccessAndMobilityIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuAccessAndMobilityIndicationComposition.watch : Watch duCuAccessAndMobilityIndicationComposition where read := sent "DU-CU ACCESS AND MOBILITY INDICATION"

/-- What the message says is so for its sender. -/
abbrev duCuAccessAndMobilityIndicationSaysWhatIsSo : Rule (MessageSent "DU-CU ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuAccessAndMobilityIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said duCuAccessAndMobilityIndicationMeanings, s.2 = s.1
  respected := duCuAccessAndMobilityIndicationExample
  broken := { duCuAccessAndMobilityIndicationExample with facts := [{ what := "this is the gNB-CU UE F1AP ID", yes := false, ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuAccessAndMobilityIndicationSaysWhatIsSo.watch : Watch duCuAccessAndMobilityIndicationSaysWhatIsSo where read := sent "DU-CU ACCESS AND MOBILITY INDICATION"

/-! ## 9.2.11.1 REFERENCE TIME INFORMATION REPORTING CONTROL -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev referenceTimeInformationReportingControlPassage : Rule (MessageSent "REFERENCE TIME INFORMATION REPORTING CONTROL") where
  sources := [⟨"38.473", "9.2.11.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := referenceTimeInformationReportingControlExample
  broken := { referenceTimeInformationReportingControlExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportingControlPassage.watch : Watch referenceTimeInformationReportingControlPassage where read := sent "REFERENCE TIME INFORMATION REPORTING CONTROL"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev referenceTimeInformationReportingControlComposition : Rule (MessageSent "REFERENCE TIME INFORMATION REPORTING CONTROL") where
  sources := [⟨"38.473", "9.2.11.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := referenceTimeInformationReportingControlTable.missing x.ies = [] ∧ referenceTimeInformationReportingControlTable.outside x.ies = [] ∧ referenceTimeInformationReportingControlTable.invalid x.ies = [] ∧ referenceTimeInformationReportingControlTable.misassigned x.criticality = []
  respected := referenceTimeInformationReportingControlExample
  broken := { referenceTimeInformationReportingControlExample with ies := referenceTimeInformationReportingControlExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportingControlComposition.watch : Watch referenceTimeInformationReportingControlComposition where read := sent "REFERENCE TIME INFORMATION REPORTING CONTROL"

/-! ## 9.2.11.2 REFERENCE TIME INFORMATION REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev referenceTimeInformationReportPassage : Rule (MessageSent "REFERENCE TIME INFORMATION REPORT") where
  sources := [⟨"38.473", "9.2.11.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := referenceTimeInformationReportExample
  broken := { referenceTimeInformationReportExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportPassage.watch : Watch referenceTimeInformationReportPassage where read := sent "REFERENCE TIME INFORMATION REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev referenceTimeInformationReportComposition : Rule (MessageSent "REFERENCE TIME INFORMATION REPORT") where
  sources := [⟨"38.473", "9.2.11.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := referenceTimeInformationReportTable.missing x.ies = [] ∧ referenceTimeInformationReportTable.outside x.ies = [] ∧ referenceTimeInformationReportTable.invalid x.ies = [] ∧ referenceTimeInformationReportTable.misassigned x.criticality = []
  respected := referenceTimeInformationReportExample
  broken := { referenceTimeInformationReportExample with ies := referenceTimeInformationReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportComposition.watch : Watch referenceTimeInformationReportComposition where read := sent "REFERENCE TIME INFORMATION REPORT"

end FiveG.F1ap
