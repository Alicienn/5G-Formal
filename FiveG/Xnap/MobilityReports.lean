import FiveG.Xnap.MobilityReportsTables

/-! XnAP, failures, handover reports, resource status and mobility settings: the rules of 38.423 9.1.3.16 to 9.1.3.25. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.3.16 FAILURE INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev failureIndicationPassage : Rule (BetweenRoles "FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.16"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIndicationPassage.watch : Watch failureIndicationPassage where read := passages "FAILURE INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev failureIndicationComposition : Rule (MessageSent "FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.16"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := failureIndicationTable.missing x.ies = [] ∧ failureIndicationTable.outside x.ies = [] ∧ failureIndicationTable.invalid x.ies = [] ∧ failureIndicationTable.misassigned x.criticality = []
  respected := failureIndicationExample
  broken := { failureIndicationExample with ies := failureIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIndicationComposition.watch : Watch failureIndicationComposition where read := sent "FAILURE INDICATION"

/-- What the message says is so for its sender. -/
abbrev failureIndicationSaysWhatIsSo : Rule (MessageSent "FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.16"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said failureIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said failureIndicationMeanings, s.2 = s.1
  respected := failureIndicationExample
  broken := { failureIndicationExample with facts := [{ what := "a UE whose connection failed at NG-RAN node1 tried an RRC re-establishment at the sender, or the sender received an RLF Report from it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIndicationSaysWhatIsSo.watch : Watch failureIndicationSaysWhatIsSo where read := sent "FAILURE INDICATION"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev failureIndicationUse : Rule (Handled "FAILURE INDICATION") where
  sources := [⟨"38.423", "9.1.3.16"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.due failureIndicationDuties ≠ []
  demands x := ∀ yes ∈ x.due failureIndicationDuties, x.deed.yes = yes
  respected := ⟨[group "RRC Setup" [group "RRC Setup Reporting with RLF Report" [num "UE RLF Report Container" 7], num "UE RLF Report Container" 7]], { what := "uses the IE", yes := false, ie := ["RRC Setup", "UE RLF Report Container"] }⟩
  broken := ⟨[group "RRC Setup" [group "RRC Setup Reporting with RLF Report" [num "UE RLF Report Container" 7], num "UE RLF Report Container" 7]], { what := "uses the IE", ie := ["RRC Setup", "UE RLF Report Container"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIndicationUse.watch : Watch failureIndicationUse where read := handled "FAILURE INDICATION"

/-! ## 9.1.3.17 HANDOVER REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev handoverReportPassage : Rule (BetweenRoles "HANDOVER REPORT") where
  sources := [⟨"38.423", "9.1.3.17"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverReportPassage.watch : Watch handoverReportPassage where read := passages "HANDOVER REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev handoverReportComposition : Rule (MessageSent "HANDOVER REPORT") where
  sources := [⟨"38.423", "9.1.3.17"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := handoverReportTable.missing x.ies = [] ∧ handoverReportTable.outside x.ies = [] ∧ handoverReportTable.invalid x.ies = [] ∧ handoverReportTable.misassigned x.criticality = []
  respected := handoverReportExample
  broken := { handoverReportExample with ies := handoverReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverReportComposition.watch : Watch handoverReportComposition where read := sent "HANDOVER REPORT"

/-- An IE with a condition is there when the condition holds and is not there when it does not hold. -/
abbrev handoverReportIesInTheirCase : Rule (MessageSent "HANDOVER REPORT") where
  sources := [⟨"38.423", "9.1.3.17"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.cases handoverReportConditions ≠ []
  demands x := x.withheld handoverReportConditions = [] ∧ x.uncalled handoverReportConditions = []
  respected := handoverReportExample
  broken := { handoverReportExample with ies := [word "Handover Report Type" "HO to wrong cell", num "Handover Cause" 7, num "Source cell CGI" 7, num "Target cell CGI" 7], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverReportIesInTheirCase.watch : Watch handoverReportIesInTheirCase where read := sent "HANDOVER REPORT"

/-- What the message says is so for its sender. -/
abbrev handoverReportSaysWhatIsSo : Rule (MessageSent "HANDOVER REPORT") where
  sources := [⟨"38.423", "9.1.3.17"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said handoverReportMeanings ≠ []
  demands x := ∀ s ∈ x.said handoverReportMeanings, s.2 = s.1
  respected := handoverReportExample
  broken := { handoverReportExample with facts := [{ what := "the sender reports the failure of a handover, or another critical problem of mobility", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverReportSaysWhatIsSo.watch : Watch handoverReportSaysWhatIsSo where read := sent "HANDOVER REPORT"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev handoverReportUse : Rule (Handled "HANDOVER REPORT") where
  sources := [⟨"38.423", "9.1.3.17"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.due handoverReportDuties ≠ []
  demands x := ∀ yes ∈ x.due handoverReportDuties, x.deed.yes = yes
  respected := ⟨[word "Handover Report Type" "Too Late CHO with candidate SCG", num "Handover Cause" 7, num "Source cell CGI" 7, num "Target cell CGI" 7], { what := "uses the IE", yes := false, ie := ["Handover Cause"] }⟩
  broken := ⟨[word "Handover Report Type" "Too Late CHO with candidate SCG", num "Handover Cause" 7, num "Source cell CGI" 7, num "Target cell CGI" 7], { what := "uses the IE", ie := ["Handover Cause"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverReportUse.watch : Watch handoverReportUse where read := handled "HANDOVER REPORT"

/-! ## 9.1.3.18 RESOURCE STATUS REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusRequestPassage : Rule (BetweenRoles "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.423", "9.1.3.18"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestPassage.watch : Watch resourceStatusRequestPassage where read := passages "RESOURCE STATUS REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusRequestComposition : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.423", "9.1.3.18"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := resourceStatusRequestTable.missing x.ies = [] ∧ resourceStatusRequestTable.outside x.ies = [] ∧ resourceStatusRequestTable.invalid x.ies = [] ∧ resourceStatusRequestTable.misassigned x.criticality = []
  respected := resourceStatusRequestExample
  broken := { resourceStatusRequestExample with ies := resourceStatusRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestComposition.watch : Watch resourceStatusRequestComposition where read := sent "RESOURCE STATUS REQUEST"

/-- An IE with a condition is there when the condition holds and is not there when it does not hold. -/
abbrev resourceStatusRequestIesInTheirCase : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.423", "9.1.3.18"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.cases resourceStatusRequestConditions ≠ []
  demands x := x.withheld resourceStatusRequestConditions = [] ∧ x.uncalled resourceStatusRequestConditions = []
  respected := resourceStatusRequestExample
  broken := { resourceStatusRequestExample with ies := [num "NG-RAN node1 Measurement ID" 1, word "Registration Request" "stop"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestIesInTheirCase.watch : Watch resourceStatusRequestIesInTheirCase where read := sent "RESOURCE STATUS REQUEST"

/-- What the message says is so for its sender. -/
abbrev resourceStatusRequestSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.423", "9.1.3.18"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said resourceStatusRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusRequestMeanings, s.2 = s.1
  respected := resourceStatusRequestExample
  broken := { resourceStatusRequestExample with facts := [{ what := "the measurement of this message is to start, with the parameters that it gives", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestSaysWhatIsSo.watch : Watch resourceStatusRequestSaysWhatIsSo where read := sent "RESOURCE STATUS REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev resourceStatusRequestUse : Rule (Handled "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.423", "9.1.3.18"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.due resourceStatusRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due resourceStatusRequestDuties, x.deed.yes = yes
  respected := ⟨[num "NG-RAN node1 Measurement ID" 1, word "Registration Request" "start", word "Report Characteristics" "10000000000000000000000000000000"], { what := "takes account of a bit after the sixth one", yes := false, ie := ["Report Characteristics"] }⟩
  broken := ⟨[num "NG-RAN node1 Measurement ID" 1, word "Registration Request" "start", word "Report Characteristics" "10000000000000000000000000000000"], { what := "takes account of a bit after the sixth one", ie := ["Report Characteristics"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestUse.watch : Watch resourceStatusRequestUse where read := handled "RESOURCE STATUS REQUEST"

/-! ## 9.1.3.19 RESOURCE STATUS RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusResponsePassage : Rule (BetweenRoles "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.423", "9.1.3.19"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponsePassage.watch : Watch resourceStatusResponsePassage where read := passages "RESOURCE STATUS RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusResponseComposition : Rule (MessageSent "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.423", "9.1.3.19"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := resourceStatusResponseTable.missing x.ies = [] ∧ resourceStatusResponseTable.outside x.ies = [] ∧ resourceStatusResponseTable.invalid x.ies = [] ∧ resourceStatusResponseTable.misassigned x.criticality = []
  respected := resourceStatusResponseExample
  broken := { resourceStatusResponseExample with ies := resourceStatusResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponseComposition.watch : Watch resourceStatusResponseComposition where read := sent "RESOURCE STATUS RESPONSE"

/-- What the message says is so for its sender. -/
abbrev resourceStatusResponseSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.423", "9.1.3.19"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said resourceStatusResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusResponseMeanings, s.2 = s.1
  respected := resourceStatusResponseExample
  broken := { resourceStatusResponseExample with facts := [{ what := "the measurement has started with success for all the measurement objects that it includes", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponseSaysWhatIsSo.watch : Watch resourceStatusResponseSaysWhatIsSo where read := sent "RESOURCE STATUS RESPONSE"

/-- This message is sent for a request that the other node sent, RESOURCE STATUS REQUEST, and that nothing has answered yet. -/
abbrev resourceStatusResponseAnswers : Rule (Reply "RESOURCE STATUS RESPONSE") where
  sources := [⟨"38.423", "9.1.3.19"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "RESOURCE STATUS REQUEST" ∈ x.asked
  respected := ⟨["RESOURCE STATUS REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusResponseAnswers.watch : Watch resourceStatusResponseAnswers where read := answers "RESOURCE STATUS RESPONSE" ["RESOURCE STATUS REQUEST"] ["RESOURCE STATUS RESPONSE", "RESOURCE STATUS FAILURE"]

/-! ## 9.1.3.20 RESOURCE STATUS FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusFailurePassage : Rule (BetweenRoles "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.423", "9.1.3.20"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailurePassage.watch : Watch resourceStatusFailurePassage where read := passages "RESOURCE STATUS FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusFailureComposition : Rule (MessageSent "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.423", "9.1.3.20"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := resourceStatusFailureTable.missing x.ies = [] ∧ resourceStatusFailureTable.outside x.ies = [] ∧ resourceStatusFailureTable.invalid x.ies = [] ∧ resourceStatusFailureTable.misassigned x.criticality = []
  respected := resourceStatusFailureExample
  broken := { resourceStatusFailureExample with ies := resourceStatusFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailureComposition.watch : Watch resourceStatusFailureComposition where read := sent "RESOURCE STATUS FAILURE"

/-- What the message says is so for its sender. -/
abbrev resourceStatusFailureSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.423", "9.1.3.20"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said resourceStatusFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusFailureMeanings, s.2 = s.1
  respected := resourceStatusFailureExample
  broken := { resourceStatusFailureExample with facts := [{ what := "the measurement cannot start for any measurement object that was asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailureSaysWhatIsSo.watch : Watch resourceStatusFailureSaysWhatIsSo where read := sent "RESOURCE STATUS FAILURE"

/-- This message is sent for a request that the other node sent, RESOURCE STATUS REQUEST, and that nothing has answered yet. -/
abbrev resourceStatusFailureAnswers : Rule (Reply "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.423", "9.1.3.20"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "RESOURCE STATUS REQUEST" ∈ x.asked
  respected := ⟨["RESOURCE STATUS REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailureAnswers.watch : Watch resourceStatusFailureAnswers where read := answers "RESOURCE STATUS FAILURE" ["RESOURCE STATUS REQUEST"] ["RESOURCE STATUS RESPONSE", "RESOURCE STATUS FAILURE"]

/-! ## 9.1.3.21 RESOURCE STATUS UPDATE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev resourceStatusUpdatePassage : Rule (BetweenRoles "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.423", "9.1.3.21"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdatePassage.watch : Watch resourceStatusUpdatePassage where read := passages "RESOURCE STATUS UPDATE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev resourceStatusUpdateComposition : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.423", "9.1.3.21"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := resourceStatusUpdateTable.missing x.ies = [] ∧ resourceStatusUpdateTable.outside x.ies = [] ∧ resourceStatusUpdateTable.invalid x.ies = [] ∧ resourceStatusUpdateTable.misassigned x.criticality = []
  respected := resourceStatusUpdateExample
  broken := { resourceStatusUpdateExample with ies := resourceStatusUpdateExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateComposition.watch : Watch resourceStatusUpdateComposition where read := sent "RESOURCE STATUS UPDATE"

/-- What the message says is so for its sender. -/
abbrev resourceStatusUpdateSaysWhatIsSo : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.423", "9.1.3.21"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said resourceStatusUpdateMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceStatusUpdateMeanings, s.2 = s.1
  respected := resourceStatusUpdateExample
  broken := { resourceStatusUpdateExample with facts := [{ what := "these are results of the measurements that were asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateSaysWhatIsSo.watch : Watch resourceStatusUpdateSaysWhatIsSo where read := sent "RESOURCE STATUS UPDATE"

/-! ## 9.1.3.22 MOBILITY CHANGE REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev mobilityChangeRequestPassage : Rule (BetweenRoles "MOBILITY CHANGE REQUEST") where
  sources := [⟨"38.423", "9.1.3.22"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeRequestPassage.watch : Watch mobilityChangeRequestPassage where read := passages "MOBILITY CHANGE REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev mobilityChangeRequestComposition : Rule (MessageSent "MOBILITY CHANGE REQUEST") where
  sources := [⟨"38.423", "9.1.3.22"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := mobilityChangeRequestTable.missing x.ies = [] ∧ mobilityChangeRequestTable.outside x.ies = [] ∧ mobilityChangeRequestTable.invalid x.ies = [] ∧ mobilityChangeRequestTable.misassigned x.criticality = []
  respected := mobilityChangeRequestExample
  broken := { mobilityChangeRequestExample with ies := mobilityChangeRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeRequestComposition.watch : Watch mobilityChangeRequestComposition where read := sent "MOBILITY CHANGE REQUEST"

/-- What the message says is so for its sender. -/
abbrev mobilityChangeRequestSaysWhatIsSo : Rule (MessageSent "MOBILITY CHANGE REQUEST") where
  sources := [⟨"38.423", "9.1.3.22"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said mobilityChangeRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said mobilityChangeRequestMeanings, s.2 = s.1
  respected := mobilityChangeRequestExample
  broken := { mobilityChangeRequestExample with facts := [{ what := "the sender starts an adaptation of mobility parameters", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeRequestSaysWhatIsSo.watch : Watch mobilityChangeRequestSaysWhatIsSo where read := sent "MOBILITY CHANGE REQUEST"

/-! ## 9.1.3.23 MOBILITY CHANGE ACKNOWLEDGE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev mobilityChangeAcknowledgePassage : Rule (BetweenRoles "MOBILITY CHANGE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.23"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeAcknowledgePassage.watch : Watch mobilityChangeAcknowledgePassage where read := passages "MOBILITY CHANGE ACKNOWLEDGE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev mobilityChangeAcknowledgeComposition : Rule (MessageSent "MOBILITY CHANGE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.23"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := mobilityChangeAcknowledgeTable.missing x.ies = [] ∧ mobilityChangeAcknowledgeTable.outside x.ies = [] ∧ mobilityChangeAcknowledgeTable.invalid x.ies = [] ∧ mobilityChangeAcknowledgeTable.misassigned x.criticality = []
  respected := mobilityChangeAcknowledgeExample
  broken := { mobilityChangeAcknowledgeExample with ies := mobilityChangeAcknowledgeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeAcknowledgeComposition.watch : Watch mobilityChangeAcknowledgeComposition where read := sent "MOBILITY CHANGE ACKNOWLEDGE"

/-- What the message says is so for its sender. -/
abbrev mobilityChangeAcknowledgeSaysWhatIsSo : Rule (MessageSent "MOBILITY CHANGE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.23"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said mobilityChangeAcknowledgeMeanings ≠ []
  demands x := ∀ s ∈ x.said mobilityChangeAcknowledgeMeanings, s.2 = s.1
  respected := mobilityChangeAcknowledgeExample
  broken := { mobilityChangeAcknowledgeExample with facts := [{ what := "the mobility parameters that NG-RAN node1 proposed are accepted", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeAcknowledgeSaysWhatIsSo.watch : Watch mobilityChangeAcknowledgeSaysWhatIsSo where read := sent "MOBILITY CHANGE ACKNOWLEDGE"

/-- This message is sent for a request that the other node sent, MOBILITY CHANGE REQUEST, and that nothing has answered yet. -/
abbrev mobilityChangeAcknowledgeAnswers : Rule (Reply "MOBILITY CHANGE ACKNOWLEDGE") where
  sources := [⟨"38.423", "9.1.3.23"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "MOBILITY CHANGE REQUEST" ∈ x.asked
  respected := ⟨["MOBILITY CHANGE REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeAcknowledgeAnswers.watch : Watch mobilityChangeAcknowledgeAnswers where read := answers "MOBILITY CHANGE ACKNOWLEDGE" ["MOBILITY CHANGE REQUEST"] ["MOBILITY CHANGE ACKNOWLEDGE", "MOBILITY CHANGE FAILURE"]

/-! ## 9.1.3.24 MOBILITY CHANGE FAILURE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev mobilityChangeFailurePassage : Rule (BetweenRoles "MOBILITY CHANGE FAILURE") where
  sources := [⟨"38.423", "9.1.3.24"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node2", receiver := "NG-RAN node1" }] = true
  respected := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node1"] }
  broken := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeFailurePassage.watch : Watch mobilityChangeFailurePassage where read := passages "MOBILITY CHANGE FAILURE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev mobilityChangeFailureComposition : Rule (MessageSent "MOBILITY CHANGE FAILURE") where
  sources := [⟨"38.423", "9.1.3.24"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := mobilityChangeFailureTable.missing x.ies = [] ∧ mobilityChangeFailureTable.outside x.ies = [] ∧ mobilityChangeFailureTable.invalid x.ies = [] ∧ mobilityChangeFailureTable.misassigned x.criticality = []
  respected := mobilityChangeFailureExample
  broken := { mobilityChangeFailureExample with ies := mobilityChangeFailureExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeFailureComposition.watch : Watch mobilityChangeFailureComposition where read := sent "MOBILITY CHANGE FAILURE"

/-- What the message says is so for its sender. -/
abbrev mobilityChangeFailureSaysWhatIsSo : Rule (MessageSent "MOBILITY CHANGE FAILURE") where
  sources := [⟨"38.423", "9.1.3.24"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies x := x.said mobilityChangeFailureMeanings ≠ []
  demands x := ∀ s ∈ x.said mobilityChangeFailureMeanings, s.2 = s.1
  respected := mobilityChangeFailureExample
  broken := { mobilityChangeFailureExample with facts := [{ what := "the mobility parameters that NG-RAN node1 proposed are refused", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeFailureSaysWhatIsSo.watch : Watch mobilityChangeFailureSaysWhatIsSo where read := sent "MOBILITY CHANGE FAILURE"

/-- This message is sent for a request that the other node sent, MOBILITY CHANGE REQUEST, and that nothing has answered yet. -/
abbrev mobilityChangeFailureAnswers : Rule (Reply "MOBILITY CHANGE FAILURE") where
  sources := [⟨"38.423", "9.1.3.24"⟩]
  strength := .must
  actors := ["NG-RAN node2"]
  applies _ := True
  demands x := "MOBILITY CHANGE REQUEST" ∈ x.asked
  respected := ⟨["MOBILITY CHANGE REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityChangeFailureAnswers.watch : Watch mobilityChangeFailureAnswers where read := answers "MOBILITY CHANGE FAILURE" ["MOBILITY CHANGE REQUEST"] ["MOBILITY CHANGE ACKNOWLEDGE", "MOBILITY CHANGE FAILURE"]

/-! ## 9.1.3.25 ACCESS AND MOBILITY INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev accessAndMobilityIndicationPassage : Rule (BetweenRoles "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.423", "9.1.3.25"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationPassage.watch : Watch accessAndMobilityIndicationPassage where read := passages "ACCESS AND MOBILITY INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev accessAndMobilityIndicationComposition : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.423", "9.1.3.25"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := accessAndMobilityIndicationTable.missing x.ies = [] ∧ accessAndMobilityIndicationTable.outside x.ies = [] ∧ accessAndMobilityIndicationTable.invalid x.ies = [] ∧ accessAndMobilityIndicationTable.misassigned x.criticality = []
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with ies := [list "RA Report" [[raw "RA Report Container" [1]]], list "RA Report" [[raw "RA Report Container" [1]]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationComposition.watch : Watch accessAndMobilityIndicationComposition where read := sent "ACCESS AND MOBILITY INDICATION"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev accessAndMobilityIndicationContentAsSaid : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.423", "9.1.3.25"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.filled accessAndMobilityIndicationContents ≠ []
  demands x := x.misfilled accessAndMobilityIndicationContents = []
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with ies := [list "RA Report" [[group "RA Report Container" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationContentAsSaid.watch : Watch accessAndMobilityIndicationContentAsSaid where read := sent "ACCESS AND MOBILITY INDICATION"

/-- What the message says is so for its sender. -/
abbrev accessAndMobilityIndicationSaysWhatIsSo : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.423", "9.1.3.25"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said accessAndMobilityIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said accessAndMobilityIndicationMeanings, s.2 = s.1
  respected := accessAndMobilityIndicationExample
  broken := { accessAndMobilityIndicationExample with facts := [{ what := "this is information on access and mobility", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationSaysWhatIsSo.watch : Watch accessAndMobilityIndicationSaysWhatIsSo where read := sent "ACCESS AND MOBILITY INDICATION"

end FiveG.Xnap
