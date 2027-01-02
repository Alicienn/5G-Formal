import FiveG.Xnap.DualConnectivityReportsTables

/-! XnAP, notifications, coordination of cells, traces and reports of dual connectivity: the rules of 38.423 9.1.2.21 to 9.1.2.32. For each message: who sends it to whom; its table; what the message says; then, where the clause says it, when an IE is there, what an IE contains, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.1.2.21 NOTIFICATION CONTROL INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev notificationControlIndicationPassage : Rule (BetweenRoles "NOTIFICATION CONTROL INDICATION") where
  sources := [⟨"38.423", "9.1.2.21"⟩]
  strength := .must
  actors := ["S-NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }, { sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationControlIndicationPassage.watch : Watch notificationControlIndicationPassage where read := passages "NOTIFICATION CONTROL INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev notificationControlIndicationComposition : Rule (MessageSent "NOTIFICATION CONTROL INDICATION") where
  sources := [⟨"38.423", "9.1.2.21"⟩]
  strength := .must
  actors := ["S-NG-RAN node", "M-NG-RAN node"]
  applies _ := True
  demands x := notificationControlIndicationTable.missing x.ies = [] ∧ notificationControlIndicationTable.outside x.ies = [] ∧ notificationControlIndicationTable.invalid x.ies = [] ∧ notificationControlIndicationTable.misassigned x.criticality = []
  respected := notificationControlIndicationExample
  broken := { notificationControlIndicationExample with ies := notificationControlIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationControlIndicationComposition.watch : Watch notificationControlIndicationComposition where read := sent "NOTIFICATION CONTROL INDICATION"

/-- What the message says is so for its sender. -/
abbrev notificationControlIndicationSaysWhatIsSo : Rule (MessageSent "NOTIFICATION CONTROL INDICATION") where
  sources := [⟨"38.423", "9.1.2.21"⟩]
  strength := .must
  actors := ["S-NG-RAN node", "M-NG-RAN node"]
  applies x := x.said notificationControlIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said notificationControlIndicationMeanings, s.2 = s.1
  respected := notificationControlIndicationExample
  broken := { notificationControlIndicationExample with facts := [{ what := "the QoS requirements of established GBR QoS flows of the UE, for which notification control was asked, are not fulfilled any more or are fulfilled again", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationControlIndicationSaysWhatIsSo.watch : Watch notificationControlIndicationSaysWhatIsSo where read := sent "NOTIFICATION CONTROL INDICATION"

/-! ## 9.1.2.22 ACTIVITY NOTIFICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev activityNotificationPassage : Rule (BetweenRoles "ACTIVITY NOTIFICATION") where
  sources := [⟨"38.423", "9.1.2.22"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := x.follows [{ sender := "NG-RAN node1", receiver := "NG-RAN node2" }] = true
  respected := { sender := ["NG-RAN node1"], receiver := ["NG-RAN node2"] }
  broken := { sender := ["NG-RAN node2"], receiver := ["NG-RAN node2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activityNotificationPassage.watch : Watch activityNotificationPassage where read := passages "ACTIVITY NOTIFICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev activityNotificationComposition : Rule (MessageSent "ACTIVITY NOTIFICATION") where
  sources := [⟨"38.423", "9.1.2.22"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies _ := True
  demands x := activityNotificationTable.missing x.ies = [] ∧ activityNotificationTable.outside x.ies = [] ∧ activityNotificationTable.invalid x.ies = [] ∧ activityNotificationTable.misassigned x.criticality = []
  respected := activityNotificationExample
  broken := { activityNotificationExample with ies := activityNotificationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activityNotificationComposition.watch : Watch activityNotificationComposition where read := sent "ACTIVITY NOTIFICATION"

/-- What the message says is so for its sender. -/
abbrev activityNotificationSaysWhatIsSo : Rule (MessageSent "ACTIVITY NOTIFICATION") where
  sources := [⟨"38.423", "9.1.2.22"⟩]
  strength := .must
  actors := ["NG-RAN node1"]
  applies x := x.said activityNotificationMeanings ≠ []
  demands x := ∀ s ∈ x.said activityNotificationMeanings, s.2 = s.1
  respected := activityNotificationExample
  broken := { activityNotificationExample with facts := [{ what := "the sender notifies something of QoS flows or PDU sessions, one or more, that the UE has already", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activityNotificationSaysWhatIsSo.watch : Watch activityNotificationSaysWhatIsSo where read := sent "ACTIVITY NOTIFICATION"

/-! ## 9.1.2.23 E-UTRA - NR CELL RESOURCE COORDINATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eutraNrCellResourceCoordinationRequestPassage : Rule (BetweenRoles "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.23"⟩]
  strength := .must
  actors := ["ng-eNB", "gNB"]
  applies _ := True
  demands x := x.follows [{ sender := "ng-eNB", receiver := "gNB" }, { sender := "gNB", receiver := "ng-eNB" }] = true
  respected := { sender := ["ng-eNB"], receiver := ["gNB"] }
  broken := { sender := ["gNB"], receiver := ["gNB"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraNrCellResourceCoordinationRequestPassage.watch : Watch eutraNrCellResourceCoordinationRequestPassage where read := passages "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eutraNrCellResourceCoordinationRequestComposition : Rule (MessageSent "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.23"⟩]
  strength := .must
  actors := ["ng-eNB", "gNB"]
  applies _ := True
  demands x := eutraNrCellResourceCoordinationRequestTable.missing x.ies = [] ∧ eutraNrCellResourceCoordinationRequestTable.outside x.ies = [] ∧ eutraNrCellResourceCoordinationRequestTable.invalid x.ies = [] ∧ eutraNrCellResourceCoordinationRequestTable.misassigned x.criticality = []
  respected := eutraNrCellResourceCoordinationRequestExample
  broken := { eutraNrCellResourceCoordinationRequestExample with ies := eutraNrCellResourceCoordinationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraNrCellResourceCoordinationRequestComposition.watch : Watch eutraNrCellResourceCoordinationRequestComposition where read := sent "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev eutraNrCellResourceCoordinationRequestSaysWhatIsSo : Rule (MessageSent "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.423", "9.1.2.23"⟩]
  strength := .must
  actors := ["ng-eNB", "gNB"]
  applies x := x.said eutraNrCellResourceCoordinationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said eutraNrCellResourceCoordinationRequestMeanings, s.2 = s.1
  respected := eutraNrCellResourceCoordinationRequestExample
  broken := { eutraNrCellResourceCoordinationRequestExample with facts := [{ what := "this is the allocation of resources for data traffic that the sender desires, so that E-UTRA and NR cells are coordinated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraNrCellResourceCoordinationRequestSaysWhatIsSo.watch : Watch eutraNrCellResourceCoordinationRequestSaysWhatIsSo where read := sent "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST"

/-! ## 9.1.2.24 E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev eutraNrCellResourceCoordinationResponsePassage : Rule (BetweenRoles "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.2.24"⟩]
  strength := .must
  actors := ["ng-eNB", "gNB"]
  applies _ := True
  demands x := x.follows [{ sender := "ng-eNB", receiver := "gNB" }, { sender := "gNB", receiver := "ng-eNB" }] = true
  respected := { sender := ["ng-eNB"], receiver := ["gNB"] }
  broken := { sender := ["gNB"], receiver := ["gNB"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraNrCellResourceCoordinationResponsePassage.watch : Watch eutraNrCellResourceCoordinationResponsePassage where read := passages "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev eutraNrCellResourceCoordinationResponseComposition : Rule (MessageSent "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.2.24"⟩]
  strength := .must
  actors := ["ng-eNB", "gNB"]
  applies _ := True
  demands x := eutraNrCellResourceCoordinationResponseTable.missing x.ies = [] ∧ eutraNrCellResourceCoordinationResponseTable.outside x.ies = [] ∧ eutraNrCellResourceCoordinationResponseTable.invalid x.ies = [] ∧ eutraNrCellResourceCoordinationResponseTable.misassigned x.criticality = []
  respected := eutraNrCellResourceCoordinationResponseExample
  broken := { eutraNrCellResourceCoordinationResponseExample with ies := eutraNrCellResourceCoordinationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraNrCellResourceCoordinationResponseComposition.watch : Watch eutraNrCellResourceCoordinationResponseComposition where read := sent "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE"

/-- What the message says is so for its sender. -/
abbrev eutraNrCellResourceCoordinationResponseSaysWhatIsSo : Rule (MessageSent "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.2.24"⟩]
  strength := .must
  actors := ["ng-eNB", "gNB"]
  applies x := x.said eutraNrCellResourceCoordinationResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said eutraNrCellResourceCoordinationResponseMeanings, s.2 = s.1
  respected := eutraNrCellResourceCoordinationResponseExample
  broken := { eutraNrCellResourceCoordinationResponseExample with facts := [{ what := "this is the response to the request for the coordination of E-UTRA and NR cells", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraNrCellResourceCoordinationResponseSaysWhatIsSo.watch : Watch eutraNrCellResourceCoordinationResponseSaysWhatIsSo where read := sent "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE"

/-- This message is sent for a request that the other node sent, E-UTRA - NR CELL RESOURCE COORDINATION REQUEST, and that nothing has answered yet. -/
abbrev eutraNrCellResourceCoordinationResponseAnswers : Rule (Reply "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.423", "9.1.2.24"⟩]
  strength := .must
  actors := ["ng-eNB", "gNB"]
  applies _ := True
  demands x := "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" ∈ x.asked
  respected := ⟨["E-UTRA - NR CELL RESOURCE COORDINATION REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutraNrCellResourceCoordinationResponseAnswers.watch : Watch eutraNrCellResourceCoordinationResponseAnswers where read := answers "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE" ["E-UTRA - NR CELL RESOURCE COORDINATION REQUEST"] ["E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE"]

/-! ## 9.1.2.25 SECONDARY RAT DATA USAGE REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev secondaryRatDataUsageReportPassage : Rule (BetweenRoles "SECONDARY RAT DATA USAGE REPORT") where
  sources := [⟨"38.423", "9.1.2.25"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondaryRatDataUsageReportPassage.watch : Watch secondaryRatDataUsageReportPassage where read := passages "SECONDARY RAT DATA USAGE REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev secondaryRatDataUsageReportComposition : Rule (MessageSent "SECONDARY RAT DATA USAGE REPORT") where
  sources := [⟨"38.423", "9.1.2.25"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := secondaryRatDataUsageReportTable.missing x.ies = [] ∧ secondaryRatDataUsageReportTable.outside x.ies = [] ∧ secondaryRatDataUsageReportTable.invalid x.ies = [] ∧ secondaryRatDataUsageReportTable.misassigned x.criticality = []
  respected := secondaryRatDataUsageReportExample
  broken := { secondaryRatDataUsageReportExample with ies := secondaryRatDataUsageReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondaryRatDataUsageReportComposition.watch : Watch secondaryRatDataUsageReportComposition where read := sent "SECONDARY RAT DATA USAGE REPORT"

/-- What the message says is so for its sender. -/
abbrev secondaryRatDataUsageReportSaysWhatIsSo : Rule (MessageSent "SECONDARY RAT DATA USAGE REPORT") where
  sources := [⟨"38.423", "9.1.2.25"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said secondaryRatDataUsageReportMeanings ≠ []
  demands x := ∀ s ∈ x.said secondaryRatDataUsageReportMeanings, s.2 = s.1
  respected := secondaryRatDataUsageReportExample
  broken := { secondaryRatDataUsageReportExample with facts := [{ what := "these are the data volumes of the secondary RAT", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondaryRatDataUsageReportSaysWhatIsSo.watch : Watch secondaryRatDataUsageReportSaysWhatIsSo where read := sent "SECONDARY RAT DATA USAGE REPORT"

/-! ## 9.1.2.26 TRACE START -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev traceStartPassage : Rule (BetweenRoles "TRACE START") where
  sources := [⟨"38.423", "9.1.2.26"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartPassage.watch : Watch traceStartPassage where read := passages "TRACE START"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev traceStartComposition : Rule (MessageSent "TRACE START") where
  sources := [⟨"38.423", "9.1.2.26"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := traceStartTable.missing x.ies = [] ∧ traceStartTable.outside x.ies = [] ∧ traceStartTable.invalid x.ies = [] ∧ traceStartTable.misassigned x.criticality = []
  respected := traceStartExample
  broken := { traceStartExample with ies := traceStartExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartComposition.watch : Watch traceStartComposition where read := sent "TRACE START"

/-- An IE with a condition is there when the condition holds and is not there when it does not hold. -/
abbrev traceStartIesInTheirCase : Rule (MessageSent "TRACE START") where
  sources := [⟨"38.423", "9.1.2.26"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.cases traceStartConditions ≠ []
  demands x := x.withheld traceStartConditions = [] ∧ x.uncalled traceStartConditions = []
  respected := traceStartExample
  broken := { traceStartExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartIesInTheirCase.watch : Watch traceStartIesInTheirCase where read := sent "TRACE START"

/-- What the message says is so for its sender. -/
abbrev traceStartSaysWhatIsSo : Rule (MessageSent "TRACE START") where
  sources := [⟨"38.423", "9.1.2.26"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said traceStartMeanings ≠ []
  demands x := ∀ s ∈ x.said traceStartMeanings, s.2 = s.1
  respected := traceStartExample
  broken := { traceStartExample with facts := [{ what := "the sender starts a trace session for the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartSaysWhatIsSo.watch : Watch traceStartSaysWhatIsSo where read := sent "TRACE START"

/-! ## 9.1.2.27 DEACTIVATE TRACE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev deactivateTracePassage : Rule (BetweenRoles "DEACTIVATE TRACE") where
  sources := [⟨"38.423", "9.1.2.27"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTracePassage.watch : Watch deactivateTracePassage where read := passages "DEACTIVATE TRACE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev deactivateTraceComposition : Rule (MessageSent "DEACTIVATE TRACE") where
  sources := [⟨"38.423", "9.1.2.27"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := deactivateTraceTable.missing x.ies = [] ∧ deactivateTraceTable.outside x.ies = [] ∧ deactivateTraceTable.invalid x.ies = [] ∧ deactivateTraceTable.misassigned x.criticality = []
  respected := deactivateTraceExample
  broken := { deactivateTraceExample with ies := deactivateTraceExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTraceComposition.watch : Watch deactivateTraceComposition where read := sent "DEACTIVATE TRACE"

/-- What the message says is so for its sender. -/
abbrev deactivateTraceSaysWhatIsSo : Rule (MessageSent "DEACTIVATE TRACE") where
  sources := [⟨"38.423", "9.1.2.27"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said deactivateTraceMeanings ≠ []
  demands x := ∀ s ∈ x.said deactivateTraceMeanings, s.2 = s.1
  respected := deactivateTraceExample
  broken := { deactivateTraceExample with facts := [{ what := "the sender deactivates a trace session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTraceSaysWhatIsSo.watch : Watch deactivateTraceSaysWhatIsSo where read := sent "DEACTIVATE TRACE"

/-! ## 9.1.2.28 CELL TRAFFIC TRACE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cellTrafficTracePassage : Rule (BetweenRoles "CELL TRAFFIC TRACE") where
  sources := [⟨"38.423", "9.1.2.28"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTracePassage.watch : Watch cellTrafficTracePassage where read := passages "CELL TRAFFIC TRACE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cellTrafficTraceComposition : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.423", "9.1.2.28"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := cellTrafficTraceTable.missing x.ies = [] ∧ cellTrafficTraceTable.outside x.ies = [] ∧ cellTrafficTraceTable.invalid x.ies = [] ∧ cellTrafficTraceTable.misassigned x.criticality = []
  respected := cellTrafficTraceExample
  broken := { cellTrafficTraceExample with ies := cellTrafficTraceExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceComposition.watch : Watch cellTrafficTraceComposition where read := sent "CELL TRAFFIC TRACE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev cellTrafficTraceContentAsSaid : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.423", "9.1.2.28"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.filled cellTrafficTraceContents ≠ []
  demands x := x.misfilled cellTrafficTraceContents = []
  respected := cellTrafficTraceExample
  broken := { cellTrafficTraceExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, word "Privacy Indicator" "logged MDT"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceContentAsSaid.watch : Watch cellTrafficTraceContentAsSaid where read := sent "CELL TRAFFIC TRACE"

/-- What the message says is so for its sender. -/
abbrev cellTrafficTraceSaysWhatIsSo : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.423", "9.1.2.28"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said cellTrafficTraceMeanings ≠ []
  demands x := ∀ s ∈ x.said cellTrafficTraceMeanings, s.2 = s.1
  respected := cellTrafficTraceExample
  broken := { cellTrafficTraceExample with facts := [{ what := "this is the information of a trace", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceSaysWhatIsSo.watch : Watch cellTrafficTraceSaysWhatIsSo where read := sent "CELL TRAFFIC TRACE"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev cellTrafficTraceUse : Rule (Handled "CELL TRAFFIC TRACE") where
  sources := [⟨"38.423", "9.1.2.28"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.due cellTrafficTraceDuties ≠ []
  demands x := ∀ yes ∈ x.due cellTrafficTraceDuties, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7], { what := "uses the URI in the place of the Trace Collection Entity IP Address", ie := ["Trace Collection Entity URI"] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7], { what := "uses the URI in the place of the Trace Collection Entity IP Address", yes := false, ie := ["Trace Collection Entity URI"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceUse.watch : Watch cellTrafficTraceUse where read := handled "CELL TRAFFIC TRACE"

/-- What the receiver should do with an IE, or should not do. -/
abbrev cellTrafficTraceUseAdvised : Rule (Handled "CELL TRAFFIC TRACE") where
  sources := [⟨"38.423", "9.1.2.28"⟩]
  strength := .should
  actors := ["M-NG-RAN node"]
  applies x := x.due cellTrafficTraceAdvice ≠ []
  demands x := ∀ yes ∈ x.due cellTrafficTraceAdvice, x.deed.yes = yes
  respected := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7], { what := "uses the IE", yes := false, ie := ["Trace Collection Entity IP Address"] }⟩
  broken := ⟨[num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7], { what := "uses the IE", ie := ["Trace Collection Entity IP Address"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceUseAdvised.watch : Watch cellTrafficTraceUseAdvised where read := handled "CELL TRAFFIC TRACE"

/-! ## 9.1.2.29 SCG FAILURE INFORMATION REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev scgFailureInformationReportPassage : Rule (BetweenRoles "SCG FAILURE INFORMATION REPORT") where
  sources := [⟨"38.423", "9.1.2.29"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureInformationReportPassage.watch : Watch scgFailureInformationReportPassage where read := passages "SCG FAILURE INFORMATION REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev scgFailureInformationReportComposition : Rule (MessageSent "SCG FAILURE INFORMATION REPORT") where
  sources := [⟨"38.423", "9.1.2.29"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := scgFailureInformationReportTable.missing x.ies = [] ∧ scgFailureInformationReportTable.outside x.ies = [] ∧ scgFailureInformationReportTable.invalid x.ies = [] ∧ scgFailureInformationReportTable.misassigned x.criticality = []
  respected := scgFailureInformationReportExample
  broken := { scgFailureInformationReportExample with ies := scgFailureInformationReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureInformationReportComposition.watch : Watch scgFailureInformationReportComposition where read := sent "SCG FAILURE INFORMATION REPORT"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev scgFailureInformationReportContentAsSaid : Rule (MessageSent "SCG FAILURE INFORMATION REPORT") where
  sources := [⟨"38.423", "9.1.2.29"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.filled scgFailureInformationReportContents ≠ []
  demands x := x.misfilled scgFailureInformationReportContents = []
  respected := scgFailureInformationReportExample
  broken := { scgFailureInformationReportExample with ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "SCG Failure Report Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureInformationReportContentAsSaid.watch : Watch scgFailureInformationReportContentAsSaid where read := sent "SCG FAILURE INFORMATION REPORT"

/-- What the message says is so for its sender. -/
abbrev scgFailureInformationReportSaysWhatIsSo : Rule (MessageSent "SCG FAILURE INFORMATION REPORT") where
  sources := [⟨"38.423", "9.1.2.29"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said scgFailureInformationReportMeanings ≠ []
  demands x := ∀ s ∈ x.said scgFailureInformationReportMeanings, s.2 = s.1
  respected := scgFailureInformationReportExample
  broken := { scgFailureInformationReportExample with facts := [{ what := "the sender reports the failure of a PSCell change", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureInformationReportSaysWhatIsSo.watch : Watch scgFailureInformationReportSaysWhatIsSo where read := sent "SCG FAILURE INFORMATION REPORT"

/-! ## 9.1.2.30 SCG FAILURE TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev scgFailureTransferPassage : Rule (BetweenRoles "SCG FAILURE TRANSFER") where
  sources := [⟨"38.423", "9.1.2.30"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureTransferPassage.watch : Watch scgFailureTransferPassage where read := passages "SCG FAILURE TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev scgFailureTransferComposition : Rule (MessageSent "SCG FAILURE TRANSFER") where
  sources := [⟨"38.423", "9.1.2.30"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := scgFailureTransferTable.missing x.ies = [] ∧ scgFailureTransferTable.outside x.ies = [] ∧ scgFailureTransferTable.invalid x.ies = [] ∧ scgFailureTransferTable.misassigned x.criticality = []
  respected := scgFailureTransferExample
  broken := { scgFailureTransferExample with ies := scgFailureTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureTransferComposition.watch : Watch scgFailureTransferComposition where read := sent "SCG FAILURE TRANSFER"

/-- What the message says is so for its sender. -/
abbrev scgFailureTransferSaysWhatIsSo : Rule (MessageSent "SCG FAILURE TRANSFER") where
  sources := [⟨"38.423", "9.1.2.30"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said scgFailureTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said scgFailureTransferMeanings, s.2 = s.1
  respected := scgFailureTransferExample
  broken := { scgFailureTransferExample with facts := [{ what := "the root cause of the SCG failure may have occurred in the other nodes", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgFailureTransferSaysWhatIsSo.watch : Watch scgFailureTransferSaysWhatIsSo where read := sent "SCG FAILURE TRANSFER"

/-! ## 9.1.2.31 CONDITIONAL PSCELL CHANGE CANCEL -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev conditionalPscellChangeCancelPassage : Rule (BetweenRoles "CONDITIONAL PSCELL CHANGE CANCEL") where
  sources := [⟨"38.423", "9.1.2.31"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "M-NG-RAN node", receiver := "S-NG-RAN node" }] = true
  respected := { sender := ["M-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  broken := { sender := ["S-NG-RAN node"], receiver := ["S-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalPscellChangeCancelPassage.watch : Watch conditionalPscellChangeCancelPassage where read := passages "CONDITIONAL PSCELL CHANGE CANCEL"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev conditionalPscellChangeCancelComposition : Rule (MessageSent "CONDITIONAL PSCELL CHANGE CANCEL") where
  sources := [⟨"38.423", "9.1.2.31"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies _ := True
  demands x := conditionalPscellChangeCancelTable.missing x.ies = [] ∧ conditionalPscellChangeCancelTable.outside x.ies = [] ∧ conditionalPscellChangeCancelTable.invalid x.ies = [] ∧ conditionalPscellChangeCancelTable.misassigned x.criticality = []
  respected := conditionalPscellChangeCancelExample
  broken := { conditionalPscellChangeCancelExample with ies := conditionalPscellChangeCancelExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalPscellChangeCancelComposition.watch : Watch conditionalPscellChangeCancelComposition where read := sent "CONDITIONAL PSCELL CHANGE CANCEL"

/-- What the message says is so for its sender. -/
abbrev conditionalPscellChangeCancelSaysWhatIsSo : Rule (MessageSent "CONDITIONAL PSCELL CHANGE CANCEL") where
  sources := [⟨"38.423", "9.1.2.31"⟩]
  strength := .must
  actors := ["M-NG-RAN node"]
  applies x := x.said conditionalPscellChangeCancelMeanings ≠ []
  demands x := ∀ s ∈ x.said conditionalPscellChangeCancelMeanings, s.2 = s.1
  respected := conditionalPscellChangeCancelExample
  broken := { conditionalPscellChangeCancelExample with facts := [{ what := "all the PSCells prepared in the target S-NG-RAN node for a conditional PSCell change are cancelled, and the message informs the source S-NG-RAN node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalPscellChangeCancelSaysWhatIsSo.watch : Watch conditionalPscellChangeCancelSaysWhatIsSo where read := sent "CONDITIONAL PSCELL CHANGE CANCEL"

/-! ## 9.1.2.32 RACH INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev rachIndicationPassage : Rule (BetweenRoles "RACH INDICATION") where
  sources := [⟨"38.423", "9.1.2.32"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := x.follows [{ sender := "S-NG-RAN node", receiver := "M-NG-RAN node" }] = true
  respected := { sender := ["S-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  broken := { sender := ["M-NG-RAN node"], receiver := ["M-NG-RAN node"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationPassage.watch : Watch rachIndicationPassage where read := passages "RACH INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev rachIndicationComposition : Rule (MessageSent "RACH INDICATION") where
  sources := [⟨"38.423", "9.1.2.32"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies _ := True
  demands x := rachIndicationTable.missing x.ies = [] ∧ rachIndicationTable.outside x.ies = [] ∧ rachIndicationTable.invalid x.ies = [] ∧ rachIndicationTable.misassigned x.criticality = []
  respected := rachIndicationExample
  broken := { rachIndicationExample with ies := rachIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationComposition.watch : Watch rachIndicationComposition where read := sent "RACH INDICATION"

/-- What the message says is so for its sender. -/
abbrev rachIndicationSaysWhatIsSo : Rule (MessageSent "RACH INDICATION") where
  sources := [⟨"38.423", "9.1.2.32"⟩]
  strength := .must
  actors := ["S-NG-RAN node"]
  applies x := x.said rachIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said rachIndicationMeanings, s.2 = s.1
  respected := rachIndicationExample
  broken := { rachIndicationExample with facts := [{ what := "RA reports, one or more, are available at the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationSaysWhatIsSo.watch : Watch rachIndicationSaysWhatIsSo where read := sent "RACH INDICATION"

end FiveG.Xnap
