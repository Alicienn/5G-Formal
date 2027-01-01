import FiveG.F1ap.RrcTables

/-! F1AP, RRC messages, warnings and system information: the rules of 38.473 9.2.3.1 to 9.2.5.1. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.3.1 INITIAL UL RRC MESSAGE TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev initialUlRrcMessageTransferPassage : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := initialUlRrcMessageTransferExample
  broken := { initialUlRrcMessageTransferExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferPassage.watch : Watch initialUlRrcMessageTransferPassage where read := sent "INITIAL UL RRC MESSAGE TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev initialUlRrcMessageTransferComposition : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := initialUlRrcMessageTransferTable.missing x.ies = [] ∧ initialUlRrcMessageTransferTable.outside x.ies = [] ∧ initialUlRrcMessageTransferTable.invalid x.ies = [] ∧ initialUlRrcMessageTransferTable.misassigned x.criticality = []
  respected := initialUlRrcMessageTransferExample
  broken := { initialUlRrcMessageTransferExample with ies := initialUlRrcMessageTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferComposition.watch : Watch initialUlRrcMessageTransferComposition where read := sent "INITIAL UL RRC MESSAGE TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev initialUlRrcMessageTransferContentAsSaid : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ initialUlRrcMessageTransferContents, c.cases x ≠ []
  demands x := x.misfilled initialUlRrcMessageTransferContents = []
  respected := initialUlRrcMessageTransferExample
  broken := { initialUlRrcMessageTransferExample with ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, group "RRC-Container" [group "something else" []], num "Transaction ID" 7], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferContentAsSaid.watch : Watch initialUlRrcMessageTransferContentAsSaid where read := sent "INITIAL UL RRC MESSAGE TRANSFER"

/-- What the message says is so for its sender. -/
abbrev initialUlRrcMessageTransferSaysWhatIsSo : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said initialUlRrcMessageTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said initialUlRrcMessageTransferMeanings, s.2 = s.1
  respected := initialUlRrcMessageTransferExample
  broken := { initialUlRrcMessageTransferExample with facts := [{ what := "this is the cell where the UE is, by its NG-RAN Cell Global Identifier", yes := false, ie := ["NR CGI"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferSaysWhatIsSo.watch : Watch initialUlRrcMessageTransferSaysWhatIsSo where read := sent "INITIAL UL RRC MESSAGE TRANSFER"

/-! ## 9.2.3.2 DL RRC MESSAGE TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev dlRrcMessageTransferPassage : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := dlRrcMessageTransferExample
  broken := { dlRrcMessageTransferExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferPassage.watch : Watch dlRrcMessageTransferPassage where read := sent "DL RRC MESSAGE TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev dlRrcMessageTransferComposition : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := dlRrcMessageTransferTable.missing x.ies = [] ∧ dlRrcMessageTransferTable.outside x.ies = [] ∧ dlRrcMessageTransferTable.invalid x.ies = [] ∧ dlRrcMessageTransferTable.misassigned x.criticality = []
  respected := dlRrcMessageTransferExample
  broken := { dlRrcMessageTransferExample with ies := dlRrcMessageTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferComposition.watch : Watch dlRrcMessageTransferComposition where read := sent "DL RRC MESSAGE TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev dlRrcMessageTransferContentAsSaid : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ dlRrcMessageTransferContents, c.cases x ≠ []
  demands x := x.misfilled dlRrcMessageTransferContents = []
  respected := dlRrcMessageTransferExample
  broken := { dlRrcMessageTransferExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, group "RRC-Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferContentAsSaid.watch : Watch dlRrcMessageTransferContentAsSaid where read := sent "DL RRC MESSAGE TRANSFER"

/-- What the message says is so for its sender. -/
abbrev dlRrcMessageTransferSaysWhatIsSo : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said dlRrcMessageTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said dlRrcMessageTransferMeanings, s.2 = s.1
  respected := dlRrcMessageTransferExample
  broken := { dlRrcMessageTransferExample with facts := [{ what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", yes := false, ie := ["RRC-Container"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferSaysWhatIsSo.watch : Watch dlRrcMessageTransferSaysWhatIsSo where read := sent "DL RRC MESSAGE TRANSFER"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev dlRrcMessageTransferUse : Rule (Handled "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due dlRrcMessageTransferDuties ≠ []
  demands x := ∀ yes ∈ x.due dlRrcMessageTransferDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", dlRrcMessageTransferExample.ies, { what := "uses the IE", yes := false, ie := ["PLMN Assistance Info for Network Sharing"] }⟩
  broken := ⟨"gNB-DU", dlRrcMessageTransferExample.ies, { what := "uses the IE", ie := ["PLMN Assistance Info for Network Sharing"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferUse.watch : Watch dlRrcMessageTransferUse where read := handled "DL RRC MESSAGE TRANSFER"

/-! ## 9.2.3.3 UL RRC MESSAGE TRANSFER -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ulRrcMessageTransferPassage : Rule (MessageSent "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ulRrcMessageTransferExample
  broken := { ulRrcMessageTransferExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferPassage.watch : Watch ulRrcMessageTransferPassage where read := sent "UL RRC MESSAGE TRANSFER"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ulRrcMessageTransferComposition : Rule (MessageSent "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ulRrcMessageTransferTable.missing x.ies = [] ∧ ulRrcMessageTransferTable.outside x.ies = [] ∧ ulRrcMessageTransferTable.invalid x.ies = [] ∧ ulRrcMessageTransferTable.misassigned x.criticality = []
  respected := ulRrcMessageTransferExample
  broken := { ulRrcMessageTransferExample with ies := ulRrcMessageTransferExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferComposition.watch : Watch ulRrcMessageTransferComposition where read := sent "UL RRC MESSAGE TRANSFER"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev ulRrcMessageTransferContentAsSaid : Rule (MessageSent "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ulRrcMessageTransferContents, c.cases x ≠ []
  demands x := x.misfilled ulRrcMessageTransferContents = []
  respected := ulRrcMessageTransferExample
  broken := { ulRrcMessageTransferExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, group "RRC-Container" [group "something else" []]], facts := [{ what := "the message is for a CG-SDT", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferContentAsSaid.watch : Watch ulRrcMessageTransferContentAsSaid where read := sent "UL RRC MESSAGE TRANSFER"

/-- What the message says is so for its sender. -/
abbrev ulRrcMessageTransferSaysWhatIsSo : Rule (MessageSent "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulRrcMessageTransferMeanings ≠ []
  demands x := ∀ s ∈ x.said ulRrcMessageTransferMeanings, s.2 = s.1
  respected := ulRrcMessageTransferExample
  broken := { ulRrcMessageTransferExample with facts := [{ what := "what it has of a UL-DCCH-Message is encapsulated in a PDCP PDU", yes := false, ie := ["RRC-Container"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferSaysWhatIsSo.watch : Watch ulRrcMessageTransferSaysWhatIsSo where read := sent "UL RRC MESSAGE TRANSFER"

/-! ## 9.2.3.4 RRC DELIVERY REPORT -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev rrcDeliveryReportPassage : Rule (MessageSent "RRC DELIVERY REPORT") where
  sources := [⟨"38.473", "9.2.3.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := rrcDeliveryReportExample
  broken := { rrcDeliveryReportExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryReportPassage.watch : Watch rrcDeliveryReportPassage where read := sent "RRC DELIVERY REPORT"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev rrcDeliveryReportComposition : Rule (MessageSent "RRC DELIVERY REPORT") where
  sources := [⟨"38.473", "9.2.3.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := rrcDeliveryReportTable.missing x.ies = [] ∧ rrcDeliveryReportTable.outside x.ies = [] ∧ rrcDeliveryReportTable.invalid x.ies = [] ∧ rrcDeliveryReportTable.misassigned x.criticality = []
  respected := rrcDeliveryReportExample
  broken := { rrcDeliveryReportExample with ies := rrcDeliveryReportExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryReportComposition.watch : Watch rrcDeliveryReportComposition where read := sent "RRC DELIVERY REPORT"

/-- What the message says is so for its sender. -/
abbrev rrcDeliveryReportSaysWhatIsSo : Rule (MessageSent "RRC DELIVERY REPORT") where
  sources := [⟨"38.473", "9.2.3.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said rrcDeliveryReportMeanings ≠ []
  demands x := ∀ s ∈ x.said rrcDeliveryReportMeanings, s.2 = s.1
  respected := rrcDeliveryReportExample
  broken := { rrcDeliveryReportExample with facts := [{ what := "this is how the delivery of DL RRC messages went", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryReportSaysWhatIsSo.watch : Watch rrcDeliveryReportSaysWhatIsSo where read := sent "RRC DELIVERY REPORT"

/-! ## 9.2.4.1 WRITE-REPLACE WARNING REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev writeReplaceWarningRequestPassage : Rule (MessageSent "WRITE-REPLACE WARNING REQUEST") where
  sources := [⟨"38.473", "9.2.4.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := writeReplaceWarningRequestExample
  broken := { writeReplaceWarningRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestPassage.watch : Watch writeReplaceWarningRequestPassage where read := sent "WRITE-REPLACE WARNING REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev writeReplaceWarningRequestComposition : Rule (MessageSent "WRITE-REPLACE WARNING REQUEST") where
  sources := [⟨"38.473", "9.2.4.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := writeReplaceWarningRequestTable.missing x.ies = [] ∧ writeReplaceWarningRequestTable.outside x.ies = [] ∧ writeReplaceWarningRequestTable.invalid x.ies = [] ∧ writeReplaceWarningRequestTable.misassigned x.criticality = []
  respected := writeReplaceWarningRequestExample
  broken := { writeReplaceWarningRequestExample with ies := writeReplaceWarningRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestComposition.watch : Watch writeReplaceWarningRequestComposition where read := sent "WRITE-REPLACE WARNING REQUEST"

/-- What the message says is so for its sender. -/
abbrev writeReplaceWarningRequestSaysWhatIsSo : Rule (MessageSent "WRITE-REPLACE WARNING REQUEST") where
  sources := [⟨"38.473", "9.2.4.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said writeReplaceWarningRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said writeReplaceWarningRequestMeanings, s.2 = s.1
  respected := writeReplaceWarningRequestExample
  broken := { writeReplaceWarningRequestExample with facts := [{ what := "it has the system information for public warning of TS 38.331", yes := false, ie := ["PWS System Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestSaysWhatIsSo.watch : Watch writeReplaceWarningRequestSaysWhatIsSo where read := sent "WRITE-REPLACE WARNING REQUEST"

/-! ## 9.2.4.2 WRITE-REPLACE WARNING RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev writeReplaceWarningResponsePassage : Rule (MessageSent "WRITE-REPLACE WARNING RESPONSE") where
  sources := [⟨"38.473", "9.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := writeReplaceWarningResponseExample
  broken := { writeReplaceWarningResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningResponsePassage.watch : Watch writeReplaceWarningResponsePassage where read := sent "WRITE-REPLACE WARNING RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev writeReplaceWarningResponseComposition : Rule (MessageSent "WRITE-REPLACE WARNING RESPONSE") where
  sources := [⟨"38.473", "9.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := writeReplaceWarningResponseTable.missing x.ies = [] ∧ writeReplaceWarningResponseTable.outside x.ies = [] ∧ writeReplaceWarningResponseTable.invalid x.ies = [] ∧ writeReplaceWarningResponseTable.misassigned x.criticality = []
  respected := writeReplaceWarningResponseExample
  broken := { writeReplaceWarningResponseExample with ies := writeReplaceWarningResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningResponseComposition.watch : Watch writeReplaceWarningResponseComposition where read := sent "WRITE-REPLACE WARNING RESPONSE"

/-- What the message says is so for its sender. -/
abbrev writeReplaceWarningResponseSaysWhatIsSo : Rule (MessageSent "WRITE-REPLACE WARNING RESPONSE") where
  sources := [⟨"38.473", "9.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said writeReplaceWarningResponseMeanings ≠ []
  demands x := ∀ s ∈ x.said writeReplaceWarningResponseMeanings, s.2 = s.1
  respected := writeReplaceWarningResponseExample
  broken := { writeReplaceWarningResponseExample with facts := [{ what := "the gNB-DU acknowledges the request to start or to overwrite a warning message", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningResponseSaysWhatIsSo.watch : Watch writeReplaceWarningResponseSaysWhatIsSo where read := sent "WRITE-REPLACE WARNING RESPONSE"

/-- This message is sent for a WRITE-REPLACE WARNING REQUEST that the other node sent and that nothing has answered yet. -/
abbrev writeReplaceWarningResponseAnswers : Rule (Reply "WRITE-REPLACE WARNING RESPONSE") where
  sources := [⟨"38.473", "9.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "WRITE-REPLACE WARNING REQUEST" ∈ x.asked
  respected := ⟨["WRITE-REPLACE WARNING REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningResponseAnswers.watch : Watch writeReplaceWarningResponseAnswers where read := answers "WRITE-REPLACE WARNING RESPONSE" ["WRITE-REPLACE WARNING REQUEST"] ["WRITE-REPLACE WARNING RESPONSE"]

/-! ## 9.2.4.3 PWS CANCEL REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pwsCancelRequestPassage : Rule (MessageSent "PWS CANCEL REQUEST") where
  sources := [⟨"38.473", "9.2.4.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pwsCancelRequestExample
  broken := { pwsCancelRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestPassage.watch : Watch pwsCancelRequestPassage where read := sent "PWS CANCEL REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pwsCancelRequestComposition : Rule (MessageSent "PWS CANCEL REQUEST") where
  sources := [⟨"38.473", "9.2.4.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := pwsCancelRequestTable.missing x.ies = [] ∧ pwsCancelRequestTable.outside x.ies = [] ∧ pwsCancelRequestTable.invalid x.ies = [] ∧ pwsCancelRequestTable.misassigned x.criticality = []
  respected := pwsCancelRequestExample
  broken := { pwsCancelRequestExample with ies := pwsCancelRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestComposition.watch : Watch pwsCancelRequestComposition where read := sent "PWS CANCEL REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev pwsCancelRequestUse : Rule (Handled "PWS CANCEL REQUEST") where
  sources := [⟨"38.473", "9.2.4.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due pwsCancelRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due pwsCancelRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", pwsCancelRequestExample.ies, { what := "uses the IE", yes := false, ie := ["Number of Broadcasts Requested"] }⟩
  broken := ⟨"gNB-DU", pwsCancelRequestExample.ies, { what := "uses the IE", ie := ["Number of Broadcasts Requested"] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestUse.watch : Watch pwsCancelRequestUse where read := handled "PWS CANCEL REQUEST"

/-! ## 9.2.4.4 PWS CANCEL RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pwsCancelResponsePassage : Rule (MessageSent "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "9.2.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pwsCancelResponseExample
  broken := { pwsCancelResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponsePassage.watch : Watch pwsCancelResponsePassage where read := sent "PWS CANCEL RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pwsCancelResponseComposition : Rule (MessageSent "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "9.2.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := pwsCancelResponseTable.missing x.ies = [] ∧ pwsCancelResponseTable.outside x.ies = [] ∧ pwsCancelResponseTable.invalid x.ies = [] ∧ pwsCancelResponseTable.misassigned x.criticality = []
  respected := pwsCancelResponseExample
  broken := { pwsCancelResponseExample with ies := pwsCancelResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponseComposition.watch : Watch pwsCancelResponseComposition where read := sent "PWS CANCEL RESPONSE"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev pwsCancelResponseContentAsSaid : Rule (MessageSent "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "9.2.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ pwsCancelResponseContents, c.cases x ≠ []
  demands x := x.misfilled pwsCancelResponseContents = []
  respected := pwsCancelResponseExample
  broken := { pwsCancelResponseExample with ies := [num "Transaction ID" 7, list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 3]]], facts := [{ what := "no valid result is known or available for the cell" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponseContentAsSaid.watch : Watch pwsCancelResponseContentAsSaid where read := sent "PWS CANCEL RESPONSE"

/-- This message is sent for a PWS CANCEL REQUEST that the other node sent and that nothing has answered yet. -/
abbrev pwsCancelResponseAnswers : Rule (Reply "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "9.2.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := "PWS CANCEL REQUEST" ∈ x.asked
  respected := ⟨["PWS CANCEL REQUEST"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponseAnswers.watch : Watch pwsCancelResponseAnswers where read := answers "PWS CANCEL RESPONSE" ["PWS CANCEL REQUEST"] ["PWS CANCEL RESPONSE"]

/-! ## 9.2.4.5 PWS RESTART INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pwsRestartIndicationPassage : Rule (MessageSent "PWS RESTART INDICATION") where
  sources := [⟨"38.473", "9.2.4.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pwsRestartIndicationExample
  broken := { pwsRestartIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartIndicationPassage.watch : Watch pwsRestartIndicationPassage where read := sent "PWS RESTART INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pwsRestartIndicationComposition : Rule (MessageSent "PWS RESTART INDICATION") where
  sources := [⟨"38.473", "9.2.4.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := pwsRestartIndicationTable.missing x.ies = [] ∧ pwsRestartIndicationTable.outside x.ies = [] ∧ pwsRestartIndicationTable.invalid x.ies = [] ∧ pwsRestartIndicationTable.misassigned x.criticality = []
  respected := pwsRestartIndicationExample
  broken := { pwsRestartIndicationExample with ies := pwsRestartIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartIndicationComposition.watch : Watch pwsRestartIndicationComposition where read := sent "PWS RESTART INDICATION"

/-- What the message says is so for its sender. -/
abbrev pwsRestartIndicationSaysWhatIsSo : Rule (MessageSent "PWS RESTART INDICATION") where
  sources := [⟨"38.473", "9.2.4.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pwsRestartIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said pwsRestartIndicationMeanings, s.2 = s.1
  respected := pwsRestartIndicationExample
  broken := { pwsRestartIndicationExample with facts := [{ what := "PWS information for cells of the gNB-DU is available if it is needed", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartIndicationSaysWhatIsSo.watch : Watch pwsRestartIndicationSaysWhatIsSo where read := sent "PWS RESTART INDICATION"

/-! ## 9.2.4.6 PWS FAILURE INDICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev pwsFailureIndicationPassage : Rule (MessageSent "PWS FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.4.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pwsFailureIndicationExample
  broken := { pwsFailureIndicationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsFailureIndicationPassage.watch : Watch pwsFailureIndicationPassage where read := sent "PWS FAILURE INDICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev pwsFailureIndicationComposition : Rule (MessageSent "PWS FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.4.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := pwsFailureIndicationTable.missing x.ies = [] ∧ pwsFailureIndicationTable.outside x.ies = [] ∧ pwsFailureIndicationTable.invalid x.ies = [] ∧ pwsFailureIndicationTable.misassigned x.criticality = []
  respected := pwsFailureIndicationExample
  broken := { pwsFailureIndicationExample with ies := pwsFailureIndicationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsFailureIndicationComposition.watch : Watch pwsFailureIndicationComposition where read := sent "PWS FAILURE INDICATION"

/-- What the message says is so for its sender. -/
abbrev pwsFailureIndicationSaysWhatIsSo : Rule (MessageSent "PWS FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.4.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pwsFailureIndicationMeanings ≠ []
  demands x := ∀ s ∈ x.said pwsFailureIndicationMeanings, s.2 = s.1
  respected := pwsFailureIndicationExample
  broken := { pwsFailureIndicationExample with facts := [{ what := "the PWS operation under way has failed in cells of the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsFailureIndicationSaysWhatIsSo.watch : Watch pwsFailureIndicationSaysWhatIsSo where read := sent "PWS FAILURE INDICATION"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev pwsFailureIndicationUse : Rule (Handled "PWS FAILURE INDICATION") where
  sources := [⟨"38.473", "9.2.4.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due pwsFailureIndicationDuties ≠ []
  demands x := ∀ yes ∈ x.due pwsFailureIndicationDuties, x.deed.yes = yes
  respected := ⟨"gNB-CU", pwsFailureIndicationExample.ies, { what := "uses the IE", yes := false, ie := ["PWS failed NR CGI List", "Number of Broadcasts"], place := [1] }⟩
  broken := ⟨"gNB-CU", pwsFailureIndicationExample.ies, { what := "uses the IE", ie := ["PWS failed NR CGI List", "Number of Broadcasts"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsFailureIndicationUse.watch : Watch pwsFailureIndicationUse where read := handled "PWS FAILURE INDICATION"

/-! ## 9.2.5.1 SYSTEM INFORMATION DELIVERY COMMAND -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev systemInformationDeliveryCommandPassage : Rule (MessageSent "SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.5.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := systemInformationDeliveryCommandExample
  broken := { systemInformationDeliveryCommandExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandPassage.watch : Watch systemInformationDeliveryCommandPassage where read := sent "SYSTEM INFORMATION DELIVERY COMMAND"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev systemInformationDeliveryCommandComposition : Rule (MessageSent "SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.5.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := systemInformationDeliveryCommandTable.missing x.ies = [] ∧ systemInformationDeliveryCommandTable.outside x.ies = [] ∧ systemInformationDeliveryCommandTable.invalid x.ies = [] ∧ systemInformationDeliveryCommandTable.misassigned x.criticality = []
  respected := systemInformationDeliveryCommandExample
  broken := { systemInformationDeliveryCommandExample with ies := systemInformationDeliveryCommandExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandComposition.watch : Watch systemInformationDeliveryCommandComposition where read := sent "SYSTEM INFORMATION DELIVERY COMMAND"

/-- What the message says is so for its sender. -/
abbrev systemInformationDeliveryCommandSaysWhatIsSo : Rule (MessageSent "SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.5.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said systemInformationDeliveryCommandMeanings ≠ []
  demands x := ∀ s ∈ x.said systemInformationDeliveryCommandMeanings, s.2 = s.1
  respected := systemInformationDeliveryCommandExample
  broken := { systemInformationDeliveryCommandExample with facts := [{ what := "this identifies the NR cell", yes := false, ie := ["NR CGI"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandSaysWhatIsSo.watch : Watch systemInformationDeliveryCommandSaysWhatIsSo where read := sent "SYSTEM INFORMATION DELIVERY COMMAND"

end FiveG.F1ap
