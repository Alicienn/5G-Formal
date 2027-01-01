import FiveG.F1ap.ProceduresRrc

/-! F1AP, the transfer of RRC messages and the trace: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def initialUlRrcMessageTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "INITIAL UL RRC MESSAGE TRANSFER", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7] },
  does 2 2 "gNB-CU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "establishes with the gNB-DU the UE-associated logical F1-connection as part of the procedure" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "INITIAL UL RRC MESSAGE TRANSFER", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7] },
  does 4 4 "gNB-CU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "rejects the UE, as one that the gNB-DU cannot serve" },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "INITIAL UL RRC MESSAGE TRANSFER", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7, group "SDT Information" [word "SDT Indicator" "true", word "SDT Assistant Information" "single packet"]] },
  does 6 6 "gNB-CU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "uses it to retrieve the context", ie := ["SDT Information", "SDT Assistant Information"] },
  knows 7 7 "gNB-DU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "this is the cell where the UE is, by its NG-RAN Cell Global Identifier", ie := ["NR CGI"] },
  knows 8 8 "gNB-DU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] },
  knows 9 9 "gNB-DU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "it has at least the configuration of SRB1, and no ReconfigurationWithSync", ie := ["DU to CU RRC Container"] },
  knows 10 10 "gNB-DU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "the UL-DCCH-Message in it includes an RRCSetupComplete message", ie := ["RRC-Container-RRCSetupComplete"] },
  knows 11 11 "gNB-DU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "the gNB-DU can serve the UE", ie := ["DU to CU RRC Container"] },
  knows 12 12 "gNB-DU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "it goes over the signalling that is associated with no UE" },
  knows 13 13 "gNB-DU1" 0 "INITIAL UL RRC MESSAGE TRANSFER" { what := "its CellGroupConfig has the field ReconfigurationWithSync", yes := false, ie := ["DU to CU RRC Container"] },
  sends 14 14 "gNB-DU1" "gNB-CU1" 0 { name := "INITIAL UL RRC MESSAGE TRANSFER", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, group "RRC-Container" [group "UL-CCCH-Message" []], group "DU to CU RRC Container" [group "CellGroupConfig" []], num "Transaction ID" 7, group "RRC-Container-RRCSetupComplete" [group "UL-DCCH-Message" []]] }]
def initialUlRrcMessageTransferProcedureSubject : Subject where
  title := "F1AP: Initial UL RRC Message Transfer"
  members := [⟨initialUlRrcMessageTransferTellsInGeneral.watch⟩, ⟨initialUlRrcMessageTransferPasses.watch⟩, ⟨initialUlRrcMessageTransferHandling.watch⟩, ⟨initialUlRrcMessageTransferHandlingAdvised.watch⟩, ⟨initialUlRrcMessageTransferIncludes.watch⟩, ⟨initialUlRrcMessageTransferTells.watch⟩, ⟨initialUlRrcMessageTransferHandlingAllowed.watch⟩]
  scenario := initialUlRrcMessageTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def dlRrcMessageTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "DL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7] },
  finds 2 2 "gNB-DU1" 1 "DL RRC MESSAGE TRANSFER" { what := "a UE-associated logical F1-connection exists for the UE", ie := ["gNB-DU UE F1AP ID"] },
  does 3 3 "gNB-DU1" 1 "DL RRC MESSAGE TRANSFER" { what := "finds by it the context of the UE that it has stored", ie := ["gNB-DU UE F1AP ID"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "DL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7] },
  finds 5 5 "gNB-DU1" 1 "DL RRC MESSAGE TRANSFER" { what := "a UE-associated logical F1-connection exists for the UE", yes := false },
  does 6 6 "gNB-DU1" 1 "DL RRC MESSAGE TRANSFER" { what := "establishes the UE-associated logical F1-connection" },
  sends 7 7 "gNB-CU1" "gNB-DU1" 1 { name := "DL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]]] },
  does 8 8 "gNB-DU1" 1 "DL RRC MESSAGE TRANSFER" { what := "uses it to manage the radio resources", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] },
  knows 9 9 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
  knows 10 10 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] },
  knows 11 11 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "SRB0 or SRB1 of the Remote UE is mapped to this Uu Relay RLC channel", ie := ["SRB Mapping Info"] },
  knows 12 12 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "this is the index, in SIB1, of the PLMN or of the NPN", ie := ["PLMN Index NR Assistance Info for Network Sharing"] },
  knows 13 13 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "a UE-associated logical F1-connection exists for the UE", ie := ["gNB-DU UE F1AP ID"] },
  knows 14 14 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "the gNB-CU has an old gNB-DU UE F1AP ID of the UE, whose RRC connection is being established again", ie := ["old gNB-DU UE F1AP ID"] },
  knows 15 15 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "the duplication of the SRB is activated", ie := ["Execute Duplication"] },
  knows 16 16 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "the gNB-CU has it", ie := ["PLMN Assistance Info for Network Sharing"] },
  knows 17 17 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "the gNB-CU has it", ie := ["PLMN Index NR Assistance Info for Network Sharing"] },
  sends 18 18 "gNB-CU1" "gNB-DU1" 1 { name := "DL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "old gNB-DU UE F1AP ID" 7, num "SRB ID" 7, word "Execute Duplication" "true", group "RRC-Container" [group "DL-DCCH-Message" []], word "RRC Delivery Status Request" "true", word "UE Context not retrievable" "true", group "Redirected RRC message" [group "UL-CCCH-Message" []], num "SRB Mapping Info" 7, num "PLMN Index NR Assistance Info for Network Sharing" 1] }]
def dlRrcMessageTransferProcedureSubject : Subject where
  title := "F1AP: DL RRC Message Transfer"
  members := [⟨dlRrcMessageTransferSignallingInGeneral.watch⟩, ⟨dlRrcMessageTransferPasses.watch⟩, ⟨dlRrcMessageTransferIncludes.watch⟩, ⟨dlRrcMessageTransferHandlingAdvised.watch⟩, ⟨dlRrcMessageTransferHandling.watch⟩, ⟨dlRrcMessageTransferHandlingAllowed.watch⟩, ⟨dlRrcMessageTransferMayInclude.watch⟩]
  scenario := dlRrcMessageTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def ulRrcMessageTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "UL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, num "Selected PLMN ID" 7] },
  does 2 2 "gNB-CU1" 1 "UL RRC MESSAGE TRANSFER" { what := "uses it as TS 38.401 says", ie := ["Selected PLMN ID"] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "UL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, num "New gNB-DU UE F1AP ID" 7] },
  finds 4 4 "gNB-CU1" 1 "UL RRC MESSAGE TRANSFER" { what := "supports it", ie := ["New gNB-DU UE F1AP ID"] },
  does 5 5 "gNB-CU1" 1 "UL RRC MESSAGE TRANSFER" { what := "replaces by it the value of the gNB-DU UE F1AP ID that it has received, and uses it in the signalling that follows", ie := ["New gNB-DU UE F1AP ID"] },
  knows 6 6 "gNB-DU1" 1 "UL RRC MESSAGE TRANSFER" { what := "it has received over the radio an RRC message of a UE that has a UE-associated logical F1-connection" },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "UL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, group "RRC-Container" [group "UL-DCCH-Message" []]] },
  knows 8 8 "gNB-DU1" 1 "UL RRC MESSAGE TRANSFER" { what := "the message is for a CG-SDT" },
  knows 9 9 "gNB-DU1" 1 "UL RRC MESSAGE TRANSFER" { what := "what it has of a UL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
  knows 10 10 "gNB-DU1" 1 "UL RRC MESSAGE TRANSFER" { what := "it is the RRC message that the gNB-DU has received from the UE", ie := ["RRC-Container"] },
  sends 11 11 "gNB-DU1" "gNB-CU1" 1 { name := "UL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, group "RRC-Container" [group "UL-DCCH-Message" []]] }]
def ulRrcMessageTransferProcedureSubject : Subject where
  title := "F1AP: UL RRC Message Transfer"
  members := [⟨ulRrcMessageTransferSignallingInGeneral.watch⟩, ⟨ulRrcMessageTransferPasses.watch⟩, ⟨ulRrcMessageTransferOccasions.watch⟩, ⟨ulRrcMessageTransferTells.watch⟩, ⟨ulRrcMessageTransferHandlingAllowed.watch⟩, ⟨ulRrcMessageTransferHandling.watch⟩]
  scenario := ulRrcMessageTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def rrcDeliveryReportProcedureCourse : List Event := [
  knows 1 1 "gNB-DU1" 1 "RRC DELIVERY REPORT" { what := "it has delivered to the UE an RRC message for which the gNB-CU has asked a delivery report" },
  sends 2 2 "gNB-DU1" "gNB-CU1" 1 { name := "RRC DELIVERY REPORT", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RRC Delivery Status" 7, num "SRB ID" 7] },
  knows 3 3 "gNB-DU1" 1 "RRC DELIVERY REPORT" { what := "this is how the delivery of DL RRC messages went" },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "RRC DELIVERY REPORT", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RRC Delivery Status" 7, num "SRB ID" 7] }]
def rrcDeliveryReportProcedureSubject : Subject where
  title := "F1AP: RRC Delivery Report"
  members := [⟨rrcDeliveryReportSignallingInGeneral.watch⟩, ⟨rrcDeliveryReportPasses.watch⟩, ⟨rrcDeliveryReportOccasions.watch⟩, ⟨rrcDeliveryReportIncludes.watch⟩]
  scenario := rrcDeliveryReportProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def traceStartProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "TRACE START", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Trace Activation" [raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], word "Interfaces To Trace" "00000000", word "Trace Depth" "minimum", num "Trace Collection Entity IP Address" 7]] },
  does 2 2 "gNB-DU1" 1 "TRACE START" { what := "starts for the UE the trace session that is asked for, as in TS 32.422", ie := ["Trace Activation"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "TRACE START", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Trace Activation" 7] }]
def traceStartProcedureSubject : Subject where
  title := "F1AP: Trace Start"
  members := [⟨traceStartSignallingInGeneral.watch⟩, ⟨traceStartPasses.watch⟩, ⟨traceStartHandling.watch⟩]
  scenario := traceStartProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def deactivateTraceProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "DEACTIVATE TRACE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1]] },
  does 2 2 "gNB-DU1" 1 "DEACTIVATE TRACE" { what := "stops the trace session of this trace reference, as in TS 32.422", ie := ["Trace ID"] },
  knows 3 3 "gNB-CU1" 1 "DEACTIVATE TRACE" { what := "it is the Trace ID that the Trace Activation IE gave", ie := ["Trace ID"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "DEACTIVATE TRACE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1]] }]
def deactivateTraceProcedureSubject : Subject where
  title := "F1AP: Deactivate Trace"
  members := [⟨deactivateTraceSignallingInGeneral.watch⟩, ⟨deactivateTracePasses.watch⟩, ⟨deactivateTraceHandling.watch⟩]
  scenario := deactivateTraceProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def cellTrafficTraceProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "CELL TRAFFIC TRACE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], num "Trace Collection Entity IP Address" 7, word "Privacy Indicator" "Immediate MDT"] },
  does 2 2 "gNB-CU1" 1 "CELL TRAFFIC TRACE" { what := "stores it so that it can be passed to the AMF", ie := ["Privacy Indicator"] },
  knows 3 3 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "its first 6 octets are the Trace Reference of TS 32.422, with the PLMN encoded as in 9.3.1.14, and its last 2 octets the Trace Recording Session Reference", ie := ["Trace ID"] },
  knows 4 4 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "it is for the reporting by files of TS 32.422", ie := ["Trace Collection Entity IP Address"] },
  knows 5 5 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "it is for the reporting by streaming of TS 32.422, and replaces the Trace Collection Entity IP Address", ie := ["Trace Collection Entity URI"] },
  knows 6 6 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "it has the Trace Reference and the Trace Recording Session Reference that are allocated", ie := ["Trace ID"] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "CELL TRAFFIC TRACE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7] }]
def cellTrafficTraceProcedureSubject : Subject where
  title := "F1AP: Cell Traffic Trace"
  members := [⟨cellTrafficTraceSignallingInGeneral.watch⟩, ⟨cellTrafficTraceTellsInGeneral.watch⟩, ⟨cellTrafficTracePasses.watch⟩, ⟨cellTrafficTraceHandling.watch⟩]
  scenario := cellTrafficTraceProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem initialUlRrcMessageTransferHandlingOrInitialUlRrcMessageTransferHandlingAdvised : Apart initialUlRrcMessageTransferHandling initialUlRrcMessageTransferHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem initialUlRrcMessageTransferHandlingOrInitialUlRrcMessageTransferHandlingAllowed : Apart initialUlRrcMessageTransferHandling initialUlRrcMessageTransferHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem initialUlRrcMessageTransferHandlingAdvisedOrInitialUlRrcMessageTransferHandlingAllowed : Apart initialUlRrcMessageTransferHandlingAdvised initialUlRrcMessageTransferHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem dlRrcMessageTransferHandlingAdvisedOrDlRrcMessageTransferHandling : Apart dlRrcMessageTransferHandlingAdvised dlRrcMessageTransferHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem dlRrcMessageTransferHandlingAdvisedOrDlRrcMessageTransferHandlingAllowed : Apart dlRrcMessageTransferHandlingAdvised dlRrcMessageTransferHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem dlRrcMessageTransferHandlingOrDlRrcMessageTransferHandlingAllowed : Apart dlRrcMessageTransferHandling dlRrcMessageTransferHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ulRrcMessageTransferHandlingAllowedOrUlRrcMessageTransferHandling : Apart ulRrcMessageTransferHandlingAllowed ulRrcMessageTransferHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
