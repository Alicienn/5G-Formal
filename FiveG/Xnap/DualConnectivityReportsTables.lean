import FiveG.Xnap.Events

/-! XnAP, notifications, coordination of cells, traces and reports of dual connectivity: the tables of 38.423 9.1.2.21 to 9.1.2.32, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. Where the ASN.1 of 9.3 differs from a table, its value is taken, as 9.3.1 says; the comment of the table names the difference, which `problems/problems.json` has. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.2.21 NOTIFICATION CONTROL INDICATION -/

/-- The table of 9.1.2.21. -/
def notificationControlIndicationTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "PDU Session Resource Notify List" .optional (some .reject) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    must_ "QoS Flow Notification Control Indication Info" (.elsewhere "38.423 9.2.3.57")]]⟩

/-- What the message of 9.1.2.21, and the values of its IEs, say. -/
def notificationControlIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the QoS requirements of established GBR QoS flows of the UE, for which notification control was asked, are not fulfilled any more or are fulfilled again" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def notificationControlIndicationExample : MessageSent "NOTIFICATION CONTROL INDICATION" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the QoS requirements of established GBR QoS flows of the UE, for which notification control was asked, are not fulfilled any more or are fulfilled again" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.22 ACTIVITY NOTIFICATION -/

/-- The table of 9.1.2.22. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the criticality of the procedure is ignore (38.423/3). -/
def activityNotificationTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  may_ "UE Context level user plane activity report" (.elsewhere "38.423 9.2.3.59") (some .ignore),
  .list "PDU Session Resource Activity Notify List" .optional (some .ignore) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    may_ "PDU Session level user plane activity report" (.elsewhere "38.423 9.2.3.59"),
    .list "QoS Flows Activity Notify List" .optional none "" none 1 64 [
      must_ "QoS Flow Identifier" (.elsewhere "38.423 9.2.3.10"),
      must_ "User plane traffic activity report" (.elsewhere "38.423 9.2.3.59")]],
  may_ "RAN Paging Failure" (.words ["true"]) (some .ignore)]⟩

/-- What the message of 9.1.2.22, and the values of its IEs, say. -/
def activityNotificationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender notifies something of QoS flows or PDU sessions, one or more, that the UE has already" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID: NG-RAN node1 when RAN paging failed, NG-RAN node2 when user data activity is notified" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID: NG-RAN node2 when RAN paging failed, NG-RAN node1 when user data activity is notified" }]

/-- An example of this message, with what its sender knows. -/
def activityNotificationExample : MessageSent "ACTIVITY NOTIFICATION" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the sender notifies something of QoS flows or PDU sessions, one or more, that the UE has already" },
    { what := "the M-NG-RAN node allocated this ID: NG-RAN node1 when RAN paging failed, NG-RAN node2 when user data activity is notified", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.23 E-UTRA - NR CELL RESOURCE COORDINATION REQUEST -/

/-- The table of 9.1.2.23. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the list of NR cells has up to 16384 items, not 64 (38.423/4). -/
def eutraNrCellResourceCoordinationRequestTable : Table := ⟨.reject, [
  .choice "Initiating Node Type" .mandatory (some .reject) [
    .group "ng-eNB" .alternative none [
      must_ "Data Traffic Resource Indication" (.elsewhere "38.423 9.2.2.30"),
      must_ "Spectrum Sharing Group ID" (.integer [(1, 16384)]),
      .list "List of E-UTRA Cells in E-UTRA Coordination Request" .optional none "" none 1 16384 [
        must_ "EUTRA Cell ID" (.elsewhere "38.423 9.2.2.8")]],
    .group "gNB" .alternative none [
      must_ "Data Traffic Resource Indication" (.elsewhere "38.423 9.2.2.30"),
      .list "List of E-UTRA Cells in NR Coordination Request" .optional none "" none 1 16384 [
        must_ "E-UTRA Cell ID" (.elsewhere "38.423 9.2.2.8")],
      must_ "Spectrum Sharing Group ID" (.integer [(1, 16384)]),
      .list "List of NR Cells in NR Coordination Request" .optional none "" none 1 16384 [
        must_ "NR-Cell ID" (.elsewhere "38.423 9.2.2.7")]]],
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.2.23, and the values of its IEs, say. -/
def eutraNrCellResourceCoordinationRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the allocation of resources for data traffic that the sender desires, so that E-UTRA and NR cells are coordinated" },
    { ie := ["ng-eNB", "Data Traffic Resource Indication"], written := .any, fact := "these are resource allocations for data traffic" },
    { ie := ["ng-eNB", "Spectrum Sharing Group ID"], written := .any, fact := "the E-UTRA cells of this group coordinate their resources with the NR cells affiliated to the same group" },
    { ie := ["ng-eNB", "List of E-UTRA Cells in E-UTRA Coordination Request"], written := .any, fact := "these are the E-UTRA cells concerned" },
    { ie := ["gNB", "Data Traffic Resource Indication"], written := .any, fact := "these are resource allocations for data traffic" },
    { ie := ["gNB", "List of E-UTRA Cells in NR Coordination Request"], written := .any, fact := "these are the E-UTRA cells concerned" },
    { ie := ["gNB", "Spectrum Sharing Group ID"], written := .any, fact := "the NR cells of this group coordinate their resources with the E-UTRA cells affiliated to the same group" },
    { ie := ["gNB", "List of NR Cells in NR Coordination Request"], written := .any, fact := "these are the NR cells concerned" }]

/-- An example of this message, with what its sender knows. -/
def eutraNrCellResourceCoordinationRequestExample : MessageSent "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" where
  ies := [group "ng-eNB" [num "Data Traffic Resource Indication" 7, num "Spectrum Sharing Group ID" 1]]
  criticality := [("Message Type", .reject), ("CHOICE Initiating Node Type", .reject)]
  facts := [
    { what := "this is the allocation of resources for data traffic that the sender desires, so that E-UTRA and NR cells are coordinated" }]

/-! ## 9.1.2.24 E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE -/

/-- The table of 9.1.2.24. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the list of NR cells has up to 16384 items, not 64 (38.423/4). -/
def eutraNrCellResourceCoordinationResponseTable : Table := ⟨.reject, [
  .choice "Responding NodeType" .mandatory (some .reject) [
    .group "ng-eNB" .alternative none [
      must_ "Data Traffic Resource Indication" (.elsewhere "38.423 9.2.2.30"),
      must_ "Spectrum Sharing Group ID" (.integer [(1, 16384)]),
      .list "List of E-UTRA Cells in E-UTRA Coordination Response" .optional none "" none 1 16384 [
        must_ "EUTRA Cell ID" (.elsewhere "38.423 9.2.2.8")]],
    .group "gNB" .alternative none [
      must_ "Data Traffic Resource Indication" (.elsewhere "38.423 9.2.2.30"),
      must_ "Spectrum Sharing Group ID" (.integer [(1, 16384)]),
      .list "List of NR Cells in NR Coordination Response" .optional none "" none 1 16384 [
        must_ "NR Cell ID" (.elsewhere "38.423 9.2.2.7")]]],
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.2.24, and the values of its IEs, say. -/
def eutraNrCellResourceCoordinationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the response to the request for the coordination of E-UTRA and NR cells" },
    { ie := ["ng-eNB", "Data Traffic Resource Indication"], written := .any, fact := "these are resource allocations for data traffic" },
    { ie := ["ng-eNB", "Spectrum Sharing Group ID"], written := .any, fact := "the E-UTRA cells of this group coordinate their resources with the NR cells affiliated to the same group" },
    { ie := ["ng-eNB", "List of E-UTRA Cells in E-UTRA Coordination Response"], written := .any, fact := "these are the E-UTRA cells concerned" },
    { ie := ["gNB", "Data Traffic Resource Indication"], written := .any, fact := "these are resource allocations for data traffic" },
    { ie := ["gNB", "Spectrum Sharing Group ID"], written := .any, fact := "the NR cells of this group coordinate their resources with the E-UTRA cells affiliated to the same group" },
    { ie := ["gNB", "List of NR Cells in NR Coordination Response"], written := .any, fact := "these are the NR cells concerned" }]

/-- An example of this message, with what its sender knows. -/
def eutraNrCellResourceCoordinationResponseExample : MessageSent "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE" where
  ies := [group "ng-eNB" [num "Data Traffic Resource Indication" 7, num "Spectrum Sharing Group ID" 1]]
  criticality := [("Message Type", .reject), ("CHOICE Responding NodeType", .reject)]
  facts := [
    { what := "this is the response to the request for the coordination of E-UTRA and NR cells" }]

/-! ## 9.1.2.25 SECONDARY RAT DATA USAGE REPORT -/

/-- The table of 9.1.2.25. -/
def secondaryRatDataUsageReportTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "PDU Session Resource Secondary RAT Usage List" .mandatory (some .reject) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    must_ "Secondary RAT Usage Information" (.elsewhere "38.423 9.2.3.87")]]⟩

/-- What the message of 9.1.2.25, and the values of its IEs, say. -/
def secondaryRatDataUsageReportMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the data volumes of the secondary RAT" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def secondaryRatDataUsageReportExample : MessageSent "SECONDARY RAT DATA USAGE REPORT" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session Resource Secondary RAT Usage List" [[num "PDU Session ID" 7, num "Secondary RAT Usage Information" 7]]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "these are the data volumes of the secondary RAT" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.26 TRACE START -/

/-- The table of 9.1.2.26. -/
def traceStartTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "Trace Activation" (.elsewhere "38.423 9.2.3.55") (some .ignore)]⟩

/-- When these IEs of 9.1.2.26 are there, and that they are not there otherwise. -/
def traceStartConditions : List PresenceCondition := [
    { ie := ["Trace Activation"], when := .always }]

/-- What the message of 9.1.2.26, and the values of its IEs, say. -/
def traceStartMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender starts a trace session for the UE" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def traceStartExample : MessageSent "TRACE START" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Trace Activation" 7]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender starts a trace session for the UE" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.27 DEACTIVATE TRACE -/

/-- The table of 9.1.2.27. -/
def deactivateTraceTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "NG-RAN Trace ID" (.elsewhere "38.423 9.2.3.97") (some .ignore)]⟩

/-- What the message of 9.1.2.27, and the values of its IEs, say. -/
def deactivateTraceMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender deactivates a trace session" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["NG-RAN Trace ID"], written := .any, fact := "this is the NG-RAN Trace ID that the Trace Activation gave" }]

/-- An example of this message, with what its sender knows. -/
def deactivateTraceExample : MessageSent "DEACTIVATE TRACE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender deactivates a trace session" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.28 CELL TRAFFIC TRACE -/

/-- The table of 9.1.2.28. -/
def cellTrafficTraceTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "NG-RAN Trace ID" (.elsewhere "38.423 9.2.3.97") (some .ignore),
  must_ "Trace Collection Entity IP Address" (.elsewhere "38.423 9.2.3.29") (some .ignore),
  may_ "Privacy Indicator" (.words ["Immediate MDT", "logged MDT"]) (some .ignore),
  may_ "Trace Collection Entity URI" (.elsewhere "38.423 9.2.3.124") (some .ignore)]⟩

/-- What these IEs of 9.1.2.28 have in them. -/
def cellTrafficTraceContents : List Content := [
    { ie := ["Privacy Indicator"], held := (.noneOf [.word "logged MDT"]) }]

/-- What the message of 9.1.2.28, and the values of its IEs, say. -/
def cellTrafficTraceMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the information of a trace" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["NG-RAN Trace ID"], written := .any, fact := "this is the NG-RAN Trace ID that the Trace Activation gave" },
    { ie := ["Trace Collection Entity IP Address"], written := .any, fact := "it is for reporting by files, and defined in TS 32.422" },
    { ie := ["Trace Collection Entity URI"], written := .any, fact := "it is for reporting by streaming, and defined in TS 32.422" }]

/-- What the receiver does with these IEs of 9.1.2.28, or does not do. -/
def cellTrafficTraceDuties : List ReceiverDuty := [
    { ie := ["Trace Collection Entity URI"], deed := "uses the URI in the place of the Trace Collection Entity IP Address" },
    { ie := ["Privacy Indicator"], deed := "uses the IE though its value is logged MDT", when := (.is "Privacy Indicator" ["logged MDT"]), yes := false }]

/-- What the receiver should do with these IEs of 9.1.2.28, or should not do.
Differs: FiveG.F1ap.traceActivationIeAdvice, FiveG.F1ap.cellTrafficTraceAdvice, of another clause: a correction of one leaves the other -/
def cellTrafficTraceAdvice : List ReceiverDuty := [
    { ie := ["Trace Collection Entity IP Address"], deed := "uses the IE", when := (.has "Trace Collection Entity URI"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def cellTrafficTraceExample : MessageSent "CELL TRAFFIC TRACE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "NG-RAN Trace ID" 7, num "Trace Collection Entity IP Address" 7, word "Privacy Indicator" "Immediate MDT"]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "this is the information of a trace" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.29 SCG FAILURE INFORMATION REPORT -/

/-- The table of 9.1.2.29. -/
def scgFailureInformationReportTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  may_ "Source PSCell CGI" (.elsewhere "38.423 9.2.2.27") (some .ignore),
  may_ "Failed PSCell CGI" (.elsewhere "38.423 9.2.2.27") (some .ignore),
  must_ "SCG Failure Report Container" (.octets none) (some .ignore),
  may_ "SN Mobility Information" (.bits 32 32) (some .ignore),
  may_ "CPAC Configuration" (.elsewhere "38.423 9.2.2.103") (some .ignore),
  may_ "Time SCG Failure" (.integer [(0, 1023)]) (some .ignore)]⟩

/-- What these IEs of 9.1.2.29 have in them. -/
def scgFailureInformationReportContents : List Content := [
    { ie := ["SCG Failure Report Container"], held := (.holds ["SCGFailureInformation of TS 38.331", "SCGFailureInformationEUTRA of TS 38.331", "SCGFailureInformation of TS 36.331", "SCGFailureInformationNR of TS 36.331"]) }]

/-- What the message of 9.1.2.29, and the values of its IEs, say. -/
def scgFailureInformationReportMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender reports the failure of a PSCell change" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Source PSCell CGI"], written := .any, fact := "this is the NG-RAN CGI of the source PSCell of the PSCell change" },
    { ie := ["Failed PSCell CGI"], written := .any, fact := "this is the NG-RAN CGI of the PSCell where the SCG failure of the PSCell change occurs" },
    { ie := ["SN Mobility Information"], written := .any, fact := "the S-NG-RAN node gave it about the PSCell change, so that the conditions of a wrong PSCell change can be analysed later" },
    { ie := ["Time SCG Failure"], written := .any, fact := "it corresponds to the timeSCGFailure of the SCGFailureInformationNR of TS 36.331" }]

/-- An example of this message, with what its sender knows. -/
def scgFailureInformationReportExample : MessageSent "SCG FAILURE INFORMATION REPORT" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "SCG Failure Report Container" [group "SCGFailureInformation of TS 38.331" []]]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the sender reports the failure of a PSCell change" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.30 SCG FAILURE TRANSFER -/

/-- The table of 9.1.2.30. -/
def scgFailureTransferTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore)]⟩

/-- What the message of 9.1.2.30, and the values of its IEs, say. -/
def scgFailureTransferMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the root cause of the SCG failure may have occurred in the other nodes" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def scgFailureTransferExample : MessageSent "SCG FAILURE TRANSFER" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the root cause of the SCG failure may have occurred in the other nodes" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.31 CONDITIONAL PSCELL CHANGE CANCEL -/

/-- The table of 9.1.2.31. -/
def conditionalPscellChangeCancelTable : Table := ⟨.ignore, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  must_ "Target S-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3") (some .reject)]⟩

/-- What the message of 9.1.2.31, and the values of its IEs, say. -/
def conditionalPscellChangeCancelMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "all the PSCells prepared in the target S-NG-RAN node for a conditional PSCell change are cancelled, and the message informs the source S-NG-RAN node" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def conditionalPscellChangeCancelExample : MessageSent "CONDITIONAL PSCELL CHANGE CANCEL" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Target S-NG-RAN node ID" 7]
  criticality := [("Message Type", .ignore), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "all the PSCells prepared in the target S-NG-RAN node for a conditional PSCell change are cancelled, and the message informs the source S-NG-RAN node" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.32 RACH INDICATION -/

/-- The table of 9.1.2.32. -/
def rachIndicationTable : Table := ⟨.ignore, [
  .list "RA Report Indication List" .mandatory (some .reject) "" none 1 64 [
    must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16")]]⟩

/-- What the message of 9.1.2.32, and the values of its IEs, say. -/
def rachIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "RA reports, one or more, are available at the UE" },
    { ie := ["RA Report Indication List", "M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["RA Report Indication List"], written := .any, fact := "these are UEs from which the S-NG-RAN node is interested in an RA report" }]

/-- An example of this message, with what its sender knows. -/
def rachIndicationExample : MessageSent "RACH INDICATION" where
  ies := [list "RA Report Indication List" [[num "M-NG-RAN node UE XnAP ID" 7]]]
  criticality := [("Message Type", .ignore), ("RA Report Indication List", .reject)]
  facts := [
    { what := "RA reports, one or more, are available at the UE" },
    { what := "these are UEs from which the S-NG-RAN node is interested in an RA report", ie := ["RA Report Indication List"] }]

end FiveG.Xnap
