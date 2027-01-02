import FiveG.Xnap.Events

/-! XnAP, failures, handover reports, resource status and mobility settings: the tables of 38.423 9.1.3.16 to 9.1.3.25, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. Where the ASN.1 of 9.3 differs from a table, its value is taken, as 9.3.1 says; the comment of the table names the difference, which `problems/problems.json` has. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.3.16 FAILURE INDICATION -/

/-- The table of 9.1.3.16. -/
def failureIndicationTable : Table := ⟨.ignore, [
  .choice "Initiating condition" .mandatory (some .reject) [
    .group "RRC Reestab" .alternative none [
      .choice "RRC Reestab Initiated Reporting" .mandatory none [
        .group "RRC Reestab Reporting without RLF Report" .alternative none [
          must_ "Failure cell PCI" (.elsewhere "38.423 9.2.2.10"),
          must_ "Re-establishment cell CGI" (.elsewhere "38.423 9.2.2.27"),
          must_ "C-RNTI" (.bits 16 16),
          must_ "ShortMAC-I" (.bits 16 16),
          may_ "RRC Conn Reestab Indicator" (.words ["reconfigurationFailure", "handoverFailure", "otherFailure"]) (some .ignore)],
        .group "RRC Reestab Reporting with RLF Report" .alternative none [
          must_ "UE RLF Report Container" (.elsewhere "38.423 9.2.2.59")]]],
    .group "RRC Setup" .alternative none [
      .choice "RRC Setup Initiated Reporting" .mandatory none [
        .group "RRC Setup Reporting with RLF Report" .alternative none [
          must_ "UE RLF Report Container" (.elsewhere "38.423 9.2.2.59")]],
      may_ "UE RLF Report Container" (.elsewhere "38.423 9.2.2.59")]]]⟩

/-- What the message of 9.1.3.16, and the values of its IEs, say. -/
def failureIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "a UE whose connection failed at NG-RAN node1 tried an RRC re-establishment at the sender, or the sender received an RLF Report from it" },
    { ie := ["RRC Reestab", "RRC Reestab Reporting without RLF Report", "Failure cell PCI"], written := .any, fact := "this is the physical cell identifier" },
    { ie := ["RRC Reestab", "RRC Reestab Reporting without RLF Report", "C-RNTI"], written := .any, fact := "it corresponds to the c-RNTI of the RRCReestablishmentRequest of TS 38.331 or of the RRCConnectionReestablishmentRequest of TS 36.331" },
    { ie := ["RRC Reestab", "RRC Reestab Reporting without RLF Report", "ShortMAC-I"], written := .any, fact := "it corresponds to the shortMAC-I of the RRCReestablishmentRequest of TS 38.331 or of the RRCConnectionReestablishmentRequest of TS 36.331" },
    { ie := ["RRC Reestab", "RRC Reestab Reporting without RLF Report", "RRC Conn Reestab Indicator"], written := .any, fact := "it corresponds to the reestablishmentCause of the RRCReestablishmentRequest of TS 38.331 or of the RRCConnectionReestablishmentRequest of TS 36.331" }]

/-- What the receiver does with these IEs of 9.1.3.16, or does not do. -/
def failureIndicationDuties : List ReceiverDuty := [
    { ie := ["RRC Setup", "UE RLF Report Container"], deed := "uses the IE", yes := false }]

/-- An example of this message, with what its sender knows. -/
def failureIndicationExample : MessageSent "FAILURE INDICATION" where
  ies := [group "RRC Reestab" [group "RRC Reestab Reporting without RLF Report" [num "Failure cell PCI" 7, num "Re-establishment cell CGI" 7, word "C-RNTI" "1000000000000000", word "ShortMAC-I" "1000000000000000"]]]
  criticality := [("Message Type", .ignore), ("CHOICE Initiating condition", .reject)]
  facts := [
    { what := "a UE whose connection failed at NG-RAN node1 tried an RRC re-establishment at the sender, or the sender received an RLF Report from it" }]

/-! ## 9.1.3.17 HANDOVER REPORT -/

/-- The table of 9.1.3.17. -/
def handoverReportTable : Table := ⟨.ignore, [
  must_ "Handover Report Type" (.words ["HO too early", "HO to wrong cell", "Inter-system ping-pong", "Too Late CHO with candidate SCG"]) (some .ignore),
  must_ "Handover Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  must_ "Source cell CGI" (.elsewhere "38.423 9.2.2.27") (some .ignore),
  must_ "Target cell CGI" (.elsewhere "38.423 9.2.2.27") (some .ignore),
  if_ "Re-establishment cell CGI" (.elsewhere "38.423 9.2.2.73") (some .ignore),
  if_ "Target cell in E-UTRAN" (.octets none) (some .ignore),
  may_ "Source cell C-RNTI" (.bits 16 16) (some .ignore),
  may_ "Mobility Information" (.bits 32 32) (some .ignore),
  may_ "UE RLF Report Container" (.elsewhere "38.423 9.2.2.59") (some .ignore),
  may_ "CHO Configuration" (.elsewhere "38.423 9.2.2.76") (some .ignore),
  may_ "Target cell C-RNTI" (.bits 16 16) (some .ignore),
  may_ "Time Since Failure" (.integer [(0, 172800)]) (some .ignore)]⟩

/-- When these IEs of 9.1.3.17 are there, and that they are not there otherwise. -/
def handoverReportConditions : List PresenceCondition := [
    { ie := ["Re-establishment cell CGI"], when := (.is "Handover Report Type" ["HO to wrong cell"]) },
    { ie := ["Target cell in E-UTRAN"], when := (.is "Handover Report Type" ["Inter-system ping-pong"]) }]

/-- What the message of 9.1.3.17, and the values of its IEs, say. -/
def handoverReportMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender reports the failure of a handover, or another critical problem of mobility" },
    { ie := ["Handover Cause"], written := .any, fact := "this is the cause that was used for the handover from NG-RAN node2" },
    { ie := ["Source cell CGI"], written := .any, fact := "this is the NG-RAN CGI of the source cell of the handover, in NG-RAN node2" },
    { ie := ["Target cell CGI"], written := .any, fact := "outside the two cases of an inter-system ping-pong and of a too late CHO with a candidate SCG, this is the NG-RAN CGI of the target cell of the handover, in NG-RAN node1" },
    { ie := ["Target cell CGI"], written := .any, fact := "for an inter-system ping-pong, this is the target cell of the inter-system handover from the other system to NG-RAN node1" },
    { ie := ["Target cell CGI"], written := .any, fact := "for a too late CHO with a candidate SCG, this is the suitable cell in NG-RAN node2" },
    { ie := ["Re-establishment cell CGI"], written := .any, fact := "in this cell the UE attempted the re-establishment, or connected again with success after the failure" },
    { ie := ["Target cell in E-UTRAN"], written := .any, fact := "it is encoded as the Global Cell ID of the Last Visited E-UTRAN Cell Information of TS 36.413" },
    { ie := ["Source cell C-RNTI"], written := .any, fact := "this C-RNTI was allocated at the source NG-RAN node, in NG-RAN node2" },
    { ie := ["Mobility Information"], written := .any, fact := "NG-RAN node2 gave this information in the HANDOVER REQUEST or in the SN STATUS TRANSFER" },
    { ie := ["UE RLF Report Container"], written := .any, fact := "this is the UE RLF Report Container that came in the FAILURE INDICATION" },
    { ie := ["Target cell C-RNTI"], written := .any, fact := "this C-RNTI was allocated at the target NG-RAN node" },
    { ie := ["Time Since Failure"], written := .any, fact := "it corresponds to the TimeSinceFailure of TS 36.331 that the UE gave in the RLF Report" }]

/-- What the receiver does with these IEs of 9.1.3.17, or does not do. -/
def handoverReportDuties : List ReceiverDuty := [
    { ie := ["Handover Cause"], deed := "uses the IE", when := (.is "Handover Report Type" ["Too Late CHO with candidate SCG"]), yes := false }]

/-- An example of this message, with what its sender knows. -/
def handoverReportExample : MessageSent "HANDOVER REPORT" where
  ies := [word "Handover Report Type" "HO to wrong cell", num "Handover Cause" 7, num "Source cell CGI" 7, num "Target cell CGI" 7, num "Re-establishment cell CGI" 7]
  criticality := [("Message Type", .ignore), ("Handover Report Type", .ignore), ("Handover Cause", .ignore)]
  facts := [
    { what := "the sender reports the failure of a handover, or another critical problem of mobility" },
    { what := "this is the cause that was used for the handover from NG-RAN node2", ie := ["Handover Cause"] }]

/-! ## 9.1.3.18 RESOURCE STATUS REQUEST -/

/-- The table of 9.1.3.18. -/
def resourceStatusRequestTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  if_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .ignore),
  must_ "Registration Request" (.words ["start", "stop", "add"]) (some .reject),
  if_ "Report Characteristics" (.bits 32 32) (some .reject),
  .list "Cell To Report List" .optional (some .ignore) "" none 1 16384 [
    must_ "Cell ID" (.elsewhere "38.423 9.2.2.27"),
    .list "SSB To Report List" .optional none "" none 1 64 [
      must_ "SSB-Index" (.integer [(0, 63)])],
    .list "Slice To Report List" .optional none "" none 1 12 [
      must_ "PLMN Identity" (.elsewhere "38.423 9.2.2.4"),
      .list "S-NSSAI List" .mandatory none "" none 1 1024 [
        must_ "S-NSSAI" (.elsewhere "38.423 9.2.3.21")]]],
  may_ "Reporting Periodicity" (.words ["500ms", "1000ms", "2000ms", "5000ms", "10000ms"]) (some .ignore)]⟩

/-- When these IEs of 9.1.3.18 are there, and that they are not there otherwise. -/
def resourceStatusRequestConditions : List PresenceCondition := [
    { ie := ["NG-RAN node2 Measurement ID"], when := (.is "Registration Request" ["stop", "add"]) },
    { ie := ["Report Characteristics"], when := (.is "Registration Request" ["start"]) }]

/-- What the message of 9.1.3.18, and the values of its IEs, say. -/
def resourceStatusRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the measurement of this message is to start, with the parameters that it gives" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" },
    { ie := ["Registration Request"], written := .any, fact := "this is the kind of request for which the resource status is needed" },
    { ie := ["Report Characteristics"], written := (.bit 1 true), fact := "NG-RAN node2 is asked to report this periodically: the PRBs" },
    { ie := ["Report Characteristics"], written := (.bit 1 false), fact := "NG-RAN node2 is asked to report this periodically: the PRBs", so := false },
    { ie := ["Report Characteristics"], written := (.bit 2 true), fact := "NG-RAN node2 is asked to report this periodically: the TNL capacity indicator" },
    { ie := ["Report Characteristics"], written := (.bit 2 false), fact := "NG-RAN node2 is asked to report this periodically: the TNL capacity indicator", so := false },
    { ie := ["Report Characteristics"], written := (.bit 3 true), fact := "NG-RAN node2 is asked to report this periodically: the composite available capacity" },
    { ie := ["Report Characteristics"], written := (.bit 3 false), fact := "NG-RAN node2 is asked to report this periodically: the composite available capacity", so := false },
    { ie := ["Report Characteristics"], written := (.bit 4 true), fact := "NG-RAN node2 is asked to report this periodically: the number of active UEs" },
    { ie := ["Report Characteristics"], written := (.bit 4 false), fact := "NG-RAN node2 is asked to report this periodically: the number of active UEs", so := false },
    { ie := ["Report Characteristics"], written := (.bit 5 true), fact := "NG-RAN node2 is asked to report this periodically: the RRC connections" },
    { ie := ["Report Characteristics"], written := (.bit 5 false), fact := "NG-RAN node2 is asked to report this periodically: the RRC connections", so := false },
    { ie := ["Report Characteristics"], written := (.bit 6 true), fact := "NG-RAN node2 is asked to report this periodically: the NR-U channel list" },
    { ie := ["Report Characteristics"], written := (.bit 6 false), fact := "NG-RAN node2 is asked to report this periodically: the NR-U channel list", so := false },
    { ie := ["Cell To Report List"], written := .any, fact := "the request applies to these cells" },
    { ie := ["Cell To Report List", "SSB To Report List"], written := .any, fact := "the request applies to these SSBs" },
    { ie := ["Cell To Report List", "Slice To Report List"], written := .any, fact := "the request applies to these S-NSSAIs" },
    { ie := ["Cell To Report List", "Slice To Report List", "PLMN Identity"], written := .any, fact := "the cell broadcasts this PLMN" },
    { ie := ["Reporting Periodicity"], written := .any, fact := "this period can be used to report the measurements" }]

/-- What the receiver does with these IEs of 9.1.3.18, or does not do. -/
def resourceStatusRequestDuties : List ReceiverDuty := [
    { ie := ["Report Characteristics"], deed := "takes account of a bit after the sixth one", yes := false },
    { ie := ["Reporting Periodicity"], deed := "averages a measurement object, for which it supports this, over another length than this period", when := (.not (.is "Registration Request" ["add"])), yes := false },
    { ie := ["Reporting Periodicity"], deed := "uses the IE", when := (.is "Registration Request" ["add"]), yes := false }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusRequestExample : MessageSent "RESOURCE STATUS REQUEST" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, word "Registration Request" "stop"]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Measurement ID", .reject), ("Registration Request", .reject)]
  facts := [
    { what := "the measurement of this message is to start, with the parameters that it gives" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.19 RESOURCE STATUS RESPONSE -/

/-- The table of 9.1.3.19. -/
def resourceStatusResponseTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.3.19, and the values of its IEs, say. -/
def resourceStatusResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the measurement has started with success for all the measurement objects that it includes" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusResponseExample : MessageSent "RESOURCE STATUS RESPONSE" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Measurement ID", .reject), ("NG-RAN node2 Measurement ID", .reject)]
  facts := [
    { what := "the measurement has started with success for all the measurement objects that it includes" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.20 RESOURCE STATUS FAILURE -/

/-- The table of 9.1.3.20. -/
def resourceStatusFailureTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.3.20, and the values of its IEs, say. -/
def resourceStatusFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the measurement cannot start for any measurement object that was asked for" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusFailureExample : MessageSent "RESOURCE STATUS FAILURE" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Measurement ID", .reject), ("NG-RAN node2 Measurement ID", .reject)]
  facts := [
    { what := "the measurement cannot start for any measurement object that was asked for" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.21 RESOURCE STATUS UPDATE -/

/-- The table of 9.1.3.21. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the items of the Cell Measurement Result have no criticality (38.423/5). -/
def resourceStatusUpdateTable : Table := ⟨.ignore, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  .list "Cell Measurement Result" .mandatory (some .ignore) "" none 1 16384 [
    must_ "Cell ID" (.elsewhere "38.423 9.2.2.27"),
    may_ "Radio Resource Status" (.elsewhere "38.423 9.2.2.50"),
    may_ "TNL Capacity Indicator" (.elsewhere "38.423 9.2.2.49"),
    may_ "Composite Available Capacity Group" (.elsewhere "38.423 9.2.2.51"),
    may_ "Slice Available Capacity" (.elsewhere "38.423 9.2.2.55"),
    may_ "Number of Active UEs" (.elsewhere "38.423 9.2.2.62"),
    may_ "RRC Connections" (.elsewhere "38.423 9.2.2.56"),
    .list "NR-U Channel List" .optional (some .ignore) "" none 1 16 [
      must_ "NR-U Channel ID" (.integer [(1, 16)]),
      must_ "Channel occupancy time percentage DL" (.integer [(0, 100)]),
      must_ "Energy Detection Threshold DL" (.integer [(-100, -50)]),
      may_ "Channel Occupancy Time Percentage UL" (.integer [(0, 100)]) (some .ignore),
      may_ "Energy Detection Threshold UL" (.integer [(-100, -50)]) (some .ignore),
      may_ "Radio Resource Status NR-U" (.elsewhere "38.423 9.2.2.104") (some .ignore)]]]⟩

/-- What the message of 9.1.3.21, and the values of its IEs, say. -/
def resourceStatusUpdateMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are results of the measurements that were asked for" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "NR-U Channel ID"], written := .any, fact := "this NR-U channel was used during the last reporting period" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel occupancy time percentage DL"], written := .any, fact := "the channel resources were used for this share of the time, in percent, for DL traffic of this NR-U channel of the serving cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel occupancy time percentage DL"], written := (.number 100), fact := "the channel resources were used during the whole time between two reports for DL traffic of this NR-U channel of the serving cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Energy Detection Threshold DL"], written := .any, fact := "this is the average threshold of energy detection, in dBm, with which the gNB sensed the channel for DL" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel Occupancy Time Percentage UL"], written := .any, fact := "the channel resources were used for this share of the time, in percent, for UL traffic of this NR-U channel of the serving cell, from the UEs that transmit to this cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel Occupancy Time Percentage UL"], written := (.number 100), fact := "the channel resources were used during the whole time between two reports for UL traffic of this NR-U channel of the serving cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Energy Detection Threshold UL"], written := .any, fact := "this is the average, in dBm, of the greatest thresholds of energy detection that the gNB configured to sense the channel for UL" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Radio Resource Status NR-U"], written := .any, fact := "this is the radio resource status of the NR-U channel" }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusUpdateExample : MessageSent "RESOURCE STATUS UPDATE" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, list "Cell Measurement Result" [[num "Cell ID" 7]]]
  criticality := [("Message Type", .ignore), ("NG-RAN node1 Measurement ID", .reject), ("NG-RAN node2 Measurement ID", .reject)]
  facts := [
    { what := "these are results of the measurements that were asked for" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.22 MOBILITY CHANGE REQUEST -/

/-- The table of 9.1.3.22. -/
def mobilityChangeRequestTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Cell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  must_ "NG-RAN node2 Cell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  may_ "NG-RAN node1 Mobility Parameters" (.elsewhere "38.423 9.2.2.60") (some .ignore),
  must_ "NG-RAN node2 Proposed Mobility Parameters" (.elsewhere "38.423 9.2.2.60") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  .list "SSB Offsets List" .optional (some .ignore) "" none 1 64 [
    may_ "NG-RAN node1 SSB Offset Information" (.elsewhere "38.423 9.2.2.77"),
    must_ "NG-RAN node2 SSB Offset Information" (.elsewhere "38.423 9.2.2.77")]]⟩

/-- What the message of 9.1.3.22, and the values of its IEs, say. -/
def mobilityChangeRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender starts an adaptation of mobility parameters" },
    { ie := ["NG-RAN node1 Mobility Parameters"], written := .any, fact := "this is a change of the configuration in the cell of NG-RAN node1" },
    { ie := ["NG-RAN node2 Proposed Mobility Parameters"], written := .any, fact := "this is a change of the configuration that the sender proposes for the cell of NG-RAN node2" },
    { ie := ["SSB Offsets List", "NG-RAN node1 SSB Offset Information"], written := .any, fact := "this is a change of the configuration in the SSB of NG-RAN node1" },
    { ie := ["SSB Offsets List", "NG-RAN node2 SSB Offset Information"], written := .any, fact := "this is a change of the configuration that the sender proposes for the SSB of NG-RAN node2" }]

/-- An example of this message, with what its sender knows. -/
def mobilityChangeRequestExample : MessageSent "MOBILITY CHANGE REQUEST" where
  ies := [num "NG-RAN node1 Cell ID" 7, num "NG-RAN node2 Cell ID" 7, num "NG-RAN node2 Proposed Mobility Parameters" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Cell ID", .reject), ("NG-RAN node2 Cell ID", .reject)]
  facts := [
    { what := "the sender starts an adaptation of mobility parameters" },
    { what := "this is a change of the configuration that the sender proposes for the cell of NG-RAN node2", ie := ["NG-RAN node2 Proposed Mobility Parameters"] }]

/-! ## 9.1.3.23 MOBILITY CHANGE ACKNOWLEDGE -/

/-- The table of 9.1.3.23. -/
def mobilityChangeAcknowledgeTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Cell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  must_ "NG-RAN node2 Cell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.3.23, and the values of its IEs, say. -/
def mobilityChangeAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the mobility parameters that NG-RAN node1 proposed are accepted" }]

/-- An example of this message, with what its sender knows. -/
def mobilityChangeAcknowledgeExample : MessageSent "MOBILITY CHANGE ACKNOWLEDGE" where
  ies := [num "NG-RAN node1 Cell ID" 7, num "NG-RAN node2 Cell ID" 7]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Cell ID", .reject), ("NG-RAN node2 Cell ID", .reject)]
  facts := [
    { what := "the mobility parameters that NG-RAN node1 proposed are accepted" }]

/-! ## 9.1.3.24 MOBILITY CHANGE FAILURE -/

/-- The table of 9.1.3.24. A list whose range starts from 0 has at least one item when it is there, as in the ASN.1: a range from 0 is its absence. -/
def mobilityChangeFailureTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Cell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  must_ "NG-RAN node2 Cell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Mobility Parameters Modification Range" (.elsewhere "38.423 9.2.2.61") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  .list "NG-RAN node2 SSB Offsets Modification Range" .optional (some .ignore) "" none 1 64 [
    must_ "SSB Index" (.integer [(0, 63)]),
    must_ "SSB Offset Modification Range" (.elsewhere "38.423 9.2.2.78")]]⟩

/-- What the message of 9.1.3.24, and the values of its IEs, say. -/
def mobilityChangeFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the mobility parameters that NG-RAN node1 proposed are refused" }]

/-- An example of this message, with what its sender knows. -/
def mobilityChangeFailureExample : MessageSent "MOBILITY CHANGE FAILURE" where
  ies := [num "NG-RAN node1 Cell ID" 7, num "NG-RAN node2 Cell ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Cell ID", .reject), ("NG-RAN node2 Cell ID", .reject)]
  facts := [
    { what := "the mobility parameters that NG-RAN node1 proposed are refused" }]

/-! ## 9.1.3.25 ACCESS AND MOBILITY INDICATION -/

/-- The table of 9.1.3.25. -/
def accessAndMobilityIndicationTable : Table := ⟨.ignore, [
  .list "RA Report" .optional (some .ignore) "" none 1 64 [
    must_ "RA Report Container" (.octets none),
    may_ "UE Assistant Identifier" (.elsewhere "38.423 9.2.3.16") (some .ignore),
    may_ "NRCell List Container" (.octets none) (some .ignore)],
  .list "Successful HO Report Information" .optional (some .ignore) "" none 1 64 [
    must_ "Successful HO Report Container" (.octets none)],
  .list "Successful PSCell Change Report Information" .optional (some .ignore) "" none 1 64 [
    must_ "Successful PSCell Change Report Container" (.octets none),
    may_ "SN Mobility Information" (.bits 32 32)],
  .list "DL LBT Failure Information List" .optional (some .ignore) "" none 1 64 [
    must_ "DL LBT Failure Information" (.elsewhere "38.423 9.2.3.174")]]⟩

/-- What these IEs of 9.1.3.25 have in them. -/
def accessAndMobilityIndicationContents : List Content := [
    { ie := ["RA Report", "RA Report Container"], held := (.holds ["RA-ReportList"]) },
    { ie := ["RA Report", "NRCell List Container"], held := (.holds ["CellIdListNR"]) },
    { ie := ["Successful HO Report Information", "Successful HO Report Container"], held := (.holds ["SuccessHO-Report"]) },
    { ie := ["Successful PSCell Change Report Information", "Successful PSCell Change Report Container"], held := (.holds ["SuccessPSCell-Report"]) }]

/-- What the message of 9.1.3.25, and the values of its IEs, say. -/
def accessAndMobilityIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is information on access and mobility" },
    { ie := ["Successful PSCell Change Report Information", "SN Mobility Information"], written := .any, fact := "from the MN to the source SN, this is the Mobility Information of the PSCell of the source SN" },
    { ie := ["Successful PSCell Change Report Information", "SN Mobility Information"], written := .any, fact := "from the MN to the target SN, this is the Mobility Information of the PSCell of the target SN" }]

/-- An example of this message, with what its sender knows. -/
def accessAndMobilityIndicationExample : MessageSent "ACCESS AND MOBILITY INDICATION" where
  ies := [list "RA Report" [[group "RA Report Container" [group "RA-ReportList" []]]]]
  criticality := [("Message Type", .ignore)]
  facts := [
    { what := "this is information on access and mobility" }]

end FiveG.Xnap
