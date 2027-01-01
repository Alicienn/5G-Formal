import FiveG.F1ap.Statements

/-! F1AP, coordination, status, removal and TA information: the tables of 38.473 9.2.1.13 to 9.2.1.26, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.1.13 GNB-DU RESOURCE COORDINATION REQUEST -/

/-- The table of 9.2.1.13. -/
def gnbDuResourceCoordinationRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Request type" (.words ["offer", "execution"]) (some .reject),
  must_ "E-UTRA - NR Cell Resource Coordination Request Container" (.octets none) (some .reject),
  may_ "Ignore Coordination Request Container" (.words ["yes"]) (some .reject)]⟩

/-- What these IEs of 9.2.1.13 have in them. -/
def gnbDuResourceCoordinationRequestContents : List Content := [
    { ie := ["E-UTRA - NR Cell Resource Coordination Request Container"], held := (.holds ["X2AP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST"]), when := (.fact "this is the EN-DC case") },
    { ie := ["E-UTRA - NR Cell Resource Coordination Request Container"], held := (.holds ["XnAP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST"]), when := (.fact "this is an NG-RAN case") }]

/-- An example of this message, with what its sender knows. -/
def gnbDuResourceCoordinationRequestExample : MessageSent "GNB-DU RESOURCE COORDINATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, word "Request type" "offer", group "E-UTRA - NR Cell Resource Coordination Request Container" [group "X2AP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" [], group "XnAP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" []]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Request type", .reject)]
  facts := [
    { what := "this is the EN-DC case" },
    { what := "this is an NG-RAN case" }]

/-! ## 9.2.1.14 GNB-DU RESOURCE COORDINATION RESPONSE -/

/-- The table of 9.2.1.14. -/
def gnbDuResourceCoordinationResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "E-UTRA - NR Cell Resource Coordination Response Container" (.octets none) (some .reject)]⟩

/-- What these IEs of 9.2.1.14 have in them. -/
def gnbDuResourceCoordinationResponseContents : List Content := [
    { ie := ["E-UTRA - NR Cell Resource Coordination Response Container"], held := (.holds ["X2AP E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE"]), when := (.fact "this is the EN-DC case") },
    { ie := ["E-UTRA - NR Cell Resource Coordination Response Container"], held := (.holds ["XnAP E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE"]), when := (.fact "this is an NG-RAN case") }]

/-- An example of this message, with what its sender knows. -/
def gnbDuResourceCoordinationResponseExample : MessageSent "GNB-DU RESOURCE COORDINATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, group "E-UTRA - NR Cell Resource Coordination Response Container" [group "X2AP E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE" [], group "XnAP E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE" []]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("E-UTRA - NR Cell Resource Coordination Response Container", .reject)]
  facts := [
    { what := "this is the EN-DC case" },
    { what := "this is an NG-RAN case" }]

/-! ## 9.2.1.15 GNB-DU STATUS INDICATION -/

/-- The table of 9.2.1.15. -/
def gnbDuStatusIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "gNB-DU Overload Information" (.words ["overloaded", "not-overloaded"]) (some .reject),
  may_ "IAB Congestion Indication" (.elsewhere "38.473 9.3.1.227") (some .ignore)]⟩

/-- What the sender of 9.2.1.15 says. -/
def gnbDuStatusIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the overload status of the gNB-DU" }]

/-- An example of this message, with what its sender knows. -/
def gnbDuStatusIndicationExample : MessageSent "GNB-DU STATUS INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, word "gNB-DU Overload Information" "overloaded"]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("gNB-DU Overload Information", .reject)]
  facts := [
    { what := "this is the overload status of the gNB-DU" }]

/-! ## 9.2.1.16 F1 REMOVAL REQUEST -/

/-- The table of 9.2.1.16. -/
def f1RemovalRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def f1RemovalRequestExample : MessageSent "F1 REMOVAL REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject)]

/-! ## 9.2.1.17 F1 REMOVAL RESPONSE -/

/-- The table of 9.2.1.17. -/
def f1RemovalResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.1.17 says. -/
def f1RemovalResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender acknowledges that the removal of the interface instance begins" }]

/-- An example of this message, with what its sender knows. -/
def f1RemovalResponseExample : MessageSent "F1 REMOVAL RESPONSE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Criticality Diagnostics", .ignore)]
  facts := [
    { what := "the sender acknowledges that the removal of the interface instance begins" }]

/-! ## 9.2.1.18 F1 REMOVAL FAILURE -/

/-- The table of 9.2.1.18. -/
def f1RemovalFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.1.18 says. -/
def f1RemovalFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender cannot accept the removal of the interface instance" }]

/-- An example of this message, with what its sender knows. -/
def f1RemovalFailureExample : MessageSent "F1 REMOVAL FAILURE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the sender cannot accept the removal of the interface instance" }]

/-! ## 9.2.1.19 NETWORK ACCESS RATE REDUCTION -/

/-- The table of 9.2.1.19. -/
def networkAccessRateReductionTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "UAC Assistance Information" (.elsewhere "38.473 9.3.1.83") (some .reject)]⟩

/-- What the sender of 9.2.1.19 says. -/
def networkAccessRateReductionMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "UEs have to access the network at a lower rate" }]

/-- An example of this message, with what its sender knows. -/
def networkAccessRateReductionExample : MessageSent "NETWORK ACCESS RATE REDUCTION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "UAC Assistance Information" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("UAC Assistance Information", .reject)]
  facts := [
    { what := "UEs have to access the network at a lower rate" }]

/-! ## 9.2.1.20 RESOURCE STATUS REQUEST -/

/-- The table of 9.2.1.20. -/
def resourceStatusRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "gNB-CU Measurement ID" (.integer [(0, 4095)]) (some .reject),
  if_ "gNB-DU Measurement ID" (.integer [(0, 4095)]) (some .ignore),
  must_ "Registration Request" (.words ["start", "stop", "add"]) (some .ignore),
  if_ "Report Characteristics" (.bits 32 32) (some .ignore),
  .list "Cell To Report List" .optional (some .ignore) "Cell To Report Item" none 1 512 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    .list "SSB To Report List" .optional none "SSB To Report Item" none 1 64 [
      must_ "SSB index" (.integer [(0, 63)])],
    .list "Slice To Report List" .optional none "Slice To Report Item" none 1 12 [
      must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
      .list "S-NSSAI List" .mandatory none "S-NSSAI Item" none 1 1024 [
        must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38")]]],
  may_ "Reporting Periodicity" (.words ["500ms", "1000ms", "2000ms", "5000ms", "10000ms"]) (some .ignore)]⟩

/-- When these IEs of 9.2.1.20 are there. -/
def resourceStatusRequestConditions : List PresenceCondition := [
    { ie := ["gNB-DU Measurement ID"], when := (.is "Registration Request" ["stop", "add"]) },
    { ie := ["Report Characteristics"], when := (.is "Registration Request" ["start"]) }]

/-- What the sender of 9.2.1.20 says. -/
def resourceStatusRequestMeanings : List MessageMeaning := [
    { ie := ["gNB-CU Measurement ID"], written := .any, fact := "the gNB-CU allocated this ID" },
    { ie := ["gNB-DU Measurement ID"], written := .any, fact := "the gNB-DU allocated this ID" },
    { ie := ["Registration Request"], written := .any, fact := "this is the kind of request for which the resource status is needed" },
    { ie := ["Report Characteristics"], written := (.bit 1 true), fact := "the gNB-DU is asked to report PRB Periodic" },
    { ie := ["Report Characteristics"], written := (.bit 1 false), fact := "the gNB-DU is asked to report PRB Periodic", so := false },
    { ie := ["Report Characteristics"], written := (.bit 2 true), fact := "the gNB-DU is asked to report TNL Capacity Ind Periodic" },
    { ie := ["Report Characteristics"], written := (.bit 2 false), fact := "the gNB-DU is asked to report TNL Capacity Ind Periodic", so := false },
    { ie := ["Report Characteristics"], written := (.bit 3 true), fact := "the gNB-DU is asked to report Composite Available Capacity Periodic" },
    { ie := ["Report Characteristics"], written := (.bit 3 false), fact := "the gNB-DU is asked to report Composite Available Capacity Periodic", so := false },
    { ie := ["Report Characteristics"], written := (.bit 4 true), fact := "the gNB-DU is asked to report HW LoadInd Periodic" },
    { ie := ["Report Characteristics"], written := (.bit 4 false), fact := "the gNB-DU is asked to report HW LoadInd Periodic", so := false },
    { ie := ["Report Characteristics"], written := (.bit 5 true), fact := "the gNB-DU is asked to report Number of Active UEs Periodic" },
    { ie := ["Report Characteristics"], written := (.bit 5 false), fact := "the gNB-DU is asked to report Number of Active UEs Periodic", so := false },
    { ie := ["Report Characteristics"], written := (.bit 6 true), fact := "the gNB-DU is asked to report NR-U Channel List Periodic" },
    { ie := ["Report Characteristics"], written := (.bit 6 false), fact := "the gNB-DU is asked to report NR-U Channel List Periodic", so := false },
    { ie := ["Report Characteristics"], written := (.bit 7 true), fact := "the gNB-DU is asked to report Energy Cost" },
    { ie := ["Report Characteristics"], written := (.bit 7 false), fact := "the gNB-DU is asked to report Energy Cost", so := false },
    { ie := ["Cell To Report List"], written := .any, fact := "the request applies to these cells" },
    { ie := ["Cell To Report List", "SSB To Report List"], written := .any, fact := "the request applies to these SSBs" },
    { ie := ["Cell To Report List", "Slice To Report List"], written := .any, fact := "the request applies to these S-NSSAIs" },
    { ie := ["Cell To Report List", "Slice To Report List", "PLMN Identity"], written := .any, fact := "the cell broadcasts this PLMN" },
    { ie := ["Reporting Periodicity"], written := .any, fact := "the measurements asked for can be reported with this period" }]

/-- What the receiver of 9.2.1.20 does with these IEs. -/
def resourceStatusRequestDuties : List ReceiverDuty := [
    { ie := ["Report Characteristics"], deed := "takes account of a bit after the seventh one", yes := false },
    { ie := ["Reporting Periodicity"], deed := "averages a measurement object, for which it supports this, over another length than this period", when := (.not (.is "Registration Request" ["add"])), yes := false },
    { ie := ["Reporting Periodicity"], deed := "uses the IE", when := (.is "Registration Request" ["add"]), yes := false }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusRequestExample : MessageSent "RESOURCE STATUS REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, word "Registration Request" "stop", list "Cell To Report List" [[num "Cell ID" 7]], word "Reporting Periodicity" "500ms"]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("gNB-CU Measurement ID", .reject)]
  facts := [
    { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
    { what := "this is the kind of request for which the resource status is needed", ie := ["Registration Request"] },
    { what := "the request applies to these cells", ie := ["Cell To Report List"] }]

/-! ## 9.2.1.21 RESOURCE STATUS RESPONSE -/

/-- The table of 9.2.1.21. -/
def resourceStatusResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "gNB-CU Measurement ID" (.integer [(0, 4095)]) (some .reject),
  must_ "gNB-DU Measurement ID" (.integer [(0, 4095)]) (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.1.21 says. -/
def resourceStatusResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the measurement asked for has begun successfully" },
    { ie := ["gNB-CU Measurement ID"], written := .any, fact := "the gNB-CU allocated this ID" },
    { ie := ["gNB-DU Measurement ID"], written := .any, fact := "the gNB-DU allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusResponseExample : MessageSent "RESOURCE STATUS RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("gNB-CU Measurement ID", .reject)]
  facts := [
    { what := "the measurement asked for has begun successfully" },
    { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] }]

/-! ## 9.2.1.22 RESOURCE STATUS FAILURE -/

/-- The table of 9.2.1.22. -/
def resourceStatusFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "gNB-CU Measurement ID" (.integer [(0, 4095)]) (some .reject),
  must_ "gNB-DU Measurement ID" (.integer [(0, 4095)]) (some .ignore),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.1.22 says. -/
def resourceStatusFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "there is a measurement object asked for whose measurement cannot be started" },
    { ie := ["gNB-CU Measurement ID"], written := .any, fact := "the gNB-CU allocated this ID" },
    { ie := ["gNB-DU Measurement ID"], written := .any, fact := "the gNB-DU allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusFailureExample : MessageSent "RESOURCE STATUS FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("gNB-CU Measurement ID", .reject)]
  facts := [
    { what := "there is a measurement object asked for whose measurement cannot be started" },
    { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] }]

/-! ## 9.2.1.23 RESOURCE STATUS UPDATE -/

/-- The table of 9.2.1.23. -/
def resourceStatusUpdateTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "gNB-CU Measurement ID" (.integer [(0, 4095)]) (some .reject),
  must_ "gNB-DU Measurement ID" (.integer [(0, 4095)]) (some .ignore),
  may_ "Hardware Load Indicator" (.elsewhere "38.473 9.3.1.136") (some .ignore),
  may_ "TNL Capacity Indicator" (.elsewhere "38.473 9.3.1.128") (some .ignore),
  .list "Cell Measurement Result" .optional (some .ignore) "Cell Measurement Result Item" none 1 512 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    may_ "Radio Resource Status" (.elsewhere "38.473 9.3.1.129"),
    may_ "Composite Available Capacity Group" (.elsewhere "38.473 9.3.1.130"),
    may_ "Slice Available Capacity" (.elsewhere "38.473 9.3.1.134"),
    may_ "Number of Active UEs" (.elsewhere "38.473 9.3.1.135"),
    .list "NR-U Channel List" .optional (some .ignore) "NR-U Channel Item" none 1 16 [
      must_ "NR-U Channel ID" (.integer [(1, 16)]),
      must_ "Channel Occupancy Time Percentage DL" (.integer [(0, 100)]),
      must_ "Energy Detection Threshold DL" (.integer [(-100, -50)]),
      may_ "Channel Occupancy Time Percentage UL" (.integer [(0, 100)]) (some .ignore),
      may_ "Radio Resource Status NR-U" (.elsewhere "38.473 9.3.1.295") (some .ignore)]],
  .group "Node Associated Info Result" .optional (some .ignore) [
    may_ "Energy Cost" (.integer [(0, 10000)])]]⟩

/-- What the sender of 9.2.1.23 says. -/
def resourceStatusUpdateMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are results of the measurements asked for" },
    { ie := ["gNB-CU Measurement ID"], written := .any, fact := "the gNB-CU allocated this ID" },
    { ie := ["gNB-DU Measurement ID"], written := .any, fact := "the gNB-DU allocated this ID" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "NR-U Channel ID"], written := .any, fact := "in this part of the NR-U Channel Bandwidth, the access procedure for shared spectrum was performed during the last reporting period" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel Occupancy Time Percentage DL"], written := .any, fact := "the channel resources were used for this share of the time, in percent, for DL traffic of this NR-U channel of the serving cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel Occupancy Time Percentage DL"], written := (.number 100), fact := "the channel resources were used during the whole time between two reports for DL traffic of this NR-U channel of the serving cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel Occupancy Time Percentage UL"], written := .any, fact := "the channel resources were used for this share of the time, in percent, for UL traffic of this NR-U channel of the serving cell, from the UEs that transmit to this cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Channel Occupancy Time Percentage UL"], written := (.number 100), fact := "the channel resources were used during the whole time between two reports for UL traffic of this NR-U channel of the serving cell, from the UEs that transmit to this cell" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Energy Detection Threshold DL"], written := .any, fact := "this is the average threshold of energy detection, in dBm, with which the gNB sensed the channel for DL" },
    { ie := ["Cell Measurement Result", "NR-U Channel List", "Radio Resource Status NR-U"], written := .any, fact := "this is the radio resource status of the NR-U channel" },
    { ie := ["Node Associated Info Result", "Energy Cost"], written := .any, fact := "this is the index of energy consumption measured at the gNB-DU for the whole node" },
    { ie := ["Node Associated Info Result", "Energy Cost"], written := (.number 0), fact := "the energy consumption is the least that was measured" },
    { ie := ["Node Associated Info Result", "Energy Cost"], written := (.number 10000), fact := "the energy consumption is the greatest that was measured" }]

/-- An example of this message, with what its sender knows. -/
def resourceStatusUpdateExample : MessageSent "RESOURCE STATUS UPDATE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, list "Cell Measurement Result" [[num "Cell ID" 7, list "NR-U Channel List" [[num "NR-U Channel ID" 1, num "Channel Occupancy Time Percentage DL" 1, below "Energy Detection Threshold DL" 100]]]]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("gNB-CU Measurement ID", .reject)]
  facts := [
    { what := "these are results of the measurements asked for" },
    { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
    { what := "in this part of the NR-U Channel Bandwidth, the access procedure for shared spectrum was performed during the last reporting period", ie := ["Cell Measurement Result", "NR-U Channel List", "NR-U Channel ID"], place := [1, 1] }]

/-! ## 9.2.1.24 DU-CU TA INFORMATION TRANSFER -/

/-- The table of 9.2.1.24. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def duCuTaInformationTransferTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "DU to CU TA Information List" .mandatory (some .ignore) "DU to CU TA Information Item IEs" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "TA Value" (.integer [(0, 4095)]),
    must_ "Preamble Index" (.integer [(0, 63)]),
    must_ "RA-RNTI" (.integer [(0, 65535)]),
    must_ "Source gNB-DU ID" (.elsewhere "38.473 9.3.1.9"),
    may_ "Tag ID Pointer" (.octets none),
    may_ "LTM gNB ID" (.elsewhere "38.473 9.3.1.305") (some .ignore)]]⟩

/-- What these IEs of 9.2.1.24 have in them. -/
def duCuTaInformationTransferContents : List Content := [
    { ie := ["DU to CU TA Information List", "Tag ID Pointer"], held := (.holds ["tag-Id-ptr"]) }]

/-- What the sender of 9.2.1.24 says. -/
def duCuTaInformationTransferMeanings : List MessageMeaning := [
    { ie := ["DU to CU TA Information List", "TA Value"], written := .any, fact := "this is the TA value that TS 38.213 defines" },
    { ie := ["DU to CU TA Information List", "RA-RNTI"], written := .any, fact := "this is the RA-RNTI of TS 38.321" }]

/-- An example of this message, with what its sender knows. -/
def duCuTaInformationTransferExample : MessageSent "DU-CU TA INFORMATION TRANSFER" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "DU to CU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, num "Source gNB-DU ID" 7, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("DU to CU TA Information List", .ignore)]
  facts := [
    { what := "this is the TA value that TS 38.213 defines", ie := ["DU to CU TA Information List", "TA Value"], place := [1] },
    { what := "this is the RA-RNTI of TS 38.321", ie := ["DU to CU TA Information List", "RA-RNTI"], place := [1] }]

/-! ## 9.2.1.25 CU-DU TA INFORMATION TRANSFER -/

/-- The table of 9.2.1.25. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def cuDuTaInformationTransferTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "CU to DU TA Information List" .mandatory (some .ignore) "CU to DU TA Information Item IEs" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "TA Value" (.integer [(0, 4095)]),
    must_ "Preamble Index" (.integer [(0, 63)]),
    must_ "RA-RNTI" (.integer [(0, 65535)]),
    may_ "Tag ID Pointer" (.octets none)]]⟩

/-- What these IEs of 9.2.1.25 have in them. -/
def cuDuTaInformationTransferContents : List Content := [
    { ie := ["CU to DU TA Information List", "Tag ID Pointer"], held := (.holds ["tag-Id-ptr"]) }]

/-- What the sender of 9.2.1.25 says. -/
def cuDuTaInformationTransferMeanings : List MessageMeaning := [
    { ie := ["CU to DU TA Information List", "TA Value"], written := .any, fact := "this is the TA value that TS 38.213 defines" },
    { ie := ["CU to DU TA Information List", "RA-RNTI"], written := .any, fact := "this is the RA-RNTI of TS 38.321" }]

/-- An example of this message, with what its sender knows. -/
def cuDuTaInformationTransferExample : MessageSent "CU-DU TA INFORMATION TRANSFER" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "CU to DU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("CU to DU TA Information List", .ignore)]
  facts := [
    { what := "this is the TA value that TS 38.213 defines", ie := ["CU to DU TA Information List", "TA Value"], place := [1] },
    { what := "this is the RA-RNTI of TS 38.321", ie := ["CU to DU TA Information List", "RA-RNTI"], place := [1] }]

/-! ## 9.2.1.26 RACH INDICATION -/

/-- The table of 9.2.1.26. -/
def rachIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "RA Report Indication List" .mandatory (some .reject) "RA Report Indication List Item" none 1 64 [
    must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4")]]⟩

/-- What the sender of 9.2.1.26 says. -/
def rachIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU has performed these random access procedures" }]

/-- An example of this message, with what its sender knows. -/
def rachIndicationExample : MessageSent "RACH INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "RA Report Indication List" [[num "gNB-CU UE F1AP ID" 7]]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("RA Report Indication List", .reject)]
  facts := [
    { what := "the gNB-DU has performed these random access procedures" }]

end FiveG.F1ap
