import FiveG.F1ap.Statements

/-! F1AP, activity, mobility and CSI-RS coordination of the UE: the tables of 38.473 9.2.2.12 to 9.2.2.21, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.2.12 UE INACTIVITY NOTIFICATION -/

/-- The table of 9.2.2.12. -/
def ueInactivityNotificationTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "DRB Activity List" .mandatory (some .reject) "DRB Activity Item" (some .reject) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    may_ "DRB Activity" (.words ["Active", "Not active"])],
  may_ "SDT Termination Request" (.words ["radio link problem", "normal", "SDT Volume Threshold Crossed"]) (some .ignore)]⟩

/-- What the sender of 9.2.2.12 says. -/
def ueInactivityNotificationMeanings : List MessageMeaning := [
    { ie := ["SDT Termination Request"], written := .any, fact := "for this reason, the end of the SDT under way is asked for" }]

/-- An example of this message, with what its sender knows. -/
def ueInactivityNotificationExample : MessageSent "UE INACTIVITY NOTIFICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Activity List" [[num "DRB ID" 7, word "DRB Activity" "Active"]], word "SDT Termination Request" "radio link problem"]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "for this reason, the end of the SDT under way is asked for", ie := ["SDT Termination Request"] }]

/-! ## 9.2.2.13 NOTIFY -/

/-- The table of 9.2.2.13. -/
def notifyTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "DRB Notify List" .mandatory (some .reject) "DRB Notify Item IEs" (some .reject) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    must_ "Notification Cause" (.words ["Fulfilled", "Not-Fulfilled", "not fulfilled DL", "not fulfilled UL"]),
    may_ "Current QoS Parameters Set Index" (.elsewhere "38.473 9.3.1.124") (some .ignore),
    may_ "TSC Traffic Characteristics Feedback" (.elsewhere "38.473 9.3.1.302") (some .ignore)]]⟩

/-- What the sender of 9.2.2.13 says. -/
def notifyMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the QoS of established DRBs with notification control is no longer fulfilled, or is fulfilled again" },
    { ie := ["DRB Notify List", "Current QoS Parameters Set Index"], written := .any, fact := "this alternative set of QoS parameters is the one fulfilled now" },
    { ie := ["DRB Notify List", "Current QoS Parameters Set Index"], written := (.number 0), fact := "the NG-RAN cannot fulfil even the lowest alternative set of parameters" }]

/-- An example of this message, with what its sender knows. -/
def notifyExample : MessageSent "NOTIFY" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Notify List" [[num "DRB ID" 7, word "Notification Cause" "Fulfilled", num "Current QoS Parameters Set Index" 0]]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the QoS of established DRBs with notification control is no longer fulfilled, or is fulfilled again" },
    { what := "this alternative set of QoS parameters is the one fulfilled now", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] },
    { what := "the NG-RAN cannot fulfil even the lowest alternative set of parameters", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] }]

/-! ## 9.2.2.14 ACCESS SUCCESS -/

/-- The table of 9.2.2.14. -/
def accessSuccessTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "NR CGI" (.elsewhere "38.473 9.3.1.12") (some .reject)]⟩

/-- What the sender of 9.2.2.14 says. -/
def accessSuccessMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the UE has successfully accessed this cell" }]

/-- An example of this message, with what its sender knows. -/
def accessSuccessExample : MessageSent "ACCESS SUCCESS" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the UE has successfully accessed this cell" }]

/-! ## 9.2.2.15 DU-CU CELL SWITCH NOTIFICATION -/

/-- The table of 9.2.2.15. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def duCuCellSwitchNotificationTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cell ID" (.elsewhere "38.473 9.3.1.12") (some .reject),
  .group "LTM Cell Switch Information" .optional (some .ignore) [
    must_ "Joint or DL TCI State ID" (.octets none),
    may_ "UL TCI State ID" (.octets none)],
  .list "TA Information List" .optional (some .ignore) "TA Information Item IEs" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "TA Value" (.integer [(0, 4095)]),
    may_ "Tag ID Pointer" (.octets none) (some .ignore)]]⟩

/-- What these IEs of 9.2.2.15 have in them. -/
def duCuCellSwitchNotificationContents : List Content := [
    { ie := ["LTM Cell Switch Information", "Joint or DL TCI State ID"], held := (.holds ["TCI-StateId"]) },
    { ie := ["LTM Cell Switch Information", "UL TCI State ID"], held := (.holds ["TCI-UL-StateId"]) },
    { ie := ["TA Information List", "Tag ID Pointer"], held := (.holds ["tag-Id-ptr"]) }]

/-- What the sender of 9.2.2.15 says. -/
def duCuCellSwitchNotificationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the cell switch command to the UE is initiated" },
    { ie := ["TA Information List", "TA Value"], written := .any, fact := "this is the TA value that TS 38.213 defines" }]

/-- An example of this message, with what its sender knows. -/
def duCuCellSwitchNotificationExample : MessageSent "DU-CU CELL SWITCH NOTIFICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "TCI-StateId" []], group "UL TCI State ID" [group "TCI-UL-StateId" []]], list "TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the cell switch command to the UE is initiated" },
    { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] }]

/-! ## 9.2.2.16 CU-DU CELL SWITCH NOTIFICATION -/

/-- The table of 9.2.2.16. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def cuDuCellSwitchNotificationTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cell ID" (.elsewhere "38.473 9.3.1.12") (some .reject),
  .group "LTM Cell Switch Information" .optional (some .ignore) [
    must_ "Joint or DL TCI State ID" (.octets none),
    may_ "UL TCI State ID" (.octets none)],
  .list "TA Information List" .optional (some .ignore) "TA Information Item IEs" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "TA Value" (.integer [(0, 4095)]),
    may_ "Tag ID Pointer" (.octets none) (some .ignore)],
  may_ "Last Visited LTM Cells" (.elsewhere "38.473 9.3.1.358") (some .ignore)]⟩

/-- What these IEs of 9.2.2.16 have in them.
Differs: FiveG.F1ap.duCuCellSwitchNotificationContents, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def cuDuCellSwitchNotificationContents : List Content := [
    { ie := ["LTM Cell Switch Information", "Joint or DL TCI State ID"], held := (.holds ["TCI-StateId"]) },
    { ie := ["LTM Cell Switch Information", "UL TCI State ID"], held := (.holds ["TCI-UL-StateId"]) },
    { ie := ["TA Information List", "Tag ID Pointer"], held := (.holds ["tag-Id-ptr"]) }]

/-- What the sender of 9.2.2.16 says.
Differs: FiveG.F1ap.duCuCellSwitchNotificationMeanings, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def cuDuCellSwitchNotificationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the cell switch command to the UE is initiated" },
    { ie := ["TA Information List", "TA Value"], written := .any, fact := "this is the TA value that TS 38.213 defines" }]

/-- An example of this message, with what its sender knows. -/
def cuDuCellSwitchNotificationExample : MessageSent "CU-DU CELL SWITCH NOTIFICATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "TCI-StateId" []], group "UL TCI State ID" [group "TCI-UL-StateId" []]], list "TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the cell switch command to the UE is initiated" },
    { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] }]

/-! ## 9.2.2.17 CU-DU MOBILITY INITIATION REQUEST -/

/-- The table of 9.2.2.17. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/22 in problems.json. -/
def cuDuMobilityInitiationRequestTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .choice "Mobility Initiation" .mandatory (some .reject) [
    .group "Mobility Trigger" .alternative none [
      must_ "Triggering Indication" (.bits 8 8),
      .group "Cell Switch Information" .conditional none [
        must_ "Candidate Cell with Beam Information" (.elsewhere "38.473 9.3.1.348")],
      .group "Early UL Sync Information" .conditional none [
        must_ "Candidate Cell with Beam Information List" (.elsewhere "38.473 9.3.1.349")],
      .group "Early DL Sync Information" .conditional none [
        must_ "Candidate Cell with Beam Information List" (.elsewhere "38.473 9.3.1.349")]],
    .group "Assistance Information" .alternative none [
      .group "Serving Cell Measurements" .mandatory none [
        must_ "Serving Cell ID" (.elsewhere "38.473 9.3.1.12"),
        .list "SSB Index with Measurements List" .mandatory none "SSB Index with Measurements Item" none 1 64 [
          must_ "SSB Index" (.integer [(0, 63)]),
          must_ "Selected Measurement Quantities" (.elsewhere "38.473 9.3.1.350")],
        .list "CSI-RS Measurements List" .optional (some .ignore) "CSI-RS Measurements Item" none 1 192 [
          must_ "CSI-RS Resource ID" (.integer [(0, 192)]),
          must_ "Selected Measurement Quantities" (.elsewhere "38.473 9.3.1.350")]],
      .list "Candidate Cell Measurements List" .mandatory none "Candidate Cell Measurements Item" none 1 8 [
        must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
        .list "SSB Index with Measurements List" .mandatory none "SSB Index with Measurements Item" none 1 64 [
          must_ "SSB Index" (.integer [(0, 63)]),
          must_ "Selected Measurement Quantities" (.elsewhere "38.473 9.3.1.350")],
        .list "CSI-RS Measurements List" .optional (some .ignore) "CSI-RS Measurements Item" none 1 192 [
          must_ "CSI-RS Resource ID" (.integer [(0, 192)]),
          must_ "Selected Measurement Quantities" (.elsewhere "38.473 9.3.1.350")]]]]]⟩

/-- When these IEs of 9.2.2.17 are there. -/
def cuDuMobilityInitiationRequestConditions : List PresenceCondition := [
    { ie := ["Mobility Trigger", "Cell Switch Information"], when := (.bit "Triggering Indication" 3) },
    { ie := ["Mobility Trigger", "Early UL Sync Information"], when := (.bit "Triggering Indication" 1) },
    { ie := ["Mobility Trigger", "Early DL Sync Information"], when := (.bit "Triggering Indication" 2) }]

/-- What the sender of 9.2.2.17 says. -/
def cuDuMobilityInitiationRequestMeanings : List MessageMeaning := [
    { ie := ["Mobility Trigger", "Triggering Indication"], written := (.bit 1 true), fact := "the procedure is triggered for an early UL synchronisation" },
    { ie := ["Mobility Trigger", "Triggering Indication"], written := (.bit 1 false), fact := "the procedure is triggered for an early UL synchronisation", so := false },
    { ie := ["Mobility Trigger", "Triggering Indication"], written := (.bit 2 true), fact := "the procedure is triggered for an early DL synchronisation" },
    { ie := ["Mobility Trigger", "Triggering Indication"], written := (.bit 2 false), fact := "the procedure is triggered for an early DL synchronisation", so := false },
    { ie := ["Mobility Trigger", "Triggering Indication"], written := (.bit 3 true), fact := "the procedure is triggered for a cell switch" },
    { ie := ["Mobility Trigger", "Triggering Indication"], written := (.bit 3 false), fact := "the procedure is triggered for a cell switch", so := false }]

/-- An example of this message, with what its sender knows. -/
def cuDuMobilityInitiationRequestExample : MessageSent "CU-DU MOBILITY INITIATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "11100000", group "Cell Switch Information" [num "Candidate Cell with Beam Information" 7], group "Early UL Sync Information" [num "Candidate Cell with Beam Information List" 7], group "Early DL Sync Information" [num "Candidate Cell with Beam Information List" 7]]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the procedure is triggered for an early UL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] },
    { what := "the procedure is triggered for an early DL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] },
    { what := "the procedure is triggered for a cell switch", ie := ["Mobility Trigger", "Triggering Indication"] }]

/-! ## 9.2.2.18 DU-CU CSI-RS COORDINATION REQUEST -/

/-- The table of 9.2.2.18. -/
def duCuCsiRsCoordinationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "CSI-RS Resource Coordination List" .mandatory (some .ignore) "CSI-RS ResourceCoordination Request Item" none 1 112 [
    must_ "LTM CSI Resource Configuration ID" (.integer [(0, 111)]),
    must_ "Transmission Request" (.words ["activate", "deactivate"]),
    .list "TCI State Information List" .optional none "TCI State Information Item" none 1 512 [
      must_ "Joint or DL TCI State ID" (.octets none)]]]⟩

/-- What these IEs of 9.2.2.18 have in them. -/
def duCuCsiRsCoordinationRequestContents : List Content := [
    { ie := ["CSI-RS Resource Coordination List", "TCI State Information List", "Joint or DL TCI State ID"], held := (.holds ["TCI-StateId"]) }]

/-- What the sender of 9.2.2.18 says. -/
def duCuCsiRsCoordinationRequestMeanings : List MessageMeaning := [
    { ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], written := .any, fact := "the semi-persistent CSI-RS resource is transmitted in these TCI states" }]

/-- What the receiver of 9.2.2.18 does with these IEs. -/
def duCuCsiRsCoordinationRequestDuties : List ReceiverDuty := [
    { ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], deed := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines" }]

/-- An example of this message, with what its sender knows. -/
def duCuCsiRsCoordinationRequestExample : MessageSent "DU-CU CSI-RS COORDINATION REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Resource Coordination List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] }]

/-! ## 9.2.2.19 DU-CU CSI-RS COORDINATION RESPONSE -/

/-- The table of 9.2.2.19. -/
def duCuCsiRsCoordinationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "CSI-RS Coordination Result List" .mandatory (some .ignore) "CSI-RS Coordination Result Item IEs" none 1 112 [
    must_ "LTM CSI Resource Configuration ID" (.integer [(0, 111)]),
    must_ "Transmission Status" (.words ["activated", "deactivated"])]]⟩

/-- An example of this message, with what its sender knows. -/
def duCuCsiRsCoordinationResponseExample : MessageSent "DU-CU CSI-RS COORDINATION RESPONSE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Result List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Status" "activated"]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.2.20 CU-DU CSI-RS COORDINATION REQUEST -/

/-- The table of 9.2.2.20. -/
def cuDuCsiRsCoordinationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "CSI-RS Coordination Request List" .mandatory (some .ignore) "CSI-RS Coordination Request Item" none 1 112 [
    must_ "LTM CSI Resource Configuration ID" (.integer [(0, 111)]),
    must_ "Transmission Request" (.words ["activate", "deactivate"]),
    .list "TCI State Information List" .optional none "TCI State Information Item" none 1 512 [
      must_ "Joint or DL TCI State ID" (.octets none)]]]⟩

/-- What these IEs of 9.2.2.20 have in them. -/
def cuDuCsiRsCoordinationRequestContents : List Content := [
    { ie := ["CSI-RS Coordination Request List", "TCI State Information List", "Joint or DL TCI State ID"], held := (.holds ["TCI-StateId"]) }]

/-- What the sender of 9.2.2.20 says. -/
def cuDuCsiRsCoordinationRequestMeanings : List MessageMeaning := [
    { ie := ["CSI-RS Coordination Request List", "TCI State Information List"], written := .any, fact := "the semi-persistent CSI-RS resource is transmitted in these TCI states" }]

/-- What the receiver of 9.2.2.20 does with these IEs. -/
def cuDuCsiRsCoordinationRequestDuties : List ReceiverDuty := [
    { ie := ["CSI-RS Coordination Request List", "TCI State Information List"], deed := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines" }]

/-- An example of this message, with what its sender knows. -/
def cuDuCsiRsCoordinationRequestExample : MessageSent "CU-DU CSI-RS COORDINATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Request List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] }]

/-! ## 9.2.2.21 CU-DU CSI-RS COORDINATION RESPONSE -/

/-- The table of 9.2.2.21. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/5 in problems.json.
Differs: FiveG.F1ap.duCuCsiRsCoordinationResponseTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def cuDuCsiRsCoordinationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "CSI-RS Coordination Result List" .mandatory (some .ignore) "CSI-RS Coordination Result Item IEs" none 1 112 [
    must_ "LTM CSI Resource Configuration ID" (.integer [(0, 111)]),
    must_ "Transmission Status" (.words ["activated", "deactivated"])]]⟩

/-- An example of this message, with what its sender knows. -/
def cuDuCsiRsCoordinationResponseExample : MessageSent "CU-DU CSI-RS COORDINATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Result List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Status" "activated"]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

end FiveG.F1ap
