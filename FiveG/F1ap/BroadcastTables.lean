import FiveG.F1ap.Statements

/-! F1AP, the MBS broadcast context: the tables of 38.473 9.2.13.1 to 9.2.13.9, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.13.1 BROADCAST CONTEXT SETUP REQUEST -/

/-- The table of 9.2.13.1. -/
def broadcastContextSetupRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "MBS Session ID" (.elsewhere "38.473 9.3.1.218") (some .reject),
  may_ "MBS Service Area" (.elsewhere "38.473 9.3.1.222") (some .reject),
  must_ "MBS CU to DU RRC Information" (.elsewhere "38.473 9.3.1.225") (some .reject),
  must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38") (some .reject),
  .list "Broadcast MRB To Be Setup List" .mandatory (some .reject) "Broadcast MRB to Be Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB QoS Information" (.elsewhere "38.473 9.3.1.45"),
    .list "MBS QoS Flows Mapped to MRB Item" .mandatory none "" none 1 64 [
      must_ "MBS QoS Flow Identifier" (.elsewhere "38.473 9.3.1.63"),
      must_ "MBS QoS Flow Level QoS Parameters" (.elsewhere "38.473 9.3.1.45")],
    must_ "BC Bearer Context F1-U TNL Info at CU" (.elsewhere "38.473 9.3.2.7")],
  may_ "Supported UE Type List" (.elsewhere "38.473 9.3.1.290") (some .ignore),
  may_ "Associated Session ID" (.elsewhere "38.473 9.3.1.309") (some .ignore),
  may_ "RAN Sharing Assistance Information" (.elsewhere "38.473 9.3.1.345") (some .ignore)]⟩

/-- What the sender of 9.2.13.1 says. -/
def broadcastContextSetupRequestMeanings : List MessageMeaning := [
    { ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], written := .any, fact := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1" }]

/-- An example of this message, with what its sender knows. -/
def broadcastContextSetupRequestExample : MessageSent "BROADCAST CONTEXT SETUP REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("MBS Session ID", .reject)]
  facts := [
    { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }]

/-! ## 9.2.13.2 BROADCAST CONTEXT SETUP RESPONSE -/

/-- The table of 9.2.13.2. -/
def broadcastContextSetupResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  .list "Broadcast MRB Setup List" .mandatory (some .reject) "Broadcast MRB Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "BC Bearer Context F1-U TNL Info at DU" (.elsewhere "38.473 9.3.2.7")],
  .list "Broadcast MRB Failed To Be Setup List" .optional (some .ignore) "Broadcast MRB Failed To Be Setup Item IEs" (some .ignore) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Broadcast Area Scope" (.elsewhere "38.473 9.3.1.287") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.13.2 says. -/
def broadcastContextSetupResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the broadcast context is set up" },
    { ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], written := .any, fact := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs" }]

/-- An example of this message, with what its sender knows. -/
def broadcastContextSetupResponseExample : MessageSent "BROADCAST CONTEXT SETUP RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the broadcast context is set up" },
    { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }]

/-! ## 9.2.13.3 BROADCAST CONTEXT SETUP FAILURE -/

/-- The table of 9.2.13.3. -/
def broadcastContextSetupFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  may_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .ignore),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.13.3 says. -/
def broadcastContextSetupFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the setup of the broadcast context was unsuccessful" }]

/-- An example of this message, with what its sender knows. -/
def broadcastContextSetupFailureExample : MessageSent "BROADCAST CONTEXT SETUP FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .ignore)]
  facts := [
    { what := "the setup of the broadcast context was unsuccessful" }]

/-! ## 9.2.13.4 BROADCAST CONTEXT RELEASE COMMAND -/

/-- The table of 9.2.13.4. -/
def broadcastContextReleaseCommandTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def broadcastContextReleaseCommandExample : MessageSent "BROADCAST CONTEXT RELEASE COMMAND" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]

/-! ## 9.2.13.5 BROADCAST CONTEXT RELEASE COMPLETE -/

/-- The table of 9.2.13.5. -/
def broadcastContextReleaseCompleteTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.13.5 says. -/
def broadcastContextReleaseCompleteMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the broadcast context is released" }]

/-- An example of this message, with what its sender knows. -/
def broadcastContextReleaseCompleteExample : MessageSent "BROADCAST CONTEXT RELEASE COMPLETE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the broadcast context is released" }]

/-! ## 9.2.13.5a BROADCAST CONTEXT RELEASE REQUEST -/

/-- The table of 9.2.13.5a.
Differs: FiveG.F1ap.broadcastContextReleaseCommandTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def broadcastContextReleaseRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def broadcastContextReleaseRequestExample : MessageSent "BROADCAST CONTEXT RELEASE REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]

/-! ## 9.2.13.6 BROADCAST CONTEXT MODIFICATION REQUEST -/

/-- The table of 9.2.13.6. -/
def broadcastContextModificationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  may_ "MBS Service Area" (.elsewhere "38.473 9.3.1.222") (some .reject),
  must_ "MBS CU to DU RRC Information" (.elsewhere "38.473 9.3.1.225") (some .reject),
  .list "Broadcast MRB To Be Setup List" .optional (some .reject) "Broadcast MRB to Be Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB QoS Information" (.elsewhere "38.473 9.3.1.45"),
    .list "MBS QoS Flows Mapped to MRB Item" .mandatory none "" none 1 64 [
      must_ "MBS QoS Flow Identifier" (.elsewhere "38.473 9.3.1.63"),
      must_ "MBS QoS Flow Level QoS Parameters" (.elsewhere "38.473 9.3.1.45")],
    must_ "BC Bearer Context F1-U TNL Info at CU" (.elsewhere "38.473 9.3.2.7")],
  .list "Broadcast MRB To Be Modified List" .optional (some .reject) "Broadcast MRB to Be Modified Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "MRB QoS Information" (.elsewhere "38.473 9.3.1.45"),
    .list "MBS QoS Flows Mapped to MRB Item" .optional none "" none 1 64 [
      must_ "MBS QoS Flow Identifier" (.elsewhere "38.473 9.3.1.63"),
      must_ "MBS QoS Flow Level QoS Parameters" (.elsewhere "38.473 9.3.1.45")],
    may_ "BC Bearer Context F1-U TNL Info at CU" (.elsewhere "38.473 9.3.2.7")],
  .list "Broadcast MRB To Be Released List" .optional (some .reject) "Broadcast MRB to Be Released Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224")],
  may_ "Supported UE Type List" (.elsewhere "38.473 9.3.1.290") (some .ignore)]⟩

/-- What the sender of 9.2.13.6 says. -/
def broadcastContextModificationRequestMeanings : List MessageMeaning := [
    { ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], written := .any, fact := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1" },
    { ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], written := .any, fact := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1" },
    { ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], written := .any, fact := "these endpoints are updated" }]

/-- What the receiver of 9.2.13.6 does with these IEs. -/
def broadcastContextModificationRequestDuties : List ReceiverDuty := [
    { ie := ["MBS Service Area"], deed := "lets the IE replace all the MBS Service Area information that it received before" }]

/-- An example of this message, with what its sender knows. -/
def broadcastContextModificationRequestExample : MessageSent "BROADCAST CONTEXT MODIFICATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Service Area" 7, num "MBS CU to DU RRC Information" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], list "Broadcast MRB To Be Modified List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at CU" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
    { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
    { what := "these endpoints are updated", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }]

/-! ## 9.2.13.7 BROADCAST CONTEXT MODIFICATION RESPONSE -/

/-- The table of 9.2.13.7. -/
def broadcastContextModificationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  .list "Broadcast MRB Setup List" .optional (some .reject) "Broadcast MRB Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "BC Bearer Context F1-U TNL Info at DU" (.elsewhere "38.473 9.3.2.7")],
  .list "Broadcast MRB Failed To Be Setup List" .optional (some .ignore) "Broadcast MRB Failed To Be Setup Item IEs" (some .ignore) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "Broadcast MRB Modified List" .optional (some .reject) "Broadcast MRB Modified Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "BC Bearer Context F1-U TNL Info at DU" (.elsewhere "38.473 9.3.2.7")],
  .list "Broadcast MRB Failed To Be Modified List" .optional (some .ignore) "Broadcast MRB Failed To Be Modified Item IEs" (some .ignore) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "Broadcast Area Scope" (.elsewhere "38.473 9.3.1.287") (some .ignore)]⟩

/-- What the sender of 9.2.13.7 says. -/
def broadcastContextModificationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the broadcast context is modified" },
    { ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], written := .any, fact := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs" },
    { ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], written := .any, fact := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs" },
    { ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], written := .any, fact := "these endpoints are updated" }]

/-- An example of this message, with what its sender knows. -/
def broadcastContextModificationResponseExample : MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Modified List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the broadcast context is modified" },
    { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    { what := "these endpoints are updated", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }]

/-! ## 9.2.13.8 BROADCAST CONTEXT MODIFICATION FAILURE -/

/-- The table of 9.2.13.8. -/
def broadcastContextModificationFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.13.8 says. -/
def broadcastContextModificationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the modification of the broadcast context has failed" }]

/-- An example of this message, with what its sender knows. -/
def broadcastContextModificationFailureExample : MessageSent "BROADCAST CONTEXT MODIFICATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the modification of the broadcast context has failed" }]

/-! ## 9.2.13.9 BROADCAST TRANSPORT RESOURCE REQUEST -/

/-- The table of 9.2.13.9. -/
def broadcastTransportResourceRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  .list "Broadcast MRB Transport Request List" .optional (some .reject) "Broadcast MRB Transport Request Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "BC Bearer Context F1-U TNL Info at DU" (.elsewhere "38.473 9.3.2.7")],
  may_ "F1-U Path Failure" (.words ["true"]) (some .ignore)]⟩

/-- What the sender of 9.2.13.9 says. -/
def broadcastTransportResourceRequestMeanings : List MessageMeaning := [
    { ie := ["Broadcast MRB Transport Request List", "BC Bearer Context F1-U TNL Info at DU"], written := .any, fact := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs" }]

/-- An example of this message, with what its sender knows. -/
def broadcastTransportResourceRequestExample : MessageSent "BROADCAST TRANSPORT RESOURCE REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Transport Request List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Transport Request List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }]

end FiveG.F1ap
