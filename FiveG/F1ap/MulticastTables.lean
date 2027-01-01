import FiveG.F1ap.Statements

/-! F1AP, the MBS multicast context: the tables of 38.473 9.2.14.1 to 9.2.14.9, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.14.1 MULTICAST GROUP PAGING -/

/-- The table of 9.2.14.1. -/
def multicastGroupPagingTable : Table := ⟨.ignore, [
  must_ "MBS Session ID" (.elsewhere "38.473 9.3.1.218") (some .reject),
  .list "UE Identity List for Paging" .optional (some .ignore) "UE Identity for Paging Item" (some .ignore) 1 4096 [
    must_ "UE Identity Index value" (.elsewhere "38.473 9.3.1.39"),
    may_ "Paging DRX" (.elsewhere "38.473 9.3.1.40")],
  .list "MC Paging Cell List" .optional (some .ignore) "MC Paging Cell Item IEs" (some .ignore) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  may_ "Indication for Multicast RRC_INACTIVE Reception" (.words ["true"]) (some .ignore)]⟩

/-- What the sender of 9.2.14.1 says. -/
def multicastGroupPagingMeanings : List MessageMeaning := [
    { ie := ["Indication for Multicast RRC_INACTIVE Reception"], written := .any, fact := "it says what the inactiveReceptionAllowed of TS 38.331 says" }]

/-- An example of this message, with what its sender knows. -/
def multicastGroupPagingExample : MessageSent "MULTICAST GROUP PAGING" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "MBS Session ID" 7, word "Indication for Multicast RRC_INACTIVE Reception" "true"]
  criticality := [("Message Type", .ignore), ("MBS Session ID", .reject), ("UE Identity List for Paging", .ignore)]
  facts := [
    { what := "it says what the inactiveReceptionAllowed of TS 38.331 says", ie := ["Indication for Multicast RRC_INACTIVE Reception"] }]

/-! ## 9.2.14.2 MULTICAST CONTEXT SETUP REQUEST -/

/-- The table of 9.2.14.2. -/
def multicastContextSetupRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "MBS Session ID" (.elsewhere "38.473 9.3.1.218") (some .reject),
  may_ "MBS Service Area" (.elsewhere "38.473 9.3.1.222") (some .reject),
  must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38") (some .reject),
  .list "Multicast MRBs To Be Setup List" .mandatory (some .reject) "Multicast MRBs to Be Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB QoS Information" (.elsewhere "38.473 9.3.1.45"),
    .list "MBS QoS Flows Mapped to MRB Item" .mandatory none "" none 1 64 [
      must_ "MBS QoS Flow Identifier" (.elsewhere "38.473 9.3.1.63"),
      must_ "MBS QoS Flow Level QoS Parameters" (.elsewhere "38.473 9.3.1.45")],
    must_ "DL PDCP SN Length" (.words ["12bits", "18bits"])],
  may_ "Multicast CU to DU RRC Information" (.elsewhere "38.473 9.3.1.310") (some .reject),
  may_ "MBS Multicast Session Reception State" (.elsewhere "38.473 9.3.1.317") (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def multicastContextSetupRequestExample : MessageSent "MULTICAST CONTEXT SETUP REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("MBS Session ID", .reject)]

/-! ## 9.2.14.3 MULTICAST CONTEXT SETUP RESPONSE -/

/-- The table of 9.2.14.3. -/
def multicastContextSetupResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  .list "Multicast MRB Setup List" .mandatory (some .reject) "Multicast MRB Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224")],
  .list "Multicast MRB Failed To Be Setup List" .optional (some .ignore) "Multicast MRB Failed To Be Setup Item IEs" (some .ignore) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "Multicast DU to CU RRC Information" (.elsewhere "38.473 9.3.1.311") (some .reject)]⟩

/-- What the sender of 9.2.14.3 says. -/
def multicastContextSetupResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the multicast context is set up" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextSetupResponseExample : MessageSent "MULTICAST CONTEXT SETUP RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the multicast context is set up" }]

/-! ## 9.2.14.4 MULTICAST CONTEXT SETUP FAILURE -/

/-- The table of 9.2.14.4.
Differs: FiveG.F1ap.broadcastContextSetupFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastContextSetupFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  may_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .ignore),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.4 says. -/
def multicastContextSetupFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the setup of the multicast context was unsuccessful" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextSetupFailureExample : MessageSent "MULTICAST CONTEXT SETUP FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .ignore)]
  facts := [
    { what := "the setup of the multicast context was unsuccessful" }]

/-! ## 9.2.14.5 MULTICAST CONTEXT RELEASE COMMAND -/

/-- The table of 9.2.14.5.
Differs: FiveG.F1ap.broadcastContextReleaseCommandTable, FiveG.F1ap.broadcastContextReleaseRequestTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastContextReleaseCommandTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def multicastContextReleaseCommandExample : MessageSent "MULTICAST CONTEXT RELEASE COMMAND" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]

/-! ## 9.2.14.6 MULTICAST CONTEXT RELEASE COMPLETE -/

/-- The table of 9.2.14.6.
Differs: FiveG.F1ap.broadcastContextReleaseCompleteTable, FiveG.F1ap.multicastContextNotificationConfirmTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastContextReleaseCompleteTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.6 says. -/
def multicastContextReleaseCompleteMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the multicast context is released" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextReleaseCompleteExample : MessageSent "MULTICAST CONTEXT RELEASE COMPLETE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the multicast context is released" }]

/-! ## 9.2.14.6a MULTICAST CONTEXT RELEASE REQUEST -/

/-- The table of 9.2.14.6a.
Differs: FiveG.F1ap.broadcastContextReleaseCommandTable, FiveG.F1ap.broadcastContextReleaseRequestTable, FiveG.F1ap.multicastContextReleaseCommandTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastContextReleaseRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def multicastContextReleaseRequestExample : MessageSent "MULTICAST CONTEXT RELEASE REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]

/-! ## 9.2.14.7 MULTICAST CONTEXT MODIFICATION REQUEST -/

/-- The table of 9.2.14.7. -/
def multicastContextModificationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  may_ "MBS Service Area" (.elsewhere "38.473 9.3.1.222") (some .reject),
  .list "Multicast MRB To Be Setup List" .optional (some .reject) "Multicast MRB to Be Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB QoS Information" (.elsewhere "38.473 9.3.1.45"),
    .list "MBS QoS Flows Mapped to MRB Item" .mandatory none "" none 1 64 [
      must_ "MBS QoS Flow Identifier" (.elsewhere "38.473 9.3.1.63"),
      must_ "MBS QoS Flow Level QoS Parameters" (.elsewhere "38.473 9.3.1.45")],
    must_ "DL PDCP SN Length" (.words ["12bits", "18bits"])],
  .list "Multicast MRB To Be Modified List" .optional (some .reject) "Multicast MRB to Be Modified Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "MRB QoS Information" (.elsewhere "38.473 9.3.1.45"),
    .list "MBS QoS Flows Mapped to MRB Item" .optional none "" none 1 64 [
      must_ "MBS QoS Flow Identifier" (.elsewhere "38.473 9.3.1.63"),
      must_ "MBS QoS Flow Level QoS Parameters" (.elsewhere "38.473 9.3.1.45")],
    may_ "DL PDCP SN Length" (.words ["12bits", "18bits"])],
  .list "Multicast MRB To Be Released List" .optional (some .reject) "Multicast MRB to Be Released Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224")],
  may_ "Multicast CU to DU RRC Information" (.elsewhere "38.473 9.3.1.310") (some .reject),
  may_ "MBS Multicast Session Reception State" (.elsewhere "38.473 9.3.1.317") (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def multicastContextModificationRequestExample : MessageSent "MULTICAST CONTEXT MODIFICATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]

/-! ## 9.2.14.8 MULTICAST CONTEXT MODIFICATION RESPONSE -/

/-- The table of 9.2.14.8. -/
def multicastContextModificationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  .list "Multicast MRB Setup List" .optional (some .reject) "Multicast MRB Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224")],
  .list "Multicast MRB Failed To Be Setup List" .optional (some .ignore) "Multicast MRB Failed To Be Setup Item IEs" (some .ignore) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "Multicast MRB Modified List" .optional (some .reject) "Multicast MRB Modified Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224")],
  .list "Multicast MRB Failed To Be Modified List" .optional (some .ignore) "Multicast MRB Failed To Be Modified Item IEs" (some .ignore) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "Multicast DU to CU RRC Information" (.elsewhere "38.473 9.3.1.311") (some .reject)]⟩

/-- What the sender of 9.2.14.8 says. -/
def multicastContextModificationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the multicast context is modified" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextModificationResponseExample : MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the multicast context is modified" }]

/-! ## 9.2.14.9 MULTICAST CONTEXT MODIFICATION FAILURE -/

/-- The table of 9.2.14.9.
Differs: FiveG.F1ap.broadcastContextModificationFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastContextModificationFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.9 says. -/
def multicastContextModificationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the modification of the multicast context has failed" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextModificationFailureExample : MessageSent "MULTICAST CONTEXT MODIFICATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the modification of the multicast context has failed" }]

end FiveG.F1ap
