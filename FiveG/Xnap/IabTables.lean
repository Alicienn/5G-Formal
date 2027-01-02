import FiveG.Xnap.Events

/-! XnAP, IAB: the tables of 38.423 9.1.4.1 to 9.1.4.7, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.4.1 F1-C TRAFFIC TRANSFER -/

/-- The table of 9.1.4.1. -/
def f1cTrafficTransferTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "F1-C Traffic Container" (.octets none) (some .reject)]⟩

/-- What these IEs of 9.1.4.1 have in them. -/
def f1cTrafficTransferContents : List Content := [
    { ie := ["F1-C Traffic Container"], held := (.holds ["SCTP CHUNK and IP header of the F1-C interface", "IP packet that protects the F1-C traffic"]) }]

/-- What the message of 9.1.4.1, and the values of its IEs, say. -/
def f1cTrafficTransferMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is F1-C traffic to or from an IAB-node in dual connectivity" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def f1cTrafficTransferExample : MessageSent "F1-C TRAFFIC TRANSFER" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "F1-C Traffic Container" [group "SCTP CHUNK and IP header of the F1-C interface" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "this is F1-C traffic to or from an IAB-node in dual connectivity" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.4.2 IAB TRANSPORT MIGRATION MANAGEMENT REQUEST -/

/-- The table of 9.1.4.2. -/
def iabTransportMigrationManagementRequestTable : Table := ⟨.reject, [
  must_ "F1-Terminating IAB-donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Non-F1-Terminating IAB-donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "Traffic To Be Added List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    must_ "Traffic Profile" (.elsewhere "38.423 9.2.2.81"),
    may_ "F1-Terminating Topology BH Information" (.elsewhere "38.423 9.2.2.82")],
  .list "Traffic To Be Modified List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    may_ "Traffic Profile" (.elsewhere "38.423 9.2.2.81"),
    may_ "F1-Terminating Topology BH Information" (.elsewhere "38.423 9.2.2.82")],
  may_ "Traffic To Be Released Information" (.elsewhere "38.423 9.2.2.84") (some .reject),
  may_ "IAB TNL Address Request" (.elsewhere "38.423 9.2.2.85") (some .reject),
  may_ "IAB TNL Address Exception" (.elsewhere "38.423 9.2.2.98") (some .reject),
  may_ "Mobile IAB-MT BAP Address" (.elsewhere "38.423 9.2.2.89") (some .reject)]⟩

/-- When these IEs of 9.1.4.2 are there, and that they are not there otherwise. -/
def iabTransportMigrationManagementRequestConditions : List PresenceCondition := [
    { ie := ["Mobile IAB-MT BAP Address"], when := (.fact "the sender has nothing but the BAP address of the mobile IAB-MT, and not the UE XnAP ID that the RRC-terminating IAB-donor assigned for it"), whenever := false }]

/-- What the message of 9.1.4.2, and the values of its IEs, say. -/
def iabTransportMigrationManagementRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender sets up, modifies or releases the configuration for the migration of the traffic of the boundary IAB-node and of its descendants between the two IAB-donors" },
    { ie := ["F1-Terminating IAB-donor UE XnAP ID"], written := .any, fact := "the F1-terminating IAB-donor allocated this ID" },
    { ie := ["Non-F1-Terminating IAB-donor UE XnAP ID"], written := .any, fact := "the non-F1-terminating IAB-donor allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def iabTransportMigrationManagementRequestExample : MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST" where
  ies := [num "F1-Terminating IAB-donor UE XnAP ID" 7, num "Non-F1-Terminating IAB-donor UE XnAP ID" 7, num "Mobile IAB-MT BAP Address" 7]
  criticality := [("Message Type", .reject), ("F1-Terminating IAB-donor UE XnAP ID", .reject), ("Non-F1-Terminating IAB-donor UE XnAP ID", .reject)]
  facts := [
    { what := "the sender has nothing but the BAP address of the mobile IAB-MT, and not the UE XnAP ID that the RRC-terminating IAB-donor assigned for it" },
    { what := "the sender sets up, modifies or releases the configuration for the migration of the traffic of the boundary IAB-node and of its descendants between the two IAB-donors" },
    { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-donor UE XnAP ID"] }]

/-! ## 9.1.4.3 IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE -/

/-- The table of 9.1.4.3. -/
def iabTransportMigrationManagementResponseTable : Table := ⟨.reject, [
  must_ "F1-Terminating IAB-Donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Non-F1-Terminating IAB-Donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "Traffic Added List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    must_ "Non-F1-terminating Topology BH Information" (.elsewhere "38.423 9.2.2.83")],
  .list "Traffic Modified List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    must_ "Non-F1-terminating Topology BH Information" (.elsewhere "38.423 9.2.2.83")],
  .list "Traffic Not Added List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    may_ "Cause" (.elsewhere "38.423 9.2.3.2")],
  .list "Traffic Not Modified List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    may_ "Cause" (.elsewhere "38.423 9.2.3.2")],
  may_ "IAB TNL Address Response" (.elsewhere "38.423 9.2.2.86") (some .reject),
  .list "Traffic Released List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    may_ "BH Info List" (.elsewhere "38.423 9.2.2.99")]]⟩

/-- What the message of 9.1.4.3, and the values of its IEs, say. -/
def iabTransportMigrationManagementResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are configurations for the transport of the offloaded traffic between the donors of the boundary IAB-node" },
    { ie := ["F1-Terminating IAB-Donor UE XnAP ID"], written := .any, fact := "the F1-terminating IAB-donor allocated this ID" },
    { ie := ["Non-F1-Terminating IAB-Donor UE XnAP ID"], written := .any, fact := "the non-F1-terminating IAB-donor allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def iabTransportMigrationManagementResponseExample : MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE" where
  ies := [num "F1-Terminating IAB-Donor UE XnAP ID" 7, num "Non-F1-Terminating IAB-Donor UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("F1-Terminating IAB-Donor UE XnAP ID", .reject), ("Non-F1-Terminating IAB-Donor UE XnAP ID", .reject)]
  facts := [
    { what := "these are configurations for the transport of the offloaded traffic between the donors of the boundary IAB-node" },
    { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-Donor UE XnAP ID"] }]

/-! ## 9.1.4.3a IAB TRANSPORT MIGRATION MANAGEMENT REJECT -/

/-- The table of 9.1.4.3a. -/
def iabTransportMigrationManagementRejectTable : Table := ⟨.reject, [
  must_ "F1-Terminating IAB-Donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Non-F1-Terminating IAB-Donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.4.3a, and the values of its IEs, say. -/
def iabTransportMigrationManagementRejectMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the IAB Transport Migration Management has failed" },
    { ie := ["F1-Terminating IAB-Donor UE XnAP ID"], written := .any, fact := "the F1-terminating IAB-donor allocated this ID" },
    { ie := ["Non-F1-Terminating IAB-Donor UE XnAP ID"], written := .any, fact := "the non-F1-terminating IAB-donor allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def iabTransportMigrationManagementRejectExample : MessageSent "IAB TRANSPORT MIGRATION MANAGEMENT REJECT" where
  ies := [num "F1-Terminating IAB-Donor UE XnAP ID" 7, num "Non-F1-Terminating IAB-Donor UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("F1-Terminating IAB-Donor UE XnAP ID", .reject), ("Non-F1-Terminating IAB-Donor UE XnAP ID", .reject)]
  facts := [
    { what := "the IAB Transport Migration Management has failed" },
    { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-Donor UE XnAP ID"] }]

/-! ## 9.1.4.4 IAB TRANSPORT MIGRATION MODIFICATION REQUEST -/

/-- The table of 9.1.4.4. -/
def iabTransportMigrationModificationRequestTable : Table := ⟨.reject, [
  must_ "F1-Terminating IAB-donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Non-F1-Terminating IAB-donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "Traffic Required To Be Modified List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    must_ "Non-F1-terminating topology BH information" (.elsewhere "38.423 9.2.2.83")],
  may_ "Traffic To Be Released Information" (.elsewhere "38.423 9.2.2.84") (some .reject),
  may_ "IAB TNL Address To Be Added" (.elsewhere "38.423 9.2.2.86") (some .reject),
  .list "IAB TNL Address To Be Released List" .optional (some .reject) "" none 1 1024 [
    must_ "IAB TNL Address" (.elsewhere "38.423 9.2.2.92")],
  may_ "IAB Authorization Status" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "Mobile IAB Authorization Status" (.elsewhere "38.423 9.2.2.105") (some .ignore)]⟩

/-- What the message of 9.1.4.4, and the values of its IEs, say. -/
def iabTransportMigrationModificationRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender modifies or releases the configuration for the migrated traffic of the boundary IAB-node or of a descendant" },
    { ie := ["F1-Terminating IAB-donor UE XnAP ID"], written := .any, fact := "the F1-terminating IAB-donor allocated this ID" },
    { ie := ["Non-F1-Terminating IAB-donor UE XnAP ID"], written := .any, fact := "the non-F1-terminating IAB-donor allocated this ID" },
    { ie := ["IAB Authorization Status"], written := (.word "authorized"), fact := "the IAB-node is authorised" },
    { ie := ["IAB Authorization Status"], written := (.word "not authorized"), fact := "the IAB-node is authorised", so := false }]

/-- An example of this message, with what its sender knows. -/
def iabTransportMigrationModificationRequestExample : MessageSent "IAB TRANSPORT MIGRATION MODIFICATION REQUEST" where
  ies := [num "F1-Terminating IAB-donor UE XnAP ID" 7, num "Non-F1-Terminating IAB-donor UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("F1-Terminating IAB-donor UE XnAP ID", .reject), ("Non-F1-Terminating IAB-donor UE XnAP ID", .reject)]
  facts := [
    { what := "the sender modifies or releases the configuration for the migrated traffic of the boundary IAB-node or of a descendant" },
    { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-donor UE XnAP ID"] }]

/-! ## 9.1.4.5 IAB TRANSPORT MIGRATION MODIFICATION RESPONSE -/

/-- The table of 9.1.4.5. -/
def iabTransportMigrationModificationResponseTable : Table := ⟨.reject, [
  must_ "F1-Terminating IAB-donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Non-F1-Terminating IAB-donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "Traffic Required Modified List" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80")],
  .list "Traffic Released List IE" .optional (some .reject) "" none 1 1024 [
    must_ "Traffic Index" (.elsewhere "38.423 9.2.2.80"),
    may_ "BH Info List" (.elsewhere "38.423 9.2.2.99")]]⟩

/-- What the message of 9.1.4.5, and the values of its IEs, say. -/
def iabTransportMigrationModificationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender acknowledges the update of the configuration that the non-F1-terminating IAB-donor asked for" },
    { ie := ["F1-Terminating IAB-donor UE XnAP ID"], written := .any, fact := "the F1-terminating IAB-donor allocated this ID" },
    { ie := ["Non-F1-Terminating IAB-donor UE XnAP ID"], written := .any, fact := "the non-F1-terminating IAB-donor allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def iabTransportMigrationModificationResponseExample : MessageSent "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE" where
  ies := [num "F1-Terminating IAB-donor UE XnAP ID" 7, num "Non-F1-Terminating IAB-donor UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("F1-Terminating IAB-donor UE XnAP ID", .reject), ("Non-F1-Terminating IAB-donor UE XnAP ID", .reject)]
  facts := [
    { what := "the sender acknowledges the update of the configuration that the non-F1-terminating IAB-donor asked for" },
    { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-Terminating IAB-donor UE XnAP ID"] }]

/-! ## 9.1.4.6 IAB RESOURCE COORDINATION REQUEST -/

/-- The table of 9.1.4.6. -/
def iabResourceCoordinationRequestTable : Table := ⟨.reject, [
  must_ "F1-terminating IAB-Donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Non F1-terminating IAB-Donor UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "Boundary Node Cells List" .optional (some .reject) "" none 1 512 [
    must_ "Boundary Node Cell Information" (.elsewhere "38.423 9.2.2.94")],
  .list "Parent Node Cells List" .optional (some .reject) "" none 1 32 [
    must_ "Parent Node Cell Information" (.elsewhere "38.423 9.2.2.94")]]⟩

/-- What the message of 9.1.4.6, and the values of its IEs, say. -/
def iabResourceCoordinationRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the semi-static resources of a boundary IAB-node, with a single or a dual connection, are to be coordinated" },
    { ie := ["F1-terminating IAB-Donor UE XnAP ID"], written := .any, fact := "the F1-terminating IAB-donor allocated this ID" },
    { ie := ["Non F1-terminating IAB-Donor UE XnAP ID"], written := .any, fact := "the non-F1-terminating IAB-donor allocated this ID" },
    { ie := ["Boundary Node Cells List"], written := .any, fact := "the IAB-DU of the boundary IAB-node serves these cells" },
    { ie := ["Parent Node Cells List"], written := .any, fact := "the IAB-DU of the parent node, or the parent IAB-donor-DU, serves these cells" }]

/-- An example of this message, with what its sender knows. -/
def iabResourceCoordinationRequestExample : MessageSent "IAB RESOURCE COORDINATION REQUEST" where
  ies := [num "F1-terminating IAB-Donor UE XnAP ID" 7, num "Non F1-terminating IAB-Donor UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("F1-terminating IAB-Donor UE XnAP ID", .reject), ("Non F1-terminating IAB-Donor UE XnAP ID", .reject)]
  facts := [
    { what := "the semi-static resources of a boundary IAB-node, with a single or a dual connection, are to be coordinated" },
    { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-terminating IAB-Donor UE XnAP ID"] }]

/-! ## 9.1.4.7 IAB RESOURCE COORDINATION RESPONSE -/

/-- The table of 9.1.4.7. -/
def iabResourceCoordinationResponseTable : Table := ⟨.reject, [
  must_ "F1-terminating IAB-Donor node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Non F1-terminating IAB-Donor node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "Boundary Node Cells List" .optional (some .reject) "" none 1 512 [
    must_ "Boundary Node cell Information" (.elsewhere "38.423 9.2.2.94")],
  .list "Parent Node Cells List" .optional (some .reject) "" none 1 32 [
    must_ "Parent Node Cell Information" (.elsewhere "38.423 9.2.2.94")]]⟩

/-- What the message of 9.1.4.7, and the values of its IEs, say. -/
def iabResourceCoordinationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the response to a request to coordinate the resources of a boundary IAB-node" },
    { ie := ["F1-terminating IAB-Donor node UE XnAP ID"], written := .any, fact := "the F1-terminating IAB-donor allocated this ID" },
    { ie := ["Non F1-terminating IAB-Donor node UE XnAP ID"], written := .any, fact := "the non-F1-terminating IAB-donor allocated this ID" },
    { ie := ["Boundary Node Cells List"], written := .any, fact := "the IAB-DU of the boundary IAB-node serves these cells" },
    { ie := ["Parent Node Cells List"], written := .any, fact := "the IAB-DU of the parent node, or the parent IAB-donor-DU, serves these cells" }]

/-- An example of this message, with what its sender knows. -/
def iabResourceCoordinationResponseExample : MessageSent "IAB RESOURCE COORDINATION RESPONSE" where
  ies := [num "F1-terminating IAB-Donor node UE XnAP ID" 7, num "Non F1-terminating IAB-Donor node UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("F1-terminating IAB-Donor node UE XnAP ID", .reject), ("Non F1-terminating IAB-Donor node UE XnAP ID", .reject)]
  facts := [
    { what := "this is the response to a request to coordinate the resources of a boundary IAB-node" },
    { what := "the F1-terminating IAB-donor allocated this ID", ie := ["F1-terminating IAB-Donor node UE XnAP ID"] }]

end FiveG.Xnap
