import FiveG.F1ap.Statements

/-! F1AP, the multicast distribution and its notifications: the tables of 38.473 9.2.14.10 to 9.2.14.20, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.14.10 MULTICAST DISTRIBUTION SETUP REQUEST -/

/-- The table of 9.2.14.10. -/
def multicastDistributionSetupRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "MBS Multicast F1-U Context Descriptor" (.elsewhere "38.473 9.3.2.8") (some .reject),
  .list "Multicast F1-U Context To Be Setup List" .mandatory (some .reject) "Multicast F1-U Context To Be Setup Item" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB F1-U TNL Info at DU" (.elsewhere "38.473 9.3.2.1"),
    if_ "MRB Progress Information" (.elsewhere "38.473 9.3.2.12")]]⟩

/-- When these IEs of 9.2.14.10 are there. -/
def multicastDistributionSetupRequestConditions : List PresenceCondition := [
    { ie := ["Multicast F1-U Context To Be Setup List", "MRB Progress Information"], when := (.top (.inside "MBS Multicast F1-U Context Descriptor" (.is "MC F1-U Context usage" ["ptp forwarding"]))) }]

/-- What the sender of 9.2.14.10 says. -/
def multicastDistributionSetupRequestMeanings : List MessageMeaning := [
    { ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], written := .any, fact := "it is the endpoint of the gNB-DU for the F1-U transport bearer" }]

/-- An example of this message, with what its sender knows. -/
def multicastDistributionSetupRequestExample : MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, group "MBS Multicast F1-U Context Descriptor" [word "MC F1-U Context usage" "ptp forwarding"], list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7, num "MRB Progress Information" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "it is the endpoint of the gNB-DU for the F1-U transport bearer", ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], place := [1] }]

/-! ## 9.2.14.11 MULTICAST DISTRIBUTION SETUP RESPONSE -/

/-- The table of 9.2.14.11. -/
def multicastDistributionSetupResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "MBS Multicast F1-U Context Descriptor" (.elsewhere "38.473 9.3.2.8") (some .reject),
  .list "Multicast F1-U Context Setup List" .mandatory (some .reject) "Multicast F1-U Context Setup Item IEs" (some .reject) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB F1-U TNL Info at CU" (.elsewhere "38.473 9.3.2.1")],
  .list "Multicast F1-U Context Failed To Be Setup List" .optional (some .ignore) "Multicast F1-U Context Failed To Be Setup Item IEs" (some .ignore) 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  must_ "Multicast F1-U Context Reference CU" (.elsewhere "38.473 9.3.2.13") (some .reject)]⟩

/-- What the sender of 9.2.14.11 says. -/
def multicastDistributionSetupResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the Multicast F1-U Context is set up" },
    { ie := ["Multicast F1-U Context Setup List", "MRB F1-U TNL Info at CU"], written := .any, fact := "it is the endpoint of the gNB-CU for the F1-U transport bearer" }]

/-- An example of this message, with what its sender knows. -/
def multicastDistributionSetupResponseExample : MessageSent "MULTICAST DISTRIBUTION SETUP RESPONSE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at CU" 7]], num "Multicast F1-U Context Reference CU" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the Multicast F1-U Context is set up" },
    { what := "it is the endpoint of the gNB-CU for the F1-U transport bearer", ie := ["Multicast F1-U Context Setup List", "MRB F1-U TNL Info at CU"], place := [1] }]

/-! ## 9.2.14.12 MULTICAST DISTRIBUTION SETUP FAILURE -/

/-- The table of 9.2.14.12. -/
def multicastDistributionSetupFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  may_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .ignore),
  must_ "MBS Multicast F1-U Context Descriptor" (.elsewhere "38.473 9.3.2.8") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.12 says. -/
def multicastDistributionSetupFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the setup of the Multicast F1-U Context was unsuccessful" }]

/-- An example of this message, with what its sender knows. -/
def multicastDistributionSetupFailureExample : MessageSent "MULTICAST DISTRIBUTION SETUP FAILURE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .ignore)]
  facts := [
    { what := "the setup of the Multicast F1-U Context was unsuccessful" }]

/-! ## 9.2.14.13 MULTICAST DISTRIBUTION RELEASE COMMAND -/

/-- The table of 9.2.14.13. -/
def multicastDistributionReleaseCommandTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "MBS Multicast F1-U Context Descriptor" (.elsewhere "38.473 9.3.2.8") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def multicastDistributionReleaseCommandExample : MessageSent "MULTICAST DISTRIBUTION RELEASE COMMAND" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]

/-! ## 9.2.14.14 MULTICAST DISTRIBUTION RELEASE COMPLETE -/

/-- The table of 9.2.14.14. -/
def multicastDistributionReleaseCompleteTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  must_ "MBS Multicast F1-U Context Descriptor" (.elsewhere "38.473 9.3.2.8") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.14 says. -/
def multicastDistributionReleaseCompleteMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the Multicast F1-U Context is released" }]

/-- An example of this message, with what its sender knows. -/
def multicastDistributionReleaseCompleteExample : MessageSent "MULTICAST DISTRIBUTION RELEASE COMPLETE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the Multicast F1-U Context is released" }]

/-! ## 9.2.14.15 MULTICAST CONTEXT NOTIFICATION INDICATION -/

/-- The table of 9.2.14.15. -/
def multicastContextNotificationIndicationTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  may_ "Multicast DU to CU RRC Information" (.elsewhere "38.473 9.3.1.311") (some .reject)]⟩

/-- What the sender of 9.2.14.15 says. -/
def multicastContextNotificationIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the multicast context has changed" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextNotificationIndicationExample : MessageSent "MULTICAST CONTEXT NOTIFICATION INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the multicast context has changed" }]

/-! ## 9.2.14.16 MULTICAST CONTEXT NOTIFICATION CONFIRM -/

/-- The table of 9.2.14.16.
Differs: FiveG.F1ap.broadcastContextReleaseCompleteTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastContextNotificationConfirmTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.16 says. -/
def multicastContextNotificationConfirmMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the functions asked for are executed" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextNotificationConfirmExample : MessageSent "MULTICAST CONTEXT NOTIFICATION CONFIRM" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the functions asked for are executed" }]

/-! ## 9.2.14.17 MULTICAST CONTEXT NOTIFICATION REFUSE -/

/-- The table of 9.2.14.17. -/
def multicastContextNotificationRefuseTable : Table := ⟨.reject, [
  must_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .reject),
  must_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- What the sender of 9.2.14.17 says. -/
def multicastContextNotificationRefuseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the execution of the functions asked for was not successful" }]

/-- An example of this message, with what its sender knows. -/
def multicastContextNotificationRefuseExample : MessageSent "MULTICAST CONTEXT NOTIFICATION REFUSE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU MBS F1AP ID", .reject), ("gNB-DU MBS F1AP ID", .reject)]
  facts := [
    { what := "the execution of the functions asked for was not successful" }]

/-! ## 9.2.14.18 MULTICAST COMMON CONFIGURATION REQUEST -/

/-- The table of 9.2.14.18. -/
def multicastCommonConfigurationRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Multicast CU to DU Common RRC Information" (.elsewhere "38.473 9.3.1.314") (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def multicastCommonConfigurationRequestExample : MessageSent "MULTICAST COMMON CONFIGURATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Multicast CU to DU Common RRC Information", .reject)]

/-! ## 9.2.14.19 MULTICAST COMMON CONFIGURATION RESPONSE -/

/-- The table of 9.2.14.19.
Differs: FiveG.F1ap.f1RemovalResponseTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastCommonConfigurationResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.19 says.
Differs: FiveG.F1ap.multicastContextNotificationConfirmMeanings, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastCommonConfigurationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the functions asked for are executed" }]

/-- An example of this message, with what its sender knows. -/
def multicastCommonConfigurationResponseExample : MessageSent "MULTICAST COMMON CONFIGURATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Criticality Diagnostics", .ignore)]
  facts := [
    { what := "the functions asked for are executed" }]

/-! ## 9.2.14.20 MULTICAST COMMON CONFIGURATION REFUSE -/

/-- The table of 9.2.14.20.
Differs: FiveG.F1ap.f1RemovalFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastCommonConfigurationRefuseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.14.20 says.
Differs: FiveG.F1ap.multicastContextNotificationRefuseMeanings, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def multicastCommonConfigurationRefuseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the execution of the functions asked for was not successful" }]

/-- An example of this message, with what its sender knows. -/
def multicastCommonConfigurationRefuseExample : MessageSent "MULTICAST COMMON CONFIGURATION REFUSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the execution of the functions asked for was not successful" }]

end FiveG.F1ap
