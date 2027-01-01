import FiveG.F1ap.Statements

/-! F1AP, the interface, its setup, its reset and the updates of the two halves: the tables of 38.473 9.2.1.1 to 9.2.1.12, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.1.1 RESET -/

/-- The table of 9.2.1.1. -/
def resetTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  .choice "Reset Type" .mandatory (some .reject) [
    .group "F1 interface" .alternative none [
      must_ "Reset All" (.words ["Reset all"])],
    .group "Part of F1 interface" .alternative none [
      .list "UE-associated logical F1-connection list" .mandatory none "UE-associated logical F1-connection Item" (some .reject) 1 65536 [
        may_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
        may_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5")]]]]⟩

/-- What the sender of 9.2.1.1 says. -/
def resetMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for a reset of the F1 interface, or of parts of it" }]

/-- An example of this message, with what its sender knows. -/
def resetExample : MessageSent "RESET" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the sender asks for a reset of the F1 interface, or of parts of it" }]

/-! ## 9.2.1.2 RESET ACKNOWLEDGE -/

/-- The table of 9.2.1.2. -/
def resetAcknowledgeTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "UE-associated logical F1-connection list" .optional (some .ignore) "UE-associated logical F1-connection Item" (some .ignore) 1 65536 [
    may_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
    may_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def resetAcknowledgeExample : MessageSent "RESET ACKNOWLEDGE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("UE-associated logical F1-connection list", .ignore)]

/-! ## 9.2.1.3 ERROR INDICATION -/

/-- The table of 9.2.1.3. -/
def errorIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .ignore),
  may_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .ignore),
  may_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "gNB-CU MBS F1AP ID" (.elsewhere "38.473 9.3.1.219") (some .ignore),
  may_ "gNB-DU MBS F1AP ID" (.elsewhere "38.473 9.3.1.220") (some .ignore)]⟩

/-- What the sender of 9.2.1.3 says. -/
def errorIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender has detected an error" }]

/-- What the receiver of 9.2.1.3 does with these IEs. -/
def errorIndicationDuties : List ReceiverDuty := [
    { ie := ["Transaction ID"], deed := "uses the IE though the message came in UE-associated or MBS-associated signalling", yes := false }]

/-- An example of this message, with what its sender knows. -/
def errorIndicationExample : MessageSent "ERROR INDICATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("gNB-CU UE F1AP ID", .ignore)]
  facts := [
    { what := "the sender has detected an error" }]

/-! ## 9.2.1.4 F1 SETUP REQUEST -/

/-- The table of 9.2.1.4. -/
def f1SetupRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "gNB-DU ID" (.elsewhere "38.473 9.3.1.9") (some .reject),
  may_ "gNB-DU Name" (.text 1 150) (some .ignore),
  .list "gNB-DU Served Cells List" .optional (some .reject) "gNB-DU Served Cells Item" (some .reject) 1 512 [
    must_ "Served Cell Information" (.elsewhere "38.473 9.3.1.10"),
    may_ "gNB-DU System Information" (.elsewhere "38.473 9.3.1.18")],
  must_ "gNB-DU RRC version" (.elsewhere "38.473 9.3.1.70") (some .reject),
  may_ "Transport Layer Address Info" (.elsewhere "38.473 9.3.2.5") (some .ignore),
  may_ "BAP Address" (.elsewhere "38.473 9.3.1.111") (some .ignore),
  may_ "Extended gNB-DU Name" (.elsewhere "38.473 9.3.1.205") (some .ignore),
  may_ "RRC Terminating IAB-Donor gNB-ID" (.elsewhere "38.473 9.3.1.305") (some .reject),
  may_ "Mobile IAB-MT User Location Information" (.elsewhere "38.473 9.3.1.307") (some .ignore)]⟩

/-- When these IEs of 9.2.1.4 are there. -/
def f1SetupRequestConditions : List PresenceCondition := [
    { ie := ["RRC Terminating IAB-Donor gNB-ID"], when := (.fact "the RRC-terminating IAB-donor-CU of the mobile IAB-node is another gNB-CU than the receiver"), whenever := false }]

/-- What the sender of 9.2.1.4 says. -/
def f1SetupRequestMeanings : List MessageMeaning := [
    { ie := ["gNB-DU Served Cells List"], written := .any, fact := "these are the cells configured in the gNB-DU" },
    { ie := ["gNB-DU Served Cells List", "Served Cell Information"], written := .any, fact := "it is about a cell configured in the gNB-DU" },
    { ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], written := .any, fact := "it is the RRC container with the system information that the gNB-DU owns" },
    { ie := ["BAP Address"], written := .any, fact := "this BAP address is assigned to the IAB-node" },
    { ie := ["RRC Terminating IAB-Donor gNB-ID"], written := .any, fact := "this is the gNB where the RRC connection of the mobile IAB-node ends" }]

/-- An example of this message, with what its sender knows. -/
def f1SetupRequestExample : MessageSent "F1 SETUP REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "gNB-DU ID" 7, list "gNB-DU Served Cells List" [[num "Served Cell Information" 7, num "gNB-DU System Information" 7]], num "gNB-DU RRC version" 7, num "BAP Address" 7, num "RRC Terminating IAB-Donor gNB-ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("gNB-DU ID", .reject)]
  facts := [
    { what := "the RRC-terminating IAB-donor-CU of the mobile IAB-node is another gNB-CU than the receiver" },
    { what := "these are the cells configured in the gNB-DU", ie := ["gNB-DU Served Cells List"] },
    { what := "it is about a cell configured in the gNB-DU", ie := ["gNB-DU Served Cells List", "Served Cell Information"], place := [1] },
    { what := "it is the RRC container with the system information that the gNB-DU owns", ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], place := [1] },
    { what := "this BAP address is assigned to the IAB-node", ie := ["BAP Address"] }]

/-! ## 9.2.1.5 F1 SETUP RESPONSE -/

/-- The table of 9.2.1.5. -/
def f1SetupResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "gNB-CU Name" (.text 1 150) (some .ignore),
  .list "Cells to be Activated List" .optional (some .reject) "Cells to be Activated List Item" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "NR PCI" (.integer [(0, 1007)]),
    may_ "gNB-CU System Information" (.elsewhere "38.473 9.3.1.42") (some .reject),
    may_ "Available PLMN List" (.elsewhere "38.473 9.3.1.65") (some .ignore),
    may_ "Extended Available PLMN List" (.elsewhere "38.473 9.3.1.76") (some .ignore),
    may_ "IAB Info IAB-donor-CU" (.elsewhere "38.473 9.3.1.105") (some .ignore),
    may_ "Available SNPN ID List" (.elsewhere "38.473 9.3.1.163") (some .ignore),
    may_ "MBS Broadcast Neighbour Cell List" (.elsewhere "38.473 9.3.1.226") (some .ignore),
    may_ "SSBs within the cell to be Activated List" (.elsewhere "38.473 9.3.1.326") (some .reject)],
  must_ "gNB-CU RRC version" (.elsewhere "38.473 9.3.1.70") (some .reject),
  may_ "Transport Layer Address Info" (.elsewhere "38.473 9.3.2.5") (some .ignore),
  may_ "Uplink BH Non-UP Traffic Mapping" (.elsewhere "38.473 9.3.1.103") (some .reject),
  may_ "BAP Address" (.elsewhere "38.473 9.3.1.111") (some .ignore),
  may_ "Extended gNB-CU Name" (.elsewhere "38.473 9.3.1.206") (some .ignore),
  .list "NCGI to be Updated List" .optional (some .reject) "NCGI to be Updated List Item" (some .reject) 1 512 [
    must_ "Old NCGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "New NCGI" (.elsewhere "38.473 9.3.1.12")]]⟩

/-- When these IEs of 9.2.1.5 are there. -/
def f1SetupResponseConditions : List PresenceCondition := [
    { ie := ["Cells to be Activated List", "Extended Available PLMN List"], when := (.both (.has "Available PLMN List") (.fact "more than 6 available PLMNs are to be signalled")) }]

/-- What the sender of 9.2.1.5 says. -/
def f1SetupResponseMeanings : List MessageMeaning := [
    { ie := ["gNB-CU Name"], written := .any, fact := "people can read it as the name of the gNB-CU" },
    { ie := ["Cells to be Activated List"], written := .any, fact := "these are the cells to activate" },
    { ie := ["Cells to be Activated List", "NR PCI"], written := .any, fact := "this is the physical cell ID of the cell" },
    { ie := ["Cells to be Activated List", "gNB-CU System Information"], written := .any, fact := "it is the RRC container with the system information that the gNB-CU owns" },
    { ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], written := .any, fact := "the IAB-donor-CU sends this IAB-related configuration" },
    { ie := ["Cells to be Activated List", "Available SNPN ID List"], written := .any, fact := "these SNPNs are available in the cell" },
    { ie := ["BAP Address"], written := .any, fact := "this BAP address is assigned to the IAB-donor-DU" },
    { ie := ["NCGI to be Updated List"], written := .any, fact := "these are the NCGIs to update" },
    { ie := ["NCGI to be Updated List", "Old NCGI"], written := .any, fact := "the cell of the mobile IAB-DU had this NCGI" },
    { ie := ["NCGI to be Updated List", "New NCGI"], written := .any, fact := "the cell of the mobile IAB-DU gets this NCGI" }]

/-- What the receiver of 9.2.1.5 does with these IEs. -/
def f1SetupResponseDuties : List ReceiverDuty := [
    { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "uses the IE", when := (.has "Available SNPN ID List"), yes := false },
    { ie := ["Cells to be Activated List", "Extended Available PLMN List"], deed := "uses the IE", when := (.has "Available SNPN ID List"), yes := false },
    { ie := ["Cells to be Activated List", "SSBs within the cell to be Activated List"], deed := "uses the IE", yes := false }]

/-- An example of this message, with what its sender knows. -/
def f1SetupResponseExample : MessageSent "F1 SETUP RESPONSE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, word "gNB-CU Name" "node 1", list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, num "gNB-CU System Information" 7, num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]], num "gNB-CU RRC version" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("gNB-CU Name", .ignore)]
  facts := [
    { what := "more than 6 available PLMNs are to be signalled" },
    { what := "people can read it as the name of the gNB-CU", ie := ["gNB-CU Name"] },
    { what := "these are the cells to activate", ie := ["Cells to be Activated List"] },
    { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
    { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }]

/-! ## 9.2.1.6 F1 SETUP FAILURE -/

/-- The table of 9.2.1.6.
Differs: FiveG.F1ap.bapMappingConfigurationFailureTable, FiveG.F1ap.gnbDuResourceConfigurationFailureTable, FiveG.F1ap.iabTnlAddressFailureTable, FiveG.F1ap.iabUpConfigurationUpdateFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def f1SetupFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Time to wait" (.elsewhere "38.473 9.3.1.13") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.1.6 says. -/
def f1SetupFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the F1 Setup has failed" }]

/-- An example of this message, with what its sender knows. -/
def f1SetupFailureExample : MessageSent "F1 SETUP FAILURE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the F1 Setup has failed" }]

/-! ## 9.2.1.7 GNB-DU CONFIGURATION UPDATE -/

/-- The table of 9.2.1.7. -/
def gnbDuConfigurationUpdateTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "Served Cells To Add List" .optional (some .reject) "Served Cells To Add Item" (some .reject) 1 512 [
    must_ "Served Cell Information" (.elsewhere "38.473 9.3.1.10"),
    may_ "gNB-DU System Information" (.elsewhere "38.473 9.3.1.18")],
  .list "Served Cells To Modify List" .optional (some .reject) "Served Cells To Modify Item" (some .reject) 1 512 [
    must_ "Old NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Served Cell Information" (.elsewhere "38.473 9.3.1.10"),
    may_ "gNB-DU System Information" (.elsewhere "38.473 9.3.1.18")],
  .list "Served Cells To Delete List" .optional (some .reject) "Served Cells To Delete Item" (some .reject) 1 512 [
    must_ "Old NR CGI" (.elsewhere "38.473 9.3.1.12")],
  .list "Cells Status List" .optional (some .reject) "Cells Status Item" (some .reject) 0 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Service Status" (.elsewhere "38.473 9.3.1.68")],
  .list "Dedicated SI Delivery Needed UE List" .optional (some .ignore) "Dedicated SI Delivery Needed UE Item" (some .ignore) 1 65536 [
    must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  may_ "gNB-DU ID" (.elsewhere "38.473 9.3.1.9") (some .reject),
  .list "gNB-DU TNL Association To Remove List" .optional (some .reject) "gNB-DU TNL Association To Remove Item IEs" (some .reject) 1 32 [
    must_ "TNL Association Transport Layer Address" (.elsewhere "38.473 9.3.2.4"),
    may_ "TNL Association Transport Layer Address gNB-CU" (.elsewhere "38.473 9.3.2.4")],
  may_ "Transport Layer Address Info" (.elsewhere "38.473 9.3.2.5") (some .ignore),
  may_ "Coverage Modification Notification" (.elsewhere "38.473 9.3.1.213") (some .ignore),
  may_ "gNB-DU Name" (.text 1 150) (some .ignore),
  may_ "Extended gNB-DU Name" (.elsewhere "38.473 9.3.1.205") (some .ignore),
  may_ "RRC Terminating IAB-Donor Related Info" (.elsewhere "38.473 9.3.1.306") (some .reject),
  may_ "Mobile IAB-MT User Location Information" (.elsewhere "38.473 9.3.1.307") (some .ignore),
  may_ "Future Coverage Modification Notification" (.elsewhere "38.473 9.3.1.368") (some .ignore)]⟩

/-- What the sender of 9.2.1.7 says. -/
def gnbDuConfigurationUpdateMeanings : List MessageMeaning := [
    { ie := ["Served Cells To Add List"], written := .any, fact := "it has every cell that the gNB-DU serves and that was added" },
    { ie := ["Served Cells To Modify List"], written := .any, fact := "it has every cell that the gNB-DU serves and that was modified" },
    { ie := ["Served Cells To Delete List"], written := .any, fact := "it has every cell that the gNB-DU served and that was deleted" },
    { ie := ["Cells Status List"], written := .any, fact := "it has every active cell" },
    { ie := ["Served Cells To Add List", "Served Cell Information"], written := .any, fact := "it is about a cell configured in the gNB-DU" },
    { ie := ["Served Cells To Modify List", "Served Cell Information"], written := .any, fact := "it is about a cell configured in the gNB-DU" },
    { ie := ["Served Cells To Add List", "gNB-DU System Information"], written := .any, fact := "it is the RRC container with the system information that the gNB-DU owns" },
    { ie := ["Served Cells To Modify List", "gNB-DU System Information"], written := .any, fact := "it is the RRC container with the system information that the gNB-DU owns" },
    { ie := ["Dedicated SI Delivery Needed UE List"], written := .any, fact := "these UEs cannot receive the system information that is broadcast" },
    { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address"], written := .any, fact := "this transport layer address is one of the gNB-DU" },
    { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address gNB-CU"], written := .any, fact := "this transport layer address is one of the gNB-CU" },
    { ie := ["gNB-DU Name"], written := .any, fact := "people can read it as the name of the gNB-DU" },
    { ie := ["RRC Terminating IAB-Donor Related Info"], written := .any, fact := "it is about the IAB-donor where the RRC connection of the mobile IAB-node ends" }]

/-- An example of this message, with what its sender knows. -/
def gnbDuConfigurationUpdateExample : MessageSent "GNB-DU CONFIGURATION UPDATE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "Served Cells To Add List" [[num "Served Cell Information" 7]], list "Served Cells To Modify List" [[num "Old NR CGI" 7, num "Served Cell Information" 7]], list "Served Cells To Delete List" [[num "Old NR CGI" 7]], list "Cells Status List" [[num "NR CGI" 7, num "Service Status" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Served Cells To Add List", .reject)]
  facts := [
    { what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] },
    { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] },
    { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] },
    { what := "it has every active cell", ie := ["Cells Status List"] }]

/-! ## 9.2.1.8 GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- The table of 9.2.1.8. -/
def gnbDuConfigurationUpdateAcknowledgeTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "Cells to be Activated List" .optional (some .reject) "Cells to be Activated List Item" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "NR PCI" (.integer [(0, 1007)]),
    may_ "gNB-CU System Information" (.elsewhere "38.473 9.3.1.42") (some .reject),
    may_ "Available PLMN List" (.elsewhere "38.473 9.3.1.65") (some .ignore),
    may_ "Extended Available PLMN List" (.elsewhere "38.473 9.3.1.76") (some .ignore),
    may_ "IAB Info IAB-donor-CU" (.elsewhere "38.473 9.3.1.105") (some .ignore),
    may_ "Available SNPN ID List" (.elsewhere "38.473 9.3.1.163") (some .ignore),
    may_ "MBS Broadcast Neighbour Cell List" (.elsewhere "38.473 9.3.1.226") (some .ignore),
    may_ "SSBs within the cell to be Activated List" (.elsewhere "38.473 9.3.1.326") (some .reject)],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  .list "Cells to be Deactivated List" .optional (some .reject) "Cells to be Deactivated List Item" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  may_ "Transport Layer Address Info" (.elsewhere "38.473 9.3.2.5") (some .ignore),
  may_ "Uplink BH Non-UP Traffic Mapping" (.elsewhere "38.473 9.3.1.103") (some .reject),
  may_ "BAP Address" (.elsewhere "38.473 9.3.1.111") (some .ignore),
  may_ "Cells for SON List" (.elsewhere "38.473 9.3.1.214") (some .ignore)]⟩

/-- When these IEs of 9.2.1.8 are there.
Differs: FiveG.F1ap.f1SetupResponseConditions, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def gnbDuConfigurationUpdateAcknowledgeConditions : List PresenceCondition := [
    { ie := ["Cells to be Activated List", "Extended Available PLMN List"], when := (.both (.has "Available PLMN List") (.fact "more than 6 available PLMNs are to be signalled")) }]

/-- What the sender of 9.2.1.8 says. -/
def gnbDuConfigurationUpdateAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the update of the information of the F1-C interface instance is acknowledged" },
    { ie := ["Cells to be Activated List"], written := .any, fact := "these are the cells to activate" },
    { ie := ["Cells to be Activated List", "NR PCI"], written := .any, fact := "this is the physical cell ID of the cell" },
    { ie := ["Cells to be Activated List", "gNB-CU System Information"], written := .any, fact := "it is the RRC container with the system information that the gNB-CU owns" },
    { ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], written := .any, fact := "the IAB-donor-CU sends this IAB-related configuration" },
    { ie := ["Cells to be Activated List", "Available SNPN ID List"], written := .any, fact := "these SNPNs are available in the cell" },
    { ie := ["Cells to be Deactivated List"], written := .any, fact := "these are the cells to deactivate" },
    { ie := ["BAP Address"], written := .any, fact := "this BAP address is assigned to the IAB-donor-DU" }]

/-- What the receiver of 9.2.1.8 does with these IEs.
Differs: FiveG.F1ap.f1SetupResponseDuties, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def gnbDuConfigurationUpdateAcknowledgeDuties : List ReceiverDuty := [
    { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "uses the IE", when := (.has "Available SNPN ID List"), yes := false },
    { ie := ["Cells to be Activated List", "Extended Available PLMN List"], deed := "uses the IE", when := (.has "Available SNPN ID List"), yes := false },
    { ie := ["Cells to be Activated List", "SSBs within the cell to be Activated List"], deed := "uses the IE", yes := false }]

/-- An example of this message, with what its sender knows. -/
def gnbDuConfigurationUpdateAcknowledgeExample : MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, num "gNB-CU System Information" 7, num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cells to be Activated List", .reject)]
  facts := [
    { what := "more than 6 available PLMNs are to be signalled" },
    { what := "the update of the information of the F1-C interface instance is acknowledged" },
    { what := "these are the cells to activate", ie := ["Cells to be Activated List"] },
    { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
    { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }]

/-! ## 9.2.1.9 GNB-DU CONFIGURATION UPDATE FAILURE -/

/-- The table of 9.2.1.9.
Differs: FiveG.F1ap.bapMappingConfigurationFailureTable, FiveG.F1ap.gnbDuResourceConfigurationFailureTable, FiveG.F1ap.iabTnlAddressFailureTable, FiveG.F1ap.iabUpConfigurationUpdateFailureTable, FiveG.F1ap.f1SetupFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def gnbDuConfigurationUpdateFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Time to wait" (.elsewhere "38.473 9.3.1.13") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.1.9 says. -/
def gnbDuConfigurationUpdateFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU Configuration Update has failed" }]

/-- An example of this message, with what its sender knows. -/
def gnbDuConfigurationUpdateFailureExample : MessageSent "GNB-DU CONFIGURATION UPDATE FAILURE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the gNB-DU Configuration Update has failed" }]

/-! ## 9.2.1.10 GNB-CU CONFIGURATION UPDATE -/

/-- The table of 9.2.1.10. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/23 in problems.json. -/
def gnbCuConfigurationUpdateTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "Cells to be Activated List" .optional (some .reject) "Cells to be Activated List Item" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "NR PCI" (.integer [(0, 1007)]),
    may_ "gNB-CU System Information" (.elsewhere "38.473 9.3.1.42") (some .reject),
    may_ "Available PLMN List" (.elsewhere "38.473 9.3.1.65") (some .ignore),
    may_ "Extended Available PLMN List" (.elsewhere "38.473 9.3.1.76") (some .ignore),
    may_ "IAB Info IAB-donor-CU" (.elsewhere "38.473 9.3.1.105") (some .ignore),
    may_ "Available SNPN ID List" (.elsewhere "38.473 9.3.1.163") (some .ignore),
    may_ "MBS Broadcast Neighbour Cell List" (.elsewhere "38.473 9.3.1.226") (some .ignore),
    may_ "SSBs within the cell to be Activated List" (.elsewhere "38.473 9.3.1.326") (some .reject)],
  .list "Cells to be Deactivated List" .optional (some .reject) "Cells to be Deactivated List Item" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  .list "gNB-CU TNL Association To Add List" .optional (some .ignore) "gNB-CU TNL Association To Add Item IEs" (some .ignore) 1 32 [
    must_ "TNL Association Transport Layer Information" (.elsewhere "38.473 9.3.2.4"),
    must_ "TNL Association Usage" (.words ["ue", "non-ue", "both"])],
  .list "gNB-CU TNL Association To Remove List" .optional (some .ignore) "gNB-CU TNL Association To Remove Item IEs" (some .ignore) 1 32 [
    must_ "TNL Association Transport Layer Address" (.elsewhere "38.473 9.3.2.4"),
    may_ "TNL Association Transport Layer Address gNB-DU" (.elsewhere "38.473 9.3.2.4") (some .reject)],
  .list "gNB-CU TNL Association To Update List" .optional (some .ignore) "gNB-CU TNL Association To Update Item IEs" (some .ignore) 1 32 [
    must_ "TNL Association Transport Layer Address" (.elsewhere "38.473 9.3.2.4"),
    may_ "TNL Association Usage" (.words ["ue", "non-ue", "both"])],
  .list "Cells to be barred List" .optional (some .ignore) "Cells to be barred List Item" (some .ignore) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Cell Barred" (.words ["barred", "not-barred"]),
    may_ "IAB Barred" (.words ["barred", "not-barred"]) (some .ignore),
    may_ "Mobile IAB Barred" (.words ["barred", "not-barred"]) (some .ignore)],
  .list "Protected E-UTRA Resources List" .optional (some .reject) "Protected E-UTRA Resources List Item" (some .reject) 1 256 [
    must_ "Spectrum Sharing Group ID" (.integer [(1, 256)]),
    .list "E-UTRA Cells List" .mandatory none "E-UTRA Cells List Item" none 1 256 [
      must_ "EUTRA Cell ID" (.bits 28 28),
      must_ "Served E-UTRA Cell Information" (.elsewhere "38.473 9.3.1.64")]],
  .list "Neighbour Cell Information List" .optional (some .ignore) "Neighbour Cell Information List Item" (some .ignore) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "Intended TDD DL-UL Configuration" (.elsewhere "38.473 9.3.1.89"),
    may_ "SBFD Frequency Configuration" (.octets none) (some .ignore),
    may_ "SSB Resource Configuration" (.octets none) (some .ignore),
    may_ "NZP CSI-RS Resources Configuration" (.elsewhere "38.473 9.3.1.356") (some .ignore),
    may_ "SRS Resource Configuration" (.elsewhere "38.473 9.3.1.357") (some .ignore)],
  may_ "Transport Layer Address Info" (.elsewhere "38.473 9.3.2.5") (some .ignore),
  may_ "Uplink BH Non-UP Traffic Mapping" (.elsewhere "38.473 9.3.1.103") (some .reject),
  may_ "BAP Address" (.elsewhere "38.473 9.3.1.111") (some .ignore),
  may_ "CCO Assistance Information" (.elsewhere "38.473 9.3.1.211") (some .ignore),
  may_ "Cells for SON List" (.elsewhere "38.473 9.3.1.214") (some .ignore),
  may_ "gNB-CU Name" (.text 1 150) (some .ignore),
  may_ "Extended gNB-CU Name" (.elsewhere "38.473 9.3.1.206") (some .ignore),
  .list "Cells Allowed to be Deactivated List" .optional (some .ignore) "Cells Allowed to be Deactivated List Item" (some .ignore) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  .group "On-demand SIB1 Cell" .optional (some .ignore) [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "On-demand SIB1 Indicator" (.words ["start", "stop"])],
  may_ "Predicted CCO Assistance Information" (.elsewhere "38.473 9.3.1.367") (some .ignore),
  may_ "Neighbour Future Coverage Modification Notification" (.elsewhere "38.473 9.3.1.369") (some .ignore)]⟩

/-- When these IEs of 9.2.1.10 are there.
Differs: FiveG.F1ap.f1SetupResponseConditions, FiveG.F1ap.gnbDuConfigurationUpdateAcknowledgeConditions, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def gnbCuConfigurationUpdateConditions : List PresenceCondition := [
    { ie := ["Cells to be Activated List", "Extended Available PLMN List"], when := (.both (.has "Available PLMN List") (.fact "more than 6 available PLMNs are to be signalled")) }]

/-- What these IEs of 9.2.1.10 have in them. -/
def gnbCuConfigurationUpdateContents : List Content := [
    { ie := ["Neighbour Cell Information List", "SBFD Frequency Configuration"], held := (.holds ["SBFD-Subband-Allocation-r19"]) },
    { ie := ["Neighbour Cell Information List", "SSB Resource Configuration"], held := (.holds ["MeasTiming"]) }]

/-- What the sender of 9.2.1.10 says. -/
def gnbCuConfigurationUpdateMeanings : List MessageMeaning := [
    { ie := ["Cells to be Activated List"], written := .any, fact := "these are the cells to activate or to modify" },
    { ie := ["Cells to be Activated List", "NR PCI"], written := .any, fact := "this is the physical cell ID of the cell" },
    { ie := ["Cells to be Activated List", "gNB-CU System Information"], written := .any, fact := "it is the RRC container with the system information that the gNB-CU owns" },
    { ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], written := .any, fact := "the IAB-donor-CU sends this IAB-related configuration" },
    { ie := ["Cells to be Activated List", "Available SNPN ID List"], written := .any, fact := "these SNPNs are available in the cell" },
    { ie := ["Cells to be Activated List", "SSBs within the cell to be Activated List"], written := .any, fact := "the gNB-CU asks to activate these SSB beams of the cell" },
    { ie := ["Cells to be Deactivated List"], written := .any, fact := "these are the cells to deactivate" },
    { ie := ["gNB-CU TNL Association To Add List", "TNL Association Transport Layer Information"], written := .any, fact := "this transport layer address is one of the gNB-CU" },
    { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address"], written := .any, fact := "this transport layer address is one of the gNB-CU" },
    { ie := ["gNB-CU TNL Association To Update List", "TNL Association Transport Layer Address"], written := .any, fact := "this transport layer address is one of the gNB-CU" },
    { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address gNB-DU"], written := .any, fact := "this transport layer address is one of the gNB-DU" },
    { ie := ["gNB-CU TNL Association To Add List", "TNL Association Usage"], written := (.word "ue"), fact := "the TNL association is used for UE-associated signalling only" },
    { ie := ["gNB-CU TNL Association To Update List", "TNL Association Usage"], written := (.word "ue"), fact := "the TNL association is used for UE-associated signalling only" },
    { ie := ["gNB-CU TNL Association To Add List", "TNL Association Usage"], written := (.word "non-ue"), fact := "the TNL association is used for non-UE-associated signalling only" },
    { ie := ["gNB-CU TNL Association To Update List", "TNL Association Usage"], written := (.word "non-ue"), fact := "the TNL association is used for non-UE-associated signalling only" },
    { ie := ["gNB-CU TNL Association To Add List", "TNL Association Usage"], written := (.word "both"), fact := "the TNL association is used for both UE-associated and non-UE-associated signalling" },
    { ie := ["gNB-CU TNL Association To Update List", "TNL Association Usage"], written := (.word "both"), fact := "the TNL association is used for both UE-associated and non-UE-associated signalling" },
    { ie := ["Cells to be barred List"], written := .any, fact := "these are the cells to bar" },
    { ie := ["Cells to be barred List", "IAB Barred"], written := (.word "barred"), fact := "the iab-Support of TS 38.331 is sent in SIB1", so := false },
    { ie := ["Cells to be barred List", "IAB Barred"], written := (.word "not-barred"), fact := "the iab-Support of TS 38.331 is sent in SIB1" },
    { ie := ["Cells to be barred List", "Mobile IAB Barred"], written := (.word "barred"), fact := "the mobileIAB-Support of TS 38.331 is sent in SIB1", so := false },
    { ie := ["Cells to be barred List", "Mobile IAB Barred"], written := (.word "not-barred"), fact := "the mobileIAB-Support of TS 38.331 is sent in SIB1" },
    { ie := ["Protected E-UTRA Resources List"], written := .any, fact := "these are protected E-UTRA resources" },
    { ie := ["Protected E-UTRA Resources List", "Spectrum Sharing Group ID"], written := .any, fact := "the E-UTRA cells of this item take part in the resource coordination with the NR cells of the same Spectrum Sharing Group ID" },
    { ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List"], written := .any, fact := "these are the E-UTRA cells that it applies to" },
    { ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "EUTRA Cell ID"], written := .any, fact := "this is the E-UTRAN Cell Identifier of the ECGI, as TS 36.423 9.2.14 defines it" },
    { ie := ["BAP Address"], written := .any, fact := "this BAP address is assigned to the IAB-donor-DU" },
    { ie := ["CCO Assistance Information"], written := .any, fact := "it assists CCO for cells and beams of this gNB-DU of the same NG-RAN node, or for some that the gNB-DU does not serve" },
    { ie := ["gNB-CU Name"], written := .any, fact := "people can read it as the name of the gNB-CU" },
    { ie := ["Predicted CCO Assistance Information"], written := .any, fact := "it assists CCO by prediction for cells and beams that this gNB-DU of the same NG-RAN node serves" },
    { ie := ["Neighbour Future Coverage Modification Notification"], written := .any, fact := "these coverage changes to come are of cells and beams that the gNB-DU does not serve" }]

/-- What the receiver of 9.2.1.10 does with these IEs. -/
def gnbCuConfigurationUpdateDuties : List ReceiverDuty := [
    { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "uses the IE", when := (.has "Available SNPN ID List"), yes := false },
    { ie := ["Cells to be Activated List", "Extended Available PLMN List"], deed := "uses the IE", when := (.has "Available SNPN ID List"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def gnbCuConfigurationUpdateExample : MessageSent "GNB-CU CONFIGURATION UPDATE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, num "gNB-CU System Information" 7, num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "IAB Info IAB-donor-CU" 7, num "Available SNPN ID List" 7]], list "Neighbour Cell Information List" [[num "NR CGI" 7, group "SBFD Frequency Configuration" [group "SBFD-Subband-Allocation-r19" []], group "SSB Resource Configuration" [group "MeasTiming" []]]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cells to be Activated List", .reject)]
  facts := [
    { what := "more than 6 available PLMNs are to be signalled" },
    { what := "these are the cells to activate or to modify", ie := ["Cells to be Activated List"] },
    { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
    { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
    { what := "the IAB-donor-CU sends this IAB-related configuration", ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], place := [1] }]

/-! ## 9.2.1.11 GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- The table of 9.2.1.11. -/
def gnbCuConfigurationUpdateAcknowledgeTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "Cells Failed to be Activated List" .optional (some .reject) "Cells Failed to be Activated Item" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  .list "gNB-CU TNL Association Setup List" .optional (some .ignore) "gNB-CU TNL Association Setup Item IEs" (some .ignore) 1 32 [
    must_ "TNL Association Transport Layer Address" (.elsewhere "38.473 9.3.2.4")],
  .list "gNB-CU TNL Association Failed to Setup List" .optional (some .ignore) "gNB-CU TNL Association Failed To Setup Item IEs" (some .ignore) 1 32 [
    must_ "TNL Association Transport Layer Address" (.elsewhere "38.473 9.3.2.4"),
    must_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "Dedicated SI Delivery Needed UE List" .optional (some .ignore) "Dedicated SI Delivery Needed UE List" (some .ignore) 1 65536 [
    must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  may_ "Transport Layer Address Info" (.elsewhere "38.473 9.3.2.5") (some .ignore),
  .list "Cells with SSBs Activated List" .optional (some .ignore) "Cells with SSBs Activated List Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    .list "SSBs activated List" .mandatory none "" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)])]]]⟩

/-- What the sender of 9.2.1.11 says. -/
def gnbCuConfigurationUpdateAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the update of the information of the F1-C interface instance is acknowledged" },
    { ie := ["Cells Failed to be Activated List"], written := .any, fact := "these are the cells whose activation failed" },
    { ie := ["gNB-CU TNL Association Setup List", "TNL Association Transport Layer Address"], written := .any, fact := "this transport layer address is one of the gNB-CU" },
    { ie := ["gNB-CU TNL Association Failed to Setup List", "TNL Association Transport Layer Address"], written := .any, fact := "this transport layer address is one of the gNB-CU" },
    { ie := ["Dedicated SI Delivery Needed UE List"], written := .any, fact := "these UEs cannot receive the system information that is broadcast" },
    { ie := ["Cells with SSBs Activated List", "SSBs activated List", "SSB Index"], written := .any, fact := "the SSB beam with this index is activated" }]

/-- An example of this message, with what its sender knows. -/
def gnbCuConfigurationUpdateAcknowledgeExample : MessageSent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "Cells Failed to be Activated List" [[num "NR CGI" 7, num "Cause" 7]], list "gNB-CU TNL Association Setup List" [[num "TNL Association Transport Layer Address" 7]], list "gNB-CU TNL Association Failed to Setup List" [[num "TNL Association Transport Layer Address" 7, num "Cause" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cells Failed to be Activated List", .reject)]
  facts := [
    { what := "the update of the information of the F1-C interface instance is acknowledged" },
    { what := "these are the cells whose activation failed", ie := ["Cells Failed to be Activated List"] },
    { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Setup List", "TNL Association Transport Layer Address"], place := [1] },
    { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Failed to Setup List", "TNL Association Transport Layer Address"], place := [1] }]

/-! ## 9.2.1.12 GNB-CU CONFIGURATION UPDATE FAILURE -/

/-- The table of 9.2.1.12.
Differs: FiveG.F1ap.bapMappingConfigurationFailureTable, FiveG.F1ap.gnbDuResourceConfigurationFailureTable, FiveG.F1ap.iabTnlAddressFailureTable, FiveG.F1ap.iabUpConfigurationUpdateFailureTable, FiveG.F1ap.f1SetupFailureTable, FiveG.F1ap.gnbDuConfigurationUpdateFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def gnbCuConfigurationUpdateFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Time to wait" (.elsewhere "38.473 9.3.1.13") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.1.12 says. -/
def gnbCuConfigurationUpdateFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-CU Configuration Update has failed" }]

/-- An example of this message, with what its sender knows. -/
def gnbCuConfigurationUpdateFailureExample : MessageSent "GNB-CU CONFIGURATION UPDATE FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the gNB-CU Configuration Update has failed" }]

end FiveG.F1ap
