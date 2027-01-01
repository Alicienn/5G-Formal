import FiveG.F1ap.Statements

/-! F1AP, RRC messages, warnings and system information: the tables of 38.473 9.2.3.1 to 9.2.5.1, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.3.1 INITIAL UL RRC MESSAGE TRANSFER -/

/-- The table of 9.2.3.1. -/
def initialUlRrcMessageTransferTable : Table := ⟨.ignore, [
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "NR CGI" (.elsewhere "38.473 9.3.1.12") (some .reject),
  must_ "C-RNTI" (.elsewhere "38.473 9.3.1.32") (some .reject),
  must_ "RRC-Container" (.elsewhere "38.473 9.3.1.6") (some .reject),
  may_ "DU to CU RRC Container" (.octets none) (some .reject),
  may_ "SUL Access Indication" (.words ["true"]) (some .ignore),
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .ignore),
  may_ "RAN UE ID" (.octets (some (8, 8))) (some .ignore),
  may_ "RRC-Container-RRCSetupComplete" (.elsewhere "38.473 9.3.1.6") (some .ignore),
  may_ "NR RedCap UE Indication" (.words ["true"]) (some .ignore),
  may_ "SDT Information" (.elsewhere "38.473 9.3.1.262") (some .ignore),
  may_ "Sidelink Relay Configuration" (.elsewhere "38.473 9.3.1.264") (some .ignore),
  may_ "NR eRedCap UE Indication" (.words ["true"]) (some .ignore)]⟩

/-- What these IEs of 9.2.3.1 have in them. -/
def initialUlRrcMessageTransferContents : List Content := [
    { ie := ["RRC-Container"], held := (.holds ["UL-CCCH-Message", "UL-CCCH1-Message"]) },
    { ie := ["DU to CU RRC Container"], held := (.holds ["CellGroupConfig"]) },
    { ie := ["RRC-Container-RRCSetupComplete"], held := (.holds ["UL-DCCH-Message"]) }]

/-- What the sender of 9.2.3.1 says. -/
def initialUlRrcMessageTransferMeanings : List MessageMeaning := [
    { ie := ["NR CGI"], written := .any, fact := "this is the cell where the UE is, by its NG-RAN Cell Global Identifier" },
    { ie := ["C-RNTI"], written := .any, fact := "the gNB-DU allocated this C-RNTI" },
    { ie := ["DU to CU RRC Container"], written := .any, fact := "it has at least the configuration of SRB1, and no ReconfigurationWithSync" },
    { ie := ["RRC-Container-RRCSetupComplete"], written := .any, fact := "the UL-DCCH-Message in it includes an RRCSetupComplete message" }]

/-- An example of this message, with what its sender knows. -/
def initialUlRrcMessageTransferExample : MessageSent "INITIAL UL RRC MESSAGE TRANSFER" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, group "RRC-Container" [group "UL-CCCH-Message" []], group "DU to CU RRC Container" [group "CellGroupConfig" []], num "Transaction ID" 7, group "RRC-Container-RRCSetupComplete" [group "UL-DCCH-Message" []]]
  criticality := [("Message Type", .ignore), ("gNB-DU UE F1AP ID", .reject), ("NR CGI", .reject)]
  facts := [
    { what := "this is the cell where the UE is, by its NG-RAN Cell Global Identifier", ie := ["NR CGI"] },
    { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] },
    { what := "it has at least the configuration of SRB1, and no ReconfigurationWithSync", ie := ["DU to CU RRC Container"] },
    { what := "the UL-DCCH-Message in it includes an RRCSetupComplete message", ie := ["RRC-Container-RRCSetupComplete"] }]

/-! ## 9.2.3.2 DL RRC MESSAGE TRANSFER -/

/-- The table of 9.2.3.2. -/
def dlRrcMessageTransferTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "old gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "SRB ID" (.elsewhere "38.473 9.3.1.7") (some .reject),
  may_ "Execute Duplication" (.words ["true"]) (some .ignore),
  must_ "RRC-Container" (.elsewhere "38.473 9.3.1.6") (some .reject),
  may_ "RAT-Frequency Priority Information" (.elsewhere "38.473 9.3.1.34") (some .reject),
  may_ "RRC Delivery Status Request" (.words ["true"]) (some .ignore),
  may_ "UE Context not retrievable" (.words ["true"]) (some .reject),
  may_ "Redirected RRC message" (.elsewhere "38.473 9.3.1.6") (some .reject),
  may_ "PLMN Assistance Info for Network Sharing" (.elsewhere "38.473 9.3.1.14") (some .ignore),
  may_ "New gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  may_ "Additional RRM Policy Index" (.elsewhere "38.473 9.3.1.90") (some .ignore),
  may_ "SRB Mapping Info" (.elsewhere "38.473 9.3.1.266") (some .ignore),
  may_ "PLMN Index NR Assistance Info for Network Sharing" (.integer [(1, 12)]) (some .ignore),
  may_ "Area-specific Semi-persistent SRS Positioning Information" (.elsewhere "38.473 9.3.1.372") (some .ignore)]⟩

/-- What these IEs of 9.2.3.2 have in them. -/
def dlRrcMessageTransferContents : List Content := [
    { ie := ["RRC-Container"], held := (.holds ["DL-DCCH-Message", "DL-CCCH-Message"]) },
    { ie := ["Redirected RRC message"], held := (.holds ["UL-CCCH-Message"]) }]

/-- What the sender of 9.2.3.2 says. -/
def dlRrcMessageTransferMeanings : List MessageMeaning := [
    { ie := ["RRC-Container"], written := .any, fact := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU" },
    { ie := ["RRC Delivery Status Request"], written := (.word "true"), fact := "the RRC DELIVERY REPORT procedure is requested for the RRC message" },
    { ie := ["SRB Mapping Info"], written := .any, fact := "SRB0 or SRB1 of the Remote UE is mapped to this Uu Relay RLC channel" },
    { ie := ["PLMN Index NR Assistance Info for Network Sharing"], written := .any, fact := "this is the index, in SIB1, of the PLMN or of the NPN" }]

/-- What the receiver of 9.2.3.2 does with these IEs. -/
def dlRrcMessageTransferDuties : List ReceiverDuty := [
    { ie := ["PLMN Assistance Info for Network Sharing"], deed := "uses the IE", when := (.has "PLMN Index NR Assistance Info for Network Sharing"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def dlRrcMessageTransferExample : MessageSent "DL RRC MESSAGE TRANSFER" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, group "RRC-Container" [group "DL-DCCH-Message" []], word "RRC Delivery Status Request" "true", group "Redirected RRC message" [group "UL-CCCH-Message" []], num "PLMN Assistance Info for Network Sharing" 7, num "SRB Mapping Info" 7, num "PLMN Index NR Assistance Info for Network Sharing" 1]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
    { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] },
    { what := "SRB0 or SRB1 of the Remote UE is mapped to this Uu Relay RLC channel", ie := ["SRB Mapping Info"] },
    { what := "this is the index, in SIB1, of the PLMN or of the NPN", ie := ["PLMN Index NR Assistance Info for Network Sharing"] }]

/-! ## 9.2.3.3 UL RRC MESSAGE TRANSFER -/

/-- The table of 9.2.3.3. -/
def ulRrcMessageTransferTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "SRB ID" (.elsewhere "38.473 9.3.1.7") (some .reject),
  must_ "RRC-Container" (.elsewhere "38.473 9.3.1.6") (some .reject),
  may_ "Selected PLMN ID" (.elsewhere "38.473 9.3.1.14") (some .reject),
  may_ "New gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject)]⟩

/-- What these IEs of 9.2.3.3 have in them. -/
def ulRrcMessageTransferContents : List Content := [
    { ie := ["RRC-Container"], held := (.holds ["UL-DCCH-Message"]), when := (.not (.fact "the message is for a CG-SDT")) },
    { ie := ["RRC-Container"], held := (.holds ["UL-DCCH-Message", "UL-CCCH-Message", "UL-CCCH1-Message"]), when := (.fact "the message is for a CG-SDT") }]

/-- What the sender of 9.2.3.3 says. -/
def ulRrcMessageTransferMeanings : List MessageMeaning := [
    { ie := ["RRC-Container"], written := .any, fact := "what it has of a UL-DCCH-Message is encapsulated in a PDCP PDU" }]

/-- An example of this message, with what its sender knows. -/
def ulRrcMessageTransferExample : MessageSent "UL RRC MESSAGE TRANSFER" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, group "RRC-Container" [group "UL-DCCH-Message" []]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the message is for a CG-SDT" },
    { what := "what it has of a UL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] }]

/-! ## 9.2.3.4 RRC DELIVERY REPORT -/

/-- The table of 9.2.3.4. -/
def rrcDeliveryReportTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "RRC Delivery Status" (.elsewhere "38.473 9.3.1.71") (some .ignore),
  must_ "SRB ID" (.elsewhere "38.473 9.3.1.7") (some .ignore)]⟩

/-- What the sender of 9.2.3.4 says. -/
def rrcDeliveryReportMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how the delivery of DL RRC messages went" }]

/-- An example of this message, with what its sender knows. -/
def rrcDeliveryReportExample : MessageSent "RRC DELIVERY REPORT" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RRC Delivery Status" 7, num "SRB ID" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "this is how the delivery of DL RRC messages went" }]

/-! ## 9.2.4.1 WRITE-REPLACE WARNING REQUEST -/

/-- The table of 9.2.4.1. -/
def writeReplaceWarningRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "PWS System Information" (.elsewhere "38.473 9.3.1.58") (some .reject),
  must_ "Repetition Period" (.elsewhere "38.473 9.3.1.59") (some .reject),
  must_ "Number of Broadcasts Requested" (.elsewhere "38.473 9.3.1.60") (some .reject),
  .list "Cell To Be Broadcast List" .optional (some .reject) "Cell to Be Broadcast Item IEs" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")]]⟩

/-- What the sender of 9.2.4.1 says. -/
def writeReplaceWarningRequestMeanings : List MessageMeaning := [
    { ie := ["PWS System Information"], written := .any, fact := "it has the system information for public warning of TS 38.331" }]

/-- An example of this message, with what its sender knows. -/
def writeReplaceWarningRequestExample : MessageSent "WRITE-REPLACE WARNING REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "PWS System Information" 7, num "Repetition Period" 7, num "Number of Broadcasts Requested" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("PWS System Information", .reject)]
  facts := [
    { what := "it has the system information for public warning of TS 38.331", ie := ["PWS System Information"] }]

/-! ## 9.2.4.2 WRITE-REPLACE WARNING RESPONSE -/

/-- The table of 9.2.4.2. -/
def writeReplaceWarningResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "Cell Broadcast Completed List" .optional (some .reject) "Cell Broadcast Completed Item IEs" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  .list "Dedicated SI Delivery Needed UE List" .optional (some .ignore) "Dedicated SI Delivery Needed UE Item" (some .ignore) 1 65536 [
    must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")]]⟩

/-- What the sender of 9.2.4.2 says. -/
def writeReplaceWarningResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU acknowledges the request to start or to overwrite a warning message" },
    { ie := ["Dedicated SI Delivery Needed UE List"], written := .any, fact := "these UEs cannot receive the system information that is broadcast" }]

/-- An example of this message, with what its sender knows. -/
def writeReplaceWarningResponseExample : MessageSent "WRITE-REPLACE WARNING RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cell Broadcast Completed List", .reject)]
  facts := [
    { what := "the gNB-DU acknowledges the request to start or to overwrite a warning message" },
    { what := "these UEs cannot receive the system information that is broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }]

/-! ## 9.2.4.3 PWS CANCEL REQUEST -/

/-- The table of 9.2.4.3. -/
def pwsCancelRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Number of Broadcasts Requested" (.elsewhere "38.473 9.3.1.60") (some .reject),
  .list "Cell Broadcast To Be Cancelled List" .optional (some .reject) "Cell Broadcast to Be Cancelled Item IEs" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  may_ "Cancel-all Warning Messages Indicator" (.words ["true"]) (some .reject),
  .group "Notification Information" .optional (some .reject) [
    must_ "Message Identifier" (.elsewhere "38.473 9.3.1.81"),
    must_ "Serial Number" (.elsewhere "38.473 9.3.1.82")]]⟩

/-- What the receiver of 9.2.4.3 does with these IEs. -/
def pwsCancelRequestDuties : List ReceiverDuty := [
    { ie := ["Number of Broadcasts Requested"], deed := "uses the IE", yes := false },
    { ie := ["Notification Information"], deed := "uses the IE", when := (.has "Cancel-all Warning Messages Indicator"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def pwsCancelRequestExample : MessageSent "PWS CANCEL REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, word "Cancel-all Warning Messages Indicator" "true", group "Notification Information" [num "Message Identifier" 7, num "Serial Number" 7]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Number of Broadcasts Requested", .reject)]

/-! ## 9.2.4.4 PWS CANCEL RESPONSE -/

/-- The table of 9.2.4.4. -/
def pwsCancelResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "Cell Broadcast Cancelled List" .optional (some .reject) "Cell Broadcast Cancelled Item IEs" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Number of Broadcasts" (.integer [(0, 65535)])],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What these IEs of 9.2.4.4 have in them. -/
def pwsCancelResponseContents : List Content := [
    { ie := ["Cell Broadcast Cancelled List", "Number of Broadcasts"], held := (.oneOf [.number 0]), when := (.fact "no valid result is known or available for the cell") },
    { ie := ["Cell Broadcast Cancelled List", "Number of Broadcasts"], held := (.oneOf [.number 65535]), when := (.fact "the counter of the broadcasts in the cell has overflowed") }]

/-- An example of this message, with what its sender knows. -/
def pwsCancelResponseExample : MessageSent "PWS CANCEL RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 0]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cell Broadcast Cancelled List", .reject)]
  facts := [
    { what := "no valid result is known or available for the cell" }]

/-! ## 9.2.4.5 PWS RESTART INDICATION -/

/-- The table of 9.2.4.5. -/
def pwsRestartIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "NR CGI List for Restart List" .mandatory (some .reject) "NR CGI List for Restart Item IEs" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")]]⟩

/-- What the sender of 9.2.4.5 says. -/
def pwsRestartIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "PWS information for cells of the gNB-DU is available if it is needed" }]

/-- An example of this message, with what its sender knows. -/
def pwsRestartIndicationExample : MessageSent "PWS RESTART INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "NR CGI List for Restart List" [[num "NR CGI" 7]]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("NR CGI List for Restart List", .reject)]
  facts := [
    { what := "PWS information for cells of the gNB-DU is available if it is needed" }]

/-! ## 9.2.4.6 PWS FAILURE INDICATION -/

/-- The table of 9.2.4.6. -/
def pwsFailureIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "PWS failed NR CGI List" .optional (some .reject) "PWS failed NR CGI Item IEs" (some .reject) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Number of Broadcasts" (.integer [(0, 65535)])]]⟩

/-- What the sender of 9.2.4.6 says. -/
def pwsFailureIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the PWS operation under way has failed in cells of the gNB-DU" }]

/-- What the receiver of 9.2.4.6 does with these IEs. -/
def pwsFailureIndicationDuties : List ReceiverDuty := [
    { ie := ["PWS failed NR CGI List", "Number of Broadcasts"], deed := "uses the IE", yes := false }]

/-- An example of this message, with what its sender knows. -/
def pwsFailureIndicationExample : MessageSent "PWS FAILURE INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "PWS failed NR CGI List" [[num "NR CGI" 7, num "Number of Broadcasts" 1]]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("PWS failed NR CGI List", .reject)]
  facts := [
    { what := "the PWS operation under way has failed in cells of the gNB-DU" }]

/-! ## 9.2.5.1 SYSTEM INFORMATION DELIVERY COMMAND -/

/-- The table of 9.2.5.1. -/
def systemInformationDeliveryCommandTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "NR CGI" (.elsewhere "38.473 9.3.1.12") (some .reject),
  must_ "SIType List" (.elsewhere "38.473 9.3.1.62") (some .reject),
  must_ "Confirmed UE ID" (.elsewhere "38.473 9.3.1.5") (some .reject)]⟩

/-- What the sender of 9.2.5.1 says.
Differs: FiveG.F1ap.positioningSystemInformationDeliveryCommandMeanings, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def systemInformationDeliveryCommandMeanings : List MessageMeaning := [
    { ie := ["NR CGI"], written := .any, fact := "this identifies the NR cell" }]

/-- An example of this message, with what its sender knows. -/
def systemInformationDeliveryCommandExample : MessageSent "SYSTEM INFORMATION DELIVERY COMMAND" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("NR CGI", .reject)]
  facts := [
    { what := "this identifies the NR cell", ie := ["NR CGI"] }]

end FiveG.F1ap
