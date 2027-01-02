import FiveG.Xnap.Events

/-! XnAP, paging, retrieval of the UE context and Xn-U addresses: the tables of 38.423 9.1.1.7, 9.1.1.8, 9.1.1.9, 9.1.1.10, 9.1.1.11, 9.1.1.15, 9.1.1.16, 9.1.1.17, 9.1.1.18 and 9.1.1.19, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.1.7 RAN PAGING -/

/-- The table of 9.1.1.7. -/
def ranPagingTable : Table := ⟨.reject, [
  .choice "UE Identity Index Value" .mandatory (some .reject) [
    .group "Length-10" .alternative none [
      must_ "Index Length-10" (.bits 10 10)]],
  must_ "UE RAN Paging Identity" (.elsewhere "38.423 9.2.3.43") (some .ignore),
  must_ "Paging DRX" (.elsewhere "38.423 9.2.3.66") (some .ignore),
  must_ "RAN Paging Area" (.elsewhere "38.423 9.2.3.38") (some .reject),
  may_ "Paging Priority" (.elsewhere "38.423 9.2.3.44") (some .ignore),
  may_ "Assistance Data for RAN Paging" (.elsewhere "38.423 9.2.3.41") (some .ignore),
  may_ "UE Radio Capability for Paging" (.elsewhere "38.423 9.2.3.91") (some .ignore),
  may_ "Extended UE Identity Index Value" (.elsewhere "38.423 9.2.3.141") (some .ignore),
  may_ "E-UTRA Paging eDRX Information" (.elsewhere "38.423 9.2.3.142") (some .ignore),
  may_ "UE Specific DRX" (.elsewhere "38.423 9.2.3.143") (some .ignore),
  may_ "NR Paging eDRX Information" (.elsewhere "38.423 9.2.3.161") (some .ignore),
  may_ "NR Paging eDRX Information for RRC INACTIVE" (.elsewhere "38.423 9.2.3.162") (some .ignore),
  may_ "Paging Cause" (.words ["voice"]) (some .ignore),
  may_ "PEIPS Assistance Information" (.elsewhere "38.423 9.2.3.166") (some .ignore),
  may_ "Hashed UE Identity Index Value" (.elsewhere "38.423 9.2.3.144a") (some .ignore),
  may_ "MT-SDT Information" (.elsewhere "38.423 9.2.3.172") (some .ignore),
  may_ "NR Paging Long eDRX Information for RRC INACTIVE" (.elsewhere "38.423 9.2.3.195") (some .ignore),
  may_ "LP-WUSPS Assistance Information" (.elsewhere "38.423 9.2.3.233") (some .ignore),
  may_ "Further Extended UE Identity Index Value" (.elsewhere "38.423 9.2.3.234") (some .ignore),
  may_ "LP-WUS Disable Indication" (.words ["true"]) (some .ignore)]⟩

/-- What the message of 9.1.1.7, and the values of its IEs, say. -/
def ranPagingMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "a UE is to be paged" },
    { ie := ["Length-10", "Index Length-10"], written := .any, fact := "it is coded as TS 38.304 and TS 36.304 specify" },
    { ie := ["Paging DRX"], written := .any, fact := "this is the RAN paging cycle of TS 36.304 and TS 38.304" },
    { ie := ["Extended UE Identity Index Value"], written := .any, fact := "it is coded as TS 36.304 and TS 38.304 specify" },
    { ie := ["UE Specific DRX"], written := .any, fact := "this is the UE-specific paging cycle of TS 36.304 and TS 38.304" }]

/-- What the receiver does with these IEs of 9.1.1.7, or does not do.
Differs: FiveG.F1ap.pagingDuties, of another clause: a correction of one leaves the other -/
def ranPagingDuties : List ReceiverDuty := [
    { ie := ["Extended UE Identity Index Value"], deed := "uses the IE", when := (.has "Further Extended UE Identity Index Value"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def ranPagingExample : MessageSent "RAN PAGING" where
  ies := [group "Length-10" [word "Index Length-10" "1000000000"], num "UE RAN Paging Identity" 7, num "Paging DRX" 7, num "RAN Paging Area" 7]
  criticality := [("Message Type", .reject), ("CHOICE UE Identity Index Value", .reject), ("UE RAN Paging Identity", .ignore)]
  facts := [
    { what := "a UE is to be paged" },
    { what := "this is the RAN paging cycle of TS 36.304 and TS 38.304", ie := ["Paging DRX"] }]

/-! ## 9.1.1.8 RETRIEVE UE CONTEXT REQUEST -/

/-- The table of 9.1.1.8. -/
def retrieveUeContextRequestTable : Table := ⟨.reject, [
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "UE Context ID" (.elsewhere "38.423 9.2.3.40") (some .reject),
  must_ "Integrity protection" (.bits 16 16) (some .reject),
  must_ "New Cell Identifier" (.elsewhere "38.423 9.2.2.9") (some .reject),
  may_ "RRC Resume Cause" (.elsewhere "38.423 9.2.3.61") (some .ignore),
  may_ "SDT Support Request" (.elsewhere "38.423 9.2.3.163") (some .ignore),
  may_ "SRS Positioning Configuration Or Activation Request" (.words ["true"]) (some .ignore)]⟩

/-- What the message of 9.1.1.8, and the values of its IEs, say. -/
def retrieveUeContextRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for the UE context to be transferred to it" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node allocated this ID" },
    { ie := ["Integrity protection"], written := .any, fact := "for an RRC Resume, it corresponds to the resumeMAC-I of the RRCResumeRequest or the RRCResumeRequest1 of TS 38.331, or to the shortResumeMAC-I of the RRCConnectionResumeRequest of TS 36.331" },
    { ie := ["Integrity protection"], written := .any, fact := "for an RRC Reestablishment, it corresponds to the shortMAC-I of the RRCReestablishmentRequest of TS 38.331 or of the RRCConnectionReestablishmentRequest of TS 36.331" },
    { ie := ["Integrity protection"], written := .any, fact := "for an RRC Resume for UP CIoT optimisation, it corresponds to the shortResumeMAC-I of the RRCConnectionResumeRequest or the RRCConnectionResumeRequest-NB of TS 36.331" },
    { ie := ["New Cell Identifier"], written := .any, fact := "for an RRC Resume, it corresponds to the targetCellIdentity of the VarResumeMAC-Input of TS 38.331 or to the cellIdentity of the VarShortINACTIVE-MAC-Input of TS 36.331" },
    { ie := ["New Cell Identifier"], written := .any, fact := "for an RRC Reestablishment, it corresponds to the targetCellIdentity of the VarShortMAC-Input of TS 38.331 or to the cellIdentity of the VarShortMAC-Input of TS 36.331" },
    { ie := ["New Cell Identifier"], written := .any, fact := "for an RRC Resume for UP CIoT optimisation, it corresponds to the cellIdentity of the VarShortResumeMAC-Input or the VarShortResumeMAC-Input-NB of TS 36.331" },
    { ie := ["RRC Resume Cause"], written := .any, fact := "for an RNA update, it is the resumeCause that the UE gave in the RRCResumeRequest or the RRCResumeRequest1 of TS 38.331, or the resumeCause-r15 of the RRCConnectionResumeRequest of TS 36.331" }]

/-- An example of this message, with what its sender knows. -/
def retrieveUeContextRequestExample : MessageSent "RETRIEVE UE CONTEXT REQUEST" where
  ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "UE Context ID" 7, word "Integrity protection" "1000000000000000", num "New Cell Identifier" 7]
  criticality := [("Message Type", .reject), ("New NG-RAN node UE XnAP ID reference", .reject), ("UE Context ID", .reject)]
  facts := [
    { what := "the sender asks for the UE context to be transferred to it" },
    { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.9 RETRIEVE UE CONTEXT RESPONSE -/

/-- The table of 9.1.1.9. -/
def retrieveUeContextResponseTable : Table := ⟨.reject, [
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Old NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "GUAMI" (.elsewhere "38.423 9.2.3.24") (some .reject),
  must_ "UE Context Information - Retrieve UE Context Response" (.elsewhere "38.423 9.2.1.13") (some .reject),
  may_ "Trace Activation" (.elsewhere "38.423 9.2.3.55") (some .ignore),
  may_ "Masked IMEISV" (.elsewhere "38.423 9.2.3.32") (some .ignore),
  may_ "Location Reporting Information" (.elsewhere "38.423 9.2.3.47") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "NR V2X Services Authorized" (.elsewhere "38.423 9.2.3.105") (some .ignore),
  may_ "LTE V2X Services Authorized" (.elsewhere "38.423 9.2.3.106") (some .ignore),
  may_ "PC5 QoS Parameters" (.elsewhere "38.423 9.2.3.109") (some .ignore),
  may_ "UE History Information" (.elsewhere "38.423 9.2.3.64") (some .ignore),
  may_ "UE History Information from the UE" (.elsewhere "38.423 9.2.3.110") (some .ignore),
  may_ "Management Based MDT PLMN List" (.elsewhere "38.423 9.2.3.133") (some .ignore),
  may_ "IAB Node Indication" (.words ["true"]) (some .reject),
  .group "UE Context Reference at the S-NG-RAN node" .optional (some .ignore) [
    must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16")],
  may_ "Time Synchronisation Assistance Information" (.elsewhere "38.423 9.2.3.153") (some .ignore),
  may_ "QMC Configuration Information" (.elsewhere "38.423 9.2.3.156") (some .ignore),
  may_ "5G ProSe Authorized" (.elsewhere "38.423 9.2.3.159") (some .ignore),
  may_ "5G ProSe PC5 QoS Parameters" (.elsewhere "38.423 9.2.3.160") (some .ignore),
  may_ "Aerial UE Subscription Information" (.elsewhere "38.423 9.2.3.175") (some .ignore),
  may_ "NR A2X Services Authorized" (.elsewhere "38.423 9.2.3.176") (some .ignore),
  may_ "LTE A2X Services Authorized" (.elsewhere "38.423 9.2.3.177") (some .ignore),
  may_ "A2X PC5 QoS Parameters" (.elsewhere "38.423 9.2.3.178") (some .ignore),
  may_ "Mobile IAB Authorization Status" (.elsewhere "38.423 9.2.2.105") (some .reject),
  may_ "Ranging and Sidelink Positioning Services Information" (.elsewhere "38.423 9.2.3.208") (some .ignore),
  may_ "Continuous MDT" (.elsewhere "38.423 9.2.3.97") (some .ignore)]⟩

/-- What the message of 9.1.1.9, and the values of its IEs, say. -/
def retrieveUeContextResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the UE context, transferred to the new NG-RAN node" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node allocated this ID" },
    { ie := ["Old NG-RAN node UE XnAP ID reference"], written := .any, fact := "the old NG-RAN node allocated this ID" },
    { ie := ["Location Reporting Information"], written := .any, fact := "these are the parameters that location reporting needs" },
    { ie := ["Continuous MDT"], written := .any, fact := "this is a continuous management-based MDT" }]

/-- What the receiver does with these IEs of 9.1.1.9, or does not do. -/
def retrieveUeContextResponseDuties : List ReceiverDuty := [
    { ie := ["PC5 QoS Parameters"], deed := "applies the IE though the UE is not authorised for NR V2X services", yes := false },
    { ie := ["5G ProSe PC5 QoS Parameters"], deed := "applies the IE though the UE is not authorised for 5G ProSe services", yes := false },
    { ie := ["A2X PC5 QoS Parameters"], deed := "applies the IE though the UE is not authorised for NR A2X services", yes := false },
    { ie := ["Ranging and Sidelink Positioning Services Information"], deed := "applies the IE though the UE is authorised neither for NR V2X services nor for 5G ProSe services", yes := false }]

/-- An example of this message, with what its sender knows. -/
def retrieveUeContextResponseExample : MessageSent "RETRIEVE UE CONTEXT RESPONSE" where
  ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, num "GUAMI" 7, num "UE Context Information - Retrieve UE Context Response" 7]
  criticality := [("Message Type", .reject), ("New NG-RAN node UE XnAP ID reference", .ignore), ("Old NG-RAN node UE XnAP ID reference", .ignore)]
  facts := [
    { what := "this is the UE context, transferred to the new NG-RAN node" },
    { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.10 RETRIEVE UE CONTEXT FAILURE -/

/-- The table of 9.1.1.10. -/
def retrieveUeContextFailureTable : Table := ⟨.reject, [
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  may_ "Old NG-RAN node To New NG-RAN node Resume Container" (.octets none) (some .ignore),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Semi-persistent Positioning Information" (.elsewhere "38.423 9.2.3.246") (some .ignore)]⟩

/-- What these IEs of 9.1.1.10 have in them. -/
def retrieveUeContextFailureContents : List Content := [
    { ie := ["Old NG-RAN node To New NG-RAN node Resume Container"], held := (.holds ["PDCP-C PDU with the RRCRelease of TS 38.331", "PDCP-C PDU with the RRCConnectionRelease of TS 36.331"]) }]

/-- What the message of 9.1.1.10, and the values of its IEs, say. -/
def retrieveUeContextFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the retrieval of the UE context has failed" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def retrieveUeContextFailureExample : MessageSent "RETRIEVE UE CONTEXT FAILURE" where
  ies := [num "New NG-RAN node UE XnAP ID reference" 7, group "Old NG-RAN node To New NG-RAN node Resume Container" [group "PDCP-C PDU with the RRCRelease of TS 38.331" []], num "Cause" 7]
  criticality := [("Message Type", .reject), ("New NG-RAN node UE XnAP ID reference", .ignore), ("Cause", .ignore)]
  facts := [
    { what := "the retrieval of the UE context has failed" },
    { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.11 XN-U ADDRESS INDICATION -/

/-- The table of 9.1.1.11. -/
def xnuAddressIndicationTable : Table := ⟨.reject, [
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Old NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  .list "Xn-U Address Information per PDU Session Resources List" .mandatory (some .reject) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    may_ "Data Forwarding Info from target NG-RAN node" (.elsewhere "38.423 9.2.1.16"),
    may_ "PDU Session Resource Setup Complete Info - SN terminated" (.elsewhere "38.423 9.2.1.30"),
    may_ "Secondary Data Forwarding Info from target NG-RAN node List" (.elsewhere "38.423 9.2.1.31") (some .ignore),
    may_ "DRB IDs taken into use" (.elsewhere "38.423 9.2.1.29") (some .reject),
    may_ "Data Forwarding Info from target E-UTRAN node" (.elsewhere "38.423 9.2.1.35") (some .ignore)],
  may_ "CHO MR-DC Indicator" (.words ["true", "coordination-only"]) (some .reject),
  may_ "CHO MR-DC Early Data Forwarding Indicator" (.words ["stop"]) (some .ignore),
  may_ "CPC Data Forwarding indicator" (.words ["triggered", "early data transmission stop", "coordination-only"]) (some .reject),
  may_ "MBS Data Forwarding Indicator" (.words ["MBS-only"]) (some .ignore),
  may_ "MBS Session Information Response List" (.elsewhere "38.423 9.2.1.38") (some .ignore),
  may_ "PDU Set based Handling Indicator" (.elsewhere "38.423 9.2.3.206") (some .ignore),
  may_ "LTM DC Data Forwarding Indicator" (.words ["triggered"]) (some .reject)]⟩

/-- When these IEs of 9.1.1.11 are there, and that they are not there otherwise. -/
def xnuAddressIndicationConditions : List PresenceCondition := [
    { ie := ["Xn-U Address Information per PDU Session Resources List", "Secondary Data Forwarding Info from target NG-RAN node List"], when := (.fact "the target M-NG-RAN node decides to split a PDU session between the MN and the SN"), whenever := false }]

/-- What the message of 9.1.1.11, and the values of its IEs, say. -/
def xnuAddressIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is data forwarding information, or, from an M-NG-RAN node, data forwarding or Xn-U bearer address information for SN-terminated bearers" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node or the M-NG-RAN node allocated this ID" },
    { ie := ["Old NG-RAN node UE XnAP ID reference"], written := .any, fact := "the old NG-RAN node or the S-NG-RAN node allocated this ID" },
    { ie := ["Xn-U Address Information per PDU Session Resources List", "DRB IDs taken into use"], written := .any, fact := "the target NG-RAN node has taken these DRB IDs into use, as TS 37.340 specifies" },
    { ie := ["CHO MR-DC Indicator"], written := .any, fact := "this message is for a conditional handover, as TS 37.340 specifies" },
    { ie := ["CPC Data Forwarding indicator"], written := .any, fact := "this message is for a conditional PSCell change" },
    { ie := ["MBS Data Forwarding Indicator"], written := .any, fact := "this message is for the forwarding of the data of MBS sessions" },
    { ie := ["LTM DC Data Forwarding Indicator"], written := .any, fact := "this message is for an inter-CU MCG LTM" }]

/-- What the receiver does with these IEs of 9.1.1.11, or does not do. -/
def xnuAddressIndicationDuties : List ReceiverDuty := [
    { ie := ["Xn-U Address Information per PDU Session Resources List"], deed := "uses the IE", when := (.either (.is "CHO MR-DC Indicator" ["coordination-only"]) (.either (.is "CPC Data Forwarding indicator" ["coordination-only"]) (.is "MBS Data Forwarding Indicator" ["MBS-only"]))), yes := false }]

/-- An example of this message, with what its sender knows. -/
def xnuAddressIndicationExample : MessageSent "XN-U ADDRESS INDICATION" where
  ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, list "Xn-U Address Information per PDU Session Resources List" [[num "PDU Session ID" 7, num "Secondary Data Forwarding Info from target NG-RAN node List" 7]]]
  criticality := [("Message Type", .reject), ("New NG-RAN node UE XnAP ID reference", .ignore), ("Old NG-RAN node UE XnAP ID reference", .ignore)]
  facts := [
    { what := "the target M-NG-RAN node decides to split a PDU session between the MN and the SN" },
    { what := "this is data forwarding information, or, from an M-NG-RAN node, data forwarding or Xn-U bearer address information for SN-terminated bearers" },
    { what := "the new NG-RAN node or the M-NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.15 RAN MULTICAST GROUP PAGING -/

/-- The table of 9.1.1.15. -/
def ranMulticastGroupPagingTable : Table := ⟨.reject, [
  must_ "MBS Session ID" (.elsewhere "38.423 9.2.3.146") (some .reject),
  .list "UE Identity Index List" .mandatory (some .reject) "" none 1 4096 [
    .choice "UE Identity Index Value" .mandatory none [
      .group "Length-10" .alternative none [
        must_ "Index Length-10" (.bits 10 10)]],
    may_ "Paging DRX" (.elsewhere "38.423 9.2.3.143")],
  must_ "Multicast RAN Paging Area" (.elsewhere "38.423 9.2.3.38") (some .reject)]⟩

/-- What the message of 9.1.1.15, and the values of its IEs, say. -/
def ranMulticastGroupPagingMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "UEs are to be paged for a multicast session" },
    { ie := ["UE Identity Index List", "Length-10", "Index Length-10"], written := .any, fact := "it is coded as TS 38.304 specifies" },
    { ie := ["UE Identity Index List", "Paging DRX"], written := .any, fact := "this is the UE-specific paging cycle of TS 38.304" }]

/-- An example of this message, with what its sender knows. -/
def ranMulticastGroupPagingExample : MessageSent "RAN MULTICAST GROUP PAGING" where
  ies := [num "MBS Session ID" 7, list "UE Identity Index List" [[group "Length-10" [word "Index Length-10" "1000000000"]]], num "Multicast RAN Paging Area" 7]
  criticality := [("Message Type", .reject), ("MBS Session ID", .reject), ("UE Identity Index List", .reject)]
  facts := [
    { what := "UEs are to be paged for a multicast session" }]

/-! ## 9.1.1.16 RETRIEVE UE CONTEXT CONFIRM -/

/-- The table of 9.1.1.16. -/
def retrieveUeContextConfirmTable : Table := ⟨.reject, [
  must_ "Old NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  may_ "UE Context Kept Indicator" (.elsewhere "38.423 9.2.3.68") (some .ignore),
  may_ "SDT Termination Request" (.words ["radio link problem", "normal", "Large SDT volume from BSR"]) (some .ignore)]⟩

/-- What the message of 9.1.1.16, and the values of its IEs, say. -/
def retrieveUeContextConfirmMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the message tells whether the new NG-RAN node keeps, when the RRC connection resumes, the S-NG-RAN node that the retrieval of the UE context named, or asks to end an SDT session with RACH without relocation of the UE context" },
    { ie := ["Old NG-RAN node UE XnAP ID reference"], written := .any, fact := "the old NG-RAN node allocated this ID" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node allocated this ID" },
    { ie := ["SDT Termination Request"], written := .any, fact := "this is why the sender asks to end the SDT session that is under way" }]

/-- An example of this message, with what its sender knows. -/
def retrieveUeContextConfirmExample : MessageSent "RETRIEVE UE CONTEXT CONFIRM" where
  ies := [num "Old NG-RAN node UE XnAP ID reference" 7, num "New NG-RAN node UE XnAP ID reference" 7]
  criticality := [("Message Type", .reject), ("Old NG-RAN node UE XnAP ID reference", .ignore), ("New NG-RAN node UE XnAP ID reference", .ignore)]
  facts := [
    { what := "the message tells whether the new NG-RAN node keeps, when the RRC connection resumes, the S-NG-RAN node that the retrieval of the UE context named, or asks to end an SDT session with RACH without relocation of the UE context" },
    { what := "the old NG-RAN node allocated this ID", ie := ["Old NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.17 PARTIAL UE CONTEXT TRANSFER -/

/-- The table of 9.1.1.17. -/
def partialUeContextTransferTable : Table := ⟨.reject, [
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Old NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Partial UE Context Information for SDT" (.elsewhere "38.423 9.2.3.164") (some .ignore),
  may_ "Partial UE Context Information for Positioning" (.elsewhere "38.423 9.2.3.173") (some .ignore)]⟩

/-- What the message of 9.1.1.17, and the values of its IEs, say. -/
def partialUeContextTransferMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is a part of the UE context, transferred to the new NG-RAN node" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node allocated this ID" },
    { ie := ["Old NG-RAN node UE XnAP ID reference"], written := .any, fact := "the old NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def partialUeContextTransferExample : MessageSent "PARTIAL UE CONTEXT TRANSFER" where
  ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, num "Partial UE Context Information for SDT" 7]
  criticality := [("Message Type", .reject), ("New NG-RAN node UE XnAP ID reference", .reject), ("Old NG-RAN node UE XnAP ID reference", .ignore)]
  facts := [
    { what := "this is a part of the UE context, transferred to the new NG-RAN node" },
    { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.18 PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE -/

/-- The table of 9.1.1.18. -/
def partialUeContextTransferAcknowledgeTable : Table := ⟨.reject, [
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Old NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  .list "SDT Data Forwarding DRB List" .optional (some .ignore) "" none 1 32 [
    must_ "DRB ID" (.elsewhere "38.423 9.2.3.33"),
    may_ "DL TNL Information" (.elsewhere "38.423 9.2.3.30")],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "SRS Configuration" (.octets none) (some .ignore)]⟩

/-- What these IEs of 9.1.1.18 have in them. -/
def partialUeContextTransferAcknowledgeContents : List Content := [
    { ie := ["SRS Configuration"], held := (.holds ["SRS Configuration"]) }]

/-- What the message of 9.1.1.18, and the values of its IEs, say. -/
def partialUeContextTransferAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender acknowledges the part of the UE context that it was given, and may give data forwarding information for NR SDT" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node allocated this ID" },
    { ie := ["Old NG-RAN node UE XnAP ID reference"], written := .any, fact := "the old NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def partialUeContextTransferAcknowledgeExample : MessageSent "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE" where
  ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, group "SRS Configuration" [group "SRS Configuration" []]]
  criticality := [("Message Type", .reject), ("New NG-RAN node UE XnAP ID reference", .ignore), ("Old NG-RAN node UE XnAP ID reference", .ignore)]
  facts := [
    { what := "the sender acknowledges the part of the UE context that it was given, and may give data forwarding information for NR SDT" },
    { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.19 PARTIAL UE CONTEXT TRANSFER FAILURE -/

/-- The table of 9.1.1.19. -/
def partialUeContextTransferFailureTable : Table := ⟨.reject, [
  must_ "New NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Old NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.1.19, and the values of its IEs, say. -/
def partialUeContextTransferFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the transfer of a part of the UE context has failed" },
    { ie := ["New NG-RAN node UE XnAP ID reference"], written := .any, fact := "the new NG-RAN node allocated this ID" },
    { ie := ["Old NG-RAN node UE XnAP ID reference"], written := .any, fact := "the old NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def partialUeContextTransferFailureExample : MessageSent "PARTIAL UE CONTEXT TRANSFER FAILURE" where
  ies := [num "New NG-RAN node UE XnAP ID reference" 7, num "Old NG-RAN node UE XnAP ID reference" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("New NG-RAN node UE XnAP ID reference", .ignore), ("Old NG-RAN node UE XnAP ID reference", .ignore)]
  facts := [
    { what := "the transfer of a part of the UE context has failed" },
    { what := "the new NG-RAN node allocated this ID", ie := ["New NG-RAN node UE XnAP ID reference"] }]

end FiveG.Xnap
