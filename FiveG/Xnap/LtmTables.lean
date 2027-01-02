import FiveG.Xnap.Events

/-! XnAP, L1/L2 triggered mobility: the tables of 38.423 9.1.5.1 to 9.1.5.8, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. Where the ASN.1 of 9.3 differs from a table, its value is taken, as 9.3.1 says; the comment of the table names the difference, which `problems/problems.json` has. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.5.1 LTM CONFIGURATION UPDATE -/

/-- The table of 9.1.5.1. -/
def ltmConfigurationUpdateTable : Table := ⟨.reject, [
  must_ "NG-RAN node 1 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "NG-RAN node 2 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .group "LTM Updates to Candidate Node Information" .optional (some .ignore) [
    may_ "Reference Configuration" (.octets none),
    may_ "LTM Configuration ID Mapping List" (.elsewhere "38.423 9.2.3.221"),
    may_ "CSI Resource Configuration" (.elsewhere "38.423 9.2.3.223")],
  .list "LTM Updates to Candidate Cell Information List" .optional (some .ignore) "" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.423 9.2.2.7"),
    may_ "Early Sync Information" (.elsewhere "38.423 9.2.3.218"),
    may_ "LTM CFRA Resource Information" (.elsewhere "38.423 9.2.3.232"),
    may_ "UE Based TA Measurement Configuration" (.octets none),
    may_ "AS Security Information" (.elsewhere "38.423 9.2.3.50"),
    may_ "LTM No Security Change ID" (.elsewhere "38.423 9.2.3.231a"),
    .list "Data Forwarding Info for LTM List" .optional none "" none 1 256 [
      must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
      must_ "Data Forwarding Info from target NG-RAN node" (.elsewhere "38.423 9.2.1.16")],
    may_ "Last Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16"),
    may_ "TCI States Configurations List" (.octets none) (some .ignore),
    may_ "Early Sync Resources to Add" (.elsewhere "38.423 9.2.3.217") (some .ignore),
    may_ "Early Sync Resources to Release" (.elsewhere "38.423 9.2.3.250") (some .ignore)],
  may_ "LTM UE Security Information" (.elsewhere "38.423 9.2.3.230") (some .ignore),
  .list "LTM Updates to Source Node Information List" .optional (some .ignore) "" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.423 9.2.2.7"),
    may_ "TCI States Configurations List" (.octets none),
    may_ "CSI-RS Resource Configuration for L1 Measurements" (.elsewhere "38.423 9.2.3.224"),
    may_ "CSI-RS Resource Configuration for Early CSI Acquisition" (.elsewhere "38.423 9.2.3.224"),
    may_ "LTM Candidate Configuration" (.octets none),
    may_ "Complete Candidate Configuration Indicator" (.words ["complete"]),
    may_ "Early Sync Resources to Release" (.elsewhere "38.423 9.2.3.250") (some .ignore)]]⟩

/-- What these IEs of 9.1.5.1 have in them. -/
def ltmConfigurationUpdateContents : List Content := [
    { ie := ["LTM Updates to Candidate Node Information", "Reference Configuration"], held := (.holds ["ltm-ReferenceConfiguration"]) },
    { ie := ["LTM Updates to Candidate Cell Information List", "UE Based TA Measurement Configuration"], held := (.holds ["ltm-UE-MeasuredTA-ID"]) },
    { ie := ["LTM Updates to Candidate Cell Information List", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["LTM Updates to Source Node Information List", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["LTM Updates to Source Node Information List", "LTM Candidate Configuration"], held := (.holds ["ltm-CandidateConfig-r18"]) }]

/-- What the message of 9.1.5.1, and the values of its IEs, say. -/
def ltmConfigurationUpdateMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender updates LTM configuration data" },
    { ie := ["NG-RAN node 1 UE XnAP ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node 2 UE XnAP ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" },
    { ie := ["LTM Updates to Candidate Cell Information List", "Early Sync Information"], written := .any, fact := "this is the consolidated early synchronisation information for the subsequent LTM" },
    { ie := ["LTM Updates to Candidate Cell Information List", "UE Based TA Measurement Configuration"], written := .any, fact := "it is for the LTM candidate cell that the Candidate Cell ID names" },
    { ie := ["LTM Updates to Candidate Cell Information List", "Last Target NG-RAN node UE XnAP ID"], written := .any, fact := "the candidate cell belongs to NG-RAN node2" },
    { ie := ["LTM Updates to Source Node Information List", "LTM Candidate Configuration"], written := .any, fact := "it is for the LTM candidate cell that the Candidate Cell ID names" }]

/-- An example of this message, with what its sender knows. -/
def ltmConfigurationUpdateExample : MessageSent "LTM CONFIGURATION UPDATE" where
  ies := [num "NG-RAN node 1 UE XnAP ID" 7, group "LTM Updates to Candidate Node Information" [group "Reference Configuration" [group "ltm-ReferenceConfiguration" []]], list "LTM Updates to Candidate Cell Information List" [[num "Candidate Cell ID" 7, num "Last Target NG-RAN node UE XnAP ID" 7]]]
  criticality := [("Message Type", .reject), ("NG-RAN node 1 UE XnAP ID", .reject)]
  facts := [
    { what := "the sender updates LTM configuration data" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node 1 UE XnAP ID"] }]

/-! ## 9.1.5.2 LTM CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- The table of 9.1.5.2. -/
def ltmConfigurationUpdateAcknowledgeTable : Table := ⟨.reject, [
  must_ "NG-RAN node 1 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "NG-RAN node 2 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "LTM Updates from Candidate Cell Information List" .optional (some .ignore) "" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.423 9.2.2.7"),
    must_ "LTM Candidate Configuration" (.octets none),
    may_ "Complete Candidate Configuration Indicator" (.words ["complete"]),
    may_ "CSI Report Configuration for Early CSI Acquisition" (.octets none),
    may_ "Early Sync Information" (.elsewhere "38.423 9.2.3.218") (some .ignore)],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What these IEs of 9.1.5.2 have in them. -/
def ltmConfigurationUpdateAcknowledgeContents : List Content := [
    { ie := ["LTM Updates from Candidate Cell Information List", "LTM Candidate Configuration"], held := (.holds ["ltm-CandidateConfig"]) },
    { ie := ["LTM Updates from Candidate Cell Information List", "CSI Report Configuration for Early CSI Acquisition"], held := (.holds ["ltm-CSIReportConfig"]) }]

/-- What the message of 9.1.5.2, and the values of its IEs, say. -/
def ltmConfigurationUpdateAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender acknowledges the update of the information of an LTM configuration" },
    { ie := ["NG-RAN node 1 UE XnAP ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node 2 UE XnAP ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def ltmConfigurationUpdateAcknowledgeExample : MessageSent "LTM CONFIGURATION UPDATE ACKNOWLEDGE" where
  ies := [num "NG-RAN node 1 UE XnAP ID" 7, num "NG-RAN node 2 UE XnAP ID" 7, list "LTM Updates from Candidate Cell Information List" [[num "Candidate Cell ID" 7, group "LTM Candidate Configuration" [group "ltm-CandidateConfig" []]]]]
  criticality := [("Message Type", .reject), ("NG-RAN node 1 UE XnAP ID", .reject), ("NG-RAN node 2 UE XnAP ID", .reject)]
  facts := [
    { what := "the sender acknowledges the update of the information of an LTM configuration" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node 1 UE XnAP ID"] }]

/-! ## 9.1.5.3 LTM CONFIGURATION UPDATE FAILURE -/

/-- The table of 9.1.5.3. -/
def ltmConfigurationUpdateFailureTable : Table := ⟨.reject, [
  must_ "NG-RAN node 1 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "NG-RAN node 2 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.5.3, and the values of its IEs, say. -/
def ltmConfigurationUpdateFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the LTM Configuration Update has failed" },
    { ie := ["NG-RAN node 1 UE XnAP ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node 2 UE XnAP ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def ltmConfigurationUpdateFailureExample : MessageSent "LTM CONFIGURATION UPDATE FAILURE" where
  ies := [num "NG-RAN node 1 UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("NG-RAN node 1 UE XnAP ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the LTM Configuration Update has failed" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node 1 UE XnAP ID"] }]

/-! ## 9.1.5.4 TA INFORMATION TRANSFER -/

/-- The table of 9.1.5.4. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the criticality of the procedure is ignore (38.423/3). -/
def taInformationTransferTable : Table := ⟨.ignore, [
  .list "TA Information List" .mandatory (some .reject) "" none 1 8 [
    must_ "Early RACH Resources Requester ID" (.elsewhere "38.423 9.2.3.220"),
    must_ "Candidate Cell ID" (.elsewhere "38.423 9.2.2.7"),
    must_ "TA Value" (.integer [(0, 4095)]),
    must_ "Preamble Index" (.integer [(0, 63)]),
    must_ "RA-RNTI" (.integer [(0, 65535)]),
    may_ "Tag ID Pointer" (.octets none),
    may_ "Serving gNB ID" (.elsewhere "38.423 9.2.2.1") (some .ignore)]]⟩

/-- What these IEs of 9.1.5.4 have in them. -/
def taInformationTransferContents : List Content := [
    { ie := ["TA Information List", "Tag ID Pointer"], held := (.holds ["tag-Id-ptr"]) }]

/-- What the message of 9.1.5.4, and the values of its IEs, say. -/
def taInformationTransferMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are a TA value and the information that goes with it" },
    { ie := ["TA Information List", "Early RACH Resources Requester ID"], written := .any, fact := "this is the entity that asks for early RACH resources" },
    { ie := ["TA Information List", "TA Value"], written := .any, fact := "this is the TA value that TS 38.213 defines" },
    { ie := ["TA Information List", "RA-RNTI"], written := .any, fact := "this is the RA-RNTI of TS 38.321" },
    { ie := ["TA Information List", "Serving gNB ID"], written := .any, fact := "this is an inter-SN SCG LTM, and the IE names the serving SN" }]

/-- An example of this message, with what its sender knows. -/
def taInformationTransferExample : MessageSent "TA INFORMATION TRANSFER" where
  ies := [list "TA Information List" [[num "Early RACH Resources Requester ID" 7, num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]]
  criticality := [("Message Type", .ignore), ("TA Information List", .reject)]
  facts := [
    { what := "these are a TA value and the information that goes with it" }]

/-! ## 9.1.5.5 CELL SWITCH NOTIFICATION -/

/-- The table of 9.1.5.5. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the items of the Cell Switch TA Information List have no criticality (38.423/5). -/
def cellSwitchNotificationTable : Table := ⟨.ignore, [
  must_ "Source NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target Cell Global ID" (.elsewhere "38.423 9.2.3.25") (some .reject),
  .group "LTM Cell Switch Information" .optional (some .ignore) [
    must_ "Joint or DL TCI State ID" (.octets none),
    may_ "UL TCI State ID" (.octets none)],
  .list "LTM UE Association Information List" .optional (some .ignore) "" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.423 9.2.2.7"),
    must_ "Last Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16")],
  .list "Cell Switch TA Information List" .optional (some .ignore) "" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.423 9.2.2.7"),
    must_ "TA Value" (.integer [(0, 4095)]),
    may_ "Tag ID Pointer" (.octets none)]]⟩

/-- When these IEs of 9.1.5.5 are there, and that they are not there otherwise. -/
def cellSwitchNotificationConditions : List PresenceCondition := [
    { ie := ["Target Cell Global ID", "E-UTRA"], when := (.not .always), whenever := false }]

/-- What these IEs of 9.1.5.5 have in them. -/
def cellSwitchNotificationContents : List Content := [
    { ie := ["LTM Cell Switch Information", "Joint or DL TCI State ID"], held := (.holds ["TCI-StateId"]) },
    { ie := ["LTM Cell Switch Information", "UL TCI State ID"], held := (.holds ["TCI-UL-StateId"]) },
    { ie := ["Cell Switch TA Information List", "Tag ID Pointer"], held := (.holds ["tag-Id-ptr"]) }]

/-- What the message of 9.1.5.5, and the values of its IEs, say. -/
def cellSwitchNotificationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the cell switch command to the UE is initiated" },
    { ie := ["Source NG-RAN node UE XnAP ID reference"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Target NG-RAN node UE XnAP ID reference"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["Cell Switch TA Information List", "TA Value"], written := .any, fact := "this is the TA value that TS 38.213 defines" }]

/-- An example of this message, with what its sender knows. -/
def cellSwitchNotificationExample : MessageSent "CELL SWITCH NOTIFICATION" where
  ies := [num "Source NG-RAN node UE XnAP ID reference" 7, num "Target NG-RAN node UE XnAP ID reference" 7, num "Target Cell Global ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]
  criticality := [("Message Type", .ignore), ("Source NG-RAN node UE XnAP ID reference", .reject), ("Target NG-RAN node UE XnAP ID reference", .reject)]
  facts := [
    { what := "the cell switch command to the UE is initiated" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.5.6 LTM CANCEL -/

/-- The table of 9.1.5.6. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the criticality of the procedure is ignore (38.423/3). -/
def ltmCancelTable : Table := ⟨.ignore, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "LTM Candidate Cells To Be Cancelled List" (.elsewhere "38.423 9.2.3.247") (some .ignore)]⟩

/-- What the message of 9.1.5.6, and the values of its IEs, say. -/
def ltmCancelMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender cancels an LTM handover that is prepared already" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def ltmCancelExample : MessageSent "LTM CANCEL" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7]
  criticality := [("Message Type", .ignore), ("Source NG-RAN node UE XnAP ID", .reject), ("Target NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender cancels an LTM handover that is prepared already" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.5.7 CSI-RS COORDINATION REQUEST -/

/-- The table of 9.1.5.7. -/
def csiRsCoordinationRequestTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "NG-RAN node2 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "CSI-RS Coordination Request List" .mandatory (some .reject) "" none 1 112 [
    must_ "Transmission Request" (.words ["activate", "deactivate"]),
    must_ "CSI Resource Configuration ID" (.integer [(0, 111)]),
    .list "TCI State Information List" .optional none "" none 1 512 [
      must_ "Joint or DL TCI State ID" (.octets none)]]]⟩

/-- What these IEs of 9.1.5.7 have in them.
Differs: FiveG.F1ap.cuDuCsiRsCoordinationRequestContents, of another clause: a correction of one leaves the other -/
def csiRsCoordinationRequestContents : List Content := [
    { ie := ["CSI-RS Coordination Request List", "TCI State Information List", "Joint or DL TCI State ID"], held := (.holds ["TCI-StateId"]) }]

/-- What the message of 9.1.5.7, and the values of its IEs, say. -/
def csiRsCoordinationRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2 are to be coordinated" },
    { ie := ["NG-RAN node1 UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["NG-RAN node2 UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["CSI-RS Coordination Request List", "CSI Resource Configuration ID"], written := .any, fact := "it corresponds to the LTM-CSI-ResourceConfigId of TS 38.331" },
    { ie := ["CSI-RS Coordination Request List", "TCI State Information List"], written := .any, fact := "the semi-persistent CSI-RS resource is transmitted in these TCI states, each matched with a CSI-RS resource as TS 38.321 defines" }]

/-- An example of this message, with what its sender knows. -/
def csiRsCoordinationRequestExample : MessageSent "CSI-RS COORDINATION REQUEST" where
  ies := [num "NG-RAN node1 UE XnAP ID" 7, num "NG-RAN node2 UE XnAP ID" 7, list "CSI-RS Coordination Request List" [[word "Transmission Request" "activate", num "CSI Resource Configuration ID" 1, list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]]]]
  criticality := [("Message Type", .reject), ("NG-RAN node1 UE XnAP ID", .reject), ("NG-RAN node2 UE XnAP ID", .reject)]
  facts := [
    { what := "the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2 are to be coordinated" },
    { what := "the source NG-RAN node allocated this ID", ie := ["NG-RAN node1 UE XnAP ID"] }]

/-! ## 9.1.5.8 CSI-RS COORDINATION RESPONSE -/

/-- The table of 9.1.5.8. -/
def csiRsCoordinationResponseTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "NG-RAN node2 UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "CSI-RS Coordination Result List" .mandatory (some .reject) "" none 1 112 [
    must_ "Transmission Status" (.words ["activated", "deactivated"]),
    must_ "CSI Resource Configuration ID" (.integer [(0, 111)])]]⟩

/-- What the message of 9.1.5.8, and the values of its IEs, say. -/
def csiRsCoordinationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this coordinates the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2" },
    { ie := ["NG-RAN node1 UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["NG-RAN node2 UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["CSI-RS Coordination Result List", "CSI Resource Configuration ID"], written := .any, fact := "it corresponds to the CSI-ResourceConfigId of TS 38.331" }]

/-- An example of this message, with what its sender knows. -/
def csiRsCoordinationResponseExample : MessageSent "CSI-RS COORDINATION RESPONSE" where
  ies := [num "NG-RAN node1 UE XnAP ID" 7, num "NG-RAN node2 UE XnAP ID" 7, list "CSI-RS Coordination Result List" [[word "Transmission Status" "activated", num "CSI Resource Configuration ID" 1]]]
  criticality := [("Message Type", .reject), ("NG-RAN node1 UE XnAP ID", .reject), ("NG-RAN node2 UE XnAP ID", .reject)]
  facts := [
    { what := "this coordinates the activation and the deactivation of CSI-RS transmission for a UE at NG-RAN node2" },
    { what := "the source NG-RAN node allocated this ID", ie := ["NG-RAN node1 UE XnAP ID"] }]

end FiveG.Xnap
