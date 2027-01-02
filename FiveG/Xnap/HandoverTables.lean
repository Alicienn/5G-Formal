import FiveG.Xnap.Events

/-! XnAP, handover of a UE: the tables of 38.423 9.1.1.1, 9.1.1.2, 9.1.1.3, 9.1.1.4, 9.1.1.5, 9.1.1.6, 9.1.1.12, 9.1.1.13 and 9.1.1.14, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. Where the ASN.1 of 9.3 differs from a table, its value is taken, as 9.3.1 says; the comment of the table names the difference, which `problems/problems.json` has. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.1.1 HANDOVER REQUEST -/

/-- The table of 9.1.1.1. -/
def handoverRequestTable : Table := ⟨.reject, [
  must_ "Source NG-RAN node UE XnAP ID reference" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .reject),
  must_ "Target Cell Global ID" (.elsewhere "38.423 9.2.3.25") (some .reject),
  must_ "GUAMI" (.elsewhere "38.423 9.2.3.24") (some .reject),
  .group "UE Context Information" .mandatory (some .reject) [
    must_ "NG-C UE associated Signalling reference" (.elsewhere "38.423 9.2.3.26"),
    must_ "Signalling TNL association address at source NG-C side" (.elsewhere "38.423 9.2.3.31"),
    must_ "UE Security Capabilities" (.elsewhere "38.423 9.2.3.49"),
    must_ "AS Security Information" (.elsewhere "38.423 9.2.3.50"),
    may_ "Index to RAT/Frequency Selection Priority" (.elsewhere "38.423 9.2.3.23"),
    must_ "UE Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.17"),
    must_ "PDU Session Resources To Be Setup List" (.elsewhere "38.423 9.2.1.1"),
    must_ "RRC Context" (.octets none),
    may_ "Location Reporting Information" (.elsewhere "38.423 9.2.3.47"),
    may_ "Mobility Restriction List" (.elsewhere "38.423 9.2.3.53"),
    may_ "5GC Mobility Restriction List Container" (.elsewhere "38.423 9.2.3.100") (some .ignore),
    may_ "NR UE Sidelink Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.107") (some .ignore),
    may_ "LTE UE Sidelink Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.108") (some .ignore),
    may_ "Management Based MDT PLMN List" (.elsewhere "38.423 9.2.3.133") (some .ignore),
    may_ "UE Radio Capability ID" (.elsewhere "38.423 9.2.3.138") (some .reject),
    may_ "MBS Session Information List" (.elsewhere "38.423 9.2.1.36") (some .ignore),
    may_ "5G ProSe UE PC5 Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.107") (some .ignore),
    may_ "UE Slice Maximum Bit Rate List" (.elsewhere "38.423 9.2.3.167") (some .ignore),
    may_ "NR A2X UE PC5 Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.107") (some .ignore),
    may_ "LTE A2X UE PC5 Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.108") (some .ignore)],
  may_ "Trace Activation" (.elsewhere "38.423 9.2.3.55") (some .ignore),
  may_ "Masked IMEISV" (.elsewhere "38.423 9.2.3.32") (some .ignore),
  must_ "UE History Information" (.elsewhere "38.423 9.2.3.64") (some .ignore),
  .group "UE Context Reference at the S-NG-RAN node" .optional (some .ignore) [
    must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16")],
  .group "Conditional Handover Information Request" .optional (some .reject) [
    must_ "CHO Trigger" (.words ["CHO-initiation", "CHO-replace"]),
    if_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16"),
    may_ "Estimated Arrival Probability" (.integer [(1, 100)]),
    .group "Conditional Handover Time Based Information" .optional (some .reject) [
      must_ "Handover Window Start" (.integer [(0, 549755813887)]),
      must_ "Handover Window Duration" (.integer [(1, 6000)])],
    may_ "Maximum Number of Conditional Reconfigurations to Prepare" (.integer [(1, 8)]) (some .reject)],
  may_ "NR V2X Services Authorized" (.elsewhere "38.423 9.2.3.105") (some .ignore),
  may_ "LTE V2X Services Authorized" (.elsewhere "38.423 9.2.3.106") (some .ignore),
  may_ "PC5 QoS Parameters" (.elsewhere "38.423 9.2.3.109") (some .ignore),
  may_ "Mobility Information" (.bits 32 32) (some .ignore),
  may_ "UE History Information from the UE" (.elsewhere "38.423 9.2.3.110") (some .ignore),
  may_ "IAB Node Indication" (.words ["true"]) (some .reject),
  may_ "No PDU Session Indication" (.words ["true"]) (some .ignore),
  may_ "Time Synchronisation Assistance Information" (.elsewhere "38.423 9.2.3.153") (some .ignore),
  may_ "QMC Configuration Information" (.elsewhere "38.423 9.2.3.156") (some .ignore),
  may_ "5G ProSe Authorized" (.elsewhere "38.423 9.2.3.159") (some .ignore),
  may_ "5G ProSe PC5 QoS Parameters" (.elsewhere "38.423 9.2.3.160") (some .ignore),
  may_ "IAB Authorization Status" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "DL LBT Failure Information Request" (.words ["inquiry"]) (some .ignore),
  may_ "Aerial UE Subscription Information" (.elsewhere "38.423 9.2.3.175") (some .ignore),
  may_ "NR A2X Services Authorized" (.elsewhere "38.423 9.2.3.176") (some .ignore),
  may_ "LTE A2X Services Authorized" (.elsewhere "38.423 9.2.3.177") (some .ignore),
  may_ "A2X PC5 QoS Parameters" (.elsewhere "38.423 9.2.3.178") (some .ignore),
  may_ "Cell Based UE Trajectory Prediction" (.elsewhere "38.423 9.2.3.180") (some .ignore),
  may_ "Data Collection ID" (.elsewhere "38.423 9.2.3.184") (some .ignore),
  may_ "Candidate Relay UE Info List" (.elsewhere "38.423 9.2.3.188") (some .reject),
  may_ "Source SN to Target SN QMC Information" (.elsewhere "38.423 9.2.3.156") (some .ignore),
  may_ "Mobile IAB Authorization Status" (.elsewhere "38.423 9.2.2.105") (some .reject),
  may_ "Ranging and Sidelink Positioning Services Information" (.elsewhere "38.423 9.2.3.208") (some .ignore),
  .group "LTM Handover Information Request" .optional (some .reject) [
    must_ "LTM Indicator" (.words ["true"]),
    may_ "Proposed LTM No Security Change ID List" (.elsewhere "38.423 9.2.3.231"),
    may_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16"),
    may_ "Reference Configuration" (.octets none),
    may_ "LTM Configuration ID Mapping List" (.elsewhere "38.423 9.2.3.221"),
    may_ "CSI Resource Configuration" (.elsewhere "38.423 9.2.3.223"),
    may_ "Request for CSI-RS Resource Configuration for L1 Measurements" (.words ["true"]),
    may_ "Proposed LTM L2 Reset Configuration List" (.elsewhere "38.423 9.2.3.248"),
    may_ "Proposed LTM UE Based TA Measurement ID List" (.elsewhere "38.423 9.2.3.249") (some .ignore)],
  may_ "Early Sync Information Request" (.elsewhere "38.423 9.2.3.217") (some .ignore),
  may_ "Continuous MDT" (.elsewhere "38.423 9.2.3.97") (some .ignore),
  may_ "L3 HO LTM Information" (.elsewhere "38.423 9.2.3.251") (some .ignore)]⟩

/-- When these IEs of 9.1.1.1 are there, and that they are not there otherwise. -/
def handoverRequestConditions : List PresenceCondition := [
    { ie := ["Conditional Handover Information Request", "Target NG-RAN node UE XnAP ID"], when := (.is "CHO Trigger" ["CHO-replace"]) }]

/-- What these IEs of 9.1.1.1 have in them. -/
def handoverRequestContents : List Content := [
    { ie := ["UE Context Information", "RRC Context"], held := (.holds ["HandoverPreparationInformation of TS 36.331", "HandoverPreparationInformation-NB of TS 36.331"]), when := (.fact "the target NG-RAN node is an ng-eNB") },
    { ie := ["UE Context Information", "RRC Context"], held := (.holds ["HandoverPreparationInformation of TS 38.331"]), when := (.fact "the target NG-RAN node is a gNB") },
    { ie := ["LTM Handover Information Request", "Reference Configuration"], held := (.holds ["ltm-ReferenceConfiguration"]) }]

/-- What the message of 9.1.1.1, and the values of its IEs, say. -/
def handoverRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for resources to be prepared for a handover" },
    { ie := ["Source NG-RAN node UE XnAP ID reference"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Target Cell Global ID"], written := .any, fact := "this is the E-UTRA CGI or the NR CGI of the target cell" },
    { ie := ["UE Context Information", "NG-C UE associated Signalling reference"], written := .any, fact := "the AMF of the source NG-C connection allocated this ID" },
    { ie := ["UE Context Information", "Signalling TNL association address at source NG-C side"], written := .any, fact := "this is the AMF's IP address of the SCTP association in use at the source NG-C instance, or, without a UE TNLA binding, the one that the sender would have chosen to make a binding" },
    { ie := ["UE Context Information", "PDU Session Resources To Be Setup List"], written := .any, fact := "it has the UL tunnel of each PDU session resource, as on NG-C, and how the source maps the QoS flows to DRBs" },
    { ie := ["UE Context Information", "Location Reporting Information"], written := .any, fact := "these are the parameters that location reporting needs" },
    { ie := ["Conditional Handover Information Request", "Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["Conditional Handover Information Request", "Conditional Handover Time Based Information", "Handover Window Start"], written := .any, fact := "it corresponds to the t1-Threshold of the ReportConfigNR of TS 38.331" },
    { ie := ["Conditional Handover Information Request", "Conditional Handover Time Based Information", "Handover Window Duration"], written := .any, fact := "it corresponds to the duration of the condEventT1 of the ReportConfigNR of TS 38.331" },
    { ie := ["Conditional Handover Information Request", "Maximum Number of Conditional Reconfigurations to Prepare"], written := .any, fact := "the target may prepare for a CHO with candidate PSCells, and may prepare at most this number of conditional reconfigurations" },
    { ie := ["Mobility Information"], written := .any, fact := "it is about this handover, and is there so that the conditions of a wrong handover can be analysed later" },
    { ie := ["IAB Authorization Status"], written := (.word "authorized"), fact := "the IAB-node is authorised" },
    { ie := ["IAB Authorization Status"], written := (.word "not authorized"), fact := "the IAB-node is authorised", so := false },
    { ie := ["DL LBT Failure Information Request"], written := .any, fact := "the sender asks for information on the DL LBT failures at the target gNB that make the mobility fail" },
    { ie := ["Cell Based UE Trajectory Prediction"], written := .any, fact := "it is about the cells that the UE is predicted to connect to" },
    { ie := ["Source SN to Target SN QMC Information"], written := .any, fact := "this QMC configuration information concerns the S-NG-RAN node and is to be forwarded to the target S-NG-RAN node" },
    { ie := ["LTM Handover Information Request", "Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["LTM Handover Information Request", "Proposed LTM L2 Reset Configuration List"], written := .any, fact := "these are the LTM L2 Reset IDs to assign while candidate cells are prepared" },
    { ie := ["LTM Handover Information Request", "Proposed LTM UE Based TA Measurement ID List"], written := .any, fact := "these are the LTM UE Based TA Measurement IDs to assign while candidate cells are prepared" },
    { ie := ["Continuous MDT"], written := .any, fact := "this is a continuous management-based MDT" },
    { ie := ["L3 HO LTM Information"], written := .any, fact := "it is the LTM information for the preparation of an L3 handover" }]

/-- What the receiver does with these IEs of 9.1.1.1, or does not do. -/
def handoverRequestDuties : List ReceiverDuty := [
    { ie := ["UE Context Information", "NR UE Sidelink Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for NR V2X services", yes := false },
    { ie := ["UE Context Information", "LTE UE Sidelink Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for LTE V2X services", yes := false },
    { ie := ["UE Context Information", "5G ProSe UE PC5 Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for 5G ProSe services", yes := false },
    { ie := ["UE Context Information", "NR A2X UE PC5 Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for NR A2X services", yes := false },
    { ie := ["UE Context Information", "LTE A2X UE PC5 Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for LTE A2X services", yes := false },
    { ie := ["Conditional Handover Information Request", "Conditional Handover Time Based Information"], deed := "applies the IE though the access is not an NTN", yes := false },
    { ie := ["PC5 QoS Parameters"], deed := "applies the IE though the UE is not authorised for NR V2X services", yes := false },
    { ie := ["No PDU Session Indication"], deed := "applies the IE though the UE is not an IAB-MT", yes := false },
    { ie := ["5G ProSe PC5 QoS Parameters"], deed := "applies the IE though the UE is not authorised for 5G ProSe services", yes := false },
    { ie := ["A2X PC5 QoS Parameters"], deed := "applies the IE though the UE is not authorised for NR A2X services", yes := false },
    { ie := ["Ranging and Sidelink Positioning Services Information"], deed := "applies the IE though the UE is authorised neither for NR V2X services nor for 5G ProSe services", yes := false }]

/-- An example of this message, with what its sender knows. -/
def handoverRequestExample : MessageSent "HANDOVER REQUEST" where
  ies := [num "Source NG-RAN node UE XnAP ID reference" 7, num "Cause" 7, num "Target Cell Global ID" 7, num "GUAMI" 7, group "UE Context Information" [num "NG-C UE associated Signalling reference" 7, num "Signalling TNL association address at source NG-C side" 7, num "UE Security Capabilities" 7, num "AS Security Information" 7, num "UE Aggregate Maximum Bit Rate" 7, num "PDU Session Resources To Be Setup List" 7, group "RRC Context" [group "HandoverPreparationInformation of TS 36.331" []]], num "UE History Information" 7, group "Conditional Handover Information Request" [word "CHO Trigger" "CHO-replace", num "Target NG-RAN node UE XnAP ID" 7]]
  criticality := [("Message Type", .reject), ("Source NG-RAN node UE XnAP ID reference", .reject), ("Cause", .reject)]
  facts := [
    { what := "the target NG-RAN node is an ng-eNB" },
    { what := "the sender asks for resources to be prepared for a handover" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID reference"] }]

/-! ## 9.1.1.2 HANDOVER REQUEST ACKNOWLEDGE -/

/-- The table of 9.1.1.2. -/
def handoverRequestAcknowledgeTable : Table := ⟨.reject, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "PDU Session Resources Admitted List" (.elsewhere "38.423 9.2.1.2") (some .ignore),
  may_ "PDU Session Resources Not Admitted List" (.elsewhere "38.423 9.2.1.3") (some .ignore),
  must_ "Target NG-RAN node To Source NG-RAN node Transparent Container" (.octets none) (some .ignore),
  may_ "UE Context Kept Indicator" (.elsewhere "38.423 9.2.3.68") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "DRBs transferred to MN" (.elsewhere "38.423 9.2.1.29") (some .ignore),
  may_ "DAPS Response Information" (.elsewhere "38.423 9.2.1.34") (some .reject),
  .group "Conditional Handover Information Acknowledge" .optional (some .reject) [
    must_ "Requested Target Cell ID" (.elsewhere "38.423 9.2.3.25"),
    may_ "Maximum Number of CHO Preparations" (.elsewhere "38.423 9.2.3.101"),
    may_ "CHO-CPAC Information" (.elsewhere "38.423 9.2.3.202") (some .reject)],
  may_ "MBS Session Information Response List" (.elsewhere "38.423 9.2.1.38") (some .ignore),
  may_ "RRC Config Indication" (.elsewhere "38.423 9.2.3.72") (some .ignore),
  may_ "PDU Set based Handling Indicator" (.elsewhere "38.423 9.2.3.206") (some .ignore),
  .group "LTM Handover Information Request Acknowledge" .optional (some .ignore) [
    must_ "SSB Information" (.elsewhere "38.423 9.2.3.228"),
    must_ "TCI States Configurations List" (.octets none),
    must_ "LTM Candidate Configuration" (.octets none),
    must_ "LTM No Security Change ID" (.elsewhere "38.423 9.2.3.231a"),
    may_ "Complete Candidate Configuration Indicator" (.words ["complete"]),
    may_ "CSI-RS Resource Configuration for L1 Measurements" (.elsewhere "38.423 9.2.3.224"),
    may_ "CSI-RS Resource Configuration for Early CSI Acquisition" (.elsewhere "38.423 9.2.3.224"),
    may_ "LTM CFRA Resource Information" (.elsewhere "38.423 9.2.3.232"),
    may_ "LTM L2 Reset Configuration" (.integer [(1, 9)]),
    may_ "UE Based TA Measurement Configuration" (.octets none) (some .ignore),
    may_ "Requested Target Cell ID" (.elsewhere "38.423 9.2.3.25") (some .ignore)],
  may_ "Early Sync Information Response" (.elsewhere "38.423 9.2.3.218") (some .ignore),
  may_ "LTM Kept Candidate Cell List" (.elsewhere "38.423 9.2.3.252") (some .ignore)]⟩

/-- What these IEs of 9.1.1.2 have in them. -/
def handoverRequestAcknowledgeContents : List Content := [
    { ie := ["Target NG-RAN node To Source NG-RAN node Transparent Container"], held := (.holds ["HandoverCommand of TS 36.331"]), when := (.fact "the target NG-RAN node is an ng-eNB") },
    { ie := ["Target NG-RAN node To Source NG-RAN node Transparent Container"], held := (.holds ["HandoverCommand of TS 38.331"]), when := (.fact "the target NG-RAN node is a gNB") },
    { ie := ["LTM Handover Information Request Acknowledge", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["LTM Handover Information Request Acknowledge", "LTM Candidate Configuration"], held := (.holds ["ltm-CandidateConfig"]) },
    { ie := ["LTM Handover Information Request Acknowledge", "UE Based TA Measurement Configuration"], held := (.holds ["ltm-UE-MeasuredTA-ID"]) }]

/-- What the message of 9.1.1.2, and the values of its IEs, say. -/
def handoverRequestAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender has prepared these resources for the handover" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["DRBs transferred to MN"], written := .any, fact := "the UE is in DC, and the SN Status of these DRBs is needed from the S-NG-RAN node" },
    { ie := ["Conditional Handover Information Acknowledge", "Requested Target Cell ID"], written := .any, fact := "this is the target cell that the corresponding HANDOVER REQUEST named" },
    { ie := ["LTM Handover Information Request Acknowledge", "LTM L2 Reset Configuration"], written := .any, fact := "it corresponds to the ltm-NoResetID of TS 38.331 for the LTM candidate cell that the corresponding HANDOVER REQUEST named as the target cell" },
    { ie := ["LTM Handover Information Request Acknowledge", "UE Based TA Measurement Configuration"], written := .any, fact := "it is for the LTM candidate cell that the corresponding HANDOVER REQUEST named as the target cell" },
    { ie := ["LTM Handover Information Request Acknowledge", "Requested Target Cell ID"], written := .any, fact := "this is the target cell that the corresponding HANDOVER REQUEST named" },
    { ie := ["LTM Kept Candidate Cell List"], written := .any, fact := "these are LTM candidate cells configured for the UE before, which the target decides to keep" }]

/-- What the receiver does with these IEs of 9.1.1.2, or does not do. -/
def handoverRequestAcknowledgeDuties : List ReceiverDuty := [
    { ie := ["PDU Session Resources Admitted List"], deed := "uses the IE", when := (.inside "Conditional Handover Information Acknowledge" (.inside "CHO-CPAC Information" (.is "CHO-CPAC Configuration Indicator" ["cho-only-not-prepared"]))), yes := false },
    { ie := ["Target NG-RAN node To Source NG-RAN node Transparent Container"], deed := "uses the IE", when := (.either (.inside "Conditional Handover Information Acknowledge" (.inside "CHO-CPAC Information" (.is "CHO-CPAC Configuration Indicator" ["cho-only-not-prepared"]))) (.has "LTM Handover Information Request Acknowledge")), yes := false }]

/-- An example of this message, with what its sender knows. -/
def handoverRequestAcknowledgeExample : MessageSent "HANDOVER REQUEST ACKNOWLEDGE" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "PDU Session Resources Admitted List" 7, group "Target NG-RAN node To Source NG-RAN node Transparent Container" [group "HandoverCommand of TS 36.331" []]]
  criticality := [("Message Type", .reject), ("Source NG-RAN node UE XnAP ID", .ignore), ("Target NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the target NG-RAN node is an ng-eNB" },
    { what := "the sender has prepared these resources for the handover" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.1.3 HANDOVER PREPARATION FAILURE -/

/-- The table of 9.1.1.3. -/
def handoverPreparationFailureTable : Table := ⟨.reject, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Requested Target Cell ID" (.elsewhere "38.423 9.2.3.25") (some .reject)]⟩

/-- What the message of 9.1.1.3, and the values of its IEs, say. -/
def handoverPreparationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the preparation of the handover has failed" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Requested Target Cell ID"], written := .any, fact := "this is the target cell that the corresponding HANDOVER REQUEST named" }]

/-- An example of this message, with what its sender knows. -/
def handoverPreparationFailureExample : MessageSent "HANDOVER PREPARATION FAILURE" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Source NG-RAN node UE XnAP ID", .ignore), ("Cause", .ignore)]
  facts := [
    { what := "the preparation of the handover has failed" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.1.4 SN STATUS TRANSFER -/

/-- The table of 9.1.1.4. -/
def snStatusTransferTable : Table := ⟨.ignore, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "DRBs Subject To Status Transfer List" (.elsewhere "38.423 9.2.1.14") (some .ignore),
  may_ "CHO Configuration" (.elsewhere "38.423 9.2.2.76") (some .ignore),
  may_ "Mobility Information" (.bits 32 32) (some .ignore)]⟩

/-- What the message of 9.1.1.4, and the values of its IEs, say. -/
def snStatusTransferMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the status of the PDCP SN and of the HFN in UL and DL, and information for MRO, of a handover or of dual connectivity" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID for a handover, or for dual connectivity the node from which the DRB context is transferred" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID for a handover, or for dual connectivity the node to which the DRB context is transferred" }]

/-- An example of this message, with what its sender knows. -/
def snStatusTransferExample : MessageSent "SN STATUS TRANSFER" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "DRBs Subject To Status Transfer List" 7]
  criticality := [("Message Type", .ignore), ("Source NG-RAN node UE XnAP ID", .reject), ("Target NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "this is the status of the PDCP SN and of the HFN in UL and DL, and information for MRO, of a handover or of dual connectivity" },
    { what := "the source NG-RAN node allocated this ID for a handover, or for dual connectivity the node from which the DRB context is transferred", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.1.5 UE CONTEXT RELEASE -/

/-- The table of 9.1.1.5. -/
def ueContextReleaseTable : Table := ⟨.reject, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject)]⟩

/-- What the message of 9.1.1.5, and the values of its IEs, say. -/
def ueContextReleaseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the resources can be released" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID for a handover, or the S-NG-RAN node for dual connectivity" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID for a handover, or the M-NG-RAN node for dual connectivity" }]

/-- An example of this message, with what its sender knows. -/
def ueContextReleaseExample : MessageSent "UE CONTEXT RELEASE" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("Source NG-RAN node UE XnAP ID", .reject), ("Target NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the resources can be released" },
    { what := "the source NG-RAN node allocated this ID for a handover, or the S-NG-RAN node for dual connectivity", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.1.6 HANDOVER CANCEL -/

/-- The table of 9.1.1.6. The list has at least one item when it is there, as in the ASN.1: a range from 0 is its absence. -/
def handoverCancelTable : Table := ⟨.ignore, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  .list "Candidate Cells To Be Cancelled List" .optional (some .reject) "" none 1 8 [
    must_ "Target Cell ID" (.elsewhere "38.423 9.2.3.25")],
  may_ "LTM Candidate Cells To Be Cancelled List" (.elsewhere "38.423 9.2.3.247") (some .ignore)]⟩

/-- What the message of 9.1.1.6, and the values of its IEs, say. -/
def handoverCancelMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender cancels a handover that is under way" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["Candidate Cells To Be Cancelled List"], written := .any, fact := "these are cells prepared for a conditional handover" }]

/-- An example of this message, with what its sender knows. -/
def handoverCancelExample : MessageSent "HANDOVER CANCEL" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .ignore), ("Source NG-RAN node UE XnAP ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the sender cancels a handover that is under way" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.1.12 HANDOVER SUCCESS -/

/-- The table of 9.1.1.12. -/
def handoverSuccessTable : Table := ⟨.ignore, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Requested Target Cell ID" (.elsewhere "38.423 9.2.3.25") (some .reject),
  may_ "Accessed PSCell ID" (.elsewhere "38.423 9.2.2.7") (some .ignore)]⟩

/-- What the message of 9.1.1.12, and the values of its IEs, say. -/
def handoverSuccessMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the UE has accessed the target NG-RAN node with success" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["Requested Target Cell ID"], written := .any, fact := "without LTM, this is the target cell that the corresponding Handover Preparation procedure named" },
    { ie := ["Requested Target Cell ID"], written := .any, fact := "for LTM, this is the target cell that the Cell Switch Notification procedure named, or any LTM candidate cell prepared in the target NG-RAN node" }]

/-- An example of this message, with what its sender knows. -/
def handoverSuccessExample : MessageSent "HANDOVER SUCCESS" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "Requested Target Cell ID" 7]
  criticality := [("Message Type", .ignore), ("Source NG-RAN node UE XnAP ID", .reject), ("Target NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the UE has accessed the target NG-RAN node with success" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.1.13 CONDITIONAL HANDOVER CANCEL -/

/-- The table of 9.1.1.13. The list has at least one item when it is there, as in the ASN.1: a range from 0 is its absence. -/
def conditionalHandoverCancelTable : Table := ⟨.ignore, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  .list "Candidate Cells To Be Cancelled List" .optional (some .reject) "" none 1 8 [
    must_ "Target Cell ID" (.elsewhere "38.423 9.2.3.25")],
  .list "Conditional Reconfigurations To Be Cancelled List" .optional (some .reject) "" none 1 8 [
    must_ "Target PCell ID" (.elsewhere "38.423 9.2.3.25"),
    may_ "Target PSCell ID" (.elsewhere "38.423 9.2.2.7")]]⟩

/-- What the message of 9.1.1.13, and the values of its IEs, say. -/
def conditionalHandoverCancelMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender cancels a conditional handover, or a conditional reconfiguration, that is prepared already" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID" },
    { ie := ["Candidate Cells To Be Cancelled List"], written := .any, fact := "these are cells prepared for a conditional handover" },
    { ie := ["Conditional Reconfigurations To Be Cancelled List"], written := .any, fact := "these are CHOs alone, with or without an SCG, and CHOs with candidate PSCells" },
    { ie := ["Conditional Reconfigurations To Be Cancelled List", "Target PSCell ID"], written := .nothing, fact := "this is a CHO alone, with or without an SCG" }]

/-- An example of this message, with what its sender knows. -/
def conditionalHandoverCancelExample : MessageSent "CONDITIONAL HANDOVER CANCEL" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]], list "Conditional Reconfigurations To Be Cancelled List" [[num "Target PCell ID" 7]]]
  criticality := [("Message Type", .ignore), ("Source NG-RAN node UE XnAP ID", .reject), ("Target NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender cancels a conditional handover, or a conditional reconfiguration, that is prepared already" },
    { what := "the source NG-RAN node allocated this ID", ie := ["Source NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.1.14 EARLY STATUS TRANSFER -/

/-- The table of 9.1.1.14. -/
def earlyStatusTransferTable : Table := ⟨.ignore, [
  must_ "Source NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .choice "Procedure Stage" .mandatory (some .reject) [
    .group "First DL COUNT" .alternative none [
      .list "DRBs Subject To Early Status Transfer List" .mandatory none "" none 1 32 [
        must_ "DRB ID" (.elsewhere "38.423 9.2.3.33"),
        .choice "First DL COUNT" .mandatory none [
          .group "12 bits" .alternative none [
            must_ "FIRST DL COUNT Value" (.elsewhere "38.423 9.2.3.36")],
          .group "18 bits" .alternative none [
            must_ "FIRST DL COUNT Value" (.elsewhere "38.423 9.2.3.37")]]]],
    .group "DL Discarding" .alternative none [
      .list "DRBs Subject To DL Discarding List" .mandatory none "" none 1 32 [
        must_ "DRB ID" (.elsewhere "38.423 9.2.3.33"),
        .choice "DL Discarding" .mandatory none [
          .group "12 bits" .alternative none [
            must_ "DISCARD DL COUNT Value" (.elsewhere "38.423 9.2.3.36")],
          .group "18 bits" .alternative none [
            must_ "DISCARD DL COUNT Value" (.elsewhere "38.423 9.2.3.37")]]]]]]⟩

/-- What the message of 9.1.1.14, and the values of its IEs, say. -/
def earlyStatusTransferMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the COUNT value of the DL SDUs forwarded in a DAPS handover, a conditional handover or a CPAC" },
    { ie := ["Source NG-RAN node UE XnAP ID"], written := .any, fact := "the source NG-RAN node allocated this ID for a handover" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the target NG-RAN node allocated this ID for a handover" },
    { ie := ["First DL COUNT", "DRBs Subject To Early Status Transfer List", "12 bits", "FIRST DL COUNT Value"], written := .any, fact := "these are the PDCP SN, of 12 bits, and the HFN of the first DL SDU forwarded to the receiving NG-RAN node" },
    { ie := ["First DL COUNT", "DRBs Subject To Early Status Transfer List", "18 bits", "FIRST DL COUNT Value"], written := .any, fact := "these are the PDCP SN, of 18 bits, and the HFN of the first DL SDU forwarded to the receiving NG-RAN node" }]

/-- What the receiver should do with these IEs of 9.1.1.14, or should not do. -/
def earlyStatusTransferAdvice : List ReceiverDuty := [
    { ie := ["DL Discarding", "DRBs Subject To DL Discarding List", "12 bits", "DISCARD DL COUNT Value"], deed := "discards the forwarded DL SDUs that have a lower COUNT than this value, with its PDCP SN of 12 bits" },
    { ie := ["DL Discarding", "DRBs Subject To DL Discarding List", "18 bits", "DISCARD DL COUNT Value"], deed := "discards the forwarded DL SDUs that have a lower COUNT than this value, with its PDCP SN of 18 bits" }]

/-- An example of this message, with what its sender knows. -/
def earlyStatusTransferExample : MessageSent "EARLY STATUS TRANSFER" where
  ies := [num "Source NG-RAN node UE XnAP ID" 7, num "Target NG-RAN node UE XnAP ID" 7, group "First DL COUNT" [list "DRBs Subject To Early Status Transfer List" [[num "DRB ID" 7, group "12 bits" [num "FIRST DL COUNT Value" 7]]]]]
  criticality := [("Message Type", .ignore), ("Source NG-RAN node UE XnAP ID", .reject), ("Target NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "this is the COUNT value of the DL SDUs forwarded in a DAPS handover, a conditional handover or a CPAC" },
    { what := "the source NG-RAN node allocated this ID for a handover", ie := ["Source NG-RAN node UE XnAP ID"] }]

end FiveG.Xnap
