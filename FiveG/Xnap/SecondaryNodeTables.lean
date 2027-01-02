import FiveG.Xnap.Events

/-! XnAP, addition and modification of the S-NG-RAN node: the tables of 38.423 9.1.2.1 to 9.1.2.10, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. Where the ASN.1 of 9.3 differs from a table, its value is taken, as 9.3.1 says; the comment of the table names the difference, which `problems/problems.json` has. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.2.1 S-NODE ADDITION REQUEST -/

/-- The table of 9.1.2.1. -/
def sNodeAdditionRequestTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "UE Security Capabilities" (.elsewhere "38.423 9.2.3.49") (some .reject),
  must_ "S-NG-RAN node Security Key" (.elsewhere "38.423 9.2.3.51") (some .reject),
  must_ "S-NG-RAN node UE Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.17") (some .reject),
  may_ "Selected PLMN" (.elsewhere "38.423 9.2.2.4") (some .ignore),
  may_ "Mobility Restriction List" (.elsewhere "38.423 9.2.3.53") (some .ignore),
  may_ "Index to RAT/Frequency Selection Priority" (.elsewhere "38.423 9.2.3.23") (some .reject),
  .list "PDU Session Resources To Be Added List" .mandatory (some .reject) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    must_ "S-NSSAI" (.elsewhere "38.423 9.2.3.21"),
    may_ "S-NG-RAN node PDU Session Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.69"),
    may_ "PDU Session Resource Setup Info - SN terminated" (.elsewhere "38.423 9.2.1.5"),
    may_ "PDU Session Resource Setup Info - MN terminated" (.elsewhere "38.423 9.2.1.7")],
  must_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none) (some .reject),
  may_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "Expected UE Behaviour" (.elsewhere "38.423 9.2.3.81") (some .ignore),
  may_ "Requested Split SRBs" (.words ["srb1", "srb2", "srb1&2"]) (some .reject),
  may_ "PCell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  may_ "Desired Activity Notification Level" (.elsewhere "38.423 9.2.3.77") (some .ignore),
  if_ "Available DRB IDs" (.elsewhere "38.423 9.2.1.29") (some .reject),
  may_ "S-NG-RAN node Maximum Integrity Protected Data Rate Uplink" (.elsewhere "38.423 9.2.3.4") (some .reject),
  may_ "S-NG-RAN node Maximum Integrity Protected Data Rate Downlink" (.elsewhere "38.423 9.2.3.4") (some .reject),
  may_ "Location Information at S-NODE reporting" (.words ["pscell"]) (some .ignore),
  may_ "MR-DC Resource Coordination Information" (.elsewhere "38.423 9.2.2.33") (some .ignore),
  may_ "Masked IMEISV" (.elsewhere "38.423 9.2.3.32") (some .ignore),
  may_ "NE-DC TDM Pattern" (.elsewhere "38.423 9.2.2.38") (some .ignore),
  may_ "SN Addition Trigger Indication" (.words ["SN change", "inter-MN HO", "intra-MN HO"]) (some .reject),
  may_ "Trace Activation" (.elsewhere "38.423 9.2.3.55") (some .ignore),
  may_ "Requested Fast MCG recovery via SRB3" (.words ["true"]) (some .ignore),
  may_ "UE Radio Capability ID" (.elsewhere "38.423 9.2.3.138") (some .reject),
  may_ "Source NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3") (some .ignore),
  may_ "Management Based MDT PLMN List" (.elsewhere "38.423 9.2.3.133") (some .ignore),
  may_ "UE History Information" (.elsewhere "38.423 9.2.3.64") (some .ignore),
  may_ "UE History Information from the UE" (.elsewhere "38.423 9.2.3.110") (some .ignore),
  may_ "PSCell Change History" (.words ["reporting full history"]) (some .ignore),
  may_ "IAB Node Indication" (.words ["true"]) (some .reject),
  may_ "No PDU Session Indication" (.words ["true"]) (some .ignore),
  .group "CHO Information SN Addition" .optional (some .reject) [
    must_ "Source M-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "Source M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16"),
    may_ "Estimated Arrival Probability" (.integer [(1, 100)])],
  may_ "SCG Activation Request" (.elsewhere "38.423 9.2.3.154") (some .ignore),
  .group "Conditional PSCell Addition Information Request" .optional (some .reject) [
    must_ "Maximum Number of PSCells To Prepare" (.integer [(1, 8)]),
    may_ "Estimated Arrival Probability" (.integer [(1, 100)]),
    may_ "S-CPAC Request Information" (.elsewhere "38.423 9.2.3.192") (some .reject),
    may_ "S-CPAC Reference Configuration Request" (.words ["request"]) (some .ignore)],
  may_ "S-NG-RAN node UE Slice Maximum Bit Rate" (.elsewhere "38.423 9.2.3.167") (some .reject),
  may_ "F1-terminating IAB-donor Indicator" (.words ["true"]) (some .reject),
  may_ "Selected NID" (.elsewhere "38.423 9.2.2.65") (some .ignore),
  may_ "QMC Coordination Request" (.elsewhere "38.423 9.2.3.197") (some .ignore),
  may_ "Source SN to Target SN QMC Information" (.elsewhere "38.423 9.2.3.156") (some .ignore),
  may_ "IAB Authorization Status" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "Source M-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3") (some .ignore),
  may_ "Data Collection ID" (.elsewhere "38.423 9.2.3.184") (some .ignore),
  .group "LTM Candidate PSCell Addition Information Request" .optional (some .reject) [
    must_ "LTM Request Indication" (.words ["request"]),
    must_ "Maximum Number of PSCells To Prepare" (.integer [(1, 8)]),
    must_ "Suggested LTM Candidate PSCell List" (.elsewhere "38.423 9.2.3.242"),
    must_ "Proposed LTM No Security Change ID List" (.elsewhere "38.423 9.2.3.231"),
    may_ "CSI Resource Configuration" (.elsewhere "38.423 9.2.3.223"),
    may_ "SCG Reference Configuration Request" (.words ["request"]),
    may_ "LTM Configuration ID Mapping List" (.elsewhere "38.423 9.2.3.221"),
    may_ "Proposed LTM L2 Reset Configuration List" (.elsewhere "38.423 9.2.3.248"),
    may_ "Proposed LTM UE Based TA Measurement ID List" (.elsewhere "38.423 9.2.3.249") (some .ignore)],
  .group "LTM Information SN Addition" .optional (some .reject) [
    must_ "Source M-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "Source M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16")]]⟩

/-- When these IEs of 9.1.2.1 are there, and that they are not there otherwise. -/
def sNodeAdditionRequestConditions : List PresenceCondition := [
    { ie := ["Available DRB IDs"], when := (.inside "PDU Session Resources To Be Added List" (.has "PDU Session Resource Setup Info - SN terminated")) }]

/-- What these IEs of 9.1.2.1 have in them. -/
def sNodeAdditionRequestContents : List Content := [
    { ie := ["M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["CG-ConfigInfo"]) }]

/-- What the message of 9.1.2.1, and the values of its IEs, say. -/
def sNodeAdditionRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for resources to be prepared for the dual connectivity of this UE" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE Aggregate Maximum Bit Rate"], written := .any, fact := "this is the share of the S-NG-RAN node in the UE Aggregate Maximum Bit Rate, the rest being the share that the M-NG-RAN node enforces" },
    { ie := ["Selected PLMN"], written := .any, fact := "this is the PLMN selected for the SCG in the S-NG-RAN node" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Requested Split SRBs"], written := .any, fact := "the sender asks for resources for these split SRBs" },
    { ie := ["Available DRB IDs"], written := .any, fact := "the S-NG-RAN node may use these DRB IDs for SN-terminated bearers" },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Uplink"], written := .any, fact := "this is the share of the S-NG-RAN node in the UE Maximum Integrity Protected Data Rate in UL, for the SN-terminated PDU sessions" },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Downlink"], written := .any, fact := "this is the share of the S-NG-RAN node in the UE Maximum Integrity Protected Data Rate in DL, for the SN-terminated PDU sessions" },
    { ie := ["Location Information at S-NODE reporting"], written := .any, fact := "the location information of the user at the S-NODE is to be given" },
    { ie := ["MR-DC Resource Coordination Information"], written := .any, fact := "it serves to coordinate how the M-NG-RAN node and the S-NG-RAN node use their resources" },
    { ie := ["SN Addition Trigger Indication"], written := .any, fact := "this is what triggers the S-NG-RAN node Addition Preparation" },
    { ie := ["Requested Fast MCG recovery via SRB3"], written := .any, fact := "the sender asks for the resources for a fast MCG recovery via SRB3" },
    { ie := ["Source NG-RAN Node ID"], written := .any, fact := "this identifies the source NG-RAN node, or the source SN in a case such as a handover, conditional or not, from NR-DC to NR-DC" },
    { ie := ["CHO Information SN Addition", "Source M-NG-RAN node UE XnAP ID"], written := .any, fact := "the source M-NG-RAN node allocated this ID" },
    { ie := ["Conditional PSCell Addition Information Request", "Maximum Number of PSCells To Prepare"], written := .any, fact := "the target SN may prepare at most this number of PSCells" },
    { ie := ["Conditional PSCell Addition Information Request", "Estimated Arrival Probability"], written := .any, fact := "this is the probability that the UE arrives at the candidate target SN" },
    { ie := ["Conditional PSCell Addition Information Request", "S-CPAC Request Information"], written := .any, fact := "the SN is added to prepare an S-CPAC" },
    { ie := ["Conditional PSCell Addition Information Request", "S-CPAC Reference Configuration Request"], written := .any, fact := "the sender asks for the reference configuration for S-CPAC" },
    { ie := ["S-NG-RAN node UE Slice Maximum Bit Rate"], written := .any, fact := "this is the share of the S-NG-RAN node in the UE Slice Aggregate Maximum Bit Rate of TS 23.501" },
    { ie := ["Selected NID"], written := .any, fact := "with the Selected PLMN, it names the SNPN proposed for the SCG to the S-NG-RAN node" },
    { ie := ["QMC Coordination Request"], written := .any, fact := "it serves to manage the configuration and the reporting of QoE or RAN visible QoE measurements, one or more, at the S-NG-RAN node that is to be added" },
    { ie := ["Source SN to Target SN QMC Information"], written := .any, fact := "this QMC configuration information concerns the S-NG-RAN node and is to be forwarded to the target S-NG-RAN node" },
    { ie := ["IAB Authorization Status"], written := (.word "authorized"), fact := "the IAB-node is authorised" },
    { ie := ["IAB Authorization Status"], written := (.word "not authorized"), fact := "the IAB-node is authorised", so := false },
    { ie := ["Source M-NG-RAN node ID"], written := .any, fact := "this identifies the source M-NG-RAN node, in a case such as a handover from NR-DC to NR-DC" },
    { ie := ["LTM Candidate PSCell Addition Information Request", "Maximum Number of PSCells To Prepare"], written := .any, fact := "the candidate SN may prepare at most this number of PSCells" },
    { ie := ["LTM Candidate PSCell Addition Information Request", "Proposed LTM No Security Change ID List"], written := .any, fact := "these are the LTM No Security Change IDs to assign while candidate PSCells are prepared" },
    { ie := ["LTM Candidate PSCell Addition Information Request", "SCG Reference Configuration Request"], written := .any, fact := "the sender asks for the reference configuration for LTM" },
    { ie := ["LTM Candidate PSCell Addition Information Request", "Proposed LTM L2 Reset Configuration List"], written := .any, fact := "these are the LTM L2 Reset IDs to assign while candidate PSCells are prepared" },
    { ie := ["LTM Candidate PSCell Addition Information Request", "Proposed LTM UE Based TA Measurement ID List"], written := .any, fact := "these are the LTM UE Based TA Measurement IDs to assign while candidate PSCells are prepared" },
    { ie := ["LTM Information SN Addition", "Source M-NG-RAN node UE XnAP ID"], written := .any, fact := "the source M-NG-RAN node allocated this ID" }]

/-- What the receiver does with these IEs of 9.1.2.1, or does not do. -/
def sNodeAdditionRequestDuties : List ReceiverDuty := [
    { ie := ["S-NG-RAN node Security Key"], deed := "uses the IE", when := (.either (.inside "Conditional PSCell Addition Information Request" (.has "S-CPAC Request Information")) (.has "LTM Candidate PSCell Addition Information Request")), yes := false },
    { ie := ["S-NG-RAN node UE Aggregate Maximum Bit Rate"], deed := "enforces this bit rate" },
    { ie := ["PDU Session Resources To Be Added List", "PDU Session Resource Setup Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.1.4 to the item", when := (.not (.either (.has "PDU Session Resource Setup Info - SN terminated") (.has "PDU Session Resource Setup Info - MN terminated"))) },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Uplink"], deed := "enforces this data rate in UL for the SN-terminated PDU sessions of the UE" },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Uplink"], deed := "applies this data rate to the DL as well", when := (.not (.has "S-NG-RAN node Maximum Integrity Protected Data Rate Downlink")) },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Downlink"], deed := "enforces this data rate in DL for the SN-terminated PDU sessions of the UE" },
    { ie := ["No PDU Session Indication"], deed := "applies the IE though the UE is not an IAB-MT", yes := false },
    { ie := ["F1-terminating IAB-donor Indicator"], deed := "applies the IE though the UE is not an IAB-MT", yes := false }]

/-- An example of this message, with what its sender knows. -/
def sNodeAdditionRequestExample : MessageSent "S-NODE ADDITION REQUEST" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "UE Security Capabilities" 7, num "S-NG-RAN node Security Key" 7, num "S-NG-RAN node UE Aggregate Maximum Bit Rate" 7, list "PDU Session Resources To Be Added List" [[num "PDU Session ID" 7, num "S-NSSAI" 7, num "PDU Session Resource Setup Info - SN terminated" 7]], group "M-NG-RAN node to S-NG-RAN node Container" [group "CG-ConfigInfo" []], num "Available DRB IDs" 7]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("UE Security Capabilities", .reject)]
  facts := [
    { what := "the sender asks for resources to be prepared for the dual connectivity of this UE" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.2 S-NODE ADDITION REQUEST ACKNOWLEDGE -/

/-- The table of 9.1.2.2. -/
def sNodeAdditionRequestAcknowledgeTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .list "PDU Session Resources Admitted To Be Added List" .mandatory (some .ignore) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    may_ "PDU Session Resource Setup Response Info - SN terminated" (.elsewhere "38.423 9.2.1.6"),
    may_ "PDU Session Resource Setup Response Info - MN terminated" (.elsewhere "38.423 9.2.1.8")],
  .group "PDU Session Resources Not Admitted List" .optional (some .ignore) [
    may_ "PDU Session Resources Not Admitted List - SN terminated" (.elsewhere "38.423 9.2.1.3"),
    may_ "PDU Session Resources Not Admitted List - MN terminated" (.elsewhere "38.423 9.2.1.3")],
  must_ "S-NG-RAN node to M-NG-RAN node Container" (.octets none) (some .reject),
  may_ "Admitted Split SRBs" (.words ["srb1", "srb2", "srb1&2"]) (some .reject),
  may_ "RRC Config Indication" (.elsewhere "38.423 9.2.3.72") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Location Information at S-NODE" (.elsewhere "38.423 9.2.3.25") (some .ignore),
  may_ "MR-DC Resource Coordination Information" (.elsewhere "38.423 9.2.2.33") (some .ignore),
  may_ "Available fast MCG recovery via SRB3" (.words ["true"]) (some .ignore),
  may_ "Direct Forwarding Path Availability" (.words ["direct path available"]) (some .ignore),
  may_ "SCG Activation Status" (.elsewhere "38.423 9.2.3.155") (some .ignore),
  .group "Conditional PSCell Addition Information Acknowledge" .optional (some .ignore) [
    .list "Candidate PSCell List" .mandatory none "" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7")],
    .list "Candidate PSCell with Other Information List" .optional (some .reject) "" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7"),
      may_ "S-CPAC Complete Candidate Configuration Indicator" (.elsewhere "38.423 9.2.3.194")]],
  may_ "SN Mobility Information" (.bits 32 32) (some .ignore),
  may_ "QMC Coordination Response" (.elsewhere "38.423 9.2.3.198") (some .ignore),
  .group "CHO Information SN Addition Acknowledge" .optional (some .reject) [
    may_ "PCell ID" (.elsewhere "38.423 9.2.2.27")],
  may_ "Direct Forwarding Path Availability with source M-NG-RAN node" (.words ["direct path available"]) (some .ignore),
  may_ "PDU Set based Handling Indicator" (.elsewhere "38.423 9.2.3.206") (some .ignore),
  .group "LTM Candidate PSCell Addition Information Acknowledge" .optional (some .reject) [
    must_ "LTM Candidate PSCell Prepared List" (.elsewhere "38.423 9.2.3.243")],
  .group "LTM Information SN Addition Acknowledge" .optional (some .reject) [
    must_ "PCell ID" (.elsewhere "38.423 9.2.2.27")]]⟩

/-- What these IEs of 9.1.2.2 have in them. -/
def sNodeAdditionRequestAcknowledgeContents : List Content := [
    { ie := ["S-NG-RAN node to M-NG-RAN node Container"], held := (.holds ["CG-Config", "CG-CandidateList"]) }]

/-- What the message of 9.1.2.2, and the values of its IEs, say. -/
def sNodeAdditionRequestAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender confirms the preparation of the addition of the S-NG-RAN node" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Admitted Split SRBs"], written := .any, fact := "these SRBs are admitted" },
    { ie := ["Location Information at S-NODE"], written := .any, fact := "it helps to find where the UE is" },
    { ie := ["MR-DC Resource Coordination Information"], written := .any, fact := "it serves to coordinate how the M-NG-RAN node and the S-NG-RAN node use their resources" },
    { ie := ["Available fast MCG recovery via SRB3"], written := .any, fact := "the fast MCG recovery via SRB3 is enabled" },
    { ie := ["Direct Forwarding Path Availability"], written := .any, fact := "a direct forwarding path is available from the target S-NG-RAN node to the source NG-RAN node for an intra-system handover, or to the source SN in a case such as a handover, conditional or not, from NR-DC to NR-DC" },
    { ie := ["SN Mobility Information"], written := .any, fact := "the target SN gives it about a PSCell change, so that the conditions of a wrong PSCell change can be analysed later" },
    { ie := ["QMC Coordination Response"], written := .any, fact := "this is the answer of the S-NG-RAN node to the request for QMC coordination" },
    { ie := ["CHO Information SN Addition Acknowledge", "PCell ID"], written := .any, fact := "this is the PCell that the corresponding S-NODE ADDITION REQUEST named" },
    { ie := ["Direct Forwarding Path Availability with source M-NG-RAN node"], written := .any, fact := "between these two nodes, the target S-NG-RAN node and the source M-NG-RAN node, data can be forwarded on a direct path" },
    { ie := ["LTM Information SN Addition Acknowledge", "PCell ID"], written := .any, fact := "this is the PCell that the corresponding S-NODE ADDITION REQUEST named" }]

/-- What the receiver does with these IEs of 9.1.2.2, or does not do. -/
def sNodeAdditionRequestAcknowledgeDuties : List ReceiverDuty := [
    { ie := ["PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.1.4 to the item", when := (.not (.either (.has "PDU Session Resource Setup Response Info - SN terminated") (.has "PDU Session Resource Setup Response Info - MN terminated"))) },
    { ie := ["Conditional PSCell Addition Information Acknowledge", "Candidate PSCell List"], deed := "uses the IE", when := (.has "Candidate PSCell with Other Information List"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def sNodeAdditionRequestAcknowledgeExample : MessageSent "S-NODE ADDITION REQUEST ACKNOWLEDGE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session Resources Admitted To Be Added List" [[num "PDU Session ID" 7]], group "S-NG-RAN node to M-NG-RAN node Container" [group "CG-Config" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender confirms the preparation of the addition of the S-NG-RAN node" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.3 S-NODE ADDITION REQUEST REJECT -/

/-- The table of 9.1.2.3. -/
def sNodeAdditionRequestRejectTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "PCell ID" (.elsewhere "38.423 9.2.2.27") (some .reject)]⟩

/-- What the message of 9.1.2.3, and the values of its IEs, say. -/
def sNodeAdditionRequestRejectMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the preparation of the addition of the S-NG-RAN node has failed" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["PCell ID"], written := .any, fact := "this is the PCell that the corresponding S-NODE ADDITION REQUEST named" }]

/-- An example of this message, with what its sender knows. -/
def sNodeAdditionRequestRejectExample : MessageSent "S-NODE ADDITION REQUEST REJECT" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the preparation of the addition of the S-NG-RAN node has failed" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.4 S-NODE RECONFIGURATION COMPLETE -/

/-- The table of 9.1.2.4. -/
def sNodeReconfigurationCompleteTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .group "Response Information" .mandatory (some .ignore) [
    .choice "Response Type" .mandatory none [
      .group "Configuration successfully applied" .alternative none [
        may_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none),
        may_ "SK-counter" (.integer [(0, 65535)]) (some .ignore)],
      .group "Configuration rejected by the M-NG-RAN node" .alternative none [
        must_ "Cause" (.elsewhere "38.423 9.2.3.2"),
        may_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none)]]]]⟩

/-- What these IEs of 9.1.2.4 have in them. -/
def sNodeReconfigurationCompleteContents : List Content := [
    { ie := ["Response Information", "Configuration successfully applied", "M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["RRCReconfigurationComplete of TS 38.331", "RRCConnectionReconfigurationComplete of TS 36.331"]) },
    { ie := ["Response Information", "Configuration rejected by the M-NG-RAN node", "M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["CG-ConfigInfo"]) }]

/-- What the message of 9.1.2.4, and the values of its IEs, say. -/
def sNodeReconfigurationCompleteMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the message tells whether the UE applied the configuration that the S-NG-RAN node asked for" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def sNodeReconfigurationCompleteExample : MessageSent "S-NODE RECONFIGURATION COMPLETE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "Response Information" [group "Configuration successfully applied" [group "M-NG-RAN node to S-NG-RAN node Container" [group "RRCReconfigurationComplete of TS 38.331" []]]]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the message tells whether the UE applied the configuration that the S-NG-RAN node asked for" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.5 S-NODE MODIFICATION REQUEST -/

/-- The table of 9.1.2.5. -/
def sNodeModificationRequestTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "PDCP Change Indication" (.elsewhere "38.423 9.2.3.74") (some .ignore),
  may_ "Selected PLMN" (.elsewhere "38.423 9.2.2.4") (some .ignore),
  may_ "Mobility Restriction List" (.elsewhere "38.423 9.2.3.53") (some .ignore),
  may_ "SCG Configuration Query" (.elsewhere "38.423 9.2.3.27") (some .ignore),
  .group "UE Context Information" .optional (some .reject) [
    may_ "UE Security Capabilities" (.elsewhere "38.423 9.2.3.49"),
    may_ "S-NG-RAN node Security Key" (.elsewhere "38.423 9.2.3.51"),
    may_ "S-NG-RAN node UE Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.17"),
    may_ "Index to RAT/Frequency Selection Priority" (.elsewhere "38.423 9.2.3.23"),
    may_ "Lower Layer presence status change" (.elsewhere "38.423 9.2.3.60"),
    .list "PDU Session Resources To Be Added List" .optional none "" none 1 256 [
      must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
      must_ "S-NSSAI" (.elsewhere "38.423 9.2.3.21"),
      may_ "S-NG-RAN node PDU Session Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.69"),
      may_ "PDU Session Resource Setup Info - SN terminated" (.elsewhere "38.423 9.2.1.5"),
      may_ "PDU Session Resource Setup Info - MN terminated" (.elsewhere "38.423 9.2.1.7"),
      may_ "PDU Session Expected UE Activity Behaviour" (.elsewhere "38.423 9.2.3.82") (some .ignore)],
    .list "PDU Session Resources To Be Modified List" .optional none "" none 1 256 [
      must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
      may_ "S-NG-RAN node PDU Session Aggregate Maximum Bit Rate" (.elsewhere "38.423 9.2.3.69"),
      may_ "PDU Session Resource Modification Info - SN terminated" (.elsewhere "38.423 9.2.1.9"),
      may_ "PDU Session Resource Modification Info - MN terminated" (.elsewhere "38.423 9.2.1.11"),
      may_ "S-NSSAI" (.elsewhere "38.423 9.2.3.21") (some .reject),
      may_ "PDU Session Expected UE Activity Behaviour" (.elsewhere "38.423 9.2.3.82") (some .ignore),
      may_ "User Plane Failure Indication" (.elsewhere "38.423 9.2.3.210") (some .ignore)],
    may_ "PDU Session Resources To Be Released List" (.elsewhere "38.423 9.2.1.26")],
  may_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none) (some .ignore),
  may_ "Requested Split SRBs" (.words ["srb1", "srb2", "srb1&2"]) (some .ignore),
  may_ "Requested Split SRBs release" (.words ["srb1", "srb2", "srb1&2"]) (some .ignore),
  may_ "Desired Activity Notification Level" (.elsewhere "38.423 9.2.3.77") (some .ignore),
  may_ "Additional DRB IDs" (.elsewhere "38.423 9.2.1.29") (some .reject),
  may_ "S-NG-RAN node Maximum Integrity Protected Data Rate Uplink" (.elsewhere "38.423 9.2.3.4") (some .reject),
  may_ "S-NG-RAN node Maximum Integrity Protected Data Rate Downlink" (.elsewhere "38.423 9.2.3.4") (some .reject),
  may_ "Location Information at S-NODE reporting" (.words ["pscell"]) (some .ignore),
  may_ "MR-DC Resource Coordination Information" (.elsewhere "38.423 9.2.2.33") (some .ignore),
  may_ "PCell ID" (.elsewhere "38.423 9.2.2.27") (some .reject),
  may_ "NE-DC TDM Pattern" (.elsewhere "38.423 9.2.2.38") (some .ignore),
  may_ "Requested Fast MCG recovery via SRB3" (.words ["true"]) (some .ignore),
  may_ "Requested Fast MCG recovery via SRB3 Release" (.words ["true"]) (some .ignore),
  may_ "SN triggered" (.words ["TRUE"]) (some .ignore),
  may_ "Target Node ID" (.elsewhere "38.423 9.2.2.3") (some .ignore),
  may_ "PSCell History Information Retrieve" (.words ["query"]) (some .ignore),
  may_ "UE History Information from the UE" (.elsewhere "38.423 9.2.3.110") (some .ignore),
  .group "CHO Information SN Modification" .optional (some .ignore) [
    must_ "Conditional Reconfiguration" (.words ["intra-MN-CHO"]),
    may_ "Estimated Arrival Probability" (.integer [(1, 100)])],
  may_ "SCG Activation Request" (.elsewhere "38.423 9.2.3.154") (some .ignore),
  .group "Conditional PSCell Addition Information Modification Request" .optional (some .ignore) [
    may_ "Maximum Number of PSCells To Prepare" (.integer [(1, 8)]),
    may_ "Estimated Arrival Probability" (.integer [(1, 100)]),
    may_ "S-CPAC Request Information" (.elsewhere "38.423 9.2.3.192") (some .reject),
    may_ "S-CPAC Reference Configuration Request" (.words ["request"]) (some .ignore),
    may_ "S-CPAC Inter-SN Execution Notification" (.words ["executed"]) (some .reject)],
  .group "Conditional PSCell Change Information Update" .optional (some .ignore) [
    .list "Multiple Target S-NG-RAN Node List" .mandatory none "" none 1 8 [
      must_ "Target S-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3"),
      .list "Candidate PSCell List" .mandatory none "" none 1 8 [
        must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7")]]],
  may_ "S-NG-RAN node UE Slice Maximum Bit Rate" (.elsewhere "38.423 9.2.3.167") (some .ignore),
  may_ "Management Based MDT PLMN Modification List" (.elsewhere "38.423 9.2.3.169") (some .ignore),
  may_ "Selected NID" (.elsewhere "38.423 9.2.2.65") (some .ignore),
  may_ "QMC Coordination Request" (.elsewhere "38.423 9.2.3.197") (some .ignore),
  may_ "Source SN to Target SN QMC Information Inquiry" (.words ["true"]) (some .ignore),
  may_ "IAB Authorization Status" (.words ["authorized", "not authorized"]) (some .ignore),
  .group "LTM Candidate PSCell Information Update Request" .optional (some .ignore) [
    .list "Multiple S-NG-RAN Node List" .mandatory none "" none 1 8 [
      must_ "S-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3"),
      may_ "LTM Candidate PSCell Prepared List" (.elsewhere "38.423 9.2.3.243")],
    may_ "CSI Resource Configuration" (.elsewhere "38.423 9.2.3.223"),
    may_ "LTM Configuration ID Mapping List" (.elsewhere "38.423 9.2.3.221"),
    may_ "Proposed LTM No Security Change ID List" (.elsewhere "38.423 9.2.3.231"),
    may_ "LTM SCG Security Configuration" (.elsewhere "38.423 9.2.3.241"),
    may_ "LTM Candidate PSCell To be Cancelled List" (.elsewhere "38.423 9.2.3.247"),
    may_ "Proposed LTM L2 Reset Configuration List" (.elsewhere "38.423 9.2.3.248"),
    may_ "Proposed LTM UE Based TA Measurement ID List" (.elsewhere "38.423 9.2.3.249") (some .ignore)],
  .group "LTM Information SN Modification" .optional (some .ignore) [
    must_ "LTM Reconfiguration" (.words ["intra-MN-LTM"])],
  may_ "LTM Inter-SN Execution Notification" (.words ["executed"]) (some .reject)]⟩

/-- The cases in which 9.1.2.5 says that these IEs may be there. -/
def sNodeModificationRequestAllowed : List PresenceCondition := [
    { ie := ["Conditional PSCell Addition Information Modification Request"], when := (.fact "the receiver is the candidate SN"), whenever := false },
    { ie := ["Conditional PSCell Change Information Update"], when := (.either (.fact "the receiver is the source SN in an inter-SN CPC that the SN initiated") (.fact "the receiver is a candidate SN in an S-CPAC")), whenever := false }]

/-- What these IEs of 9.1.2.5 have in them.
Differs: FiveG.Xnap.sNodeAdditionRequestContents, FiveG.Xnap.sNodeModificationRefuseContents, FiveG.Xnap.sNodeReleaseRequestContents, of another clause: a correction of one leaves the other -/
def sNodeModificationRequestContents : List Content := [
    { ie := ["M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["CG-ConfigInfo"]) }]

/-- What the message of 9.1.2.5, and the values of its IEs, say. -/
def sNodeModificationRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks to prepare a modification of the resources of the S-NG-RAN node for this UE, or asks for the current SCG configuration, or gives information related to an S-RLF" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Selected PLMN"], written := .any, fact := "this is the PLMN selected for the SCG in the S-NG-RAN node" },
    { ie := ["UE Context Information", "PDU Session Resources To Be Added List", "PDU Session Expected UE Activity Behaviour"], written := .any, fact := "it is the expected UE activity behaviour for this PDU session" },
    { ie := ["UE Context Information", "PDU Session Resources To Be Modified List", "PDU Session Expected UE Activity Behaviour"], written := .any, fact := "it is the expected UE activity behaviour for this PDU session" },
    { ie := ["Requested Split SRBs"], written := .any, fact := "the sender asks for resources for these split SRBs" },
    { ie := ["Requested Split SRBs release"], written := .any, fact := "the sender asks to release the resources for these split SRBs" },
    { ie := ["Additional DRB IDs"], written := .any, fact := "the S-NG-RAN node may use these further DRB IDs for SN-terminated bearers" },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Uplink"], written := .any, fact := "this is the share of the S-NG-RAN node in the UE Maximum Integrity Protected Data Rate in UL, for the SN-terminated PDU sessions" },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Downlink"], written := .any, fact := "this is the share of the S-NG-RAN node in the UE Maximum Integrity Protected Data Rate in DL, for the SN-terminated PDU sessions" },
    { ie := ["Location Information at S-NODE reporting"], written := .any, fact := "the location information of the user at the S-NODE is to be given" },
    { ie := ["MR-DC Resource Coordination Information"], written := .any, fact := "it serves to coordinate how the M-NG-RAN node and the S-NG-RAN node use their resources" },
    { ie := ["Requested Fast MCG recovery via SRB3"], written := .any, fact := "the sender asks for the resources for a fast MCG recovery via SRB3" },
    { ie := ["Requested Fast MCG recovery via SRB3 Release"], written := .any, fact := "the sender asks to release the resources for a fast MCG recovery via SRB3" },
    { ie := ["Target Node ID"], written := .any, fact := "this is the target node of the handover that the M-NG-RAN node has decided" },
    { ie := ["PSCell History Information Retrieve"], written := .any, fact := "the sender asks for the SN UE history information" },
    { ie := ["Conditional PSCell Addition Information Modification Request", "Maximum Number of PSCells To Prepare"], written := .any, fact := "the candidate SN may prepare at most this number of PSCells" },
    { ie := ["Conditional PSCell Addition Information Modification Request", "Estimated Arrival Probability"], written := .any, fact := "this is the probability that the UE arrives at the candidate SN" },
    { ie := ["Conditional PSCell Addition Information Modification Request", "S-CPAC Request Information"], written := .any, fact := "the SN is modified to prepare or to modify an S-CPAC" },
    { ie := ["Conditional PSCell Addition Information Modification Request", "S-CPAC Reference Configuration Request"], written := .any, fact := "the sender asks for the reference configuration for S-CPAC" },
    { ie := ["Conditional PSCell Addition Information Modification Request", "S-CPAC Inter-SN Execution Notification"], written := .any, fact := "an inter-SN S-CPAC was executed" },
    { ie := ["S-NG-RAN node UE Slice Maximum Bit Rate"], written := .any, fact := "this is the share of the S-NG-RAN node in the UE Slice Aggregate Maximum Bit Rate of TS 23.501" },
    { ie := ["Selected NID"], written := .any, fact := "with the Selected PLMN, it names the SNPN proposed for the SCG to the S-NG-RAN node" },
    { ie := ["QMC Coordination Request"], written := .any, fact := "it serves to manage the configuration and the reporting of QoE or RAN visible QoE measurements, one or more, at the S-NG-RAN node that is to be modified" },
    { ie := ["Source SN to Target SN QMC Information Inquiry"], written := .any, fact := "the sender asks for the QMC configuration information that concerns the S-NG-RAN node, which is to be forwarded to the target S-NG-RAN node" },
    { ie := ["IAB Authorization Status"], written := (.word "authorized"), fact := "the IAB-node is authorised" },
    { ie := ["IAB Authorization Status"], written := (.word "not authorized"), fact := "the IAB-node is authorised", so := false },
    { ie := ["LTM Candidate PSCell Information Update Request", "Proposed LTM No Security Change ID List"], written := .any, fact := "these are the LTM No Security Change IDs to assign while candidate PSCells are prepared" },
    { ie := ["LTM Candidate PSCell Information Update Request", "Proposed LTM L2 Reset Configuration List"], written := .any, fact := "these are the LTM L2 Reset IDs to assign while candidate PSCells are prepared" },
    { ie := ["LTM Candidate PSCell Information Update Request", "Proposed LTM UE Based TA Measurement ID List"], written := .any, fact := "these are the LTM UE Based TA Measurement IDs to assign while candidate PSCells are prepared" },
    { ie := ["LTM Inter-SN Execution Notification"], written := .any, fact := "an inter-SN SCG LTM was executed" }]

/-- What the receiver does with these IEs of 9.1.2.5, or does not do. -/
def sNodeModificationRequestDuties : List ReceiverDuty := [
    { ie := ["UE Context Information", "S-NG-RAN node Security Key"], deed := "uses the IE", when := (.top (.inside "Conditional PSCell Addition Information Modification Request" (.has "S-CPAC Request Information"))), yes := false },
    { ie := ["UE Context Information", "PDU Session Resources To Be Added List", "PDU Session Resource Setup Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.3.4 to the item", when := (.not (.either (.has "PDU Session Resource Setup Info - SN terminated") (.has "PDU Session Resource Setup Info - MN terminated"))) },
    { ie := ["UE Context Information", "PDU Session Resources To Be Modified List", "PDU Session Resource Modification Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.3.4 to the item", when := (.not (.either (.has "PDU Session Resource Modification Info - SN terminated") (.has "PDU Session Resource Modification Info - MN terminated"))) },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Uplink"], deed := "enforces this data rate in UL for the SN-terminated PDU sessions of the UE" },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Uplink"], deed := "applies this data rate to the DL as well", when := (.not (.has "S-NG-RAN node Maximum Integrity Protected Data Rate Downlink")) },
    { ie := ["S-NG-RAN node Maximum Integrity Protected Data Rate Downlink"], deed := "enforces this data rate in DL for the SN-terminated PDU sessions of the UE" }]

/-- An example of this message, with what its sender knows. -/
def sNodeModificationRequestExample : MessageSent "S-NODE MODIFICATION REQUEST" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "CG-ConfigInfo" []], group "Conditional PSCell Addition Information Modification Request" []]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the receiver is the candidate SN" },
    { what := "the sender asks to prepare a modification of the resources of the S-NG-RAN node for this UE, or asks for the current SCG configuration, or gives information related to an S-RLF" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.6 S-NODE MODIFICATION REQUEST ACKNOWLEDGE -/

/-- The table of 9.1.2.6. The type of the CSI Report Configuration for Early CSI Acquisition stands in the Range column of the text (38.423/1). -/
def sNodeModificationRequestAcknowledgeTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  .group "PDU Session Resources Admitted List" .optional (some .ignore) [
    .list "PDU Session Resources Admitted To Be Added List" .optional none "" none 1 256 [
      must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
      may_ "PDU Session Resource Setup Response Info - SN terminated" (.elsewhere "38.423 9.2.1.6"),
      may_ "PDU Session Resource Setup Response Info - MN terminated" (.elsewhere "38.423 9.2.1.8")],
    .list "PDU Session Resources Admitted To Be Modified List" .optional none "" none 1 256 [
      must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
      may_ "PDU Session Resource Modification Response Info - SN terminated" (.elsewhere "38.423 9.2.1.10"),
      may_ "PDU Session Resource Modification Response Info - MN terminated" (.elsewhere "38.423 9.2.1.12")],
    .group "PDU Session Resources Admitted To Be Released List" .optional none [
      may_ "PDU Session Resources admitted to be released List - SN terminated" (.elsewhere "38.423 9.2.1.24"),
      may_ "PDU Session Resources admitted to be released List - MN terminated" (.elsewhere "38.423 9.2.1.26")]],
  .group "PDU Session Resources Not Admitted" .optional (some .ignore) [
    may_ "PDU Session List" (.elsewhere "38.423 9.2.1.27"),
    may_ "PDU Session Resources Not Admitted List" (.elsewhere "38.423 9.2.1.3") (some .ignore)],
  may_ "S-NG-RAN node to M-NG-RAN node Container" (.octets none) (some .ignore),
  may_ "Admitted Split SRBs" (.words ["srb1", "srb2", "srb1&2"]) (some .ignore),
  may_ "Admitted Split SRBs release" (.words ["srb1", "srb2", "srb1&2"]) (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Location Information at S-NODE" (.elsewhere "38.423 9.2.3.25") (some .ignore),
  may_ "MR-DC Resource Coordination Information" (.elsewhere "38.423 9.2.2.33") (some .ignore),
  .group "PDU Session Resources with Data Forwarding List" .optional (some .ignore) [
    must_ "PDU Session Resources with Data Forwarding List - SN terminated" (.elsewhere "38.423 9.2.1.24")],
  may_ "RRC Config Indication" (.elsewhere "38.423 9.2.3.72") (some .reject),
  may_ "Available fast MCG recovery via SRB3" (.words ["true"]) (some .ignore),
  may_ "Release fast MCG recovery via SRB3" (.words ["true"]) (some .ignore),
  may_ "Direct Forwarding Path Availability" (.words ["direct path available"]) (some .ignore),
  may_ "SCG UE History Information" (.elsewhere "38.423 9.2.3.151") (some .ignore),
  may_ "SCG Activation Status" (.elsewhere "38.423 9.2.3.155") (some .ignore),
  .group "Conditional PSCell Addition Information Modification Acknowledge" .optional (some .ignore) [
    .list "Candidate PSCell List" .mandatory none "" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7")],
    .list "Candidate PSCell with Other Information List" .optional (some .reject) "" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7"),
      may_ "S-CPAC Complete Candidate Configuration Indicator" (.elsewhere "38.423 9.2.3.194")]],
  may_ "QMC Coordination Response" (.elsewhere "38.423 9.2.3.198") (some .ignore),
  may_ "Source SN to Target SN QMC Information" (.elsewhere "38.423 9.2.3.156") (some .ignore),
  may_ "PDU Set based Handling Indicator" (.elsewhere "38.423 9.2.3.206") (some .ignore),
  .group "LTM Candidate PSCell Information Update Acknowledge" .optional (some .ignore) [
    may_ "LTM Candidate PSCell Prepared List" (.elsewhere "38.423 9.2.3.243"),
    may_ "CSI Resource Configuration" (.elsewhere "38.423 9.2.3.223"),
    may_ "LTM Configuration ID Mapping List" (.elsewhere "38.423 9.2.3.221"),
    may_ "CSI Report Configuration for Early CSI Acquisition" (.octets none)]]⟩

/-- The cases in which 9.1.2.6 says that these IEs may be there. -/
def sNodeModificationRequestAcknowledgeAllowed : List PresenceCondition := [
    { ie := ["Conditional PSCell Addition Information Modification Acknowledge"], when := (.fact "the sender is the target SN"), whenever := false }]

/-- What these IEs of 9.1.2.6 have in them. -/
def sNodeModificationRequestAcknowledgeContents : List Content := [
    { ie := ["S-NG-RAN node to M-NG-RAN node Container"], held := (.holds ["CG-Config", "CG-CandidateList"]) },
    { ie := ["LTM Candidate PSCell Information Update Acknowledge", "CSI Report Configuration for Early CSI Acquisition"], held := (.holds ["ltm-CSI-ReportConfig"]) }]

/-- What the message of 9.1.2.6, and the values of its IEs, say. -/
def sNodeModificationRequestAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender confirms the request to modify its resources for this UE" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Admitted Split SRBs"], written := .any, fact := "these SRBs are admitted" },
    { ie := ["Admitted Split SRBs release"], written := .any, fact := "the release of these SRBs is admitted" },
    { ie := ["Location Information at S-NODE"], written := .any, fact := "it helps to find where the UE is" },
    { ie := ["MR-DC Resource Coordination Information"], written := .any, fact := "it serves to coordinate how the M-NG-RAN node and the S-NG-RAN node use their resources" },
    { ie := ["Available fast MCG recovery via SRB3"], written := .any, fact := "the fast MCG recovery via SRB3 is enabled" },
    { ie := ["Release fast MCG recovery via SRB3"], written := .any, fact := "the fast MCG recovery via SRB3 is released" },
    { ie := ["Direct Forwarding Path Availability"], written := .any, fact := "the S-NG-RAN node and the target NG-RAN node have a direct path between them" },
    { ie := ["QMC Coordination Response"], written := .any, fact := "this is the answer of the S-NG-RAN node to the request for QMC coordination" },
    { ie := ["Source SN to Target SN QMC Information"], written := .any, fact := "this QMC configuration information concerns the S-NG-RAN node and is to be forwarded to the target S-NG-RAN node" }]

/-- What the receiver does with these IEs of 9.1.2.6, or does not do. -/
def sNodeModificationRequestAcknowledgeDuties : List ReceiverDuty := [
    { ie := ["PDU Session Resources Admitted List", "PDU Session Resources Admitted To Be Added List", "PDU Session Resource Setup Response Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.3.4 to the item", when := (.not (.either (.has "PDU Session Resource Setup Response Info - SN terminated") (.has "PDU Session Resource Setup Response Info - MN terminated"))) },
    { ie := ["PDU Session Resources Admitted List", "PDU Session Resources Admitted To Be Modified List", "PDU Session Resource Modification Response Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.3.4 to the item", when := (.not (.either (.has "PDU Session Resource Modification Response Info - SN terminated") (.has "PDU Session Resource Modification Response Info - MN terminated"))) },
    { ie := ["PDU Session Resources Not Admitted", "PDU Session List"], deed := "uses the IE", when := (.has "PDU Session Resources Not Admitted List"), yes := false },
    { ie := ["Conditional PSCell Addition Information Modification Acknowledge", "Candidate PSCell List"], deed := "uses the IE", when := (.has "Candidate PSCell with Other Information List"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def sNodeModificationRequestAcknowledgeExample : MessageSent "S-NODE MODIFICATION REQUEST ACKNOWLEDGE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "CG-Config" []], group "Conditional PSCell Addition Information Modification Acknowledge" [list "Candidate PSCell List" [[num "PSCell ID" 7]]]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the sender is the target SN" },
    { what := "the sender confirms the request to modify its resources for this UE" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.7 S-NODE MODIFICATION REQUEST REJECT -/

/-- The table of 9.1.2.7. -/
def sNodeModificationRequestRejectTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.2.7, and the values of its IEs, say. -/
def sNodeModificationRequestRejectMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the preparation of the modification of the S-NG-RAN node, which the M-NG-RAN node initiated, has failed" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def sNodeModificationRequestRejectExample : MessageSent "S-NODE MODIFICATION REQUEST REJECT" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the preparation of the modification of the S-NG-RAN node, which the M-NG-RAN node initiated, has failed" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.8 S-NODE MODIFICATION REQUIRED -/

/-- The table of 9.1.2.8. The PDU Session Resources To Be Released List is no list: in the ASN.1, which counts (9.3.1), it holds its two lists once (38.423/2). -/
def sNodeModificationRequiredTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "PDCP Change Indication" (.elsewhere "38.423 9.2.3.74") (some .ignore),
  .list "PDU Session Resources To Be Modified List" .optional (some .ignore) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    may_ "PDU Session Resource Modification Required Info - SN terminated" (.elsewhere "38.423 9.2.1.20"),
    may_ "PDU Session Resource Modification Required Info - MN terminated" (.elsewhere "38.423 9.2.1.22")],
  .group "PDU Session Resources To Be Released List" .optional (some .ignore) [
    may_ "PDU sessions to be released List - SN terminated" (.elsewhere "38.423 9.2.1.24"),
    may_ "PDU sessions to be released List - MN terminated" (.elsewhere "38.423 9.2.1.26")],
  may_ "S-NG-RAN node to M-NG-RAN node Container" (.octets none) (some .ignore),
  may_ "Spare DRB IDs" (.elsewhere "38.423 9.2.1.29") (some .ignore),
  may_ "Required Number of DRB IDs" (.elsewhere "38.423 9.2.3.78") (some .ignore),
  may_ "Location Information at S-NODE" (.elsewhere "38.423 9.2.3.25") (some .ignore),
  may_ "MR-DC Resource Coordination Information" (.elsewhere "38.423 9.2.2.33") (some .ignore),
  may_ "RRC Config Indication" (.elsewhere "38.423 9.2.3.72") (some .reject),
  may_ "Available fast MCG recovery via SRB3" (.words ["true"]) (some .ignore),
  may_ "Release fast MCG recovery via SRB3" (.words ["true"]) (some .ignore),
  may_ "SCG Indicator" (.words ["released"]) (some .ignore),
  may_ "SCG UE History Information" (.elsewhere "38.423 9.2.3.151") (some .ignore),
  may_ "SCG Activation Request" (.elsewhere "38.423 9.2.3.154") (some .ignore),
  .group "CPAC Information Required" .optional (some .ignore) [
    .list "Candidate PSCell List" .mandatory none "" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7")],
    .list "Candidate PSCell with Other Information List" .optional (some .reject) "" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7"),
      may_ "S-CPAC Complete Candidate Configuration Indicator" (.elsewhere "38.423 9.2.3.194")]],
  may_ "SCG Reconfiguration Notification" (.words ["executed", "executed-deleted", "deleted"]) (some .ignore),
  may_ "SPR availability in UE" (.words ["spr-available"]) (some .ignore),
  may_ "QMC Coordination Request" (.elsewhere "38.423 9.2.3.197") (some .ignore),
  may_ "S-CPAC Request" (.words ["initiation"]) (some .reject),
  may_ "PDU Sessions List To Be Released - UPError" (.elsewhere "38.423 9.2.1.41") (some .ignore),
  .group "LTM Candidate PSCell Information Update Required" .optional (some .ignore) [
    may_ "LTM Candidate PSCell To be Cancelled List" (.elsewhere "38.423 9.2.3.247")]]⟩

/-- The cases in which 9.1.2.8 says that these IEs may be there. -/
def sNodeModificationRequiredAllowed : List PresenceCondition := [
    { ie := ["CPAC Information Required"], when := (.fact "the sender is the candidate SN"), whenever := false },
    { ie := ["S-CPAC Request"], when := (.fact "the sender is the source SN"), whenever := false }]

/-- What these IEs of 9.1.2.8 have in them.
Differs: FiveG.Xnap.sNodeAdditionRequestAcknowledgeContents, of another clause: a correction of one leaves the other -/
def sNodeModificationRequiredContents : List Content := [
    { ie := ["S-NG-RAN node to M-NG-RAN node Container"], held := (.holds ["CG-Config", "CG-CandidateList"]) }]

/-- What the message of 9.1.2.8, and the values of its IEs, say. -/
def sNodeModificationRequiredMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for a modification of its resources for this UE" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Spare DRB IDs"], written := .any, fact := "the S-NG-RAN node had used these DRB IDs and does not need them any more" },
    { ie := ["Required Number of DRB IDs"], written := .any, fact := "the S-NG-RAN node asks for so many more DRB IDs" },
    { ie := ["Location Information at S-NODE"], written := .any, fact := "it helps to find where the UE is" },
    { ie := ["MR-DC Resource Coordination Information"], written := .any, fact := "it serves to coordinate how the M-NG-RAN node and the S-NG-RAN node use their resources" },
    { ie := ["CPAC Information Required", "Candidate PSCell List"], written := .any, fact := "it has all the candidate PSCells prepared at the candidate S-NG-RAN node" },
    { ie := ["SPR availability in UE"], written := (.word "spr-available"), fact := "an SPR is available in the UE" },
    { ie := ["QMC Coordination Request"], written := .any, fact := "it serves to manage the configuration and the reporting of QoE or RAN visible QoE measurements, one or more, at the S-NG-RAN node that asks for the modification" },
    { ie := ["S-CPAC Request"], written := .any, fact := "the SN is modified to prepare an S-CPAC" }]

/-- What the receiver does with these IEs of 9.1.2.8, or does not do. -/
def sNodeModificationRequiredDuties : List ReceiverDuty := [
    { ie := ["PDU Session Resources To Be Modified List", "PDU Session Resource Modification Required Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.4.4 to the item", when := (.not (.either (.has "PDU Session Resource Modification Required Info - SN terminated") (.has "PDU Session Resource Modification Required Info - MN terminated"))) },
    { ie := ["Available fast MCG recovery via SRB3"], deed := "uses the IE", yes := false },
    { ie := ["Release fast MCG recovery via SRB3"], deed := "uses the IE", yes := false },
    { ie := ["CPAC Information Required", "Candidate PSCell List"], deed := "uses the IE", when := (.has "Candidate PSCell with Other Information List"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def sNodeModificationRequiredExample : MessageSent "S-NODE MODIFICATION REQUIRED" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "CG-Config" []], group "CPAC Information Required" [list "Candidate PSCell List" [[num "PSCell ID" 7]]]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender is the candidate SN" },
    { what := "the sender asks for a modification of its resources for this UE" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.9 S-NODE MODIFICATION CONFIRM -/

/-- The table of 9.1.2.9. -/
def sNodeModificationConfirmTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  .list "PDU sessions Admitted To Be Modified List" .optional (some .ignore) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    may_ "PDU Session Resource Modification Confirm Info - SN terminated" (.elsewhere "38.423 9.2.1.21"),
    may_ "PDU Session Resource Modification Confirm Info - MN terminated" (.elsewhere "38.423 9.2.1.23")],
  .group "PDU sessions Released List" .optional (some .ignore) [
    may_ "PDU sessions released List - SN terminated" (.elsewhere "38.423 9.2.1.25"),
    may_ "PDU sessions released List - MN terminated" (.elsewhere "38.423 9.2.1.27")],
  may_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none) (some .ignore),
  may_ "Additional DRB IDs" (.elsewhere "38.423 9.2.1.29") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "MR-DC Resource Coordination Information" (.elsewhere "38.423 9.2.2.33") (some .ignore),
  may_ "QMC Coordination Response" (.elsewhere "38.423 9.2.3.198") (some .ignore),
  .group "LTM Candidate PSCell Information Update Confirm" .optional (some .ignore) [
    may_ "LTM Candidate PSCell Prepared List" (.elsewhere "38.423 9.2.3.243"),
    may_ "CSI Resource Configuration" (.elsewhere "38.423 9.2.3.223"),
    may_ "LTM Configuration ID Mapping List" (.elsewhere "38.423 9.2.3.221")]]⟩

/-- What these IEs of 9.1.2.9 have in them. -/
def sNodeModificationConfirmContents : List Content := [
    { ie := ["M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["RRCReconfigurationComplete of TS 38.331", "RRCConnectionReconfigurationComplete of TS 36.331"]) }]

/-- What the message of 9.1.2.9, and the values of its IEs, say. -/
def sNodeModificationConfirmMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the modification has succeeded" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Additional DRB IDs"], written := .any, fact := "the S-NG-RAN node may use these further DRB IDs for SN-terminated bearers" },
    { ie := ["MR-DC Resource Coordination Information"], written := .any, fact := "it serves to coordinate how the M-NG-RAN node and the S-NG-RAN node use their resources" },
    { ie := ["QMC Coordination Response"], written := .any, fact := "this is the answer to the request for QMC coordination" }]

/-- What the receiver does with these IEs of 9.1.2.9, or does not do. -/
def sNodeModificationConfirmDuties : List ReceiverDuty := [
    { ie := ["PDU sessions Admitted To Be Modified List", "PDU Session Resource Modification Confirm Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.4.4 to the item", when := (.not (.either (.has "PDU Session Resource Modification Confirm Info - SN terminated") (.has "PDU Session Resource Modification Confirm Info - MN terminated"))) }]

/-- An example of this message, with what its sender knows. -/
def sNodeModificationConfirmExample : MessageSent "S-NODE MODIFICATION CONFIRM" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "RRCReconfigurationComplete of TS 38.331" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the modification has succeeded" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.10 S-NODE MODIFICATION REFUSE -/

/-- The table of 9.1.2.10. -/
def sNodeModificationRefuseTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none) (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What these IEs of 9.1.2.10 have in them.
Differs: FiveG.Xnap.sNodeAdditionRequestContents, FiveG.Xnap.sNodeModificationRequestContents, FiveG.Xnap.sNodeReleaseRequestContents, of another clause: a correction of one leaves the other -/
def sNodeModificationRefuseContents : List Content := [
    { ie := ["M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["CG-ConfigInfo"]) }]

/-- What the message of 9.1.2.10, and the values of its IEs, say. -/
def sNodeModificationRefuseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the modification of the S-NG-RAN node, which this node initiated, has failed" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def sNodeModificationRefuseExample : MessageSent "S-NODE MODIFICATION REFUSE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "CG-ConfigInfo" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the modification of the S-NG-RAN node, which this node initiated, has failed" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

end FiveG.Xnap
