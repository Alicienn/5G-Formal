import FiveG.Xnap.Events

/-! XnAP, change and release of the S-NG-RAN node, counter check and RRC transfer: the tables of 38.423 9.1.2.11 to 9.1.2.20, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.2.11 S-NODE CHANGE REQUIRED -/

/-- The table of 9.1.2.11. -/
def sNodeChangeRequiredTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Target S-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  .list "PDU Session SN Change Required List" .optional (some .ignore) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    may_ "PDU Session Resource Change Required Info - SN terminated" (.elsewhere "38.423 9.2.1.18")],
  must_ "S-NG-RAN node to M-NG-RAN node Container" (.octets none) (some .reject),
  may_ "SCG UE History Information" (.elsewhere "38.423 9.2.3.151") (some .ignore),
  may_ "SN Mobility Information" (.bits 32 32) (some .ignore),
  may_ "Source PSCell ID" (.elsewhere "38.423 9.2.2.27") (some .ignore),
  .group "Conditional PSCell Change Information Required" .optional (some .ignore) [
    .list "Multiple Target S-NG-RAN Node List" .mandatory none "" none 1 8 [
      must_ "Target S-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3"),
      must_ "CPC Indicator" (.words ["CPC-initiation", "CPC-modification", "CPC-cancellation"]),
      must_ "Maximum Number of PSCells To Prepare" (.integer [(1, 8)]),
      may_ "Estimated Arrival Probability" (.integer [(1, 100)]),
      must_ "S-NG-RAN node to M-NG-RAN node Container" (.octets none)],
    may_ "S-CPAC Request" (.words ["initiation"]) (some .reject)],
  may_ "Source SN to Target SN QMC Information" (.elsewhere "38.423 9.2.3.156") (some .ignore),
  .group "LTM Candidate PSCell Change Information Required" .optional (some .reject) [
    must_ "LTM Request Indication" (.words ["request"]),
    .list "Multiple S-NG-RAN Node List" .mandatory none "" none 1 8 [
      must_ "S-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3"),
      must_ "Maximum Number of PSCells To Prepare" (.integer [(1, 8)]),
      must_ "S-NG-RAN node to M-NG-RAN node Container" (.octets none),
      may_ "Suggested LTM Candidate PSCell List" (.elsewhere "38.423 9.2.3.242")],
    may_ "CSI Resource Configuration" (.elsewhere "38.423 9.2.3.223"),
    may_ "LTM Configuration ID Mapping List" (.elsewhere "38.423 9.2.3.221")]]⟩

/-- What these IEs of 9.1.2.11 have in them. -/
def sNodeChangeRequiredContents : List Content := [
    { ie := ["S-NG-RAN node to M-NG-RAN node Container"], held := (.holds ["CG-Config"]) },
    { ie := ["Conditional PSCell Change Information Required", "Multiple Target S-NG-RAN Node List", "S-NG-RAN node to M-NG-RAN node Container"], held := (.holds ["CG-Config"]) },
    { ie := ["LTM Candidate PSCell Change Information Required", "Multiple S-NG-RAN Node List", "S-NG-RAN node to M-NG-RAN node Container"], held := (.holds ["CG-Config"]) }]

/-- What the message of 9.1.2.11, and the values of its IEs, say. -/
def sNodeChangeRequiredMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender triggers a change of the S-NG-RAN node" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["SN Mobility Information"], written := .any, fact := "the S-NG-RAN node gives it about a PSCell change, so that the conditions of a wrong PSCell change can be analysed later" },
    { ie := ["Conditional PSCell Change Information Required", "Multiple Target S-NG-RAN Node List", "Maximum Number of PSCells To Prepare"], written := .any, fact := "the target SN may prepare at most this number of PSCells" },
    { ie := ["Conditional PSCell Change Information Required", "Multiple Target S-NG-RAN Node List", "Estimated Arrival Probability"], written := .any, fact := "this is the probability that the UE arrives at the candidate target SN" },
    { ie := ["Conditional PSCell Change Information Required", "S-CPAC Request"], written := .any, fact := "the SN is changed to prepare an S-CPAC" },
    { ie := ["Source SN to Target SN QMC Information"], written := .any, fact := "this QMC configuration information concerns the S-NG-RAN node and is to be forwarded to the target S-NG-RAN node" },
    { ie := ["LTM Candidate PSCell Change Information Required", "Multiple S-NG-RAN Node List", "Maximum Number of PSCells To Prepare"], written := .any, fact := "the candidate SN may prepare at most this number of PSCells" }]

/-- What the receiver does with these IEs of 9.1.2.11, or does not do. -/
def sNodeChangeRequiredDuties : List ReceiverDuty := [
    { ie := ["Target S-NG-RAN node ID"], deed := "uses the IE", when := (.either (.has "Conditional PSCell Change Information Required") (.has "LTM Candidate PSCell Change Information Required")), yes := false },
    { ie := ["PDU Session SN Change Required List", "PDU Session Resource Change Required Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.5.4 to the item", when := (.not (.has "PDU Session Resource Change Required Info - SN terminated")) },
    { ie := ["S-NG-RAN node to M-NG-RAN node Container"], deed := "uses the IE", when := (.either (.has "Conditional PSCell Change Information Required") (.has "LTM Candidate PSCell Change Information Required")), yes := false }]

/-- An example of this message, with what its sender knows. -/
def sNodeChangeRequiredExample : MessageSent "S-NODE CHANGE REQUIRED" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Target S-NG-RAN node ID" 7, num "Cause" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "CG-Config" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender triggers a change of the S-NG-RAN node" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.12 S-NODE CHANGE CONFIRM -/

/-- The table of 9.1.2.12. -/
def sNodeChangeConfirmTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  .list "PDU Session SN Change Confirm List" .optional (some .ignore) "" none 1 256 [
    must_ "PDU Session ID" (.elsewhere "38.423 9.2.3.18"),
    may_ "PDU Session Resource Change Confirm Info - SN terminated" (.elsewhere "38.423 9.2.1.19"),
    .list "Additional List of PDU Session Resource Change Confirm Info - SN Terminated" .optional (some .ignore) "" none 1 7 [
      must_ "PDU Session Resource Change Confirm Info - SN terminated" (.elsewhere "38.423 9.2.1.19")]],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  .group "Conditional PSCell Change Information Confirm" .optional (some .ignore) [
    .list "Multiple Target S-NG-RAN Node List" .mandatory none "" none 1 8 [
      must_ "Target S-NG-RAN node ID" (.elsewhere "38.423 9.2.2.3"),
      .list "Candidate PSCell List" .mandatory none "" none 1 8 [
        must_ "PSCell ID" (.elsewhere "38.423 9.2.2.7")],
      may_ "CPAC Preparation Type" (.words ["s-cpac"]) (some .ignore)]],
  may_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none) (some .ignore),
  .group "LTM Candidate PSCell Change Information Confirm" .optional (some .ignore) [
    may_ "LTM SCG Security Configuration" (.elsewhere "38.423 9.2.3.241")]]⟩

/-- When these IEs of 9.1.2.12 are there, and that they are not there otherwise. -/
def sNodeChangeConfirmConditions : List PresenceCondition := [
    { ie := ["PDU Session SN Change Confirm List", "Additional List of PDU Session Resource Change Confirm Info - SN Terminated"], when := (.fact "several candidate target SNs are prepared, in an inter-SN CPC or an inter-SN SCG LTM that the SN initiated"), whenever := false }]

/-- What these IEs of 9.1.2.12 have in them. -/
def sNodeChangeConfirmContents : List Content := [
    { ie := ["M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["RRCReconfigurationComplete of TS 38.331"]) }]

/-- What the message of 9.1.2.12, and the values of its IEs, say. -/
def sNodeChangeConfirmMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the preparation of the change of the S-NG-RAN node, which this node initiated, has succeeded" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- What the receiver does with these IEs of 9.1.2.12, or does not do. -/
def sNodeChangeConfirmDuties : List ReceiverDuty := [
    { ie := ["PDU Session SN Change Confirm List", "PDU Session Resource Change Confirm Info - SN terminated"], deed := "applies the abnormal conditions of 8.3.5.4 to the item", when := (.not (.has "PDU Session Resource Change Confirm Info - SN terminated")) }]

/-- An example of this message, with what its sender knows. -/
def sNodeChangeConfirmExample : MessageSent "S-NODE CHANGE CONFIRM" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "PDU Session SN Change Confirm List" [[num "PDU Session ID" 7, list "Additional List of PDU Session Resource Change Confirm Info - SN Terminated" [[num "PDU Session Resource Change Confirm Info - SN terminated" 7]]]], group "M-NG-RAN node to S-NG-RAN node Container" [group "RRCReconfigurationComplete of TS 38.331" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "several candidate target SNs are prepared, in an inter-SN CPC or an inter-SN SCG LTM that the SN initiated" },
    { what := "the preparation of the change of the S-NG-RAN node, which this node initiated, has succeeded" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.13 S-NODE CHANGE REFUSE -/

/-- The table of 9.1.2.13.
Differs: FiveG.Xnap.sNodeModificationRequestRejectTable, of another clause: a correction of one leaves the other -/
def sNodeChangeRefuseTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.2.13, and the values of its IEs, say. -/
def sNodeChangeRefuseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the preparation of the change of the S-NG-RAN node, which this node initiated, has failed" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def sNodeChangeRefuseExample : MessageSent "S-NODE CHANGE REFUSE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the preparation of the change of the S-NG-RAN node, which this node initiated, has failed" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.14 S-NODE RELEASE REQUEST -/

/-- The table of 9.1.2.14. -/
def sNodeReleaseRequestTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "PDU Session Resources To Be Released List" (.elsewhere "38.423 9.2.1.26") (some .ignore),
  may_ "UE Context Kept Indicator" (.elsewhere "38.423 9.2.3.68") (some .ignore),
  may_ "M-NG-RAN node to S-NG-RAN node Container" (.octets none) (some .ignore),
  may_ "DRBs transferred to MN" (.elsewhere "38.423 9.2.1.29") (some .ignore),
  may_ "SCG UE History Information" (.elsewhere "38.423 9.2.3.151") (some .ignore)]⟩

/-- What these IEs of 9.1.2.14 have in them.
Differs: FiveG.Xnap.sNodeAdditionRequestContents, FiveG.Xnap.sNodeModificationRequestContents, FiveG.Xnap.sNodeModificationRefuseContents, of another clause: a correction of one leaves the other -/
def sNodeReleaseRequestContents : List Content := [
    { ie := ["M-NG-RAN node to S-NG-RAN node Container"], held := (.holds ["CG-ConfigInfo"]) }]

/-- What the message of 9.1.2.14, and the values of its IEs, say. -/
def sNodeReleaseRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for resources to be released" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["DRBs transferred to MN"], written := .any, fact := "the target M-NG-RAN node has reconfigured these DRBs as MN-terminated bearers" }]

/-- An example of this message, with what its sender knows. -/
def sNodeReleaseRequestExample : MessageSent "S-NODE RELEASE REQUEST" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "M-NG-RAN node to S-NG-RAN node Container" [group "CG-ConfigInfo" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the sender asks for resources to be released" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.15 S-NODE RELEASE REQUEST ACKNOWLEDGE -/

/-- The table of 9.1.2.15. -/
def sNodeReleaseRequestAcknowledgeTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .group "PDU sessions To Be Released List" .optional (some .ignore) [
    may_ "PDU Session Resources To Be Released List - SN terminated" (.elsewhere "38.423 9.2.1.24")],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "SCG UE History Information" (.elsewhere "38.423 9.2.3.151") (some .ignore),
  may_ "SN Mobility Information" (.bits 32 32) (some .ignore)]⟩

/-- What the message of 9.1.2.15, and the values of its IEs, say. -/
def sNodeReleaseRequestAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender confirms the request to release its resources" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["SN Mobility Information"], written := .any, fact := "the target SN gives it about a PSCell change, so that the conditions of a wrong PSCell change can be analysed later" }]

/-- An example of this message, with what its sender knows. -/
def sNodeReleaseRequestAcknowledgeExample : MessageSent "S-NODE RELEASE REQUEST ACKNOWLEDGE" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender confirms the request to release its resources" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.16 S-NODE RELEASE REJECT -/

/-- The table of 9.1.2.16. -/
def sNodeReleaseRejectTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  may_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.2.16, and the values of its IEs, say. -/
def sNodeReleaseRejectMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender rejects the request to release its resources" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def sNodeReleaseRejectExample : MessageSent "S-NODE RELEASE REJECT" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the sender rejects the request to release its resources" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.17 S-NODE RELEASE REQUIRED -/

/-- The table of 9.1.2.17. -/
def sNodeReleaseRequiredTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .group "PDU sessions To Be Released" .optional (some .ignore) [
    may_ "PDU Session Resources to be released List - SN terminated" (.elsewhere "38.423 9.2.1.24")],
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "S-NG-RAN node to M-NG-RAN node Container" (.octets none) (some .ignore),
  may_ "SCG UE History Information" (.elsewhere "38.423 9.2.3.151") (some .ignore),
  may_ "PDU Sessions List To Be Released - UPError" (.elsewhere "38.423 9.2.1.41") (some .ignore)]⟩

/-- What these IEs of 9.1.2.17 have in them. -/
def sNodeReleaseRequiredContents : List Content := [
    { ie := ["S-NG-RAN node to M-NG-RAN node Container"], held := (.holds ["CG-Config"]) }]

/-- What the message of 9.1.2.17, and the values of its IEs, say. -/
def sNodeReleaseRequiredMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for the release of all the resources of this UE at the S-NG-RAN node" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def sNodeReleaseRequiredExample : MessageSent "S-NODE RELEASE REQUIRED" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, num "Cause" 7, group "S-NG-RAN node to M-NG-RAN node Container" [group "CG-Config" []]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the sender asks for the release of all the resources of this UE at the S-NG-RAN node" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.18 S-NODE RELEASE CONFIRM -/

/-- The table of 9.1.2.18. -/
def sNodeReleaseConfirmTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  .group "PDU Session Resources Released" .optional (some .ignore) [
    may_ "PDU sessions released List - SN terminated" (.elsewhere "38.423 9.2.1.25")],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "SCG UE History Information" (.elsewhere "38.423 9.2.3.151") (some .ignore)]⟩

/-- What the message of 9.1.2.18, and the values of its IEs, say. -/
def sNodeReleaseConfirmMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender confirms the release of all the resources of this UE at the S-NG-RAN node" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def sNodeReleaseConfirmExample : MessageSent "S-NODE RELEASE CONFIRM" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the sender confirms the release of all the resources of this UE at the S-NG-RAN node" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.19 S-NODE COUNTER CHECK REQUEST -/

/-- The table of 9.1.2.19. -/
def sNodeCounterCheckRequestTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  .list "Bearers Subject to Counter Check List" .mandatory (some .ignore) "" none 1 32 [
    must_ "DRB ID" (.elsewhere "38.423 9.2.3.33"),
    must_ "UL COUNT" (.integer [(0, 4294967295)]),
    must_ "DL COUNT" (.integer [(0, 4294967295)])]]⟩

/-- What the message of 9.1.2.19, and the values of its IEs, say. -/
def sNodeCounterCheckRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks to verify the PDCP COUNTs of SN-terminated bearers established in the S-NG-RAN node" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node allocated this ID" },
    { ie := ["Bearers Subject to Counter Check List", "UL COUNT"], written := .any, fact := "this is the value of the UL COUNT of the DRB" },
    { ie := ["Bearers Subject to Counter Check List", "DL COUNT"], written := .any, fact := "this is the value of the DL COUNT of the DRB" }]

/-- An example of this message, with what its sender knows. -/
def sNodeCounterCheckRequestExample : MessageSent "S-NODE COUNTER CHECK REQUEST" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, list "Bearers Subject to Counter Check List" [[num "DRB ID" 7, num "UL COUNT" 1, num "DL COUNT" 1]]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .ignore), ("S-NG-RAN node UE XnAP ID", .ignore)]
  facts := [
    { what := "the sender asks to verify the PDCP COUNTs of SN-terminated bearers established in the S-NG-RAN node" },
    { what := "the M-NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

/-! ## 9.1.2.20 RRC TRANSFER -/

/-- The table of 9.1.2.20. -/
def rrcTransferTable : Table := ⟨.reject, [
  must_ "M-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  must_ "S-NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .reject),
  .group "Split SRB" .optional (some .reject) [
    may_ "RRC Container" (.octets none),
    must_ "SRB Type" (.words ["srb1", "srb2"]),
    may_ "Delivery Status" (.elsewhere "38.423 9.2.3.45")],
  .group "UE Report" .optional (some .reject) [
    must_ "RRC Container" (.octets none)],
  .group "Fast MCG Recovery via SRB3 from SN to MN" .optional (some .ignore) [
    must_ "RRC Container" (.octets none)],
  .group "Fast MCG Recovery via SRB3 from MN to SN" .optional (some .ignore) [
    must_ "RRC Container" (.octets none)],
  .group "SDT SRB between New NG-RAN node and Old NG-RAN node" .optional (some .ignore) [
    must_ "RRC Container" (.octets none),
    must_ "SRB ID" (.elsewhere "38.423 9.2.3.165")],
  .group "QoE Measurement Results" .optional (some .ignore) [
    must_ "QoE Reference" (.octets (some (6, 6))),
    may_ "RRC Container for RAN Visible QoE Report" (.octets none),
    may_ "RRC Container for QoE Report" (.octets none),
    may_ "Application Layer Session Status" (.words ["started", "stopped"])]]⟩

/-- What these IEs of 9.1.2.20 have in them. -/
def rrcTransferContents : List Content := [
    { ie := ["Split SRB", "RRC Container"], held := (.holds ["PDCP-C PDU with an RRC message of TS 38.331", "PDCP-C PDU with an RRC message of TS 36.331"]) },
    { ie := ["UE Report", "RRC Container"], held := (.holds ["MeasurementReport in a UL-DCCH-Message of TS 38.331", "RRCReconfigurationComplete in a UL-DCCH-Message of TS 38.331", "FailureInformation in a UL-DCCH-Message of TS 38.331", "UEAssistanceInformation in a UL-DCCH-Message of TS 38.331"]), when := (.fact "this is NGEN-DC") },
    { ie := ["UE Report", "RRC Container"], held := (.holds ["MeasurementReport in a UL-DCCH-Message of TS 38.331", "RRCReconfigurationComplete in a UL-DCCH-Message of TS 38.331", "FailureInformation in a UL-DCCH-Message of TS 38.331", "UEAssistanceInformation in a UL-DCCH-Message of TS 38.331", "IABOtherInformation in a UL-DCCH-Message of TS 38.331"]), when := (.fact "this is NR-DC") },
    { ie := ["UE Report", "RRC Container"], held := (.holds ["MeasurementReport in a UL-DCCH-Message of TS 36.331"]), when := (.fact "this is NE-DC") },
    { ie := ["Fast MCG Recovery via SRB3 from SN to MN", "RRC Container"], held := (.holds ["MCGFailureInformation in a UL-DCCH-Message of TS 38.331"]), when := (.fact "this is NR-DC") },
    { ie := ["Fast MCG Recovery via SRB3 from SN to MN", "RRC Container"], held := (.holds ["MCGFailureInformation in a UL-DCCH-Message of TS 36.331"]), when := (.fact "this is NGEN-DC") },
    { ie := ["Fast MCG Recovery via SRB3 from MN to SN", "RRC Container"], held := (.holds ["RRCReconfiguration in a DL-DCCH-Message of TS 38.331", "RRCRelease in a DL-DCCH-Message of TS 38.331", "MobilityFromNRCommand in a DL-DCCH-Message of TS 38.331"]), when := (.fact "this is NR-DC") },
    { ie := ["Fast MCG Recovery via SRB3 from MN to SN", "RRC Container"], held := (.holds ["RRCConnectionReconfiguration in a DL-DCCH-Message of TS 36.331", "RRCConnectionRelease in a DL-DCCH-Message of TS 36.331", "MobilityFromEUTRACommand in a DL-DCCH-Message of TS 36.331"]), when := (.fact "this is NGEN-DC") },
    { ie := ["SDT SRB between New NG-RAN node and Old NG-RAN node", "RRC Container"], held := (.holds ["PDCP-C PDU with an RRC message of TS 38.331"]) },
    { ie := ["SDT SRB between New NG-RAN node and Old NG-RAN node", "SRB ID"], held := (.oneOf [.number 2]) },
    { ie := ["QoE Measurement Results", "RRC Container for RAN Visible QoE Report"], held := (.holds ["RAN-VisibleMeasurements"]) },
    { ie := ["QoE Measurement Results", "RRC Container for QoE Report"], held := (.holds ["measReportAppLayerContainer"]) }]

/-- What the message of 9.1.2.20, and the values of its IEs, say. -/
def rrcTransferMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the message carries an RRC message, or reports to the M-NG-RAN node whether the DL RRC messages are delivered, or forwards QoE measurement results, RAN visible or not, that the UE gave" },
    { ie := ["SDT SRB between New NG-RAN node and Old NG-RAN node"], written := .any, fact := "this is an SDT with RACH and without relocation of the UE context" },
    { ie := ["M-NG-RAN node UE XnAP ID"], written := .any, fact := "the M-NG-RAN node or the new NG-RAN node allocated this ID" },
    { ie := ["S-NG-RAN node UE XnAP ID"], written := .any, fact := "the S-NG-RAN node or the old NG-RAN node allocated this ID" },
    { ie := ["Split SRB", "RRC Container"], written := .any, fact := "the PDCP-C PDU is ciphered with the key of the M-NG-RAN node" },
    { ie := ["Split SRB", "SRB Type"], written := .any, fact := "this is the type of SRB to use" },
    { ie := ["Split SRB", "Delivery Status"], written := .any, fact := "this is the status of the delivery of DL RRC messages on the split SRB" },
    { ie := ["QoE Measurement Results", "QoE Reference"], written := .any, fact := "it is the QoE Reference of TS 28.405: the MCC and the MNC of the PLMN of the management system, which came with the request to activate the QMC, then a QMC ID of 3 octets" },
    { ie := ["QoE Measurement Results", "Application Layer Session Status"], written := .any, fact := "it corresponds to the appLayerSessionStatus of the MeasurementReportAppLayer of TS 38.331" }]

/-- What the receiver does with these IEs of 9.1.2.20, or does not do. -/
def rrcTransferDuties : List ReceiverDuty := [
    { ie := ["SDT SRB between New NG-RAN node and Old NG-RAN node", "SRB ID"], deed := "uses the IE though its value is not 2", yes := false }]

/-- An example of this message, with what its sender knows. -/
def rrcTransferExample : MessageSent "RRC TRANSFER" where
  ies := [num "M-NG-RAN node UE XnAP ID" 7, num "S-NG-RAN node UE XnAP ID" 7, group "Split SRB" [group "RRC Container" [group "PDCP-C PDU with an RRC message of TS 38.331" []], word "SRB Type" "srb1"]]
  criticality := [("Message Type", .reject), ("M-NG-RAN node UE XnAP ID", .reject), ("S-NG-RAN node UE XnAP ID", .reject)]
  facts := [
    { what := "the message carries an RRC message, or reports to the M-NG-RAN node whether the DL RRC messages are delivered, or forwards QoE measurement results, RAN visible or not, that the UE gave" },
    { what := "the M-NG-RAN node or the new NG-RAN node allocated this ID", ie := ["M-NG-RAN node UE XnAP ID"] }]

end FiveG.Xnap
