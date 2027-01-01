import FiveG.F1ap.Statements

/-! F1AP, IAB: the tables of 38.473 9.2.9.1 to 9.2.9.11, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.9.1 BAP MAPPING CONFIGURATION -/

/-- The table of 9.2.9.1. -/
def bapMappingConfigurationTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "BH Routing Information Added List" .optional (some .ignore) "BH Routing Information Added List Item" (some .ignore) 1 1024 [
    must_ "BAP Routing ID" (.elsewhere "38.473 9.3.1.110"),
    must_ "Next-Hop BAP Address" (.elsewhere "38.473 9.3.1.111"),
    may_ "Non-F1-Terminating IAB-donor Topology Indicator" (.words ["true"]) (some .ignore)],
  .list "BH Routing Information Removed List" .optional (some .ignore) "BH Routing Information Removed List Item" (some .ignore) 1 1024 [
    must_ "BAP Routing ID" (.elsewhere "38.473 9.3.1.110")],
  may_ "Traffic Mapping Information" (.elsewhere "38.473 9.3.1.95") (some .ignore),
  may_ "Buffer Size Threshold" (.integer [(0, 16777215)]) (some .ignore),
  .list "BAP Header Rewriting Added List" .optional (some .ignore) "BAP Header Rewriting Added List Item" (some .ignore) 1 1024 [
    must_ "Ingress BAP Routing ID" (.elsewhere "38.473 9.3.1.110"),
    must_ "Egress BAP Routing ID" (.elsewhere "38.473 9.3.1.110"),
    may_ "Non-F1-terminating IAB-donor Topology Indicator" (.words ["true"])],
  may_ "Re-routing Enable Indicator" (.words ["true", "false"]) (some .ignore),
  .list "BAP Header Rewriting Removed List" .optional (some .ignore) "BAP Header Rewriting Removed List Item" (some .ignore) 1 1024 [
    must_ "Ingress BAP Routing ID" (.elsewhere "38.473 9.3.1.110")]]⟩

/-- What the sender of 9.2.9.1 says. -/
def bapMappingConfigurationMeanings : List MessageMeaning := [
    { ie := ["BH Routing Information Added List", "Next-Hop BAP Address"], written := .any, fact := "the next hop, an IAB-node or an IAB-donor-DU, has this BAP address" },
    { ie := ["BH Routing Information Added List", "Non-F1-Terminating IAB-donor Topology Indicator"], written := (.word "true"), fact := "the routing entry applies to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end" },
    { ie := ["Buffer Size Threshold"], written := .any, fact := "it is the buffer size, in kilobytes, for the local rerouting of DL that hop-by-hop flow control feedback triggers" },
    { ie := ["BAP Header Rewriting Added List", "Non-F1-terminating IAB-donor Topology Indicator"], written := (.word "true"), fact := "the egress BAP Routing ID of the entry belongs to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end" }]

/-- An example of this message, with what its sender knows. -/
def bapMappingConfigurationExample : MessageSent "BAP MAPPING CONFIGURATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "BH Routing Information Added List" [[num "BAP Routing ID" 7, num "Next-Hop BAP Address" 7, word "Non-F1-Terminating IAB-donor Topology Indicator" "true"]], num "Buffer Size Threshold" 1, list "BAP Header Rewriting Added List" [[num "Ingress BAP Routing ID" 7, num "Egress BAP Routing ID" 7, word "Non-F1-terminating IAB-donor Topology Indicator" "true"]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("BH Routing Information Added List", .ignore)]
  facts := [
    { what := "the next hop, an IAB-node or an IAB-donor-DU, has this BAP address", ie := ["BH Routing Information Added List", "Next-Hop BAP Address"], place := [1] },
    { what := "the routing entry applies to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BH Routing Information Added List", "Non-F1-Terminating IAB-donor Topology Indicator"], place := [1] },
    { what := "it is the buffer size, in kilobytes, for the local rerouting of DL that hop-by-hop flow control feedback triggers", ie := ["Buffer Size Threshold"] },
    { what := "the egress BAP Routing ID of the entry belongs to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BAP Header Rewriting Added List", "Non-F1-terminating IAB-donor Topology Indicator"], place := [1] }]

/-! ## 9.2.9.2 BAP MAPPING CONFIGURATION ACKNOWLEDGE -/

/-- The table of 9.2.9.2.
Differs: FiveG.F1ap.f1RemovalResponseTable, FiveG.F1ap.multicastCommonConfigurationResponseTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def bapMappingConfigurationAcknowledgeTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def bapMappingConfigurationAcknowledgeExample : MessageSent "BAP MAPPING CONFIGURATION ACKNOWLEDGE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Criticality Diagnostics", .ignore)]

/-! ## 9.2.9.2A BAP MAPPING CONFIGURATION FAILURE -/

/-- The table of 9.2.9.2A. -/
def bapMappingConfigurationFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Time to wait" (.elsewhere "38.473 9.3.1.13") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.9.2A says. -/
def bapMappingConfigurationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the BAP mapping configuration has failed" }]

/-- An example of this message, with what its sender knows. -/
def bapMappingConfigurationFailureExample : MessageSent "BAP MAPPING CONFIGURATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the BAP mapping configuration has failed" }]

/-! ## 9.2.9.3 GNB-DU RESOURCE CONFIGURATION -/

/-- The table of 9.2.9.3. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/22, 38.473/26 in problems.json. -/
def gnbDuResourceConfigurationTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "Activated Cells to Be Updated List" .optional (some .reject) "Activated Cells To Be Updated List Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "IAB-DU Cell Resource Configuration-Mode-Info" (.elsewhere "38.473 9.3.1.279")],
  .list "Child-Nodes List" .optional (some .reject) "Child-Nodes List Item" none 1 1024 [
    must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
    must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5"),
    .list "Child-Node Cells List" .optional none "Child-Node Cells List Item" none 1 1024 [
      must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
      may_ "IAB-DU Cell Resource Configuration-Mode-Info" (.elsewhere "38.473 9.3.1.279"),
      may_ "IAB STC Info" (.elsewhere "38.473 9.3.1.109"),
      may_ "RACH Config Common" (.octets none),
      may_ "RACH Config Common IAB" (.octets none),
      may_ "CSI-RS Configuration" (.octets none),
      may_ "SR Configuration" (.octets none),
      may_ "PDCCH Configuration SIB1" (.octets none),
      may_ "SCS Common" (.octets none),
      may_ "Multiplexing Info" (.elsewhere "38.473 9.3.1.108")]],
  .list "Neighbour-Node Cells List" .optional (some .reject) "Neighbour-Node Cells List Item" none 1 1024 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
    may_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5"),
    may_ "Peer Parent-Node Indicator" (.words ["true"]),
    may_ "IAB-DU Cell Resource Configuration-Mode-Info" (.elsewhere "38.473 9.3.1.279"),
    may_ "IAB STC Info" (.elsewhere "38.473 9.3.1.109"),
    may_ "RACH Config Common" (.octets none),
    may_ "RACH Config Common IAB" (.octets none),
    may_ "CSI-RS Configuration" (.octets none),
    may_ "SR Configuration" (.octets none),
    may_ "PDCCH Configuration SIB1" (.octets none),
    may_ "SCS Common" (.octets none)],
  .list "Serving Cells List" .optional (some .reject) "Serving Cells List Item" none 1 32 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    .choice "IAB-MT Cell NA Resource Configuration-Mode-Info" .optional none [
      .group "FDD" .alternative none [
        .group "FDD Info" .mandatory none [
          must_ "gNB-DU Cell NA Resource Configuration-FDD-UL" (.elsewhere "38.473 9.3.1.107"),
          must_ "gNB-DU Cell NA Resource Configuration-FDD-DL" (.elsewhere "38.473 9.3.1.107"),
          may_ "UL Frequency Info" (.elsewhere "38.473 9.3.1.17"),
          may_ "UL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
          may_ "UL Carrier List" (.elsewhere "38.473 9.3.1.137"),
          may_ "DL Frequency Info" (.elsewhere "38.473 9.3.1.17"),
          may_ "DL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
          may_ "DL Carrier List" (.elsewhere "38.473 9.3.1.137")]],
      .group "TDD" .alternative none [
        .group "TDD Info" .mandatory none [
          must_ "gNB-DU Cell NA Resource Configuration-TDD" (.elsewhere "38.473 9.3.1.107"),
          may_ "NR Frequency Info" (.elsewhere "38.473 9.3.1.17"),
          may_ "Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
          may_ "Carrier List" (.elsewhere "38.473 9.3.1.137")]]]]]⟩

/-- What these IEs of 9.2.9.3 have in them. -/
def gnbDuResourceConfigurationContents : List Content := [
    { ie := ["Child-Nodes List", "Child-Node Cells List", "RACH Config Common"], held := (.holds ["rach-ConfigCommon"]) },
    { ie := ["Child-Nodes List", "Child-Node Cells List", "RACH Config Common IAB"], held := (.holds ["rach-ConfigCommonIAB"]) },
    { ie := ["Child-Nodes List", "Child-Node Cells List", "CSI-RS Configuration"], held := (.holds ["NZP-CSI-RS-Resource"]) },
    { ie := ["Child-Nodes List", "Child-Node Cells List", "SR Configuration"], held := (.holds ["SchedulingRequestResourceConfig"]) },
    { ie := ["Child-Nodes List", "Child-Node Cells List", "PDCCH Configuration SIB1"], held := (.holds ["PDCCH-ConfigSIB1"]) },
    { ie := ["Child-Nodes List", "Child-Node Cells List", "SCS Common"], held := (.holds ["subCarrierSpacingCommon"]) },
    { ie := ["Neighbour-Node Cells List", "RACH Config Common"], held := (.holds ["rach-ConfigCommon"]) },
    { ie := ["Neighbour-Node Cells List", "RACH Config Common IAB"], held := (.holds ["rach-ConfigCommonIAB"]) },
    { ie := ["Neighbour-Node Cells List", "CSI-RS Configuration"], held := (.holds ["NZP-CSI-RS-Resource"]) },
    { ie := ["Neighbour-Node Cells List", "SR Configuration"], held := (.holds ["SchedulingRequestResourceConfig"]) },
    { ie := ["Neighbour-Node Cells List", "PDCCH Configuration SIB1"], held := (.holds ["PDCCH-ConfigSIB1"]) },
    { ie := ["Neighbour-Node Cells List", "SCS Common"], held := (.holds ["subCarrierSpacingCommon"]) }]

/-- What the sender of 9.2.9.3 says. -/
def gnbDuResourceConfigurationMeanings : List MessageMeaning := [
    { ie := ["Activated Cells to Be Updated List"], written := .any, fact := "these are activated cells that the IAB-DU or the IAB-donor-DU serves and whose resource configuration is updated" },
    { ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], written := .any, fact := "for FDD, it has nothing but the gNB-DU Cell Resource Configuration-FDD-UL and the gNB-DU Cell Resource Configuration-FDD-DL" },
    { ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], written := .any, fact := "for TDD, it has nothing but the gNB-DU Cell Resource Configuration-TDD" },
    { ie := ["Child-Nodes List"], written := .any, fact := "these are child IAB-nodes that the IAB-DU or the IAB-donor-DU serves" },
    { ie := ["Child-Nodes List", "gNB-CU UE F1AP ID"], written := .any, fact := "it identifies the IAB-MT of a descendant node at the IAB-donor-CU" },
    { ie := ["Child-Nodes List", "gNB-DU UE F1AP ID"], written := .any, fact := "it identifies the IAB-MT of a child node at an IAB-DU or an IAB-donor-DU" },
    { ie := ["Child-Nodes List", "Child-Node Cells List"], written := .any, fact := "these are cells that the IAB-DU of the child node serves and whose resource configuration is updated" },
    { ie := ["Child-Nodes List", "Child-Node Cells List", "IAB STC Info"], written := .any, fact := "it is the STC configuration of the cell of the IAB-DU of the child node" },
    { ie := ["Child-Nodes List", "Child-Node Cells List", "Multiplexing Info"], written := .any, fact := "it is about the multiplexing with the cells configured for the co-located IAB-MT" },
    { ie := ["Neighbour-Node Cells List"], written := .any, fact := "these are cells of neighbour nodes" },
    { ie := ["Neighbour-Node Cells List", "gNB-CU UE F1AP ID"], written := .any, fact := "it identifies the IAB-MT of a child node at an IAB-donor-CU" },
    { ie := ["Neighbour-Node Cells List", "gNB-DU UE F1AP ID"], written := .any, fact := "it identifies the IAB-MT of a child node at an IAB-DU or an IAB-donor-DU" },
    { ie := ["Neighbour-Node Cells List", "Peer Parent-Node Indicator"], written := (.word "true"), fact := "the cell belongs to the peer parent IAB-node of the dual connected IAB-node" },
    { ie := ["Neighbour-Node Cells List", "IAB STC Info"], written := .any, fact := "it is the STC configuration of the cell of the IAB-DU of the peer parent node" },
    { ie := ["Neighbour-Node Cells List", "RACH Config Common"], written := .any, fact := "it is the common RACH configuration of the cell of the IAB-DU of the peer parent node" },
    { ie := ["Neighbour-Node Cells List", "RACH Config Common IAB"], written := .any, fact := "it is the common RACH configuration specific to IAB of the cell of the IAB-DU of the peer parent node" },
    { ie := ["Neighbour-Node Cells List", "CSI-RS Configuration"], written := .any, fact := "it is the CSI-RS configuration of the cell of the IAB-DU of the peer parent node" },
    { ie := ["Neighbour-Node Cells List", "SR Configuration"], written := .any, fact := "it is the SR configuration of the cell of the IAB-DU of the peer parent node" },
    { ie := ["Neighbour-Node Cells List", "PDCCH Configuration SIB1"], written := .any, fact := "it is the PDCCH configuration of SIB1 of the cell of the IAB-DU of the peer parent node" },
    { ie := ["Neighbour-Node Cells List", "SCS Common"], written := .any, fact := "it is the common subcarrier spacing of the cell of the IAB-DU of the peer parent node" },
    { ie := ["Serving Cells List"], written := .any, fact := "these are serving cells of the co-located IAB-MT" },
    { ie := ["Serving Cells List", "FDD", "FDD Info", "gNB-DU Cell NA Resource Configuration-FDD-UL"], written := .any, fact := "it has the NA resources, for the UL of FDD, of the cell of the parent IAB-node, for the co-located IAB-MT" },
    { ie := ["Serving Cells List", "FDD", "FDD Info", "gNB-DU Cell NA Resource Configuration-FDD-DL"], written := .any, fact := "it has the NA resources, for the DL of FDD, of the cell of the parent IAB-node, for the co-located IAB-MT" },
    { ie := ["Serving Cells List", "TDD", "TDD Info", "gNB-DU Cell NA Resource Configuration-TDD"], written := .any, fact := "it has the NA resources, for the TDD, of the cell of the parent IAB-node, for the co-located IAB-MT" }]

/-- What the receiver of 9.2.9.3 does with these IEs. -/
def gnbDuResourceConfigurationDuties : List ReceiverDuty := [
    { ie := ["Serving Cells List", "FDD", "FDD Info", "UL Transmission Bandwidth"], deed := "uses the IE", when := (.has "UL Carrier List"), yes := false },
    { ie := ["Serving Cells List", "FDD", "FDD Info", "DL Transmission Bandwidth"], deed := "uses the IE", when := (.has "DL Carrier List"), yes := false },
    { ie := ["Serving Cells List", "TDD", "TDD Info", "Transmission Bandwidth"], deed := "uses the IE", when := (.has "Carrier List"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def gnbDuResourceConfigurationExample : MessageSent "GNB-DU RESOURCE CONFIGURATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "Activated Cells to Be Updated List" [[num "NR CGI" 7, num "IAB-DU Cell Resource Configuration-Mode-Info" 7]], list "Child-Nodes List" [[num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "Child-Node Cells List" [[num "NR CGI" 7, group "RACH Config Common" [group "rach-ConfigCommon" []], group "RACH Config Common IAB" [group "rach-ConfigCommonIAB" []], group "CSI-RS Configuration" [group "NZP-CSI-RS-Resource" []]]]]], list "Serving Cells List" [[num "NR CGI" 7, group "FDD" [group "FDD Info" [num "gNB-DU Cell NA Resource Configuration-FDD-UL" 7, num "gNB-DU Cell NA Resource Configuration-FDD-DL" 7, num "UL Transmission Bandwidth" 7, num "UL Carrier List" 7, num "DL Transmission Bandwidth" 7, num "DL Carrier List" 7]]]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Activated Cells to Be Updated List", .reject)]
  facts := [
    { what := "these are activated cells that the IAB-DU or the IAB-donor-DU serves and whose resource configuration is updated", ie := ["Activated Cells to Be Updated List"] },
    { what := "for FDD, it has nothing but the gNB-DU Cell Resource Configuration-FDD-UL and the gNB-DU Cell Resource Configuration-FDD-DL", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] },
    { what := "for TDD, it has nothing but the gNB-DU Cell Resource Configuration-TDD", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] },
    { what := "these are child IAB-nodes that the IAB-DU or the IAB-donor-DU serves", ie := ["Child-Nodes List"] }]

/-! ## 9.2.9.4 GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE -/

/-- The table of 9.2.9.4.
Differs: FiveG.F1ap.f1RemovalResponseTable, FiveG.F1ap.multicastCommonConfigurationResponseTable, FiveG.F1ap.bapMappingConfigurationAcknowledgeTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def gnbDuResourceConfigurationAcknowledgeTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.9.4 says. -/
def gnbDuResourceConfigurationAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU has received a GNB-DU RESOURCE CONFIGURATION message" }]

/-- An example of this message, with what its sender knows. -/
def gnbDuResourceConfigurationAcknowledgeExample : MessageSent "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Criticality Diagnostics", .ignore)]
  facts := [
    { what := "the gNB-DU has received a GNB-DU RESOURCE CONFIGURATION message" }]

/-! ## 9.2.9.4A GNB-DU RESOURCE CONFIGURATION FAILURE -/

/-- The table of 9.2.9.4A.
Differs: FiveG.F1ap.bapMappingConfigurationFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def gnbDuResourceConfigurationFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Time to wait" (.elsewhere "38.473 9.3.1.13") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.9.4A says. -/
def gnbDuResourceConfigurationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU resource configuration has failed" }]

/-- An example of this message, with what its sender knows. -/
def gnbDuResourceConfigurationFailureExample : MessageSent "GNB-DU RESOURCE CONFIGURATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the gNB-DU resource configuration has failed" }]

/-! ## 9.2.9.5 IAB TNL ADDRESS REQUEST -/

/-- The table of 9.2.9.5. -/
def iabTnlAddressRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "IAB IPv4 Addresses Requested" (.elsewhere "38.473 9.3.1.101") (some .reject),
  .choice "IAB IPv6 Request Type" .optional (some .reject) [
    .group "IPv6 Address" .alternative none [
      must_ "IAB IPv6 Addresses Requested" (.elsewhere "38.473 9.3.1.101")],
    .group "IPv6 Prefix" .alternative none [
      must_ "IAB IPv6 Address Prefixes Requested" (.elsewhere "38.473 9.3.1.101")]],
  .list "IAB TNL Addresses To Remove List" .optional (some .reject) "IAB TNL Addresses To Remove Item" (some .reject) 1 1024 [
    must_ "IAB TNL Address" (.elsewhere "38.473 9.3.1.102")],
  may_ "IAB TNL Address Exception" (.elsewhere "38.473 9.3.1.229") (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def iabTnlAddressRequestExample : MessageSent "IAB TNL ADDRESS REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("IAB IPv4 Addresses Requested", .reject)]

/-! ## 9.2.9.6 IAB TNL ADDRESS RESPONSE -/

/-- The table of 9.2.9.6. -/
def iabTnlAddressResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "IAB Allocated TNL Address List" .mandatory (some .reject) "IAB Allocated TNL Address Item" (some .reject) 1 1024 [
    must_ "IAB TNL Address" (.elsewhere "38.473 9.3.1.102"),
    may_ "IAB TNL Address Usage" (.words ["F1-C", "F1-U", "Non-F1"])]]⟩

/-- What the sender of 9.2.9.6 says. -/
def iabTnlAddressResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these TNL addresses are allocated to IAB-nodes" },
    { ie := ["IAB Allocated TNL Address List", "IAB TNL Address Usage"], written := .any, fact := "the address or the prefix that is allocated is for this use" }]

/-- An example of this message, with what its sender knows. -/
def iabTnlAddressResponseExample : MessageSent "IAB TNL ADDRESS RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "IAB Allocated TNL Address List" [[num "IAB TNL Address" 7, word "IAB TNL Address Usage" "F1-C"]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("IAB Allocated TNL Address List", .reject)]
  facts := [
    { what := "these TNL addresses are allocated to IAB-nodes" },
    { what := "the address or the prefix that is allocated is for this use", ie := ["IAB Allocated TNL Address List", "IAB TNL Address Usage"], place := [1] }]

/-! ## 9.2.9.6A IAB TNL ADDRESS FAILURE -/

/-- The table of 9.2.9.6A.
Differs: FiveG.F1ap.bapMappingConfigurationFailureTable, FiveG.F1ap.gnbDuResourceConfigurationFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def iabTnlAddressFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Time to wait" (.elsewhere "38.473 9.3.1.13") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.9.6A says. -/
def iabTnlAddressFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the allocation of TNL addresses for IAB has failed" }]

/-- An example of this message, with what its sender knows. -/
def iabTnlAddressFailureExample : MessageSent "IAB TNL ADDRESS FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the allocation of TNL addresses for IAB has failed" }]

/-! ## 9.2.9.7 IAB UP CONFIGURATION UPDATE REQUEST -/

/-- The table of 9.2.9.7. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/14 in problems.json. -/
def iabUpConfigurationUpdateRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "UL UP TNL Information to Update List" .optional (some .ignore) "UL UP TNL Information to Update List Item IEs" (some .ignore) 1 32678 [
    must_ "UL UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
    may_ "New UL UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
    must_ "BH Information" (.elsewhere "38.473 9.3.1.114")],
  .list "UL UP TNL Address to Update List" .optional (some .ignore) "UL UP TNL Address to Update List Item IEs" (some .ignore) 1 8 [
    must_ "Old TNL Address" (.elsewhere "38.473 9.3.2.3"),
    must_ "New TNL Address" (.elsewhere "38.473 9.3.2.3")]]⟩

/-- What the sender of 9.2.9.7 says. -/
def iabUpConfigurationUpdateRequestMeanings : List MessageMeaning := [
    { ie := ["UL UP TNL Information to Update List", "UL UP TNL Information"], written := .any, fact := "this was in use before the configuration update" },
    { ie := ["UL UP TNL Information to Update List", "New UL UP TNL Information"], written := .any, fact := "this is in use after the configuration update" },
    { ie := ["UL UP TNL Address to Update List", "Old TNL Address"], written := .any, fact := "the gNB-CU had this address for the UL GTP tunnel of F1-U before the update" },
    { ie := ["UL UP TNL Address to Update List", "New TNL Address"], written := .any, fact := "this address replaces the old one" }]

/-- An example of this message, with what its sender knows. -/
def iabUpConfigurationUpdateRequestExample : MessageSent "IAB UP CONFIGURATION UPDATE REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "UL UP TNL Information to Update List" [[num "UL UP TNL Information" 7, num "New UL UP TNL Information" 7, num "BH Information" 7]], list "UL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("UL UP TNL Information to Update List", .ignore)]
  facts := [
    { what := "this was in use before the configuration update", ie := ["UL UP TNL Information to Update List", "UL UP TNL Information"], place := [1] },
    { what := "this is in use after the configuration update", ie := ["UL UP TNL Information to Update List", "New UL UP TNL Information"], place := [1] },
    { what := "the gNB-CU had this address for the UL GTP tunnel of F1-U before the update", ie := ["UL UP TNL Address to Update List", "Old TNL Address"], place := [1] },
    { what := "this address replaces the old one", ie := ["UL UP TNL Address to Update List", "New TNL Address"], place := [1] }]

/-! ## 9.2.9.8 IAB UP CONFIGURATION UPDATE RESPONSE -/

/-- The table of 9.2.9.8. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/6 in problems.json. -/
def iabUpConfigurationUpdateResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  .list "DL UP TNL Address to Update List" .optional (some .reject) "DL UP TNL Address to Update List Item IEs" (some .ignore) 1 8 [
    must_ "Old TNL Address" (.elsewhere "38.473 9.3.2.3"),
    must_ "New TNL Address" (.elsewhere "38.473 9.3.2.3")]]⟩

/-- What the sender of 9.2.9.8 says. -/
def iabUpConfigurationUpdateResponseMeanings : List MessageMeaning := [
    { ie := ["DL UP TNL Address to Update List", "Old TNL Address"], written := .any, fact := "the gNB-DU had this address for the DL GTP tunnel of F1-U before the update" },
    { ie := ["DL UP TNL Address to Update List", "New TNL Address"], written := .any, fact := "this address replaces the old one" }]

/-- An example of this message, with what its sender knows. -/
def iabUpConfigurationUpdateResponseExample : MessageSent "IAB UP CONFIGURATION UPDATE RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "DL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Criticality Diagnostics", .ignore)]
  facts := [
    { what := "the gNB-DU had this address for the DL GTP tunnel of F1-U before the update", ie := ["DL UP TNL Address to Update List", "Old TNL Address"], place := [1] },
    { what := "this address replaces the old one", ie := ["DL UP TNL Address to Update List", "New TNL Address"], place := [1] }]

/-! ## 9.2.9.9 IAB UP CONFIGURATION UPDATE FAILURE -/

/-- The table of 9.2.9.9.
Differs: FiveG.F1ap.bapMappingConfigurationFailureTable, FiveG.F1ap.gnbDuResourceConfigurationFailureTable, FiveG.F1ap.iabTnlAddressFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def iabUpConfigurationUpdateFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Time to wait" (.elsewhere "38.473 9.3.1.13") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.9.9 says. -/
def iabUpConfigurationUpdateFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the IAB UP configuration update has failed" }]

/-- An example of this message, with what its sender knows. -/
def iabUpConfigurationUpdateFailureExample : MessageSent "IAB UP CONFIGURATION UPDATE FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the IAB UP configuration update has failed" }]

/-! ## 9.2.9.10 MIAB F1 SETUP TRIGGERING -/

/-- The table of 9.2.9.10. -/
def miabF1SetupTriggeringTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Target gNB ID" (.elsewhere "38.473 9.3.1.305") (some .reject),
  may_ "Target gNB IP Address" (.elsewhere "38.473 9.3.2.3") (some .ignore),
  may_ "Target SeGW IP Address" (.elsewhere "38.473 9.3.2.3") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def miabF1SetupTriggeringExample : MessageSent "MIAB F1 SETUP TRIGGERING" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Target gNB ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Target gNB ID", .reject)]

/-! ## 9.2.9.11 MIAB F1 SETUP OUTCOME NOTIFICATION -/

/-- The table of 9.2.9.11. -/
def miabF1SetupOutcomeNotificationTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "F1 Setup Outcome" (.words ["success", "failure"]) (some .reject),
  .list "Activated Cells Mapping List" .optional (some .ignore) "Activated Cells List Mapping Item IEs" (some .ignore) 1 512 [
    must_ "NR CGI for Target Logical gNB-DU" (.elsewhere "38.473 9.3.1.12"),
    must_ "NR CGI for Source Logical gNB-DU" (.elsewhere "38.473 9.3.1.12")],
  may_ "Target F1 Terminating IAB-Donor gNB ID" (.elsewhere "38.473 9.3.1.305") (some .reject)]⟩

/-- When these IEs of 9.2.9.11 are there. -/
def miabF1SetupOutcomeNotificationConditions : List PresenceCondition := [
    { ie := ["Target F1 Terminating IAB-Donor gNB ID"], when := (.fact "OAM triggered the migration of the mobile IAB-DU") }]

/-- What the sender of 9.2.9.11 says. -/
def miabF1SetupOutcomeNotificationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the outcome of the F1 setup between the co-located target logical gNB-DU and a target F1-terminating IAB-donor-CU" },
    { ie := ["Activated Cells Mapping List"], written := .any, fact := "these are activated cells" },
    { ie := ["Activated Cells Mapping List", "NR CGI for Target Logical gNB-DU"], written := .any, fact := "this activated cell belongs to the target logical gNB-DU of the mobile IAB-node" },
    { ie := ["Activated Cells Mapping List", "NR CGI for Source Logical gNB-DU"], written := .any, fact := "this activated cell belongs to the source logical gNB-DU of the mobile IAB-node" },
    { ie := ["Target F1 Terminating IAB-Donor gNB ID"], written := .any, fact := "the F1 connection of the target logical gNB-DU of the mobile IAB-node ends at this IAB-donor" }]

/-- An example of this message, with what its sender knows. -/
def miabF1SetupOutcomeNotificationExample : MessageSent "MIAB F1 SETUP OUTCOME NOTIFICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, word "F1 Setup Outcome" "success", list "Activated Cells Mapping List" [[num "NR CGI for Target Logical gNB-DU" 7, num "NR CGI for Source Logical gNB-DU" 7]], num "Target F1 Terminating IAB-Donor gNB ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("F1 Setup Outcome", .reject)]
  facts := [
    { what := "OAM triggered the migration of the mobile IAB-DU" },
    { what := "this is the outcome of the F1 setup between the co-located target logical gNB-DU and a target F1-terminating IAB-donor-CU" },
    { what := "these are activated cells", ie := ["Activated Cells Mapping List"] },
    { what := "this activated cell belongs to the target logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Target Logical gNB-DU"], place := [1] },
    { what := "this activated cell belongs to the source logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Source Logical gNB-DU"], place := [1] }]

end FiveG.F1ap
