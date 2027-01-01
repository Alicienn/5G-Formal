import FiveG.F1ap.Elements

/-! F1AP, the backhaul of IAB: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.95 Traffic Mapping Information -/

/-- The table of 9.3.1.95. -/
def trafficMappingInformationIeTable : List Row := [
  .choice "Traffic Mapping Information Type" .mandatory none [
    .group "IP to layer2 Traffic Mapping Info" .alternative none [
      may_ "IP to layer2 Traffic Mapping Info To Add" (.elsewhere "38.473 9.3.1.96"),
      may_ "IP to layer2 Traffic Mapping Info To Remove" (.elsewhere "38.473 9.3.1.99")],
    .group "BAP layer BH RLC channel Mapping Info" .alternative none [
      may_ "BAP layer BH RLC channel Mapping Info To Add" (.elsewhere "38.473 9.3.1.98"),
      may_ "BAP layer BH RLC channel Mapping Info To Remove" (.elsewhere "38.473 9.3.1.99")]]]

/-- The IEs of the messages that are this element. -/
def trafficMappingInformationIePlaces : ElementPlaces := { ends := [["Traffic Mapping Information"]] }

/-- What the sender says by the element of 9.3.1.95. -/
def trafficMappingInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU maps traffic with it" },
    { ie := ["IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add"], written := .any, fact := "this mapping for forwarding traffic from IP to layer 2 is to be added" },
    { ie := ["IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Remove"], written := .any, fact := "this mapping for forwarding traffic from IP to layer 2 is to be removed" },
    { ie := ["BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Add"], written := .any, fact := "this mapping for forwarding traffic on the BAP layer is to be added" },
    { ie := ["BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Remove"], written := .any, fact := "this mapping for forwarding traffic on the BAP layer is to be removed" }]

/-- An example of this element, with what the sender of the message knows. -/
def trafficMappingInformationIeExample : ElementSent "Traffic Mapping Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "IP to layer2 Traffic Mapping Info" [list "IP to layer2 Traffic Mapping Info To Add" [[word "Mapping Information Index" "00000000000000000000000000", num "IP header information" 7, num "BH Information" 7]], list "IP to layer2 Traffic Mapping Info To Remove" [[word "Mapping Information Index" "00000000000000000000000000"]]]]
  facts := [
    { what := "the gNB-DU maps traffic with it" },
    { what := "this mapping for forwarding traffic from IP to layer 2 is to be added", ie := ["IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add"] },
    { what := "this mapping for forwarding traffic from IP to layer 2 is to be removed", ie := ["IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Remove"] }]

/-! ## 9.3.1.96 IP-to-layer-2 traffic mapping Information List -/

/-- The table of 9.3.1.96. The element is this row: the message writes it once, under its own name for it. -/
def ipToLayer2TrafficMappingInformationListIeTable : List Row := [
  .list "IP-to-layer-2 mapping information Item" .mandatory none "" none 1 67108864 [
    must_ "Mapping Information Index" (.elsewhere "38.473 9.3.1.100"),
    must_ "IP header information" (.elsewhere "38.473 9.3.1.97"),
    must_ "BH Information" (.elsewhere "38.473 9.3.1.114")]]

/-- The IEs of the messages that are this element. -/
def ipToLayer2TrafficMappingInformationListIePlaces : ElementPlaces := { ends := [["IP to layer2 Traffic Mapping Info To Add"]], shape := .listed "IP-to-layer-2 mapping information Item", looksAround := true }

/-- IEs of 9.3.1.96 that should be there only when something is so. -/
def ipToLayer2TrafficMappingInformationListIeDiscouraged : List PresenceCondition := [
    { ie := ["IP-to-layer-2 mapping information Item", "BH Information", "Egress BH RLC CH List"], when := (.not (.top (.inside "around it" (.has "gNB-CU UE F1AP ID")))), whenever := false },
    { ie := ["IP-to-layer-2 mapping information Item", "BH Information", "Non-F1-Terminating IAB-donor Topology Indicator"], when := (.not (.top (.inside "around it" (.has "gNB-CU UE F1AP ID")))), whenever := false }]

/-- What the sender says by the element of 9.3.1.96. -/
def ipToLayer2TrafficMappingInformationListIeMeanings : List MessageMeaning := [
    { ie := ["IP-to-layer-2 mapping information Item"], written := .any, fact := "the IAB-donor-DU maps from the IP layer to layer 2 with it" }]

/-- An example of this element, with what the sender of the message knows. -/
def ipToLayer2TrafficMappingInformationListIeExample : ElementSent "IP-to-layer-2 traffic mapping Information List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "IP-to-layer-2 mapping information Item" [[word "Mapping Information Index" "00000000000000000000000000", num "IP header information" 7, group "BH Information" [num "BAP Routing ID" 7]]], word "the message" "BAP MAPPING CONFIGURATION", group "around it" [num "Transaction ID" 1, group "gNB-CU UE F1AP ID" []]]
  facts := [
    { what := "the IAB-donor-DU maps from the IP layer to layer 2 with it", ie := ["IP-to-layer-2 mapping information Item"] }]

/-! ## 9.3.1.97 IP Header Information -/

/-- The table of 9.3.1.97. -/
def ipHeaderInformationIeTable : List Row := [
  must_ "Destination IAB TNL Address" (.elsewhere "38.473 9.3.1.102"),
  .list "DS Information List" .optional none "" none 0 64 [
    must_ "DSCP" (.bits 6 6)],
  may_ "IPv6 Flow Label" (.bits 20 20)]

/-- The IEs of the messages that are this element. -/
def ipHeaderInformationIePlaces : ElementPlaces := { ends := [["IP header information"]] }

/-- What the sender says by the element of 9.3.1.97. -/
def ipHeaderInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the IP header of the DL traffic that the traffic mapping is about" },
    { ie := ["Destination IAB TNL Address"], written := .any, fact := "this is the IPv4 address, the IPv6 address or the IPv6 prefix to which a DL packet goes" },
    { ie := ["DS Information List", "DSCP"], written := .any, fact := "this is the DS information of the DL traffic" },
    { ie := ["IPv6 Flow Label"], written := .any, fact := "this is the IPv6 flow label of the DL traffic" }]

/-- An example of this element, with what the sender of the message knows. -/
def ipHeaderInformationIeExample : ElementSent "IP Header Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Destination IAB TNL Address" 7, list "DS Information List" [[word "DSCP" "000000"]]]
  facts := [
    { what := "it is the IP header of the DL traffic that the traffic mapping is about" },
    { what := "this is the IPv4 address, the IPv6 address or the IPv6 prefix to which a DL packet goes", ie := ["Destination IAB TNL Address"] },
    { what := "this is the DS information of the DL traffic", ie := ["DS Information List", "DSCP"], place := [1] }]

/-! ## 9.3.1.98 BAP layer BH RLC channel mapping Information List -/

/-- The table of 9.3.1.98. The element is this row: the message writes it once, under its own name for it. -/
def bapLayerBhRlcChannelMappingInformationListIeTable : List Row := [
  .list "BAP layer BH RLC channel mapping info Item" .mandatory none "" none 1 67108864 [
    must_ "Mapping Information Index" (.elsewhere "38.473 9.3.1.100"),
    may_ "Prior-Hop BAP Address" (.elsewhere "38.473 9.3.1.111"),
    may_ "Ingress BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    may_ "Next-Hop BAP Address" (.elsewhere "38.473 9.3.1.111"),
    may_ "Egress BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    may_ "Ingress Non-F1-terminating IAB-donor Topology Indicator" (.words ["true"]) (some .ignore),
    may_ "Egress Non-F1-terminating IAB-donor Topology Indicator" (.words ["true"]) (some .ignore)]]

/-- The IEs of the messages that are this element. -/
def bapLayerBhRlcChannelMappingInformationListIePlaces : ElementPlaces := { ends := [["BAP layer BH RLC channel Mapping Info To Add"]], shape := .listed "BAP layer BH RLC channel mapping info Item", looksAround := true }

/-- When these IEs of 9.3.1.98 are there. -/
def bapLayerBhRlcChannelMappingInformationListIeConditions : List PresenceCondition := [
    { ie := ["BAP layer BH RLC channel mapping info Item", "Prior-Hop BAP Address"], when := (.either (.not (.top (.inside "around it" (.has "gNB-CU UE F1AP ID")))) (.not (.has "Next-Hop BAP Address"))) },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Next-Hop BAP Address"], when := (.either (.not (.top (.inside "around it" (.has "gNB-CU UE F1AP ID")))) (.not (.has "Prior-Hop BAP Address"))) },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Ingress BH RLC CH ID"], when := (.has "Prior-Hop BAP Address") },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Egress BH RLC CH ID"], when := (.has "Next-Hop BAP Address") }]

/-- What the sender says by the element of 9.3.1.98. -/
def bapLayerBhRlcChannelMappingInformationListIeMeanings : List MessageMeaning := [
    { ie := ["BAP layer BH RLC channel mapping info Item"], written := .any, fact := "the IAB-DU maps to BH RLC channels with it when it forwards traffic on the BAP sublayer" },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Prior-Hop BAP Address"], written := .any, fact := "in UE-associated signalling, the mapping is for the downlink" },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Next-Hop BAP Address"], written := .any, fact := "in UE-associated signalling, the mapping is for the uplink" },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Ingress BH RLC CH ID"], written := .any, fact := "in UE-associated signalling, the IAB-MT beside the IAB-DU serves the BH RLC channel" },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Egress BH RLC CH ID"], written := .any, fact := "in UE-associated signalling, the IAB-MT beside the IAB-DU serves the BH RLC channel" },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Ingress Non-F1-terminating IAB-donor Topology Indicator"], written := .any, fact := "the ingress topology of this entry is that of the IAB-donor where the F1 of the boundary IAB-node does not end" },
    { ie := ["BAP layer BH RLC channel mapping info Item", "Egress Non-F1-terminating IAB-donor Topology Indicator"], written := .any, fact := "the egress topology of this entry is that of the IAB-donor where the F1 of the boundary IAB-node does not end" }]

/-- An example of this element, with what the sender of the message knows. -/
def bapLayerBhRlcChannelMappingInformationListIeExample : ElementSent "BAP layer BH RLC channel mapping Information List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "BAP layer BH RLC channel mapping info Item" [[word "Mapping Information Index" "00000000000000000000000000", word "Prior-Hop BAP Address" "0000000000", word "Ingress BH RLC CH ID" "0000000000000000", word "Next-Hop BAP Address" "0000000000", word "Egress BH RLC CH ID" "0000000000000000"]], word "the message" "BAP MAPPING CONFIGURATION", group "around it" [num "Transaction ID" 1]]
  criticality := [("BAP layer BH RLC channel mapping info Item > Ingress Non-F1-terminating IAB-donor Topology Indicator", .ignore), ("BAP layer BH RLC channel mapping info Item > Egress Non-F1-terminating IAB-donor Topology Indicator", .ignore)]
  facts := [
    { what := "the IAB-DU maps to BH RLC channels with it when it forwards traffic on the BAP sublayer", ie := ["BAP layer BH RLC channel mapping info Item"] },
    { what := "in UE-associated signalling, the mapping is for the downlink", ie := ["BAP layer BH RLC channel mapping info Item", "Prior-Hop BAP Address"], place := [1] },
    { what := "in UE-associated signalling, the mapping is for the uplink", ie := ["BAP layer BH RLC channel mapping info Item", "Next-Hop BAP Address"], place := [1] }]

/-! ## 9.3.1.99 Mapping Information to Remove -/

/-- The table of 9.3.1.99. The element is this row: the message writes it once, under its own name for it. -/
def mappingInformationToRemoveIeTable : List Row := [
  .list "Mapping Information to Remove List Item" .mandatory none "" none 1 67108864 [
    must_ "Mapping Information Index" (.elsewhere "38.473 9.3.1.100")]]

/-- The IEs of the messages that are this element. -/
def mappingInformationToRemoveIePlaces : ElementPlaces := { ends := [["IP to layer2 Traffic Mapping Info To Remove"], ["BAP layer BH RLC channel Mapping Info To Remove"]], shape := .listed "Mapping Information to Remove List Item" }

/-- What the sender says by the element of 9.3.1.99. -/
def mappingInformationToRemoveIeMeanings : List MessageMeaning := [
    { ie := ["Mapping Information to Remove List Item"], written := .any, fact := "the mapping configuration with these indexes is to be removed" }]

/-- An example of this element, with what the sender of the message knows. -/
def mappingInformationToRemoveIeExample : ElementSent "Mapping Information to Remove" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Mapping Information to Remove List Item" [[word "Mapping Information Index" "00000000000000000000000000"]]]
  facts := [
    { what := "the mapping configuration with these indexes is to be removed", ie := ["Mapping Information to Remove List Item"] }]

/-! ## 9.3.1.100 Mapping Information Index -/

/-- The table of 9.3.1.100. The element is this row: the message writes it once, under its own name for it. -/
def mappingInformationIndexIeTable : List Row := [
  must_ "Mapping Information Index" (.bits 26 26)]

/-- The IEs of the messages that are this element. -/
def mappingInformationIndexIePlaces : ElementPlaces := { ends := [["Mapping Information Index"]], shape := .single "Mapping Information Index" }

/-- What the sender says by the element of 9.3.1.100. -/
def mappingInformationIndexIeMeanings : List MessageMeaning := [
    { ie := ["Mapping Information Index"], written := .any, fact := "it is the index of one mapping entry at the IAB-donor-DU or at an IAB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def mappingInformationIndexIeExample : ElementSent "Mapping Information Index" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Mapping Information Index" "00000000000000000000000000"]
  facts := [
    { what := "it is the index of one mapping entry at the IAB-donor-DU or at an IAB-DU", ie := ["Mapping Information Index"] }]

/-! ## 9.3.1.101 IAB TNL Addresses Requested -/

/-- The table of 9.3.1.101. -/
def iabTnlAddressesRequestedIeTable : List Row := [
  may_ "TNL Addresses or Prefixes Requested - All Traffic" (.integer [(1, 256)]),
  may_ "TNL Addresses or Prefixes Requested - F1-C traffic" (.integer [(1, 256)]),
  may_ "TNL Addresses or Prefixes Requested - F1-U traffic" (.integer [(1, 256)]),
  may_ "TNL Addresses or Prefixes Requested - Non-F1 traffic" (.integer [(1, 256)])]

/-- The IEs of the messages that are this element. -/
def iabTnlAddressesRequestedIePlaces : ElementPlaces := { ends := [["IAB IPv4 Addresses Requested"], ["IAB IPv6 Addresses Requested"], ["IAB IPv6 Address Prefixes Requested"]] }

/-- What the sender says by the element of 9.3.1.101. -/
def iabTnlAddressesRequestedIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how many IPv4 addresses, IPv6 addresses or IPv6 prefixes are asked for, and for which use" },
    { ie := ["TNL Addresses or Prefixes Requested - All Traffic"], written := .any, fact := "this many TNL addresses or IPv6 prefixes are asked for, for all traffic" },
    { ie := ["TNL Addresses or Prefixes Requested - F1-C traffic"], written := .any, fact := "this many TNL addresses or IPv6 prefixes are asked for, for F1-C traffic" },
    { ie := ["TNL Addresses or Prefixes Requested - F1-U traffic"], written := .any, fact := "this many TNL addresses or IPv6 prefixes are asked for, for F1-U traffic" },
    { ie := ["TNL Addresses or Prefixes Requested - Non-F1 traffic"], written := .any, fact := "this many TNL addresses or IPv6 prefixes are asked for, for traffic other than F1" }]

/-- An example of this element, with what the sender of the message knows. -/
def iabTnlAddressesRequestedIeExample : ElementSent "IAB TNL Addresses Requested" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "TNL Addresses or Prefixes Requested - All Traffic" 1, num "TNL Addresses or Prefixes Requested - F1-C traffic" 1]
  facts := [
    { what := "this is how many IPv4 addresses, IPv6 addresses or IPv6 prefixes are asked for, and for which use" },
    { what := "this many TNL addresses or IPv6 prefixes are asked for, for all traffic", ie := ["TNL Addresses or Prefixes Requested - All Traffic"] },
    { what := "this many TNL addresses or IPv6 prefixes are asked for, for F1-C traffic", ie := ["TNL Addresses or Prefixes Requested - F1-C traffic"] }]

/-! ## 9.3.1.102 IAB TNL Address -/

/-- The table of 9.3.1.102. -/
def iabTnlAddressIeTable : List Row := [
  .choice "IAB TNL Address" .mandatory none [
    or_ "IPv4 Address" (.bits 32 32),
    or_ "IPv6 Address" (.bits 128 128),
    or_ "IPv6 Prefix" (.bits 64 64)]]

/-- The IEs of the messages that are this element. -/
def iabTnlAddressIePlaces : ElementPlaces := { ends := [["Destination IAB TNL Address"], ["IAB TNL Address"]] }

/-- What the sender says by the element of 9.3.1.102. -/
def iabTnlAddressIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this IPv4 address, IPv6 address or IPv6 prefix is assigned to an IAB-node" },
    { ie := ["IPv4 Address"], written := .any, fact := "this IPv4 address is allocated to an IAB-node" },
    { ie := ["IPv6 Address"], written := .any, fact := "this IPv6 address is allocated to an IAB-node" },
    { ie := ["IPv6 Prefix"], written := .any, fact := "this IPv6 prefix is allocated to an IAB-node" }]

/-- An example of this element, with what the sender of the message knows. -/
def iabTnlAddressIeExample : ElementSent "IAB TNL Address" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "IPv4 Address" "00000000000000000000000000000000"]
  facts := [
    { what := "this IPv4 address, IPv6 address or IPv6 prefix is assigned to an IAB-node" },
    { what := "this IPv4 address is allocated to an IAB-node", ie := ["IPv4 Address"] }]

/-! ## 9.3.1.103 Uplink BH Non-UP Traffic Mapping -/

/-- The table of 9.3.1.103. The element is this row: the message writes it once, under its own name for it. -/
def uplinkBhNonUpTrafficMappingIeTable : List Row := [
  .list "Uplink Non-UP Traffic Mapping List" .mandatory none "Uplink Non-UP Traffic Mapping List Item IEs" none 1 32 [
    must_ "Non-UP Traffic Type" (.elsewhere "38.473 9.3.1.104"),
    must_ "BH Information" (.elsewhere "38.473 9.3.1.114")]]

/-- The IEs of the messages that are this element. -/
def uplinkBhNonUpTrafficMappingIePlaces : ElementPlaces := { ends := [["Uplink BH Non-UP Traffic Mapping"]], shape := .listed "Uplink Non-UP Traffic Mapping List" }

/-- What the sender says by the element of 9.3.1.103. -/
def uplinkBhNonUpTrafficMappingIeMeanings : List MessageMeaning := [
    { ie := ["Uplink Non-UP Traffic Mapping List"], written := .any, fact := "the uplink traffic other than UP is mapped to this BH RLC channel and this BAP Routing ID" }]

/-- An example of this element, with what the sender of the message knows. -/
def uplinkBhNonUpTrafficMappingIeExample : ElementSent "Uplink BH Non-UP Traffic Mapping" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Uplink Non-UP Traffic Mapping List" [[word "Non-UP Traffic Type" "UE-associated F1AP", num "BH Information" 7]]]
  facts := [
    { what := "the uplink traffic other than UP is mapped to this BH RLC channel and this BAP Routing ID", ie := ["Uplink Non-UP Traffic Mapping List"] }]

/-! ## 9.3.1.104 Non-UP Traffic Type -/

/-- The table of 9.3.1.104. The element is this row: the message writes it once, under its own name for it. -/
def nonUpTrafficTypeIeTable : List Row := [
  must_ "Non-UP Traffic Type" (.words ["UE-associated F1AP", "non-UE-associated F1AP", "non-F1", "BAP control PDU"])]

/-- The IEs of the messages that are this element. -/
def nonUpTrafficTypeIePlaces : ElementPlaces := { ends := [["Non-UP Traffic Type"]], shape := .single "Non-UP Traffic Type" }

/-- What the sender says by the element of 9.3.1.104. -/
def nonUpTrafficTypeIeMeanings : List MessageMeaning := [
    { ie := ["Non-UP Traffic Type"], written := .any, fact := "this is the type of the traffic other than UP" }]

/-- An example of this element, with what the sender of the message knows. -/
def nonUpTrafficTypeIeExample : ElementSent "Non-UP Traffic Type" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Non-UP Traffic Type" "UE-associated F1AP"]
  facts := [
    { what := "this is the type of the traffic other than UP", ie := ["Non-UP Traffic Type"] }]

/-! ## 9.3.1.105 IAB Info IAB-donor-CU -/

/-- The table of 9.3.1.105. -/
def iabInfoIabDonorCuIeTable : List Row := [
  may_ "IAB STC Info" (.elsewhere "38.473 9.3.1.109")]

/-- The IEs of the messages that are this element. -/
def iabInfoIabDonorCuIePlaces : ElementPlaces := { ends := [["IAB Info IAB-donor-CU"]] }

/-- What the sender says by the element of 9.3.1.105. -/
def iabInfoIabDonorCuIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the IAB-donor-CU sends this about a cell to an IAB-DU or an IAB-donor-DU, for IAB" },
    { ie := ["IAB STC Info"], written := .any, fact := "it is the STC configuration of the IAB-DU or of the IAB-donor-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def iabInfoIabDonorCuIeExample : ElementSent "IAB Info IAB-donor-CU" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "IAB STC Info" [[num "SSB Frequency Info" 1, word "SSB Subcarrier Spacing" "kHz15", word "SSB Transmission Periodicity" "sf10", num "SSB Transmission Timing Offset" 1, word "Short Bitmap" "0000"]]]
  facts := [
    { what := "the IAB-donor-CU sends this about a cell to an IAB-DU or an IAB-donor-DU, for IAB" },
    { what := "it is the STC configuration of the IAB-DU or of the IAB-donor-DU", ie := ["IAB STC Info"] }]

/-! ## 9.3.1.106 IAB Info IAB-DU -/

/-- The table of 9.3.1.106. -/
def iabInfoIabDuIeTable : List Row := [
  may_ "Multiplexing Info" (.elsewhere "38.473 9.3.1.108"),
  may_ "IAB STC Info" (.elsewhere "38.473 9.3.1.109")]

/-- The IEs of the messages that are this element. -/
def iabInfoIabDuIePlaces : ElementPlaces := { ends := [["IAB Info IAB-DU"]] }

/-- What the sender says by the element of 9.3.1.106. -/
def iabInfoIabDuIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "an IAB-DU or an IAB-donor-DU sends this about a cell to an IAB-donor-CU, for IAB" },
    { ie := ["Multiplexing Info"], written := .any, fact := "it is about multiplexing with the cells configured for the IAB-MT beside the IAB-DU" },
    { ie := ["IAB STC Info"], written := .any, fact := "it is the STC configuration of the IAB-DU or of the IAB-donor-DU" }]

/-- What the receiver does with the element of 9.3.1.106, or with these IEs of it. -/
def iabInfoIabDuIeDuties : List ReceiverDuty := [
    { ie := ["Multiplexing Info"], deed := "applies the IE though the sender is not an IAB-DU", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def iabInfoIabDuIeExample : ElementSent "IAB Info IAB-DU" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Multiplexing Info" [[word "NR Cell Identity" "000000000000000000000000000000000000", word "DU_RX/MT_RX" "supported", word "DU_TX/MT_TX" "supported", word "DU_RX/MT_TX" "supported", word "DU_TX/MT_RX" "supported"]], list "IAB STC Info" [[num "SSB Frequency Info" 1, word "SSB Subcarrier Spacing" "kHz15", word "SSB Transmission Periodicity" "sf10", num "SSB Transmission Timing Offset" 1, word "Short Bitmap" "0000"]]]
  facts := [
    { what := "an IAB-DU or an IAB-donor-DU sends this about a cell to an IAB-donor-CU, for IAB" },
    { what := "it is about multiplexing with the cells configured for the IAB-MT beside the IAB-DU", ie := ["Multiplexing Info"] },
    { what := "it is the STC configuration of the IAB-DU or of the IAB-donor-DU", ie := ["IAB STC Info"] }]

/-! ## 9.3.1.110 BAP Routing ID -/

/-- The table of 9.3.1.110. -/
def bapRoutingIdIeTable : List Row := [
  must_ "BAP Address" (.elsewhere "38.473 9.3.1.111"),
  must_ "Path ID" (.elsewhere "38.473 9.3.1.112")]

/-- The IEs of the messages that are this element. -/
def bapRoutingIdIePlaces : ElementPlaces := { ends := [["BAP Routing ID"], ["Ingress BAP Routing ID"], ["Egress BAP Routing ID"]] }

/-- What the sender says by the element of 9.3.1.110. -/
def bapRoutingIdIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the BAP Routing ID" }]

/-- An example of this element, with what the sender of the message knows. -/
def bapRoutingIdIeExample : ElementSent "BAP Routing ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "BAP Address" "0000000000", word "Path ID" "0000000000"]
  facts := [
    { what := "this is the BAP Routing ID" }]

/-! ## 9.3.1.111 BAP Address -/

/-- The table of 9.3.1.111. The element is this row: the message writes it once, under its own name for it. -/
def bapAddressIeTable : List Row := [
  must_ "BAP Address" (.bits 10 10)]

/-- The IEs of the messages that are this element. -/
def bapAddressIePlaces : ElementPlaces := { ends := [["BAP Address"], ["Next-Hop BAP Address"], ["Mobile IAB-MT BAP Address"], ["Child Node Identifier"], ["Prior-Hop BAP Address"], ["Configured BAP Address"]], shape := .single "BAP Address" }

/-- What the sender says by the element of 9.3.1.111. -/
def bapAddressIeMeanings : List MessageMeaning := [
    { ie := ["BAP Address"], written := .any, fact := "it is the BAP address of an IAB-node or of an IAB-donor-DU, one part of the BAP Routing ID" },
    { ie := ["BAP Address"], written := .any, fact := "it is the bap-Address of the RRCReconfiguration message or of the BAP-RoutingID, or the iab-donor-DU-BAP-Address of the RRCReconfiguration message, of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def bapAddressIeExample : ElementSent "BAP Address" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "BAP Address" "0000000000"]
  facts := [
    { what := "it is the BAP address of an IAB-node or of an IAB-donor-DU, one part of the BAP Routing ID", ie := ["BAP Address"] },
    { what := "it is the bap-Address of the RRCReconfiguration message or of the BAP-RoutingID, or the iab-donor-DU-BAP-Address of the RRCReconfiguration message, of TS 38.331", ie := ["BAP Address"] }]

/-! ## 9.3.1.112 BAP Path ID -/

/-- The table of 9.3.1.112. The element is this row: the message writes it once, under its own name for it. -/
def bapPathIdIeTable : List Row := [
  must_ "BAP Path ID" (.bits 10 10)]

/-- The IEs of the messages that are this element. -/
def bapPathIdIePlaces : ElementPlaces := { ends := [["Path ID"]], shape := .single "BAP Path ID" }

/-- What the sender says by the element of 9.3.1.112. -/
def bapPathIdIeMeanings : List MessageMeaning := [
    { ie := ["BAP Path ID"], written := .any, fact := "it is the BAP path ID, one part of the BAP Routing ID" },
    { ie := ["BAP Path ID"], written := .any, fact := "it has the value of bap-Pathid in BAP-RoutingID of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def bapPathIdIeExample : ElementSent "BAP Path ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "BAP Path ID" "0000000000"]
  facts := [
    { what := "it is the BAP path ID, one part of the BAP Routing ID", ie := ["BAP Path ID"] },
    { what := "it has the value of bap-Pathid in BAP-RoutingID of TS 38.331", ie := ["BAP Path ID"] }]

/-! ## 9.3.1.113 BH RLC Channel ID -/

/-- The table of 9.3.1.113. The element is this row: the message writes it once, under its own name for it. -/
def bhRlcChannelIdIeTable : List Row := [
  must_ "BH RLC CH ID" (.bits 16 16)]

/-- The IEs of the messages that are this element. -/
def bhRlcChannelIdIePlaces : ElementPlaces := { ends := [["Egress BH RLC CH ID"], ["BH RLC CH ID"], ["Ingress BH RLC CH ID"]], shape := .single "BH RLC CH ID" }

/-- What the sender says by the element of 9.3.1.113. -/
def bhRlcChannelIdIeMeanings : List MessageMeaning := [
    { ie := ["BH RLC CH ID"], written := .any, fact := "it is the one number of this BH RLC channel between the IAB-MT of the IAB-node and the IAB-DU of its parent or the IAB-donor-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def bhRlcChannelIdIeExample : ElementSent "BH RLC Channel ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "BH RLC CH ID" "0000000000000000"]
  facts := [
    { what := "it is the one number of this BH RLC channel between the IAB-MT of the IAB-node and the IAB-DU of its parent or the IAB-donor-DU", ie := ["BH RLC CH ID"] }]

/-! ## 9.3.1.114 BH Information -/

/-- The table of 9.3.1.114. -/
def bhInformationIeTable : List Row := [
  may_ "BAP Routing ID" (.elsewhere "38.473 9.3.1.110"),
  .list "Egress BH RLC CH List" .optional none "Egress BH RLC CH List Item" none 1 2 [
    must_ "Next-Hop BAP Address" (.elsewhere "38.473 9.3.1.111"),
    must_ "Egress BH RLC CH ID" (.elsewhere "38.473 9.3.1.113")],
  may_ "Non-F1-Terminating IAB-donor Topology Indicator" (.words ["true"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def bhInformationIePlaces : ElementPlaces := { ends := [["BH Information"]] }

/-- What the sender says by the element of 9.3.1.114. -/
def bhInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the backhaul information for the UL or for the DL" },
    { ie := ["BAP Routing ID"], written := .any, fact := "for UL F1-U traffic, its BAP address is also that of the IAB-donor-DU through which the DL traffic goes" },
    { ie := ["Egress BH RLC CH List", "Next-Hop BAP Address"], written := .any, fact := "it is the next node on the backhaul path, which receives the packet" },
    { ie := ["Egress BH RLC CH List", "Egress BH RLC CH ID"], written := .any, fact := "it is the BH RLC channel between this IAB-node or IAB-donor-DU and the node of the Next-Hop BAP Address" },
    { ie := ["Non-F1-Terminating IAB-donor Topology Indicator"], written := .any, fact := "the Next-Hop BAP Address and the Egress BH RLC CH ID beside it belong to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end" }]

/-- An example of this element, with what the sender of the message knows. -/
def bhInformationIeExample : ElementSent "BH Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "BAP Routing ID" 7, list "Egress BH RLC CH List" [[word "Next-Hop BAP Address" "0000000000", word "Egress BH RLC CH ID" "0000000000000000"]]]
  criticality := [("Non-F1-Terminating IAB-donor Topology Indicator", .ignore)]
  facts := [
    { what := "it is the backhaul information for the UL or for the DL" },
    { what := "for UL F1-U traffic, its BAP address is also that of the IAB-donor-DU through which the DL traffic goes", ie := ["BAP Routing ID"] },
    { what := "it is the next node on the backhaul path, which receives the packet", ie := ["Egress BH RLC CH List", "Next-Hop BAP Address"], place := [1] }]

/-! ## 9.3.1.115 Control Plane Traffic Type -/

/-- The table of 9.3.1.115. The element is this row: the message writes it once, under its own name for it. -/
def controlPlaneTrafficTypeIeTable : List Row := [
  must_ "Control Plane Traffic Type" (.integer [(1, 3)])]

/-- The IEs of the messages that are this element. -/
def controlPlaneTrafficTypeIePlaces : ElementPlaces := { ends := [["Control Plane Traffic Type"]], shape := .single "Control Plane Traffic Type" }

/-- What the sender says by the element of 9.3.1.115. -/
def controlPlaneTrafficTypeIeMeanings : List MessageMeaning := [
    { ie := ["Control Plane Traffic Type"], written := .any, fact := "it is the type of control plane traffic on a BH RLC channel, by its priority: 1 is the highest" }]

/-- An example of this element, with what the sender of the message knows. -/
def controlPlaneTrafficTypeIeExample : ElementSent "Control Plane Traffic Type" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Control Plane Traffic Type" 1]
  facts := [
    { what := "it is the type of control plane traffic on a BH RLC channel, by its priority: 1 is the highest", ie := ["Control Plane Traffic Type"] }]

/-! ## 9.3.1.227 IAB Congestion Indication -/

/-- The table of 9.3.1.227. The element is this row: the message writes it once, under its own name for it. -/
def iabCongestionIndicationIeTable : List Row := [
  .list "IAB Congestion Indication List" .mandatory none "IAB Congestion Indication Item" none 1 1024 [
    must_ "Child Node Identifier" (.elsewhere "38.473 9.3.1.111"),
    .list "BH RLC CH List" .optional none "BH RLC CH Item" none 1 65536 [
      must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113")]]]

/-- The IEs of the messages that are this element. -/
def iabCongestionIndicationIePlaces : ElementPlaces := { ends := [["IAB Congestion Indication"]], shape := .listed "IAB Congestion Indication List" }

/-- What the sender says by the element of 9.3.1.227. -/
def iabCongestionIndicationIeMeanings : List MessageMeaning := [
    { ie := ["IAB Congestion Indication List"], written := .any, fact := "the IAB downlink is congested" },
    { ie := ["IAB Congestion Indication List", "Child Node Identifier"], written := .any, fact := "the link to this child node is congested" },
    { ie := ["IAB Congestion Indication List", "BH RLC CH List", "BH RLC CH ID"], written := .any, fact := "this BH RLC channel on the link to the node of the Child Node Identifier is congested" }]

/-- What the receiver does with the element of 9.3.1.227, or with these IEs of it. -/
def iabCongestionIndicationIeDuties : List ReceiverDuty := [
    { ie := ["IAB Congestion Indication List"], deed := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def iabCongestionIndicationIeExample : ElementSent "IAB Congestion Indication" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "IAB Congestion Indication List" [[word "Child Node Identifier" "0000000000", list "BH RLC CH List" [[word "BH RLC CH ID" "0000000000000000"]]]]]
  facts := [
    { what := "the IAB downlink is congested", ie := ["IAB Congestion Indication List"] },
    { what := "the link to this child node is congested", ie := ["IAB Congestion Indication List", "Child Node Identifier"], place := [1] },
    { what := "this BH RLC channel on the link to the node of the Child Node Identifier is congested", ie := ["IAB Congestion Indication List", "BH RLC CH List", "BH RLC CH ID"], place := [1, 1] }]

/-! ## 9.3.1.228 F1-C Transfer Path NRDC -/

/-- The table of 9.3.1.228. The element is this row: the message writes it once, under its own name for it. -/
def f1CTransferPathNrdcIeTable : List Row := [
  must_ "F1-C Path NRDC" (.words ["mcg", "scg", "both"])]

/-- The IEs of the messages that are this element. -/
def f1CTransferPathNrdcIePlaces : ElementPlaces := { ends := [["F1-C Transfer Path NRDC"]], shape := .single "F1-C Path NRDC" }

/-- What the sender says by the element of 9.3.1.228. -/
def f1CTransferPathNrdcIeMeanings : List MessageMeaning := [
    { ie := ["F1-C Path NRDC"], written := .any, fact := "this is the path of the F1-C traffic in NR-DC" }]

/-- What the receiver does with the element of 9.3.1.228, or with these IEs of it. -/
def f1CTransferPathNrdcIeDuties : List ReceiverDuty := [
    { ie := ["F1-C Path NRDC"], deed := "applies the IE though the UE is not an IAB-MT", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def f1CTransferPathNrdcIeExample : ElementSent "F1-C Transfer Path NRDC" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "F1-C Path NRDC" "mcg"]
  facts := [
    { what := "this is the path of the F1-C traffic in NR-DC", ie := ["F1-C Path NRDC"] }]

/-! ## 9.3.1.229 IAB TNL Address Exception -/

/-- The table of 9.3.1.229. The element is this row: the message writes it once, under its own name for it. -/
def iabTnlAddressExceptionIeTable : List Row := [
  .list "IAB TNL Address List" .mandatory none "IAB IAB TNL Address Item" none 1 1024 [
    must_ "IAB TNL Address" (.elsewhere "38.473 9.3.1.102")]]

/-- The IEs of the messages that are this element. -/
def iabTnlAddressExceptionIePlaces : ElementPlaces := { ends := [["IAB TNL Address Exception"]], shape := .listed "IAB TNL Address List" }

/-- What the sender says by the element of 9.3.1.229. -/
def iabTnlAddressExceptionIeMeanings : List MessageMeaning := [
    { ie := ["IAB TNL Address List"], written := .any, fact := "the IAB-donor-DU forwards the packets of these TNL addresses through the tunnel between IAB-donor-DUs" }]

/-- An example of this element, with what the sender of the message knows. -/
def iabTnlAddressExceptionIeExample : ElementSent "IAB TNL Address Exception" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "IAB TNL Address List" [[num "IAB TNL Address" 7]]]
  facts := [
    { what := "the IAB-donor-DU forwards the packets of these TNL addresses through the tunnel between IAB-donor-DUs", ie := ["IAB TNL Address List"] }]

/-! ## 9.3.1.306 RRC Terminating IAB-Donor Related Info -/

/-- The table of 9.3.1.306. -/
def rrcTerminatingIabDonorRelatedInfoIeTable : List Row := [
  must_ "RRC Terminating IAB-Donor gNB-ID" (.elsewhere "38.473 9.3.1.305"),
  must_ "Mobile IAB-MT BAP Address" (.elsewhere "38.473 9.3.1.111")]

/-- The IEs of the messages that are this element. -/
def rrcTerminatingIabDonorRelatedInfoIePlaces : ElementPlaces := { ends := [["RRC Terminating IAB-Donor Related Info"]] }

/-- What the sender says by the element of 9.3.1.306. -/
def rrcTerminatingIabDonorRelatedInfoIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the IAB-donor where the RRC connection of a mobile IAB-node ends" },
    { ie := ["RRC Terminating IAB-Donor gNB-ID"], written := .any, fact := "it is the Global gNB ID of that IAB-donor" },
    { ie := ["Mobile IAB-MT BAP Address"], written := .any, fact := "that IAB-donor assigned this BAP address to the mobile IAB-node" }]

/-- An example of this element, with what the sender of the message knows. -/
def rrcTerminatingIabDonorRelatedInfoIeExample : ElementSent "RRC Terminating IAB-Donor Related Info" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "RRC Terminating IAB-Donor gNB-ID" 7, word "Mobile IAB-MT BAP Address" "0000000000"]
  facts := [
    { what := "it is about the IAB-donor where the RRC connection of a mobile IAB-node ends" },
    { what := "it is the Global gNB ID of that IAB-donor", ie := ["RRC Terminating IAB-Donor gNB-ID"] },
    { what := "that IAB-donor assigned this BAP address to the mobile IAB-node", ie := ["Mobile IAB-MT BAP Address"] }]

/-! ## 9.3.1.307 Mobile IAB-MT User Location Information -/

/-- The table of 9.3.1.307. -/
def mobileIabMtUserLocationInformationIeTable : List Row := [
  must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
  must_ "TAI" (.elsewhere "38.473 9.3.1.308")]

/-- The IEs of the messages that are this element. -/
def mobileIabMtUserLocationInformationIePlaces : ElementPlaces := { ends := [["Mobile IAB-MT User Location Information"]] }

/-- What the sender says by the element of 9.3.1.307. -/
def mobileIabMtUserLocationInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is where the mobile IAB-MT beside the mobile IAB-DU is, as a user" },
    { ie := ["NR CGI"], written := .any, fact := "it is that of the serving cell of the mobile IAB-MT beside the mobile IAB-DU that serves the UE" },
    { ie := ["TAI"], written := .any, fact := "the serving cell of the mobile IAB-MT beside the mobile IAB-DU that serves the UE supports it" }]

/-- An example of this element, with what the sender of the message knows. -/
def mobileIabMtUserLocationInformationIeExample : ElementSent "Mobile IAB-MT User Location Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "NR CGI" 7, num "TAI" 7]
  facts := [
    { what := "it is where the mobile IAB-MT beside the mobile IAB-DU is, as a user" },
    { what := "it is that of the serving cell of the mobile IAB-MT beside the mobile IAB-DU that serves the UE", ie := ["NR CGI"] },
    { what := "the serving cell of the mobile IAB-MT beside the mobile IAB-DU that serves the UE supports it", ie := ["TAI"] }]

end FiveG.F1ap
