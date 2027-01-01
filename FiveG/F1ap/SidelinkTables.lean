import FiveG.F1ap.Elements

/-! F1AP, sidelink, ProSe, A2X and relaying between UEs: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.116 NR V2X Services Authorized -/

/-- The table of 9.3.1.116. -/
def nrV2xServicesAuthorizedIeTable : List Row := [
  may_ "Vehicle UE" (.words ["authorized", "not authorized"]),
  may_ "Pedestrian UE" (.words ["authorized", "not authorized"])]

/-- The IEs of the messages that are this element. -/
def nrV2xServicesAuthorizedIePlaces : ElementPlaces := { ends := [["NR V2X Services Authorized"]] }

/-- What the sender says by the element of 9.3.1.116. -/
def nrV2xServicesAuthorizedIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about what the UE may do on the NR sidelink for V2X services" },
    { ie := ["Vehicle UE"], written := (.word "authorized"), fact := "the UE is authorised as a Vehicle UE" },
    { ie := ["Vehicle UE"], written := (.word "not authorized"), fact := "the UE is authorised as a Vehicle UE", so := false },
    { ie := ["Pedestrian UE"], written := (.word "authorized"), fact := "the UE is authorised as a Pedestrian UE" },
    { ie := ["Pedestrian UE"], written := (.word "not authorized"), fact := "the UE is authorised as a Pedestrian UE", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def nrV2xServicesAuthorizedIeExample : ElementSent "NR V2X Services Authorized" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Vehicle UE" "authorized", word "Pedestrian UE" "authorized"]
  facts := [
    { what := "it is about what the UE may do on the NR sidelink for V2X services" },
    { what := "the UE is authorised as a Vehicle UE", ie := ["Vehicle UE"] },
    { what := "the UE is authorised as a Pedestrian UE", ie := ["Pedestrian UE"] }]

/-! ## 9.3.1.117 LTE V2X Services Authorized -/

/-- The table of 9.3.1.117.
Differs: FiveG.F1ap.nrV2xServicesAuthorizedIeTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def lteV2xServicesAuthorizedIeTable : List Row := [
  may_ "Vehicle UE" (.words ["authorized", "not authorized"]),
  may_ "Pedestrian UE" (.words ["authorized", "not authorized"])]

/-- The IEs of the messages that are this element. -/
def lteV2xServicesAuthorizedIePlaces : ElementPlaces := { ends := [["LTE V2X Services Authorized"]] }

/-- What the sender says by the element of 9.3.1.117. -/
def lteV2xServicesAuthorizedIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about what the UE may do on the LTE sidelink for V2X services" },
    { ie := ["Vehicle UE"], written := (.word "authorized"), fact := "the UE is authorised as a Vehicle UE" },
    { ie := ["Vehicle UE"], written := (.word "not authorized"), fact := "the UE is authorised as a Vehicle UE", so := false },
    { ie := ["Pedestrian UE"], written := (.word "authorized"), fact := "the UE is authorised as a Pedestrian UE" },
    { ie := ["Pedestrian UE"], written := (.word "not authorized"), fact := "the UE is authorised as a Pedestrian UE", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def lteV2xServicesAuthorizedIeExample : ElementSent "LTE V2X Services Authorized" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Vehicle UE" "authorized", word "Pedestrian UE" "authorized"]
  facts := [
    { what := "it is about what the UE may do on the LTE sidelink for V2X services" },
    { what := "the UE is authorised as a Vehicle UE", ie := ["Vehicle UE"] },
    { what := "the UE is authorised as a Pedestrian UE", ie := ["Pedestrian UE"] }]

/-! ## 9.3.1.118 LTE UE Sidelink Aggregate Maximum Bit Rate -/

/-- The table of 9.3.1.118. The element is this row: the message writes it once, under its own name for it. -/
def lteUeSidelinkAggregateMaximumBitRateIeTable : List Row := [
  must_ "LTE UE Sidelink Aggregate Maximum Bit Rate" (.elsewhere "38.473 9.3.1.22")]

/-- The IEs of the messages that are this element. -/
def lteUeSidelinkAggregateMaximumBitRateIePlaces : ElementPlaces := { ends := [["LTE UE Sidelink Aggregate Maximum Bit Rate"], ["LTE UE Sidelink Aggregate Maximum Bit Rate for A2X"]], shape := .single "LTE UE Sidelink Aggregate Maximum Bit Rate" }

/-- What the sender says by the element of 9.3.1.118. -/
def lteUeSidelinkAggregateMaximumBitRateIeMeanings : List MessageMeaning := [
    { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"], written := .any, fact := "it is the aggregate maximum bit rate of what the UE sends and receives on the LTE sidelink" }]

/-- What the receiver does when an IE of 9.3.1.118 is a certain number. -/
def lteUeSidelinkAggregateMaximumBitRateIeNumberDuties : List NumberDuty := [
    { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"], number := 0, deed := "considers the value 0 as a logical error" }]

/-- An example of this element, with what the sender of the message knows. -/
def lteUeSidelinkAggregateMaximumBitRateIeExample : ElementSent "LTE UE Sidelink Aggregate Maximum Bit Rate" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "LTE UE Sidelink Aggregate Maximum Bit Rate" 0]
  facts := [
    { what := "it is the aggregate maximum bit rate of what the UE sends and receives on the LTE sidelink", ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"] }]

/-! ## 9.3.1.119 NR UE Sidelink Aggregate Maximum Bit Rate -/

/-- The table of 9.3.1.119. The element is this row: the message writes it once, under its own name for it. -/
def nrUeSidelinkAggregateMaximumBitRateIeTable : List Row := [
  must_ "NR UE Sidelink Aggregate Maximum Bit Rate" (.elsewhere "38.473 9.3.1.22")]

/-- The IEs of the messages that are this element. -/
def nrUeSidelinkAggregateMaximumBitRateIePlaces : ElementPlaces := { ends := [["NR UE Sidelink Aggregate Maximum Bit Rate"], ["5G ProSe UE PC5 Aggregate Maximum Bit Rate"], ["NR UE Sidelink Aggregate Maximum Bit Rate for A2X"]], shape := .single "NR UE Sidelink Aggregate Maximum Bit Rate" }

/-- What the sender says by the element of 9.3.1.119. -/
def nrUeSidelinkAggregateMaximumBitRateIeMeanings : List MessageMeaning := [
    { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"], written := .any, fact := "it is the aggregate maximum bit rate of what the UE sends and receives on the NR sidelink" }]

/-- What the receiver does when an IE of 9.3.1.119 is a certain number. -/
def nrUeSidelinkAggregateMaximumBitRateIeNumberDuties : List NumberDuty := [
    { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"], number := 0, deed := "considers the value 0 as a logical error" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrUeSidelinkAggregateMaximumBitRateIeExample : ElementSent "NR UE Sidelink Aggregate Maximum Bit Rate" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "NR UE Sidelink Aggregate Maximum Bit Rate" 0]
  facts := [
    { what := "it is the aggregate maximum bit rate of what the UE sends and receives on the NR sidelink", ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"] }]

/-! ## 9.3.1.120 SL DRB ID -/

/-- The table of 9.3.1.120. The element is this row: the message writes it once, under its own name for it. -/
def slDrbIdIeTable : List Row := [
  must_ "SL DRB ID" (.integer [(1, 512)])]

/-- The IEs of the messages that are this element. -/
def slDrbIdIePlaces : ElementPlaces := { ends := [["SL DRB ID"]], shape := .single "SL DRB ID" }

/-- What the sender says by the element of 9.3.1.120. -/
def slDrbIdIeMeanings : List MessageMeaning := [
    { ie := ["SL DRB ID"], written := .any, fact := "it is the one number of this SL DRB of the UE" },
    { ie := ["SL DRB ID"], written := .any, fact := "it has the value of SLRB-Uu-ConfigIndex of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def slDrbIdIeExample : ElementSent "SL DRB ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "SL DRB ID" 1]
  facts := [
    { what := "it is the one number of this SL DRB of the UE", ie := ["SL DRB ID"] },
    { what := "it has the value of SLRB-Uu-ConfigIndex of TS 38.331", ie := ["SL DRB ID"] }]

/-! ## 9.3.1.121 PC5 QoS Flow Identifier -/

/-- The table of 9.3.1.121. The element is this row: the message writes it once, under its own name for it. -/
def pc5QosFlowIdentifierIeTable : List Row := [
  must_ "PC5 QoS Flow Identifier" (.integer [(1, 2048)])]

/-- The IEs of the messages that are this element. -/
def pc5QosFlowIdentifierIePlaces : ElementPlaces := { ends := [["PC5 QoS Flow Identifier"]], shape := .single "PC5 QoS Flow Identifier" }

/-- What the sender says by the element of 9.3.1.121. -/
def pc5QosFlowIdentifierIeMeanings : List MessageMeaning := [
    { ie := ["PC5 QoS Flow Identifier"], written := .any, fact := "it is the one number, for this UE, of a sidelink QoS flow between the UE and the network" },
    { ie := ["PC5 QoS Flow Identifier"], written := .any, fact := "it has the value of SL-QoS-FlowIdentity of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def pc5QosFlowIdentifierIeExample : ElementSent "PC5 QoS Flow Identifier" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "PC5 QoS Flow Identifier" 1]
  facts := [
    { what := "it is the one number, for this UE, of a sidelink QoS flow between the UE and the network", ie := ["PC5 QoS Flow Identifier"] },
    { what := "it has the value of SL-QoS-FlowIdentity of TS 38.331", ie := ["PC5 QoS Flow Identifier"] }]

/-! ## 9.3.1.122 PC5 QoS Parameters -/

/-- The table of 9.3.1.122. -/
def pc5QosParametersIeTable : List Row := [
  .choice "PC5 QoS Characteristics" .mandatory none [
    .group "Non-dynamic PQI" .alternative none [
      must_ "Non Dynamic PQI Descriptor" (.elsewhere "38.473 9.3.1.126")],
    .group "Dynamic PQI" .alternative none [
      must_ "Dynamic PQI Descriptor" (.elsewhere "38.473 9.3.1.127")]],
  .group "PC5 QoS Flow Bit Rates" .optional none [
    must_ "Guaranteed Flow Bit Rate" (.elsewhere "38.473 9.3.1.22"),
    must_ "Maximum Flow Bit Rate" (.elsewhere "38.473 9.3.1.22")]]

/-- The IEs of the messages that are this element. -/
def pc5QosParametersIePlaces : ElementPlaces := { ends := [["SL DRB QoS"], ["U2U RLC Channel QoS"]] }

/-- What the sender says by the element of 9.3.1.122. -/
def pc5QosParametersIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the QoS of an SL DRB, or of a PC5 Relay RLC channel for L2 U2U relaying" },
    { ie := ["PC5 QoS Flow Bit Rates", "Guaranteed Flow Bit Rate"], written := .any, fact := "this is the bit rate guaranteed to the PC5 QoS flow" },
    { ie := ["PC5 QoS Flow Bit Rates", "Maximum Flow Bit Rate"], written := .any, fact := "this is the greatest bit rate of the PC5 QoS flow" }]

/-- What the receiver does with the element of 9.3.1.122, or with these IEs of it. -/
def pc5QosParametersIeDuties : List ReceiverDuty := [
    { ie := ["PC5 QoS Flow Bit Rates"], deed := "applies the IE though the QoS flow is not a GBR one", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def pc5QosParametersIeExample : ElementSent "PC5 QoS Parameters" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Non-dynamic PQI" [num "Non Dynamic PQI Descriptor" 7], group "PC5 QoS Flow Bit Rates" [num "Guaranteed Flow Bit Rate" 1, num "Maximum Flow Bit Rate" 1]]
  facts := [
    { what := "this is the QoS of an SL DRB, or of a PC5 Relay RLC channel for L2 U2U relaying" },
    { what := "this is the bit rate guaranteed to the PC5 QoS flow", ie := ["PC5 QoS Flow Bit Rates", "Guaranteed Flow Bit Rate"] },
    { what := "this is the greatest bit rate of the PC5 QoS flow", ie := ["PC5 QoS Flow Bit Rates", "Maximum Flow Bit Rate"] }]

/-! ## 9.3.1.126 Non Dynamic PQI Descriptor -/

/-- The table of 9.3.1.126. -/
def nonDynamicPqiDescriptorIeTable : List Row := [
  must_ "5QI" (.integer [(0, 255)]),
  may_ "QoS Priority Level" (.integer [(1, 8)]),
  may_ "Averaging Window" (.elsewhere "38.473 9.3.1.53"),
  may_ "Maximum Data Burst Volume" (.elsewhere "38.473 9.3.1.54")]

/-- The IEs of the messages that are this element. -/
def nonDynamicPqiDescriptorIePlaces : ElementPlaces := { ends := [["Non Dynamic PQI Descriptor"]] }

/-- What the sender says by the element of 9.3.1.126. -/
def nonDynamicPqiDescriptorIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the QoS characteristics of a standardized or pre-configured PQI for the sidelink" },
    { ie := ["5QI"], written := .any, fact := "it is the standardized or pre-configured PQI of TS 23.287" },
    { ie := ["QoS Priority Level"], written := .any, fact := "it takes the place of the standardized or pre-configured value" },
    { ie := ["Averaging Window"], written := .any, fact := "it takes the place of the standardized or pre-configured value" },
    { ie := ["Maximum Data Burst Volume"], written := .any, fact := "it takes the place of the standardized or pre-configured value" }]

/-- An example of this element, with what the sender of the message knows. -/
def nonDynamicPqiDescriptorIeExample : ElementSent "Non Dynamic PQI Descriptor" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "5QI" 1, num "QoS Priority Level" 1]
  facts := [
    { what := "these are the QoS characteristics of a standardized or pre-configured PQI for the sidelink" },
    { what := "it is the standardized or pre-configured PQI of TS 23.287", ie := ["5QI"] },
    { what := "it takes the place of the standardized or pre-configured value", ie := ["QoS Priority Level"] }]

/-! ## 9.3.1.127 Dynamic PQI Descriptor -/

/-- The table of 9.3.1.127. -/
def dynamicPqiDescriptorIeTable : List Row := [
  may_ "Resource Type" (.words ["GBR", "non-GBR", "delay critical GBR"]),
  must_ "QoS Priority Level" (.integer [(1, 8)]),
  must_ "Packet Delay Budget" (.elsewhere "38.473 9.3.1.51"),
  must_ "Packet Error Rate" (.elsewhere "38.473 9.3.1.52"),
  if_ "Averaging Window" (.elsewhere "38.473 9.3.1.53"),
  may_ "Maximum Data Burst Volume" (.elsewhere "38.473 9.3.1.54")]

/-- The IEs of the messages that are this element. -/
def dynamicPqiDescriptorIePlaces : ElementPlaces := { ends := [["Dynamic PQI Descriptor"]], looksAround := true }

/-- When these IEs of 9.3.1.127 are there. -/
def dynamicPqiDescriptorIeConditions : List PresenceCondition := [
    { ie := ["Averaging Window"], when := (.top (.inside "around it" (.has "PC5 QoS Flow Bit Rates"))) }]

/-- IEs of 9.3.1.127 that are there when something is so; the clause says nothing of the other cases. -/
def dynamicPqiDescriptorIeCalled : List PresenceCondition := [
    { ie := ["Maximum Data Burst Volume"], when := (.is "Resource Type" ["delay critical GBR"]) }]

/-- What the sender says by the element of 9.3.1.127. -/
def dynamicPqiDescriptorIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the QoS characteristics of a PQI for the sidelink that is not standardized or not pre-configured" },
    { ie := ["Packet Delay Budget"], written := .any, fact := "for a PC5 Relay RLC channel, it is the longest that a packet may be delayed between the L2 U2U relay UE and the L2 U2U remote UE" }]

/-- What the receiver does with the element of 9.3.1.127, or with these IEs of it. -/
def dynamicPqiDescriptorIeDuties : List ReceiverDuty := [
    { ie := ["Maximum Data Burst Volume"], deed := "uses the IE", when := (.not (.is "Resource Type" ["delay critical GBR"])), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def dynamicPqiDescriptorIeExample : ElementSent "Dynamic PQI Descriptor" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Resource Type" "delay critical GBR", num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, num "Averaging Window" 1, num "Maximum Data Burst Volume" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "PC5 QoS Flow Bit Rates" []]]
  facts := [
    { what := "these are the QoS characteristics of a PQI for the sidelink that is not standardized or not pre-configured" },
    { what := "for a PC5 Relay RLC channel, it is the longest that a packet may be delayed between the L2 U2U relay UE and the L2 U2U remote UE", ie := ["Packet Delay Budget"] }]

/-- Another example, for what the one before cannot have. -/
def dynamicPqiDescriptorIeExample2 : ElementSent "Dynamic PQI Descriptor" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, num "Maximum Data Burst Volume" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1]]

/-! ## 9.3.1.263 Path Switch Configuration -/

/-- The table of 9.3.1.263. -/
def pathSwitchConfigurationIeTable : List Row := [
  must_ "Target Relay UE ID" (.bits 24 24),
  must_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
  must_ "T420" (.words ["ms50", "ms100", "ms150", "ms200", "ms500", "ms1000", "ms2000", "ms10000"])]

/-- The IEs of the messages that are this element. -/
def pathSwitchConfigurationIePlaces : ElementPlaces := { ends := [["Path Switch Configuration"]] }

/-- What the sender says by the element of 9.3.1.263. -/
def pathSwitchConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is for the switch from a direct path or a single-hop indirect one to an indirect path of one or several hops, for the switch from a multi-hop indirect path to a single-hop one, or for the release of the direct path alone during multi-path" },
    { ie := ["Target Relay UE ID"], written := .any, fact := "it is the targetRelayUE-Identity of the CellGroupConfig of TS 38.331; for the switch to a multi-hop indirect path, it is the L2 ID of the First U2N Relay UE" },
    { ie := ["T420"], written := .any, fact := "it has the value of t420 in CellGroupConfig of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def pathSwitchConfigurationIeExample : ElementSent "Path Switch Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Target Relay UE ID" "000000000000000000000000", num "Remote UE Local ID" 1, word "T420" "ms50"]
  facts := [
    { what := "it is for the switch from a direct path or a single-hop indirect one to an indirect path of one or several hops, for the switch from a multi-hop indirect path to a single-hop one, or for the release of the direct path alone during multi-path" },
    { what := "it is the targetRelayUE-Identity of the CellGroupConfig of TS 38.331; for the switch to a multi-hop indirect path, it is the L2 ID of the First U2N Relay UE", ie := ["Target Relay UE ID"] },
    { what := "it has the value of t420 in CellGroupConfig of TS 38.331", ie := ["T420"] }]

/-! ## 9.3.1.264 Sidelink Relay Configuration -/

/-- The table of 9.3.1.264. -/
def sidelinkRelayConfigurationIeTable : List Row := [
  must_ "gNB-DU UE F1AP ID of Relay UE" (.elsewhere "38.473 9.3.1.5"),
  must_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
  may_ "Sidelink Configuration Container" (.octets none)]

/-- The IEs of the messages that are this element. -/
def sidelinkRelayConfigurationIePlaces : ElementPlaces := { ends := [["Sidelink Relay Configuration"]] }

/-- What these IEs of 9.3.1.264 have in them. -/
def sidelinkRelayConfigurationIeContents : List Content := [
    { ie := ["Sidelink Configuration Container"], held := (.holds ["SL-ConfigDedicatedNR"]) }]

/-- What the sender says by the element of 9.3.1.264. -/
def sidelinkRelayConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about a U2N Remote UE that reaches the network through a U2N Relay UE" },
    { ie := ["Sidelink Configuration Container"], written := .any, fact := "it carries the configuration of the PC5 Relay RLC channel for the SRB1 of the Remote UE" }]

/-- An example of this element, with what the sender of the message knows. -/
def sidelinkRelayConfigurationIeExample : ElementSent "Sidelink Relay Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-DU UE F1AP ID of Relay UE" 1, num "Remote UE Local ID" 1, group "Sidelink Configuration Container" [group "SL-ConfigDedicatedNR" []]]
  facts := [
    { what := "it is about a U2N Remote UE that reaches the network through a U2N Relay UE" },
    { what := "it carries the configuration of the PC5 Relay RLC channel for the SRB1 of the Remote UE", ie := ["Sidelink Configuration Container"] }]

/-! ## 9.3.1.265 PC5 RLC Channel ID -/

/-- The table of 9.3.1.265. The element is this row: the message writes it once, under its own name for it. -/
def pc5RlcChannelIdIeTable : List Row := [
  must_ "PC5 RLC Channel ID" (.integer [(1, 512)])]

/-- The IEs of the messages that are this element. -/
def pc5RlcChannelIdIePlaces : ElementPlaces := { ends := [["PC5 RLC Channel ID"]], shape := .single "PC5 RLC Channel ID" }

/-- What the sender says by the element of 9.3.1.265. -/
def pc5RlcChannelIdIeMeanings : List MessageMeaning := [
    { ie := ["PC5 RLC Channel ID"], written := .any, fact := "it is the one number of this PC5 Relay RLC channel on a PC5 link between an L2 U2N Remote UE and an L2 U2N Relay UE, an L2 U2U Remote UE and an L2 U2U Relay UE, or two L2 U2N Relay UEs of a multi-hop relay" }]

/-- An example of this element, with what the sender of the message knows. -/
def pc5RlcChannelIdIeExample : ElementSent "PC5 RLC Channel ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "PC5 RLC Channel ID" 1]
  facts := [
    { what := "it is the one number of this PC5 Relay RLC channel on a PC5 link between an L2 U2N Remote UE and an L2 U2N Relay UE, an L2 U2U Remote UE and an L2 U2U Relay UE, or two L2 U2N Relay UEs of a multi-hop relay", ie := ["PC5 RLC Channel ID"] }]

/-! ## 9.3.1.266 Uu RLC Channel ID -/

/-- The table of 9.3.1.266. The element is this row: the message writes it once, under its own name for it. -/
def uuRlcChannelIdIeTable : List Row := [
  must_ "Uu RLC Channel ID" (.integer [(1, 32)])]

/-- The IEs of the messages that are this element. -/
def uuRlcChannelIdIePlaces : ElementPlaces := { ends := [["SRB Mapping Info"], ["DRB Mapping Info"], ["Uu RLC Channel ID"], ["Uu RLC channel ID"]], shape := .single "Uu RLC Channel ID" }

/-- What the sender says by the element of 9.3.1.266. -/
def uuRlcChannelIdIeMeanings : List MessageMeaning := [
    { ie := ["Uu RLC Channel ID"], written := .any, fact := "it is the one number of this Uu Relay RLC channel of an L2 U2N Relay UE, or of an L2 MP Relay UE with N3C" },
    { ie := ["Uu RLC Channel ID"], written := .any, fact := "it has the value of Uu-RelayRLC-ChannelID of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def uuRlcChannelIdIeExample : ElementSent "Uu RLC Channel ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Uu RLC Channel ID" 1]
  facts := [
    { what := "it is the one number of this Uu Relay RLC channel of an L2 U2N Relay UE, or of an L2 MP Relay UE with N3C", ie := ["Uu RLC Channel ID"] },
    { what := "it has the value of Uu-RelayRLC-ChannelID of TS 38.331", ie := ["Uu RLC Channel ID"] }]

/-! ## 9.3.1.267 Remote UE Local ID -/

/-- The table of 9.3.1.267. The element is this row: the message writes it once, under its own name for it. -/
def remoteUeLocalIdIeTable : List Row := [
  must_ "Remote UE Local ID" (.integer [(0, 255)])]

/-- The IEs of the messages that are this element. -/
def remoteUeLocalIdIePlaces : ElementPlaces := { ends := [["Remote UE Local ID"], ["Updated Remote UE Local ID"]], shape := .single "Remote UE Local ID" }

/-- What the sender says by the element of 9.3.1.267. -/
def remoteUeLocalIdIeMeanings : List MessageMeaning := [
    { ie := ["Remote UE Local ID"], written := .any, fact := "it is the one number of this L2 U2N Remote UE within the Relay UE that it is connected to, or within the Last U2N Relay UE of a multi-hop relay" },
    { ie := ["Remote UE Local ID"], written := .any, fact := "it has the value of sl-LocalIdentity in SL-SRAP-Config of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def remoteUeLocalIdIeExample : ElementSent "Remote UE Local ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Remote UE Local ID" 1]
  facts := [
    { what := "it is the one number of this L2 U2N Remote UE within the Relay UE that it is connected to, or within the Last U2N Relay UE of a multi-hop relay", ie := ["Remote UE Local ID"] },
    { what := "it has the value of sl-LocalIdentity in SL-SRAP-Config of TS 38.331", ie := ["Remote UE Local ID"] }]

/-! ## 9.3.1.268 5G ProSe Authorized -/

/-- The table of 9.3.1.268. -/
def fivegProseAuthorizedIeTable : List Row := [
  may_ "5G ProSe Direct Discovery" (.words ["authorized", "not authorized"]),
  may_ "5G ProSe Direct Communication" (.words ["authorized", "not authorized"]),
  may_ "5G ProSe Layer-2 UE-to-Network Relay" (.words ["authorized", "not authorized"]),
  may_ "5G ProSe Layer-3 UE-to-Network Relay" (.words ["authorized", "not authorized"]),
  may_ "5G ProSe Layer-2 Remote UE" (.words ["authorized", "not authorized"]),
  may_ "5G ProSe Layer-2 Multi-path" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "5G ProSe Layer-2 UE-to-UE Relay" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "5G ProSe Layer-2 UE-to-UE Remote" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "5G ProSe Layer-3 Multi-Hop UE-to-Network Relay" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "5G ProSe Layer-2 Multi-Hop UE-to-Network Relay" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "5G ProSe Layer-2 Multi-Hop Intermediate UE-to-Network Relay" (.words ["authorized", "not authorized"]) (some .ignore),
  may_ "5G ProSe Layer-2 Multi-Hop Remote" (.words ["authorized", "not authorized"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def fivegProseAuthorizedIePlaces : ElementPlaces := { ends := [["5G ProSe Authorized"]] }

/-- What the sender says by the element of 9.3.1.268. -/
def fivegProseAuthorizedIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about what the UE may do for NR ProSe services" },
    { ie := ["5G ProSe Direct Discovery"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Direct Discovery" },
    { ie := ["5G ProSe Direct Discovery"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Direct Discovery", so := false },
    { ie := ["5G ProSe Direct Communication"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Direct Communication" },
    { ie := ["5G ProSe Direct Communication"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Direct Communication", so := false },
    { ie := ["5G ProSe Layer-2 UE-to-Network Relay"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 UE-to-Network Relay" },
    { ie := ["5G ProSe Layer-2 UE-to-Network Relay"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 UE-to-Network Relay", so := false },
    { ie := ["5G ProSe Layer-3 UE-to-Network Relay"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-3 UE-to-Network Relay" },
    { ie := ["5G ProSe Layer-3 UE-to-Network Relay"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-3 UE-to-Network Relay", so := false },
    { ie := ["5G ProSe Layer-2 Remote UE"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Remote UE" },
    { ie := ["5G ProSe Layer-2 Remote UE"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Remote UE", so := false },
    { ie := ["5G ProSe Layer-2 UE-to-UE Relay"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 UE-to-UE Relay" },
    { ie := ["5G ProSe Layer-2 UE-to-UE Relay"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 UE-to-UE Relay", so := false },
    { ie := ["5G ProSe Layer-2 UE-to-UE Remote"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 UE-to-UE Remote" },
    { ie := ["5G ProSe Layer-2 UE-to-UE Remote"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 UE-to-UE Remote", so := false },
    { ie := ["5G ProSe Layer-3 Multi-Hop UE-to-Network Relay"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-3 Multi-Hop UE-to-Network Relay" },
    { ie := ["5G ProSe Layer-3 Multi-Hop UE-to-Network Relay"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-3 Multi-Hop UE-to-Network Relay", so := false },
    { ie := ["5G ProSe Layer-2 Multi-Hop UE-to-Network Relay"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Multi-Hop UE-to-Network Relay" },
    { ie := ["5G ProSe Layer-2 Multi-Hop UE-to-Network Relay"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Multi-Hop UE-to-Network Relay", so := false },
    { ie := ["5G ProSe Layer-2 Multi-Hop Intermediate UE-to-Network Relay"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Multi-Hop Intermediate UE-to-Network Relay" },
    { ie := ["5G ProSe Layer-2 Multi-Hop Intermediate UE-to-Network Relay"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Multi-Hop Intermediate UE-to-Network Relay", so := false },
    { ie := ["5G ProSe Layer-2 Multi-Hop Remote"], written := (.word "authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Multi-Hop Remote" },
    { ie := ["5G ProSe Layer-2 Multi-Hop Remote"], written := (.word "not authorized"), fact := "the UE is authorised for 5G ProSe Layer-2 Multi-Hop Remote", so := false },
    { ie := ["5G ProSe Layer-2 Multi-path"], written := (.word "authorized"), fact := "the 5G ProSe Layer-2 Remote UE is authorised for the multi-path transmission of 5G ProSe" },
    { ie := ["5G ProSe Layer-2 Multi-path"], written := (.word "not authorized"), fact := "the 5G ProSe Layer-2 Remote UE is authorised for the multi-path transmission of 5G ProSe", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def fivegProseAuthorizedIeExample : ElementSent "5G ProSe Authorized" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "5G ProSe Direct Discovery" "authorized", word "5G ProSe Direct Communication" "authorized"]
  criticality := [("5G ProSe Layer-2 Multi-path", .ignore), ("5G ProSe Layer-2 UE-to-UE Relay", .ignore)]
  facts := [
    { what := "it is about what the UE may do for NR ProSe services" },
    { what := "the UE is authorised for 5G ProSe Direct Discovery", ie := ["5G ProSe Direct Discovery"] },
    { what := "the UE is authorised for 5G ProSe Direct Communication", ie := ["5G ProSe Direct Communication"] }]

/-! ## 9.3.1.296 Path Addition Information -/

/-- The table of 9.3.1.296. -/
def pathAdditionInformationIeTable : List Row := [
  .choice "Path Addition Information" .mandatory none [
    .group "Indirect Path Addition" .alternative none [
      must_ "Target Relay UE ID" (.bits 24 24),
      must_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267")],
    or_ "Direct Path Addition" .parts,
    .group "N3C Indirect Path Addition" .alternative none [
      must_ "Target Relay UE ID" (.elsewhere "38.473 9.3.1.5")]]]

/-- The IEs of the messages that are this element. -/
def pathAdditionInformationIePlaces : ElementPlaces := { ends := [["Path Addition Information"]] }

/-- What the sender says by the element of 9.3.1.296. -/
def pathAdditionInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is for the addition of a path in multi-path" },
    { ie := ["N3C Indirect Path Addition", "Target Relay UE ID"], written := .any, fact := "it is the gNB-DU UE F1AP ID of the MP Relay UE with N3C" },
    { ie := ["Indirect Path Addition", "Target Relay UE ID"], written := .any, fact := "it has the value of SL-SourceIdentity of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def pathAdditionInformationIeExample : ElementSent "Path Addition Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "N3C Indirect Path Addition" [num "Target Relay UE ID" 1]]
  facts := [
    { what := "it is for the addition of a path in multi-path" },
    { what := "it is the gNB-DU UE F1AP ID of the MP Relay UE with N3C", ie := ["N3C Indirect Path Addition", "Target Relay UE ID"] }]

/-! ## 9.3.1.323 NR A2X Services Authorized -/

/-- The table of 9.3.1.323. -/
def nrA2xServicesAuthorizedIeTable : List Row := [
  may_ "Aerial UE" (.words ["authorized", "not authorized"]),
  may_ "Aerial Controller UE" (.words ["authorized", "not authorized"])]

/-- The IEs of the messages that are this element. -/
def nrA2xServicesAuthorizedIePlaces : ElementPlaces := { ends := [["NR A2X Services Authorized"]] }

/-- What the sender says by the element of 9.3.1.323. -/
def nrA2xServicesAuthorizedIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about what the UE may do on the NR sidelink for A2X services" },
    { ie := ["Aerial UE"], written := (.word "authorized"), fact := "the UE is authorised as an Aerial UE" },
    { ie := ["Aerial UE"], written := (.word "not authorized"), fact := "the UE is authorised as an Aerial UE", so := false },
    { ie := ["Aerial Controller UE"], written := (.word "authorized"), fact := "the UE is authorised as an Aerial Controller UE" },
    { ie := ["Aerial Controller UE"], written := (.word "not authorized"), fact := "the UE is authorised as an Aerial Controller UE", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def nrA2xServicesAuthorizedIeExample : ElementSent "NR A2X Services Authorized" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Aerial UE" "authorized", word "Aerial Controller UE" "authorized"]
  facts := [
    { what := "it is about what the UE may do on the NR sidelink for A2X services" },
    { what := "the UE is authorised as an Aerial UE", ie := ["Aerial UE"] },
    { what := "the UE is authorised as an Aerial Controller UE", ie := ["Aerial Controller UE"] }]

/-! ## 9.3.1.324 LTE A2X Services Authorized -/

/-- The table of 9.3.1.324.
Differs: FiveG.F1ap.nrA2xServicesAuthorizedIeTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def lteA2xServicesAuthorizedIeTable : List Row := [
  may_ "Aerial UE" (.words ["authorized", "not authorized"]),
  may_ "Aerial Controller UE" (.words ["authorized", "not authorized"])]

/-- The IEs of the messages that are this element. -/
def lteA2xServicesAuthorizedIePlaces : ElementPlaces := { ends := [["LTE A2X Services Authorized"]] }

/-- What the sender says by the element of 9.3.1.324. -/
def lteA2xServicesAuthorizedIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about what the UE may do on the LTE sidelink for A2X services" },
    { ie := ["Aerial UE"], written := (.word "authorized"), fact := "the UE is authorised as an Aerial UE" },
    { ie := ["Aerial UE"], written := (.word "not authorized"), fact := "the UE is authorised as an Aerial UE", so := false },
    { ie := ["Aerial Controller UE"], written := (.word "authorized"), fact := "the UE is authorised as an Aerial Controller UE" },
    { ie := ["Aerial Controller UE"], written := (.word "not authorized"), fact := "the UE is authorised as an Aerial Controller UE", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def lteA2xServicesAuthorizedIeExample : ElementSent "LTE A2X Services Authorized" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Aerial UE" "authorized", word "Aerial Controller UE" "authorized"]
  facts := [
    { what := "it is about what the UE may do on the LTE sidelink for A2X services" },
    { what := "the UE is authorised as an Aerial UE", ie := ["Aerial UE"] },
    { what := "the UE is authorised as an Aerial Controller UE", ie := ["Aerial Controller UE"] }]

/-! ## 9.3.1.331 Ranging and Sidelink Positioning Service Information -/

/-- The table of 9.3.1.331. -/
def rangingAndSidelinkPositioningServiceInformationIeTable : List Row := [
  must_ "Sidelink Positioning and Ranging Authorized" (.words ["authorized", "not authorized"]),
  may_ "RSPP Transport QoS Parameters" (.elsewhere "38.473 9.3.1.332")]

/-- The IEs of the messages that are this element. -/
def rangingAndSidelinkPositioningServiceInformationIePlaces : ElementPlaces := { ends := [["Ranging and Sidelink Positioning Service Information"]] }

/-- What the sender says by the element of 9.3.1.331. -/
def rangingAndSidelinkPositioningServiceInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is for the Ranging and Sidelink Positioning service of the UE" },
    { ie := ["Sidelink Positioning and Ranging Authorized"], written := (.word "authorized"), fact := "the UE is authorised for the communication resources of RSPP and the SL-PRS resources" },
    { ie := ["Sidelink Positioning and Ranging Authorized"], written := (.word "not authorized"), fact := "the UE is authorised for the communication resources of RSPP and the SL-PRS resources", so := false }]

/-- What the receiver does with the element of 9.3.1.331, or with these IEs of it. -/
def rangingAndSidelinkPositioningServiceInformationIeDuties : List ReceiverDuty := [
    { ie := ["RSPP Transport QoS Parameters"], deed := "applies the IE", when := (.not (.is "Sidelink Positioning and Ranging Authorized" ["authorized"])), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def rangingAndSidelinkPositioningServiceInformationIeExample : ElementSent "Ranging and Sidelink Positioning Service Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Sidelink Positioning and Ranging Authorized" "not authorized", num "RSPP Transport QoS Parameters" 7]
  facts := [
    { what := "it is for the Ranging and Sidelink Positioning service of the UE" },
    { what := "the UE is authorised for the communication resources of RSPP and the SL-PRS resources", yes := false, ie := ["Sidelink Positioning and Ranging Authorized"] }]

/-! ## 9.3.1.332 RSPP Transport QoS Parameters -/

/-- The table of 9.3.1.332. -/
def rsppTransportQosParametersIeTable : List Row := [
  .list "RSPP Transport QoS Flow List" .mandatory none "RSPP Transport QoS Flow Item" none 1 2048 [
    must_ "PQI" (.integer [(0, 255)]),
    .group "RSPP Transport Bit Rates" .optional none [
      must_ "Guaranteed Flow Bit Rate" (.elsewhere "38.473 9.3.1.22"),
      must_ "Maximum Flow Bit Rate" (.elsewhere "38.473 9.3.1.22")],
    may_ "Range" (.words ["m50", "m80", "m180", "m200", "m350", "m400", "m500", "m700", "m1000"])],
  may_ "RSPP Transport Link Aggregate Bit Rates" (.elsewhere "38.473 9.3.1.22")]

/-- The IEs of the messages that are this element. -/
def rsppTransportQosParametersIePlaces : ElementPlaces := { ends := [["RSPP Transport QoS Parameters"]] }

/-- What the sender says by the element of 9.3.1.332. -/
def rsppTransportQosParametersIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the QoS parameters of the RSPP transport" },
    { ie := ["RSPP Transport QoS Flow List", "PQI"], written := .any, fact := "it is a special 5QI, as TS 23.501 has it" },
    { ie := ["RSPP Transport QoS Flow List", "RSPP Transport Bit Rates", "Guaranteed Flow Bit Rate"], written := .any, fact := "it is the guaranteed bit rate of TS 23.501 of the RSPP QoS flow" },
    { ie := ["RSPP Transport QoS Flow List", "RSPP Transport Bit Rates", "Maximum Flow Bit Rate"], written := .any, fact := "it is the maximum bit rate of TS 23.501 of the RSPP QoS flow" }]

/-- What the receiver does with the element of 9.3.1.332, or with these IEs of it. -/
def rsppTransportQosParametersIeDuties : List ReceiverDuty := [
    { ie := ["RSPP Transport QoS Flow List", "RSPP Transport Bit Rates"], deed := "applies the IE though the QoS flow is not a GBR one", yes := false },
    { ie := ["RSPP Transport QoS Flow List", "Range"], deed := "applies the IE though the traffic is not groupcast", yes := false },
    { ie := ["RSPP Transport Link Aggregate Bit Rates"], deed := "applies the IE though the QoS flow is a GBR one", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def rsppTransportQosParametersIeExample : ElementSent "RSPP Transport QoS Parameters" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "RSPP Transport QoS Flow List" [[num "PQI" 1, group "RSPP Transport Bit Rates" [num "Guaranteed Flow Bit Rate" 1, num "Maximum Flow Bit Rate" 1], word "Range" "m50"]], num "RSPP Transport Link Aggregate Bit Rates" 1]
  facts := [
    { what := "these are the QoS parameters of the RSPP transport" },
    { what := "it is a special 5QI, as TS 23.501 has it", ie := ["RSPP Transport QoS Flow List", "PQI"], place := [1] },
    { what := "it is the guaranteed bit rate of TS 23.501 of the RSPP QoS flow", ie := ["RSPP Transport QoS Flow List", "RSPP Transport Bit Rates", "Guaranteed Flow Bit Rate"], place := [1] }]

end FiveG.F1ap
