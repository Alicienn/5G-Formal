import FiveG.F1ap.Elements

/-! F1AP, QoS of flows and bearers: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.19 E-UTRAN QoS -/

/-- The table of 9.3.1.19. -/
def eUtranQosIeTable : List Row := [
  must_ "QCI" (.integer [(0, 255)]),
  must_ "Allocation and Retention Priority" (.elsewhere "38.473 9.3.1.20"),
  may_ "GBR QoS Information" (.elsewhere "38.473 9.3.1.21"),
  may_ "ENB DL Transport Layer Address" (.elsewhere "38.473 9.3.2.3") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def eUtranQosIePlaces : ElementPlaces := { ends := [["E-UTRAN QoS"], ["E-UTRAN BH RLC CH QoS"]] }

/-- When these IEs of 9.3.1.19 are there. -/
def eUtranQosIeConditions : List PresenceCondition := [
    { ie := ["GBR QoS Information"], when := (.fact "the bearer is a GBR one") },
    { ie := ["ENB DL Transport Layer Address"], when := (.fact "the bearer is an SCG bearer that ends in the MN") }]

/-- What the sender says by the element of 9.3.1.19. -/
def eUtranQosIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the QoS of a DRB or of a BH RLC channel, for the EN-DC case" },
    { ie := ["QCI"], written := .any, fact := "this is the QoS Class Identifier of TS 23.401, with the range and the coding of TS 23.203; for a BH RLC channel, its Packet Delay Budget is the longest that a packet may be delayed between the gNB-DU and the child IAB-MT" },
    { ie := ["ENB DL Transport Layer Address"], written := .any, fact := "this is the DL transport layer address of the node where the PDCP ends" }]

/-- What the receiver does with the element of 9.3.1.19, or with these IEs of it. -/
def eUtranQosIeDuties : List ReceiverDuty := [
    { ie := ["GBR QoS Information"], deed := "uses the IE though the bearer is not a GBR one", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def eUtranQosIeExample : ElementSent "E-UTRAN QoS" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "QCI" 1, num "Allocation and Retention Priority" 7, num "GBR QoS Information" 7, word "ENB DL Transport Layer Address" "0"]
  criticality := [("ENB DL Transport Layer Address", .ignore)]
  facts := [
    { what := "the bearer is a GBR one" },
    { what := "the bearer is an SCG bearer that ends in the MN" },
    { what := "this is the QoS of a DRB or of a BH RLC channel, for the EN-DC case" },
    { what := "this is the QoS Class Identifier of TS 23.401, with the range and the coding of TS 23.203; for a BH RLC channel, its Packet Delay Budget is the longest that a packet may be delayed between the gNB-DU and the child IAB-MT", ie := ["QCI"] },
    { what := "this is the DL transport layer address of the node where the PDCP ends", ie := ["ENB DL Transport Layer Address"] }]

/-! ## 9.3.1.20 Allocation and Retention Priority -/

/-- The table of 9.3.1.20. -/
def allocationAndRetentionPriorityIeTable : List Row := [
  must_ "Priority Level" (.integer [(0, 15)]),
  must_ "Pre-emption Capability" (.words ["shall not trigger pre-emption", "may trigger pre-emption"]),
  must_ "Pre-emption Vulnerability" (.words ["not pre-emptable", "pre-emptable"])]

/-- The IEs of the messages that are this element. -/
def allocationAndRetentionPriorityIePlaces : ElementPlaces := { ends := [["Allocation and Retention Priority"]] }

/-- What the sender says by the element of 9.3.1.20. -/
def allocationAndRetentionPriorityIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how much the E-RAB matters beside other ones when radio access bearers are allocated and kept" },
    { ie := ["Priority Level"], written := .any, fact := "it is the priority of allocation and retention: from 1, the highest, to 14, the lowest" },
    { ie := ["Priority Level"], written := (.number 15), fact := "the E-RAB has no priority" },
    { ie := ["Pre-emption Capability"], written := .any, fact := "it counts for the allocation of resources to the E-RAB" },
    { ie := ["Pre-emption Vulnerability"], written := .any, fact := "it counts as long as the E-RAB lasts, unless it is modified" }]

/-- What the receiver does when an IE of 9.3.1.20 is a certain number. -/
def allocationAndRetentionPriorityIeNumberDuties : List NumberDuty := [
    { ie := ["Priority Level"], number := 0, deed := "treats the value 0 as a logical error" }]

/-- What the receiver does with the element of 9.3.1.20, or with these IEs of it. -/
def allocationAndRetentionPriorityIeDuties : List ReceiverDuty := [
    { ie := ["Pre-emption Capability"], deed := "lets the E-RAB pre-empt other E-RABs", when := (.is "Pre-emption Capability" ["shall not trigger pre-emption"]), yes := false },
    { ie := ["Pre-emption Vulnerability"], deed := "lets other E-RABs pre-empt the E-RAB", when := (.is "Pre-emption Vulnerability" ["not pre-emptable"]), yes := false }]

/-- What the receiver may do with the element of 9.3.1.20. -/
def allocationAndRetentionPriorityIeLiberties : List ReceiverDuty := [
    { ie := ["Pre-emption Capability"], deed := "lets the E-RAB pre-empt other E-RABs", when := (.both (.is "Pre-emption Capability" ["may trigger pre-emption"]) (.not (.is "Pre-emption Capability" ["shall not trigger pre-emption"]))) },
    { ie := ["Pre-emption Vulnerability"], deed := "lets other E-RABs pre-empt the E-RAB", when := (.both (.is "Pre-emption Vulnerability" ["pre-emptable"]) (.not (.is "Pre-emption Vulnerability" ["not pre-emptable"]))) }]

/-- An example of this element, with what the sender of the message knows. -/
def allocationAndRetentionPriorityIeExample : ElementSent "Allocation and Retention Priority" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Priority Level" 0, word "Pre-emption Capability" "shall not trigger pre-emption", word "Pre-emption Vulnerability" "pre-emptable"]
  facts := [
    { what := "this is how much the E-RAB matters beside other ones when radio access bearers are allocated and kept" },
    { what := "it is the priority of allocation and retention: from 1, the highest, to 14, the lowest", ie := ["Priority Level"] },
    { what := "it counts for the allocation of resources to the E-RAB", ie := ["Pre-emption Capability"] }]

/-! ## 9.3.1.21 GBR QoS Information -/

/-- The table of 9.3.1.21. -/
def gbrQosInformationIeTable : List Row := [
  must_ "E-RAB Maximum Bit Rate Downlink" (.elsewhere "38.473 9.3.1.22"),
  must_ "E-RAB Maximum Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22"),
  must_ "E-RAB Guaranteed Bit Rate Downlink" (.elsewhere "38.473 9.3.1.22"),
  must_ "E-RAB Guaranteed Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22")]

/-- The IEs of the messages that are this element. -/
def gbrQosInformationIePlaces : ElementPlaces := { ends := [["GBR QoS Information"]] }

/-- What the sender says by the element of 9.3.1.21. -/
def gbrQosInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the greatest and the guaranteed bit rates of a GBR E-RAB, for both directions" },
    { ie := ["E-RAB Maximum Bit Rate Downlink"], written := .any, fact := "this is the greatest bit rate of the bearer from the EPC to the E-UTRAN" },
    { ie := ["E-RAB Guaranteed Bit Rate Downlink"], written := .any, fact := "this is the bit rate guaranteed to the bearer from the EPC to the E-UTRAN, as far as there is data to deliver" },
    { ie := ["E-RAB Maximum Bit Rate Uplink"], written := .any, fact := "this is the greatest bit rate of the bearer from the E-UTRAN to the EPC" },
    { ie := ["E-RAB Guaranteed Bit Rate Uplink"], written := .any, fact := "this is the bit rate guaranteed to the bearer from the E-UTRAN to the EPC, as far as there is data to deliver" }]

/-- An example of this element, with what the sender of the message knows. -/
def gbrQosInformationIeExample : ElementSent "GBR QoS Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "E-RAB Maximum Bit Rate Downlink" 1, num "E-RAB Maximum Bit Rate Uplink" 1, num "E-RAB Guaranteed Bit Rate Downlink" 1, num "E-RAB Guaranteed Bit Rate Uplink" 1]
  facts := [
    { what := "these are the greatest and the guaranteed bit rates of a GBR E-RAB, for both directions" },
    { what := "this is the greatest bit rate of the bearer from the EPC to the E-UTRAN", ie := ["E-RAB Maximum Bit Rate Downlink"] },
    { what := "this is the bit rate guaranteed to the bearer from the EPC to the E-UTRAN, as far as there is data to deliver", ie := ["E-RAB Guaranteed Bit Rate Downlink"] }]

/-! ## 9.3.1.22 Bit Rate -/

/-- The table of 9.3.1.22. The element is this row: the message writes it once, under its own name for it. -/
def bitRateIeTable : List Row := [
  must_ "Bit Rate" (.integer [(0, 4000000000000)])]

/-- The IEs of the messages that are this element. -/
def bitRateIePlaces : ElementPlaces := { ends := [["E-RAB Maximum Bit Rate Downlink"], ["E-RAB Maximum Bit Rate Uplink"], ["E-RAB Guaranteed Bit Rate Downlink"], ["E-RAB Guaranteed Bit Rate Uplink"], ["Maximum Flow Bit Rate Downlink"], ["Maximum Flow Bit Rate Uplink"], ["Guaranteed Flow Bit Rate Downlink"], ["Guaranteed Flow Bit Rate Uplink"], ["UL PDU Session Aggregate Maximum Bit Rate"], ["gNB-DU UE Aggregate Maximum Bit Rate Uplink"], ["NR UE Sidelink Aggregate Maximum Bit Rate"], ["LTE UE Sidelink Aggregate Maximum Bit Rate"], ["PC5 Link Aggregate Bit Rate"], ["Guaranteed Flow Bit Rate"], ["Maximum Flow Bit Rate"], ["5G ProSe UE PC5 Aggregate Maximum Bit Rate"], ["5G ProSe PC5 Link Aggregate Bit Rate"], ["UE Slice Maximum Bit Rate Uplink"], ["NR UE Sidelink Aggregate Maximum Bit Rate for A2X"], ["LTE UE Sidelink Aggregate Maximum Bit Rate for A2X"], ["RSPP Transport Link Aggregate Bit Rates"]], shape := .single "Bit Rate" }

/-- What the sender says by the element of 9.3.1.22. -/
def bitRateIeMeanings : List MessageMeaning := [
    { ie := ["Bit Rate"], written := .any, fact := "it is the number of bits that the NG-RAN delivers in UL, or that are delivered to it in DL, in a time, divided by this time" },
    { ie := ["Bit Rate"], written := .any, fact := "its unit is bit/s" }]

/-- An example of this element, with what the sender of the message knows. -/
def bitRateIeExample : ElementSent "Bit Rate" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Bit Rate" 1]
  facts := [
    { what := "it is the number of bits that the NG-RAN delivers in UL, or that are delivered to it in DL, in a time, divided by this time", ie := ["Bit Rate"] },
    { what := "its unit is bit/s", ie := ["Bit Rate"] }]

/-! ## 9.3.1.45 QoS Flow Level QoS Parameters -/

/-- The table of 9.3.1.45. -/
def qosFlowLevelQosParametersIeTable : List Row := [
  .choice "QoS Characteristics" .mandatory none [
    .group "Non-dynamic 5QI" .alternative none [
      must_ "Non Dynamic 5QI Descriptor" (.elsewhere "38.473 9.3.1.49")],
    .group "Dynamic 5QI" .alternative none [
      must_ "Dynamic 5QI Descriptor" (.elsewhere "38.473 9.3.1.47")]],
  must_ "NG-RAN Allocation and Retention Priority" (.elsewhere "38.473 9.3.1.48"),
  may_ "GBR QoS Flow Information" (.elsewhere "38.473 9.3.1.46"),
  may_ "Reflective QoS Attribute" (.words ["subject to"]),
  may_ "PDU Session ID" (.integer [(0, 255)]) (some .ignore),
  may_ "UL PDU Session Aggregate Maximum Bit Rate" (.elsewhere "38.473 9.3.1.22") (some .ignore),
  may_ "QoS Monitoring Request" (.words ["UL", "DL", "Both", "stop"]) (some .ignore),
  may_ "PDCP Terminating Node DL Transport Layer Address" (.elsewhere "38.473 9.3.2.3") (some .ignore),
  .group "PDU Set QoS Parameters" .optional (some .ignore) [
    may_ "UL PDU Set QoS Information" (.elsewhere "38.473 9.3.1.319"),
    may_ "DL PDU Set QoS Information" (.elsewhere "38.473 9.3.1.319")],
  may_ "MMSID" (.octets (some (1, 1))) (some .ignore),
  may_ "Indication of Bitrate Adaptation" (.words ["uplink"]) (some .ignore),
  may_ "DL PDU Set Information Marking Support Indication" (.words ["true"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def qosFlowLevelQosParametersIePlaces : ElementPlaces := { ends := [["DRB QoS"], ["QoS Flow Level QoS Parameters"], ["BH RLC CH QoS"], ["Uu RLC Channel QoS"], ["PC5 RLC Channel QoS"], ["MRB QoS Information"], ["MBS QoS Flow Level QoS Parameters"]] }

/-- When these IEs of 9.3.1.45 are there. -/
def qosFlowLevelQosParametersIeConditions : List PresenceCondition := [
    { ie := ["GBR QoS Flow Information"], when := (.fact "the QoS flow is a GBR one") },
    { ie := ["PDCP Terminating Node DL Transport Layer Address"], when := (.fact "the bearer is an SCG bearer that ends in the MN, or an MCG bearer that ends in the SN") }]

/-- What the sender says by the element of 9.3.1.45. -/
def qosFlowLevelQosParametersIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the QoS of a QoS flow, of a DRB, of a BH RLC channel, of a Uu Relay RLC channel, of a PC5 Relay RLC channel or of an MRB" },
    { ie := ["UL PDU Session Aggregate Maximum Bit Rate"], written := .any, fact := "this is the uplink aggregate maximum bit rate of the PDU session in question" },
    { ie := ["QoS Monitoring Request"], written := (.word "UL"), fact := "the UL delay of the QoS flow is to be measured" },
    { ie := ["QoS Monitoring Request"], written := (.word "DL"), fact := "the DL delay of the QoS flow is to be measured" },
    { ie := ["QoS Monitoring Request"], written := (.word "Both"), fact := "the UL and the DL delay of the QoS flow are to be measured" },
    { ie := ["QoS Monitoring Request"], written := (.word "stop"), fact := "the QoS monitoring of the QoS flow is to stop" },
    { ie := ["PDCP Terminating Node DL Transport Layer Address"], written := .any, fact := "this is the DL transport layer address of the node where the PDCP ends" },
    { ie := ["MMSID"], written := .any, fact := "it is the multi-modal service ID of the application: the QoS flows that have it belong to one multi-modal service, as TS 23.501 has it" },
    { ie := ["Indication of Bitrate Adaptation"], written := (.word "uplink"), fact := "the QoS flow allows its rate to be adapted in the uplink" }]

/-- What the receiver does with the element of 9.3.1.45, or with these IEs of it. -/
def qosFlowLevelQosParametersIeDuties : List ReceiverDuty := [
    { ie := ["GBR QoS Flow Information"], deed := "uses the IE though the QoS flow is not a GBR one", yes := false },
    { ie := ["Reflective QoS Attribute"], deed := "uses the IE though the QoS flow is a GBR one", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def qosFlowLevelQosParametersIeExample : ElementSent "QoS Flow Level QoS Parameters" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Non-dynamic 5QI" [num "Non Dynamic 5QI Descriptor" 7], num "NG-RAN Allocation and Retention Priority" 7, num "GBR QoS Flow Information" 7, word "Reflective QoS Attribute" "subject to", num "UL PDU Session Aggregate Maximum Bit Rate" 1, word "QoS Monitoring Request" "UL", word "PDCP Terminating Node DL Transport Layer Address" "0"]
  criticality := [("PDU Session ID", .ignore), ("UL PDU Session Aggregate Maximum Bit Rate", .ignore)]
  facts := [
    { what := "the QoS flow is a GBR one" },
    { what := "the bearer is an SCG bearer that ends in the MN, or an MCG bearer that ends in the SN" },
    { what := "this is the QoS of a QoS flow, of a DRB, of a BH RLC channel, of a Uu Relay RLC channel, of a PC5 Relay RLC channel or of an MRB" },
    { what := "this is the uplink aggregate maximum bit rate of the PDU session in question", ie := ["UL PDU Session Aggregate Maximum Bit Rate"] },
    { what := "the UL delay of the QoS flow is to be measured", ie := ["QoS Monitoring Request"] }]

/-! ## 9.3.1.46 GBR QoS Flow Information -/

/-- The table of 9.3.1.46. -/
def gbrQosFlowInformationIeTable : List Row := [
  must_ "Maximum Flow Bit Rate Downlink" (.elsewhere "38.473 9.3.1.22"),
  must_ "Maximum Flow Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22"),
  must_ "Guaranteed Flow Bit Rate Downlink" (.elsewhere "38.473 9.3.1.22"),
  must_ "Guaranteed Flow Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22"),
  may_ "Maximum Packet Loss Rate Downlink" (.elsewhere "38.473 9.3.1.50"),
  may_ "Maximum Packet Loss Rate Uplink" (.elsewhere "38.473 9.3.1.50"),
  may_ "Alternative QoS Parameters Set List" (.elsewhere "38.473 9.3.1.125") (some .ignore),
  .group "Monitoring Request on Available Bitrate" .optional (some .ignore) [
    must_ "Monitoring Request" (.words ["ul", "dl", "both", "stop"]),
    if_ "DL Available Bitrate Report Thresholds" (.elsewhere "38.473 9.3.1.353"),
    if_ "UL Available Bitrate Report Thresholds" (.elsewhere "38.473 9.3.1.353")]]

/-- The IEs of the messages that are this element. -/
def gbrQosFlowInformationIePlaces : ElementPlaces := { ends := [["GBR QoS Flow Information"]] }

/-- When these IEs of 9.3.1.46 are there. -/
def gbrQosFlowInformationIeConditions : List PresenceCondition := [
    { ie := ["Monitoring Request on Available Bitrate", "DL Available Bitrate Report Thresholds"], when := (.is "Monitoring Request" ["dl", "both"]) },
    { ie := ["Monitoring Request on Available Bitrate", "UL Available Bitrate Report Thresholds"], when := (.is "Monitoring Request" ["ul", "both"]) }]

/-- What the sender says by the element of 9.3.1.46. -/
def gbrQosFlowInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the QoS parameters of a GBR QoS flow or of a GBR bearer, for both directions" },
    { ie := ["Maximum Flow Bit Rate Downlink"], written := .any, fact := "this is the greatest bit rate in the downlink" },
    { ie := ["Guaranteed Flow Bit Rate Downlink"], written := .any, fact := "this is the bit rate guaranteed in the downlink, as far as there is data to deliver" },
    { ie := ["Maximum Packet Loss Rate Downlink"], written := .any, fact := "this is the highest rate of lost packets that can be tolerated in the downlink" },
    { ie := ["Maximum Flow Bit Rate Uplink"], written := .any, fact := "this is the greatest bit rate in the uplink" },
    { ie := ["Guaranteed Flow Bit Rate Uplink"], written := .any, fact := "this is the bit rate guaranteed in the uplink, as far as there is data to deliver" },
    { ie := ["Maximum Packet Loss Rate Uplink"], written := .any, fact := "this is the highest rate of lost packets that can be tolerated in the uplink" },
    { ie := ["Alternative QoS Parameters Set List"], written := .any, fact := "these are other sets of QoS parameters for the QoS flow" },
    { ie := ["Monitoring Request on Available Bitrate", "Monitoring Request"], written := (.word "ul"), fact := "the UL bitrate available to the QoS flow is to be monitored and reported" },
    { ie := ["Monitoring Request on Available Bitrate", "Monitoring Request"], written := (.word "dl"), fact := "the DL bitrate available to the QoS flow is to be monitored and reported" },
    { ie := ["Monitoring Request on Available Bitrate", "Monitoring Request"], written := (.word "both"), fact := "the UL and the DL bitrate available to the QoS flow are to be monitored and reported" },
    { ie := ["Monitoring Request on Available Bitrate", "Monitoring Request"], written := (.word "stop"), fact := "the monitoring of the available bitrate is to stop" },
    { ie := ["Monitoring Request on Available Bitrate", "DL Available Bitrate Report Thresholds"], written := .any, fact := "these are the DL thresholds at which the available bitrate is reported, as TS 23.501 has it" },
    { ie := ["Monitoring Request on Available Bitrate", "UL Available Bitrate Report Thresholds"], written := .any, fact := "these are the UL thresholds at which the available bitrate is reported, as TS 23.501 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def gbrQosFlowInformationIeExample : ElementSent "GBR QoS Flow Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Maximum Flow Bit Rate Downlink" 1, num "Maximum Flow Bit Rate Uplink" 1, num "Guaranteed Flow Bit Rate Downlink" 1, num "Guaranteed Flow Bit Rate Uplink" 1, group "Monitoring Request on Available Bitrate" [word "Monitoring Request" "ul", list "UL Available Bitrate Report Thresholds" [[num "Reporting Threshold" 1]]]]
  criticality := [("Alternative QoS Parameters Set List", .ignore), ("Monitoring Request on Available Bitrate", .ignore)]
  facts := [
    { what := "these are the QoS parameters of a GBR QoS flow or of a GBR bearer, for both directions" },
    { what := "this is the greatest bit rate in the downlink", ie := ["Maximum Flow Bit Rate Downlink"] },
    { what := "this is the bit rate guaranteed in the downlink, as far as there is data to deliver", ie := ["Guaranteed Flow Bit Rate Downlink"] }]

/-! ## 9.3.1.47 Dynamic 5QI Descriptor -/

/-- The table of 9.3.1.47. -/
def dynamic5qiDescriptorIeTable : List Row := [
  must_ "QoS Priority Level" (.integer [(1, 127)]),
  must_ "Packet Delay Budget" (.elsewhere "38.473 9.3.1.51"),
  must_ "Packet Error Rate" (.elsewhere "38.473 9.3.1.52"),
  may_ "5QI" (.integer [(0, 255)]),
  if_ "Delay Critical" (.words ["delay critical", "non-delay critical"]),
  if_ "Averaging Window" (.elsewhere "38.473 9.3.1.53"),
  may_ "Maximum Data Burst Volume" (.elsewhere "38.473 9.3.1.54"),
  may_ "Extended Packet Delay Budget" (.elsewhere "38.473 9.3.1.145") (some .ignore),
  may_ "CN Packet Delay Budget Downlink" (.elsewhere "38.473 9.3.1.145") (some .ignore),
  may_ "CN Packet Delay Budget Uplink" (.elsewhere "38.473 9.3.1.145") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def dynamic5qiDescriptorIePlaces : ElementPlaces := { ends := [["Dynamic 5QI Descriptor"]], looksAround := true }

/-- When these IEs of 9.3.1.47 are there. -/
def dynamic5qiDescriptorIeConditions : List PresenceCondition := [
    { ie := ["Delay Critical"], when := (.top (.inside "around it" (.has "GBR QoS Flow Information"))) },
    { ie := ["Averaging Window"], when := (.top (.inside "around it" (.has "GBR QoS Flow Information"))) }]

/-- IEs of 9.3.1.47 that are there when something is so; the clause says nothing of the other cases. -/
def dynamic5qiDescriptorIeCalled : List PresenceCondition := [
    { ie := ["Maximum Data Burst Volume"], when := (.is "Delay Critical" ["delay critical"]) }]

/-- IEs of 9.3.1.47 that may be there when something is so. -/
def dynamic5qiDescriptorIeAllowed : List PresenceCondition := [
    { ie := ["CN Packet Delay Budget Downlink"], when := (.top (.inside "around it" (.has "GBR QoS Flow Information"))) },
    { ie := ["CN Packet Delay Budget Uplink"], when := (.top (.inside "around it" (.has "GBR QoS Flow Information"))) }]

/-- What the sender says by the element of 9.3.1.47. -/
def dynamic5qiDescriptorIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the QoS characteristics of a 5QI that is not standardized or not pre-configured, for both directions" },
    { ie := ["Packet Delay Budget"], written := .any, fact := "it is the longest that a packet may be delayed: for IAB, between the IAB-DU or the IAB-donor-DU and its child IAB-MT, or between the IAB-DU and the UE that it serves; for a PC5 Relay RLC channel, between the L2 U2N relay UE and the L2 U2N remote UE; for a Uu Relay RLC channel, between the gNB-DU and the L2 U2N relay UE" },
    { ie := ["5QI"], written := .any, fact := "this 5QI was assigned dynamically" },
    { ie := ["Extended Packet Delay Budget"], written := .any, fact := "this is the packet delay budget of TS 23.501" },
    { ie := ["CN Packet Delay Budget Downlink"], written := .any, fact := "this is the core network packet delay budget in the downlink" },
    { ie := ["CN Packet Delay Budget Uplink"], written := .any, fact := "this is the core network packet delay budget in the uplink" }]

/-- What the receiver does with the element of 9.3.1.47, or with these IEs of it. -/
def dynamic5qiDescriptorIeDuties : List ReceiverDuty := [
    { ie := ["Packet Delay Budget"], deed := "uses the IE", when := (.has "Extended Packet Delay Budget"), yes := false },
    { ie := ["Maximum Data Burst Volume"], deed := "uses the IE", when := (.not (.is "Delay Critical" ["delay critical"])), yes := false },
    { ie := ["CN Packet Delay Budget Downlink"], deed := "uses the IE", when := (.not (.top (.inside "around it" (.has "GBR QoS Flow Information")))), yes := false },
    { ie := ["CN Packet Delay Budget Uplink"], deed := "uses the IE", when := (.not (.top (.inside "around it" (.has "GBR QoS Flow Information")))), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def dynamic5qiDescriptorIeExample : ElementSent "Dynamic 5QI Descriptor" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, num "5QI" 1, word "Delay Critical" "delay critical", num "Averaging Window" 1, num "Maximum Data Burst Volume" 1, num "Extended Packet Delay Budget" 1, num "CN Packet Delay Budget Downlink" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "GBR QoS Flow Information" []]]
  criticality := [("Extended Packet Delay Budget", .ignore), ("CN Packet Delay Budget Downlink", .ignore)]
  facts := [
    { what := "these are the QoS characteristics of a 5QI that is not standardized or not pre-configured, for both directions" },
    { what := "it is the longest that a packet may be delayed: for IAB, between the IAB-DU or the IAB-donor-DU and its child IAB-MT, or between the IAB-DU and the UE that it serves; for a PC5 Relay RLC channel, between the L2 U2N relay UE and the L2 U2N remote UE; for a Uu Relay RLC channel, between the gNB-DU and the L2 U2N relay UE", ie := ["Packet Delay Budget"] },
    { what := "this 5QI was assigned dynamically", ie := ["5QI"] }]

/-! ## 9.3.1.48 NG-RAN Allocation and Retention Priority -/

/-- The table of 9.3.1.48.
Differs: FiveG.F1ap.allocationAndRetentionPriorityIeTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def ngRanAllocationAndRetentionPriorityIeTable : List Row := [
  must_ "Priority Level" (.integer [(0, 15)]),
  must_ "Pre-emption Capability" (.words ["shall not trigger pre-emption", "may trigger pre-emption"]),
  must_ "Pre-emption Vulnerability" (.words ["not pre-emptable", "pre-emptable"])]

/-- The IEs of the messages that are this element. -/
def ngRanAllocationAndRetentionPriorityIePlaces : ElementPlaces := { ends := [["NG-RAN Allocation and Retention Priority"]] }

/-- What the sender says by the element of 9.3.1.48. -/
def ngRanAllocationAndRetentionPriorityIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how much a QoS flow or a DRB matters beside other ones when NG-RAN resources are allocated and kept" },
    { ie := ["Priority Level"], written := .any, fact := "it tells how important the request for resources is: 1 is the highest priority, 15 the lowest" },
    { ie := ["Pre-emption Capability"], written := .any, fact := "it counts for the allocation of resources to the QoS flow" },
    { ie := ["Pre-emption Vulnerability"], written := .any, fact := "it counts as long as the QoS flow lasts, unless it is modified" }]

/-- What the receiver does with the element of 9.3.1.48, or with these IEs of it. -/
def ngRanAllocationAndRetentionPriorityIeDuties : List ReceiverDuty := [
    { ie := ["Pre-emption Capability"], deed := "lets the QoS flow pre-empt other QoS flows", when := (.is "Pre-emption Capability" ["shall not trigger pre-emption"]), yes := false },
    { ie := ["Pre-emption Vulnerability"], deed := "lets other QoS flows pre-empt the QoS flow", when := (.is "Pre-emption Vulnerability" ["not pre-emptable"]), yes := false }]

/-- What the receiver may do with the element of 9.3.1.48. -/
def ngRanAllocationAndRetentionPriorityIeLiberties : List ReceiverDuty := [
    { ie := ["Pre-emption Capability"], deed := "lets the QoS flow pre-empt other QoS flows", when := (.both (.is "Pre-emption Capability" ["may trigger pre-emption"]) (.not (.is "Pre-emption Capability" ["shall not trigger pre-emption"]))) },
    { ie := ["Pre-emption Vulnerability"], deed := "lets other QoS flows pre-empt the QoS flow", when := (.both (.is "Pre-emption Vulnerability" ["pre-emptable"]) (.not (.is "Pre-emption Vulnerability" ["not pre-emptable"]))) }]

/-- An example of this element, with what the sender of the message knows. -/
def ngRanAllocationAndRetentionPriorityIeExample : ElementSent "NG-RAN Allocation and Retention Priority" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Priority Level" 1, word "Pre-emption Capability" "shall not trigger pre-emption", word "Pre-emption Vulnerability" "pre-emptable"]
  facts := [
    { what := "this is how much a QoS flow or a DRB matters beside other ones when NG-RAN resources are allocated and kept" },
    { what := "it tells how important the request for resources is: 1 is the highest priority, 15 the lowest", ie := ["Priority Level"] },
    { what := "it counts for the allocation of resources to the QoS flow", ie := ["Pre-emption Capability"] }]

/-! ## 9.3.1.49 Non Dynamic 5QI Descriptor -/

/-- The table of 9.3.1.49. -/
def nonDynamic5qiDescriptorIeTable : List Row := [
  must_ "5QI" (.integer [(0, 255)]),
  may_ "Priority Level" (.integer [(1, 127)]),
  may_ "Averaging Window" (.elsewhere "38.473 9.3.1.53"),
  may_ "Maximum Data Burst Volume" (.elsewhere "38.473 9.3.1.54"),
  may_ "CN Packet Delay Budget Downlink" (.elsewhere "38.473 9.3.1.145") (some .ignore),
  may_ "CN Packet Delay Budget Uplink" (.elsewhere "38.473 9.3.1.145") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def nonDynamic5qiDescriptorIePlaces : ElementPlaces := { ends := [["Non Dynamic 5QI Descriptor"]], looksAround := true }

/-- IEs of 9.3.1.49 that may be there when something is so.
Differs: FiveG.F1ap.dynamic5qiDescriptorIeAllowed, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def nonDynamic5qiDescriptorIeAllowed : List PresenceCondition := [
    { ie := ["CN Packet Delay Budget Downlink"], when := (.top (.inside "around it" (.has "GBR QoS Flow Information"))) },
    { ie := ["CN Packet Delay Budget Uplink"], when := (.top (.inside "around it" (.has "GBR QoS Flow Information"))) }]

/-- What the sender says by the element of 9.3.1.49. -/
def nonDynamic5qiDescriptorIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the QoS characteristics of a standardized or pre-configured 5QI, for both directions" },
    { ie := ["5QI"], written := .any, fact := "this 5QI is a standardized or a pre-configured one; for a BH RLC channel, its Packet Delay Budget is the longest that a packet may be delayed between the gNB-DU and the child IAB-MT" },
    { ie := ["Priority Level"], written := .any, fact := "it takes the place of the standardized or pre-configured value" },
    { ie := ["Averaging Window"], written := .any, fact := "it takes the place of the standardized or pre-configured value" },
    { ie := ["Maximum Data Burst Volume"], written := .any, fact := "it takes the place of the standardized or pre-configured value" },
    { ie := ["CN Packet Delay Budget Downlink"], written := .any, fact := "this is the core network packet delay budget in the downlink" },
    { ie := ["CN Packet Delay Budget Uplink"], written := .any, fact := "this is the core network packet delay budget in the uplink" }]

/-- What the receiver does with the element of 9.3.1.49, or with these IEs of it. -/
def nonDynamic5qiDescriptorIeDuties : List ReceiverDuty := [
    { ie := ["CN Packet Delay Budget Downlink"], deed := "uses the IE", when := (.not (.top (.inside "around it" (.has "GBR QoS Flow Information")))), yes := false },
    { ie := ["CN Packet Delay Budget Uplink"], deed := "uses the IE", when := (.not (.top (.inside "around it" (.has "GBR QoS Flow Information")))), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def nonDynamic5qiDescriptorIeExample : ElementSent "Non Dynamic 5QI Descriptor" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "5QI" 1, num "Priority Level" 1, num "CN Packet Delay Budget Downlink" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "GBR QoS Flow Information" []]]
  criticality := [("CN Packet Delay Budget Downlink", .ignore), ("CN Packet Delay Budget Uplink", .ignore)]
  facts := [
    { what := "these are the QoS characteristics of a standardized or pre-configured 5QI, for both directions" },
    { what := "this 5QI is a standardized or a pre-configured one; for a BH RLC channel, its Packet Delay Budget is the longest that a packet may be delayed between the gNB-DU and the child IAB-MT", ie := ["5QI"] },
    { what := "it takes the place of the standardized or pre-configured value", ie := ["Priority Level"] }]

/-- Another example, for what the one before cannot have. -/
def nonDynamic5qiDescriptorIeExample2 : ElementSent "Non Dynamic 5QI Descriptor" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "5QI" 1, num "CN Packet Delay Budget Downlink" 1, num "CN Packet Delay Budget Uplink" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1]]

/-! ## 9.3.1.50 Maximum Packet Loss Rate -/

/-- The table of 9.3.1.50. The element is this row: the message writes it once, under its own name for it. -/
def maximumPacketLossRateIeTable : List Row := [
  must_ "Maximum Packet Loss Rate" (.integer [(0, 1000)])]

/-- The IEs of the messages that are this element. -/
def maximumPacketLossRateIePlaces : ElementPlaces := { ends := [["Maximum Packet Loss Rate Downlink"], ["Maximum Packet Loss Rate Uplink"]], shape := .single "Maximum Packet Loss Rate" }

/-- What the sender says by the element of 9.3.1.50. -/
def maximumPacketLossRateIeMeanings : List MessageMeaning := [
    { ie := ["Maximum Packet Loss Rate"], written := .any, fact := "this is the maximum packet loss rate: lost packets for a thousand sent" }]

/-- An example of this element, with what the sender of the message knows. -/
def maximumPacketLossRateIeExample : ElementSent "Maximum Packet Loss Rate" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Maximum Packet Loss Rate" 1]
  facts := [
    { what := "this is the maximum packet loss rate: lost packets for a thousand sent", ie := ["Maximum Packet Loss Rate"] }]

/-! ## 9.3.1.51 Packet Delay Budget -/

/-- The table of 9.3.1.51. The element is this row: the message writes it once, under its own name for it. -/
def packetDelayBudgetIeTable : List Row := [
  must_ "Packet Delay Budget" (.integer [(0, 1023)])]

/-- The IEs of the messages that are this element. -/
def packetDelayBudgetIePlaces : ElementPlaces := { ends := [["Packet Delay Budget"]], shape := .single "Packet Delay Budget" }

/-- What the sender says by the element of 9.3.1.51. -/
def packetDelayBudgetIeMeanings : List MessageMeaning := [
    { ie := ["Packet Delay Budget"], written := .any, fact := "this is the packet delay budget of a QoS flow: the longest that a packet may be delayed, in units of 0.5 ms" }]

/-- An example of this element, with what the sender of the message knows. -/
def packetDelayBudgetIeExample : ElementSent "Packet Delay Budget" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Packet Delay Budget" 1]
  facts := [
    { what := "this is the packet delay budget of a QoS flow: the longest that a packet may be delayed, in units of 0.5 ms", ie := ["Packet Delay Budget"] }]

/-! ## 9.3.1.52 Packet Error Rate -/

/-- The table of 9.3.1.52. -/
def packetErrorRateIeTable : List Row := [
  must_ "Scalar" (.integer [(0, 9)]),
  must_ "Exponent" (.integer [(0, 9)])]

/-- The IEs of the messages that are this element. -/
def packetErrorRateIePlaces : ElementPlaces := { ends := [["Packet Error Rate"], ["PDU Set Error Rate Downlink"], ["PDU Set Error Rate Uplink"], ["PDU Set Error Rate"]] }

/-- What the sender says by the element of 9.3.1.52. -/
def packetErrorRateIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the packet error rate of the QoS flow is the Scalar times ten to the power of minus the Exponent" }]

/-- An example of this element, with what the sender of the message knows. -/
def packetErrorRateIeExample : ElementSent "Packet Error Rate" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Scalar" 1, num "Exponent" 1]
  facts := [
    { what := "the packet error rate of the QoS flow is the Scalar times ten to the power of minus the Exponent" }]

/-! ## 9.3.1.53 Averaging Window -/

/-- The table of 9.3.1.53. The element is this row: the message writes it once, under its own name for it. -/
def averagingWindowIeTable : List Row := [
  must_ "Averaging Window" (.integer [(0, 4095)])]

/-- The IEs of the messages that are this element. -/
def averagingWindowIePlaces : ElementPlaces := { ends := [["Averaging Window"]], shape := .single "Averaging Window" }

/-- What the sender says by the element of 9.3.1.53. -/
def averagingWindowIeMeanings : List MessageMeaning := [
    { ie := ["Averaging Window"], written := .any, fact := "this is the averaging window of a QoS flow, in ms" }]

/-- What the receiver does with the element of 9.3.1.53, or with these IEs of it. -/
def averagingWindowIeDuties : List ReceiverDuty := [
    { ie := ["Averaging Window"], deed := "applies the IE though the QoS flow is not a GBR one", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def averagingWindowIeExample : ElementSent "Averaging Window" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Averaging Window" 1]
  facts := [
    { what := "this is the averaging window of a QoS flow, in ms", ie := ["Averaging Window"] }]

/-! ## 9.3.1.54 Maximum Data Burst Volume -/

/-- The table of 9.3.1.54. The element is this row: the message writes it once, under its own name for it. -/
def maximumDataBurstVolumeIeTable : List Row := [
  must_ "Maximum Data Burst Volume" (.integer [(0, 2000000)])]

/-- The IEs of the messages that are this element. -/
def maximumDataBurstVolumeIePlaces : ElementPlaces := { ends := [["Maximum Data Burst Volume"]], shape := .single "Maximum Data Burst Volume" }

/-- What the sender says by the element of 9.3.1.54. -/
def maximumDataBurstVolumeIeMeanings : List MessageMeaning := [
    { ie := ["Maximum Data Burst Volume"], written := .any, fact := "this is the maximum data burst volume of a QoS flow" },
    { ie := ["Maximum Data Burst Volume"], written := .any, fact := "its unit is byte" }]

/-- What the receiver does with the element of 9.3.1.54, or with these IEs of it. -/
def maximumDataBurstVolumeIeDuties : List ReceiverDuty := [
    { ie := ["Maximum Data Burst Volume"], deed := "applies the IE though the QoS flow is not a delay critical GBR one", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def maximumDataBurstVolumeIeExample : ElementSent "Maximum Data Burst Volume" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Maximum Data Burst Volume" 1]
  facts := [
    { what := "this is the maximum data burst volume of a QoS flow", ie := ["Maximum Data Burst Volume"] },
    { what := "its unit is byte", ie := ["Maximum Data Burst Volume"] }]

/-! ## 9.3.1.56 Notification Control -/

/-- The table of 9.3.1.56. The element is this row: the message writes it once, under its own name for it. -/
def notificationControlIeTable : List Row := [
  must_ "Notification Control" (.words ["Active", "Not-Active"])]

/-- The IEs of the messages that are this element. -/
def notificationControlIePlaces : ElementPlaces := { ends := [["Notification Control"]], shape := .single "Notification Control" }

/-- What the sender says by the element of 9.3.1.56. -/
def notificationControlIeMeanings : List MessageMeaning := [
    { ie := ["Notification Control"], written := (.word "Active"), fact := "the notification control of the DRB is active" },
    { ie := ["Notification Control"], written := (.word "Not-Active"), fact := "the notification control of the DRB is not active" }]

/-- An example of this element, with what the sender of the message knows. -/
def notificationControlIeExample : ElementSent "Notification Control" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Notification Control" "Active"]
  facts := [
    { what := "the notification control of the DRB is active", ie := ["Notification Control"] }]

/-! ## 9.3.1.72 QoS Flow Mapping Indication -/

/-- The table of 9.3.1.72. The element is this row: the message writes it once, under its own name for it. -/
def qosFlowMappingIndicationIeTable : List Row := [
  must_ "QoS Flow Mapping Indication" (.words ["ul", "dl"])]

/-- The IEs of the messages that are this element. -/
def qosFlowMappingIndicationIePlaces : ElementPlaces := { ends := [["QoS Flow Mapping Indication"]], shape := .single "QoS Flow Mapping Indication" }

/-- What the sender says by the element of 9.3.1.72. -/
def qosFlowMappingIndicationIeMeanings : List MessageMeaning := [
    { ie := ["QoS Flow Mapping Indication"], written := (.word "ul"), fact := "only the uplink QoS flow is mapped to the DRB" },
    { ie := ["QoS Flow Mapping Indication"], written := (.word "dl"), fact := "only the downlink QoS flow is mapped to the DRB" }]

/-- An example of this element, with what the sender of the message knows. -/
def qosFlowMappingIndicationIeExample : ElementSent "QoS Flow Mapping Indication" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "QoS Flow Mapping Indication" "ul"]
  facts := [
    { what := "only the uplink QoS flow is mapped to the DRB", ie := ["QoS Flow Mapping Indication"] }]

/-! ## 9.3.1.123 Alternative QoS Parameters Set Index -/

/-- The table of 9.3.1.123. The element is this row: the message writes it once, under its own name for it. -/
def alternativeQosParametersSetIndexIeTable : List Row := [
  must_ "Alternative QoS Parameters Set Index" (.integer [(1, 8)])]

/-- The IEs of the messages that are this element. -/
def alternativeQosParametersSetIndexIePlaces : ElementPlaces := { ends := [["Alternative QoS Parameters Set Index"], ["DRB Setup List", "Current QoS Parameters Set Index"], ["DRB Modified List", "Current QoS Parameters Set Index"]], shape := .single "Alternative QoS Parameters Set Index" }

/-- What the sender says by the element of 9.3.1.123. -/
def alternativeQosParametersSetIndexIeMeanings : List MessageMeaning := [
    { ie := ["Alternative QoS Parameters Set Index"], written := .any, fact := "it is the index of an alternative QoS parameters set, by its priority: 1 is the highest, 8 the lowest" }]

/-- An example of this element, with what the sender of the message knows. -/
def alternativeQosParametersSetIndexIeExample : ElementSent "Alternative QoS Parameters Set Index" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Alternative QoS Parameters Set Index" 1]
  facts := [
    { what := "it is the index of an alternative QoS parameters set, by its priority: 1 is the highest, 8 the lowest", ie := ["Alternative QoS Parameters Set Index"] }]

/-! ## 9.3.1.124 Alternative QoS Parameters Set Notify Index -/

/-- The table of 9.3.1.124. The element is this row: the message writes it once, under its own name for it. -/
def alternativeQosParametersSetNotifyIndexIeTable : List Row := [
  must_ "Alternative QoS Parameters Set Notify Index" (.integer [(0, 8)])]

/-- The IEs of the messages that are this element. -/
def alternativeQosParametersSetNotifyIndexIePlaces : ElementPlaces := { ends := [["DRB Notify List", "Current QoS Parameters Set Index"]], shape := .single "Alternative QoS Parameters Set Notify Index" }

/-- What the sender says by the element of 9.3.1.124. -/
def alternativeQosParametersSetNotifyIndexIeMeanings : List MessageMeaning := [
    { ie := ["Alternative QoS Parameters Set Notify Index"], written := .any, fact := "it is the index, in the Alternative QoS Parameters Set List, of the set that can be fulfilled at present" },
    { ie := ["Alternative QoS Parameters Set Notify Index"], written := (.number 0), fact := "the NG-RAN cannot fulfil even the alternative set of the lowest priority" }]

/-- An example of this element, with what the sender of the message knows. -/
def alternativeQosParametersSetNotifyIndexIeExample : ElementSent "Alternative QoS Parameters Set Notify Index" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Alternative QoS Parameters Set Notify Index" 0]
  facts := [
    { what := "it is the index, in the Alternative QoS Parameters Set List, of the set that can be fulfilled at present", ie := ["Alternative QoS Parameters Set Notify Index"] },
    { what := "the NG-RAN cannot fulfil even the alternative set of the lowest priority", ie := ["Alternative QoS Parameters Set Notify Index"] }]

/-! ## 9.3.1.125 Alternative QoS Parameters Set List -/

/-- The table of 9.3.1.125. The element is this row: the message writes it once, under its own name for it. -/
def alternativeQosParametersSetListIeTable : List Row := [
  .list "Alternative QoS Parameters Set Item" .mandatory none "" none 1 8 [
    must_ "Alternative QoS Parameters Set Index" (.elsewhere "38.473 9.3.1.123"),
    may_ "Guaranteed Flow Bit Rate Downlink" (.elsewhere "38.473 9.3.1.22"),
    may_ "Guaranteed Flow Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22"),
    may_ "Packet Delay Budget" (.elsewhere "38.473 9.3.1.51"),
    may_ "Packet Error Rate" (.elsewhere "38.473 9.3.1.52"),
    may_ "Maximum Data Burst Volume" (.elsewhere "38.473 9.3.1.54") (some .ignore),
    may_ "PDU Set Delay Budget Downlink" (.elsewhere "38.473 9.3.1.145") (some .ignore),
    may_ "PDU Set Delay Budget Uplink" (.elsewhere "38.473 9.3.1.145") (some .ignore),
    may_ "PDU Set Error Rate Downlink" (.elsewhere "38.473 9.3.1.52") (some .ignore),
    may_ "PDU Set Error Rate Uplink" (.elsewhere "38.473 9.3.1.52") (some .ignore)]]

/-- The IEs of the messages that are this element. -/
def alternativeQosParametersSetListIePlaces : ElementPlaces := { ends := [["Alternative QoS Parameters Set List"]], shape := .listed "Alternative QoS Parameters Set Item", looksAround := true }

/-- IEs of 9.3.1.125 that may be there when something is so. -/
def alternativeQosParametersSetListIeAllowed : List PresenceCondition := [
    { ie := ["Alternative QoS Parameters Set Item", "Maximum Data Burst Volume"], when := (.top (.inside "around it" (.inside "Dynamic 5QI" (.inside "Dynamic 5QI Descriptor" (.is "Delay Critical" ["delay critical"]))))) }]

/-- What the sender says by the element of 9.3.1.125. -/
def alternativeQosParametersSetListIeMeanings : List MessageMeaning := [
    { ie := ["Alternative QoS Parameters Set Item"], written := .any, fact := "with notification control, the gNB can say that it fulfils one of these sets when it cannot fulfil the QoS parameters that were asked for" }]

/-- What the receiver does with the element of 9.3.1.125, or with these IEs of it. -/
def alternativeQosParametersSetListIeDuties : List ReceiverDuty := [
    { ie := ["Alternative QoS Parameters Set Item", "Maximum Data Burst Volume"], deed := "uses the IE", when := (.not (.top (.inside "around it" (.inside "Dynamic 5QI" (.inside "Dynamic 5QI Descriptor" (.is "Delay Critical" ["delay critical"])))))), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def alternativeQosParametersSetListIeExample : ElementSent "Alternative QoS Parameters Set List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Alternative QoS Parameters Set Item" [[num "Alternative QoS Parameters Set Index" 1, num "Maximum Data Burst Volume" 1]], word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "Dynamic 5QI" [group "Dynamic 5QI Descriptor" [word "Delay Critical" "delay critical"]]]]
  criticality := [("Alternative QoS Parameters Set Item > Maximum Data Burst Volume", .ignore), ("Alternative QoS Parameters Set Item > PDU Set Delay Budget Downlink", .ignore)]
  facts := [
    { what := "with notification control, the gNB can say that it fulfils one of these sets when it cannot fulfil the QoS parameters that were asked for", ie := ["Alternative QoS Parameters Set Item"] }]

/-- Another example, for what the one before cannot have. -/
def alternativeQosParametersSetListIeExample2 : ElementSent "Alternative QoS Parameters Set List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Alternative QoS Parameters Set Item" [[num "Alternative QoS Parameters Set Index" 1, num "Maximum Data Burst Volume" 1]], word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1]]

/-! ## 9.3.1.319 PDU Set QoS Information -/

/-- The table of 9.3.1.319. -/
def pduSetQosInformationIeTable : List Row := [
  may_ "PDU Set Delay Budget" (.elsewhere "38.473 9.3.1.145"),
  may_ "PDU Set Error Rate" (.elsewhere "38.473 9.3.1.52"),
  may_ "PDU Set Integrated Handling Information" (.words ["true", "false"])]

/-- The IEs of the messages that are this element. -/
def pduSetQosInformationIePlaces : ElementPlaces := { ends := [["UL PDU Set QoS Information"], ["DL PDU Set QoS Information"]] }

/-- What the sender says by the element of 9.3.1.319. -/
def pduSetQosInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this PDU Set QoS information applies to a QoS flow" },
    { ie := ["PDU Set Delay Budget"], written := .any, fact := "it is the PDU Set Delay Budget of TS 23.501" },
    { ie := ["PDU Set Error Rate"], written := .any, fact := "it is the PDU Set Error Rate of TS 23.501" },
    { ie := ["PDU Set Integrated Handling Information"], written := .any, fact := "it is the PDU Set Integrated Handling Information of TS 23.501" }]

/-- An example of this element, with what the sender of the message knows. -/
def pduSetQosInformationIeExample : ElementSent "PDU Set QoS Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "PDU Set Delay Budget" 1, num "PDU Set Error Rate" 7]
  facts := [
    { what := "this PDU Set QoS information applies to a QoS flow" },
    { what := "it is the PDU Set Delay Budget of TS 23.501", ie := ["PDU Set Delay Budget"] },
    { what := "it is the PDU Set Error Rate of TS 23.501", ie := ["PDU Set Error Rate"] }]

end FiveG.F1ap
