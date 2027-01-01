import FiveG.F1ap.Elements

/-! F1AP, TSC traffic and what is reported of it, E1 to F1 transport: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.63 QoS Flow Identifier -/

/-- The table of 9.3.1.63. The element is this row: the message writes it once, under its own name for it. -/
def qosFlowIdentifierIeTable : List Row := [
  must_ "QoS Flow Identifier" (.integer [(0, 63)])]

/-- The IEs of the messages that are this element. -/
def qosFlowIdentifierIePlaces : ElementPlaces := { ends := [["QoS Flow Identifier"], ["MBS QoS Flow Identifier"]], shape := .single "QoS Flow Identifier" }

/-- What the sender says by the element of 9.3.1.63. -/
def qosFlowIdentifierIeMeanings : List MessageMeaning := [
    { ie := ["QoS Flow Identifier"], written := .any, fact := "it identifies a QoS flow in a PDU session, or an MBS QoS flow in an MBS session, as TS 23.501 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def qosFlowIdentifierIeExample : ElementSent "QoS Flow Identifier" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "QoS Flow Identifier" 1]
  facts := [
    { what := "it identifies a QoS flow in a PDU session, or an MBS QoS flow in an MBS session, as TS 23.501 has it", ie := ["QoS Flow Identifier"] }]

/-! ## 9.3.1.141 TSC Traffic Characteristics -/

/-- The table of 9.3.1.141. -/
def tscTrafficCharacteristicsIeTable : List Row := [
  may_ "TSC Assistance Information Downlink" (.elsewhere "38.473 9.3.1.142"),
  may_ "TSC Assistance Information Uplink" (.elsewhere "38.473 9.3.1.142")]

/-- The IEs of the messages that are this element. -/
def tscTrafficCharacteristicsIePlaces : ElementPlaces := { ends := [["TSC Traffic Characteristics"]] }

/-- What the sender says by the element of 9.3.1.141. -/
def tscTrafficCharacteristicsIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the characteristics of the traffic of TSC QoS flows" }]

/-- An example of this element, with what the sender of the message knows. -/
def tscTrafficCharacteristicsIeExample : ElementSent "TSC Traffic Characteristics" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "TSC Assistance Information Downlink" 7]
  facts := [
    { what := "these are the characteristics of the traffic of TSC QoS flows" }]

/-! ## 9.3.1.142 TSC Assistance Information -/

/-- The table of 9.3.1.142. -/
def tscAssistanceInformationIeTable : List Row := [
  must_ "Periodicity" (.elsewhere "38.473 9.3.1.143"),
  may_ "Burst Arrival Time" (.elsewhere "38.473 9.3.1.144"),
  may_ "Survival Time" (.elsewhere "38.473 9.3.1.231") (some .ignore),
  .choice "RAN Feedback Type" .optional (some .ignore) [
    .group "proactive" .alternative none [
      must_ "Burst Arrival Time Window" (.elsewhere "38.473 9.3.1.300"),
      may_ "Periodicity Range" (.elsewhere "38.473 9.3.1.301")],
    .group "reactive" .alternative none [
      must_ "Capability for BAT Adaptation" (.words ["true"])]],
  may_ "N6 Jitter Information" (.elsewhere "38.473 9.3.1.320") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def tscAssistanceInformationIePlaces : ElementPlaces := { ends := [["TSC Assistance Information Downlink"], ["TSC Assistance Information Uplink"]] }

/-- What the sender says by the element of 9.3.1.142. -/
def tscAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the TSC assistance information of a TSC QoS flow, in the uplink or the downlink" },
    { ie := ["Periodicity"], written := .any, fact := "it is the Periodicity of TS 23.501" },
    { ie := ["Burst Arrival Time"], written := .any, fact := "it is the Burst Arrival Time of TS 23.501" },
    { ie := ["N6 Jitter Information"], written := .any, fact := "it is the jitter that goes with the Periodicity in the downlink, as TS 23.501 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def tscAssistanceInformationIeExample : ElementSent "TSC Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Periodicity" 1, raw "Burst Arrival Time" [1]]
  criticality := [("Survival Time", .ignore), ("N6 Jitter Information", .ignore)]
  facts := [
    { what := "this is the TSC assistance information of a TSC QoS flow, in the uplink or the downlink" },
    { what := "it is the Periodicity of TS 23.501", ie := ["Periodicity"] },
    { what := "it is the Burst Arrival Time of TS 23.501", ie := ["Burst Arrival Time"] }]

/-! ## 9.3.1.143 Periodicity -/

/-- The table of 9.3.1.143. The element is this row: the message writes it once, under its own name for it. -/
def periodicityIeTable : List Row := [
  must_ "Periodicity" (.integer [(0, 640000)])]

/-- The IEs of the messages that are this element. -/
def periodicityIePlaces : ElementPlaces := { ends := [["TSC Assistance Information Downlink", "Periodicity"], ["Periodicity Lower Bound"], ["Periodicity Upper Bound"], ["Allowed Periodicity"], ["TSC Assistance Information Uplink", "Periodicity"], ["Adjusted Periodicity"]], shape := .single "Periodicity" }

/-- What the sender says by the element of 9.3.1.143. -/
def periodicityIeMeanings : List MessageMeaning := [
    { ie := ["Periodicity"], written := .any, fact := "this is the Periodicity of TS 23.501, in units of 1 us" }]

/-- An example of this element, with what the sender of the message knows. -/
def periodicityIeExample : ElementSent "Periodicity" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Periodicity" 1]
  facts := [
    { what := "this is the Periodicity of TS 23.501, in units of 1 us", ie := ["Periodicity"] }]

/-! ## 9.3.1.144 Burst Arrival Time -/

/-- The table of 9.3.1.144. The element is this row: the message writes it once, under its own name for it. -/
def burstArrivalTimeIeTable : List Row := [
  must_ "Burst Arrival Time" (.octets none)]

/-- The IEs of the messages that are this element. -/
def burstArrivalTimeIePlaces : ElementPlaces := { ends := [["Burst Arrival Time"]], shape := .single "Burst Arrival Time" }

/-- What the sender says by the element of 9.3.1.144. -/
def burstArrivalTimeIeMeanings : List MessageMeaning := [
    { ie := ["Burst Arrival Time"], written := .any, fact := "this is the Burst Arrival Time of TS 23.501, coded as the ReferenceTime of TS 38.331 and exact to 1 us" }]

/-- An example of this element, with what the sender of the message knows. -/
def burstArrivalTimeIeExample : ElementSent "Burst Arrival Time" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "Burst Arrival Time" [1]]
  facts := [
    { what := "this is the Burst Arrival Time of TS 23.501, coded as the ReferenceTime of TS 38.331 and exact to 1 us", ie := ["Burst Arrival Time"] }]

/-! ## 9.3.1.145 Extended Packet Delay Budget -/

/-- The table of 9.3.1.145. The element is this row: the message writes it once, under its own name for it. -/
def extendedPacketDelayBudgetIeTable : List Row := [
  must_ "Extended Packet Delay Budget" (.integer [(1, 109999)])]

/-- The IEs of the messages that are this element. -/
def extendedPacketDelayBudgetIePlaces : ElementPlaces := { ends := [["CN Packet Delay Budget Downlink"], ["CN Packet Delay Budget Uplink"], ["Extended Packet Delay Budget"], ["PDU Set Delay Budget Downlink"], ["PDU Set Delay Budget Uplink"], ["PDU Set Delay Budget"]], shape := .single "Extended Packet Delay Budget" }

/-- What the sender says by the element of 9.3.1.145. -/
def extendedPacketDelayBudgetIeMeanings : List MessageMeaning := [
    { ie := ["Extended Packet Delay Budget"], written := .any, fact := "this is the packet delay budget of a QoS flow: the longest that a packet may be delayed, in units of 0.01 ms" }]

/-- An example of this element, with what the sender of the message knows. -/
def extendedPacketDelayBudgetIeExample : ElementSent "Extended Packet Delay Budget" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Extended Packet Delay Budget" 1]
  facts := [
    { what := "this is the packet delay budget of a QoS flow: the longest that a packet may be delayed, in units of 0.01 ms", ie := ["Extended Packet Delay Budget"] }]

/-! ## 9.3.1.231 Survival Time -/

/-- The table of 9.3.1.231. The element is this row: the message writes it once, under its own name for it. -/
def survivalTimeIeTable : List Row := [
  must_ "Survival Time" (.integer [(0, 1920000)])]

/-- The IEs of the messages that are this element. -/
def survivalTimeIePlaces : ElementPlaces := { ends := [["Survival Time"]], shape := .single "Survival Time" }

/-- What the sender says by the element of 9.3.1.231. -/
def survivalTimeIeMeanings : List MessageMeaning := [
    { ie := ["Survival Time"], written := .any, fact := "it is the survival time of TS 23.501 of the TSC QoS flow, in units of 1 us" }]

/-- An example of this element, with what the sender of the message knows. -/
def survivalTimeIeExample : ElementSent "Survival Time" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Survival Time" 1]
  facts := [
    { what := "it is the survival time of TS 23.501 of the TSC QoS flow, in units of 1 us", ie := ["Survival Time"] }]

/-! ## 9.3.1.271 gNB-DU UE Slice Maximum Bit Rate List -/

/-- The table of 9.3.1.271. The element is this row: the message writes it once, under its own name for it. -/
def gnbDuUeSliceMaximumBitRateListIeTable : List Row := [
  .list "UE Slice Maximum Bit Rate Item" .mandatory none "" none 1 8 [
    must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38"),
    must_ "UE Slice Maximum Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22")]]

/-- The IEs of the messages that are this element. -/
def gnbDuUeSliceMaximumBitRateListIePlaces : ElementPlaces := { ends := [["gNB-DU UE Slice Maximum Bit Rate List"]], shape := .listed "UE Slice Maximum Bit Rate Item" }

/-- What the sender says by the element of 9.3.1.271. -/
def gnbDuUeSliceMaximumBitRateListIeMeanings : List MessageMeaning := [
    { ie := ["UE Slice Maximum Bit Rate Item"], written := .any, fact := "it is the UE Slice Maximum Bit Rate List of TS 23.501" },
    { ie := ["UE Slice Maximum Bit Rate Item", "UE Slice Maximum Bit Rate Uplink"], written := .any, fact := "it is the UE-Slice-MBR of TS 23.501 in the uplink" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbDuUeSliceMaximumBitRateListIeExample : ElementSent "gNB-DU UE Slice Maximum Bit Rate List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "UE Slice Maximum Bit Rate Item" [[num "S-NSSAI" 7, num "UE Slice Maximum Bit Rate Uplink" 1]]]
  facts := [
    { what := "it is the UE Slice Maximum Bit Rate List of TS 23.501", ie := ["UE Slice Maximum Bit Rate Item"] },
    { what := "it is the UE-Slice-MBR of TS 23.501 in the uplink", ie := ["UE Slice Maximum Bit Rate Item", "UE Slice Maximum Bit Rate Uplink"], place := [1] }]

/-! ## 9.3.1.300 Burst Arrival Time Window -/

/-- The table of 9.3.1.300. -/
def burstArrivalTimeWindowIeTable : List Row := [
  must_ "Earliest Burst Arrival Time" (.integer [(0, 640000)]),
  must_ "Latest Burst Arrival Time" (.integer [(0, 640000)])]

/-- The IEs of the messages that are this element. -/
def burstArrivalTimeWindowIePlaces : ElementPlaces := { ends := [["Burst Arrival Time Window"]] }

/-- What the sender says by the element of 9.3.1.300. -/
def burstArrivalTimeWindowIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the burst arrival time window of TS 23.501 of the TSC QoS flow" },
    { ie := ["Earliest Burst Arrival Time"], written := .any, fact := "the window begins this many units of 1 us before the Burst Arrival Time" },
    { ie := ["Latest Burst Arrival Time"], written := .any, fact := "the window ends this many units of 1 us after the Burst Arrival Time" }]

/-- An example of this element, with what the sender of the message knows. -/
def burstArrivalTimeWindowIeExample : ElementSent "Burst Arrival Time Window" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Earliest Burst Arrival Time" 1, num "Latest Burst Arrival Time" 1]
  facts := [
    { what := "it is the burst arrival time window of TS 23.501 of the TSC QoS flow" },
    { what := "the window begins this many units of 1 us before the Burst Arrival Time", ie := ["Earliest Burst Arrival Time"] },
    { what := "the window ends this many units of 1 us after the Burst Arrival Time", ie := ["Latest Burst Arrival Time"] }]

/-! ## 9.3.1.301 Periodicity Range -/

/-- The table of 9.3.1.301. -/
def periodicityRangeIeTable : List Row := [
  .choice "Periodicity Range" .mandatory none [
    .group "Periodicity Bound" .alternative none [
      must_ "Periodicity Lower Bound" (.elsewhere "38.473 9.3.1.143"),
      must_ "Periodicity Upper Bound" (.elsewhere "38.473 9.3.1.143")],
    .group "Periodicity List" .alternative none [
      .list "Allowed Periodicity List" .mandatory none "" none 1 8 [
        must_ "Allowed Periodicity" (.elsewhere "38.473 9.3.1.143")]]]]

/-- The IEs of the messages that are this element. -/
def periodicityRangeIePlaces : ElementPlaces := { ends := [["Periodicity Range"]] }

/-- What the sender says by the element of 9.3.1.301. -/
def periodicityRangeIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the periodicity range of TS 23.501 for the TSC QoS flow" }]

/-- An example of this element, with what the sender of the message knows. -/
def periodicityRangeIeExample : ElementSent "Periodicity Range" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Periodicity Bound" [num "Periodicity Lower Bound" 1, num "Periodicity Upper Bound" 1]]
  facts := [
    { what := "it is the periodicity range of TS 23.501 for the TSC QoS flow" }]

/-! ## 9.3.1.302 TSC Traffic Characteristics Feedback -/

/-- The table of 9.3.1.302. -/
def tscTrafficCharacteristicsFeedbackIeTable : List Row := [
  may_ "TSC Feedback Information Downlink" (.elsewhere "38.473 9.3.1.303"),
  may_ "TSC Feedback Information Uplink" (.elsewhere "38.473 9.3.1.303")]

/-- The IEs of the messages that are this element. -/
def tscTrafficCharacteristicsFeedbackIePlaces : ElementPlaces := { ends := [["TSC Traffic Characteristics Feedback"]] }

/-- What the sender says by the element of 9.3.1.302. -/
def tscTrafficCharacteristicsFeedbackIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the feedback on the characteristics of the TSC traffic of a TSC QoS flow, as TS 23.501 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def tscTrafficCharacteristicsFeedbackIeExample : ElementSent "TSC Traffic Characteristics Feedback" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "TSC Feedback Information Downlink" 7]
  facts := [
    { what := "it is the feedback on the characteristics of the TSC traffic of a TSC QoS flow, as TS 23.501 has it" }]

/-! ## 9.3.1.303 TSC Feedback Information -/

/-- The table of 9.3.1.303. -/
def tscFeedbackInformationIeTable : List Row := [
  must_ "Burst Arrival Time Offset" (.integer [(-640000, 640000)]),
  may_ "Adjusted Periodicity" (.elsewhere "38.473 9.3.1.143")]

/-- The IEs of the messages that are this element. -/
def tscFeedbackInformationIePlaces : ElementPlaces := { ends := [["TSC Feedback Information Downlink"], ["TSC Feedback Information Uplink"]] }

/-- What the sender says by the element of 9.3.1.303. -/
def tscFeedbackInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the TSC feedback for a TSC QoS flow, in the uplink or the downlink, as TS 23.501 has it" },
    { ie := ["Burst Arrival Time Offset"], written := .any, fact := "it is in units of 1 us" }]

/-- What the receiver does with the element of 9.3.1.303, or with these IEs of it. -/
def tscFeedbackInformationIeDuties : List ReceiverDuty := [
    { ie := ["Adjusted Periodicity"], deed := "applies the IE though the feedback is a reactive RAN feedback", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def tscFeedbackInformationIeExample : ElementSent "TSC Feedback Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [below "Burst Arrival Time Offset" 640000, num "Adjusted Periodicity" 1]
  facts := [
    { what := "it is the TSC feedback for a TSC QoS flow, in the uplink or the downlink, as TS 23.501 has it" },
    { what := "it is in units of 1 us", ie := ["Burst Arrival Time Offset"] }]

/-! ## 9.3.1.320 N6 Jitter Information -/

/-- The table of 9.3.1.320. -/
def n6JitterInformationIeTable : List Row := [
  must_ "N6 Jitter Lower Bound" (.integer [(-127, 127)]),
  must_ "N6 Jitter Upper Bound" (.integer [(-127, 127)])]

/-- The IEs of the messages that are this element. -/
def n6JitterInformationIePlaces : ElementPlaces := { ends := [["N6 Jitter Information"]] }

/-- What the sender says by the element of 9.3.1.320. -/
def n6JitterInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the N6 jitter that goes with the Periodicity in the downlink" },
    { ie := ["N6 Jitter Lower Bound"], written := .any, fact := "it is the lower bound of the N6 jitter, in units of 0.5 ms" },
    { ie := ["N6 Jitter Upper Bound"], written := .any, fact := "it is the upper bound of the N6 jitter, in units of 0.5 ms" }]

/-- An example of this element, with what the sender of the message knows. -/
def n6JitterInformationIeExample : ElementSent "N6 Jitter Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [below "N6 Jitter Lower Bound" 127, below "N6 Jitter Upper Bound" 127]
  facts := [
    { what := "this is the N6 jitter that goes with the Periodicity in the downlink" },
    { what := "it is the lower bound of the N6 jitter, in units of 0.5 ms", ie := ["N6 Jitter Lower Bound"] },
    { what := "it is the upper bound of the N6 jitter, in units of 0.5 ms", ie := ["N6 Jitter Upper Bound"] }]

/-! ## 9.3.1.321 ECN Marking or Congestion Information Reporting Request -/

/-- The table of 9.3.1.321. -/
def ecnMarkingOrCongestionInformationReportingRequestIeTable : List Row := [
  .choice "ECN Marking or Congestion Information Request" .mandatory none [
    .group "ECN Marking" .alternative none [
      must_ "ECN Marking Request" (.words ["ul", "dl", "both", "stop"])],
    .group "Congestion Information" .alternative none [
      must_ "Congestion Information Request" (.words ["ul", "dl", "both", "stop"])]]]

/-- The IEs of the messages that are this element. -/
def ecnMarkingOrCongestionInformationReportingRequestIePlaces : ElementPlaces := { ends := [["ECN Marking or Congestion Information Reporting Request"]] }

/-- What the sender says by the element of 9.3.1.321. -/
def ecnMarkingOrCongestionInformationReportingRequestIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU is asked, for a DRB, to report what ECN marking needs, or to report congestion" }]

/-- An example of this element, with what the sender of the message knows. -/
def ecnMarkingOrCongestionInformationReportingRequestIeExample : ElementSent "ECN Marking or Congestion Information Reporting Request" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "ECN Marking" [word "ECN Marking Request" "ul"]]
  facts := [
    { what := "the gNB-DU is asked, for a DRB, to report what ECN marking needs, or to report congestion" }]

/-! ## 9.3.1.322 ECN Marking or Congestion Information Reporting Status -/

/-- The table of 9.3.1.322. The element is this row: the message writes it once, under its own name for it. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/27 in problems.json. -/
def ecnMarkingOrCongestionInformationReportingStatusIeTable : List Row := [
  must_ "ECN Marking or Congestion Information Reporting Status" (.words ["active", "not active"])]

/-- The IEs of the messages that are this element. -/
def ecnMarkingOrCongestionInformationReportingStatusIePlaces : ElementPlaces := { ends := [["ECN Marking or Congestion Information Reporting Status"]], shape := .single "ECN Marking or Congestion Information Reporting Status" }

/-- What the sender says by the element of 9.3.1.322. -/
def ecnMarkingOrCongestionInformationReportingStatusIeMeanings : List MessageMeaning := [
    { ie := ["ECN Marking or Congestion Information Reporting Status"], written := .any, fact := "this is the status of the reports for ECN marking or about congestion for a DRB" },
    { ie := ["ECN Marking or Congestion Information Reporting Status"], written := (.word "active"), fact := "the gNB-DU reports for ECN marking or about congestion" },
    { ie := ["ECN Marking or Congestion Information Reporting Status"], written := (.word "not active"), fact := "the gNB-DU reports for ECN marking or about congestion", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def ecnMarkingOrCongestionInformationReportingStatusIeExample : ElementSent "ECN Marking or Congestion Information Reporting Status" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "ECN Marking or Congestion Information Reporting Status" "active"]
  facts := [
    { what := "this is the status of the reports for ECN marking or about congestion for a DRB", ie := ["ECN Marking or Congestion Information Reporting Status"] },
    { what := "the gNB-DU reports for ECN marking or about congestion", ie := ["ECN Marking or Congestion Information Reporting Status"] }]

/-! ## 9.3.1.345 RAN Sharing Assistance Information -/

/-- The table of 9.3.1.345. The element is this row: the message writes it once, under its own name for it. -/
def ranSharingAssistanceInformationIeTable : List Row := [
  must_ "RAN Sharing Assistance Information" (.words ["MBS session in non-shared cell resources"])]

/-- The IEs of the messages that are this element. -/
def ranSharingAssistanceInformationIePlaces : ElementPlaces := { ends := [["RAN Sharing Assistance Information"]], shape := .single "RAN Sharing Assistance Information" }

/-- What the sender says by the element of 9.3.1.345. -/
def ranSharingAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := ["RAN Sharing Assistance Information"], written := .any, fact := "it helps the gNB-DU to decide whether to set up F1-U tunnel resources for an F1 MBS session context" },
    { ie := ["RAN Sharing Assistance Information"], written := (.word "MBS session in non-shared cell resources"), fact := "the gNB-CU-CP has already established the resources of the MBS session with resources of cells to which the RAN sharing with several cell IDs broadcast does not apply" }]

/-- An example of this element, with what the sender of the message knows. -/
def ranSharingAssistanceInformationIeExample : ElementSent "RAN Sharing Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "RAN Sharing Assistance Information" "MBS session in non-shared cell resources"]
  facts := [
    { what := "it helps the gNB-DU to decide whether to set up F1-U tunnel resources for an F1 MBS session context", ie := ["RAN Sharing Assistance Information"] },
    { what := "the gNB-CU-CP has already established the resources of the MBS session with resources of cells to which the RAN sharing with several cell IDs broadcast does not apply", ie := ["RAN Sharing Assistance Information"] }]

/-! ## 9.3.1.353 Available Bitrate Reporting Threshold List -/

/-- The table of 9.3.1.353. The element is this row: the message writes it once, under its own name for it. -/
def availableBitrateReportingThresholdListIeTable : List Row := [
  .list "Available Bitrate Report Threshold Item" .mandatory none "" none 1 8 [
    must_ "Reporting Threshold" (.integer [(0, 4000000000)])]]

/-- The IEs of the messages that are this element. -/
def availableBitrateReportingThresholdListIePlaces : ElementPlaces := { ends := [["DL Available Bitrate Report Thresholds"], ["UL Available Bitrate Report Thresholds"]], shape := .listed "Available Bitrate Report Threshold Item" }

/-- What the sender says by the element of 9.3.1.353. -/
def availableBitrateReportingThresholdListIeMeanings : List MessageMeaning := [
    { ie := ["Available Bitrate Report Threshold Item"], written := .any, fact := "these are the thresholds for the report of the available bit rate of TS 23.501, for UL, DL or both" },
    { ie := ["Available Bitrate Report Threshold Item", "Reporting Threshold"], written := .any, fact := "it is the reporting threshold of TS 23.501, in kbps" }]

/-- An example of this element, with what the sender of the message knows. -/
def availableBitrateReportingThresholdListIeExample : ElementSent "Available Bitrate Reporting Threshold List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Available Bitrate Report Threshold Item" [[num "Reporting Threshold" 1]]]
  facts := [
    { what := "these are the thresholds for the report of the available bit rate of TS 23.501, for UL, DL or both", ie := ["Available Bitrate Report Threshold Item"] },
    { what := "it is the reporting threshold of TS 23.501, in kbps", ie := ["Available Bitrate Report Threshold Item", "Reporting Threshold"], place := [1] }]

/-! ## 9.3.1.370 UE Performance Delay Monitoring -/

/-- The table of 9.3.1.370. -/
def uePerformanceDelayMonitoringIeTable : List Row := [
  must_ "UE Performance Delay Monitoring Request" (.words ["UL and DL", "stop"]),
  may_ "UE Performance Delay Monitoring Reporting Periodicity" (.words ["ms500", "ms1000", "ms2000", "ms5000", "ms10000"])]

/-- The IEs of the messages that are this element. -/
def uePerformanceDelayMonitoringIePlaces : ElementPlaces := { ends := [["UE Performance Delay Monitoring"]] }

/-- What the sender says by the element of 9.3.1.370. -/
def uePerformanceDelayMonitoringIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the parameters of the delay measurements of UE performance, or the order to stop one" },
    { ie := ["UE Performance Delay Monitoring Request"], written := (.word "UL and DL"), fact := "the UL and the DL delay of the DRB are to be measured" },
    { ie := ["UE Performance Delay Monitoring Request"], written := (.word "stop"), fact := "the measurement that goes on is to be stopped" },
    { ie := ["UE Performance Delay Monitoring Reporting Periodicity"], written := .any, fact := "the UL and the DL delay of the DRB are to be reported with this period" }]

/-- An example of this element, with what the sender of the message knows. -/
def uePerformanceDelayMonitoringIeExample : ElementSent "UE Performance Delay Monitoring" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "UE Performance Delay Monitoring Request" "UL and DL", word "UE Performance Delay Monitoring Reporting Periodicity" "ms500"]
  facts := [
    { what := "these are the parameters of the delay measurements of UE performance, or the order to stop one" },
    { what := "the UL and the DL delay of the DRB are to be measured", ie := ["UE Performance Delay Monitoring Request"] },
    { what := "the UL and the DL delay of the DRB are to be reported with this period", ie := ["UE Performance Delay Monitoring Reporting Periodicity"] }]

/-! ## 9.3.2.1 UP Transport Layer Information -/

/-- The table of 9.3.2.1. -/
def upTransportLayerInformationIeTable : List Row := [
  .choice "Transport Layer Information" .mandatory none [
    .group "GTP Tunnel" .alternative none [
      must_ "Transport Layer Address" (.elsewhere "38.473 9.3.2.3"),
      must_ "GTP-TEID" (.elsewhere "38.473 9.3.2.2")]]]

/-- The IEs of the messages that are this element. -/
def upTransportLayerInformationIePlaces : ElementPlaces := { ends := [["UL UP TNL Information"], ["Additional PDCP Duplication UP TNL Information"], ["DL UP TNL Information"], ["New UL UP TNL Information"], ["MBS F1-U Information"], ["MRB F1-U TNL Info at DU"], ["MRB F1-U TNL Info at CU"]] }

/-- What the sender says by the element of 9.3.2.1. -/
def upTransportLayerInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it identifies an F1 transport bearer that goes with a DRB" },
    { ie := ["GTP Tunnel", "Transport Layer Address"], written := .any, fact := "it is an IP address to use for the F1 user plane transport" },
    { ie := ["GTP Tunnel", "GTP-TEID"], written := .any, fact := "it is to be used for the user plane transport between the gNB-CU and the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def upTransportLayerInformationIeExample : ElementSent "UP Transport Layer Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "GTP Tunnel" [word "Transport Layer Address" "0", raw "GTP-TEID" [1, 1, 1, 1]]]
  facts := [
    { what := "it identifies an F1 transport bearer that goes with a DRB" },
    { what := "it is an IP address to use for the F1 user plane transport", ie := ["GTP Tunnel", "Transport Layer Address"] },
    { what := "it is to be used for the user plane transport between the gNB-CU and the gNB-DU", ie := ["GTP Tunnel", "GTP-TEID"] }]

/-! ## 9.3.2.2 GTP-TEID -/

/-- The table of 9.3.2.2. The element is this row: the message writes it once, under its own name for it. -/
def gtpTeidIeTable : List Row := [
  must_ "GTP-TEID" (.octets (some (4, 4)))]

/-- The IEs of the messages that are this element. -/
def gtpTeidIePlaces : ElementPlaces := { ends := [["GTP-TEID"]], shape := .single "GTP-TEID" }

/-- What the sender says by the element of 9.3.2.2. -/
def gtpTeidIeMeanings : List MessageMeaning := [
    { ie := ["GTP-TEID"], written := .any, fact := "it is the GTP Tunnel Endpoint Identifier to use for the user plane transport between the gNB-CU and the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def gtpTeidIeExample : ElementSent "GTP-TEID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "GTP-TEID" [1, 1, 1, 1]]
  facts := [
    { what := "it is the GTP Tunnel Endpoint Identifier to use for the user plane transport between the gNB-CU and the gNB-DU", ie := ["GTP-TEID"] }]

/-! ## 9.3.2.3 Transport Layer Address -/

/-- The table of 9.3.2.3. The element is this row: the message writes it once, under its own name for it. -/
def transportLayerAddressIeTable : List Row := [
  must_ "Transport Layer Address" (.bits 1 160)]

/-- The IEs of the messages that are this element. -/
def transportLayerAddressIePlaces : ElementPlaces := { ends := [["IP-Sec Transport Layer Address"], ["GTP Transport Layer Address Info"], ["Endpoint IP address"], ["ENB DL Transport Layer Address"], ["PDCP Terminating Node DL Transport Layer Address"], ["Transport Layer Address"], ["Trace Collection Entity IP Address"], ["Old TNL Address"], ["New TNL Address"], ["Target gNB IP Address"], ["Target SeGW IP Address"]], shape := .single "Transport Layer Address" }

/-- What the sender says by the element of 9.3.2.3. -/
def transportLayerAddressIeMeanings : List MessageMeaning := [
    { ie := ["Transport Layer Address"], written := .any, fact := "it is an IP address" }]

/-- What the receiver should do with the element of 9.3.2.3. -/
def transportLayerAddressIeAdvice : List ReceiverDuty := [
    { ie := ["Transport Layer Address"], deed := "interprets the address in the radio network layer", yes := false },
    { ie := ["Transport Layer Address"], deed := "passes the address to the transport layer" }]

/-- An example of this element, with what the sender of the message knows. -/
def transportLayerAddressIeExample : ElementSent "Transport Layer Address" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Transport Layer Address" "0"]
  facts := [
    { what := "it is an IP address", ie := ["Transport Layer Address"] }]

/-! ## 9.3.2.4 CP Transport Layer Information -/

/-- The table of 9.3.2.4. -/
def cpTransportLayerInformationIeTable : List Row := [
  .choice "CP Transport Layer Information" .mandatory none [
    .group "Endpoint-IP-address" .alternative none [
      must_ "Endpoint IP address" (.elsewhere "38.473 9.3.2.3")],
    .group "Endpoint-IP-address-and-port" .alternative none [
      must_ "Endpoint IP address" (.elsewhere "38.473 9.3.2.3"),
      may_ "Port Number" (.bits 16 16) (some .reject)]]]

/-- The IEs of the messages that are this element. -/
def cpTransportLayerInformationIePlaces : ElementPlaces := { ends := [["TNL Association Transport Layer Address"], ["TNL Association Transport Layer Address gNB-CU"], ["TNL Association Transport Layer Information"], ["TNL Association Transport Layer Address gNB-DU"]] }

/-- What the sender says by the element of 9.3.2.4. -/
def cpTransportLayerInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the transport layer of the F1 control plane between a gNB-CU and a gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def cpTransportLayerInformationIeExample : ElementSent "CP Transport Layer Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Endpoint-IP-address" [word "Endpoint IP address" "0"]]
  criticality := [("Endpoint-IP-address-and-port > Port Number", .reject)]
  facts := [
    { what := "it is about the transport layer of the F1 control plane between a gNB-CU and a gNB-DU" }]

/-! ## 9.3.2.5 Transport Layer Address Info -/

/-- The table of 9.3.2.5. -/
def transportLayerAddressInfoIeTable : List Row := [
  .list "Transport UP Layer Address Info to Add List" .optional none "Transport UP Layer Address Info to Add Item" none 1 16 [
    must_ "IP-Sec Transport Layer Address" (.elsewhere "38.473 9.3.2.3"),
    .list "GTP Transport Layer Address To Add List" .optional none "GTP Transport Layer Address To Add Item" none 1 16 [
      must_ "GTP Transport Layer Address Info" (.elsewhere "38.473 9.3.2.3")]],
  .list "Transport UP Layer Address Info to Remove List" .optional none "Transport UP Layer Address Info to Remove Item" none 1 16 [
    must_ "IP-Sec Transport Layer Address" (.elsewhere "38.473 9.3.2.3"),
    .list "GTP Transport Layer Address To Remove List" .optional none "GTP Transport Layer Address To Remove Item" none 1 16 [
      must_ "GTP Transport Layer Address Info" (.elsewhere "38.473 9.3.2.3")]]]

/-- The IEs of the messages that are this element. -/
def transportLayerAddressInfoIePlaces : ElementPlaces := { ends := [["Transport Layer Address Info"]] }

/-- What the sender says by the element of 9.3.2.5. -/
def transportLayerAddressInfoIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the TNL configuration of the IPsec tunnel that carries the GTP traffic" },
    { ie := ["Transport UP Layer Address Info to Add List", "IP-Sec Transport Layer Address"], written := .any, fact := "it is the address of the IPsec endpoint" },
    { ie := ["Transport UP Layer Address Info to Remove List", "IP-Sec Transport Layer Address"], written := .any, fact := "it is the address of the IPsec endpoint" },
    { ie := ["Transport UP Layer Address Info to Add List", "GTP Transport Layer Address To Add List", "GTP Transport Layer Address Info"], written := .any, fact := "it is the address of a GTP endpoint" },
    { ie := ["Transport UP Layer Address Info to Remove List", "GTP Transport Layer Address To Remove List", "GTP Transport Layer Address Info"], written := .any, fact := "it is the address of a GTP endpoint" }]

/-- An example of this element, with what the sender of the message knows. -/
def transportLayerAddressInfoIeExample : ElementSent "Transport Layer Address Info" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Transport UP Layer Address Info to Add List" [[word "IP-Sec Transport Layer Address" "0"]], list "Transport UP Layer Address Info to Remove List" [[word "IP-Sec Transport Layer Address" "0"]]]
  facts := [
    { what := "it is about the TNL configuration of the IPsec tunnel that carries the GTP traffic" },
    { what := "it is the address of the IPsec endpoint", ie := ["Transport UP Layer Address Info to Add List", "IP-Sec Transport Layer Address"], place := [1] },
    { what := "it is the address of the IPsec endpoint", ie := ["Transport UP Layer Address Info to Remove List", "IP-Sec Transport Layer Address"], place := [1] }]

/-! ## 9.3.2.6 URI -/

/-- The table of 9.3.2.6. The element is this row: the message writes it once, under its own name for it. -/
def uriIeTable : List Row := [
  must_ "URI" (.text 0 4294967295)]

/-- The IEs of the messages that are this element. -/
def uriIePlaces : ElementPlaces := { ends := [["Trace Collection Entity URI"]], shape := .single "URI" }

/-- What the sender says by the element of 9.3.2.6. -/
def uriIeMeanings : List MessageMeaning := [
    { ie := ["URI"], written := .any, fact := "it is a Uniform Resource Identifier" }]

/-- An example of this element, with what the sender of the message knows. -/
def uriIeExample : ElementSent "URI" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "URI" "node 1"]
  facts := [
    { what := "it is a Uniform Resource Identifier", ie := ["URI"] }]

end FiveG.F1ap
