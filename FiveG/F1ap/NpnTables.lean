import FiveG.F1ap.Elements

/-! F1AP, non-public networks, traces and MDT: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.88 Trace Activation -/

/-- The table of 9.3.1.88. -/
def traceActivationIeTable : List Row := [
  must_ "Trace ID" (.octets (some (8, 8))),
  must_ "Interfaces To Trace" (.bits 8 8),
  must_ "Trace Depth" (.words ["minimum", "medium", "maximum", "minimumWithoutVendorSpecificExtension", "mediumWithoutVendorSpecificExtension", "maximumWithoutVendorSpecificExtension", "MinimumOnlyVendorSpecificTraceRecord", "MediumOnlyVendorSpecificTraceRecord", "MaximumOnlyVendorSpecificTraceRecord"]),
  must_ "Trace Collection Entity IP Address" (.elsewhere "38.473 9.3.2.3"),
  may_ "MDT Configuration" (.elsewhere "38.473 9.3.1.150") (some .ignore),
  may_ "Trace Collection Entity URI" (.elsewhere "38.473 9.3.2.6") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def traceActivationIePlaces : ElementPlaces := { ends := [["Trace Activation"]] }

/-- What the sender says by the element of 9.3.1.88. -/
def traceActivationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is for the activation of a trace session" },
    { ie := ["Trace ID"], written := .any, fact := "its first 6 octets are the Trace Reference of TS 32.422, the PLMN coded as 9.3.1.14 has it, and its last 2 octets the Trace Recording Session Reference of TS 32.422" },
    { ie := ["Interfaces To Trace"], written := (.bit 1 true), fact := "the interface NG-C should be traced" },
    { ie := ["Interfaces To Trace"], written := (.bit 1 false), fact := "the interface NG-C should be traced", so := false },
    { ie := ["Interfaces To Trace"], written := (.bit 2 true), fact := "the interface Xn-C should be traced" },
    { ie := ["Interfaces To Trace"], written := (.bit 2 false), fact := "the interface Xn-C should be traced", so := false },
    { ie := ["Interfaces To Trace"], written := (.bit 3 true), fact := "the interface Uu should be traced" },
    { ie := ["Interfaces To Trace"], written := (.bit 3 false), fact := "the interface Uu should be traced", so := false },
    { ie := ["Interfaces To Trace"], written := (.bit 4 true), fact := "the interface F1-C should be traced" },
    { ie := ["Interfaces To Trace"], written := (.bit 4 false), fact := "the interface F1-C should be traced", so := false },
    { ie := ["Interfaces To Trace"], written := (.bit 5 true), fact := "the interface E1 should be traced" },
    { ie := ["Interfaces To Trace"], written := (.bit 5 false), fact := "the interface E1 should be traced", so := false },
    { ie := ["Trace Collection Entity IP Address"], written := .any, fact := "it is for file-based reporting, as TS 32.422 has it" },
    { ie := ["Trace Collection Entity URI"], written := .any, fact := "it is for streaming-based reporting, as TS 32.422 has it, and takes the place of the Trace Collection Entity IP Address" }]

/-- What the receiver should do with the element of 9.3.1.88.
Differs: FiveG.F1ap.cellTrafficTraceAdvice, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def traceActivationIeAdvice : List ReceiverDuty := [
    { ie := ["Trace Collection Entity IP Address"], deed := "uses the IE", when := (.has "Trace Collection Entity URI"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def traceActivationIeExample : ElementSent "Trace Activation" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], word "Interfaces To Trace" "10000000", word "Trace Depth" "minimum", word "Trace Collection Entity IP Address" "0", word "Trace Collection Entity URI" "node 1"]
  criticality := [("MDT Configuration", .ignore), ("Trace Collection Entity URI", .ignore)]
  facts := [
    { what := "it is for the activation of a trace session" },
    { what := "its first 6 octets are the Trace Reference of TS 32.422, the PLMN coded as 9.3.1.14 has it, and its last 2 octets the Trace Recording Session Reference of TS 32.422", ie := ["Trace ID"] },
    { what := "the interface NG-C should be traced", ie := ["Interfaces To Trace"] }]

/-! ## 9.3.1.150 MDT Configuration -/

/-- The table of 9.3.1.150. -/
def mdtConfigurationIeTable : List Row := [
  must_ "MDT Activation" (.words ["Immediate MDT only", "Immediate MDT and Trace"]),
  must_ "Measurements to Activate" (.bits 8 8),
  if_ "M2 Configuration" (.words ["true"]),
  if_ "M5 Configuration" (.elsewhere "38.473 9.3.1.152"),
  if_ "M6 Configuration" (.elsewhere "38.473 9.3.1.153"),
  if_ "M7 Configuration" (.elsewhere "38.473 9.3.1.154")]

/-- The IEs of the messages that are this element. -/
def mdtConfigurationIePlaces : ElementPlaces := { ends := [["MDT Configuration"]] }

/-- When these IEs of 9.3.1.150 are there. -/
def mdtConfigurationIeConditions : List PresenceCondition := [
    { ie := ["M2 Configuration"], when := (.bit "Measurements to Activate" 2) },
    { ie := ["M5 Configuration"], when := (.bit "Measurements to Activate" 5) },
    { ie := ["M6 Configuration"], when := (.bit "Measurements to Activate" 7) },
    { ie := ["M7 Configuration"], when := (.bit "Measurements to Activate" 8) }]

/-- What the sender says by the element of 9.3.1.150. -/
def mdtConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the parameters of the MDT configuration" },
    { ie := ["Measurements to Activate"], written := (.bit 2 true), fact := "the MDT measurement M2 of TS 37.320 is to be activated" },
    { ie := ["Measurements to Activate"], written := (.bit 2 false), fact := "the MDT measurement M2 of TS 37.320 is to be activated", so := false },
    { ie := ["Measurements to Activate"], written := (.bit 5 true), fact := "the MDT measurement M5 of TS 37.320 is to be activated" },
    { ie := ["Measurements to Activate"], written := (.bit 5 false), fact := "the MDT measurement M5 of TS 37.320 is to be activated", so := false },
    { ie := ["Measurements to Activate"], written := (.bit 7 true), fact := "the MDT measurement M6 of TS 37.320 is to be activated" },
    { ie := ["Measurements to Activate"], written := (.bit 7 false), fact := "the MDT measurement M6 of TS 37.320 is to be activated", so := false },
    { ie := ["Measurements to Activate"], written := (.bit 8 true), fact := "the MDT measurement M7 of TS 37.320 is to be activated" },
    { ie := ["Measurements to Activate"], written := (.bit 8 false), fact := "the MDT measurement M7 of TS 37.320 is to be activated", so := false }]

/-- What the receiver does with the element of 9.3.1.150, or with these IEs of it. -/
def mdtConfigurationIeDuties : List ReceiverDuty := [
    { ie := ["Measurements to Activate"], deed := "uses bit 1, 3, 4 or 6 of the IE", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def mdtConfigurationIeExample : ElementSent "MDT Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "MDT Activation" "Immediate MDT only", word "Measurements to Activate" "01001010", word "M2 Configuration" "true", num "M5 Configuration" 7, num "M6 Configuration" 7]
  facts := [
    { what := "these are the parameters of the MDT configuration" },
    { what := "the MDT measurement M2 of TS 37.320 is to be activated", ie := ["Measurements to Activate"] },
    { what := "the MDT measurement M5 of TS 37.320 is to be activated", ie := ["Measurements to Activate"] }]

/-! ## 9.3.1.151 MDT PLMN List -/

/-- The table of 9.3.1.151. The element is this row: the message writes it once, under its own name for it. -/
def mdtPlmnListIeTable : List Row := [
  .list "MDT PLMN List" .mandatory none "" none 1 16 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14")]]

/-- The IEs of the messages that are this element. -/
def mdtPlmnListIePlaces : ElementPlaces := { ends := [["Management Based MDT PLMN List"]], shape := .listed "MDT PLMN List" }

/-- What the sender says by the element of 9.3.1.151. -/
def mdtPlmnListIeMeanings : List MessageMeaning := [
    { ie := ["MDT PLMN List"], written := .any, fact := "MDT is allowed for these PLMNs" }]

/-- An example of this element, with what the sender of the message knows. -/
def mdtPlmnListIeExample : ElementSent "MDT PLMN List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "MDT PLMN List" [[raw "PLMN Identity" [1, 1, 1]]]]
  facts := [
    { what := "MDT is allowed for these PLMNs", ie := ["MDT PLMN List"] }]

/-! ## 9.3.1.152 M5 Configuration -/

/-- The table of 9.3.1.152. -/
def m5ConfigurationIeTable : List Row := [
  must_ "M5 Collection Period" (.words ["ms1024", "ms2048", "ms5120", "ms10240", "min1"]),
  must_ "M5 Links to log" (.words ["uplink", "downlink", "both-uplink-and-downlink"]),
  may_ "M5 Report Amount" (.words ["1", "2", "4", "8", "16", "32", "64", "infinity"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def m5ConfigurationIePlaces : ElementPlaces := { ends := [["M5 Configuration"]] }

/-- What the sender says by the element of 9.3.1.152. -/
def m5ConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the parameters for collecting the M5 measurement" },
    { ie := ["M5 Report Amount"], written := .any, fact := "this is the number of reports" }]

/-- An example of this element, with what the sender of the message knows. -/
def m5ConfigurationIeExample : ElementSent "M5 Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "M5 Collection Period" "ms1024", word "M5 Links to log" "uplink", word "M5 Report Amount" "1"]
  criticality := [("M5 Report Amount", .ignore)]
  facts := [
    { what := "these are the parameters for collecting the M5 measurement" },
    { what := "this is the number of reports", ie := ["M5 Report Amount"] }]

/-! ## 9.3.1.153 M6 Configuration -/

/-- The table of 9.3.1.153. -/
def m6ConfigurationIeTable : List Row := [
  must_ "M6 Report Interval" (.words ["ms120", "ms240", "ms640", "ms1024", "ms2048", "ms5120", "ms10240", "ms20480", "ms40960", "min1", "min6", "min12", "min30", "ms480"]),
  must_ "M6 Links to log" (.words ["uplink", "downlink", "both-uplink-and-downlink"]),
  may_ "M6 Report Amount" (.words ["1", "2", "4", "8", "16", "32", "64", "infinity"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def m6ConfigurationIePlaces : ElementPlaces := { ends := [["M6 Configuration"]] }

/-- What the sender says by the element of 9.3.1.153. -/
def m6ConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the parameters for collecting the M6 measurement" },
    { ie := ["M6 Report Amount"], written := .any, fact := "this is the number of reports" }]

/-- An example of this element, with what the sender of the message knows. -/
def m6ConfigurationIeExample : ElementSent "M6 Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "M6 Report Interval" "ms120", word "M6 Links to log" "uplink", word "M6 Report Amount" "1"]
  criticality := [("M6 Report Amount", .ignore)]
  facts := [
    { what := "these are the parameters for collecting the M6 measurement" },
    { what := "this is the number of reports", ie := ["M6 Report Amount"] }]

/-! ## 9.3.1.154 M7 Configuration -/

/-- The table of 9.3.1.154. -/
def m7ConfigurationIeTable : List Row := [
  must_ "M7 Collection Period" (.integer [(1, 60)]),
  must_ "M7 Links to log" (.words ["downlink"]),
  may_ "M7 Report Amount" (.words ["1", "2", "4", "8", "16", "32", "64", "infinity"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def m7ConfigurationIePlaces : ElementPlaces := { ends := [["M7 Configuration"]] }

/-- What the sender says by the element of 9.3.1.154. -/
def m7ConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the parameters for collecting the M7 measurement" },
    { ie := ["M7 Report Amount"], written := .any, fact := "this is the number of reports" },
    { ie := ["M7 Collection Period"], written := .any, fact := "its unit is minutes" }]

/-- An example of this element, with what the sender of the message knows. -/
def m7ConfigurationIeExample : ElementSent "M7 Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "M7 Collection Period" 1, word "M7 Links to log" "downlink", word "M7 Report Amount" "1"]
  criticality := [("M7 Report Amount", .ignore)]
  facts := [
    { what := "these are the parameters for collecting the M7 measurement" },
    { what := "this is the number of reports", ie := ["M7 Report Amount"] },
    { what := "its unit is minutes", ie := ["M7 Collection Period"] }]

/-! ## 9.3.1.155 NID -/

/-- The table of 9.3.1.155. The element is this row: the message writes it once, under its own name for it. -/
def nidIeTable : List Row := [
  must_ "NID" (.bits 44 44)]

/-- The IEs of the messages that are this element. -/
def nidIePlaces : ElementPlaces := { ends := [["NID"], ["Serving NID"]], shape := .single "NID" }

/-- What the sender says by the element of 9.3.1.155. -/
def nidIeMeanings : List MessageMeaning := [
    { ie := ["NID"], written := .any, fact := "with the identifier of a PLMN, it identifies a stand-alone non-public network, as TS 23.003 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def nidIeExample : ElementSent "NID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "NID" "00000000000000000000000000000000000000000000"]
  facts := [
    { what := "with the identifier of a PLMN, it identifies a stand-alone non-public network, as TS 23.003 has it", ie := ["NID"] }]

/-! ## 9.3.1.156 NPN Support Information -/

/-- The table of 9.3.1.156. -/
def npnSupportInformationIeTable : List Row := [
  .choice "NPN Support Information" .mandatory none [
    .group "SNPN Information" .alternative none [
      must_ "NID" (.elsewhere "38.473 9.3.1.155")]]]

/-- The IEs of the messages that are this element. -/
def npnSupportInformationIePlaces : ElementPlaces := { ends := [["NPN Support Information"]] }

/-- What the sender says by the element of 9.3.1.156. -/
def npnSupportInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the NPN that goes with the network slicing information" }]

/-- An example of this element, with what the sender of the message knows. -/
def npnSupportInformationIeExample : ElementSent "NPN Support Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "SNPN Information" [word "NID" "00000000000000000000000000000000000000000000"]]
  facts := [
    { what := "it is about the NPN that goes with the network slicing information" }]

/-! ## 9.3.1.157 NPN Broadcast Information -/

/-- The table of 9.3.1.157. -/
def npnBroadcastInformationIeTable : List Row := [
  .choice "NPN Broadcast Information per PLMN" .mandatory none [
    .group "SNPN Information" .alternative none [
      must_ "Broadcast SNPN ID List" (.elsewhere "38.473 9.3.1.158")],
    .group "PNI-NPN Information" .alternative none [
      must_ "Broadcast PNI-NPN ID List" (.elsewhere "38.473 9.3.1.162")]]]

/-- The IEs of the messages that are this element. -/
def npnBroadcastInformationIePlaces : ElementPlaces := { ends := [["NPN Broadcast Information"]] }

/-- What the sender says by the element of 9.3.1.157. -/
def npnBroadcastInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is what is broadcast about NPNs" }]

/-- An example of this element, with what the sender of the message knows. -/
def npnBroadcastInformationIeExample : ElementSent "NPN Broadcast Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "SNPN Information" [list "Broadcast SNPN ID List" [[raw "PLMN Identity" [1, 1, 1], list "Broadcast NID List" [[word "NID" "00000000000000000000000000000000000000000000"]]]]]]
  facts := [
    { what := "it is what is broadcast about NPNs" }]

/-! ## 9.3.1.158 Broadcast SNPN ID List -/

/-- The table of 9.3.1.158. The element is this row: the message writes it once, under its own name for it. -/
def broadcastSnpnIdListIeTable : List Row := [
  .list "Broadcast SNPN ID List" .mandatory none "" none 1 12 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    must_ "Broadcast NID List" (.elsewhere "38.473 9.3.1.159")]]

/-- The IEs of the messages that are this element. -/
def broadcastSnpnIdListIePlaces : ElementPlaces := { ends := [["Broadcast SNPN ID List"]], shape := .listed "Broadcast SNPN ID List" }

/-- What the sender says by the element of 9.3.1.158. -/
def broadcastSnpnIdListIeMeanings : List MessageMeaning := [
    { ie := ["Broadcast SNPN ID List"], written := .any, fact := "these SNPNs are broadcast, with the PLMNs that they go with" }]

/-- An example of this element, with what the sender of the message knows. -/
def broadcastSnpnIdListIeExample : ElementSent "Broadcast SNPN ID List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Broadcast SNPN ID List" [[raw "PLMN Identity" [1, 1, 1], list "Broadcast NID List" [[word "NID" "00000000000000000000000000000000000000000000"]]]]]
  facts := [
    { what := "these SNPNs are broadcast, with the PLMNs that they go with", ie := ["Broadcast SNPN ID List"] }]

/-! ## 9.3.1.159 Broadcast NID List -/

/-- The table of 9.3.1.159. The element is this row: the message writes it once, under its own name for it. -/
def broadcastNidListIeTable : List Row := [
  .list "Broadcast NID" .mandatory none "" none 1 12 [
    must_ "NID" (.elsewhere "38.473 9.3.1.155")]]

/-- The IEs of the messages that are this element. -/
def broadcastNidListIePlaces : ElementPlaces := { ends := [["Broadcast NID List"], ["Available NID List"]], shape := .listed "Broadcast NID" }

/-- What the sender says by the element of 9.3.1.159. -/
def broadcastNidListIeMeanings : List MessageMeaning := [
    { ie := ["Broadcast NID"], written := .any, fact := "these are NIDs" }]

/-- An example of this element, with what the sender of the message knows. -/
def broadcastNidListIeExample : ElementSent "Broadcast NID List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Broadcast NID" [[word "NID" "00000000000000000000000000000000000000000000"]]]
  facts := [
    { what := "these are NIDs", ie := ["Broadcast NID"] }]

/-! ## 9.3.1.160 Broadcast CAG-Identifier List -/

/-- The table of 9.3.1.160. The element is this row: the message writes it once, under its own name for it. -/
def broadcastCagIdentifierListIeTable : List Row := [
  .list "Broadcast CAG-Identifier List" .mandatory none "" none 1 12 [
    must_ "CAG ID" (.elsewhere "38.473 9.3.1.161")]]

/-- The IEs of the messages that are this element. -/
def broadcastCagIdentifierListIePlaces : ElementPlaces := { ends := [["Broadcast CAG-Identifier List"]], shape := .listed "Broadcast CAG-Identifier List" }

/-- What the sender says by the element of 9.3.1.160. -/
def broadcastCagIdentifierListIeMeanings : List MessageMeaning := [
    { ie := ["Broadcast CAG-Identifier List"], written := .any, fact := "these are CAG-Identifiers" }]

/-- An example of this element, with what the sender of the message knows. -/
def broadcastCagIdentifierListIeExample : ElementSent "Broadcast CAG-Identifier List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Broadcast CAG-Identifier List" [[word "CAG ID" "00000000000000000000000000000000"]]]
  facts := [
    { what := "these are CAG-Identifiers", ie := ["Broadcast CAG-Identifier List"] }]

/-! ## 9.3.1.161 CAG ID -/

/-- The table of 9.3.1.161. The element is this row: the message writes it once, under its own name for it. -/
def cagIdIeTable : List Row := [
  must_ "CAG ID" (.bits 32 32)]

/-- The IEs of the messages that are this element. -/
def cagIdIePlaces : ElementPlaces := { ends := [["CAG ID"]], shape := .single "CAG ID" }

/-- What the sender says by the element of 9.3.1.161. -/
def cagIdIeMeanings : List MessageMeaning := [
    { ie := ["CAG ID"], written := .any, fact := "with the identifier of a PLMN, it identifies a public network integrated NPN, as TS 23.003 has it: it is a Closed Access Group ID of NR" }]

/-- An example of this element, with what the sender of the message knows. -/
def cagIdIeExample : ElementSent "CAG ID" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "CAG ID" "00000000000000000000000000000000"]
  facts := [
    { what := "with the identifier of a PLMN, it identifies a public network integrated NPN, as TS 23.003 has it: it is a Closed Access Group ID of NR", ie := ["CAG ID"] }]

/-! ## 9.3.1.162 Broadcast PNI-NPN ID Information -/

/-- The table of 9.3.1.162. The element is this row: the message writes it once, under its own name for it. -/
def broadcastPniNpnIdInformationIeTable : List Row := [
  .list "Broadcast PNI-NPN ID Information" .mandatory none "" none 1 12 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    must_ "Broadcast CAG-Identifier List" (.elsewhere "38.473 9.3.1.160")]]

/-- The IEs of the messages that are this element. -/
def broadcastPniNpnIdInformationIePlaces : ElementPlaces := { ends := [["Broadcast PNI-NPN ID List"]], shape := .listed "Broadcast PNI-NPN ID Information" }

/-- What the sender says by the element of 9.3.1.162. -/
def broadcastPniNpnIdInformationIeMeanings : List MessageMeaning := [
    { ie := ["Broadcast PNI-NPN ID Information"], written := .any, fact := "these are PNI-NPN IDs, with the PLMNs that are broadcast" }]

/-- An example of this element, with what the sender of the message knows. -/
def broadcastPniNpnIdInformationIeExample : ElementSent "Broadcast PNI-NPN ID Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Broadcast PNI-NPN ID Information" [[raw "PLMN Identity" [1, 1, 1], list "Broadcast CAG-Identifier List" [[word "CAG ID" "00000000000000000000000000000000"]]]]]
  facts := [
    { what := "these are PNI-NPN IDs, with the PLMNs that are broadcast", ie := ["Broadcast PNI-NPN ID Information"] }]

/-! ## 9.3.1.163 Available SNPN ID List -/

/-- The table of 9.3.1.163. The element is this row: the message writes it once, under its own name for it. -/
def availableSnpnIdListIeTable : List Row := [
  .list "Available SNPN ID List" .mandatory none "" none 1 12 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    must_ "Available NID List" (.elsewhere "38.473 9.3.1.159")]]

/-- The IEs of the messages that are this element. -/
def availableSnpnIdListIePlaces : ElementPlaces := { ends := [["Available SNPN ID List"]], shape := .listed "Available SNPN ID List" }

/-- What the sender says by the element of 9.3.1.163. -/
def availableSnpnIdListIeMeanings : List MessageMeaning := [
    { ie := ["Available SNPN ID List"], written := .any, fact := "these SNPN IDs are available" }]

/-- An example of this element, with what the sender of the message knows. -/
def availableSnpnIdListIeExample : ElementSent "Available SNPN ID List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Available SNPN ID List" [[raw "PLMN Identity" [1, 1, 1], list "Available NID List" [[word "NID" "00000000000000000000000000000000000000000000"]]]]]
  facts := [
    { what := "these SNPN IDs are available", ie := ["Available SNPN ID List"] }]

/-! ## 9.3.1.274 MDT PLMN Modification List -/

/-- The table of 9.3.1.274. The element is this row: the message writes it once, under its own name for it. -/
def mdtPlmnModificationListIeTable : List Row := [
  .list "MDT PLMN Modification List" .mandatory none "" none 0 16 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14")]]

/-- The IEs of the messages that are this element. -/
def mdtPlmnModificationListIePlaces : ElementPlaces := { ends := [["Management Based MDT PLMN Modification List"]], shape := .listed "MDT PLMN Modification List" }

/-- What the sender says by the element of 9.3.1.274. -/
def mdtPlmnModificationListIeMeanings : List MessageMeaning := [
    { ie := ["MDT PLMN Modification List"], written := .any, fact := "these are from now on the PLMNs for which MDT is allowed" },
    { ie := ["MDT PLMN Modification List"], written := .nothing, fact := "MDT is allowed for no PLMN" }]

/-- An example of this element, with what the sender of the message knows. -/
def mdtPlmnModificationListIeExample : ElementSent "MDT PLMN Modification List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "MDT PLMN Modification List" [[raw "PLMN Identity" [1, 1, 1]]]]
  facts := [
    { what := "these are from now on the PLMNs for which MDT is allowed", ie := ["MDT PLMN Modification List"] }]

end FiveG.F1ap
