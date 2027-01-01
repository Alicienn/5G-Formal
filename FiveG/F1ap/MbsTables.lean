import FiveG.F1ap.Elements

/-! F1AP, MBS sessions: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.218 MBS Session ID -/

/-- The table of 9.3.1.218. -/
def mbsSessionIdIeTable : List Row := [
  must_ "TMGI" (.octets (some (6, 6))),
  may_ "NID" (.elsewhere "38.473 9.3.1.155")]

/-- The IEs of the messages that are this element. -/
def mbsSessionIdIePlaces : ElementPlaces := { ends := [["MBS Session ID"]] }

/-- What the sender says by the element of 9.3.1.218. -/
def mbsSessionIdIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it identifies an MBS session, and no other" },
    { ie := ["TMGI"], written := .any, fact := "it is coded as the TMGI of TS 23.003" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsSessionIdIeExample : ElementSent "MBS Session ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "TMGI" [1, 1, 1, 1, 1, 1]]
  facts := [
    { what := "it identifies an MBS session, and no other" },
    { what := "it is coded as the TMGI of TS 23.003", ie := ["TMGI"] }]

/-! ## 9.3.1.219 gNB-CU MBS F1AP ID -/

/-- The table of 9.3.1.219. The element is this row: the message writes it once, under its own name for it. -/
def gnbCuMbsF1apIdIeTable : List Row := [
  must_ "gNB-CU MBS F1AP ID" (.integer [(0, 4294967295)])]

/-- The IEs of the messages that are this element. -/
def gnbCuMbsF1apIdIePlaces : ElementPlaces := { ends := [["gNB-CU MBS F1AP ID"]], shape := .single "gNB-CU MBS F1AP ID" }

/-- What the sender says by the element of 9.3.1.219. -/
def gnbCuMbsF1apIdIeMeanings : List MessageMeaning := [
    { ie := ["gNB-CU MBS F1AP ID"], written := .any, fact := "it is the one number of this MBS association over the F1 interface within the gNB-CU" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbCuMbsF1apIdIeExample : ElementSent "gNB-CU MBS F1AP ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU MBS F1AP ID" 1]
  facts := [
    { what := "it is the one number of this MBS association over the F1 interface within the gNB-CU", ie := ["gNB-CU MBS F1AP ID"] }]

/-! ## 9.3.1.220 gNB-DU MBS F1AP ID -/

/-- The table of 9.3.1.220. The element is this row: the message writes it once, under its own name for it. -/
def gnbDuMbsF1apIdIeTable : List Row := [
  must_ "gNB-DU MBS F1AP ID" (.integer [(0, 4294967295)])]

/-- The IEs of the messages that are this element. -/
def gnbDuMbsF1apIdIePlaces : ElementPlaces := { ends := [["gNB-DU MBS F1AP ID"]], shape := .single "gNB-DU MBS F1AP ID" }

/-- What the sender says by the element of 9.3.1.220. -/
def gnbDuMbsF1apIdIeMeanings : List MessageMeaning := [
    { ie := ["gNB-DU MBS F1AP ID"], written := .any, fact := "it is the one number of this MBS association over the F1 interface within the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbDuMbsF1apIdIeExample : ElementSent "gNB-DU MBS F1AP ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-DU MBS F1AP ID" 1]
  facts := [
    { what := "it is the one number of this MBS association over the F1 interface within the gNB-DU", ie := ["gNB-DU MBS F1AP ID"] }]

/-! ## 9.3.1.221 MBS Area Session ID -/

/-- The table of 9.3.1.221. The element is this row: the message writes it once, under its own name for it. -/
def mbsAreaSessionIdIeTable : List Row := [
  must_ "MBS Area Session ID" (.integer [(0, 65535)])]

/-- The IEs of the messages that are this element. -/
def mbsAreaSessionIdIePlaces : ElementPlaces := { ends := [["MBS Area Session ID"]], shape := .single "MBS Area Session ID" }

/-- What the sender says by the element of 9.3.1.221. -/
def mbsAreaSessionIdIeMeanings : List MessageMeaning := [
    { ie := ["MBS Area Session ID"], written := .any, fact := "this is the Area Session ID of an MBS session whose content depends on the location" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsAreaSessionIdIeExample : ElementSent "MBS Area Session ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "MBS Area Session ID" 1]
  facts := [
    { what := "this is the Area Session ID of an MBS session whose content depends on the location", ie := ["MBS Area Session ID"] }]

/-! ## 9.3.1.222 MBS Service Area -/

/-- The table of 9.3.1.222. -/
def mbsServiceAreaIeTable : List Row := [
  .choice "Session Type" .mandatory none [
    .group "location independent" .alternative none [
      must_ "MBS Service Area Information" (.elsewhere "38.473 9.3.1.223")],
    .group "location dependent" .alternative none [
      .list "MBS Service Area Information Location Dependent List" .mandatory none "" none 1 256 [
        must_ "MBS Area Session ID" (.elsewhere "38.473 9.3.1.221"),
        must_ "MBS Service Area Information" (.elsewhere "38.473 9.3.1.223")]]]]

/-- The IEs of the messages that are this element. -/
def mbsServiceAreaIePlaces : ElementPlaces := { ends := [["MBS Service Area"]] }

/-- What the sender says by the element of 9.3.1.222. -/
def mbsServiceAreaIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the MBS service area" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsServiceAreaIeExample : ElementSent "MBS Service Area" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "location independent" [num "MBS Service Area Information" 7]]
  facts := [
    { what := "this is the MBS service area" }]

/-! ## 9.3.1.223 MBS Service Area Information -/

/-- The table of 9.3.1.223. -/
def mbsServiceAreaInformationIeTable : List Row := [
  .list "MBS Service Area Cell List" .optional none "" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")],
  .list "MBS Service Area TAI List" .optional none "" none 1 512 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    must_ "5GS TAC" (.elsewhere "38.473 9.3.1.29")]]

/-- The IEs of the messages that are this element. -/
def mbsServiceAreaInformationIePlaces : ElementPlaces := { ends := [["MBS Service Area Information"]] }

/-- What the sender says by the element of 9.3.1.223. -/
def mbsServiceAreaInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the MBS service area" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsServiceAreaInformationIeExample : ElementSent "MBS Service Area Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "MBS Service Area Cell List" [[num "NR CGI" 7]]]
  facts := [
    { what := "it is about the MBS service area" }]

/-! ## 9.3.1.224 MRB ID -/

/-- The table of 9.3.1.224. The element is this row: the message writes it once, under its own name for it. -/
def mrbIdIeTable : List Row := [
  must_ "MRB ID" (.integer [(1, 512)])]

/-- The IEs of the messages that are this element. -/
def mrbIdIePlaces : ElementPlaces := { ends := [["MRB ID"], ["Source MRB ID"]], shape := .single "MRB ID" }

/-- What the sender says by the element of 9.3.1.224. -/
def mrbIdIeMeanings : List MessageMeaning := [
    { ie := ["MRB ID"], written := .any, fact := "it is the MRB ID of TS 38.401" }]

/-- An example of this element, with what the sender of the message knows. -/
def mrbIdIeExample : ElementSent "MRB ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "MRB ID" 1]
  facts := [
    { what := "it is the MRB ID of TS 38.401", ie := ["MRB ID"] }]

/-! ## 9.3.1.225 MBS CU to DU RRC Information -/

/-- The table of 9.3.1.225. -/
def mbsCuToDuRrcInformationIeTable : List Row := [
  .list "MBS Broadcast Cell List" .mandatory none "MBS Broadcast Cell Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "mtch-neighbourCell" (.octets none)],
  .list "MBS Broadcast MRB List" .mandatory none "MBS Broadcast MRB Item" none 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB PDCP Config Broadcast" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def mbsCuToDuRrcInformationIePlaces : ElementPlaces := { ends := [["MBS CU to DU RRC Information"]] }

/-- What these IEs of 9.3.1.225 have in them. -/
def mbsCuToDuRrcInformationIeContents : List Content := [
    { ie := ["MBS Broadcast Cell List", "mtch-neighbourCell"], held := (.holds ["mtch-NeighbourCell-r17"]) },
    { ie := ["MBS Broadcast MRB List", "MRB PDCP Config Broadcast"], held := (.holds ["MRB-PDCP-ConfigBroadcast"]) }]

/-- What the sender says by the element of 9.3.1.225. -/
def mbsCuToDuRrcInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the RRC information for MBS from the gNB-CU to the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsCuToDuRrcInformationIeExample : ElementSent "MBS CU to DU RRC Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "MBS Broadcast Cell List" [[num "NR CGI" 7, group "mtch-neighbourCell" [group "mtch-NeighbourCell-r17" []]]], list "MBS Broadcast MRB List" [[num "MRB ID" 1, group "MRB PDCP Config Broadcast" [group "MRB-PDCP-ConfigBroadcast" []]]]]
  facts := [
    { what := "this is the RRC information for MBS from the gNB-CU to the gNB-DU" }]

/-! ## 9.3.1.226 MBS Broadcast Neighbour Cell List -/

/-- The table of 9.3.1.226. The element is this row: the message writes it once, under its own name for it. -/
def mbsBroadcastNeighbourCellListIeTable : List Row := [
  must_ "MBS Broadcast Neighbour Cell List" (.octets none)]

/-- The IEs of the messages that are this element. -/
def mbsBroadcastNeighbourCellListIePlaces : ElementPlaces := { ends := [["MBS Broadcast Neighbour Cell List"]], shape := .single "MBS Broadcast Neighbour Cell List" }

/-- What these IEs of 9.3.1.226 have in them. -/
def mbsBroadcastNeighbourCellListIeContents : List Content := [
    { ie := ["MBS Broadcast Neighbour Cell List"], held := (.holds ["MBS-NeighbourCellList"]) }]

/-- What the sender says by the element of 9.3.1.226. -/
def mbsBroadcastNeighbourCellListIeMeanings : List MessageMeaning := [
    { ie := ["MBS Broadcast Neighbour Cell List"], written := .any, fact := "these neighbour cells provide too the MBS sessions that go on over broadcast MRBs in the present cells" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsBroadcastNeighbourCellListIeExample : ElementSent "MBS Broadcast Neighbour Cell List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "MBS Broadcast Neighbour Cell List" [group "MBS-NeighbourCellList" []]]
  facts := [
    { what := "these neighbour cells provide too the MBS sessions that go on over broadcast MRBs in the present cells", ie := ["MBS Broadcast Neighbour Cell List"] }]

/-! ## 9.3.1.272 Multicast MBS Session List -/

/-- The table of 9.3.1.272. The element is this row: the message writes it once, under its own name for it. -/
def multicastMbsSessionListIeTable : List Row := [
  .list "Multicast MBS Session Item" .mandatory none "" none 1 256 [
    must_ "MBS Session ID" (.elsewhere "38.473 9.3.1.218")]]

/-- The IEs of the messages that are this element. -/
def multicastMbsSessionListIePlaces : ElementPlaces := { ends := [["Multicast MBS Session Setup List"], ["Multicast MBS Session Remove List"]], shape := .listed "Multicast MBS Session Item" }

/-- What the sender says by the element of 9.3.1.272. -/
def multicastMbsSessionListIeMeanings : List MessageMeaning := [
    { ie := ["Multicast MBS Session Item"], written := .any, fact := "the UE has joined these multicast MBS sessions" }]

/-- An example of this element, with what the sender of the message knows. -/
def multicastMbsSessionListIeExample : ElementSent "Multicast MBS Session List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Multicast MBS Session Item" [[num "MBS Session ID" 7]]]
  facts := [
    { what := "the UE has joined these multicast MBS sessions", ie := ["Multicast MBS Session Item"] }]

/-! ## 9.3.1.275 MRB RLC Configuration -/

/-- The table of 9.3.1.275. The element is this row: the message writes it once, under its own name for it. -/
def mrbRlcConfigurationIeTable : List Row := [
  must_ "MRB RLC Configuration" (.words ["rlc-um-ptp", "rlc-am-ptp", "rlc-um-dl-ptm", "two-rlc-um-dl-ptp-and-dl-ptm", "three-rlc-um-dl-ptp-ul-ptp-dl-ptm", "two-rlc-am-ptp-um-dl-ptm"])]

/-- The IEs of the messages that are this element. -/
def mrbRlcConfigurationIePlaces : ElementPlaces := { ends := [["MRB Reconfigured RLC mode"]], shape := .single "MRB RLC Configuration" }

/-- What the sender says by the element of 9.3.1.275. -/
def mrbRlcConfigurationIeMeanings : List MessageMeaning := [
    { ie := ["MRB RLC Configuration"], written := .any, fact := "the gNB-DU tells how the RLC of the MRB is configured" },
    { ie := ["MRB RLC Configuration"], written := (.word "rlc-um-ptp"), fact := "the MRB is a multicast MRB with one RLC-UM configuration for PTP, for DL only or for both directions" },
    { ie := ["MRB RLC Configuration"], written := (.word "rlc-am-ptp"), fact := "the MRB is a multicast MRB with one RLC-AM entity for PTP" },
    { ie := ["MRB RLC Configuration"], written := (.word "rlc-um-dl-ptm"), fact := "the MRB is a multicast MRB with one RLC-UM entity for PTM, for DL only" },
    { ie := ["MRB RLC Configuration"], written := (.word "two-rlc-um-dl-ptp-and-dl-ptm"), fact := "the MRB is a multicast MRB with two RLC-UM entities, both for DL only: one for PTP, one for PTM" },
    { ie := ["MRB RLC Configuration"], written := (.word "three-rlc-um-dl-ptp-ul-ptp-dl-ptm"), fact := "the MRB is a multicast MRB with three RLC-UM entities: one for DL PTP, one for UL PTP, and one for PTM for DL only" },
    { ie := ["MRB RLC Configuration"], written := (.word "two-rlc-am-ptp-um-dl-ptm"), fact := "the MRB is a multicast MRB with two RLC entities: an RLC-AM one for PTP, and an RLC-UM one for PTM for DL only" }]

/-- An example of this element, with what the sender of the message knows. -/
def mrbRlcConfigurationIeExample : ElementSent "MRB RLC Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "MRB RLC Configuration" "rlc-um-ptp"]
  facts := [
    { what := "the gNB-DU tells how the RLC of the MRB is configured", ie := ["MRB RLC Configuration"] },
    { what := "the MRB is a multicast MRB with one RLC-UM configuration for PTP, for DL only or for both directions", ie := ["MRB RLC Configuration"] }]

/-! ## 9.3.1.287 Broadcast Area Scope -/

/-- The table of 9.3.1.287. -/
def broadcastAreaScopeIeTable : List Row := [
  .choice "BroadcastAreaScope" .mandatory none [
    or_ "CompleteSuccess" .parts,
    .group "PartialSuccess" .alternative none [
      .list "Broadcast Cell List" .mandatory none "Broadcast Cell Item" none 1 512 [
        must_ "Cell ID" (.elsewhere "38.473 9.3.1.12")]]]]

/-- The IEs of the messages that are this element. -/
def broadcastAreaScopeIePlaces : ElementPlaces := { ends := [["Broadcast Area Scope"]] }

/-- What the sender says by the element of 9.3.1.287. -/
def broadcastAreaScopeIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the broadcast session is delivered in this area" },
    { ie := ["PartialSuccess", "Broadcast Cell List", "Cell ID"], written := .any, fact := "this cell has established the broadcast service" }]

/-- An example of this element, with what the sender of the message knows. -/
def broadcastAreaScopeIeExample : ElementSent "Broadcast Area Scope" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "PartialSuccess" [list "Broadcast Cell List" [[num "Cell ID" 7]]]]
  facts := [
    { what := "the broadcast session is delivered in this area" },
    { what := "this cell has established the broadcast service", ie := ["PartialSuccess", "Broadcast Cell List", "Cell ID"], place := [1] }]

/-! ## 9.3.1.290 Supported UE Type List -/

/-- The table of 9.3.1.290. The element is this row: the message writes it once, under its own name for it. -/
def supportedUeTypeListIeTable : List Row := [
  .list "Supported UE Type List Item IEs" .mandatory none "" none 1 8 [
    must_ "Supported UE type" (.words ["Non-(e)RedCap-UE", "(e)RedCap-UE"])]]

/-- The IEs of the messages that are this element. -/
def supportedUeTypeListIePlaces : ElementPlaces := { ends := [["Supported UE Type List"]], shape := .listed "Supported UE Type List Item IEs" }

/-- What the sender says by the element of 9.3.1.290. -/
def supportedUeTypeListIeMeanings : List MessageMeaning := [
    { ie := ["Supported UE Type List Item IEs"], written := .any, fact := "these types of UE are supported for the MBS session" }]

/-- An example of this element, with what the sender of the message knows. -/
def supportedUeTypeListIeExample : ElementSent "Supported UE Type List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Supported UE Type List Item IEs" [[word "Supported UE type" "Non-(e)RedCap-UE"]]]
  facts := [
    { what := "these types of UE are supported for the MBS session", ie := ["Supported UE Type List Item IEs"] }]

/-! ## 9.3.1.309 Associated Session ID -/

/-- The table of 9.3.1.309. The element is this row: the message writes it once, under its own name for it. -/
def associatedSessionIdIeTable : List Row := [
  must_ "Associated Session ID" (.octets none)]

/-- The IEs of the messages that are this element. -/
def associatedSessionIdIePlaces : ElementPlaces := { ends := [["Associated Session ID"]], shape := .single "Associated Session ID" }

/-- What the sender says by the element of 9.3.1.309. -/
def associatedSessionIdIeMeanings : List MessageMeaning := [
    { ie := ["Associated Session ID"], written := .any, fact := "the MBS Session IDs with it provide the same user data" },
    { ie := ["Associated Session ID"], written := .any, fact := "it is coded as the AssociatedSessionId of TS 29.571" }]

/-- What the receiver does with the element of 9.3.1.309, or with these IEs of it. -/
def associatedSessionIdIeDuties : List ReceiverDuty := [
    { ie := ["Associated Session ID"], deed := "interprets the content of the IE", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def associatedSessionIdIeExample : ElementSent "Associated Session ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "Associated Session ID" [1]]
  facts := [
    { what := "the MBS Session IDs with it provide the same user data", ie := ["Associated Session ID"] },
    { what := "it is coded as the AssociatedSessionId of TS 29.571", ie := ["Associated Session ID"] }]

/-! ## 9.3.2.7 BC Bearer Context F1-U TNL Info -/

/-- The table of 9.3.2.7. -/
def bcBearerContextF1UTnlInfoIeTable : List Row := [
  .choice "MBS Session Type" .mandatory none [
    .group "location independent" .alternative none [
      must_ "MBS F1-U Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "F1-U Tunnel Not Established" (.words ["true"]) (some .ignore)],
    .list "location dependent" .alternative none "Location dependent MBS F1-U Information Item" none 1 256 [
      must_ "MBS Area Session ID" (.elsewhere "38.473 9.3.1.221"),
      must_ "MBS F1-U Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "F1-U Tunnel Not Established" (.words ["true"]) (some .ignore)]]]

/-- The IEs of the messages that are this element. -/
def bcBearerContextF1UTnlInfoIePlaces : ElementPlaces := { ends := [["BC Bearer Context F1-U TNL Info at CU"], ["BC Bearer Context F1-U TNL Info at DU"]] }

/-- What the sender says by the element of 9.3.2.7. -/
def bcBearerContextF1UTnlInfoIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the F1-U TNL of an MBS session, for each Area Session ID if the session depends on the location" },
    { ie := ["location independent", "F1-U Tunnel Not Established"], written := .any, fact := "the F1-U tunnel is not established for this MBS session" },
    { ie := ["location dependent", "F1-U Tunnel Not Established"], written := .any, fact := "the F1-U tunnel is not established for this MBS session" }]

/-- An example of this element, with what the sender of the message knows. -/
def bcBearerContextF1UTnlInfoIeExample : ElementSent "BC Bearer Context F1-U TNL Info" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "location independent" [num "MBS F1-U Information" 7, word "F1-U Tunnel Not Established" "true"]]
  criticality := [("location independent > F1-U Tunnel Not Established", .ignore), ("location dependent > F1-U Tunnel Not Established", .ignore)]
  facts := [
    { what := "it is about the F1-U TNL of an MBS session, for each Area Session ID if the session depends on the location" },
    { what := "the F1-U tunnel is not established for this MBS session", ie := ["location independent", "F1-U Tunnel Not Established"] }]

/-! ## 9.3.2.8 MBS Multicast F1-U Context Descriptor -/

/-- The table of 9.3.2.8. -/
def mbsMulticastF1UContextDescriptorIeTable : List Row := [
  must_ "Multicast F1-U Context Reference F1" (.elsewhere "38.473 9.3.2.11"),
  must_ "MC F1-U Context usage" (.words ["ptm", "ptp", "ptp retransmission", "ptp forwarding"]),
  may_ "MBS Area Session ID" (.elsewhere "38.473 9.3.1.221")]

/-- The IEs of the messages that are this element. -/
def mbsMulticastF1UContextDescriptorIePlaces : ElementPlaces := { ends := [["MBS Multicast F1-U Context Descriptor"]] }

/-- What the sender says by the element of 9.3.2.8. -/
def mbsMulticastF1UContextDescriptorIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it refers to a Multicast F1-U Context and tells what this context is used for" },
    { ie := ["MC F1-U Context usage"], written := (.word "ptm"), fact := "the Multicast F1-U Context is set up for ptm transmissions, as the gNB-DU decided" },
    { ie := ["MC F1-U Context usage"], written := (.word "ptp"), fact := "the Multicast F1-U Context is set up for ptp transmissions, as the gNB-DU decided" },
    { ie := ["MC F1-U Context usage"], written := (.word "ptp retransmission"), fact := "the Multicast F1-U Context is set up for ptp retransmissions based on the PDCP status report, as the gNB-CU asked" },
    { ie := ["MC F1-U Context usage"], written := (.word "ptp forwarding"), fact := "the Multicast F1-U Context is set up to transmit from a given MBS progress on, as the gNB-CU asked" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsMulticastF1UContextDescriptorIeExample : ElementSent "MBS Multicast F1-U Context Descriptor" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "Multicast F1-U Context Reference F1" [1, 1, 1, 1], word "MC F1-U Context usage" "ptm"]
  facts := [
    { what := "it refers to a Multicast F1-U Context and tells what this context is used for" },
    { what := "the Multicast F1-U Context is set up for ptm transmissions, as the gNB-DU decided", ie := ["MC F1-U Context usage"] }]

/-! ## 9.3.2.10 MBS PTP Retransmission Tunnel Required -/

/-- The table of 9.3.2.10. The element is this row: the message writes it once, under its own name for it. -/
def mbsPtpRetransmissionTunnelRequiredIeTable : List Row := [
  must_ "MBS PTP Retransmission Tunnel Required" (.words ["true"])]

/-- The IEs of the messages that are this element. -/
def mbsPtpRetransmissionTunnelRequiredIePlaces : ElementPlaces := { ends := [["MBS PTP Retransmission Tunnel Required"]], shape := .single "MBS PTP Retransmission Tunnel Required" }

/-- What the sender says by the element of 9.3.2.10. -/
def mbsPtpRetransmissionTunnelRequiredIeMeanings : List MessageMeaning := [
    { ie := ["MBS PTP Retransmission Tunnel Required"], written := .any, fact := "a PTP retransmission F1-U tunnel is asked for, to send user data of a multicast MBS session again" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsPtpRetransmissionTunnelRequiredIeExample : ElementSent "MBS PTP Retransmission Tunnel Required" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "MBS PTP Retransmission Tunnel Required" "true"]
  facts := [
    { what := "a PTP retransmission F1-U tunnel is asked for, to send user data of a multicast MBS session again", ie := ["MBS PTP Retransmission Tunnel Required"] }]

/-! ## 9.3.2.11 Multicast F1-U Context Reference F1 -/

/-- The table of 9.3.2.11. The element is this row: the message writes it once, under its own name for it. -/
def multicastF1UContextReferenceF1IeTable : List Row := [
  must_ "Multicast F1-U Bearer Context Reference" (.octets (some (4, 4)))]

/-- The IEs of the messages that are this element. -/
def multicastF1UContextReferenceF1IePlaces : ElementPlaces := { ends := [["Multicast F1-U Context Reference F1"]], shape := .single "Multicast F1-U Bearer Context Reference" }

/-- What the sender says by the element of 9.3.2.11. -/
def multicastF1UContextReferenceF1IeMeanings : List MessageMeaning := [
    { ie := ["Multicast F1-U Bearer Context Reference"], written := .any, fact := "it refers to a Multicast F1-U Context that goes with an MBS session context in a gNB-DU" },
    { ie := ["Multicast F1-U Bearer Context Reference"], written := .any, fact := "it denotes this Multicast F1-U Context, and no other, within an MBS-associated logical F1 connection" }]

/-- An example of this element, with what the sender of the message knows. -/
def multicastF1UContextReferenceF1IeExample : ElementSent "Multicast F1-U Context Reference F1" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "Multicast F1-U Bearer Context Reference" [1, 1, 1, 1]]
  facts := [
    { what := "it refers to a Multicast F1-U Context that goes with an MBS session context in a gNB-DU", ie := ["Multicast F1-U Bearer Context Reference"] },
    { what := "it denotes this Multicast F1-U Context, and no other, within an MBS-associated logical F1 connection", ie := ["Multicast F1-U Bearer Context Reference"] }]

/-! ## 9.3.2.12 MRB Progress Information -/

/-- The table of 9.3.2.12. -/
def mrbProgressInformationIeTable : List Row := [
  .choice "MRB Progress Information" .mandatory none [
    .group "12bits" .alternative none [
      must_ "PDCP SN Length 12" (.integer [(0, 4095)])],
    .group "18bits" .alternative none [
      must_ "PDCP SN Length 18" (.integer [(0, 262143)])]]]

/-- The IEs of the messages that are this element. -/
def mrbProgressInformationIePlaces : ElementPlaces := { ends := [["MBS PTP Forwarding Tunnel Required Information"], ["MRB Progress Information"]] }

/-- What the sender says by the element of 9.3.2.12. -/
def mrbProgressInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the progress of the MRB" }]

/-- An example of this element, with what the sender of the message knows. -/
def mrbProgressInformationIeExample : ElementSent "MRB Progress Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "12bits" [num "PDCP SN Length 12" 1]]
  facts := [
    { what := "this is the progress of the MRB" }]

/-! ## 9.3.2.13 Multicast F1-U Context Reference CU -/

/-- The table of 9.3.2.13. The element is this row: the message writes it once, under its own name for it. -/
def multicastF1UContextReferenceCuIeTable : List Row := [
  must_ "Multicast F1-U Bearer Context Reference CU" (.octets (some (4, 4)))]

/-- The IEs of the messages that are this element. -/
def multicastF1UContextReferenceCuIePlaces : ElementPlaces := { ends := [["Multicast F1-U Context Reference CU"]], shape := .single "Multicast F1-U Bearer Context Reference CU" }

/-- What the sender says by the element of 9.3.2.13. -/
def multicastF1UContextReferenceCuIeMeanings : List MessageMeaning := [
    { ie := ["Multicast F1-U Bearer Context Reference CU"], written := .any, fact := "it refers to a Multicast F1-U Context that goes with the MBS session resources allocated in the gNB-CU" },
    { ie := ["Multicast F1-U Bearer Context Reference CU"], written := .any, fact := "it denotes this Multicast F1-U Context, and no other, among those of the multicast MBS session resources allocated in the gNB-CU" }]

/-- An example of this element, with what the sender of the message knows. -/
def multicastF1UContextReferenceCuIeExample : ElementSent "Multicast F1-U Context Reference CU" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "Multicast F1-U Bearer Context Reference CU" [1, 1, 1, 1]]
  facts := [
    { what := "it refers to a Multicast F1-U Context that goes with the MBS session resources allocated in the gNB-CU", ie := ["Multicast F1-U Bearer Context Reference CU"] },
    { what := "it denotes this Multicast F1-U Context, and no other, among those of the multicast MBS session resources allocated in the gNB-CU", ie := ["Multicast F1-U Bearer Context Reference CU"] }]

end FiveG.F1ap
