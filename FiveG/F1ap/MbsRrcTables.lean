import FiveG.F1ap.Elements

/-! F1AP, RRC information of MBS multicast: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.310 Multicast CU to DU RRC Information -/

/-- The table of 9.3.1.310. -/
def multicastCuToDuRrcInformationIeTable : List Row := [
  .list "MBS Multicast Cell List" .optional none "MBS Multicast Cell Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "Multicast RRC_INACTIVE Reception Mode" (.elsewhere "38.473 9.3.1.318"),
    may_ "MBS Multicast Configuration Request" (.words ["query"])],
  .list "MBS Multicast MRB List" .optional none "MBS Multicast MRB Item" none 1 32 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "MRB PDCP Config Broadcast" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def multicastCuToDuRrcInformationIePlaces : ElementPlaces := { ends := [["Multicast CU to DU RRC Information"]] }

/-- What these IEs of 9.3.1.310 have in them. -/
def multicastCuToDuRrcInformationIeContents : List Content := [
    { ie := ["MBS Multicast MRB List", "MRB PDCP Config Broadcast"], held := (.holds ["MRB-PDCP-ConfigBroadcast"]) }]

/-- What the sender says by the element of 9.3.1.310. -/
def multicastCuToDuRrcInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the RRC information for multicast from the gNB-CU to the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def multicastCuToDuRrcInformationIeExample : ElementSent "Multicast CU to DU RRC Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "MBS Multicast MRB List" [[num "MRB ID" 1, group "MRB PDCP Config Broadcast" [group "MRB-PDCP-ConfigBroadcast" []]]]]
  facts := [
    { what := "this is the RRC information for multicast from the gNB-CU to the gNB-DU" }]

/-! ## 9.3.1.311 Multicast DU to CU RRC Information -/

/-- The table of 9.3.1.311. -/
def multicastDuToCuRrcInformationIeTable : List Row := [
  .list "MBS Multicast Cell List" .optional none "MBS Multicast Cell Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "MBS Multicast Configuration Response Information" (.elsewhere "38.473 9.3.1.312"),
    may_ "MBS Multicast Configuration Notification" (.elsewhere "38.473 9.3.1.313")]]

/-- The IEs of the messages that are this element. -/
def multicastDuToCuRrcInformationIePlaces : ElementPlaces := { ends := [["Multicast DU to CU RRC Information"]] }

/-- What the sender says by the element of 9.3.1.311. -/
def multicastDuToCuRrcInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the RRC information for multicast from the gNB-DU to the gNB-CU" }]

/-- An example of this element, with what the sender of the message knows. -/
def multicastDuToCuRrcInformationIeExample : ElementSent "Multicast DU to CU RRC Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "MBS Multicast Cell List" [[num "NR CGI" 7]]]
  facts := [
    { what := "this is the RRC information for multicast from the gNB-DU to the gNB-CU" }]

/-! ## 9.3.1.312 MBS Multicast Configuration Response Information -/

/-- The table of 9.3.1.312. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/27 in problems.json. -/
def mbsMulticastConfigurationResponseInformationIeTable : List Row := [
  .choice "MBS Multicast Configuration Response Information" .mandatory none [
    .group "MBS Multicast Configuration available" .alternative none [
      must_ "MBS Multicast Configuration" (.octets none)],
    or_ "MBS Multicast Configuration not available" (.words ["not available"])]]

/-- The IEs of the messages that are this element. -/
def mbsMulticastConfigurationResponseInformationIePlaces : ElementPlaces := { ends := [["MBS Multicast Configuration Response Information"]] }

/-- What these IEs of 9.3.1.312 have in them. -/
def mbsMulticastConfigurationResponseInformationIeContents : List Content := [
    { ie := ["MBS Multicast Configuration available", "MBS Multicast Configuration"], held := (.holds ["MBSMulticastConfiguration"]) }]

/-- What the sender says by the element of 9.3.1.312. -/
def mbsMulticastConfigurationResponseInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the answer of the gNB-DU to the request for a multicast configuration for reception in RRC_INACTIVE" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsMulticastConfigurationResponseInformationIeExample : ElementSent "MBS Multicast Configuration Response Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "MBS Multicast Configuration available" [group "MBS Multicast Configuration" [group "MBSMulticastConfiguration" []]]]
  facts := [
    { what := "this is the answer of the gNB-DU to the request for a multicast configuration for reception in RRC_INACTIVE" }]

/-! ## 9.3.1.313 MBS Multicast Configuration Notification -/

/-- The table of 9.3.1.313. -/
def mbsMulticastConfigurationNotificationIeTable : List Row := [
  .choice "MBS Multicast Configuration Notification Information" .optional none [
    or_ "MBS Multicast Configuration changed" (.octets none),
    or_ "MBS Multicast Configuration removed" .parts]]

/-- The IEs of the messages that are this element. -/
def mbsMulticastConfigurationNotificationIePlaces : ElementPlaces := { ends := [["MBS Multicast Configuration Notification"]] }

/-- What these IEs of 9.3.1.313 have in them. -/
def mbsMulticastConfigurationNotificationIeContents : List Content := [
    { ie := ["MBS Multicast Configuration changed"], held := (.holds ["MBSMulticastConfiguration"]) }]

/-- What the sender says by the element of 9.3.1.313. -/
def mbsMulticastConfigurationNotificationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU tells what became of the MBS multicast configuration" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsMulticastConfigurationNotificationIeExample : ElementSent "MBS Multicast Configuration Notification" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "MBS Multicast Configuration changed" [group "MBSMulticastConfiguration" []]]
  facts := [
    { what := "the gNB-DU tells what became of the MBS multicast configuration" }]

/-! ## 9.3.1.314 Multicast CU to DU Common RRC Information -/

/-- The table of 9.3.1.314. -/
def multicastCuToDuCommonRrcInformationIeTable : List Row := [
  .list "Multicast Common CU2DU Cell List" .optional none "Multicast COMMON CU2DU Cell Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    .group "Multicast Common CU2DU Cell Information" .mandatory none [
      .choice "MBS Multicast Neighbour Cell List Item" .optional none [
        or_ "MBS Multicast Neighbour Cell List Information provided" (.elsewhere "38.473 9.3.1.315"),
        or_ "No MBS Multicast Neighbour Cell List provided" .parts],
      .choice "ThresholdMBS-List Item" .optional none [
        or_ "ThresholdMBS-List Information provided" (.elsewhere "38.473 9.3.1.316"),
        or_ "No ThresholdMBS-List provided" .parts]]]]

/-- The IEs of the messages that are this element. -/
def multicastCuToDuCommonRrcInformationIePlaces : ElementPlaces := { ends := [["Multicast CU to DU Common RRC Information"]] }

/-- What the sender says by the element of 9.3.1.314. -/
def multicastCuToDuCommonRrcInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the common RRC information for multicast from the gNB-CU to the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def multicastCuToDuCommonRrcInformationIeExample : ElementSent "Multicast CU to DU Common RRC Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Multicast Common CU2DU Cell List" [[num "NR CGI" 7, group "Multicast Common CU2DU Cell Information" []]]]
  facts := [
    { what := "this is the common RRC information for multicast from the gNB-CU to the gNB-DU" }]

/-! ## 9.3.1.315 Update MBS Multicast Neighbour Cell List Information -/

/-- The table of 9.3.1.315. -/
def updateMbsMulticastNeighbourCellListInformationIeTable : List Row := [
  may_ "MBS-NeighbourCellList" (.octets none),
  .list "MTCH-NeighbourCell Session List" .optional none "MTCH-NeighbourCell Session Item" none 1 1024 [
    must_ "MBS Session ID" (.elsewhere "38.473 9.3.1.218"),
    .choice "MTCH-NeighbourCell Information" .mandatory none [
      or_ "MTCH-NeighbourCell provided" (.octets none),
      or_ "MTCH-NeighbourCell not provided" .parts]]]

/-- The IEs of the messages that are this element. -/
def updateMbsMulticastNeighbourCellListInformationIePlaces : ElementPlaces := { ends := [["MBS Multicast Neighbour Cell List Information provided"]] }

/-- What these IEs of 9.3.1.315 have in them. -/
def updateMbsMulticastNeighbourCellListInformationIeContents : List Content := [
    { ie := ["MTCH-NeighbourCell Session List", "MTCH-NeighbourCell provided"], held := (.holds ["mtch-NeighbourCell-r18"]) },
    { ie := ["MBS-NeighbourCellList"], held := (.holds ["mbs-NeighbourCellList-r18"]) }]

/-- What the sender says by the element of 9.3.1.315. -/
def updateMbsMulticastNeighbourCellListInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the MBS multicast neighbour cells, for the multicast MCCH" },
    { ie := ["MTCH-NeighbourCell Session List", "MTCH-NeighbourCell not provided"], written := .any, fact := "the thresholdIndex of TS 38.331 is not given for the multicast MBS session of this item" }]

/-- An example of this element, with what the sender of the message knows. -/
def updateMbsMulticastNeighbourCellListInformationIeExample : ElementSent "Update MBS Multicast Neighbour Cell List Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "MBS-NeighbourCellList" [group "mbs-NeighbourCellList-r18" []], list "MTCH-NeighbourCell Session List" [[num "MBS Session ID" 7, group "MTCH-NeighbourCell provided" [group "mtch-NeighbourCell-r18" []]]]]
  facts := [
    { what := "it is about the MBS multicast neighbour cells, for the multicast MCCH" }]

/-! ## 9.3.1.316 Update ThresholdMBS-List Information -/

/-- The table of 9.3.1.316. -/
def updateThresholdmbsListInformationIeTable : List Row := [
  may_ "ThresholdMBS List" (.octets none),
  .list "ThresholdIndex Session List" .optional none "ThresholdIndex Session Item" none 1 1024 [
    must_ "MBS Session ID" (.elsewhere "38.473 9.3.1.218"),
    .choice "ThresholdIndex Information" .mandatory none [
      or_ "ThresholdIndex" (.integer [(0, 7)]),
      or_ "ThresholdIndex not provided" .parts]]]

/-- The IEs of the messages that are this element. -/
def updateThresholdmbsListInformationIePlaces : ElementPlaces := { ends := [["ThresholdMBS-List Information provided"]] }

/-- What these IEs of 9.3.1.316 have in them. -/
def updateThresholdmbsListInformationIeContents : List Content := [
    { ie := ["ThresholdMBS List"], held := (.holds ["thresholdMBS-List"]) }]

/-- What the sender says by the element of 9.3.1.316. -/
def updateThresholdmbsListInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the lists that go with the MBS threshold, for the multicast MCCH" },
    { ie := ["ThresholdIndex Session List", "ThresholdIndex"], written := .any, fact := "it has the value of thresholdIndex of TS 38.331" },
    { ie := ["ThresholdIndex Session List", "ThresholdIndex not provided"], written := .any, fact := "the thresholdIndex of TS 38.331 is not given for the multicast MBS session of this item" }]

/-- An example of this element, with what the sender of the message knows. -/
def updateThresholdmbsListInformationIeExample : ElementSent "Update ThresholdMBS-List Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "ThresholdMBS List" [group "thresholdMBS-List" []], list "ThresholdIndex Session List" [[num "MBS Session ID" 7, num "ThresholdIndex" 1]]]
  facts := [
    { what := "it is about the lists that go with the MBS threshold, for the multicast MCCH" },
    { what := "it has the value of thresholdIndex of TS 38.331", ie := ["ThresholdIndex Session List", "ThresholdIndex"], place := [1] }]

/-! ## 9.3.1.317 MBS Multicast Session Reception State -/

/-- The table of 9.3.1.317. The element is this row: the message writes it once, under its own name for it. -/
def mbsMulticastSessionReceptionStateIeTable : List Row := [
  must_ "MBS Multicast Session Reception State" (.words ["start monitoring G-RNTI", "stop monitoring G-RNTI"])]

/-- The IEs of the messages that are this element. -/
def mbsMulticastSessionReceptionStateIePlaces : ElementPlaces := { ends := [["MBS Multicast Session Reception State"]], shape := .single "MBS Multicast Session Reception State" }

/-- What the sender says by the element of 9.3.1.317. -/
def mbsMulticastSessionReceptionStateIeMeanings : List MessageMeaning := [
    { ie := ["MBS Multicast Session Reception State"], written := .any, fact := "this is the state of the reception of an MBS multicast session" }]

/-- An example of this element, with what the sender of the message knows. -/
def mbsMulticastSessionReceptionStateIeExample : ElementSent "MBS Multicast Session Reception State" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "MBS Multicast Session Reception State" "start monitoring G-RNTI"]
  facts := [
    { what := "this is the state of the reception of an MBS multicast session", ie := ["MBS Multicast Session Reception State"] }]

/-! ## 9.3.1.318 Multicast RRC_INACTIVE Reception Mode -/

/-- The table of 9.3.1.318. The element is this row: the message writes it once, under its own name for it. -/
def multicastRrcInactiveReceptionModeIeTable : List Row := [
  must_ "Multicast RRC_INACTIVE Reception Mode" (.words ["activated", "deactivated"])]

/-- The IEs of the messages that are this element. -/
def multicastRrcInactiveReceptionModeIePlaces : ElementPlaces := { ends := [["Multicast RRC_INACTIVE Reception Mode"]], shape := .single "Multicast RRC_INACTIVE Reception Mode" }

/-- What the sender says by the element of 9.3.1.318. -/
def multicastRrcInactiveReceptionModeIeMeanings : List MessageMeaning := [
    { ie := ["Multicast RRC_INACTIVE Reception Mode"], written := .any, fact := "it is about the multicast RRC_INACTIVE reception mode for a multicast MBS session in a cell" },
    { ie := ["Multicast RRC_INACTIVE Reception Mode"], written := (.word "activated"), fact := "the multicast RRC_INACTIVE reception mode is activated" },
    { ie := ["Multicast RRC_INACTIVE Reception Mode"], written := (.word "deactivated"), fact := "the multicast RRC_INACTIVE reception mode is deactivated" }]

/-- An example of this element, with what the sender of the message knows. -/
def multicastRrcInactiveReceptionModeIeExample : ElementSent "Multicast RRC_INACTIVE Reception Mode" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Multicast RRC_INACTIVE Reception Mode" "activated"]
  facts := [
    { what := "it is about the multicast RRC_INACTIVE reception mode for a multicast MBS session in a cell", ie := ["Multicast RRC_INACTIVE Reception Mode"] },
    { what := "the multicast RRC_INACTIVE reception mode is activated", ie := ["Multicast RRC_INACTIVE Reception Mode"] }]

end FiveG.F1ap
