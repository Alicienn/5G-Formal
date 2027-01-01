import FiveG.F1ap.Elements

/-! F1AP, LTM and what it measures: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.291 LTM Cells To Be Released List -/

/-- The table of 9.3.1.291. The element is this row: the message writes it once, under its own name for it. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/28 in problems.json. -/
def ltmCellsToBeReleasedListIeTable : List Row := [
  .list "LTM Cells To Be Released Item IEs" .mandatory none "LTM Cells To Be Released Item IEs" none 1 8 [
    must_ "LTM Cell ID" (.elsewhere "38.473 9.3.1.12")]]

/-- The IEs of the messages that are this element. -/
def ltmCellsToBeReleasedListIePlaces : ElementPlaces := { ends := [["LTM Cells To Be Released List"]], shape := .listed "LTM Cells To Be Released Item IEs" }

/-- What the sender says by the element of 9.3.1.291. -/
def ltmCellsToBeReleasedListIeMeanings : List MessageMeaning := [
    { ie := ["LTM Cells To Be Released Item IEs"], written := .any, fact := "these LTM cells are to be released" }]

/-- An example of this element, with what the sender of the message knows. -/
def ltmCellsToBeReleasedListIeExample : ElementSent "LTM Cells To Be Released List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "LTM Cells To Be Released Item IEs" [[num "LTM Cell ID" 7]]]
  facts := [
    { what := "these LTM cells are to be released", ie := ["LTM Cells To Be Released Item IEs"] }]

/-! ## 9.3.1.292 Reference Configuration -/

/-- The table of 9.3.1.292. -/
def referenceConfigurationIeTable : List Row := [
  .choice "Reference Configuration" .mandatory none [
    or_ "Request for Lower Layer Configuration" (.words ["true"]),
    .group "Reference Configuration Information" .alternative none [
      must_ "LTM Reference Configuration" (.octets none)]]]

/-- The IEs of the messages that are this element. -/
def referenceConfigurationIePlaces : ElementPlaces := { ends := [["Reference Configuration"]] }

/-- What these IEs of 9.3.1.292 have in them. -/
def referenceConfigurationIeContents : List Content := [
    { ie := ["Reference Configuration Information", "LTM Reference Configuration"], held := (.holds ["CellGroupConfig"]) }]

/-- What the sender says by the element of 9.3.1.292. -/
def referenceConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is for the preparation of LTM: the lower layer reference configuration is asked for, or it is the one that was made" }]

/-- An example of this element, with what the sender of the message knows. -/
def referenceConfigurationIeExample : ElementSent "Reference Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Reference Configuration Information" [group "LTM Reference Configuration" [group "CellGroupConfig" []]]]
  facts := [
    { what := "it is for the preparation of LTM: the lower layer reference configuration is asked for, or it is the one that was made" }]

/-! ## 9.3.1.294 LTM Configuration ID Mapping List -/

/-- The table of 9.3.1.294. The element is this row: the message writes it once, under its own name for it. -/
def ltmConfigurationIdMappingListIeTable : List Row := [
  .list "Configuration ID Mapping Item IEs" .mandatory none "" none 1 8 [
    must_ "LTM Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "LTM Configuration ID" (.integer [(1, 8)])]]

/-- The IEs of the messages that are this element. -/
def ltmConfigurationIdMappingListIePlaces : ElementPlaces := { ends := [["LTM Configuration ID Mapping List"]], shape := .listed "Configuration ID Mapping Item IEs" }

/-- What the sender says by the element of 9.3.1.294. -/
def ltmConfigurationIdMappingListIeMeanings : List MessageMeaning := [
    { ie := ["Configuration ID Mapping Item IEs"], written := .any, fact := "these are the LTM cells, each with its configuration ID" },
    { ie := ["Configuration ID Mapping Item IEs", "LTM Configuration ID"], written := .any, fact := "it has the value of LTM-CandidateId of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def ltmConfigurationIdMappingListIeExample : ElementSent "LTM Configuration ID Mapping List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Configuration ID Mapping Item IEs" [[num "LTM Cell ID" 7, num "LTM Configuration ID" 1]]]
  facts := [
    { what := "these are the LTM cells, each with its configuration ID", ie := ["Configuration ID Mapping Item IEs"] },
    { what := "it has the value of LTM-CandidateId of TS 38.331", ie := ["Configuration ID Mapping Item IEs", "LTM Configuration ID"], place := [1] }]

/-! ## 9.3.1.328 Early UL Sync Configuration -/

/-- The table of 9.3.1.328. -/
def earlyUlSyncConfigurationIeTable : List Row := [
  must_ "RACH Configuration" (.octets none),
  .list "LTM gNB-DUs List" .optional none "LTM gNB-DUs Item IEs" none 1 8 [
    must_ "LTM gNB-DU ID" (.elsewhere "38.473 9.3.1.9"),
    may_ "Preamble Index List" (.elsewhere "38.473 9.3.1.329"),
    may_ "LTM gNB ID" (.elsewhere "38.473 9.3.1.305") (some .reject)]]

/-- The IEs of the messages that are this element. -/
def earlyUlSyncConfigurationIePlaces : ElementPlaces := { ends := [["Early UL Sync Configuration"], ["Early UL Sync Configuration for SUL"]] }

/-- What these IEs of 9.3.1.328 have in them. -/
def earlyUlSyncConfigurationIeContents : List Content := [
    { ie := ["RACH Configuration"], held := (.holds ["EarlyUL-SyncConfig"]) }]

/-- What the sender says by the element of 9.3.1.328. -/
def earlyUlSyncConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the configurations of the early UL synchronisation for the UE" },
    { ie := ["LTM gNB-DUs List"], written := .any, fact := "it has the IDs of the source gNB-DU and of the candidate gNB-DUs" }]

/-- An example of this element, with what the sender of the message knows. -/
def earlyUlSyncConfigurationIeExample : ElementSent "Early UL Sync Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "RACH Configuration" [group "EarlyUL-SyncConfig" []], list "LTM gNB-DUs List" [[num "LTM gNB-DU ID" 1]]]
  criticality := [("LTM gNB-DUs List > LTM gNB ID", .reject)]
  facts := [
    { what := "these are the configurations of the early UL synchronisation for the UE" },
    { what := "it has the IDs of the source gNB-DU and of the candidate gNB-DUs", ie := ["LTM gNB-DUs List"] }]

/-! ## 9.3.1.329 Preamble Index List -/

/-- The table of 9.3.1.329. The element is this row: the message writes it once, under its own name for it. -/
def preambleIndexListIeTable : List Row := [
  .list "Preamble Index Item IEs" .mandatory none "" none 1 64 [
    must_ "Preamble Index" (.integer [(0, 63)])]]

/-- The IEs of the messages that are this element. -/
def preambleIndexListIePlaces : ElementPlaces := { ends := [["Preamble Index List"]], shape := .listed "Preamble Index Item IEs" }

/-- What the sender says by the element of 9.3.1.329. -/
def preambleIndexListIeMeanings : List MessageMeaning := [
    { ie := ["Preamble Index Item IEs"], written := .any, fact := "these preamble indexes are to be used for the UE" }]

/-- An example of this element, with what the sender of the message knows. -/
def preambleIndexListIeExample : ElementSent "Preamble Index List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Preamble Index Item IEs" [[num "Preamble Index" 1]]]
  facts := [
    { what := "these preamble indexes are to be used for the UE", ie := ["Preamble Index Item IEs"] }]

/-! ## 9.3.1.330 CSI Resource Configuration -/

/-- The table of 9.3.1.330. -/
def csiResourceConfigurationIeTable : List Row := [
  may_ "CSI Resource Configuration To AddMod List" (.octets none),
  may_ "CSI Resource Configuration To Release List" (.octets none)]

/-- The IEs of the messages that are this element. -/
def csiResourceConfigurationIePlaces : ElementPlaces := { ends := [["CSI Resource Configuration"]] }

/-- What these IEs of 9.3.1.330 have in them. -/
def csiResourceConfigurationIeContents : List Content := [
    { ie := ["CSI Resource Configuration To AddMod List"], held := (.holds ["ltm-CSI-ResourceConfigToAddModList"]) },
    { ie := ["CSI Resource Configuration To Release List"], held := (.holds ["ltm-CSI-ResourceConfigToReleaseList"]) }]

/-- What the sender says by the element of 9.3.1.330. -/
def csiResourceConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the CSI resource configuration for LTM" }]

/-- An example of this element, with what the sender of the message knows. -/
def csiResourceConfigurationIeExample : ElementSent "CSI Resource Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "CSI Resource Configuration To AddMod List" [group "ltm-CSI-ResourceConfigToAddModList" []], group "CSI Resource Configuration To Release List" [group "ltm-CSI-ResourceConfigToReleaseList" []]]
  facts := [
    { what := "this is the CSI resource configuration for LTM" }]

/-! ## 9.3.1.346 LTM Reset Information -/

/-- The table of 9.3.1.346. -/
def ltmResetInformationIeTable : List Row := [
  may_ "Serving Cell L2 Reset Configuration" (.octets none),
  .list "LTM L2 Reset Configuration List" .optional none "LTM L2 Reset Configuration Item" none 1 8 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "LTM L2 Reset Configuration" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def ltmResetInformationIePlaces : ElementPlaces := { ends := [["LTM Reset Information"]] }

/-- What these IEs of 9.3.1.346 have in them. -/
def ltmResetInformationIeContents : List Content := [
    { ie := ["Serving Cell L2 Reset Configuration"], held := (.holds ["ltm-ServingCellNoResetID"]) },
    { ie := ["LTM L2 Reset Configuration List", "LTM L2 Reset Configuration"], held := (.holds ["ltm-NoResetID"]) }]

/-- What the sender says by the element of 9.3.1.346. -/
def ltmResetInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the configuration of the L2 reset for the serving cell and the LTM candidate cells" },
    { ie := ["Serving Cell L2 Reset Configuration"], written := .any, fact := "it is for the present serving cell" },
    { ie := ["LTM L2 Reset Configuration List", "LTM L2 Reset Configuration"], written := .any, fact := "it is for the LTM candidate cell with the Cell ID of this item" }]

/-- An example of this element, with what the sender of the message knows. -/
def ltmResetInformationIeExample : ElementSent "LTM Reset Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Serving Cell L2 Reset Configuration" [group "ltm-ServingCellNoResetID" []], list "LTM L2 Reset Configuration List" [[num "Cell ID" 7, group "LTM L2 Reset Configuration" [group "ltm-NoResetID" []]]]]
  facts := [
    { what := "this is the configuration of the L2 reset for the serving cell and the LTM candidate cells" },
    { what := "it is for the present serving cell", ie := ["Serving Cell L2 Reset Configuration"] },
    { what := "it is for the LTM candidate cell with the Cell ID of this item", ie := ["LTM L2 Reset Configuration List", "LTM L2 Reset Configuration"], place := [1] }]

/-! ## 9.3.1.348 Candidate Cell with Beam Information -/

/-- The table of 9.3.1.348. -/
def candidateCellWithBeamInformationIeTable : List Row := [
  must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
  must_ "SSB Index" (.integer [(0, 63)])]

/-- The IEs of the messages that are this element. -/
def candidateCellWithBeamInformationIePlaces : ElementPlaces := { ends := [["Candidate Cell with Beam Information"]] }

/-- What the sender says by the element of 9.3.1.348. -/
def candidateCellWithBeamInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is a candidate cell with the SSB index that goes with it" }]

/-- An example of this element, with what the sender of the message knows. -/
def candidateCellWithBeamInformationIeExample : ElementSent "Candidate Cell with Beam Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Candidate Cell ID" 7, num "SSB Index" 1]
  facts := [
    { what := "it is a candidate cell with the SSB index that goes with it" }]

/-! ## 9.3.1.349 Candidate Cell with Beam Information List -/

/-- The table of 9.3.1.349. The element is this row: the message writes it once, under its own name for it. -/
def candidateCellWithBeamInformationListIeTable : List Row := [
  .list "Candidate Cell with Beam Information Item" .mandatory none "" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
    .list "SSB Index List" .mandatory none "SSB Index Item" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)])]]]

/-- The IEs of the messages that are this element. -/
def candidateCellWithBeamInformationListIePlaces : ElementPlaces := { ends := [["Candidate Cell with Beam Information List"]], shape := .listed "Candidate Cell with Beam Information Item" }

/-- What the sender says by the element of 9.3.1.349. -/
def candidateCellWithBeamInformationListIeMeanings : List MessageMeaning := [
    { ie := ["Candidate Cell with Beam Information Item"], written := .any, fact := "these are candidate cells with the SSB indexes that go with them" }]

/-- An example of this element, with what the sender of the message knows. -/
def candidateCellWithBeamInformationListIeExample : ElementSent "Candidate Cell with Beam Information List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Candidate Cell with Beam Information Item" [[num "Candidate Cell ID" 7, list "SSB Index List" [[num "SSB Index" 1]]]]]
  facts := [
    { what := "these are candidate cells with the SSB indexes that go with them", ie := ["Candidate Cell with Beam Information Item"] }]

/-! ## 9.3.1.350 Measurement Quantities -/

/-- The table of 9.3.1.350. -/
def measurementQuantitiesIeTable : List Row := [
  must_ "RSRP" (.integer [(0, 127)]),
  must_ "RSRQ" (.integer [(0, 127)]),
  may_ "SINR" (.integer [(0, 127)])]

/-- The IEs of the messages that are this element. -/
def measurementQuantitiesIePlaces : ElementPlaces := { ends := [["Selected Measurement Quantities"]] }

/-- What the sender says by the element of 9.3.1.350. -/
def measurementQuantitiesIeMeanings : List MessageMeaning := [
    { ie := ["RSRP"], written := .any, fact := "it has the value of RSRP-Range of TS 38.331" },
    { ie := ["RSRQ"], written := .any, fact := "it has the value of RSRQ-Range of TS 38.331" },
    { ie := ["SINR"], written := .any, fact := "it has the value of SINR-Range of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def measurementQuantitiesIeExample : ElementSent "Measurement Quantities" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "RSRP" 1, num "RSRQ" 1, num "SINR" 1]
  facts := [
    { what := "it has the value of RSRP-Range of TS 38.331", ie := ["RSRP"] },
    { what := "it has the value of RSRQ-Range of TS 38.331", ie := ["RSRQ"] },
    { what := "it has the value of SINR-Range of TS 38.331", ie := ["SINR"] }]

/-! ## 9.3.1.356 NZP CSI-RS Resources Configuration -/

/-- The table of 9.3.1.356. -/
def nzpCsiRsResourcesConfigurationIeTable : List Row := [
  must_ "NZP-CSI-RS-ResourceSet" (.octets none),
  .list "NZP-CSI-RS-Resource List" .mandatory none "NZP-CSI-RS-Resource Item" none 1 64 [
    must_ "NZP-CSI-RS-Resource" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def nzpCsiRsResourcesConfigurationIePlaces : ElementPlaces := { ends := [["NZP CSI-RS Resources Configuration"]] }

/-- What these IEs of 9.3.1.356 have in them. -/
def nzpCsiRsResourcesConfigurationIeContents : List Content := [
    { ie := ["NZP-CSI-RS-ResourceSet"], held := (.holds ["NZP-CSI-RS-ResourceSet"]) },
    { ie := ["NZP-CSI-RS-Resource List", "NZP-CSI-RS-Resource"], held := (.holds ["NZP-CSI-RS-Resource"]) }]

/-- What the sender says by the element of 9.3.1.356. -/
def nzpCsiRsResourcesConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the configuration of the NZP CSI-RS resources of an NR cell" }]

/-- An example of this element, with what the sender of the message knows. -/
def nzpCsiRsResourcesConfigurationIeExample : ElementSent "NZP CSI-RS Resources Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "NZP-CSI-RS-ResourceSet" [group "NZP-CSI-RS-ResourceSet" []], list "NZP-CSI-RS-Resource List" [[group "NZP-CSI-RS-Resource" [group "NZP-CSI-RS-Resource" []]]]]
  facts := [
    { what := "this is the configuration of the NZP CSI-RS resources of an NR cell" }]

/-! ## 9.3.1.357 SRS Resource Configuration -/

/-- The table of 9.3.1.357. The element is this row: the message writes it once, under its own name for it. -/
def srsResourceConfigurationIeTable : List Row := [
  .list "SRS Resource Configuration List" .mandatory none "SRS Resource Configuration Item" none 1 64 [
    must_ "SRS Resource" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def srsResourceConfigurationIePlaces : ElementPlaces := { ends := [["SRS Resource Configuration"]], shape := .listed "SRS Resource Configuration List" }

/-- What these IEs of 9.3.1.357 have in them. -/
def srsResourceConfigurationIeContents : List Content := [
    { ie := ["SRS Resource Configuration List", "SRS Resource"], held := (.holds ["SRS-Resource"]) }]

/-- What the sender says by the element of 9.3.1.357. -/
def srsResourceConfigurationIeMeanings : List MessageMeaning := [
    { ie := ["SRS Resource Configuration List"], written := .any, fact := "these are SRS resources of UEs in the present cell" }]

/-- An example of this element, with what the sender of the message knows. -/
def srsResourceConfigurationIeExample : ElementSent "SRS Resource Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "SRS Resource Configuration List" [[group "SRS Resource" [group "SRS-Resource" []]]]]
  facts := [
    { what := "these are SRS resources of UEs in the present cell", ie := ["SRS Resource Configuration List"] }]

/-! ## 9.3.1.358 Last visited LTM Cells -/

/-- The table of 9.3.1.358. -/
def lastVisitedLtmCellsIeTable : List Row := [
  .list "Last Visited LTM Cell List" .mandatory none "Last Visited LTM Cell Item" none 1 16 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "Time UE Stayed in Cell" (.integer [(0, 40950)])],
  may_ "Mobility Issue" (.words ["ping-pong"])]

/-- The IEs of the messages that are this element. -/
def lastVisitedLtmCellsIePlaces : ElementPlaces := { ends := [["Last Visited LTM Cells"]] }

/-- What the sender says by the element of 9.3.1.358. -/
def lastVisitedLtmCellsIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the last LTM cell switches in a row: each time a cell that served the UE began an LTM cell switch" },
    { ie := ["Last Visited LTM Cell List"], written := .any, fact := "the newest entry is the first of the list" },
    { ie := ["Last Visited LTM Cell List", "Time UE Stayed in Cell"], written := .any, fact := "the UE stayed in the cell for this many tenths of a second" },
    { ie := ["Last Visited LTM Cell List", "Time UE Stayed in Cell"], written := (.number 40950), fact := "the UE stayed in the cell for 4095 s or longer" }]

/-- An example of this element, with what the sender of the message knows. -/
def lastVisitedLtmCellsIeExample : ElementSent "Last visited LTM Cells" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Last Visited LTM Cell List" [[num "Cell ID" 7, num "Time UE Stayed in Cell" 1]]]
  facts := [
    { what := "these are the last LTM cell switches in a row: each time a cell that served the UE began an LTM cell switch" },
    { what := "the newest entry is the first of the list", ie := ["Last Visited LTM Cell List"] },
    { what := "the UE stayed in the cell for this many tenths of a second", ie := ["Last Visited LTM Cell List", "Time UE Stayed in Cell"], place := [1] }]

/-! ## 9.3.1.359 LTM Security Information -/

/-- The table of 9.3.1.359. -/
def ltmSecurityInformationIeTable : List Row := [
  must_ "Next Hop Chaining Count" (.integer [(0, 7)]),
  may_ "Serving Cell No Security Change ID" (.octets none),
  .list "Security Change Candidate Cell Information List" .optional none "Security Change Candidate Cell Information Item" none 1 8 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "No Security Change ID" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def ltmSecurityInformationIePlaces : ElementPlaces := { ends := [["LTM Security Information"]] }

/-- What these IEs of 9.3.1.359 have in them. -/
def ltmSecurityInformationIeContents : List Content := [
    { ie := ["Serving Cell No Security Change ID"], held := (.holds ["ltm-ServingCellNoSecurityChangeID"]) },
    { ie := ["Security Change Candidate Cell Information List", "No Security Change ID"], held := (.holds ["ltm-NoSecurityChangeID"]) }]

/-- What the sender says by the element of 9.3.1.359. -/
def ltmSecurityInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it helps the UE to make the keys of the AS security during an LTM cell switch to one of the candidate cells" },
    { ie := ["Next Hop Chaining Count"], written := .any, fact := "it is the NCC of TS 33.501" },
    { ie := ["Serving Cell No Security Change ID"], written := .any, fact := "it is for the present serving cell" },
    { ie := ["Security Change Candidate Cell Information List", "No Security Change ID"], written := .any, fact := "it is for the LTM candidate cell with the Cell ID of this item" }]

/-- An example of this element, with what the sender of the message knows. -/
def ltmSecurityInformationIeExample : ElementSent "LTM Security Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Next Hop Chaining Count" 1, group "Serving Cell No Security Change ID" [group "ltm-ServingCellNoSecurityChangeID" []], list "Security Change Candidate Cell Information List" [[num "Cell ID" 7, group "No Security Change ID" [group "ltm-NoSecurityChangeID" []]]]]
  facts := [
    { what := "it helps the UE to make the keys of the AS security during an LTM cell switch to one of the candidate cells" },
    { what := "it is the NCC of TS 33.501", ie := ["Next Hop Chaining Count"] },
    { what := "it is for the present serving cell", ie := ["Serving Cell No Security Change ID"] }]

/-! ## 9.3.1.360 CSI-RS Resource Configuration -/

/-- The table of 9.3.1.360. -/
def csiRsResourceConfigurationIeTable : List Row := [
  may_ "Periodic CSI-RS Resource Configuration" (.elsewhere "38.473 9.3.1.373"),
  may_ "Semi Persistent CSI-RS Resource Configuration" (.elsewhere "38.473 9.3.1.373"),
  may_ "CSI-RS Resource Configuration To Release List" (.octets none),
  may_ "Periodic CSI-RS Resource Set Configuration" (.elsewhere "38.473 9.3.1.374"),
  may_ "Semi-Persistent CSI-RS Resource Set Configuration" (.elsewhere "38.473 9.3.1.374"),
  may_ "Periodic CSI-IM Resource Configuration" (.elsewhere "38.473 9.3.1.375"),
  may_ "Semi-Persistent CSI-IM Resource Configuration" (.elsewhere "38.473 9.3.1.375")]

/-- The IEs of the messages that are this element. -/
def csiRsResourceConfigurationIePlaces : ElementPlaces := { ends := [["CSI-RS Resource Configuration for L1 measurement"], ["CSI-RS Resource Configuration for Early CSI acquisition"]] }

/-- What the sender says by the element of 9.3.1.360. -/
def csiRsResourceConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the CSI-RS resource configuration for LTM" }]

/-- What the receiver does with the element of 9.3.1.360, or with these IEs of it. -/
def csiRsResourceConfigurationIeDuties : List ReceiverDuty := [
    { ie := ["CSI-RS Resource Configuration To Release List"], deed := "uses the IE", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def csiRsResourceConfigurationIeExample : ElementSent "CSI-RS Resource Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [raw "CSI-RS Resource Configuration To Release List" [1]]
  facts := [
    { what := "this is the CSI-RS resource configuration for LTM" }]

/-! ## 9.3.1.361 Request for L1 Execution Condition -/

/-- The table of 9.3.1.361. The element is this row: the message writes it once, under its own name for it. -/
def requestForL1ExecutionConditionIeTable : List Row := [
  .list "Request for L1 Execution Condition Candidate Cell List Item IEs" .mandatory none "" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12")]]

/-- The IEs of the messages that are this element. -/
def requestForL1ExecutionConditionIePlaces : ElementPlaces := { ends := [["Request for L1 Execution Condition"]], shape := .listed "Request for L1 Execution Condition Candidate Cell List Item IEs" }

/-- What the sender says by the element of 9.3.1.361. -/
def requestForL1ExecutionConditionIeMeanings : List MessageMeaning := [
    { ie := ["Request for L1 Execution Condition Candidate Cell List Item IEs"], written := .any, fact := "the L1 execution conditions of conditional LTM are asked for, for these LTM candidate cells" }]

/-- An example of this element, with what the sender of the message knows. -/
def requestForL1ExecutionConditionIeExample : ElementSent "Request for L1 Execution Condition" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Request for L1 Execution Condition Candidate Cell List Item IEs" [[num "Candidate Cell ID" 7]]]
  facts := [
    { what := "the L1 execution conditions of conditional LTM are asked for, for these LTM candidate cells", ie := ["Request for L1 Execution Condition Candidate Cell List Item IEs"] }]

/-! ## 9.3.1.362 L1 Execution Condition List -/

/-- The table of 9.3.1.362. The element is this row: the message writes it once, under its own name for it. -/
def l1ExecutionConditionListIeTable : List Row := [
  .list "L1 Execution Condition Item IEs" .mandatory none "" none 1 8 [
    must_ "LTM Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "Execution Condition" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def l1ExecutionConditionListIePlaces : ElementPlaces := { ends := [["L1 Execution Condition List"]], shape := .listed "L1 Execution Condition Item IEs" }

/-- What these IEs of 9.3.1.362 have in them. -/
def l1ExecutionConditionListIeContents : List Content := [
    { ie := ["L1 Execution Condition Item IEs", "Execution Condition"], held := (.holds ["LTM-CSI-ReportConfigId-r18"]) }]

/-- What the sender says by the element of 9.3.1.362. -/
def l1ExecutionConditionListIeMeanings : List MessageMeaning := [
    { ie := ["L1 Execution Condition Item IEs"], written := .any, fact := "the UE is to use these L1 execution conditions of conditional LTM" }]

/-- An example of this element, with what the sender of the message knows. -/
def l1ExecutionConditionListIeExample : ElementSent "L1 Execution Condition List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "L1 Execution Condition Item IEs" [[num "LTM Cell ID" 7, group "Execution Condition" [group "LTM-CSI-ReportConfigId-r18" []]]]]
  facts := [
    { what := "the UE is to use these L1 execution conditions of conditional LTM", ie := ["L1 Execution Condition Item IEs"] }]

/-! ## 9.3.1.363 LTM Residual TA Information List -/

/-- The table of 9.3.1.363. The element is this row: the message writes it once, under its own name for it. -/
def ltmResidualTaInformationListIeTable : List Row := [
  .list "TAT Information Item" .mandatory none "" none 1 2 [
    must_ "TA Value" (.integer [(0, 4095)]),
    must_ "TAT Remaining Time" (.integer [(0, 10240)]),
    may_ "TAG ID Pointer" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def ltmResidualTaInformationListIePlaces : ElementPlaces := { ends := [["LTM Residual TA Information List"]], shape := .listed "TAT Information Item" }

/-- What these IEs of 9.3.1.363 have in them. -/
def ltmResidualTaInformationListIeContents : List Content := [
    { ie := ["TAT Information Item", "TAG ID Pointer"], held := (.holds ["tag-Id-ptr"]) }]

/-- What the sender says by the element of 9.3.1.363. -/
def ltmResidualTaInformationListIeMeanings : List MessageMeaning := [
    { ie := ["TAT Information Item"], written := .any, fact := "it is about the residual TA for LTM" },
    { ie := ["TAT Information Item", "TA Value"], written := .any, fact := "it is the TA value of TS 38.213" },
    { ie := ["TAT Information Item", "TAT Remaining Time"], written := .any, fact := "its unit is ms" }]

/-- An example of this element, with what the sender of the message knows. -/
def ltmResidualTaInformationListIeExample : ElementSent "LTM Residual TA Information List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "TAT Information Item" [[num "TA Value" 1, num "TAT Remaining Time" 1, group "TAG ID Pointer" [group "tag-Id-ptr" []]]]]
  facts := [
    { what := "it is about the residual TA for LTM", ie := ["TAT Information Item"] },
    { what := "it is the TA value of TS 38.213", ie := ["TAT Information Item", "TA Value"], place := [1] },
    { what := "its unit is ms", ie := ["TAT Information Item", "TAT Remaining Time"], place := [1] }]

/-! ## 9.3.1.373 NZP CSI-RS Resource Configuration -/

/-- The table of 9.3.1.373. -/
def nzpCsiRsResourceConfigurationIeTable : List Row := [
  may_ "CSI-RS Resource to AddMod List" (.octets none),
  may_ "CSI-RS Resource to Release List" (.octets none)]

/-- The IEs of the messages that are this element. -/
def nzpCsiRsResourceConfigurationIePlaces : ElementPlaces := { ends := [["Periodic CSI-RS Resource Configuration"], ["Semi Persistent CSI-RS Resource Configuration"]] }

/-- What these IEs of 9.3.1.373 have in them. -/
def nzpCsiRsResourceConfigurationIeContents : List Content := [
    { ie := ["CSI-RS Resource to AddMod List"], held := (.holds ["ltm-NZP-CSI-RS-ResourceToAddModList"]) },
    { ie := ["CSI-RS Resource to Release List"], held := (.holds ["ltm-NZP-CSI-RS-ResourceToReleaseList"]) }]

/-- What the sender says by the element of 9.3.1.373.
Differs: FiveG.F1ap.csiRsResourceConfigurationIeMeanings, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def nzpCsiRsResourceConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the CSI-RS resource configuration for LTM" }]

/-- An example of this element, with what the sender of the message knows. -/
def nzpCsiRsResourceConfigurationIeExample : ElementSent "NZP CSI-RS Resource Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "CSI-RS Resource to AddMod List" [group "ltm-NZP-CSI-RS-ResourceToAddModList" []], group "CSI-RS Resource to Release List" [group "ltm-NZP-CSI-RS-ResourceToReleaseList" []]]
  facts := [
    { what := "this is the CSI-RS resource configuration for LTM" }]

/-! ## 9.3.1.374 NZP CSI-RS Resource Set Configuration -/

/-- The table of 9.3.1.374. -/
def nzpCsiRsResourceSetConfigurationIeTable : List Row := [
  may_ "CSI-RS Resource Set to AddMod List" (.octets none),
  may_ "CSI-RS Resource Set to Release List" (.octets none) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def nzpCsiRsResourceSetConfigurationIePlaces : ElementPlaces := { ends := [["Periodic CSI-RS Resource Set Configuration"], ["Semi-Persistent CSI-RS Resource Set Configuration"]] }

/-- What these IEs of 9.3.1.374 have in them. -/
def nzpCsiRsResourceSetConfigurationIeContents : List Content := [
    { ie := ["CSI-RS Resource Set to AddMod List"], held := (.holds ["ltm-NZP-CSI-RS-ResourceSetToAddModList"]) },
    { ie := ["CSI-RS Resource Set to Release List"], held := (.holds ["ltm-NZP-CSI-RS-ResourceSetToReleaseList"]) }]

/-- What the sender says by the element of 9.3.1.374. -/
def nzpCsiRsResourceSetConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the CSI-RS resource set configuration for LTM" }]

/-- An example of this element, with what the sender of the message knows. -/
def nzpCsiRsResourceSetConfigurationIeExample : ElementSent "NZP CSI-RS Resource Set Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "CSI-RS Resource Set to AddMod List" [group "ltm-NZP-CSI-RS-ResourceSetToAddModList" []], group "CSI-RS Resource Set to Release List" [group "ltm-NZP-CSI-RS-ResourceSetToReleaseList" []]]
  criticality := [("CSI-RS Resource Set to Release List", .ignore)]
  facts := [
    { what := "this is the CSI-RS resource set configuration for LTM" }]

/-! ## 9.3.1.375 CSI-IM Resource Configuration -/

/-- The table of 9.3.1.375. -/
def csiImResourceConfigurationIeTable : List Row := [
  may_ "CSI-IM Resource to AddMod List" (.octets none),
  may_ "CSI-IM ResourceSet to AddMod List" (.octets none),
  may_ "CSI-IM Resource to Release List" (.octets none) (some .ignore),
  may_ "CSI-IM ResourceSet to Release List" (.octets none) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def csiImResourceConfigurationIePlaces : ElementPlaces := { ends := [["Periodic CSI-IM Resource Configuration"], ["Semi-Persistent CSI-IM Resource Configuration"]] }

/-- What these IEs of 9.3.1.375 have in them. -/
def csiImResourceConfigurationIeContents : List Content := [
    { ie := ["CSI-IM Resource to AddMod List"], held := (.holds ["ltm-CSI-IM-ResourceToAddModList"]) },
    { ie := ["CSI-IM ResourceSet to AddMod List"], held := (.holds ["ltm-CSI-IM-ResourceSetToAddModList"]) },
    { ie := ["CSI-IM Resource to Release List"], held := (.holds ["ltm-CSI-IM-ResourceToReleaseList"]) },
    { ie := ["CSI-IM ResourceSet to Release List"], held := (.holds ["ltm-CSI-IM-ResourceSetToReleaseList"]) }]

/-- What the sender says by the element of 9.3.1.375. -/
def csiImResourceConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the CSI-IM resource configuration for LTM" }]

/-- An example of this element, with what the sender of the message knows. -/
def csiImResourceConfigurationIeExample : ElementSent "CSI-IM Resource Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "CSI-IM Resource to AddMod List" [group "ltm-CSI-IM-ResourceToAddModList" []], group "CSI-IM ResourceSet to AddMod List" [group "ltm-CSI-IM-ResourceSetToAddModList" []], group "CSI-IM Resource to Release List" [group "ltm-CSI-IM-ResourceToReleaseList" []]]
  criticality := [("CSI-IM Resource to Release List", .ignore), ("CSI-IM ResourceSet to Release List", .ignore)]
  facts := [
    { what := "this is the CSI-IM resource configuration for LTM" }]

/-! ## 9.3.1.377 Early Sync Information Release -/

/-- The table of 9.3.1.377. The element is this row: the message writes it once, under its own name for it. -/
def earlySyncInformationReleaseIeTable : List Row := [
  .list "Candidate gNB-DUs To Be Released List" .mandatory none "Candidate gNB-DUs To Be Released Item IEs" none 1 8 [
    must_ "gNB-DU ID" (.elsewhere "38.473 9.3.1.9"),
    may_ "gNB ID" (.elsewhere "38.473 9.3.1.305")]]

/-- The IEs of the messages that are this element. -/
def earlySyncInformationReleaseIePlaces : ElementPlaces := { ends := [["Early Sync Information Release"]], shape := .listed "Candidate gNB-DUs To Be Released List" }

/-- What the sender says by the element of 9.3.1.377. -/
def earlySyncInformationReleaseIeMeanings : List MessageMeaning := [
    { ie := ["Candidate gNB-DUs To Be Released List"], written := .any, fact := "the early synchronisation resources of these candidate gNB-DUs are to be released" }]

/-- An example of this element, with what the sender of the message knows. -/
def earlySyncInformationReleaseIeExample : ElementSent "Early Sync Information Release" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Candidate gNB-DUs To Be Released List" [[num "gNB-DU ID" 1]]]
  facts := [
    { what := "the early synchronisation resources of these candidate gNB-DUs are to be released", ie := ["Candidate gNB-DUs To Be Released List"] }]

end FiveG.F1ap
