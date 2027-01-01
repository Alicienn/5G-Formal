import FiveG.F1ap.Elements

/-! F1AP, load, capacity, coverage and SON: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.128 TNL Capacity Indicator -/

/-- The table of 9.3.1.128. -/
def tnlCapacityIndicatorIeTable : List Row := [
  must_ "DL TNL Offered Capacity" (.integer [(1, 16777216)]),
  must_ "DL TNL Available Capacity" (.integer [(0, 100)]),
  must_ "UL TNL Offered Capacity" (.integer [(1, 16777216)]),
  must_ "UL TNL Available Capacity" (.integer [(0, 100)])]

/-- The IEs of the messages that are this element. -/
def tnlCapacityIndicatorIePlaces : ElementPlaces := { ends := [["TNL Capacity Indicator"]] }

/-- What the sender says by the element of 9.3.1.128. -/
def tnlCapacityIndicatorIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the capacity of the transport network as the gNB-DU sees it" },
    { ie := ["DL TNL Offered Capacity"], written := .any, fact := "it is the greatest capacity of the transport between the gNB-DU and the gNB-CU, in kbps" },
    { ie := ["DL TNL Available Capacity"], written := .any, fact := "it is the capacity available on the transport to the node, in percent of the capacity offered" },
    { ie := ["UL TNL Offered Capacity"], written := .any, fact := "it is the greatest capacity of the transport between the gNB-DU and the gNB-CU, in kbps" },
    { ie := ["UL TNL Available Capacity"], written := .any, fact := "it is the capacity available on the transport to the node, in percent of the capacity offered" }]

/-- An example of this element, with what the sender of the message knows. -/
def tnlCapacityIndicatorIeExample : ElementSent "TNL Capacity Indicator" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "DL TNL Offered Capacity" 1, num "DL TNL Available Capacity" 1, num "UL TNL Offered Capacity" 1, num "UL TNL Available Capacity" 1]
  facts := [
    { what := "this is the capacity of the transport network as the gNB-DU sees it" },
    { what := "it is the greatest capacity of the transport between the gNB-DU and the gNB-CU, in kbps", ie := ["DL TNL Offered Capacity"] },
    { what := "it is the capacity available on the transport to the node, in percent of the capacity offered", ie := ["DL TNL Available Capacity"] }]

/-! ## 9.3.1.129 Radio Resource Status -/

/-- The table of 9.3.1.129. -/
def radioResourceStatusIeTable : List Row := [
  .list "SSB Area Radio Resource Status List" .mandatory none "SSB Area Radio Resource Status Item" none 1 64 [
    must_ "SSB Index" (.integer [(0, 63)]),
    must_ "SSB Area DL GBR PRB usage" (.integer [(0, 100)]),
    must_ "SSB Area UL GBR PRB usage" (.integer [(0, 100)]),
    must_ "SSB Area DL non-GBR PRB usage" (.integer [(0, 100)]),
    must_ "SSB Area UL non-GBR PRB usage" (.integer [(0, 100)]),
    must_ "SSB Area DL Total PRB usage" (.integer [(0, 100)]),
    must_ "SSB Area UL Total PRB usage" (.integer [(0, 100)]),
    may_ "DL scheduling PDCCH CCE usage" (.integer [(0, 100)]),
    may_ "UL scheduling PDCCH CCE usage" (.integer [(0, 100)])],
  .list "Slice Radio Resource List" .optional (some .ignore) "Slice Radio Resource Item" none 1 12 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    .list "S-NSSAI Radio Resource Status List" .mandatory none "S-NSSAI Radio Resource Status Item" none 1 1024 [
      must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38"),
      must_ "S-NSSAI DL GBR PRB usage" (.integer [(0, 100)]),
      must_ "S-NSSAI UL GBR PRB usage" (.integer [(0, 100)]),
      must_ "S-NSSAI DL non-GBR PRB usage" (.integer [(0, 100)]),
      must_ "S-NSSAI UL non-GBR PRB usage" (.integer [(0, 100)]),
      must_ "Slice DL Total PRB allocation" (.integer [(0, 100)]),
      must_ "Slice UL Total PRB allocation" (.integer [(0, 100)])]],
  .group "MIMO PRB usage Information" .optional (some .ignore) [
    must_ "DL GBR PRB usage for MIMO" (.integer [(0, 100)]),
    must_ "UL GBR PRB usage for MIMO" (.integer [(0, 100)]),
    must_ "DL non-GBR PRB usage for MIMO" (.integer [(0, 100)]),
    must_ "UL non-GBR PRB usage for MIMO" (.integer [(0, 100)]),
    must_ "DL Total PRB usage for MIMO" (.integer [(0, 100)]),
    must_ "UL Total PRB usage for MIMO" (.integer [(0, 100)])]]

/-- The IEs of the messages that are this element. -/
def radioResourceStatusIePlaces : ElementPlaces := { ends := [["Radio Resource Status"]] }

/-- What the sender says by the element of 9.3.1.129. -/
def radioResourceStatusIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is how far the PRBs are used, per cell for MIMO, per SSB area and per slice, and the PDCCH CCEs for scheduling, in both directions" },
    { ie := ["SSB Area Radio Resource Status List", "SSB Area DL GBR PRB usage"], written := .any, fact := "it is the DL GBR PRB usage of the SSB area, in percent of all the PRBs of the cell" },
    { ie := ["MIMO PRB usage Information", "DL GBR PRB usage for MIMO"], written := .any, fact := "it is the DL GBR PRB usage of the cell for MIMO, in percent of all the PRBs of the cell, as TS 38.314 defines it" },
    { ie := ["SSB Area Radio Resource Status List", "SSB Area DL non-GBR PRB usage"], written := .any, fact := "it is the DL non-GBR PRB usage of the SSB area, in percent of all the PRBs of the cell" },
    { ie := ["MIMO PRB usage Information", "DL non-GBR PRB usage for MIMO"], written := .any, fact := "it is the DL non-GBR PRB usage of the cell for MIMO, in percent of all the PRBs of the cell, as TS 38.314 defines it" },
    { ie := ["SSB Area Radio Resource Status List", "SSB Area DL Total PRB usage"], written := .any, fact := "it is the DL Total PRB usage of the SSB area, in percent of all the PRBs of the cell" },
    { ie := ["MIMO PRB usage Information", "DL Total PRB usage for MIMO"], written := .any, fact := "it is the DL Total PRB usage of the cell for MIMO, in percent of all the PRBs of the cell, as TS 38.314 defines it" },
    { ie := ["Slice Radio Resource List", "S-NSSAI Radio Resource Status List", "S-NSSAI DL GBR PRB usage"], written := .any, fact := "it is the DL GBR PRB usage of the slice, in percent of all the PRBs of the cell" },
    { ie := ["Slice Radio Resource List", "S-NSSAI Radio Resource Status List", "S-NSSAI DL non-GBR PRB usage"], written := .any, fact := "it is the DL non-GBR PRB usage of the slice, in percent of all the PRBs of the cell" },
    { ie := ["Slice Radio Resource List", "S-NSSAI Radio Resource Status List", "Slice DL Total PRB allocation"], written := .any, fact := "it is how many DL PRBs of the cell the slice would have if all the resources that it can access were usable" },
    { ie := ["SSB Area Radio Resource Status List", "SSB Area UL GBR PRB usage"], written := .any, fact := "it is the UL GBR PRB usage of the SSB area, in percent of all the PRBs of the cell" },
    { ie := ["MIMO PRB usage Information", "UL GBR PRB usage for MIMO"], written := .any, fact := "it is the UL GBR PRB usage of the cell for MIMO, in percent of all the PRBs of the cell, as TS 38.314 defines it" },
    { ie := ["SSB Area Radio Resource Status List", "SSB Area UL non-GBR PRB usage"], written := .any, fact := "it is the UL non-GBR PRB usage of the SSB area, in percent of all the PRBs of the cell" },
    { ie := ["MIMO PRB usage Information", "UL non-GBR PRB usage for MIMO"], written := .any, fact := "it is the UL non-GBR PRB usage of the cell for MIMO, in percent of all the PRBs of the cell, as TS 38.314 defines it" },
    { ie := ["SSB Area Radio Resource Status List", "SSB Area UL Total PRB usage"], written := .any, fact := "it is the UL Total PRB usage of the SSB area, in percent of all the PRBs of the cell" },
    { ie := ["MIMO PRB usage Information", "UL Total PRB usage for MIMO"], written := .any, fact := "it is the UL Total PRB usage of the cell for MIMO, in percent of all the PRBs of the cell, as TS 38.314 defines it" },
    { ie := ["Slice Radio Resource List", "S-NSSAI Radio Resource Status List", "S-NSSAI UL GBR PRB usage"], written := .any, fact := "it is the UL GBR PRB usage of the slice, in percent of all the PRBs of the cell" },
    { ie := ["Slice Radio Resource List", "S-NSSAI Radio Resource Status List", "S-NSSAI UL non-GBR PRB usage"], written := .any, fact := "it is the UL non-GBR PRB usage of the slice, in percent of all the PRBs of the cell" },
    { ie := ["Slice Radio Resource List", "S-NSSAI Radio Resource Status List", "Slice UL Total PRB allocation"], written := .any, fact := "it is how many UL PRBs of the cell the slice would have if all the resources that it can access were usable" },
    { ie := ["Slice Radio Resource List", "PLMN Identity"], written := .any, fact := "the cell broadcasts this PLMN" }]

/-- An example of this element, with what the sender of the message knows. -/
def radioResourceStatusIeExample : ElementSent "Radio Resource Status" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "SSB Area Radio Resource Status List" [[num "SSB Index" 1, num "SSB Area DL GBR PRB usage" 1, num "SSB Area UL GBR PRB usage" 1, num "SSB Area DL non-GBR PRB usage" 1, num "SSB Area UL non-GBR PRB usage" 1, num "SSB Area DL Total PRB usage" 1, num "SSB Area UL Total PRB usage" 1]], group "MIMO PRB usage Information" [num "DL GBR PRB usage for MIMO" 1, num "UL GBR PRB usage for MIMO" 1, num "DL non-GBR PRB usage for MIMO" 1, num "UL non-GBR PRB usage for MIMO" 1, num "DL Total PRB usage for MIMO" 1, num "UL Total PRB usage for MIMO" 1]]
  criticality := [("Slice Radio Resource List", .ignore), ("MIMO PRB usage Information", .ignore)]
  facts := [
    { what := "it is how far the PRBs are used, per cell for MIMO, per SSB area and per slice, and the PDCCH CCEs for scheduling, in both directions" },
    { what := "it is the DL GBR PRB usage of the SSB area, in percent of all the PRBs of the cell", ie := ["SSB Area Radio Resource Status List", "SSB Area DL GBR PRB usage"], place := [1] },
    { what := "it is the DL GBR PRB usage of the cell for MIMO, in percent of all the PRBs of the cell, as TS 38.314 defines it", ie := ["MIMO PRB usage Information", "DL GBR PRB usage for MIMO"] }]

/-! ## 9.3.1.130 Composite Available Capacity Group -/

/-- The table of 9.3.1.130. -/
def compositeAvailableCapacityGroupIeTable : List Row := [
  must_ "Composite Available Capacity Downlink" (.elsewhere "38.473 9.3.1.131"),
  must_ "Composite Available Capacity Uplink" (.elsewhere "38.473 9.3.1.131"),
  may_ "Composite Available Capacity Supplementary Uplink" (.elsewhere "38.473 9.3.1.131") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def compositeAvailableCapacityGroupIePlaces : ElementPlaces := { ends := [["Composite Available Capacity Group"]] }

/-- What the sender says by the element of 9.3.1.130. -/
def compositeAvailableCapacityGroupIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the level of all the resources available, per cell and per SSB area" },
    { ie := ["Composite Available Capacity Downlink"], written := .any, fact := "it is for the downlink" },
    { ie := ["Composite Available Capacity Uplink"], written := .any, fact := "it is for the uplink, NUL and, if there is one, SUL together" },
    { ie := ["Composite Available Capacity Supplementary Uplink"], written := .any, fact := "it is for the SUL" }]

/-- An example of this element, with what the sender of the message knows. -/
def compositeAvailableCapacityGroupIeExample : ElementSent "Composite Available Capacity Group" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Composite Available Capacity Downlink" 7, num "Composite Available Capacity Uplink" 7]
  criticality := [("Composite Available Capacity Supplementary Uplink", .ignore)]
  facts := [
    { what := "this is the level of all the resources available, per cell and per SSB area" },
    { what := "it is for the downlink", ie := ["Composite Available Capacity Downlink"] },
    { what := "it is for the uplink, NUL and, if there is one, SUL together", ie := ["Composite Available Capacity Uplink"] }]

/-! ## 9.3.1.131 Composite Available Capacity -/

/-- The table of 9.3.1.131. -/
def compositeAvailableCapacityIeTable : List Row := [
  may_ "Cell Capacity Class Value" (.elsewhere "38.473 9.3.1.132"),
  must_ "Capacity Value" (.elsewhere "38.473 9.3.1.133")]

/-- The IEs of the messages that are this element. -/
def compositeAvailableCapacityIePlaces : ElementPlaces := { ends := [["Composite Available Capacity Downlink"], ["Composite Available Capacity Uplink"], ["Composite Available Capacity Supplementary Uplink"]] }

/-- What the sender says by the element of 9.3.1.131. -/
def compositeAvailableCapacityIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the level of all the resources available in the cell, in one direction" },
    { ie := ["Capacity Value"], written := .any, fact := "it is measured on a linear scale, and 0 means that no resource is available" }]

/-- An example of this element, with what the sender of the message knows. -/
def compositeAvailableCapacityIeExample : ElementSent "Composite Available Capacity" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Capacity Value" 7]
  facts := [
    { what := "this is the level of all the resources available in the cell, in one direction" },
    { what := "it is measured on a linear scale, and 0 means that no resource is available", ie := ["Capacity Value"] }]

/-! ## 9.3.1.132 Cell Capacity Class Value -/

/-- The table of 9.3.1.132. The element is this row: the message writes it once, under its own name for it. -/
def cellCapacityClassValueIeTable : List Row := [
  must_ "Capacity Class Value" (.integer [(1, 100)])]

/-- The IEs of the messages that are this element. -/
def cellCapacityClassValueIePlaces : ElementPlaces := { ends := [["Cell Capacity Class Value"]], shape := .single "Capacity Class Value" }

/-- What the sender says by the element of 9.3.1.132. -/
def cellCapacityClassValueIeMeanings : List MessageMeaning := [
    { ie := ["Capacity Class Value"], written := .any, fact := "it ranks the capacity of the cell among the other cells, with the resources configured for traffic only" },
    { ie := ["Capacity Class Value"], written := (.number 1), fact := "the cell has the least capacity" },
    { ie := ["Capacity Class Value"], written := (.number 100), fact := "the cell has the greatest capacity" }]

/-- What should be so of these IEs of 9.3.1.132. -/
def cellCapacityClassValueIeAims : List MessageMeaning := [
    { ie := ["Capacity Class Value"], written := .any, fact := "it grows linearly with the capacity of the cell" }]

/-- An example of this element, with what the sender of the message knows. -/
def cellCapacityClassValueIeExample : ElementSent "Cell Capacity Class Value" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Capacity Class Value" 1]
  facts := [
    { what := "it ranks the capacity of the cell among the other cells, with the resources configured for traffic only", ie := ["Capacity Class Value"] },
    { what := "the cell has the least capacity", ie := ["Capacity Class Value"] },
    { what := "it grows linearly with the capacity of the cell", ie := ["Capacity Class Value"] }]

/-! ## 9.3.1.133 Capacity Value -/

/-- The table of 9.3.1.133. -/
def capacityValueIeTable : List Row := [
  must_ "Capacity Value" (.integer [(0, 100)]),
  .list "SSB Area Capacity Value List" .optional none "SSB Area Capacity Value Item" none 1 64 [
    must_ "SSB Index" (.integer [(0, 63)]),
    must_ "SSB Area Capacity Value" (.integer [(0, 100)])]]

/-- The IEs of the messages that are this element. -/
def capacityValueIePlaces : ElementPlaces := { ends := [["Composite Available Capacity Downlink", "Capacity Value"], ["Composite Available Capacity Uplink", "Capacity Value"], ["Composite Available Capacity Supplementary Uplink", "Capacity Value"]] }

/-- What the sender says by the element of 9.3.1.133. -/
def capacityValueIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the resources available, per cell and per SSB area, as a part of all those of the gNB-DU" },
    { ie := ["Capacity Value"], written := (.number 0), fact := "no capacity is available" },
    { ie := ["Capacity Value"], written := (.number 100), fact := "the greatest capacity is available, for the whole cell" },
    { ie := ["SSB Area Capacity Value List", "SSB Area Capacity Value"], written := (.number 0), fact := "no capacity is available" },
    { ie := ["SSB Area Capacity Value List", "SSB Area Capacity Value"], written := (.number 100), fact := "the greatest capacity is available" }]

/-- What should be so of these IEs of 9.3.1.133. -/
def capacityValueIeAims : List MessageMeaning := [
    { ie := ["Capacity Value"], written := .any, fact := "it is measured and reported so that the least resources that the services present need from the gNB-DU stay reserved" },
    { ie := ["Capacity Value"], written := .any, fact := "it is measured on a linear scale" },
    { ie := ["SSB Area Capacity Value List", "SSB Area Capacity Value"], written := .any, fact := "it is measured on a linear scale" }]

/-- What may be so of these IEs of 9.3.1.133. -/
def capacityValueIeOptions : List MessageMeaning := [
    { ie := ["Capacity Value"], written := .any, fact := "it is weighted by the ratio of the cell capacity class values" }]

/-- An example of this element, with what the sender of the message knows. -/
def capacityValueIeExample : ElementSent "Capacity Value" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Capacity Value" 0, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 0]]]
  facts := [
    { what := "these are the resources available, per cell and per SSB area, as a part of all those of the gNB-DU" },
    { what := "no capacity is available", ie := ["Capacity Value"] },
    { what := "no capacity is available", ie := ["SSB Area Capacity Value List", "SSB Area Capacity Value"], place := [1] },
    { what := "it is measured and reported so that the least resources that the services present need from the gNB-DU stay reserved", ie := ["Capacity Value"] },
    { what := "it is weighted by the ratio of the cell capacity class values", ie := ["Capacity Value"] }]

/-! ## 9.3.1.134 Slice Available Capacity -/

/-- The table of 9.3.1.134. The element is this row: the message writes it once, under its own name for it. -/
def sliceAvailableCapacityIeTable : List Row := [
  .list "Slice Available Capacity List" .mandatory none "Slice Available Capacity Item" none 1 12 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    .list "S-NSSAI Available Capacity List" .mandatory none "S-NSSAI Available Capacity Item" none 1 1024 [
      must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38"),
      may_ "Slice Available Capacity Value Downlink" (.integer [(0, 100)]),
      may_ "Slice Available Capacity Value Uplink" (.integer [(0, 100)])]]]

/-- The IEs of the messages that are this element. -/
def sliceAvailableCapacityIePlaces : ElementPlaces := { ends := [["Slice Available Capacity"]], shape := .listed "Slice Available Capacity List" }

/-- What the sender says by the element of 9.3.1.134. -/
def sliceAvailableCapacityIeMeanings : List MessageMeaning := [
    { ie := ["Slice Available Capacity List"], written := .any, fact := "these are the resources available in the cell to each slice, as a part of all those of the gNB-DU in the cell" },
    { ie := ["Slice Available Capacity List", "PLMN Identity"], written := .any, fact := "the cell broadcasts this PLMN" },
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], written := (.number 0), fact := "no capacity is available" },
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], written := (.number 100), fact := "the greatest capacity is available" },
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Uplink"], written := (.number 0), fact := "no capacity is available" },
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Uplink"], written := (.number 100), fact := "the greatest capacity is available" }]

/-- What should be so of these IEs of 9.3.1.134. -/
def sliceAvailableCapacityIeAims : List MessageMeaning := [
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], written := .any, fact := "it is measured on a linear scale" },
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Uplink"], written := .any, fact := "it is measured on a linear scale" }]

/-- What may be so of these IEs of 9.3.1.134. -/
def sliceAvailableCapacityIeOptions : List MessageMeaning := [
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], written := .any, fact := "it is weighted by the ratio of the cell capacity class values of the Composite Available Capacity Group" },
    { ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Uplink"], written := .any, fact := "it is weighted by the ratio of the cell capacity class values of the Composite Available Capacity Group" }]

/-- An example of this element, with what the sender of the message knows. -/
def sliceAvailableCapacityIeExample : ElementSent "Slice Available Capacity" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Slice Available Capacity List" [[raw "PLMN Identity" [1, 1, 1], list "S-NSSAI Available Capacity List" [[num "S-NSSAI" 7, num "Slice Available Capacity Value Downlink" 0]]]]]
  facts := [
    { what := "these are the resources available in the cell to each slice, as a part of all those of the gNB-DU in the cell", ie := ["Slice Available Capacity List"] },
    { what := "the cell broadcasts this PLMN", ie := ["Slice Available Capacity List", "PLMN Identity"], place := [1] },
    { what := "no capacity is available", ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], place := [1, 1] },
    { what := "it is measured on a linear scale", ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], place := [1, 1] },
    { what := "it is weighted by the ratio of the cell capacity class values of the Composite Available Capacity Group", ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], place := [1, 1] }]

/-! ## 9.3.1.135 Number of Active UEs -/

/-- The table of 9.3.1.135. The element is this row: the message writes it once, under its own name for it. -/
def numberOfActiveUesIeTable : List Row := [
  must_ "Mean number of Active UEs" (.integer [(0, 16777215)])]

/-- The IEs of the messages that are this element. -/
def numberOfActiveUesIePlaces : ElementPlaces := { ends := [["Number of Active UEs"]], shape := .single "Mean number of Active UEs" }

/-- What the sender says by the element of 9.3.1.135. -/
def numberOfActiveUesIeMeanings : List MessageMeaning := [
    { ie := ["Mean number of Active UEs"], written := .any, fact := "it is the mean number of active UEs of TS 38.314" },
    { ie := ["Mean number of Active UEs"], written := .any, fact := "the mean number of active UEs is a tenth of it" }]

/-- An example of this element, with what the sender of the message knows. -/
def numberOfActiveUesIeExample : ElementSent "Number of Active UEs" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Mean number of Active UEs" 1]
  facts := [
    { what := "it is the mean number of active UEs of TS 38.314", ie := ["Mean number of Active UEs"] },
    { what := "the mean number of active UEs is a tenth of it", ie := ["Mean number of Active UEs"] }]

/-! ## 9.3.1.136 Hardware Load Indicator -/

/-- The table of 9.3.1.136. -/
def hardwareLoadIndicatorIeTable : List Row := [
  must_ "DL Hardware Load Indicator" (.integer [(0, 100)]),
  must_ "UL Hardware Load Indicator" (.integer [(0, 100)])]

/-- The IEs of the messages that are this element. -/
def hardwareLoadIndicatorIePlaces : ElementPlaces := { ends := [["Hardware Load Indicator"]] }

/-- What the sender says by the element of 9.3.1.136. -/
def hardwareLoadIndicatorIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the load of the hardware" },
    { ie := ["DL Hardware Load Indicator"], written := .any, fact := "it is the DL load in percent" },
    { ie := ["UL Hardware Load Indicator"], written := .any, fact := "it is the UL load in percent" }]

/-- An example of this element, with what the sender of the message knows. -/
def hardwareLoadIndicatorIeExample : ElementSent "Hardware Load Indicator" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "DL Hardware Load Indicator" 1, num "UL Hardware Load Indicator" 1]
  facts := [
    { what := "this is the load of the hardware" },
    { what := "it is the DL load in percent", ie := ["DL Hardware Load Indicator"] },
    { what := "it is the UL load in percent", ie := ["UL Hardware Load Indicator"] }]

/-! ## 9.3.1.211 CCO Assistance Information -/

/-- The table of 9.3.1.211. -/
def ccoAssistanceInformationIeTable : List Row := [
  may_ "CCO issue detection" (.words ["coverage", "cell edge capacity", "network energy saving"]),
  may_ "Affected Cells and Beams" (.elsewhere "38.473 9.3.1.212")]

/-- The IEs of the messages that are this element. -/
def ccoAssistanceInformationIePlaces : ElementPlaces := { ends := [["CCO Assistance Information"]] }

/-- What the sender says by the element of 9.3.1.211. -/
def ccoAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it assists CCO against the issues detected, and network energy saving" },
    { ie := ["CCO issue detection"], written := .any, fact := "it is the kind of CCO issue that was detected, or network energy saving as the cause" }]

/-- An example of this element, with what the sender of the message knows. -/
def ccoAssistanceInformationIeExample : ElementSent "CCO Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "CCO issue detection" "coverage"]
  facts := [
    { what := "it assists CCO against the issues detected, and network energy saving" },
    { what := "it is the kind of CCO issue that was detected, or network energy saving as the cause", ie := ["CCO issue detection"] }]

/-! ## 9.3.1.212 Affected Cells and Beams -/

/-- The table of 9.3.1.212. The element is this row: the message writes it once, under its own name for it. -/
def affectedCellsAndBeamsIeTable : List Row := [
  .list "Affected Cell List" .mandatory none "" none 1 32 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    .list "Affected SSB List" .optional none "" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)])]]]

/-- The IEs of the messages that are this element. -/
def affectedCellsAndBeamsIePlaces : ElementPlaces := { ends := [["Affected Cells and Beams"], ["Predicted Affected Cells and Beams"]], shape := .listed "Affected Cell List" }

/-- What the sender says by the element of 9.3.1.212. -/
def affectedCellsAndBeamsIeMeanings : List MessageMeaning := [
    { ie := ["Affected Cell List"], written := .any, fact := "the CCO issue that was detected affects these cells and SS/PBCH blocks, or the one that was predicted is expected to affect them" }]

/-- An example of this element, with what the sender of the message knows. -/
def affectedCellsAndBeamsIeExample : ElementSent "Affected Cells and Beams" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Affected Cell List" [[num "NR CGI" 7]]]
  facts := [
    { what := "the CCO issue that was detected affects these cells and SS/PBCH blocks, or the one that was predicted is expected to affect them", ie := ["Affected Cell List"] }]

/-! ## 9.3.1.213 Coverage Modification Notification -/

/-- The table of 9.3.1.213. The element is this row: the message writes it once, under its own name for it. -/
def coverageModificationNotificationIeTable : List Row := [
  .list "Coverage Modification List" .mandatory none "Coverage Modification Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Cell Coverage State" (.integer [(0, 63)]),
    .list "SSB Coverage Modification List" .optional none "SSB Coverage Modification Item" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)]),
      must_ "SSB Coverage State" (.integer [(0, 15)])],
    may_ "Coverage Modification Cause" (.words ["coverage", "cell edge capacity", "network energy saving"]) (some .ignore)]]

/-- The IEs of the messages that are this element. -/
def coverageModificationNotificationIePlaces : ElementPlaces := { ends := [["Coverage Modification Notification"]], shape := .listed "Coverage Modification List" }

/-- What the sender says by the element of 9.3.1.213. -/
def coverageModificationNotificationIeMeanings : List MessageMeaning := [
    { ie := ["Coverage Modification List"], written := .any, fact := "the gNB-DU chose these coverage configurations for these cells and SS/PBCH blocks" },
    { ie := ["Coverage Modification List", "Cell Coverage State"], written := (.number 0), fact := "the cell is inactive" },
    { ie := ["Coverage Modification List", "Cell Coverage State"], written := .any, fact := "a value other than 0 says that the cell is active, and which coverage configuration it has" },
    { ie := ["Coverage Modification List", "SSB Coverage Modification List", "SSB Coverage State"], written := (.number 0), fact := "the SS/PBCH block is inactive" },
    { ie := ["Coverage Modification List", "SSB Coverage Modification List", "SSB Coverage State"], written := .any, fact := "a value other than 0 says that the SS/PBCH block is active, and which coverage configuration it has" }]

/-- An example of this element, with what the sender of the message knows. -/
def coverageModificationNotificationIeExample : ElementSent "Coverage Modification Notification" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Coverage Modification List" [[num "NR CGI" 7, num "Cell Coverage State" 0]]]
  criticality := [("Coverage Modification List > Coverage Modification Cause", .ignore)]
  facts := [
    { what := "the gNB-DU chose these coverage configurations for these cells and SS/PBCH blocks", ie := ["Coverage Modification List"] },
    { what := "the cell is inactive", ie := ["Coverage Modification List", "Cell Coverage State"], place := [1] },
    { what := "a value other than 0 says that the cell is active, and which coverage configuration it has", ie := ["Coverage Modification List", "Cell Coverage State"], place := [1] }]

/-! ## 9.3.1.214 Cells for SON List -/

/-- The table of 9.3.1.214. The element is this row: the message writes it once, under its own name for it. -/
def cellsForSonListIeTable : List Row := [
  .list "Cells for SON Item" .mandatory none "" none 1 256 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "Neighbour NR Cells for SON List" (.elsewhere "38.473 9.3.1.215")]]

/-- The IEs of the messages that are this element. -/
def cellsForSonListIePlaces : ElementPlaces := { ends := [["Cells for SON List"]], shape := .listed "Cells for SON Item" }

/-- What the sender says by the element of 9.3.1.214. -/
def cellsForSonListIeMeanings : List MessageMeaning := [
    { ie := ["Cells for SON Item"], written := .any, fact := "these served cells may have a PRACH conflict, and the PRACH configuration of neighbour cells can be with them" }]

/-- An example of this element, with what the sender of the message knows. -/
def cellsForSonListIeExample : ElementSent "Cells for SON List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Cells for SON Item" [[num "NR CGI" 7]]]
  facts := [
    { what := "these served cells may have a PRACH conflict, and the PRACH configuration of neighbour cells can be with them", ie := ["Cells for SON Item"] }]

/-! ## 9.3.1.215 Neighbour NR Cells for SON List -/

/-- The table of 9.3.1.215. The element is this row: the message writes it once, under its own name for it. -/
def neighbourNrCellsForSonListIeTable : List Row := [
  .list "Neighbour NR Cells for SON Item" .mandatory none "" none 1 32 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "NR Mode Info Rel16" (.elsewhere "38.473 9.3.1.216"),
    may_ "SSB Positions In Burst" (.elsewhere "38.473 9.3.1.138"),
    may_ "NR Cell PRACH Configuration" (.elsewhere "38.473 9.3.1.139")]]

/-- The IEs of the messages that are this element. -/
def neighbourNrCellsForSonListIePlaces : ElementPlaces := { ends := [["Neighbour NR Cells for SON List"]], shape := .listed "Neighbour NR Cells for SON Item" }

/-- What the sender says by the element of 9.3.1.215. -/
def neighbourNrCellsForSonListIeMeanings : List MessageMeaning := [
    { ie := ["Neighbour NR Cells for SON Item"], written := .any, fact := "these are configurations of NR neighbour cells" }]

/-- What the receiver may do with the element of 9.3.1.215. -/
def neighbourNrCellsForSonListIeLiberties : List ReceiverDuty := [
    { ie := ["Neighbour NR Cells for SON Item"], deed := "takes the configuration of these neighbour cells into account for SON" }]

/-- An example of this element, with what the sender of the message knows. -/
def neighbourNrCellsForSonListIeExample : ElementSent "Neighbour NR Cells for SON List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Neighbour NR Cells for SON Item" [[num "NR CGI" 7]]]
  facts := [
    { what := "these are configurations of NR neighbour cells", ie := ["Neighbour NR Cells for SON Item"] }]

/-! ## 9.3.1.295 Radio Resource Status NR-U -/

/-- The table of 9.3.1.295. -/
def radioResourceStatusNrUIeTable : List Row := [
  must_ "DL Total PRB Usage" (.integer [(0, 100)]),
  must_ "UL Total PRB Usage" (.integer [(0, 100)])]

/-- The IEs of the messages that are this element. -/
def radioResourceStatusNrUIePlaces : ElementPlaces := { ends := [["Radio Resource Status NR-U"]] }

/-- What the sender says by the element of 9.3.1.295. -/
def radioResourceStatusNrUIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how far the PRBs of each NR-U channel are used, for all the traffic" },
    { ie := ["DL Total PRB Usage"], written := .any, fact := "it is the total DL PRB usage of the NR-U channel, in percent of all the PRBs of the cell" },
    { ie := ["UL Total PRB Usage"], written := .any, fact := "it is the total UL PRB usage of the NR-U channel, in percent of all the PRBs of the cell" }]

/-- An example of this element, with what the sender of the message knows. -/
def radioResourceStatusNrUIeExample : ElementSent "Radio Resource Status NR-U" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "DL Total PRB Usage" 1, num "UL Total PRB Usage" 1]
  facts := [
    { what := "this is how far the PRBs of each NR-U channel are used, for all the traffic" },
    { what := "it is the total DL PRB usage of the NR-U channel, in percent of all the PRBs of the cell", ie := ["DL Total PRB Usage"] },
    { what := "it is the total UL PRB usage of the NR-U channel, in percent of all the PRBs of the cell", ie := ["UL Total PRB Usage"] }]

/-! ## 9.3.1.367 Predicted CCO Assistance Information -/

/-- The table of 9.3.1.367. -/
def predictedCcoAssistanceInformationIeTable : List Row := [
  must_ "Predicted CCO Issue" (.words ["coverage", "cell edge capacity", "cancel"]),
  must_ "Predicted Affected Cells and Beams" (.elsewhere "38.473 9.3.1.212"),
  may_ "Time for Predicted CCO Issue" (.integer [(1, 60)])]

/-- The IEs of the messages that are this element. -/
def predictedCcoAssistanceInformationIePlaces : ElementPlaces := { ends := [["Predicted CCO Assistance Information"]] }

/-- What the sender says by the element of 9.3.1.367. -/
def predictedCcoAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it assists by prediction the CCO actions to come, against predicted CCO issues" },
    { ie := ["Predicted CCO Issue"], written := .any, fact := "it is the kind of CCO issue that is predicted, or the cancellation of an earlier prediction" },
    { ie := ["Predicted CCO Issue"], written := (.word "cancel"), fact := "the CCO issue that was predicted before is cancelled" },
    { ie := ["Time for Predicted CCO Issue"], written := .any, fact := "the issue is expected this many seconds after this information is received" }]

/-- What the receiver does with the element of 9.3.1.367, or with these IEs of it. -/
def predictedCcoAssistanceInformationIeDuties : List ReceiverDuty := [
    { ie := ["Time for Predicted CCO Issue"], deed := "uses the IE", when := (.is "Predicted CCO Issue" ["cancel"]), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def predictedCcoAssistanceInformationIeExample : ElementSent "Predicted CCO Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Predicted CCO Issue" "cancel", list "Predicted Affected Cells and Beams" [[num "NR CGI" 7]], num "Time for Predicted CCO Issue" 1]
  facts := [
    { what := "it assists by prediction the CCO actions to come, against predicted CCO issues" },
    { what := "it is the kind of CCO issue that is predicted, or the cancellation of an earlier prediction", ie := ["Predicted CCO Issue"] },
    { what := "the CCO issue that was predicted before is cancelled", ie := ["Predicted CCO Issue"] }]

/-! ## 9.3.1.368 Future Coverage Modification Notification -/

/-- The table of 9.3.1.368. The element is this row: the message writes it once, under its own name for it. -/
def futureCoverageModificationNotificationIeTable : List Row := [
  .list "Future Coverage Modification Notification List" .mandatory none "Future Coverage Modification Notification Item" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Future Cell Coverage State" (.integer [(0, 63)]),
    .list "Future SSB Modification Notification List" .optional none "Future SSB Modification Notification Item" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)]),
      must_ "Future SSB Coverage State" (.integer [(0, 15)])],
    must_ "Time for Future Coverage Modification" (.integer [(1, 60)]),
    may_ "Future Coverage Modification Cause" (.words ["coverage", "cell edge capacity", "cancel"])]]

/-- The IEs of the messages that are this element. -/
def futureCoverageModificationNotificationIePlaces : ElementPlaces := { ends := [["Future Coverage Modification Notification"]], shape := .listed "Future Coverage Modification Notification List" }

/-- What the sender says by the element of 9.3.1.368. -/
def futureCoverageModificationNotificationIeMeanings : List MessageMeaning := [
    { ie := ["Future Coverage Modification Notification List"], written := .any, fact := "a gNB-DU chose these coverage configurations to come for these cells and SS/PBCH blocks" },
    { ie := ["Future Coverage Modification Notification List", "Future Cell Coverage State"], written := (.number 0), fact := "the cell will be inactive" },
    { ie := ["Future Coverage Modification Notification List", "Future Cell Coverage State"], written := .any, fact := "a value other than 0 says that the cell will be active, and which coverage configuration it will have" },
    { ie := ["Future Coverage Modification Notification List", "Future SSB Modification Notification List", "Future SSB Coverage State"], written := (.number 0), fact := "the SSB beam will be inactive" },
    { ie := ["Future Coverage Modification Notification List", "Future SSB Modification Notification List", "Future SSB Coverage State"], written := .any, fact := "a value other than 0 says that the SSB beam will be active, and which coverage configuration it will have" },
    { ie := ["Future Coverage Modification Notification List", "Time for Future Coverage Modification"], written := .any, fact := "the gNB-DU applies the coverage states to come this many seconds after this information is received" }]

/-- What the receiver does with the element of 9.3.1.368, or with these IEs of it. -/
def futureCoverageModificationNotificationIeDuties : List ReceiverDuty := [
    { ie := ["Future Coverage Modification Notification List", "Time for Future Coverage Modification"], deed := "uses the IE", when := (.is "Future Coverage Modification Cause" ["cancel"]), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def futureCoverageModificationNotificationIeExample : ElementSent "Future Coverage Modification Notification" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Future Coverage Modification Notification List" [[num "NR CGI" 7, num "Future Cell Coverage State" 0, num "Time for Future Coverage Modification" 1, word "Future Coverage Modification Cause" "cancel"]]]
  facts := [
    { what := "a gNB-DU chose these coverage configurations to come for these cells and SS/PBCH blocks", ie := ["Future Coverage Modification Notification List"] },
    { what := "the cell will be inactive", ie := ["Future Coverage Modification Notification List", "Future Cell Coverage State"], place := [1] },
    { what := "a value other than 0 says that the cell will be active, and which coverage configuration it will have", ie := ["Future Coverage Modification Notification List", "Future Cell Coverage State"], place := [1] }]

/-! ## 9.3.1.369 Neighbour Future Coverage Modification Notification -/

/-- The table of 9.3.1.369. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/27, 38.473/28 in problems.json. -/
def neighbourFutureCoverageModificationNotificationIeTable : List Row := [
  .list "Neighbour Future Coverage Modification Notification List" .mandatory none "Neighbour Future Coverage Modification Notification Item" none 1 16384 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "Neighbour Future Cell Coverage State" (.integer [(0, 63)]),
    .list "Neighbour Future SSB Modification Notification List" .optional none "Neighbour Future SSB Modification Notification Item" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)]),
      must_ "Neighbour Future SSB Coverage State" (.integer [(0, 15)])],
    if_ "Time for Neighbour Future Coverage Modification" (.integer [(1, 60)])],
  may_ "Future Coverage Modification Cause" (.words ["coverage", "cell edge capacity", "cancel"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def neighbourFutureCoverageModificationNotificationIePlaces : ElementPlaces := { ends := [["Neighbour Future Coverage Modification Notification"]] }

/-- When these IEs of 9.3.1.369 are there. -/
def neighbourFutureCoverageModificationNotificationIeConditions : List PresenceCondition := [
    { ie := ["Neighbour Future Coverage Modification Notification List", "Time for Neighbour Future Coverage Modification"], when := (.top (.is "Future Coverage Modification Cause" ["coverage", "cell edge capacity"])) }]

/-- What the sender says by the element of 9.3.1.369. -/
def neighbourFutureCoverageModificationNotificationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "one or more neighbour nodes chose these coverage configurations to come for these cells and SS/PBCH blocks" },
    { ie := ["Neighbour Future Coverage Modification Notification List", "Neighbour Future Cell Coverage State"], written := (.number 0), fact := "the cell will be inactive" },
    { ie := ["Neighbour Future Coverage Modification Notification List", "Neighbour Future Cell Coverage State"], written := .any, fact := "a value other than 0 says that the cell will be active, and which coverage configuration it will have" },
    { ie := ["Neighbour Future Coverage Modification Notification List", "Neighbour Future SSB Modification Notification List", "Neighbour Future SSB Coverage State"], written := (.number 0), fact := "the SSB beam will be inactive" },
    { ie := ["Neighbour Future Coverage Modification Notification List", "Neighbour Future SSB Modification Notification List", "Neighbour Future SSB Coverage State"], written := .any, fact := "a value other than 0 says that the SSB beam will be active, and which coverage configuration it will have" },
    { ie := ["Neighbour Future Coverage Modification Notification List", "Time for Neighbour Future Coverage Modification"], written := .any, fact := "a neighbour node applies the coverage states to come this many seconds after this information is received" },
    { ie := ["Future Coverage Modification Cause"], written := .any, fact := "it is the cause that set off the coverage modification to come at the neighbour node" }]

/-- An example of this element, with what the sender of the message knows. -/
def neighbourFutureCoverageModificationNotificationIeExample : ElementSent "Neighbour Future Coverage Modification Notification" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Neighbour Future Coverage Modification Notification List" [[num "NR CGI" 7, num "Neighbour Future Cell Coverage State" 0, num "Time for Neighbour Future Coverage Modification" 1]], word "Future Coverage Modification Cause" "coverage"]
  criticality := [("Future Coverage Modification Cause", .ignore)]
  facts := [
    { what := "one or more neighbour nodes chose these coverage configurations to come for these cells and SS/PBCH blocks" },
    { what := "the cell will be inactive", ie := ["Neighbour Future Coverage Modification Notification List", "Neighbour Future Cell Coverage State"], place := [1] },
    { what := "a value other than 0 says that the cell will be active, and which coverage configuration it will have", ie := ["Neighbour Future Coverage Modification Notification List", "Neighbour Future Cell Coverage State"], place := [1] }]

end FiveG.F1ap
