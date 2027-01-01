import FiveG.F1ap.Elements

/-! F1AP, the cells of IAB: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.107 gNB-DU Cell Resource Configuration -/

/-- The table of 9.3.1.107. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/28 in problems.json. -/
def gnbDuCellResourceConfigurationIeTable : List Row := [
  must_ "Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120", "kHz240", "spare3", "spare2", "spare1"]),
  may_ "DUF Transmission Periodicity" (.words ["ms0p5", "ms0p625", "ms1", "ms1p25", "ms2", "ms2p5", "ms5", "ms10"]),
  .list "DUF Slot Configuration List" .optional none "DUF Slot Configuration Item" none 1 320 [
    .choice "DUF Slot Configuration" .mandatory none [
      .group "Explicit Format" .alternative none [
        must_ "Permutation" (.words ["DFU", "UFD"]),
        may_ "Number of Downlink Symbols" (.integer [(0, 14)]),
        may_ "Number of Uplink Symbols" (.integer [(0, 14)])],
      .group "Implicit Format" .alternative none [
        must_ "DUF Slot Format Index" (.integer [(0, 254)])]]],
  must_ "HSNA Transmission Periodicity" (.words ["ms0p5", "ms0p625", "ms1", "ms1p25", "ms2", "ms2p5", "ms5", "ms10", "ms20", "ms40", "ms80", "ms160"]),
  .list "HSNA Slot Configuration List" .optional none "HSNA Slot Configuration Item" none 1 5120 [
    may_ "HSNA Downlink" (.words ["HARD", "SOFT", "NOTAVAILABLE"]),
    may_ "HSNA Uplink" (.words ["HARD", "SOFT", "NOTAVAILABLE"]),
    may_ "HSNA Flexible" (.words ["HARD", "SOFT", "NOTAVAILABLE"])],
  may_ "RB Set Configuration" (.elsewhere "38.473 9.3.1.230") (some .reject),
  .list "Frequency-Domain HSNA Configuration List" .optional (some .reject) "Frequency-Domain HSNA Configuration Item" none 1 8 [
    must_ "RB Set Index" (.integer [(0, 7)]),
    .list "Frequency-Domain HSNA Slot Configuration List" .mandatory none "Frequency-Domain HSNA Slot Configuration Item" none 1 5120 [
      may_ "Slot Index" (.integer [(0, 5119)]),
      may_ "HSNA Downlink" (.words ["HARD", "SOFT", "NOTAVAILABLE"]),
      may_ "HSNA Uplink" (.words ["HARD", "SOFT", "NOTAVAILABLE"]),
      may_ "HSNA Flexible" (.words ["HARD", "SOFT", "NOTAVAILABLE"])]],
  .list "Child IAB-Nodes NA Resource List" .optional (some .reject) "Child IAB-Nodes NA Resource List Item" none 1 1024 [
    must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
    must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5"),
    .list "NA Resource Configuration List" .optional none "NA Resource Configuration Item" none 1 5120 [
      may_ "NA Downlink" (.words ["true", "false"]),
      may_ "NA Uplink" (.words ["true", "false"]),
      may_ "NA Flexible" (.words ["true", "false"])]],
  .list "Parent IAB Nodes NA Resource Configuration List" .optional (some .reject) "Parent IAB Nodes NA Resource Configuration Item" none 1 5120 [
    may_ "NA Downlink" (.words ["true", "false"]),
    may_ "NA Uplink" (.words ["true", "false"]),
    may_ "NA Flexible" (.words ["true", "false"])]]

/-- The IEs of the messages that are this element. -/
def gnbDuCellResourceConfigurationIePlaces : ElementPlaces := { ends := [["gNB-DU Cell Resource Configuration-FDD-UL"], ["gNB-DU Cell Resource Configuration-FDD-DL"], ["gNB-DU Cell Resource Configuration-TDD"], ["gNB-DU Cell NA Resource Configuration-FDD-UL"], ["gNB-DU Cell NA Resource Configuration-FDD-DL"], ["gNB-DU Cell NA Resource Configuration-TDD"]] }

/-- What the sender says by the element of 9.3.1.107. -/
def gnbDuCellResourceConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the TDD or FDD resource parameters of the cells activated at the gNB-DU, as TS 38.213 11.1.1 has them" },
    { ie := ["Subcarrier Spacing"], written := .any, fact := "the slots of the TDD or FDD configuration are counted with this subcarrier spacing" },
    { ie := ["DUF Slot Configuration List"], written := .any, fact := "it has no more slots than the maxNrofSlots of TS 38.331" },
    { ie := ["DUF Slot Configuration List", "Implicit Format", "DUF Slot Format Index"], written := .any, fact := "it is a row of Table 11.1.1-1 or of Table 14-2 of TS 38.213, but not the last one of Table 14-2" },
    { ie := ["HSNA Slot Configuration List", "HSNA Downlink"], written := .any, fact := "this is the HSNA value of the downlink symbols of a slot" },
    { ie := ["Frequency-Domain HSNA Configuration List", "Frequency-Domain HSNA Slot Configuration List", "HSNA Downlink"], written := .any, fact := "this is the HSNA value of the downlink symbols of a slot, for an RB set" },
    { ie := ["Child IAB-Nodes NA Resource List", "NA Resource Configuration List", "NA Downlink"], written := (.word "true"), fact := "the downlink symbols of a slot are available to serve the child IAB-node" },
    { ie := ["Parent IAB Nodes NA Resource Configuration List", "NA Downlink"], written := (.word "true"), fact := "the downlink symbols of a slot are not available to serve the IAB-node" },
    { ie := ["Child IAB-Nodes NA Resource List", "NA Resource Configuration List", "NA Downlink"], written := (.word "false"), fact := "the downlink symbols of a slot are available to serve the child IAB-node", so := false },
    { ie := ["Parent IAB Nodes NA Resource Configuration List", "NA Downlink"], written := (.word "false"), fact := "the downlink symbols of a slot are not available to serve the IAB-node", so := false },
    { ie := ["HSNA Slot Configuration List", "HSNA Uplink"], written := .any, fact := "this is the HSNA value of the uplink symbols of a slot" },
    { ie := ["Frequency-Domain HSNA Configuration List", "Frequency-Domain HSNA Slot Configuration List", "HSNA Uplink"], written := .any, fact := "this is the HSNA value of the uplink symbols of a slot, for an RB set" },
    { ie := ["Child IAB-Nodes NA Resource List", "NA Resource Configuration List", "NA Uplink"], written := (.word "true"), fact := "the uplink symbols of a slot are available to serve the child IAB-node" },
    { ie := ["Parent IAB Nodes NA Resource Configuration List", "NA Uplink"], written := (.word "true"), fact := "the uplink symbols of a slot are not available to serve the IAB-node" },
    { ie := ["Child IAB-Nodes NA Resource List", "NA Resource Configuration List", "NA Uplink"], written := (.word "false"), fact := "the uplink symbols of a slot are available to serve the child IAB-node", so := false },
    { ie := ["Parent IAB Nodes NA Resource Configuration List", "NA Uplink"], written := (.word "false"), fact := "the uplink symbols of a slot are not available to serve the IAB-node", so := false },
    { ie := ["HSNA Slot Configuration List", "HSNA Flexible"], written := .any, fact := "this is the HSNA value of the flexible symbols of a slot" },
    { ie := ["Frequency-Domain HSNA Configuration List", "Frequency-Domain HSNA Slot Configuration List", "HSNA Flexible"], written := .any, fact := "this is the HSNA value of the flexible symbols of a slot, for an RB set" },
    { ie := ["Child IAB-Nodes NA Resource List", "NA Resource Configuration List", "NA Flexible"], written := (.word "true"), fact := "the flexible symbols of a slot are available to serve the child IAB-node" },
    { ie := ["Parent IAB Nodes NA Resource Configuration List", "NA Flexible"], written := (.word "true"), fact := "the flexible symbols of a slot are not available to serve the IAB-node" },
    { ie := ["Child IAB-Nodes NA Resource List", "NA Resource Configuration List", "NA Flexible"], written := (.word "false"), fact := "the flexible symbols of a slot are available to serve the child IAB-node", so := false },
    { ie := ["Parent IAB Nodes NA Resource Configuration List", "NA Flexible"], written := (.word "false"), fact := "the flexible symbols of a slot are not available to serve the IAB-node", so := false },
    { ie := ["Frequency-Domain HSNA Configuration List", "RB Set Index"], written := .any, fact := "it is the index of an RB set of the RB Set Configuration; these indexes count up from 0 without a gap" },
    { ie := ["Frequency-Domain HSNA Configuration List", "Frequency-Domain HSNA Slot Configuration List", "Slot Index"], written := .any, fact := "it is the index of a slot of the HSNA Transmission Periodicity" },
    { ie := ["Child IAB-Nodes NA Resource List"], written := .any, fact := "these child IAB-nodes are served by the IAB-DU or the IAB-donor-DU" },
    { ie := ["Child IAB-Nodes NA Resource List", "gNB-CU UE F1AP ID"], written := .any, fact := "it stands for the IAB-MT of a child node at the IAB-donor-CU" },
    { ie := ["Child IAB-Nodes NA Resource List", "gNB-DU UE F1AP ID"], written := .any, fact := "it stands for the IAB-MT of a child node at an IAB-DU or an IAB-donor-DU" },
    { ie := ["Child IAB-Nodes NA Resource List", "NA Resource Configuration List"], written := .any, fact := "it is about the resources of this cell that are not available for this child IAB-node" },
    { ie := ["Parent IAB Nodes NA Resource Configuration List"], written := .any, fact := "it is about the resources of this cell that are not available for this IAB-node" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbDuCellResourceConfigurationIeExample : ElementSent "gNB-DU Cell Resource Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Subcarrier Spacing" "kHz15", list "DUF Slot Configuration List" [[group "Explicit Format" [word "Permutation" "DFU"]]], word "HSNA Transmission Periodicity" "ms0p5"]
  criticality := [("RB Set Configuration", .reject), ("Frequency-Domain HSNA Configuration List", .reject)]
  facts := [
    { what := "these are the TDD or FDD resource parameters of the cells activated at the gNB-DU, as TS 38.213 11.1.1 has them" },
    { what := "the slots of the TDD or FDD configuration are counted with this subcarrier spacing", ie := ["Subcarrier Spacing"] },
    { what := "it has no more slots than the maxNrofSlots of TS 38.331", ie := ["DUF Slot Configuration List"] }]

/-! ## 9.3.1.108 Multiplexing Info -/

/-- The table of 9.3.1.108. The element is this row: the message writes it once, under its own name for it. -/
def multiplexingInfoIeTable : List Row := [
  .list "IAB-MT Cell List" .mandatory none "IAB-MT Cell Item" none 1 32 [
    must_ "NR Cell Identity" (.bits 36 36),
    must_ "DU_RX/MT_RX" (.words ["supported", "not supported"]),
    must_ "DU_TX/MT_TX" (.words ["supported", "not supported"]),
    must_ "DU_RX/MT_TX" (.words ["supported", "not supported"]),
    must_ "DU_TX/MT_RX" (.words ["supported", "not supported"]),
    may_ "DU_RX/MT_RX_extend" (.words ["supported", "not supported", "supported and FDM required"]) (some .ignore),
    may_ "DU_TX/MT_TX_extend" (.words ["supported", "not supported", "supported and FDM required"]) (some .ignore),
    may_ "DU_RX/MT_TX_extend" (.words ["supported", "not supported", "supported and FDM required"]) (some .ignore),
    may_ "DU_TX/MT_RX_extend" (.words ["supported", "not supported", "supported and FDM required"]) (some .ignore)]]

/-- The IEs of the messages that are this element. -/
def multiplexingInfoIePlaces : ElementPlaces := { ends := [["Multiplexing Info"]], shape := .listed "IAB-MT Cell List" }

/-- What the sender says by the element of 9.3.1.108. -/
def multiplexingInfoIeMeanings : List MessageMeaning := [
    { ie := ["IAB-MT Cell List"], written := .any, fact := "it is about what can be multiplexed between the cell of the gNB-DU and the cells configured on the IAB-MT beside it" },
    { ie := ["IAB-MT Cell List", "NR Cell Identity"], written := .any, fact := "it is a serving cell configured for an IAB-MT beside the gNB-DU" },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_RX"], written := (.word "supported"), fact := "the IAB-node can receive at its DU and receive at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_RX"], written := (.word "not supported"), fact := "the IAB-node can receive at its DU and receive at its MT at the same time", so := false },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_RX_extend"], written := (.word "supported"), fact := "the IAB-node can receive at its DU and receive at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_RX_extend"], written := (.word "supported and FDM required"), fact := "the IAB-node can receive at its DU and receive at its MT at the same time, with FDM only" },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_RX_extend"], written := (.word "not supported"), fact := "the IAB-node can receive at its DU and receive at its MT at the same time", so := false },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_TX"], written := (.word "supported"), fact := "the IAB-node can send at its DU and send at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_TX"], written := (.word "not supported"), fact := "the IAB-node can send at its DU and send at its MT at the same time", so := false },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_TX_extend"], written := (.word "supported"), fact := "the IAB-node can send at its DU and send at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_TX_extend"], written := (.word "supported and FDM required"), fact := "the IAB-node can send at its DU and send at its MT at the same time, with FDM only" },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_TX_extend"], written := (.word "not supported"), fact := "the IAB-node can send at its DU and send at its MT at the same time", so := false },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_TX"], written := (.word "supported"), fact := "the IAB-node can receive at its DU and send at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_TX"], written := (.word "not supported"), fact := "the IAB-node can receive at its DU and send at its MT at the same time", so := false },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_TX_extend"], written := (.word "supported"), fact := "the IAB-node can receive at its DU and send at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_TX_extend"], written := (.word "supported and FDM required"), fact := "the IAB-node can receive at its DU and send at its MT at the same time, with FDM only" },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_TX_extend"], written := (.word "not supported"), fact := "the IAB-node can receive at its DU and send at its MT at the same time", so := false },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_RX"], written := (.word "supported"), fact := "the IAB-node can send at its DU and receive at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_RX"], written := (.word "not supported"), fact := "the IAB-node can send at its DU and receive at its MT at the same time", so := false },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_RX_extend"], written := (.word "supported"), fact := "the IAB-node can send at its DU and receive at its MT at the same time" },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_RX_extend"], written := (.word "supported and FDM required"), fact := "the IAB-node can send at its DU and receive at its MT at the same time, with FDM only" },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_RX_extend"], written := (.word "not supported"), fact := "the IAB-node can send at its DU and receive at its MT at the same time", so := false }]

/-- What the receiver does with the element of 9.3.1.108, or with these IEs of it. -/
def multiplexingInfoIeDuties : List ReceiverDuty := [
    { ie := ["IAB-MT Cell List", "DU_RX/MT_RX"], deed := "uses the IE", when := (.has "DU_RX/MT_RX_extend"), yes := false },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_TX"], deed := "uses the IE", when := (.has "DU_TX/MT_TX_extend"), yes := false },
    { ie := ["IAB-MT Cell List", "DU_RX/MT_TX"], deed := "uses the IE", when := (.has "DU_RX/MT_TX_extend"), yes := false },
    { ie := ["IAB-MT Cell List", "DU_TX/MT_RX"], deed := "uses the IE", when := (.has "DU_TX/MT_RX_extend"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def multiplexingInfoIeExample : ElementSent "Multiplexing Info" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "IAB-MT Cell List" [[word "NR Cell Identity" "000000000000000000000000000000000000", word "DU_RX/MT_RX" "supported", word "DU_TX/MT_TX" "supported", word "DU_RX/MT_TX" "supported", word "DU_TX/MT_RX" "supported", word "DU_RX/MT_RX_extend" "supported", word "DU_TX/MT_TX_extend" "supported", word "DU_RX/MT_TX_extend" "supported", word "DU_TX/MT_RX_extend" "supported"]]]
  criticality := [("IAB-MT Cell List > DU_RX/MT_RX_extend", .ignore), ("IAB-MT Cell List > DU_TX/MT_TX_extend", .ignore)]
  facts := [
    { what := "it is about what can be multiplexed between the cell of the gNB-DU and the cells configured on the IAB-MT beside it", ie := ["IAB-MT Cell List"] },
    { what := "it is a serving cell configured for an IAB-MT beside the gNB-DU", ie := ["IAB-MT Cell List", "NR Cell Identity"], place := [1] },
    { what := "the IAB-node can receive at its DU and receive at its MT at the same time", ie := ["IAB-MT Cell List", "DU_RX/MT_RX"], place := [1] }]

/-! ## 9.3.1.109 IAB STC Info -/

/-- The table of 9.3.1.109. The element is this row: the message writes it once, under its own name for it. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/29 in problems.json. -/
def iabStcInfoIeTable : List Row := [
  .list "IAB STC-Info List" .mandatory none "IAB STC-Info Item" none 1 45 [
    must_ "SSB Frequency Info" (.integer [(0, 3279165)]),
    must_ "SSB Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz120", "kHz240", "spare3", "spare2", "spare1"]),
    must_ "SSB Transmission Periodicity" (.words ["sf10", "sf20", "sf40", "sf80", "sf160", "sf320", "sf640", "sf5"]),
    must_ "SSB Transmission Timing Offset" (.integer [(0, 127)]),
    .choice "SSB Transmission Bitmap" .mandatory none [
      or_ "Short Bitmap" (.bits 4 4),
      or_ "Medium Bitmap" (.bits 8 8),
      or_ "Long Bitmap" (.bits 64 64)]]]

/-- The IEs of the messages that are this element. -/
def iabStcInfoIePlaces : ElementPlaces := { ends := [["IAB STC Info"]], shape := .listed "IAB STC-Info List" }

/-- What the sender says by the element of 9.3.1.109. -/
def iabStcInfoIeMeanings : List MessageMeaning := [
    { ie := ["IAB STC-Info List"], written := .any, fact := "this is how a cell of an IAB-DU or of an IAB-donor-DU sends its SSBs; neighbour IAB-MTs find and measure it by this" },
    { ie := ["IAB STC-Info List", "SSB Frequency Info"], written := .any, fact := "this is the middle frequency of the SSB" },
    { ie := ["IAB STC-Info List", "SSB Subcarrier Spacing"], written := .any, fact := "this is the subcarrier spacing of the SSB" },
    { ie := ["IAB STC-Info List", "SSB Transmission Timing Offset"], written := .any, fact := "the sending of the SSB is shifted by this many half-frames" },
    { ie := ["IAB STC-Info List", "Short Bitmap"], written := .any, fact := "it is the SSB-ToMeasure of TS 38.331" },
    { ie := ["IAB STC-Info List", "Medium Bitmap"], written := .any, fact := "it is the SSB-ToMeasure of TS 38.331" },
    { ie := ["IAB STC-Info List", "Long Bitmap"], written := .any, fact := "it is the SSB-ToMeasure of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def iabStcInfoIeExample : ElementSent "IAB STC Info" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "IAB STC-Info List" [[num "SSB Frequency Info" 1, word "SSB Subcarrier Spacing" "kHz15", word "SSB Transmission Periodicity" "sf10", num "SSB Transmission Timing Offset" 1, word "Short Bitmap" "0000"]]]
  facts := [
    { what := "this is how a cell of an IAB-DU or of an IAB-donor-DU sends its SSBs; neighbour IAB-MTs find and measure it by this", ie := ["IAB STC-Info List"] },
    { what := "this is the middle frequency of the SSB", ie := ["IAB STC-Info List", "SSB Frequency Info"], place := [1] },
    { what := "this is the subcarrier spacing of the SSB", ie := ["IAB STC-Info List", "SSB Subcarrier Spacing"], place := [1] }]

/-! ## 9.3.1.230 RB Set Configuration -/

/-- The table of 9.3.1.230. -/
def rbSetConfigurationIeTable : List Row := [
  must_ "Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120", "kHz240", "spare3", "spare2", "spare1"]),
  must_ "RB Set Size" (.words ["rb2", "rb4", "rb8", "rb16", "rb32", "rb64"]),
  must_ "Number of RB Sets" (.integer [(1, 8)])]

/-- The IEs of the messages that are this element. -/
def rbSetConfigurationIePlaces : ElementPlaces := { ends := [["RB Set Configuration"]] }

/-- What the sender says by the element of 9.3.1.230. -/
def rbSetConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the configuration of the RB sets" },
    { ie := ["Subcarrier Spacing"], written := .any, fact := "the configuration of the RB sets refers to this subcarrier spacing" },
    { ie := ["RB Set Size"], written := .any, fact := "each RB set has this many PRBs; if the RB sets of the H/S/NA resource configuration of the IAB-DU leave RBs of the carrier over, these count for the last RB set" },
    { ie := ["Number of RB Sets"], written := .any, fact := "this many RB sets are configured, one after the other without overlap; the first begins at the lowest common RB, in the subcarrier spacing of this IE, that overlaps the lowest usable RB of all the carriers of the NR Carrier List of the IAB-DU cell, or at Point A of the cell if that list is not given" }]

/-- What the receiver does with the element of 9.3.1.230, or with these IEs of it. -/
def rbSetConfigurationIeDuties : List ReceiverDuty := [
    { ie := [], deed := "applies the IE though the gNB-DU is not an IAB-DU", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def rbSetConfigurationIeExample : ElementSent "RB Set Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Subcarrier Spacing" "kHz15", word "RB Set Size" "rb2", num "Number of RB Sets" 1]
  facts := [
    { what := "this is the configuration of the RB sets" },
    { what := "the configuration of the RB sets refers to this subcarrier spacing", ie := ["Subcarrier Spacing"] },
    { what := "each RB set has this many PRBs; if the RB sets of the H/S/NA resource configuration of the IAB-DU leave RBs of the carrier over, these count for the last RB set", ie := ["RB Set Size"] }]

/-! ## 9.3.1.279 IAB-DU Cell Resource Configuration-Mode-Info -/

/-- The table of 9.3.1.279. -/
def iabDuCellResourceConfigurationModeInfoIeTable : List Row := [
  .choice "IAB-DU Cell Resource Configuration-Mode-Info" .mandatory none [
    .group "FDD" .alternative none [
      .group "FDD Info" .mandatory none [
        must_ "gNB-DU Cell Resource Configuration-FDD-UL" (.elsewhere "38.473 9.3.1.107"),
        must_ "gNB-DU Cell Resource Configuration-FDD-DL" (.elsewhere "38.473 9.3.1.107"),
        may_ "UL Frequency Info" (.elsewhere "38.473 9.3.1.17") (some .reject),
        may_ "UL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15") (some .reject),
        may_ "UL Carrier List" (.elsewhere "38.473 9.3.1.137") (some .reject),
        may_ "DL Frequency Info" (.elsewhere "38.473 9.3.1.17") (some .reject),
        may_ "DL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15") (some .reject),
        may_ "DL Carrier List" (.elsewhere "38.473 9.3.1.137") (some .reject)]],
    .group "TDD" .alternative none [
      .group "TDD Info" .mandatory none [
        must_ "gNB-DU Cell Resource Configuration-TDD" (.elsewhere "38.473 9.3.1.107"),
        may_ "NR Frequency Info" (.elsewhere "38.473 9.3.1.17") (some .reject),
        may_ "Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15") (some .reject),
        may_ "Carrier List" (.elsewhere "38.473 9.3.1.137") (some .reject)]]]]

/-- The IEs of the messages that are this element. -/
def iabDuCellResourceConfigurationModeInfoIePlaces : ElementPlaces := { ends := [["IAB-DU Cell Resource Configuration-Mode-Info"]] }

/-- What the sender says by the element of 9.3.1.279. -/
def iabDuCellResourceConfigurationModeInfoIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the resources of the cell of the IAB-DU, for FDD or for TDD" },
    { ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-UL"], written := .any, fact := "it is the FDD UL resource configuration of the cell of the gNB-DU" },
    { ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-DL"], written := .any, fact := "it is the FDD DL resource configuration of the cell of the gNB-DU" },
    { ie := ["TDD", "TDD Info", "gNB-DU Cell Resource Configuration-TDD"], written := .any, fact := "it is the TDD resource configuration of the cell of the gNB-DU" }]

/-- What the receiver does with the element of 9.3.1.279, or with these IEs of it. -/
def iabDuCellResourceConfigurationModeInfoIeDuties : List ReceiverDuty := [
    { ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-UL"], deed := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", yes := false },
    { ie := ["FDD", "FDD Info", "UL Transmission Bandwidth"], deed := "uses the IE", when := (.has "UL Carrier List"), yes := false },
    { ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-DL"], deed := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", yes := false },
    { ie := ["FDD", "FDD Info", "DL Transmission Bandwidth"], deed := "uses the IE", when := (.has "DL Carrier List"), yes := false },
    { ie := ["TDD", "TDD Info", "gNB-DU Cell Resource Configuration-TDD"], deed := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", yes := false },
    { ie := ["TDD", "TDD Info", "Transmission Bandwidth"], deed := "uses the IE", when := (.has "Carrier List"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def iabDuCellResourceConfigurationModeInfoIeExample : ElementSent "IAB-DU Cell Resource Configuration-Mode-Info" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "FDD" [group "FDD Info" [num "gNB-DU Cell Resource Configuration-FDD-UL" 7, num "gNB-DU Cell Resource Configuration-FDD-DL" 7, num "UL Transmission Bandwidth" 7, list "UL Carrier List" [[word "NR SCS" "scs15", num "Offset to Carrier" 1, num "Carrier Bandwidth" 1]], num "DL Transmission Bandwidth" 7, list "DL Carrier List" [[word "NR SCS" "scs15", num "Offset to Carrier" 1, num "Carrier Bandwidth" 1]]]]]
  criticality := [("FDD > FDD Info > UL Frequency Info", .reject), ("FDD > FDD Info > UL Transmission Bandwidth", .reject)]
  facts := [
    { what := "it is about the resources of the cell of the IAB-DU, for FDD or for TDD" },
    { what := "it is the FDD UL resource configuration of the cell of the gNB-DU", ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-UL"] },
    { what := "it is the FDD DL resource configuration of the cell of the gNB-DU", ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-DL"] }]

end FiveG.F1ap
