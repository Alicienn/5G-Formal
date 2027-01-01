import FiveG.F1ap.Elements

/-! F1AP, TRPs and their PRS: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.176 TRP Information -/

/-- The table of 9.3.1.176. -/
def trpInformationIeTable : List Row := [
  must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
  .list "TRP Information Type Response List" .mandatory none "TRP Information Type Response Item" none 1 64 [
    .choice "TRP Information Type Response Item" .mandatory none [
      or_ "NR PCI" (.integer [(0, 1007)]),
      or_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
      or_ "NR ARFCN" (.integer [(0, 3279165)]),
      or_ "PRS Configuration" (.elsewhere "38.473 9.3.1.177"),
      or_ "SSB Information" (.elsewhere "38.473 9.3.1.202"),
      or_ "SFN Initialisation Time" (.elsewhere "38.473 9.3.1.183"),
      or_ "Spatial Direction Information" (.elsewhere "38.473 9.3.1.179"),
      or_ "Geographical Coordinates" (.elsewhere "38.473 9.3.1.184"),
      or_ "TRP Type" (.words ["prs-only-tp", "srs-only-rp", "tp", "rp", "trp", "mobile-trp"]) (some .reject),
      or_ "On-demand PRS TRP Information" (.elsewhere "38.473 9.3.1.240") (some .reject),
      or_ "TRP Tx TEG Association" (.elsewhere "38.473 9.3.1.252") (some .reject),
      .group "TRP Beam Antenna" .alternative (some .reject) [
        must_ "TRP Beam Antenna Information" (.elsewhere "38.473 9.3.1.256")],
      .group "Mobile TRP Location" .alternative none [
        must_ "Mobile TRP Location Information" (.elsewhere "38.473 9.3.1.304") (some .ignore)]]],
  if_ "Mobile IAB-MT UE ID" (.octets none) (some .reject)]

/-- The IEs of the messages that are this element. -/
def trpInformationIePlaces : ElementPlaces := { ends := [["TRP Information"]] }

/-- When these IEs of 9.3.1.176 are there. -/
def trpInformationIeConditions : List PresenceCondition := [
    { ie := ["Mobile IAB-MT UE ID"], when := (.inside "TRP Information Type Response List" (.is "TRP Type" ["mobile-trp"])) }]

/-- What the sender says by the element of 9.3.1.176. -/
def trpInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about one TRP of a gNB-DU" },
    { ie := ["TRP Information Type Response List", "NR PCI"], written := .any, fact := "this is the NR physical cell ID" },
    { ie := ["Mobile IAB-MT UE ID"], written := .any, fact := "it is the UE ID of the IAB-MT that goes with the mobile TRP, with the GPSI of TS 29.571" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpInformationIeExample : ElementSent "TRP Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "TRP ID" 1, list "TRP Information Type Response List" [[num "NR PCI" 1]]]
  criticality := [("TRP Information Type Response List > TRP Type", .reject), ("TRP Information Type Response List > On-demand PRS TRP Information", .reject)]
  facts := [
    { what := "it is about one TRP of a gNB-DU" },
    { what := "this is the NR physical cell ID", ie := ["TRP Information Type Response List", "NR PCI"], place := [1] }]

/-! ## 9.3.1.177 PRS Configuration -/

/-- The table of 9.3.1.177. -/
def prsConfigurationIeTable : List Row := [
  .list "PRS Resource Set List" .mandatory none "" none 1 8 [
    must_ "PRS Resource Set ID" (.integer [(0, 7)]),
    must_ "Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120"]),
    must_ "PRS bandwidth" (.integer [(1, 63)]),
    must_ "Start PRB" (.integer [(0, 2176)]),
    must_ "Point A" (.integer [(0, 3279165)]),
    must_ "Comb Size" (.words ["2", "4", "6", "12"]),
    must_ "CP Type" (.words ["normal", "extended"]),
    must_ "Resource Set Periodicity" (.words ["4", "5", "8", "10", "16", "20", "32", "40", "64", "80", "160", "320", "640", "1280", "2560", "5120", "10240", "20480", "40960", "81920", "128", "256", "512"]),
    must_ "Resource Set Slot Offset" (.integer [(0, 81919)]),
    must_ "Resource Repetition Factor" (.words ["rf1", "rf2", "rf4", "rf6", "rf8", "rf16", "rf32"]),
    must_ "Resource Time Gap" (.words ["tg1", "tg2", "tg4", "tg8", "tg16", "tg32"]),
    must_ "Resource Number of Symbols" (.words ["n2", "n4", "n6", "n12", "n1"]),
    .group "PRS Muting" .optional none [
      .group "Option1" .optional none [
        must_ "Muting Pattern" (.elsewhere "38.473 9.3.1.178"),
        must_ "Muting Bit Repetition Factor" (.words ["rf1", "rf2", "rf4", "rf8"])],
      .group "Option2" .optional none [
        must_ "Muting Pattern" (.elsewhere "38.473 9.3.1.178")]],
    must_ "PRS Resource Transmit Power" (.integer [(-60, 50)]),
    .list "PRS Resource List" .mandatory none "" none 1 64 [
      must_ "PRS Resource ID" (.integer [(0, 63)]),
      must_ "Sequence ID" (.integer [(0, 4095)]),
      must_ "RE Offset" (.integer [(0, 11)]),
      must_ "Resource Slot Offset" (.integer [(0, 511)]),
      must_ "Resource Symbol Offset" (.integer [(0, 12)]),
      .choice "QCL Info" .optional none [
        .group "SSB" .alternative none [
          must_ "PCI" (.integer [(0, 1007)]),
          may_ "SSB Index" (.integer [(0, 63)])],
        .group "DL-PRS" .alternative none [
          must_ "QCL Source PRS Resource Set ID" (.integer [(0, 7)]),
          may_ "QCL Source PRS Resource ID" (.integer [(0, 63)])]],
      may_ "Extended Resource Symbol Offset" (.integer [(0, 13)]) (some .ignore)]],
  may_ "Aggregated PRS Resource Set List" (.elsewhere "38.473 9.3.1.338") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def prsConfigurationIePlaces : ElementPlaces := { ends := [["PRS Configuration"]] }

/-- What the sender says by the element of 9.3.1.177. -/
def prsConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the DL PRS configuration of the TRP" },
    { ie := ["PRS Resource Set List", "PRS bandwidth"], written := .any, fact := "the bandwidth is 20 PRBs and 4 more for each unit: 24 for 1, 28 for 2, and 272 for 63" },
    { ie := ["PRS Resource Set List", "Start PRB"], written := .any, fact := "it is the first PRB, counted from Point A" },
    { ie := ["PRS Resource Set List", "Point A"], written := .any, fact := "it is an NR ARFCN" },
    { ie := ["PRS Resource Set List", "Resource Set Periodicity"], written := .any, fact := "it is in slots" },
    { ie := ["PRS Resource Set List", "PRS Muting", "Option1", "Muting Pattern"], written := .any, fact := "it mutes the whole PRS resource set within a period" },
    { ie := ["PRS Resource Set List", "PRS Muting", "Option2", "Muting Pattern"], written := .any, fact := "it mutes the chosen repetition of the resource set within the period" },
    { ie := ["PRS Resource Set List", "PRS Resource List"], written := .any, fact := "these are the NR-DL-PRS-Resource-r16 of TS 37.355" },
    { ie := ["PRS Resource Set List", "PRS Resource List", "DL-PRS", "QCL Source PRS Resource ID"], written := .nothing, fact := "the QCL source has the same PRS resource ID as this PRS resource" }]

/-- What the receiver does with the element of 9.3.1.177, or with these IEs of it. -/
def prsConfigurationIeDuties : List ReceiverDuty := [
    { ie := ["PRS Resource Set List", "PRS Resource List", "Resource Symbol Offset"], deed := "uses the IE", when := (.has "Extended Resource Symbol Offset"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def prsConfigurationIeExample : ElementSent "PRS Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "PRS Resource Set List" [[num "PRS Resource Set ID" 1, word "Subcarrier Spacing" "kHz15", num "PRS bandwidth" 1, num "Start PRB" 1, num "Point A" 1, word "Comb Size" "2", word "CP Type" "normal", word "Resource Set Periodicity" "4", num "Resource Set Slot Offset" 1, word "Resource Repetition Factor" "rf1", word "Resource Time Gap" "tg1", word "Resource Number of Symbols" "n2", below "PRS Resource Transmit Power" 60, list "PRS Resource List" [[num "PRS Resource ID" 1, num "Sequence ID" 1, num "RE Offset" 1, num "Resource Slot Offset" 1, num "Resource Symbol Offset" 1, num "Extended Resource Symbol Offset" 1]]]]]
  criticality := [("PRS Resource Set List > PRS Resource List > Extended Resource Symbol Offset", .ignore), ("Aggregated PRS Resource Set List", .ignore)]
  facts := [
    { what := "this is the DL PRS configuration of the TRP" },
    { what := "the bandwidth is 20 PRBs and 4 more for each unit: 24 for 1, 28 for 2, and 272 for 63", ie := ["PRS Resource Set List", "PRS bandwidth"], place := [1] },
    { what := "it is the first PRB, counted from Point A", ie := ["PRS Resource Set List", "Start PRB"], place := [1] }]

/-! ## 9.3.1.178 DL-PRS Muting Pattern -/

/-- The table of 9.3.1.178. -/
def dlPrsMutingPatternIeTable : List Row := [
  .choice "DL-PRS Muting Pattern" .mandatory none [
    or_ "Two" (.bits 2 2),
    or_ "Four" (.bits 4 4),
    or_ "Six" (.bits 6 6),
    or_ "Eight" (.bits 8 8),
    or_ "Sixteen" (.bits 16 16),
    or_ "Thirty-two" (.bits 32 32)]]

/-- The IEs of the messages that are this element. -/
def dlPrsMutingPatternIePlaces : ElementPlaces := { ends := [["Muting Pattern"]] }

/-- What the sender says by the element of 9.3.1.178. -/
def dlPrsMutingPatternIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the muting pattern of the DL-PRS" }]

/-- An example of this element, with what the sender of the message knows. -/
def dlPrsMutingPatternIeExample : ElementSent "DL-PRS Muting Pattern" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Two" "00"]
  facts := [
    { what := "this is the muting pattern of the DL-PRS" }]

/-! ## 9.3.1.179 Spatial Direction Information -/

/-- The table of 9.3.1.179. The element is this row: the message writes it once, under its own name for it. -/
def spatialDirectionInformationIeTable : List Row := [
  must_ "NR-PRS Beam Information" (.elsewhere "38.473 9.3.1.198")]

/-- The IEs of the messages that are this element. -/
def spatialDirectionInformationIePlaces : ElementPlaces := { ends := [["Spatial Direction Information"]], shape := .single "NR-PRS Beam Information" }

/-- What the sender says by the element of 9.3.1.179. -/
def spatialDirectionInformationIeMeanings : List MessageMeaning := [
    { ie := ["NR-PRS Beam Information"], written := .any, fact := "these are the spatial directions of the DL-PRS resources of the TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def spatialDirectionInformationIeExample : ElementSent "Spatial Direction Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "NR-PRS Beam Information" 7]
  facts := [
    { what := "these are the spatial directions of the DL-PRS resources of the TRP", ie := ["NR-PRS Beam Information"] }]

/-! ## 9.3.1.235 Requested DL PRS Transmission Characteristics -/

/-- The table of 9.3.1.235. -/
def requestedDlPrsTransmissionCharacteristicsIeTable : List Row := [
  .list "Requested DL-PRS Resource Set List" .mandatory none "Requested DL-PRS Resource Set Item" none 1 8 [
    may_ "PRS bandwidth" (.integer [(1, 63)]),
    may_ "Comb Size" (.words ["2", "4", "6", "12"]),
    may_ "Resource Set Periodicity" (.words ["4", "5", "8", "10", "16", "20", "32", "40", "64", "80", "160", "320", "640", "1280", "2560", "5120", "10240", "20480", "40960", "81920", "128", "256", "512"]),
    may_ "Resource Repetition Factor" (.words ["rf1", "rf2", "rf4", "rf6", "rf8", "rf16", "rf32"]),
    may_ "Resource Number of Symbols" (.words ["n2", "n4", "n6", "n12", "n1"]),
    may_ "Requested DL-PRS Resource List" (.elsewhere "38.473 9.3.1.250"),
    may_ "Resource Set Start Time and Duration" (.elsewhere "38.473 9.3.1.236")],
  may_ "Number of Frequency Layers" (.integer [(1, 4)]),
  may_ "Start Time and Duration" (.elsewhere "38.473 9.3.1.236"),
  may_ "PRS Bandwidth Aggregation Request Information List" (.elsewhere "38.473 9.3.1.347") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def requestedDlPrsTransmissionCharacteristicsIePlaces : ElementPlaces := { ends := [["Requested DL PRS Transmission Characteristics"]] }

/-- What the sender says by the element of 9.3.1.235. -/
def requestedDlPrsTransmissionCharacteristicsIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-CU asks for the PRS to be sent with this configuration" },
    { ie := ["Requested DL-PRS Resource Set List", "PRS bandwidth"], written := .any, fact := "the bandwidth is 20 PRBs and 4 more for each unit: 24 for 1, 28 for 2, and 272 for 63" },
    { ie := ["Requested DL-PRS Resource Set List", "Resource Set Periodicity"], written := .any, fact := "it is in slots" }]

/-- What the receiver does with the element of 9.3.1.235, or with these IEs of it. -/
def requestedDlPrsTransmissionCharacteristicsIeDuties : List ReceiverDuty := [
    { ie := ["Requested DL-PRS Resource Set List", "Resource Set Start Time and Duration"], deed := "uses the IE", when := (.top (.has "Start Time and Duration")), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def requestedDlPrsTransmissionCharacteristicsIeExample : ElementSent "Requested DL PRS Transmission Characteristics" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Requested DL-PRS Resource Set List" [[num "PRS bandwidth" 1, word "Resource Set Periodicity" "4", num "Resource Set Start Time and Duration" 7]], num "Start Time and Duration" 7]
  criticality := [("PRS Bandwidth Aggregation Request Information List", .ignore)]
  facts := [
    { what := "the gNB-CU asks for the PRS to be sent with this configuration" },
    { what := "the bandwidth is 20 PRBs and 4 more for each unit: 24 for 1, 28 for 2, and 272 for 63", ie := ["Requested DL-PRS Resource Set List", "PRS bandwidth"], place := [1] },
    { what := "it is in slots", ie := ["Requested DL-PRS Resource Set List", "Resource Set Periodicity"], place := [1] }]

/-! ## 9.3.1.236 Start Time and Duration -/

/-- The table of 9.3.1.236. -/
def startTimeAndDurationIeTable : List Row := [
  may_ "Start Time" (.elsewhere "38.473 9.3.1.183"),
  may_ "Duration" (.integer [(0, 90060)])]

/-- The IEs of the messages that are this element. -/
def startTimeAndDurationIePlaces : ElementPlaces := { ends := [["Resource Set Start Time and Duration"], ["Start Time and Duration"]] }

/-- What the sender says by the element of 9.3.1.236. -/
def startTimeAndDurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is when the on-demand DL-PRS begins, how long it lasts, or both" },
    { ie := ["Duration"], written := .any, fact := "its unit is seconds" }]

/-- An example of this element, with what the sender of the message knows. -/
def startTimeAndDurationIeExample : ElementSent "Start Time and Duration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Duration" 1]
  facts := [
    { what := "this is when the on-demand DL-PRS begins, how long it lasts, or both" },
    { what := "its unit is seconds", ie := ["Duration"] }]

/-! ## 9.3.1.237 PRS Transmission Off Information -/

/-- The table of 9.3.1.237. -/
def prsTransmissionOffInformationIeTable : List Row := [
  .choice "level" .mandatory none [
    or_ "TRP level" .parts,
    .group "PRS resource set level" .alternative none [
      .list "PRS Resource Set List" .mandatory none "PRS Resource Set Item" none 1 8 [
        must_ "PRS Resource Set ID" (.integer [(0, 7)])]],
    .group "PRS resource level" .alternative none [
      .list "PRS Resource Set List" .mandatory none "PRS Resource Set Item" none 1 8 [
        must_ "PRS Resource Set ID" (.integer [(0, 7)]),
        .list "PRS Resource List" .mandatory none "PRS Resource Item" none 1 64 [
          must_ "PRS Resource ID" (.integer [(0, 63)])]]]]]

/-- The IEs of the messages that are this element. -/
def prsTransmissionOffInformationIePlaces : ElementPlaces := { ends := [["PRS Transmission Off Information"]] }

/-- What the sender says by the element of 9.3.1.237. -/
def prsTransmissionOffInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these PRS transmissions are to be turned off" }]

/-- An example of this element, with what the sender of the message knows. -/
def prsTransmissionOffInformationIeExample : ElementSent "PRS Transmission Off Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "TRP level" []]
  facts := [
    { what := "these PRS transmissions are to be turned off" }]

/-! ## 9.3.1.240 On-demand PRS TRP Information -/

/-- The table of 9.3.1.240. -/
def onDemandPrsTrpInformationIeTable : List Row := [
  must_ "On-demand PRS Request Allowed" (.bits 16 16),
  may_ "Allowed Resource Set Periodicity Values" (.bits 24 24),
  may_ "Allowed PRS Bandwidth Values" (.bits 64 64),
  may_ "Allowed Resource Repetition Factor Values" (.bits 8 8),
  may_ "Allowed Resource Number of Symbols Values" (.bits 8 8),
  may_ "Allowed Comb Size Values" (.bits 8 8)]

/-- The IEs of the messages that are this element. -/
def onDemandPrsTrpInformationIePlaces : ElementPlaces := { ends := [["On-demand PRS TRP Information"]] }

/-- What the sender says by the element of 9.3.1.240. -/
def onDemandPrsTrpInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the on-demand PRS of the TRP" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 1 true), fact := "Resource Set Periodicity may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 1 false), fact := "Resource Set Periodicity may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 2 true), fact := "PRS Bandwidth may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 2 false), fact := "PRS Bandwidth may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 3 true), fact := "Resource Repetition Factor may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 3 false), fact := "Resource Repetition Factor may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 4 true), fact := "Resource Number of Symbols may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 4 false), fact := "Resource Number of Symbols may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 5 true), fact := "Comb Size may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 5 false), fact := "Comb Size may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 6 true), fact := "Number of Frequency Layers may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 6 false), fact := "Number of Frequency Layers may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 7 true), fact := "Start Time and Duration may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 7 false), fact := "Start Time and Duration may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 8 true), fact := "Off Indication may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 8 false), fact := "Off Indication may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 9 true), fact := "QCL Information may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 9 false), fact := "QCL Information may be asked for, for the on-demand PRS", so := false },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 10 true), fact := "PRS Bandwidth Aggregation may be asked for, for the on-demand PRS" },
    { ie := ["On-demand PRS Request Allowed"], written := (.bit 10 false), fact := "PRS Bandwidth Aggregation may be asked for, for the on-demand PRS", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := .nothing, fact := "every value of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 1 true), fact := "the value 4 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 1 false), fact := "the value 4 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 2 true), fact := "the value 5 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 2 false), fact := "the value 5 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 3 true), fact := "the value 8 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 3 false), fact := "the value 8 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 4 true), fact := "the value 10 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 4 false), fact := "the value 10 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 5 true), fact := "the value 16 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 5 false), fact := "the value 16 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 6 true), fact := "the value 20 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 6 false), fact := "the value 20 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 7 true), fact := "the value 32 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 7 false), fact := "the value 32 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 8 true), fact := "the value 40 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 8 false), fact := "the value 40 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 9 true), fact := "the value 64 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 9 false), fact := "the value 64 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 10 true), fact := "the value 80 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 10 false), fact := "the value 80 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 11 true), fact := "the value 160 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 11 false), fact := "the value 160 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 12 true), fact := "the value 320 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 12 false), fact := "the value 320 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 13 true), fact := "the value 640 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 13 false), fact := "the value 640 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 14 true), fact := "the value 1280 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 14 false), fact := "the value 1280 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 15 true), fact := "the value 2560 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 15 false), fact := "the value 2560 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 16 true), fact := "the value 5120 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 16 false), fact := "the value 5120 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 17 true), fact := "the value 10240 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 17 false), fact := "the value 10240 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 18 true), fact := "the value 20480 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 18 false), fact := "the value 20480 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 19 true), fact := "the value 40960 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 19 false), fact := "the value 40960 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 20 true), fact := "the value 81920 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 20 false), fact := "the value 81920 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 21 true), fact := "the value 128 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 21 false), fact := "the value 128 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 22 true), fact := "the value 256 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 22 false), fact := "the value 256 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 23 true), fact := "the value 512 of the Resource Set Periodicity may be asked for" },
    { ie := ["Allowed Resource Set Periodicity Values"], written := (.bit 23 false), fact := "the value 512 of the Resource Set Periodicity may be asked for", so := false },
    { ie := ["Allowed PRS Bandwidth Values"], written := .nothing, fact := "every value of the PRS Bandwidth may be asked for" },
    { ie := ["Allowed PRS Bandwidth Values"], written := .any, fact := "its bit n, for n from 1 to 63, is 1 if the value n of the PRS Bandwidth of 9.3.1.235 may be asked for, and 0 if it may not" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := .nothing, fact := "every value of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 1 true), fact := "the value rf1 of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 1 false), fact := "the value rf1 of the Resource Repetition Factor may be asked for", so := false },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 2 true), fact := "the value rf2 of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 2 false), fact := "the value rf2 of the Resource Repetition Factor may be asked for", so := false },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 3 true), fact := "the value rf4 of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 3 false), fact := "the value rf4 of the Resource Repetition Factor may be asked for", so := false },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 4 true), fact := "the value rf6 of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 4 false), fact := "the value rf6 of the Resource Repetition Factor may be asked for", so := false },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 5 true), fact := "the value rf8 of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 5 false), fact := "the value rf8 of the Resource Repetition Factor may be asked for", so := false },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 6 true), fact := "the value rf16 of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 6 false), fact := "the value rf16 of the Resource Repetition Factor may be asked for", so := false },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 7 true), fact := "the value rf32 of the Resource Repetition Factor may be asked for" },
    { ie := ["Allowed Resource Repetition Factor Values"], written := (.bit 7 false), fact := "the value rf32 of the Resource Repetition Factor may be asked for", so := false },
    { ie := ["Allowed Resource Number of Symbols Values"], written := .nothing, fact := "every value of the Resource Number of Symbols may be asked for" },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 1 true), fact := "the value n2 of the Resource Number of Symbols may be asked for" },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 1 false), fact := "the value n2 of the Resource Number of Symbols may be asked for", so := false },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 2 true), fact := "the value n4 of the Resource Number of Symbols may be asked for" },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 2 false), fact := "the value n4 of the Resource Number of Symbols may be asked for", so := false },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 3 true), fact := "the value n6 of the Resource Number of Symbols may be asked for" },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 3 false), fact := "the value n6 of the Resource Number of Symbols may be asked for", so := false },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 4 true), fact := "the value n12 of the Resource Number of Symbols may be asked for" },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 4 false), fact := "the value n12 of the Resource Number of Symbols may be asked for", so := false },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 5 true), fact := "the value n1 of the Resource Number of Symbols may be asked for" },
    { ie := ["Allowed Resource Number of Symbols Values"], written := (.bit 5 false), fact := "the value n1 of the Resource Number of Symbols may be asked for", so := false },
    { ie := ["Allowed Comb Size Values"], written := .nothing, fact := "every value of the Comb Size may be asked for" },
    { ie := ["Allowed Comb Size Values"], written := (.bit 1 true), fact := "the value 2 of the Comb Size may be asked for" },
    { ie := ["Allowed Comb Size Values"], written := (.bit 1 false), fact := "the value 2 of the Comb Size may be asked for", so := false },
    { ie := ["Allowed Comb Size Values"], written := (.bit 2 true), fact := "the value 4 of the Comb Size may be asked for" },
    { ie := ["Allowed Comb Size Values"], written := (.bit 2 false), fact := "the value 4 of the Comb Size may be asked for", so := false },
    { ie := ["Allowed Comb Size Values"], written := (.bit 3 true), fact := "the value 6 of the Comb Size may be asked for" },
    { ie := ["Allowed Comb Size Values"], written := (.bit 3 false), fact := "the value 6 of the Comb Size may be asked for", so := false },
    { ie := ["Allowed Comb Size Values"], written := (.bit 4 true), fact := "the value 12 of the Comb Size may be asked for" },
    { ie := ["Allowed Comb Size Values"], written := (.bit 4 false), fact := "the value 12 of the Comb Size may be asked for", so := false }]

/-- What the receiver does with the element of 9.3.1.240, or with these IEs of it. -/
def onDemandPrsTrpInformationIeDuties : List ReceiverDuty := [
    { ie := ["Allowed Resource Set Periodicity Values"], deed := "applies the IE", when := (.not (.bit "On-demand PRS Request Allowed" 1)), yes := false },
    { ie := ["Allowed PRS Bandwidth Values"], deed := "applies the IE", when := (.not (.bit "On-demand PRS Request Allowed" 2)), yes := false },
    { ie := ["Allowed Resource Repetition Factor Values"], deed := "applies the IE", when := (.not (.bit "On-demand PRS Request Allowed" 3)), yes := false },
    { ie := ["Allowed Resource Number of Symbols Values"], deed := "applies the IE", when := (.not (.bit "On-demand PRS Request Allowed" 4)), yes := false },
    { ie := ["Allowed Comb Size Values"], deed := "applies the IE", when := (.not (.bit "On-demand PRS Request Allowed" 5)), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def onDemandPrsTrpInformationIeExample : ElementSent "On-demand PRS TRP Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "On-demand PRS Request Allowed" "0000000000000000", word "Allowed Resource Set Periodicity Values" "000000000000000000000000", word "Allowed PRS Bandwidth Values" "0000000000000000000000000000000000000000000000000000000000000000", word "Allowed Resource Repetition Factor Values" "00000000", word "Allowed Resource Number of Symbols Values" "00000000"]
  facts := [
    { what := "it is about the on-demand PRS of the TRP" },
    { what := "Resource Set Periodicity may be asked for, for the on-demand PRS", yes := false, ie := ["On-demand PRS Request Allowed"] },
    { what := "PRS Bandwidth may be asked for, for the on-demand PRS", yes := false, ie := ["On-demand PRS Request Allowed"] }]

/-! ## 9.3.1.250 Requested DL-PRS Resource List -/

/-- The table of 9.3.1.250. The element is this row: the message writes it once, under its own name for it. -/
def requestedDlPrsResourceListIeTable : List Row := [
  .list "Requested DL-PRS Resource List" .mandatory none "Requested DL-PRS Resource Item" none 1 64 [
    .choice "QCL Info" .optional none [
      .group "SSB" .alternative none [
        must_ "NR PCI" (.integer [(0, 1007)]),
        may_ "SSB Index" (.integer [(0, 63)])],
      .group "DL-PRS" .alternative none [
        must_ "QCL Source PRS Resource Set ID" (.integer [(0, 7)]),
        may_ "QCL Source PRS Resource ID" (.integer [(0, 63)])]]]]

/-- The IEs of the messages that are this element. -/
def requestedDlPrsResourceListIePlaces : ElementPlaces := { ends := [["Requested DL-PRS Resource List"]], shape := .listed "Requested DL-PRS Resource List" }

/-- What the sender says by the element of 9.3.1.250. -/
def requestedDlPrsResourceListIeMeanings : List MessageMeaning := [
    { ie := ["Requested DL-PRS Resource List"], written := .any, fact := "these DL-PRS resources are asked for, as the NR-DL-PRS-Resource-r16 of TS 37.355 has them" }]

/-- An example of this element, with what the sender of the message knows. -/
def requestedDlPrsResourceListIeExample : ElementSent "Requested DL-PRS Resource List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Requested DL-PRS Resource List" [[]]]
  facts := [
    { what := "these DL-PRS resources are asked for, as the NR-DL-PRS-Resource-r16 of TS 37.355 has them", ie := ["Requested DL-PRS Resource List"] }]

/-! ## 9.3.1.252 TRP Tx TEG Association -/

/-- The table of 9.3.1.252. The element is this row: the message writes it once, under its own name for it. -/
def trpTxTegAssociationIeTable : List Row := [
  .list "TRP TEG item" .mandatory none "" none 1 8 [
    must_ "TRP Tx TEG Information" (.elsewhere "38.473 9.3.1.281"),
    must_ "DL-PRS Resource Set ID" (.integer [(0, 7)]),
    .list "DL-PRS Resource ID List" .optional none "DL-PRS Resource ID Item" none 1 64 [
      must_ "DL-PRS Resource ID" (.integer [(0, 63)])]]]

/-- The IEs of the messages that are this element. -/
def trpTxTegAssociationIePlaces : ElementPlaces := { ends := [["TRP Tx TEG Association"]], shape := .listed "TRP TEG item" }

/-- What the sender says by the element of 9.3.1.252. -/
def trpTxTegAssociationIeMeanings : List MessageMeaning := [
    { ie := ["TRP TEG item"], written := .any, fact := "it is about the Tx TEGs of the TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpTxTegAssociationIeExample : ElementSent "TRP Tx TEG Association" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "TRP TEG item" [[num "TRP Tx TEG Information" 7, num "DL-PRS Resource Set ID" 1]]]
  facts := [
    { what := "it is about the Tx TEGs of the TRP", ie := ["TRP TEG item"] }]

/-! ## 9.3.1.253 TRP TEG Information -/

/-- The table of 9.3.1.253. -/
def trpTegInformationIeTable : List Row := [
  .choice "TRP TEG" .mandatory none [
    .group "RxTx TEG" .alternative none [
      must_ "TRP RxTx TEG Information" (.elsewhere "38.473 9.3.1.282"),
      may_ "TRP Tx TEG Information" (.elsewhere "38.473 9.3.1.281")],
    .group "Rx TEG" .alternative none [
      must_ "TRP Rx TEG Information" (.elsewhere "38.473 9.3.1.280"),
      must_ "TRP Tx TEG Information" (.elsewhere "38.473 9.3.1.281")]]]

/-- The IEs of the messages that are this element. -/
def trpTegInformationIePlaces : ElementPlaces := { ends := [["TRP TEG Information"]] }

/-- What the sender says by the element of 9.3.1.253. -/
def trpTegInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the TEGs of the TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpTegInformationIeExample : ElementSent "TRP TEG Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "RxTx TEG" [num "TRP RxTx TEG Information" 7]]
  facts := [
    { what := "it is about the TEGs of the TRP" }]

/-! ## 9.3.1.276 Timing Error Margin -/

/-- The table of 9.3.1.276. The element is this row: the message writes it once, under its own name for it. -/
def timingErrorMarginIeTable : List Row := [
  must_ "Timing Error Margin" (.words ["Tc0", "Tc2", "Tc4", "Tc6", "Tc8", "Tc12", "Tc16", "Tc20", "Tc24", "Tc32", "Tc40", "Tc48", "Tc56", "Tc64", "Tc72", "Tc80"])]

/-- The IEs of the messages that are this element. -/
def timingErrorMarginIePlaces : ElementPlaces := { ends := [["TRP Rx Timing Error Margin"], ["TRP Tx Timing Error Margin"]], shape := .single "Timing Error Margin" }

/-- What the sender says by the element of 9.3.1.276. -/
def timingErrorMarginIeMeanings : List MessageMeaning := [
    { ie := ["Timing Error Margin"], written := .any, fact := "this is the timing error margin of the TRP Rx TEG or of the TRP Tx TEG" }]

/-- An example of this element, with what the sender of the message knows. -/
def timingErrorMarginIeExample : ElementSent "Timing Error Margin" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Timing Error Margin" "Tc0"]
  facts := [
    { what := "this is the timing error margin of the TRP Rx TEG or of the TRP Tx TEG", ie := ["Timing Error Margin"] }]

/-! ## 9.3.1.280 TRP Rx TEG Information -/

/-- The table of 9.3.1.280. -/
def trpRxTegInformationIeTable : List Row := [
  must_ "TRP Rx TEG ID" (.integer [(0, 31)]),
  must_ "TRP Rx Timing Error Margin" (.elsewhere "38.473 9.3.1.276")]

/-- The IEs of the messages that are this element. -/
def trpRxTegInformationIePlaces : ElementPlaces := { ends := [["TRP Rx TEG Information"]] }

/-- What the sender says by the element of 9.3.1.280. -/
def trpRxTegInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the Rx TEG of the TRP" },
    { ie := ["TRP Rx Timing Error Margin"], written := .any, fact := "it is the timing error margin of the TEG of this TRP Rx TEG ID" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpRxTegInformationIeExample : ElementSent "TRP Rx TEG Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "TRP Rx TEG ID" 1, word "TRP Rx Timing Error Margin" "Tc0"]
  facts := [
    { what := "it is about the Rx TEG of the TRP" },
    { what := "it is the timing error margin of the TEG of this TRP Rx TEG ID", ie := ["TRP Rx Timing Error Margin"] }]

/-! ## 9.3.1.281 TRP Tx TEG Information -/

/-- The table of 9.3.1.281. -/
def trpTxTegInformationIeTable : List Row := [
  must_ "TRP Tx TEG ID" (.integer [(0, 7)]),
  must_ "TRP Tx Timing Error Margin" (.elsewhere "38.473 9.3.1.276")]

/-- The IEs of the messages that are this element. -/
def trpTxTegInformationIePlaces : ElementPlaces := { ends := [["TRP Tx TEG Information"]] }

/-- What the sender says by the element of 9.3.1.281. -/
def trpTxTegInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the Tx TEG of the TRP" },
    { ie := ["TRP Tx Timing Error Margin"], written := .any, fact := "it is the timing error margin of the TEG of this TRP Tx TEG ID" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpTxTegInformationIeExample : ElementSent "TRP Tx TEG Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "TRP Tx TEG ID" 1, word "TRP Tx Timing Error Margin" "Tc0"]
  facts := [
    { what := "it is about the Tx TEG of the TRP" },
    { what := "it is the timing error margin of the TEG of this TRP Tx TEG ID", ie := ["TRP Tx Timing Error Margin"] }]

/-! ## 9.3.1.282 TRP RxTx TEG Information -/

/-- The table of 9.3.1.282. -/
def trpRxtxTegInformationIeTable : List Row := [
  must_ "TRP RxTx TEG ID" (.integer [(0, 255)]),
  must_ "TRP RxTx Timing Error Margin" (.words ["Tc0dot5", "Tc1", "Tc2", "Tc4", "Tc8", "Tc12", "Tc16", "Tc20", "Tc24", "Tc32", "Tc40", "Tc48", "Tc64", "Tc80", "Tc96", "Tc128"])]

/-- The IEs of the messages that are this element. -/
def trpRxtxTegInformationIePlaces : ElementPlaces := { ends := [["TRP RxTx TEG Information"]] }

/-- What the sender says by the element of 9.3.1.282. -/
def trpRxtxTegInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the RxTx TEG of the TRP" },
    { ie := ["TRP RxTx Timing Error Margin"], written := .any, fact := "it is the timing error margin of the TEG of this TRP RxTx TEG ID" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpRxtxTegInformationIeExample : ElementSent "TRP RxTx TEG Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "TRP RxTx TEG ID" 1, word "TRP RxTx Timing Error Margin" "Tc0dot5"]
  facts := [
    { what := "it is about the RxTx TEG of the TRP" },
    { what := "it is the timing error margin of the TEG of this TRP RxTx TEG ID", ie := ["TRP RxTx Timing Error Margin"] }]

/-! ## 9.3.1.338 Aggregated PRS Resource Set List -/

/-- The table of 9.3.1.338. The element is this row: the message writes it once, under its own name for it. -/
def aggregatedPrsResourceSetListIeTable : List Row := [
  .list "Aggregated PRS Resource Set Item" .mandatory none "" none 1 2 [
    .list "DL-PRS Resource Set List" .mandatory none "DL-PRS Resource Set Item" none 1 3 [
      must_ "DL-PRS Resource Set Index" (.integer [(1, 8)])]]]

/-- The IEs of the messages that are this element. -/
def aggregatedPrsResourceSetListIePlaces : ElementPlaces := { ends := [["Aggregated PRS Resource Set List"]], shape := .listed "Aggregated PRS Resource Set Item" }

/-- What the sender says by the element of 9.3.1.338. -/
def aggregatedPrsResourceSetListIeMeanings : List MessageMeaning := [
    { ie := ["Aggregated PRS Resource Set Item"], written := .any, fact := "these are the aggregated PRS resource sets" },
    { ie := ["Aggregated PRS Resource Set Item", "DL-PRS Resource Set List", "DL-PRS Resource Set Index"], written := .any, fact := "it is the place, counted from 1, of an item in the PRS Resource Set List of the PRS Configuration; the PRS resource sets named in one list are linked for the aggregation of DL-PRS bandwidth" }]

/-- An example of this element, with what the sender of the message knows. -/
def aggregatedPrsResourceSetListIeExample : ElementSent "Aggregated PRS Resource Set List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Aggregated PRS Resource Set Item" [[list "DL-PRS Resource Set List" [[num "DL-PRS Resource Set Index" 1]]]]]
  facts := [
    { what := "these are the aggregated PRS resource sets", ie := ["Aggregated PRS Resource Set Item"] },
    { what := "it is the place, counted from 1, of an item in the PRS Resource Set List of the PRS Configuration; the PRS resource sets named in one list are linked for the aggregation of DL-PRS bandwidth", ie := ["Aggregated PRS Resource Set Item", "DL-PRS Resource Set List", "DL-PRS Resource Set Index"], place := [1, 1] }]

/-! ## 9.3.1.347 PRS Bandwidth Aggregation Request Information List -/

/-- The table of 9.3.1.347. The element is this row: the message writes it once, under its own name for it. -/
def prsBandwidthAggregationRequestInformationListIeTable : List Row := [
  .list "PRS Bandwidth Aggregation Request Information List" .mandatory none "PRS Bandwidth Aggregation Request Information Item" none 1 2 [
    .list "DL-PRS Bandwidth Aggregation Request Information List" .mandatory none "DL-PRS Bandwidth Aggregation Request Information Item" none 2 3 [
      must_ "Requested DL-PRS Resource Set Index" (.integer [(1, 8)])]]]

/-- The IEs of the messages that are this element. -/
def prsBandwidthAggregationRequestInformationListIePlaces : ElementPlaces := { ends := [["PRS Bandwidth Aggregation Request Information List"]], shape := .listed "PRS Bandwidth Aggregation Request Information List" }

/-- What the sender says by the element of 9.3.1.347. -/
def prsBandwidthAggregationRequestInformationListIeMeanings : List MessageMeaning := [
    { ie := ["PRS Bandwidth Aggregation Request Information List"], written := .any, fact := "this configuration of aggregated DL-PRS is asked for" },
    { ie := ["PRS Bandwidth Aggregation Request Information List", "DL-PRS Bandwidth Aggregation Request Information List", "Requested DL-PRS Resource Set Index"], written := .any, fact := "it is the place, counted from 1, of an item in the Requested DL-PRS Resource Set List of the Requested DL PRS Transmission Characteristics; that set is asked for in the aggregation" }]

/-- An example of this element, with what the sender of the message knows. -/
def prsBandwidthAggregationRequestInformationListIeExample : ElementSent "PRS Bandwidth Aggregation Request Information List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "PRS Bandwidth Aggregation Request Information List" [[list "DL-PRS Bandwidth Aggregation Request Information List" [[num "Requested DL-PRS Resource Set Index" 1], [num "Requested DL-PRS Resource Set Index" 1]]]]]
  facts := [
    { what := "this configuration of aggregated DL-PRS is asked for", ie := ["PRS Bandwidth Aggregation Request Information List"] },
    { what := "it is the place, counted from 1, of an item in the Requested DL-PRS Resource Set List of the Requested DL PRS Transmission Characteristics; that set is asked for in the aggregation", ie := ["PRS Bandwidth Aggregation Request Information List", "DL-PRS Bandwidth Aggregation Request Information List", "Requested DL-PRS Resource Set Index"], place := [1, 1] }]

end FiveG.F1ap
