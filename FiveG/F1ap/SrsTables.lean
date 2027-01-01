import FiveG.F1ap.Elements

/-! F1AP, SRS for positioning: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.175 Requested SRS Transmission Characteristics -/

/-- The table of 9.3.1.175. -/
def requestedSrsTransmissionCharacteristicsIeTable : List Row := [
  if_ "Number Of Periodic Transmissions" (.integer [(0, 500)]),
  must_ "Resource Type" (.words ["periodic", "semi-persistent", "aperiodic"]),
  .choice "Bandwidth SRS" .mandatory none [
    .group "FR1" .alternative none [
      must_ "FR1 Bandwidth" (.words ["5", "10", "20", "40", "50", "80", "100", "160", "200", "15", "25", "30", "60", "35", "45", "70", "90"])],
    .group "FR2" .alternative none [
      must_ "FR2 Bandwidth" (.words ["50", "100", "200", "400", "800", "1600", "2000", "600"])]],
  .list "SRS Resource Set List" .optional none "SRS Resource Set Item" none 1 16 [
    may_ "Number of SRS Resources Per Set" (.integer [(1, 16)]),
    .list "Periodicity List" .optional none "Periodicity List Item" none 1 16 [
      must_ "PeriodicitySRS" (.words ["0.125", "0.25", "0.5", "0.625", "1", "1.25", "2", "2.5", "4", "5", "8", "10", "16", "20", "32", "40", "64", "80", "160", "320", "640", "1280", "2560", "5120", "10240"])],
    may_ "Spatial Relation Information" (.elsewhere "38.473 9.3.1.181"),
    may_ "Pathloss Reference Information" (.elsewhere "38.473 9.3.1.201"),
    may_ "Spatial Relation Information per SRS Resource" (.elsewhere "38.473 9.3.1.210") (some .ignore)],
  may_ "SSB Information" (.elsewhere "38.473 9.3.1.202"),
  may_ "SRS Frequency" (.integer [(0, 3279165)]) (some .ignore),
  may_ "Bandwidth Aggregation Request Indication" (.words ["true"]) (some .ignore),
  may_ "Positioning Validity Area Cell List" (.elsewhere "38.473 9.3.1.336") (some .ignore),
  may_ "Validity Area specific SRS Information" (.elsewhere "38.473 9.3.1.339") (some .ignore),
  may_ "Validity Area Specific SRS Information Extended" (.elsewhere "38.473 9.3.1.351") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def requestedSrsTransmissionCharacteristicsIePlaces : ElementPlaces := { ends := [["Requested SRS Transmission Characteristics"], ["SRS Information"]] }

/-- When these IEs of 9.3.1.175 are there. -/
def requestedSrsTransmissionCharacteristicsIeConditions : List PresenceCondition := [
    { ie := ["Number Of Periodic Transmissions"], when := (.is "Resource Type" ["periodic"]) }]

/-- What the sender says by the element of 9.3.1.175. -/
def requestedSrsTransmissionCharacteristicsIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the SRS configuration asked for, for positioning the UE" },
    { ie := ["Number Of Periodic Transmissions"], written := .any, fact := "this many periodic SRS transmissions are asked for" },
    { ie := ["Number Of Periodic Transmissions"], written := (.number 0), fact := "SRS transmissions without end are asked for" },
    { ie := ["SRS Resource Set List", "Number of SRS Resources Per Set"], written := .any, fact := "each resource set for SRS transmission has this many SRS resources" },
    { ie := ["SRS Resource Set List", "Periodicity List", "PeriodicitySRS"], written := .any, fact := "it is in ms" },
    { ie := ["SRS Frequency"], written := .any, fact := "it is the carrier frequency of the SRS transmission bandwidth, as an NR ARFCN" }]

/-- What the receiver does with the element of 9.3.1.175, or with these IEs of it. -/
def requestedSrsTransmissionCharacteristicsIeDuties : List ReceiverDuty := [
    { ie := ["SRS Resource Set List", "Spatial Relation Information"], deed := "uses the IE", when := (.has "Spatial Relation Information per SRS Resource"), yes := false },
    { ie := ["Validity Area specific SRS Information"], deed := "uses the IE", when := (.has "Validity Area Specific SRS Information Extended"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def requestedSrsTransmissionCharacteristicsIeExample : ElementSent "Requested SRS Transmission Characteristics" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Number Of Periodic Transmissions" 0, word "Resource Type" "periodic", group "FR1" [word "FR1 Bandwidth" "5"], list "SRS Resource Set List" [[list "Spatial Relation Information" [[group "NZP CSI-RS" [num "NZP CSI-RS Resource ID" 1]]], list "Spatial Relation Information per SRS Resource" [[group "NZP CSI-RS" [num "NZP CSI-RS Resource ID" 1]]]]], num "Validity Area specific SRS Information" 7, num "Validity Area Specific SRS Information Extended" 7]
  criticality := [("SRS Resource Set List > Spatial Relation Information per SRS Resource", .ignore), ("SRS Frequency", .ignore)]
  facts := [
    { what := "this is the SRS configuration asked for, for positioning the UE" },
    { what := "this many periodic SRS transmissions are asked for", ie := ["Number Of Periodic Transmissions"] },
    { what := "SRS transmissions without end are asked for", ie := ["Number Of Periodic Transmissions"] }]

/-! ## 9.3.1.180 SRS Resource Set ID -/

/-- The table of 9.3.1.180. The element is this row: the message writes it once, under its own name for it. -/
def srsResourceSetIdIeTable : List Row := [
  must_ "SRS Resource Set ID" (.integer [(0, 15)])]

/-- The IEs of the messages that are this element. -/
def srsResourceSetIdIePlaces : ElementPlaces := { ends := [["Area-specific Semi-persistent SRS Positioning Information", "SRS Resource Set ID"], ["Semi-persistent", "SRS Resource Set ID"], ["SRS Resource Set ID deactivation", "SRS Resource Set ID"]], shape := .single "SRS Resource Set ID" }

/-- What the sender says by the element of 9.3.1.180. -/
def srsResourceSetIdIeMeanings : List MessageMeaning := [
    { ie := ["SRS Resource Set ID"], written := .any, fact := "it is a resource set of the UE for UL SRS transmission, as TS 38.331 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def srsResourceSetIdIeExample : ElementSent "SRS Resource Set ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "SRS Resource Set ID" 1]
  facts := [
    { what := "it is a resource set of the UE for UL SRS transmission, as TS 38.331 has it", ie := ["SRS Resource Set ID"] }]

/-! ## 9.3.1.181 Spatial Relation Information -/

/-- The table of 9.3.1.181. The element is this row: the message writes it once, under its own name for it. -/
def spatialRelationInformationIeTable : List Row := [
  .list "Spatial Relation for Resource ID" .mandatory none "Spatial Relation for Resource ID Item" none 1 64 [
    .choice "Reference Signal" .mandatory none [
      .group "NZP CSI-RS" .alternative none [
        must_ "NZP CSI-RS Resource ID" (.integer [(0, 191)])],
      .group "SSB" .alternative none [
        must_ "PCI" (.integer [(0, 1007)]),
        may_ "SSB Index" (.integer [(0, 63)])],
      .group "SRS" .alternative none [
        must_ "SRS Resource ID" (.integer [(0, 63)])],
      .group "Positioning SRS" .alternative none [
        must_ "Positioning SRS Resource ID" (.integer [(0, 63)])],
      .group "DL-PRS" .alternative none [
        must_ "DL-PRS ID" (.integer [(0, 255)]),
        must_ "DL-PRS Resource Set ID" (.integer [(0, 7)]),
        may_ "DL PRS Resource ID" (.integer [(0, 63)])]]]]

/-- The IEs of the messages that are this element. -/
def spatialRelationInformationIePlaces : ElementPlaces := { ends := [["Spatial Relation Information"], ["SRS Spatial Relation"]], shape := .listed "Spatial Relation for Resource ID" }

/-- What the sender says by the element of 9.3.1.181. -/
def spatialRelationInformationIeMeanings : List MessageMeaning := [
    { ie := ["Spatial Relation for Resource ID"], written := .any, fact := "it is a spatial relation for the UE to send the UL SRS, as TS 38.321 and TS 38.331 have it" }]

/-- An example of this element, with what the sender of the message knows. -/
def spatialRelationInformationIeExample : ElementSent "Spatial Relation Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Spatial Relation for Resource ID" [[group "NZP CSI-RS" [num "NZP CSI-RS Resource ID" 1]]]]
  facts := [
    { what := "it is a spatial relation for the UE to send the UL SRS, as TS 38.321 and TS 38.331 have it", ie := ["Spatial Relation for Resource ID"] }]

/-! ## 9.3.1.182 SRS Resource Trigger -/

/-- The table of 9.3.1.182. The element is this row: the message writes it once, under its own name for it. -/
def srsResourceTriggerIeTable : List Row := [
  .list "Aperiodic SRS Resource Trigger List" .mandatory none "" none 1 3 [
    must_ "Aperiodic SRS Resource Trigger" (.integer [(1, 3)])]]

/-- The IEs of the messages that are this element. -/
def srsResourceTriggerIePlaces : ElementPlaces := { ends := [["SRS Resource Trigger"]], shape := .listed "Aperiodic SRS Resource Trigger List" }

/-- What the sender says by the element of 9.3.1.182. -/
def srsResourceTriggerIeMeanings : List MessageMeaning := [
    { ie := ["Aperiodic SRS Resource Trigger List"], written := .any, fact := "it is a DCI code point for an SRS resource set configuration, as TS 38.331 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def srsResourceTriggerIeExample : ElementSent "SRS Resource Trigger" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Aperiodic SRS Resource Trigger List" [[num "Aperiodic SRS Resource Trigger" 1]]]
  facts := [
    { what := "it is a DCI code point for an SRS resource set configuration, as TS 38.331 has it", ie := ["Aperiodic SRS Resource Trigger List"] }]

/-! ## 9.3.1.192 SRS Configuration -/

/-- The table of 9.3.1.192. -/
def srsConfigurationIeTable : List Row := [
  .list "SRS Carrier List" .mandatory none "" none 1 32 [
    must_ "Point A" (.integer [(0, 3279165)]),
    .list "Uplink Channel BW-PerSCS-List" .mandatory none "" none 1 5 [
      must_ "Offset To Carrier" (.integer [(0, 2199)]),
      must_ "Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120", "kHz480", "kHz960"]),
      must_ "Carrier Bandwidth" (.integer [(1, 275)])],
    .group "Active UL BWP" .mandatory none [
      must_ "Location And Bandwidth" (.integer [(0, 37949)]),
      must_ "Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120", "kHz480", "kHz960"]),
      must_ "Cyclic Prefix" (.words ["Normal", "Extended"]),
      must_ "Tx Direct Current Location" (.integer [(0, 3301)]),
      may_ "Shift7dot5kHz" (.words ["true"]),
      .group "SRS Config" .mandatory none [
        .list "SRS Resource List" .optional none "" none 1 64 [
          must_ "SRS Resource" (.elsewhere "38.473 9.3.1.193")],
        .list "Positioning SRS Resource List" .optional none "" none 1 64 [
          must_ "Positioning SRS Resource" (.elsewhere "38.473 9.3.1.194")],
        .list "SRS Resource Set List" .optional none "" none 1 16 [
          must_ "SRS Resource Set" (.elsewhere "38.473 9.3.1.195")],
        .list "Positioning SRS Resource Set List" .optional none "" none 1 16 [
          must_ "Positioning SRS Resource Set" (.elsewhere "38.473 9.3.1.196")]]],
    may_ "PCI" (.integer [(0, 1007)])],
  may_ "Aggregated Positioning SRS Resource Set List" (.elsewhere "38.473 9.3.1.337") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def srsConfigurationIePlaces : ElementPlaces := { ends := [["SRS Configuration"], ["SRS configuration"]] }

/-- What the sender says by the element of 9.3.1.192. -/
def srsConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-CU configured this SRS configuration for the UE" },
    { ie := ["SRS Carrier List", "Point A"], written := .any, fact := "it is an NR ARFCN" },
    { ie := ["SRS Carrier List", "Uplink Channel BW-PerSCS-List"], written := .any, fact := "these are the SCS-SpecificCarrier of TS 38.331" },
    { ie := ["SRS Carrier List", "Uplink Channel BW-PerSCS-List", "Offset To Carrier"], written := .any, fact := "it is the first usable RB, counted in PRBs from Point A" },
    { ie := ["SRS Carrier List", "Active UL BWP"], written := .any, fact := "it is the configuration in the active UL BWP, or the one of SRS for positioning with frequency hopping outside of it, as TS 38.331 has them" },
    { ie := ["SRS Carrier List", "Active UL BWP", "Location And Bandwidth"], written := .any, fact := "it is the BWP of TS 38.331" },
    { ie := ["SRS Carrier List", "Active UL BWP", "SRS Config"], written := .any, fact := "it is the SRS-Config of TS 38.331" },
    { ie := ["SRS Carrier List", "Active UL BWP", "SRS Config", "SRS Resource List", "SRS Resource"], written := .any, fact := "it is the SRS-Resource of TS 38.331" },
    { ie := ["SRS Carrier List", "Active UL BWP", "SRS Config", "Positioning SRS Resource List", "Positioning SRS Resource"], written := .any, fact := "it is the SRS-PosResource-r16 of TS 38.331" },
    { ie := ["SRS Carrier List", "Active UL BWP", "SRS Config", "SRS Resource Set List", "SRS Resource Set"], written := .any, fact := "it is the SRS-ResourceSet of TS 38.331" },
    { ie := ["SRS Carrier List", "Active UL BWP", "SRS Config", "Positioning SRS Resource Set List", "Positioning SRS Resource Set"], written := .any, fact := "it is the SRS-PosResourceSet-r16 of TS 38.331" },
    { ie := ["SRS Carrier List", "PCI"], written := .any, fact := "it is the physical cell ID of the cell with the SRS carrier" }]

/-- An example of this element, with what the sender of the message knows. -/
def srsConfigurationIeExample : ElementSent "SRS Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "SRS Carrier List" [[num "Point A" 1, list "Uplink Channel BW-PerSCS-List" [[num "Offset To Carrier" 1, word "Subcarrier Spacing" "kHz15", num "Carrier Bandwidth" 1]], group "Active UL BWP" [num "Location And Bandwidth" 1, word "Subcarrier Spacing" "kHz15", word "Cyclic Prefix" "Normal", num "Tx Direct Current Location" 1, group "SRS Config" []]]]]
  criticality := [("Aggregated Positioning SRS Resource Set List", .ignore)]
  facts := [
    { what := "the gNB-CU configured this SRS configuration for the UE" },
    { what := "it is an NR ARFCN", ie := ["SRS Carrier List", "Point A"], place := [1] },
    { what := "these are the SCS-SpecificCarrier of TS 38.331", ie := ["SRS Carrier List", "Uplink Channel BW-PerSCS-List"], place := [1] }]

/-! ## 9.3.1.193 SRS Resource -/

/-- The table of 9.3.1.193. -/
def srsResourceIeTable : List Row := [
  must_ "SRS Resource ID" (.integer [(0, 63)]),
  must_ "Number of Ports" (.words ["ports1", "ports2", "ports4"]),
  .choice "Transmission Comb" .mandatory none [
    .group "Comb Two" .alternative none [
      must_ "Comb Offset" (.integer [(0, 1)]),
      must_ "Cyclic Shift" (.integer [(0, 7)])],
    .group "Comb Four" .alternative none [
      must_ "Comb Offset" (.integer [(0, 3)]),
      must_ "Cyclic Shift" (.integer [(0, 11)])],
    .group "Comb Eight" .alternative (some .reject) [
      must_ "Comb Offset" (.integer [(0, 7)]),
      must_ "Cyclic Shift" (.integer [(0, 5)])]],
  must_ "Start Position" (.integer [(0, 13)]),
  must_ "Number of Symbols" (.words ["1", "2", "4"]),
  must_ "Repetition Factor" (.words ["1", "2", "4"]),
  must_ "Frequency Domain Position" (.integer [(0, 67)]),
  must_ "Frequency Domain Shift" (.integer [(0, 268)]),
  must_ "C-SRS" (.integer [(0, 63)]),
  must_ "B-SRS" (.integer [(0, 3)]),
  must_ "B-Hop" (.integer [(0, 3)]),
  must_ "Group or Sequence Hopping" (.words ["Neither", "groupHopping", "sequenceHopping"]),
  .choice "Resource Type" .mandatory none [
    .group "Periodic" .alternative none [
      must_ "Periodicity" (.words ["slot1", "slot2", "slot4", "slot5", "slot8", "slot10", "slot16", "slot20", "slot32", "slot40", "slot64", "slot80", "slot160", "slot320", "slot640", "slot1280", "slot2560"]),
      must_ "Offset" (.integer [(0, 2559)])],
    .group "Semi-persistent" .alternative none [
      must_ "Periodicity" (.words ["slot1", "slot2", "slot4", "slot5", "slot8", "slot10", "slot16", "slot20", "slot32", "slot40", "slot64", "slot80", "slot160", "slot320", "slot640", "slot1280", "slot2560"]),
      must_ "Offset" (.integer [(0, 2559)])],
    .group "Aperiodic" .alternative none [
      must_ "Aperiodic Resource Type" (.words ["true"])]],
  must_ "Sequence ID" (.integer [(0, 1023)]),
  may_ "Number of Symbols Extended" (.words ["n8", "n10", "n12", "n14"]) (some .ignore),
  may_ "Repetition Factor Extended" (.words ["r3", "r5", "r6", "r7", "r8", "r10", "r12", "r14"]) (some .ignore),
  may_ "Start RB Hopping" (.words ["enable"]) (some .ignore),
  .choice "Start RB Index" .optional (some .ignore) [
    or_ "FreqScalingFactor2" (.integer [(0, 1)]),
    or_ "FreqScalingFactor4" (.integer [(0, 3)])]]

/-- The IEs of the messages that are this element. -/
def srsResourceIePlaces : ElementPlaces := { ends := [["SRS Resource List", "SRS Resource"]] }

/-- What the sender says by the element of 9.3.1.193. -/
def srsResourceIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the SRS resource" }]

/-- What the receiver does with the element of 9.3.1.193, or with these IEs of it. -/
def srsResourceIeDuties : List ReceiverDuty := [
    { ie := ["Number of Symbols"], deed := "uses the IE", when := (.has "Number of Symbols Extended"), yes := false },
    { ie := ["Repetition Factor"], deed := "uses the IE", when := (.has "Repetition Factor Extended"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def srsResourceIeExample : ElementSent "SRS Resource" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "SRS Resource ID" 1, word "Number of Ports" "ports1", group "Comb Two" [num "Comb Offset" 1, num "Cyclic Shift" 1], num "Start Position" 1, word "Number of Symbols" "1", word "Repetition Factor" "1", num "Frequency Domain Position" 1, num "Frequency Domain Shift" 1, num "C-SRS" 1, num "B-SRS" 1, num "B-Hop" 1, word "Group or Sequence Hopping" "Neither", group "Periodic" [word "Periodicity" "slot1", num "Offset" 1], num "Sequence ID" 1, word "Number of Symbols Extended" "n8", word "Repetition Factor Extended" "r3"]
  criticality := [("Comb Eight", .reject), ("Number of Symbols Extended", .ignore)]
  facts := [
    { what := "this is the SRS resource" }]

/-! ## 9.3.1.194 Positioning SRS Resource -/

/-- The table of 9.3.1.194. -/
def positioningSrsResourceIeTable : List Row := [
  must_ "Positioning SRS Resource ID" (.integer [(0, 63)]),
  .choice "Transmission Comb Positioning" .mandatory none [
    .group "Comb Two" .alternative none [
      must_ "Comb Offset" (.integer [(0, 1)]),
      must_ "Cyclic Shift" (.integer [(0, 7)])],
    .group "Comb Four" .alternative none [
      must_ "Comb Offset" (.integer [(0, 3)]),
      must_ "Cyclic Shift" (.integer [(0, 11)])],
    .group "Comb Eight" .alternative none [
      must_ "Comb Offset" (.integer [(0, 7)]),
      must_ "Cyclic Shift" (.integer [(0, 5)])]],
  must_ "Start Position" (.integer [(0, 13)]),
  must_ "Number of Symbols" (.words ["1", "2", "4", "8", "12"]),
  must_ "Frequency Domain Shift" (.integer [(0, 268)]),
  must_ "C-SRS" (.integer [(0, 63)]),
  must_ "Group or Sequence Hopping" (.words ["Neither", "groupHopping", "sequenceHopping"]),
  .choice "Resource Type Positioning" .mandatory none [
    .group "Periodic" .alternative none [
      must_ "Periodicity" (.elsewhere "38.473 9.3.1.342"),
      must_ "Offset" (.integer [(0, 81919)]),
      may_ "SRS PosPeriodicConfigHyperSFN Index" (.words ["even0", "odd1"]) (some .ignore)],
    .group "Semi-persistent" .alternative none [
      must_ "Periodicity" (.elsewhere "38.473 9.3.1.342"),
      must_ "Offset" (.integer [(0, 81919)]),
      may_ "SRS PosPeriodicConfigHyperSFN Index" (.words ["even0", "odd1"]) (some .ignore)],
    .group "Aperiodic" .alternative none [
      must_ "Slot offset" (.integer [(0, 32)])]],
  must_ "Sequence ID" (.integer [(0, 65535)]),
  .choice "Spatial Relation Positioning" .optional none [
    .group "SSB" .alternative none [
      must_ "PCI" (.integer [(0, 1007)]),
      may_ "SSB index" (.integer [(0, 63)])],
    .group "PRS" .alternative none [
      must_ "PRS ID" (.integer [(0, 255)]),
      must_ "PRS Resource Set ID" (.integer [(0, 7)]),
      may_ "PRS Resource ID" (.integer [(0, 63)])]],
  may_ "Tx Hopping Configuration" (.elsewhere "38.473 9.3.1.343") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def positioningSrsResourceIePlaces : ElementPlaces := { ends := [["Positioning SRS Resource"]] }

/-- What the sender says by the element of 9.3.1.194. -/
def positioningSrsResourceIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the SRS resource for positioning" },
    { ie := ["Periodic", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "even0"), fact := "the SRS for positioning is sent in even hyper SFNs, for the period of 20480 ms" },
    { ie := ["Semi-persistent", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "even0"), fact := "the SRS for positioning is sent in even hyper SFNs, for the period of 20480 ms" },
    { ie := ["Periodic", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "odd1"), fact := "the SRS for positioning is sent in odd hyper SFNs, for the period of 20480 ms" },
    { ie := ["Semi-persistent", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "odd1"), fact := "the SRS for positioning is sent in odd hyper SFNs, for the period of 20480 ms" }]

/-- An example of this element, with what the sender of the message knows. -/
def positioningSrsResourceIeExample : ElementSent "Positioning SRS Resource" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Positioning SRS Resource ID" 1, group "Comb Two" [num "Comb Offset" 1, num "Cyclic Shift" 1], num "Start Position" 1, word "Number of Symbols" "1", num "Frequency Domain Shift" 1, num "C-SRS" 1, word "Group or Sequence Hopping" "Neither", group "Periodic" [word "Periodicity" "slot1", num "Offset" 1, word "SRS PosPeriodicConfigHyperSFN Index" "even0"], num "Sequence ID" 1]
  criticality := [("Periodic > SRS PosPeriodicConfigHyperSFN Index", .ignore), ("Semi-persistent > SRS PosPeriodicConfigHyperSFN Index", .ignore)]
  facts := [
    { what := "this is the SRS resource for positioning" },
    { what := "the SRS for positioning is sent in even hyper SFNs, for the period of 20480 ms", ie := ["Periodic", "SRS PosPeriodicConfigHyperSFN Index"] }]

/-! ## 9.3.1.195 SRS Resource Set -/

/-- The table of 9.3.1.195. -/
def srsResourceSetIeTable : List Row := [
  must_ "SRS Resource Set ID" (.integer [(0, 15)]),
  .list "SRS Resource ID List" .mandatory none "" none 1 16 [
    must_ "SRS Resource ID" (.integer [(0, 63)])],
  .choice "Resource Set Type" .mandatory none [
    .group "Periodic" .alternative none [
      must_ "PeriodicSet" (.words ["true"])],
    .group "Semi-persistent" .alternative none [
      must_ "Semi-persistentSet" (.words ["true"])],
    .group "Aperiodic" .alternative none [
      must_ "SRS Resource Trigger List" (.integer [(1, 3)]),
      must_ "Slot offset" (.integer [(0, 32)])]]]

/-- The IEs of the messages that are this element. -/
def srsResourceSetIePlaces : ElementPlaces := { ends := [["SRS Resource Set"]] }

/-- What the sender says by the element of 9.3.1.195. -/
def srsResourceSetIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is an SRS resource set of the UE for UL SRS transmission" }]

/-- An example of this element, with what the sender of the message knows. -/
def srsResourceSetIeExample : ElementSent "SRS Resource Set" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "SRS Resource Set ID" 1, list "SRS Resource ID List" [[num "SRS Resource ID" 1]], group "Periodic" [word "PeriodicSet" "true"]]
  facts := [
    { what := "this is an SRS resource set of the UE for UL SRS transmission" }]

/-! ## 9.3.1.196 Positioning SRS Resource Set -/

/-- The table of 9.3.1.196. -/
def positioningSrsResourceSetIeTable : List Row := [
  must_ "Positioning SRS Resource Set ID" (.integer [(0, 15)]),
  .list "Positioning SRS Resource ID List" .mandatory none "" none 1 16 [
    must_ "Positioning SRS Resource ID" (.integer [(0, 63)])],
  .choice "Resource Type" .mandatory none [
    .group "Periodic" .alternative none [
      must_ "PosperiodicSet" (.words ["true"])],
    .group "Semi-persistent" .alternative none [
      must_ "Possemi-persistentSet" (.words ["true"])],
    .group "Aperiodic" .alternative none [
      must_ "SRS Resource Trigger List" (.integer [(1, 3)])]]]

/-- The IEs of the messages that are this element. -/
def positioningSrsResourceSetIePlaces : ElementPlaces := { ends := [["Positioning SRS Resource Set"]] }

/-- What the sender says by the element of 9.3.1.196. -/
def positioningSrsResourceSetIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is a positioning SRS resource set of the UE for UL SRS transmission" }]

/-- An example of this element, with what the sender of the message knows. -/
def positioningSrsResourceSetIeExample : ElementSent "Positioning SRS Resource Set" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Positioning SRS Resource Set ID" 1, list "Positioning SRS Resource ID List" [[num "Positioning SRS Resource ID" 1]], group "Periodic" [word "PosperiodicSet" "true"]]
  facts := [
    { what := "this is a positioning SRS resource set of the UE for UL SRS transmission" }]

/-! ## 9.3.1.201 Pathloss Reference Information -/

/-- The table of 9.3.1.201. -/
def pathlossReferenceInformationIeTable : List Row := [
  .choice "Pathloss Reference Signal" .mandatory none [
    .group "SSB" .alternative none [
      must_ "PCI" (.integer [(0, 1007)]),
      may_ "SSB Index" (.integer [(0, 63)])],
    .group "DL-PRS" .alternative none [
      must_ "DL-PRS ID" (.integer [(0, 255)]),
      must_ "DL-PRS Resource Set ID" (.integer [(0, 7)]),
      may_ "DL PRS Resource ID" (.integer [(0, 63)])]]]

/-- The IEs of the messages that are this element. -/
def pathlossReferenceInformationIePlaces : ElementPlaces := { ends := [["Pathloss Reference Information"]] }

/-- What the sender says by the element of 9.3.1.201. -/
def pathlossReferenceInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is a pathloss reference for the UE to send the UL SRS" }]

/-- An example of this element, with what the sender of the message knows. -/
def pathlossReferenceInformationIeExample : ElementSent "Pathloss Reference Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "SSB" [num "PCI" 1]]
  facts := [
    { what := "it is a pathloss reference for the UE to send the UL SRS" }]

/-! ## 9.3.1.210 Spatial Relation Information per SRS Resource -/

/-- The table of 9.3.1.210. The element is this row: the message writes it once, under its own name for it. -/
def spatialRelationInformationPerSrsResourceIeTable : List Row := [
  .list "Spatial Relation per SRS Resource List" .mandatory none "Spatial Relation per SRS Resource Item" none 1 16 [
    .choice "Reference Signal" .mandatory none [
      .group "NZP CSI-RS" .alternative none [
        must_ "NZP CSI-RS Resource ID" (.integer [(0, 191)])],
      .group "SSB" .alternative none [
        must_ "NR PCI" (.integer [(0, 1007)]),
        may_ "SSB Index" (.integer [(0, 63)])],
      .group "SRS" .alternative none [
        must_ "SRS Resource ID" (.integer [(0, 63)])],
      .group "Positioning SRS" .alternative none [
        must_ "Positioning SRS Resource ID" (.integer [(0, 63)])],
      .group "DL-PRS" .alternative none [
        must_ "DL-PRS ID" (.integer [(0, 255)]),
        must_ "DL-PRS Resource Set ID" (.integer [(0, 7)]),
        may_ "DL-PRS Resource ID" (.integer [(0, 63)])]]]]

/-- The IEs of the messages that are this element. -/
def spatialRelationInformationPerSrsResourceIePlaces : ElementPlaces := { ends := [["Spatial Relation Information per SRS Resource"]], shape := .listed "Spatial Relation per SRS Resource List" }

/-- What the sender says by the element of 9.3.1.210. -/
def spatialRelationInformationPerSrsResourceIeMeanings : List MessageMeaning := [
    { ie := ["Spatial Relation per SRS Resource List"], written := .any, fact := "the LMF recommends this spatial relation for sending each UL SRS resource" }]

/-- An example of this element, with what the sender of the message knows. -/
def spatialRelationInformationPerSrsResourceIeExample : ElementSent "Spatial Relation Information per SRS Resource" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Spatial Relation per SRS Resource List" [[group "NZP CSI-RS" [num "NZP CSI-RS Resource ID" 1]]]]
  facts := [
    { what := "the LMF recommends this spatial relation for sending each UL SRS resource", ie := ["Spatial Relation per SRS Resource List"] }]

/-! ## 9.3.1.247 SRS Resource type -/

/-- The table of 9.3.1.247. -/
def srsResourceTypeIeTable : List Row := [
  .choice "Reference Signal" .mandatory none [
    .group "SRS" .alternative none [
      must_ "SRS Resource ID" (.integer [(0, 63)])],
    .group "Positioning SRS" .alternative none [
      must_ "Positioning SRS Resource ID" (.integer [(0, 63)])]],
  may_ "SRS Port Index" (.words ["id1000", "id1001", "id1002", "id1003"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def srsResourceTypeIePlaces : ElementPlaces := { ends := [["SRS Resource type"]] }

/-- IEs of 9.3.1.247 that may be there when something is so. -/
def srsResourceTypeIeAllowed : List PresenceCondition := [
    { ie := ["SRS Port Index"], when := (.inside "SRS" (.has "SRS Resource ID")) }]

/-- What the sender says by the element of 9.3.1.247. -/
def srsResourceTypeIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the kind of SRS resource" }]

/-- What the receiver does with the element of 9.3.1.247, or with these IEs of it. -/
def srsResourceTypeIeDuties : List ReceiverDuty := [
    { ie := ["SRS Port Index"], deed := "uses the IE", when := (.not (.inside "SRS" (.has "SRS Resource ID"))), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def srsResourceTypeIeExample : ElementSent "SRS Resource type" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "SRS" [num "SRS Resource ID" 1], word "SRS Port Index" "id1000"]
  criticality := [("SRS Port Index", .ignore)]
  facts := [
    { what := "this is the kind of SRS resource" }]

/-- Another example, for what the one before cannot have. -/
def srsResourceTypeIeExample2 : ElementSent "SRS Resource type" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Positioning SRS" [num "Positioning SRS Resource ID" 1], word "SRS Port Index" "id1000"]

/-! ## 9.3.1.333 Time Window Information SRS List -/

/-- The table of 9.3.1.333. The element is this row: the message writes it once, under its own name for it. -/
def timeWindowInformationSrsListIeTable : List Row := [
  .list "Time Window Information SRS List" .mandatory none "Time Window Information SRS Item" none 1 16 [
    .group "Time Window Start" .mandatory none [
      must_ "System Frame Number" (.integer [(0, 1023)]),
      must_ "Slot Number" (.integer [(0, 79)]),
      must_ "Symbol Index" (.integer [(0, 13)])],
    .choice "Time Window Duration" .mandatory none [
      .group "Symbols" .alternative none [
        must_ "Duration in Symbols" (.words ["1", "2", "4", "8", "12"])],
      .group "Slots" .alternative none [
        must_ "Duration in Slots" (.words ["1", "2", "4", "6", "8", "12", "16"])]],
    must_ "Time Window Type" (.words ["single", "periodic"]),
    if_ "Time Window Periodicity" (.words ["0.125", "0.25", "0.5", "0.625", "1", "1.25", "2", "2.5", "4", "5", "8", "10", "16", "20", "32", "40", "64", "80", "160", "320", "640", "1280", "2560", "5120", "10240"])]]

/-- The IEs of the messages that are this element. -/
def timeWindowInformationSrsListIePlaces : ElementPlaces := { ends := [["Time Window Information SRS List"]], shape := .listed "Time Window Information SRS List" }

/-- When these IEs of 9.3.1.333 are there. -/
def timeWindowInformationSrsListIeConditions : List PresenceCondition := [
    { ie := ["Time Window Information SRS List", "Time Window Periodicity"], when := (.is "Time Window Type" ["periodic"]) }]

/-- What the sender says by the element of 9.3.1.333. -/
def timeWindowInformationSrsListIeMeanings : List MessageMeaning := [
    { ie := ["Time Window Information SRS List"], written := .any, fact := "the UL SRS is asked to be sent in these time windows" },
    { ie := ["Time Window Information SRS List", "Time Window Periodicity"], written := .any, fact := "its unit is Milli-seconds" }]

/-- An example of this element, with what the sender of the message knows. -/
def timeWindowInformationSrsListIeExample : ElementSent "Time Window Information SRS List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Time Window Information SRS List" [[group "Time Window Start" [num "System Frame Number" 1, num "Slot Number" 1, num "Symbol Index" 1], group "Symbols" [word "Duration in Symbols" "1"], word "Time Window Type" "periodic", word "Time Window Periodicity" "0.125"]]]
  facts := [
    { what := "the UL SRS is asked to be sent in these time windows", ie := ["Time Window Information SRS List"] },
    { what := "its unit is Milli-seconds", ie := ["Time Window Information SRS List", "Time Window Periodicity"], place := [1] }]

/-! ## 9.3.1.334 Time Window Information Measurement List -/

/-- The table of 9.3.1.334. The element is this row: the message writes it once, under its own name for it. -/
def timeWindowInformationMeasurementListIeTable : List Row := [
  .list "Time Window Information Measurement List" .mandatory none "Time Window Information Measurement Item" none 1 16 [
    .choice "Time Window Duration" .mandatory none [
      .group "Slots" .alternative none [
        must_ "Duration in Slots" (.words ["1", "2", "4", "6", "8", "12", "16"])]],
    must_ "Time Window Type" (.words ["single", "periodic"]),
    if_ "Time Window Periodicity" (.words ["160", "320", "640", "1280", "2560", "5120", "10240", "20480", "40960", "61440", "81920", "368640", "737280", "1843200"]),
    .group "Time Window Start" .mandatory none [
      must_ "System Frame Number" (.integer [(0, 1023)]),
      must_ "Slot Number" (.integer [(0, 79)]),
      must_ "Symbol Index" (.integer [(0, 13)])]]]

/-- The IEs of the messages that are this element. -/
def timeWindowInformationMeasurementListIePlaces : ElementPlaces := { ends := [["Time Window Information Measurement List"]], shape := .listed "Time Window Information Measurement List" }

/-- When these IEs of 9.3.1.334 are there. -/
def timeWindowInformationMeasurementListIeConditions : List PresenceCondition := [
    { ie := ["Time Window Information Measurement List", "Time Window Periodicity"], when := (.is "Time Window Type" ["periodic"]) }]

/-- What the sender says by the element of 9.3.1.334. -/
def timeWindowInformationMeasurementListIeMeanings : List MessageMeaning := [
    { ie := ["Time Window Information Measurement List"], written := .any, fact := "the UL SRS is asked to be measured in these time windows" },
    { ie := ["Time Window Information Measurement List", "Time Window Periodicity"], written := .any, fact := "its unit is Milli-seconds" }]

/-- An example of this element, with what the sender of the message knows. -/
def timeWindowInformationMeasurementListIeExample : ElementSent "Time Window Information Measurement List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Time Window Information Measurement List" [[group "Slots" [word "Duration in Slots" "1"], word "Time Window Type" "periodic", word "Time Window Periodicity" "160", group "Time Window Start" [num "System Frame Number" 1, num "Slot Number" 1, num "Symbol Index" 1]]]]
  facts := [
    { what := "the UL SRS is asked to be measured in these time windows", ie := ["Time Window Information Measurement List"] },
    { what := "its unit is Milli-seconds", ie := ["Time Window Information Measurement List", "Time Window Periodicity"], place := [1] }]

/-! ## 9.3.1.336 Positioning Validity Area Cell List -/

/-- The table of 9.3.1.336. The element is this row: the message writes it once, under its own name for it. -/
def positioningValidityAreaCellListIeTable : List Row := [
  .list "Positioning Validity Area Cell List" .mandatory none "Positioning Validity Area Cell List Item" none 1 32 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "NR PCI" (.integer [(0, 1007)])]]

/-- The IEs of the messages that are this element. -/
def positioningValidityAreaCellListIePlaces : ElementPlaces := { ends := [["Positioning Validity Area Cell List"]], shape := .listed "Positioning Validity Area Cell List" }

/-- What the sender says by the element of 9.3.1.336. -/
def positioningValidityAreaCellListIeMeanings : List MessageMeaning := [
    { ie := ["Positioning Validity Area Cell List"], written := .any, fact := "these cells are of the validity area" }]

/-- An example of this element, with what the sender of the message knows. -/
def positioningValidityAreaCellListIeExample : ElementSent "Positioning Validity Area Cell List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Positioning Validity Area Cell List" [[num "NR CGI" 7]]]
  facts := [
    { what := "these cells are of the validity area", ie := ["Positioning Validity Area Cell List"] }]

/-! ## 9.3.1.337 Aggregated Positioning SRS Resource Set List -/

/-- The table of 9.3.1.337. The element is this row: the message writes it once, under its own name for it. -/
def aggregatedPositioningSrsResourceSetListIeTable : List Row := [
  .list "Aggregated SRS Positioning Resource Set List" .mandatory none "Aggregated SRS Positioning Resource Set Item" none 1 32 [
    .list "Combined Positioning SRS Resource Set List" .mandatory none "Combined Positioning SRS Resource Set Item" none 2 3 [
      must_ "Point A" (.integer [(0, 3279165)]),
      may_ "NR PCI" (.integer [(0, 1007)]),
      must_ "Positioning SRS Resource Set ID" (.integer [(0, 15)]),
      .group "SCS Specific Carrier" .mandatory none [
        must_ "Offset To Carrier" (.integer [(0, 2199)]),
        must_ "Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120", "kHz480", "kHz960"]),
        must_ "Carrier Bandwidth" (.integer [(1, 275)])]]]]

/-- The IEs of the messages that are this element. -/
def aggregatedPositioningSrsResourceSetListIePlaces : ElementPlaces := { ends := [["Aggregated Positioning SRS Resource Set List"]], shape := .listed "Aggregated SRS Positioning Resource Set List" }

/-- What the sender says by the element of 9.3.1.337. -/
def aggregatedPositioningSrsResourceSetListIeMeanings : List MessageMeaning := [
    { ie := ["Aggregated SRS Positioning Resource Set List"], written := .any, fact := "these are the aggregated positioning SRS resource sets" },
    { ie := ["Aggregated SRS Positioning Resource Set List", "Combined Positioning SRS Resource Set List", "Point A"], written := .any, fact := "it is an NR ARFCN" }]

/-- An example of this element, with what the sender of the message knows. -/
def aggregatedPositioningSrsResourceSetListIeExample : ElementSent "Aggregated Positioning SRS Resource Set List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Aggregated SRS Positioning Resource Set List" [[list "Combined Positioning SRS Resource Set List" [[num "Point A" 1, num "Positioning SRS Resource Set ID" 1, group "SCS Specific Carrier" [num "Offset To Carrier" 1, word "Subcarrier Spacing" "kHz15", num "Carrier Bandwidth" 1]], [num "Point A" 1, num "Positioning SRS Resource Set ID" 1, group "SCS Specific Carrier" [num "Offset To Carrier" 1, word "Subcarrier Spacing" "kHz15", num "Carrier Bandwidth" 1]]]]]]
  facts := [
    { what := "these are the aggregated positioning SRS resource sets", ie := ["Aggregated SRS Positioning Resource Set List"] },
    { what := "it is an NR ARFCN", ie := ["Aggregated SRS Positioning Resource Set List", "Combined Positioning SRS Resource Set List", "Point A"], place := [1, 1] }]

/-! ## 9.3.1.339 Validity Area specific SRS Information -/

/-- The table of 9.3.1.339. -/
def validityAreaSpecificSrsInformationIeTable : List Row := [
  .choice "Transmission Comb" .optional none [
    .group "Comb Two" .alternative none [
      must_ "Comb Offset" (.integer [(0, 1)]),
      must_ "Cyclic Shift" (.integer [(0, 7)])],
    .group "Comb Four" .alternative none [
      must_ "Comb Offset" (.integer [(0, 3)]),
      must_ "Cyclic Shift" (.integer [(0, 11)])],
    .group "Comb Eight" .alternative none [
      must_ "Comb Offset" (.integer [(0, 7)]),
      must_ "Cyclic Shift" (.integer [(0, 5)])]],
  .group "Resource Mapping" .optional none [
    must_ "Start Position" (.integer [(0, 13)]),
    must_ "Number of Symbols" (.words ["n1", "n2", "n4", "n8", "n12"])],
  may_ "Frequency Domain Shift" (.integer [(0, 268)]),
  may_ "C-SRS" (.integer [(0, 63)]),
  .choice "Resource Type Positioning" .optional none [
    .group "periodic" .alternative none [
      must_ "Periodicity" (.elsewhere "38.473 9.3.1.342"),
      must_ "Offset" (.integer [(0, 81919)]),
      may_ "SRS PosPeriodicConfigHyperSFN Index" (.words ["even0", "odd1"]) (some .ignore)],
    .group "semi-persistent" .alternative none [
      must_ "Periodicity" (.elsewhere "38.473 9.3.1.342"),
      must_ "Offset" (.integer [(0, 81919)]),
      may_ "SRS PosPeriodicConfigHyperSFN Index" (.words ["even0", "odd1"]) (some .ignore)],
    .group "aperiodic" .alternative none [
      must_ "slot offset" (.integer [(0, 32)])]],
  may_ "Sequence ID" (.integer [(0, 65535)])]

/-- The IEs of the messages that are this element. -/
def validityAreaSpecificSrsInformationIePlaces : ElementPlaces := { ends := [["Validity Area specific SRS Information"]], looksAround := true }

/-- What the sender says by the element of 9.3.1.339. -/
def validityAreaSpecificSrsInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the SRS" },
    { ie := ["periodic", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "even0"), fact := "the SRS for positioning is sent in even hyper SFNs, for the period of 20480 ms" },
    { ie := ["semi-persistent", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "even0"), fact := "the SRS for positioning is sent in even hyper SFNs, for the period of 20480 ms" },
    { ie := ["periodic", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "odd1"), fact := "the SRS for positioning is sent in odd hyper SFNs, for the period of 20480 ms" },
    { ie := ["semi-persistent", "SRS PosPeriodicConfigHyperSFN Index"], written := (.word "odd1"), fact := "the SRS for positioning is sent in odd hyper SFNs, for the period of 20480 ms" }]

/-- What the receiver does with the element of 9.3.1.339, or with these IEs of it. -/
def validityAreaSpecificSrsInformationIeDuties : List ReceiverDuty := [
    { ie := ["aperiodic"], deed := "applies the IE", when := (.top (.inside "around it" (.has "Positioning Validity Area Cell List"))), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def validityAreaSpecificSrsInformationIeExample : ElementSent "Validity Area specific SRS Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "periodic" [word "Periodicity" "slot1", num "Offset" 1, word "SRS PosPeriodicConfigHyperSFN Index" "even0"], word "the message" "POSITIONING INFORMATION REQUEST", group "around it" [num "Transaction ID" 1, group "Positioning Validity Area Cell List" []]]
  criticality := [("periodic > SRS PosPeriodicConfigHyperSFN Index", .ignore), ("semi-persistent > SRS PosPeriodicConfigHyperSFN Index", .ignore)]
  facts := [
    { what := "it is about the SRS" },
    { what := "the SRS for positioning is sent in even hyper SFNs, for the period of 20480 ms", ie := ["periodic", "SRS PosPeriodicConfigHyperSFN Index"] }]

/-! ## 9.3.1.340 Requested SRS Preconfiguration Characteristics List -/

/-- The table of 9.3.1.340. The element is this row: the message writes it once, under its own name for it. -/
def requestedSrsPreconfigurationCharacteristicsListIeTable : List Row := [
  .list "Requested SRS Preconfiguration List" .mandatory none "Requested SRS Preconfiguration Item" none 1 16 [
    must_ "Requested SRS Transmission Characteristics" (.elsewhere "38.473 9.3.1.175")]]

/-- The IEs of the messages that are this element. -/
def requestedSrsPreconfigurationCharacteristicsListIePlaces : ElementPlaces := { ends := [["Requested SRS Preconfiguration Characteristics List"], ["Preconfigured SRS Information"]], shape := .listed "Requested SRS Preconfiguration List" }

/-- What the sender says by the element of 9.3.1.340. -/
def requestedSrsPreconfigurationCharacteristicsListIeMeanings : List MessageMeaning := [
    { ie := ["Requested SRS Preconfiguration List"], written := .any, fact := "these SRS preconfigurations are asked for" }]

/-- An example of this element, with what the sender of the message knows. -/
def requestedSrsPreconfigurationCharacteristicsListIeExample : ElementSent "Requested SRS Preconfiguration Characteristics List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Requested SRS Preconfiguration List" [[num "Requested SRS Transmission Characteristics" 7]]]
  facts := [
    { what := "these SRS preconfigurations are asked for", ie := ["Requested SRS Preconfiguration List"] }]

/-! ## 9.3.1.341 SRS Preconfiguration List -/

/-- The table of 9.3.1.341. The element is this row: the message writes it once, under its own name for it. -/
def srsPreconfigurationListIeTable : List Row := [
  .list "SRS Preconfiguration List" .mandatory none "SRS Preconfiguration Item" none 1 16 [
    must_ "SRS-PosRRC-InactiveValidityAreaConfig" (.octets none),
    must_ "Positioning Validity Area Cell List" (.elsewhere "38.473 9.3.1.336")]]

/-- The IEs of the messages that are this element. -/
def srsPreconfigurationListIePlaces : ElementPlaces := { ends := [["SRS Preconfiguration List"]], shape := .listed "SRS Preconfiguration List" }

/-- What these IEs of 9.3.1.341 have in them. -/
def srsPreconfigurationListIeContents : List Content := [
    { ie := ["SRS Preconfiguration List", "SRS-PosRRC-InactiveValidityAreaConfig"], held := (.holds ["SRS-PosRRC-InactiveValidityAreaConfig"]) }]

/-- What the sender says by the element of 9.3.1.341. -/
def srsPreconfigurationListIeMeanings : List MessageMeaning := [
    { ie := ["SRS Preconfiguration List"], written := .any, fact := "these are the SRS preconfigurations" }]

/-- An example of this element, with what the sender of the message knows. -/
def srsPreconfigurationListIeExample : ElementSent "SRS Preconfiguration List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "SRS Preconfiguration List" [[group "SRS-PosRRC-InactiveValidityAreaConfig" [group "SRS-PosRRC-InactiveValidityAreaConfig" []], list "Positioning Validity Area Cell List" [[num "NR CGI" 7]]]]]
  facts := [
    { what := "these are the SRS preconfigurations", ie := ["SRS Preconfiguration List"] }]

/-! ## 9.3.1.342 SRS Periodicity -/

/-- The table of 9.3.1.342. The element is this row: the message writes it once, under its own name for it. -/
def srsPeriodicityIeTable : List Row := [
  must_ "SRS Periodicity" (.words ["slot1", "slot2", "slot4", "slot5", "slot8", "slot10", "slot16", "slot20", "slot32", "slot40", "slot64", "slot80", "slot160", "slot320", "slot640", "slot1280", "slot2560", "slot5120", "slot10240", "slot40960", "slot81920", "slot128", "slot256", "slot512", "slot20480"])]

/-- The IEs of the messages that are this element. -/
def srsPeriodicityIePlaces : ElementPlaces := { ends := [["Positioning SRS Resource", "Periodic", "Periodicity"], ["Positioning SRS Resource", "Semi-persistent", "Periodicity"], ["SRS Periodicity"], ["periodic", "Periodicity"], ["semi-persistent", "Periodicity"]], shape := .single "SRS Periodicity" }

/-- What the sender says by the element of 9.3.1.342. -/
def srsPeriodicityIeMeanings : List MessageMeaning := [
    { ie := ["SRS Periodicity"], written := .any, fact := "this is the period of the SRS" }]

/-- An example of this element, with what the sender of the message knows. -/
def srsPeriodicityIeExample : ElementSent "SRS Periodicity" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "SRS Periodicity" "slot1"]
  facts := [
    { what := "this is the period of the SRS", ie := ["SRS Periodicity"] }]

/-! ## 9.3.1.343 Tx Hopping Configuration -/

/-- The table of 9.3.1.343. -/
def txHoppingConfigurationIeTable : List Row := [
  must_ "Overlap Value" (.words ["rb0", "rb1", "rb2", "rb4"]),
  must_ "Number of Hops" (.integer [(2, 6)]),
  .list "Slot Offset for Remaining Hops List" .mandatory none "Slot Offset for Remaining Hops Item" none 1 5 [
    .choice "slot offset remaining hops" .mandatory none [
      .group "aperiodic" .alternative none [
        may_ "Slot Offset" (.integer [(1, 32)]),
        may_ "Start Position" (.integer [(0, 13)])],
      .group "semi-persistent" .alternative none [
        must_ "SRS Periodicity" (.elsewhere "38.473 9.3.1.342"),
        must_ "Offset" (.integer [(0, 81919)]),
        may_ "Start Position" (.integer [(0, 13)])],
      .group "periodic" .alternative none [
        must_ "SRS Periodicity" (.elsewhere "38.473 9.3.1.342"),
        must_ "Offset" (.integer [(0, 81919)]),
        may_ "Start Position" (.integer [(0, 13)])]]]]

/-- The IEs of the messages that are this element. -/
def txHoppingConfigurationIePlaces : ElementPlaces := { ends := [["Tx Hopping Configuration"]] }

/-- What the sender says by the element of 9.3.1.343. -/
def txHoppingConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the configuration of the Tx frequency hopping of the SRS" },
    { ie := ["Slot Offset for Remaining Hops List", "aperiodic", "Start Position"], written := .any, fact := "it is in symbols" },
    { ie := ["Slot Offset for Remaining Hops List", "semi-persistent", "Start Position"], written := .any, fact := "it is in symbols" },
    { ie := ["Slot Offset for Remaining Hops List", "periodic", "Start Position"], written := .any, fact := "it is in symbols" },
    { ie := ["Slot Offset for Remaining Hops List", "semi-persistent", "Offset"], written := .any, fact := "it is in slots" },
    { ie := ["Slot Offset for Remaining Hops List", "periodic", "Offset"], written := .any, fact := "it is in slots" },
    { ie := ["Slot Offset for Remaining Hops List"], written := .any, fact := "it has the value of SlotOffsetForRemainingHops of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def txHoppingConfigurationIeExample : ElementSent "Tx Hopping Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Overlap Value" "rb0", num "Number of Hops" 2, list "Slot Offset for Remaining Hops List" [[group "aperiodic" [num "Start Position" 1]]]]
  facts := [
    { what := "this is the configuration of the Tx frequency hopping of the SRS" },
    { what := "it is in symbols", ie := ["Slot Offset for Remaining Hops List", "aperiodic", "Start Position"], place := [1] },
    { what := "it has the value of SlotOffsetForRemainingHops of TS 38.331", ie := ["Slot Offset for Remaining Hops List"] }]

/-! ## 9.3.1.351 Validity Area specific SRS Information Extended -/

/-- The table of 9.3.1.351. -/
def validityAreaSpecificSrsInformationExtendedIeTable : List Row := [
  .list "Positioning SRS Resource List" .optional none "Positioning SRS Resource Item" none 1 64 [
    must_ "Positioning SRS Resource" (.elsewhere "38.473 9.3.1.194")],
  .list "Positioning SRS Resource Set List" .optional none "Positioning SRS Resource Set Item" none 1 16 [
    must_ "Positioning SRS Resource Set" (.elsewhere "38.473 9.3.1.196")]]

/-- The IEs of the messages that are this element. -/
def validityAreaSpecificSrsInformationExtendedIePlaces : ElementPlaces := { ends := [["Validity Area Specific SRS Information Extended"]] }

/-- What the sender says by the element of 9.3.1.351. -/
def validityAreaSpecificSrsInformationExtendedIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is more about the SRS" },
    { ie := ["Positioning SRS Resource List", "Positioning SRS Resource"], written := .any, fact := "it has the value of SRS-PosResource in SRS-Config of TS 38.331" },
    { ie := ["Positioning SRS Resource Set List", "Positioning SRS Resource Set"], written := .any, fact := "it has the value of SRS-PosResourceSet in SRS-Config of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def validityAreaSpecificSrsInformationExtendedIeExample : ElementSent "Validity Area specific SRS Information Extended" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Positioning SRS Resource List" [[num "Positioning SRS Resource" 7]], list "Positioning SRS Resource Set List" [[num "Positioning SRS Resource Set" 7]]]
  facts := [
    { what := "it is more about the SRS" },
    { what := "it has the value of SRS-PosResource in SRS-Config of TS 38.331", ie := ["Positioning SRS Resource List", "Positioning SRS Resource"], place := [1] },
    { what := "it has the value of SRS-PosResourceSet in SRS-Config of TS 38.331", ie := ["Positioning SRS Resource Set List", "Positioning SRS Resource Set"], place := [1] }]

/-! ## 9.3.1.372 Area-specific Semi-persistent SRS Positioning Information -/

/-- The table of 9.3.1.372. -/
def areaSpecificSemiPersistentSrsPositioningInformationIeTable : List Row := [
  must_ "SRS Transmission Type" (.words ["activate", "deactivate"]),
  must_ "SRS Resource Set ID" (.elsewhere "38.473 9.3.1.180"),
  may_ "Spatial Relation Information" (.elsewhere "38.473 9.3.1.181"),
  may_ "Spatial Relation Information per SRS Resource" (.elsewhere "38.473 9.3.1.210")]

/-- The IEs of the messages that are this element. -/
def areaSpecificSemiPersistentSrsPositioningInformationIePlaces : ElementPlaces := { ends := [["Area-specific Semi-persistent SRS Positioning Information"]] }

/-- What the sender says by the element of 9.3.1.372. -/
def areaSpecificSemiPersistentSrsPositioningInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is for the semi-persistent SRS of an area-specific SRS configuration" },
    { ie := ["SRS Transmission Type"], written := (.word "activate"), fact := "the sending of the semi-persistent SRS is activated" },
    { ie := ["SRS Transmission Type"], written := (.word "deactivate"), fact := "the sending of the semi-persistent SRS is deactivated" }]

/-- What the receiver does with the element of 9.3.1.372, or with these IEs of it. -/
def areaSpecificSemiPersistentSrsPositioningInformationIeDuties : List ReceiverDuty := [
    { ie := ["Spatial Relation Information"], deed := "applies the IE", when := (.not (.is "SRS Transmission Type" ["activate"])), yes := false },
    { ie := ["Spatial Relation Information per SRS Resource"], deed := "applies the IE", when := (.not (.is "SRS Transmission Type" ["activate"])), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def areaSpecificSemiPersistentSrsPositioningInformationIeExample : ElementSent "Area-specific Semi-persistent SRS Positioning Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "SRS Transmission Type" "deactivate", num "SRS Resource Set ID" 1, list "Spatial Relation Information" [[group "NZP CSI-RS" [num "NZP CSI-RS Resource ID" 1]]], list "Spatial Relation Information per SRS Resource" [[group "NZP CSI-RS" [num "NZP CSI-RS Resource ID" 1]]]]
  facts := [
    { what := "it is for the semi-persistent SRS of an area-specific SRS configuration" },
    { what := "the sending of the semi-persistent SRS is deactivated", ie := ["SRS Transmission Type"] }]

end FiveG.F1ap
