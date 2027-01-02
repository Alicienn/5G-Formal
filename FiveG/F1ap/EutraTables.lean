import FiveG.F1ap.Elements

/-! F1AP, E-UTRA cells beside NR, RIM and timing: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.34 RAT-Frequency Priority Information -/

/-- The table of 9.3.1.34. -/
def ratFrequencyPriorityInformationIeTable : List Row := [
  .choice "RAT-Frequency Priority Information" .mandatory none [
    .group "EN-DC" .alternative none [
      must_ "Subscriber Profile ID for RAT/Frequency priority" (.integer [(1, 256)])],
    .group "NG-RAN" .alternative none [
      must_ "Index to RAT/Frequency Selection Priority" (.integer [(1, 256)])]]]

/-- The IEs of the messages that are this element. -/
def ratFrequencyPriorityInformationIePlaces : ElementPlaces := { ends := [["RAT-Frequency Priority Information"]] }

/-- What the sender says by the element of 9.3.1.34. -/
def ratFrequencyPriorityInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the Subscriber Profile ID for RAT/Frequency priority or the Index to RAT/Frequency Selection Priority, from which local configuration for RRM strategies is set" }]

/-- An example of this element, with what the sender of the message knows. -/
def ratFrequencyPriorityInformationIeExample : ElementSent "RAT-Frequency Priority Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "EN-DC" [num "Subscriber Profile ID for RAT/Frequency priority" 1]]
  facts := [
    { what := "it is the Subscriber Profile ID for RAT/Frequency priority or the Index to RAT/Frequency Selection Priority, from which local configuration for RRM strategies is set" }]

/-! ## 9.3.1.64 Served E-UTRA Cell Information -/

/-- The table of 9.3.1.64. -/
def servedEUtraCellInformationIeTable : List Row := [
  .choice "EUTRA-Mode-Info" .mandatory none [
    .group "FDD" .alternative none [
      .group "FDD Info" .mandatory none [
        must_ "UL Offset to Point A" (.integer [(0, 2199)]),
        must_ "DL Offset to Point A" (.integer [(0, 2199)])]],
    .group "TDD" .alternative none [
      .group "TDD Info" .mandatory none [
        must_ "Offset to Point A" (.integer [(0, 2199)])]]],
  must_ "Protected E-UTRA Resource Indication" (.octets none)]

/-- The IEs of the messages that are this element. -/
def servedEUtraCellInformationIePlaces : ElementPlaces := { ends := [["Served E-UTRA Cell Information"]] }

/-- What the sender says by the element of 9.3.1.64. -/
def servedEUtraCellInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about a served E-UTRA cell, for sharing the spectrum between E-UTRA and NR" },
    { ie := ["FDD", "FDD Info", "UL Offset to Point A"], written := .any, fact := "this is the offset to the centre of the NR carrier for UL" },
    { ie := ["FDD", "FDD Info", "DL Offset to Point A"], written := .any, fact := "this is the offset to the centre of the NR carrier for DL" },
    { ie := ["TDD", "TDD Info", "Offset to Point A"], written := .any, fact := "this is the offset to the centre of the NR carrier" },
    { ie := ["Protected E-UTRA Resource Indication"], written := .any, fact := "it is the Protected E-UTRA Resource Indication of TS 36.423 9.2.125" }]

/-- An example of this element, with what the sender of the message knows. -/
def servedEUtraCellInformationIeExample : ElementSent "Served E-UTRA Cell Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "FDD" [group "FDD Info" [num "UL Offset to Point A" 1, num "DL Offset to Point A" 1]], raw "Protected E-UTRA Resource Indication" [1]]
  facts := [
    { what := "it is about a served E-UTRA cell, for sharing the spectrum between E-UTRA and NR" },
    { what := "this is the offset to the centre of the NR carrier for UL", ie := ["FDD", "FDD Info", "UL Offset to Point A"] },
    { what := "this is the offset to the centre of the NR carrier for DL", ie := ["FDD", "FDD Info", "DL Offset to Point A"] }]

/-! ## 9.3.1.73 Resource Coordination Transfer Information -/

/-- The table of 9.3.1.73. -/
def resourceCoordinationTransferInformationIeTable : List Row := [
  must_ "MeNB Cell ID" (.bits 28 28),
  may_ "Resource Coordination E-UTRA Cell Information" (.elsewhere "38.473 9.3.1.75")]

/-- The IEs of the messages that are this element. -/
def resourceCoordinationTransferInformationIePlaces : ElementPlaces := { ends := [["Resource Coordination Transfer Information"]] }

/-- What the sender says by the element of 9.3.1.73. -/
def resourceCoordinationTransferInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is for the E-UTRA - NR resource coordination of a UE" },
    { ie := ["MeNB Cell ID"], written := .any, fact := "it is the E-UTRAN Cell Identifier of the ECGI of TS 36.423 9.2.14" }]

/-- An example of this element, with what the sender of the message knows. -/
def resourceCoordinationTransferInformationIeExample : ElementSent "Resource Coordination Transfer Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "MeNB Cell ID" "0000000000000000000000000000"]
  facts := [
    { what := "it is for the E-UTRA - NR resource coordination of a UE" },
    { what := "it is the E-UTRAN Cell Identifier of the ECGI of TS 36.423 9.2.14", ie := ["MeNB Cell ID"] }]

/-! ## 9.3.1.74 E-UTRA PRACH Configuration -/

/-- The table of 9.3.1.74. -/
def eUtraPrachConfigurationIeTable : List Row := [
  must_ "RootSequenceIndex" (.integer [(0, 837)]),
  must_ "ZeroCorrelationZoneConfiguration" (.integer [(0, 15)]),
  must_ "HighSpeedFlag" (.words ["TRUE", "FALSE"]),
  must_ "PRACH-FrequencyOffset" (.integer [(0, 94)]),
  if_ "PRACH-ConfigurationIndex" (.integer [(0, 63)])]

/-- The IEs of the messages that are this element. -/
def eUtraPrachConfigurationIePlaces : ElementPlaces := { ends := [["E-UTRA PRACH Configuration"]], looksAround := true }

/-- When these IEs of 9.3.1.74 are there. -/
def eUtraPrachConfigurationIeConditions : List PresenceCondition := [
    { ie := ["PRACH-ConfigurationIndex"], when := (.top (.inside "around it" (.has "TDD"))) }]

/-- What the sender says by the element of 9.3.1.74. -/
def eUtraPrachConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the PRACH resources of the E-UTRA cell" },
    { ie := ["HighSpeedFlag"], written := (.word "TRUE"), fact := "the set is the restricted one of TS 36.211 5.7.2" },
    { ie := ["HighSpeedFlag"], written := (.word "FALSE"), fact := "the set is the unrestricted one of TS 36.211 5.7.2" }]

/-- An example of this element, with what the sender of the message knows. -/
def eUtraPrachConfigurationIeExample : ElementSent "E-UTRA PRACH Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "RootSequenceIndex" 1, num "ZeroCorrelationZoneConfiguration" 1, word "HighSpeedFlag" "TRUE", num "PRACH-FrequencyOffset" 1, num "PRACH-ConfigurationIndex" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "TDD" []]]
  facts := [
    { what := "these are the PRACH resources of the E-UTRA cell" },
    { what := "the set is the restricted one of TS 36.211 5.7.2", ie := ["HighSpeedFlag"] }]

/-! ## 9.3.1.75 Resource Coordination E-UTRA Cell Information -/

/-- The table of 9.3.1.75. -/
def resourceCoordinationEUtraCellInformationIeTable : List Row := [
  .choice "EUTRA-Mode-Info" .mandatory none [
    .group "FDD" .alternative none [
      .group "FDD Info" .mandatory none [
        may_ "UL EARFCN" (.integer [(0, 262143)]),
        must_ "DL EARFCN" (.integer [(0, 262143)]),
        may_ "UL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.80"),
        must_ "DL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.80")]],
    .group "TDD" .alternative none [
      .group "TDD Info" .mandatory none [
        must_ "EARFCN" (.integer [(0, 262143)]),
        must_ "Transmission Bandwidth" (.elsewhere "38.473 9.3.1.80"),
        must_ "Subframe Assignment" (.words ["sa0", "sa1", "sa2", "sa3", "sa4", "sa5", "sa6"]),
        .group "Special Subframe Info" .mandatory none [
          must_ "Special Subframe Patterns" (.words ["ssp0", "ssp1", "ssp2", "ssp3", "ssp4", "ssp5", "ssp6", "ssp7", "ssp8", "ssp9", "ssp10"]),
          must_ "Cyclic Prefix DL" (.words ["Normal", "Extended"]),
          must_ "Cyclic Prefix UL" (.words ["Normal", "Extended"])]]]],
  must_ "E-UTRA PRACH Configuration" (.elsewhere "38.473 9.3.1.74"),
  may_ "Ignore PRACH Configuration" (.words ["true"]) (some .reject)]

/-- The IEs of the messages that are this element. -/
def resourceCoordinationEUtraCellInformationIePlaces : ElementPlaces := { ends := [["Resource Coordination E-UTRA Cell Information"]] }

/-- When these IEs of 9.3.1.75 are there. -/
def resourceCoordinationEUtraCellInformationIeConditions : List PresenceCondition := [
    { ie := ["FDD", "FDD Info", "UL Transmission Bandwidth"], when := (.has "UL EARFCN") }]

/-- What these IEs of 9.3.1.75 have in them. -/
def resourceCoordinationEUtraCellInformationIeContents : List Content := [
    { ie := ["TDD", "TDD Info", "Subframe Assignment"], held := (.noneOf [.word "sa0", .word "sa6"]), when := (.fact "the cell is an NB-IoT one") }]

/-- What the sender says by the element of 9.3.1.75. -/
def resourceCoordinationEUtraCellInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the E-UTRA cell, for the E-UTRA - NR resource coordination of a UE" },
    { ie := ["FDD", "FDD Info", "UL EARFCN"], written := .any, fact := "its carrier frequency is the one that TS 36.104 gives to this EARFCN" },
    { ie := ["FDD", "FDD Info", "DL EARFCN"], written := .any, fact := "its carrier frequency is the one that TS 36.104 gives to this EARFCN" },
    { ie := ["TDD", "TDD Info", "EARFCN"], written := .any, fact := "its carrier frequency is the one that TS 36.104 gives to this EARFCN" },
    { ie := ["TDD", "TDD Info", "Subframe Assignment"], written := .any, fact := "this is the uplink-downlink subframe configuration of TS 36.211" },
    { ie := ["TDD", "TDD Info", "Special Subframe Info"], written := .any, fact := "this is the special subframe configuration of TS 36.211" }]

/-- An example of this element, with what the sender of the message knows. -/
def resourceCoordinationEUtraCellInformationIeExample : ElementSent "Resource Coordination E-UTRA Cell Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "FDD" [group "FDD Info" [num "UL EARFCN" 1, num "DL EARFCN" 1, word "UL Transmission Bandwidth" "bw6", word "DL Transmission Bandwidth" "bw6"]], num "E-UTRA PRACH Configuration" 7]
  criticality := [("Ignore PRACH Configuration", .reject)]
  facts := [
    { what := "it is about the E-UTRA cell, for the E-UTRA - NR resource coordination of a UE" },
    { what := "its carrier frequency is the one that TS 36.104 gives to this EARFCN", ie := ["FDD", "FDD Info", "UL EARFCN"] },
    { what := "its carrier frequency is the one that TS 36.104 gives to this EARFCN", ie := ["FDD", "FDD Info", "DL EARFCN"] }]

/-- Another example, for what the one before cannot have. -/
def resourceCoordinationEUtraCellInformationIeExample2 : ElementSent "Resource Coordination E-UTRA Cell Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "TDD" [group "TDD Info" [num "EARFCN" 1, word "Transmission Bandwidth" "bw6", word "Subframe Assignment" "sa1", group "Special Subframe Info" [word "Special Subframe Patterns" "ssp0", word "Cyclic Prefix DL" "Normal", word "Cyclic Prefix UL" "Normal"]]], num "E-UTRA PRACH Configuration" 7]
  facts := [
    { what := "the cell is an NB-IoT one" }]

/-! ## 9.3.1.80 E-UTRA Transmission Bandwidth -/

/-- The table of 9.3.1.80. The element is this row: the message writes it once, under its own name for it. -/
def eUtraTransmissionBandwidthIeTable : List Row := [
  must_ "E-UTRA Transmission Bandwidth" (.words ["bw6", "bw15", "bw25", "bw50", "bw75", "bw100"])]

/-- The IEs of the messages that are this element. -/
def eUtraTransmissionBandwidthIePlaces : ElementPlaces := { ends := [["Resource Coordination E-UTRA Cell Information", "FDD", "FDD Info", "UL Transmission Bandwidth"], ["Resource Coordination E-UTRA Cell Information", "FDD", "FDD Info", "DL Transmission Bandwidth"], ["Resource Coordination E-UTRA Cell Information", "TDD", "TDD Info", "Transmission Bandwidth"]], shape := .single "E-UTRA Transmission Bandwidth" }

/-- What the sender says by the element of 9.3.1.80. -/
def eUtraTransmissionBandwidthIeMeanings : List MessageMeaning := [
    { ie := ["E-UTRA Transmission Bandwidth"], written := (.word "bw6"), fact := "the E-UTRA transmission bandwidth in this direction is 6 resource blocks, NRB of TS 36.104" },
    { ie := ["E-UTRA Transmission Bandwidth"], written := (.word "bw15"), fact := "the E-UTRA transmission bandwidth in this direction is 15 resource blocks, NRB of TS 36.104" },
    { ie := ["E-UTRA Transmission Bandwidth"], written := (.word "bw25"), fact := "the E-UTRA transmission bandwidth in this direction is 25 resource blocks, NRB of TS 36.104" },
    { ie := ["E-UTRA Transmission Bandwidth"], written := (.word "bw50"), fact := "the E-UTRA transmission bandwidth in this direction is 50 resource blocks, NRB of TS 36.104" },
    { ie := ["E-UTRA Transmission Bandwidth"], written := (.word "bw75"), fact := "the E-UTRA transmission bandwidth in this direction is 75 resource blocks, NRB of TS 36.104" },
    { ie := ["E-UTRA Transmission Bandwidth"], written := (.word "bw100"), fact := "the E-UTRA transmission bandwidth in this direction is 100 resource blocks, NRB of TS 36.104" }]

/-- An example of this element, with what the sender of the message knows. -/
def eUtraTransmissionBandwidthIeExample : ElementSent "E-UTRA Transmission Bandwidth" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "E-UTRA Transmission Bandwidth" "bw6"]
  facts := [
    { what := "the E-UTRA transmission bandwidth in this direction is 6 resource blocks, NRB of TS 36.104", ie := ["E-UTRA Transmission Bandwidth"] }]

/-! ## 9.3.1.90 Additional RRM Policy Index -/

/-- The table of 9.3.1.90. The element is this row: the message writes it once, under its own name for it. -/
def additionalRrmPolicyIndexIeTable : List Row := [
  must_ "Additional RRM Policy Index" (.bits 32 32)]

/-- The IEs of the messages that are this element. -/
def additionalRrmPolicyIndexIePlaces : ElementPlaces := { ends := [["Additional RRM Policy Index"]], shape := .single "Additional RRM Policy Index" }

/-- What the sender says by the element of 9.3.1.90. -/
def additionalRrmPolicyIndexIeMeanings : List MessageMeaning := [
    { ie := ["Additional RRM Policy Index"], written := .any, fact := "it says something more than the Subscriber Profile ID for RAT/Frequency priority, and apart from it, as TS 36.300 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def additionalRrmPolicyIndexIeExample : ElementSent "Additional RRM Policy Index" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Additional RRM Policy Index" "00000000000000000000000000000000"]
  facts := [
    { what := "it says something more than the Subscriber Profile ID for RAT/Frequency priority, and apart from it, as TS 36.300 has it", ie := ["Additional RRM Policy Index"] }]

/-! ## 9.3.1.91 DU-CU RIM Information -/

/-- The table of 9.3.1.91. -/
def duCuRimInformationIeTable : List Row := [
  must_ "Victim gNB Set ID" (.elsewhere "38.473 9.3.1.93"),
  must_ "RIM-RS Detection Status" (.words ["RS detected", "RS disappeared"]),
  .list "Aggressor Cell List" .mandatory none "Aggressor Cell List Item" none 1 512 [
    must_ "Aggressor Cell ID" (.elsewhere "38.473 9.3.1.12")]]

/-- The IEs of the messages that are this element. -/
def duCuRimInformationIePlaces : ElementPlaces := { ends := [["DU-CU RIM Information"]] }

/-- What the sender says by the element of 9.3.1.91. -/
def duCuRimInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it takes the message of Remote Interference Management from the gNB-DU to the gNB-CU" },
    { ie := ["RIM-RS Detection Status"], written := .any, fact := "this is whether the gNB-DU detects the RIM-RS" }]

/-- An example of this element, with what the sender of the message knows. -/
def duCuRimInformationIeExample : ElementSent "DU-CU RIM Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Victim gNB Set ID" "0000000000000000000000", word "RIM-RS Detection Status" "RS detected", list "Aggressor Cell List" [[num "Aggressor Cell ID" 7]]]
  facts := [
    { what := "it takes the message of Remote Interference Management from the gNB-DU to the gNB-CU" },
    { what := "this is whether the gNB-DU detects the RIM-RS", ie := ["RIM-RS Detection Status"] }]

/-! ## 9.3.1.92 CU-DU RIM Information -/

/-- The table of 9.3.1.92. -/
def cuDuRimInformationIeTable : List Row := [
  must_ "Victim gNB Set ID" (.elsewhere "38.473 9.3.1.93"),
  must_ "RIM-RS Detection Status" (.words ["RS detected", "RS disappeared"])]

/-- The IEs of the messages that are this element. -/
def cuDuRimInformationIePlaces : ElementPlaces := { ends := [["CU-DU RIM Information"]] }

/-- What the sender says by the element of 9.3.1.92. -/
def cuDuRimInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it takes the message of Remote Interference Management from the gNB-CU to the gNB-DU" },
    { ie := ["RIM-RS Detection Status"], written := .any, fact := "this is whether remote gNBs detect the RIM-RS" }]

/-- An example of this element, with what the sender of the message knows. -/
def cuDuRimInformationIeExample : ElementSent "CU-DU RIM Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Victim gNB Set ID" "0000000000000000000000", word "RIM-RS Detection Status" "RS detected"]
  facts := [
    { what := "it takes the message of Remote Interference Management from the gNB-CU to the gNB-DU" },
    { what := "this is whether remote gNBs detect the RIM-RS", ie := ["RIM-RS Detection Status"] }]

/-! ## 9.3.1.93 gNB Set ID -/

/-- The table of 9.3.1.93. The element is this row: the message writes it once, under its own name for it. -/
def gnbSetIdIeTable : List Row := [
  must_ "gNB Set ID" (.bits 22 22)]

/-- The IEs of the messages that are this element. -/
def gnbSetIdIePlaces : ElementPlaces := { ends := [["Aggressor gNB Set ID"], ["Victim gNB Set ID"]], shape := .single "gNB Set ID" }

/-- What the sender says by the element of 9.3.1.93. -/
def gnbSetIdIeMeanings : List MessageMeaning := [
    { ie := ["gNB Set ID"], written := .any, fact := "it is the number of a group of gNBs that send the same RIM-RS" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbSetIdIeExample : ElementSent "gNB Set ID" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "gNB Set ID" "0000000000000000000000"]
  facts := [
    { what := "it is the number of a group of gNBs that send the same RIM-RS", ie := ["gNB Set ID"] }]

/-! ## 9.3.1.147 Reporting Request Type -/

/-- The table of 9.3.1.147. -/
def reportingRequestTypeIeTable : List Row := [
  must_ "Event Type" (.words ["on demand", "periodic", "stop"]),
  if_ "Report Periodicity Value" (.integer [(0, 512)])]

/-- The IEs of the messages that are this element. -/
def reportingRequestTypeIePlaces : ElementPlaces := { ends := [["Reporting Request Type"]] }

/-- When these IEs of 9.3.1.147 are there. -/
def reportingRequestTypeIeConditions : List PresenceCondition := [
    { ie := ["Report Periodicity Value"], when := (.is "Event Type" ["periodic"]) }]

/-- What the sender says by the element of 9.3.1.147. -/
def reportingRequestTypeIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how the gNB-DU is to report the accurate reference time" },
    { ie := ["Report Periodicity Value"], written := .any, fact := "the accurate reference time is reported with this period, in radio frames" }]

/-- An example of this element, with what the sender of the message knows. -/
def reportingRequestTypeIeExample : ElementSent "Reporting Request Type" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Event Type" "periodic", num "Report Periodicity Value" 1]
  facts := [
    { what := "this is how the gNB-DU is to report the accurate reference time" },
    { what := "the accurate reference time is reported with this period, in radio frames", ie := ["Report Periodicity Value"] }]

/-! ## 9.3.1.148 Time Reference Information -/

/-- The table of 9.3.1.148. -/
def timeReferenceInformationIeTable : List Row := [
  must_ "Reference Time" (.elsewhere "38.473 9.3.1.149"),
  must_ "Reference SFN" (.integer [(0, 1023)]),
  may_ "Uncertainty" (.integer [(0, 32767)]),
  may_ "Time Information Type" (.words ["localClock"])]

/-- The IEs of the messages that are this element. -/
def timeReferenceInformationIePlaces : ElementPlaces := { ends := [["Time Reference Information"]] }

/-- What the sender says by the element of 9.3.1.148. -/
def timeReferenceInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is a time reference" },
    { ie := ["Reference SFN"], written := .any, fact := "it has the value of referenceSFN in ReferenceTimeInfo of TS 38.331" },
    { ie := ["Uncertainty"], written := .any, fact := "it has the value of uncertainty in ReferenceTimeInfo of TS 38.331" },
    { ie := ["Time Information Type"], written := .any, fact := "it has the value of timeInfoType in ReferenceTimeInfo of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def timeReferenceInformationIeExample : ElementSent "Time Reference Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [raw "Reference Time" [1], num "Reference SFN" 1, num "Uncertainty" 1]
  facts := [
    { what := "this is a time reference" },
    { what := "it has the value of referenceSFN in ReferenceTimeInfo of TS 38.331", ie := ["Reference SFN"] },
    { what := "it has the value of uncertainty in ReferenceTimeInfo of TS 38.331", ie := ["Uncertainty"] }]

/-! ## 9.3.1.149 Reference Time -/

/-- The table of 9.3.1.149. The element is this row: the message writes it once, under its own name for it. -/
def referenceTimeIeTable : List Row := [
  must_ "Reference Time" (.octets none)]

/-- The IEs of the messages that are this element. -/
def referenceTimeIePlaces : ElementPlaces := { ends := [["Reference Time"]], shape := .single "Reference Time" }

/-- What these IEs of 9.3.1.149 have in them. -/
def referenceTimeIeContents : List Content := [
    { ie := ["Reference Time"], held := (.holds ["ReferenceTime"]) }]

/-- What the sender says by the element of 9.3.1.149. -/
def referenceTimeIeMeanings : List MessageMeaning := [
    { ie := ["Reference Time"], written := .any, fact := "this is the accurate reference time" }]

/-- An example of this element, with what the sender of the message knows. -/
def referenceTimeIeExample : ElementSent "Reference Time" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Reference Time" [group "ReferenceTime" []]]
  facts := [
    { what := "this is the accurate reference time", ie := ["Reference Time"] }]

/-! ## 9.3.1.200 Cell Portion ID -/

/-- The table of 9.3.1.200. The element is this row: the message writes it once, under its own name for it. -/
def cellPortionIdIeTable : List Row := [
  must_ "Cell Portion ID" (.integer [(0, 4095)])]

/-- The IEs of the messages that are this element. -/
def cellPortionIdIePlaces : ElementPlaces := { ends := [["Cell Portion ID"]], shape := .single "Cell Portion ID" }

/-- What the sender says by the element of 9.3.1.200. -/
def cellPortionIdIeMeanings : List MessageMeaning := [
    { ie := ["Cell Portion ID"], written := .any, fact := "this is the cell portion in which the target UE is now; the number is the only one of its kind within the cell" }]

/-- An example of this element, with what the sender of the message knows. -/
def cellPortionIdIeExample : ElementSent "Cell Portion ID" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Cell Portion ID" 1]
  facts := [
    { what := "this is the cell portion in which the target UE is now; the number is the only one of its kind within the cell", ie := ["Cell Portion ID"] }]

/-! ## 9.3.1.208 SFN Offset -/

/-- The table of 9.3.1.208. The element is this row: the message writes it once, under its own name for it. -/
def sfnOffsetIeTable : List Row := [
  must_ "SFN Time Offset" (.bits 24 24)]

/-- The IEs of the messages that are this element. -/
def sfnOffsetIePlaces : ElementPlaces := { ends := [["SFN Offset"]], shape := .single "SFN Time Offset" }

/-- What the sender says by the element of 9.3.1.208. -/
def sfnOffsetIeMeanings : List MessageMeaning := [
    { ie := ["SFN Time Offset"], written := .any, fact := "it is the time in microseconds from the absolute time reference, 1980-01-06 T00:00:19 of the International Atomic Time, to the start of SFN0, as if the SFNs had been sent from that reference on" }]

/-- An example of this element, with what the sender of the message knows. -/
def sfnOffsetIeExample : ElementSent "SFN Offset" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "SFN Time Offset" "000000000000000000000000"]
  facts := [
    { what := "it is the time in microseconds from the absolute time reference, 1980-01-06 T00:00:19 of the International Atomic Time, to the start of SFN0, as if the SFNs had been sent from that reference on", ie := ["SFN Time Offset"] }]

/-! ## 9.3.1.232 PDC Measurement Result -/

/-- The table of 9.3.1.232. The element is this row: the message writes it once, under its own name for it. -/
def pdcMeasurementResultIeTable : List Row := [
  .list "PDC Measured Results List" .mandatory none "PDC Measured Results Item" none 1 16 [
    .choice "Measured Results Value" .mandatory none [
      or_ "NR PDC Timing Advance" (.integer [(0, 62500)]),
      or_ "PDC gNB Rx-Tx Time Difference" (.integer [(0, 61565)])]]]

/-- The IEs of the messages that are this element. -/
def pdcMeasurementResultIePlaces : ElementPlaces := { ends := [["PDC Measurement Result"]], shape := .listed "PDC Measured Results List" }

/-- What the sender says by the element of 9.3.1.232. -/
def pdcMeasurementResultIeMeanings : List MessageMeaning := [
    { ie := ["PDC Measured Results List"], written := .any, fact := "this is the result of the PDC measurement" },
    { ie := ["PDC Measured Results List", "NR PDC Timing Advance"], written := .any, fact := "it is counted in the unit that the table writes as [64*], in ns" },
    { ie := ["PDC Measured Results List", "PDC gNB Rx-Tx Time Difference"], written := .any, fact := "it follows the report mapping of TS 38.133" }]

/-- An example of this element, with what the sender of the message knows. -/
def pdcMeasurementResultIeExample : ElementSent "PDC Measurement Result" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "PDC Measured Results List" [[num "NR PDC Timing Advance" 1]]]
  facts := [
    { what := "this is the result of the PDC measurement", ie := ["PDC Measured Results List"] },
    { what := "it is counted in the unit that the table writes as [64*], in ns", ie := ["PDC Measured Results List", "NR PDC Timing Advance"], place := [1] }]

/-! ## 9.3.1.298 RAN Timing Synchronisation Status Information -/

/-- The table of 9.3.1.298. -/
def ranTimingSynchronisationStatusInformationIeTable : List Row := [
  may_ "Synchronisation State" (.words ["locked", "holdover", "freeRun"]),
  may_ "Traceable to UTC" (.words ["true", "false"]),
  may_ "Traceable to GNSS" (.words ["true", "false"]),
  may_ "Clock Frequency Stability" (.bits 16 16),
  may_ "Clock Accuracy" (.elsewhere "38.473 9.3.1.299"),
  may_ "Parent Time Source" (.words ["syncE", "pTP", "gNSS", "atomicClock", "terrestrialRadio", "serialTimeCode", "nTP", "handSet", "other"])]

/-- The IEs of the messages that are this element. -/
def ranTimingSynchronisationStatusInformationIePlaces : ElementPlaces := { ends := [["RAN Timing Synchronisation Status Information"]] }

/-- What the sender says by the element of 9.3.1.298. -/
def ranTimingSynchronisationStatusInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU tells the gNB-CU the status of the timing synchronisation of the RAN" },
    { ie := ["Clock Frequency Stability"], written := .any, fact := "it is the offsetScaledLogVariance of TS 23.501" }]

/-- An example of this element, with what the sender of the message knows. -/
def ranTimingSynchronisationStatusInformationIeExample : ElementSent "RAN Timing Synchronisation Status Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Clock Frequency Stability" "0000000000000000"]
  facts := [
    { what := "the gNB-DU tells the gNB-CU the status of the timing synchronisation of the RAN" },
    { what := "it is the offsetScaledLogVariance of TS 23.501", ie := ["Clock Frequency Stability"] }]

/-! ## 9.3.1.299 Clock Accuracy -/

/-- The table of 9.3.1.299. -/
def clockAccuracyIeTable : List Row := [
  .choice "Clock Accuracy" .mandatory none [
    .group "Value" .alternative none [
      must_ "Clock Accuracy Value" (.integer [(1, 40000000)])],
    .group "Index" .alternative none [
      must_ "Clock Accuracy Index" (.integer [(32, 47)])]]]

/-- The IEs of the messages that are this element. -/
def clockAccuracyIePlaces : ElementPlaces := { ends := [["Clock Accuracy"]] }

/-- What the sender says by the element of 9.3.1.299. -/
def clockAccuracyIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the clock accuracy of TS 23.501" },
    { ie := ["Value", "Clock Accuracy Value"], written := .any, fact := "it is the absolute accuracy of the clock, in units of 25 ns" },
    { ie := ["Index", "Clock Accuracy Index"], written := .any, fact := "it is the clockAccuracy of Table 5 of IEEE Std 1588 7.6.2.6" }]

/-- An example of this element, with what the sender of the message knows. -/
def clockAccuracyIeExample : ElementSent "Clock Accuracy" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Value" [num "Clock Accuracy Value" 1]]
  facts := [
    { what := "it is the clock accuracy of TS 23.501" },
    { what := "it is the absolute accuracy of the clock, in units of 25 ns", ie := ["Value", "Clock Accuracy Value"] }]

end FiveG.F1ap
