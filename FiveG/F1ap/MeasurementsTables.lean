import FiveG.F1ap.Statements

/-! F1AP, E-CID measurements, PRS and measurement gaps: the tables of 38.473 9.2.12.20 to 9.2.12.35, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.12.20 E-CID MEASUREMENT INITIATION REQUEST -/

/-- The table of 9.2.12.20. -/
def eCidMeasurementInitiationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "LMF UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "RAN UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "E-CID Report Characteristics" (.words ["OnDemand", "Periodic"]) (some .reject),
  if_ "E-CID Measurement Periodicity" (.words ["120ms", "240ms", "480ms", "640ms", "1024ms", "2048ms", "5120ms", "10240ms", "1min", "6min", "12min", "30min", "20480ms", "40960ms", "extended"]) (some .reject),
  .list "E-CID Measurement Quantities" .mandatory (some .reject) "E-CID Measurement Quantities" (some .reject) 1 64 [
    must_ "E-CID Measurement Quantities Item" (.words ["Default", "NR Angle of Arrival", "NR Timing Advance", "NR Angle of Arrival per TRP"])],
  if_ "Measurement Periodicity NR-AoA" (.words ["160ms", "320ms", "640ms", "1280ms", "2560ms", "5120ms", "10240ms", "20480ms", "40960ms", "61440ms", "81920ms", "368640ms", "737280ms", "1843200ms"]) (some .reject)]⟩

/-- When these IEs of 9.2.12.20 are there. -/
def eCidMeasurementInitiationRequestConditions : List PresenceCondition := [
    { ie := ["E-CID Measurement Periodicity"], when := (.is "E-CID Report Characteristics" ["Periodic"]) },
    { ie := ["Measurement Periodicity NR-AoA"], when := (.both (.is "E-CID Report Characteristics" ["Periodic"]) (.inside "E-CID Measurement Quantities" (.is "E-CID Measurement Quantities Item" ["NR Angle of Arrival"]))) }]

/-- What these IEs of 9.2.12.20 have in them. -/
def eCidMeasurementInitiationRequestContents : List Content := [
    { ie := ["E-CID Measurement Periodicity"], held := (.noneOf [.word "extended"]) }]

/-- What the sender of 9.2.12.20 says. -/
def eCidMeasurementInitiationRequestMeanings : List MessageMeaning := [
    { ie := ["E-CID Measurement Quantities", "E-CID Measurement Quantities Item"], written := (.word "Default"), fact := "the Measured Results List can be left out of the responses and of the reports, if no other quantity is asked for" }]

/-- What the receiver of 9.2.12.20 does with these IEs. -/
def eCidMeasurementInitiationRequestDuties : List ReceiverDuty := [
    { ie := ["E-CID Measurement Periodicity"], deed := "applies the period to the measurement of the NR Angle of Arrival", yes := false }]

/-- An example of this message, with what its sender knows. -/
def eCidMeasurementInitiationRequestExample : MessageSent "E-CID MEASUREMENT INITIATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", word "E-CID Measurement Periodicity" "120ms", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the Measured Results List can be left out of the responses and of the reports, if no other quantity is asked for", ie := ["E-CID Measurement Quantities", "E-CID Measurement Quantities Item"], place := [1] }]

/-! ## 9.2.12.21 E-CID MEASUREMENT INITIATION RESPONSE -/

/-- The table of 9.2.12.21. -/
def eCidMeasurementInitiationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "LMF UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "RAN UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  may_ "E-CID Measurement Result" (.elsewhere "38.473 9.3.1.199") (some .ignore),
  may_ "Cell Portion ID" (.elsewhere "38.473 9.3.1.200") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.21 says. -/
def eCidMeasurementInitiationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the E-CID measurement asked for has begun successfully" }]

/-- An example of this message, with what its sender knows. -/
def eCidMeasurementInitiationResponseExample : MessageSent "E-CID MEASUREMENT INITIATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the E-CID measurement asked for has begun successfully" }]

/-! ## 9.2.12.22 E-CID MEASUREMENT INITIATION FAILURE -/

/-- The table of 9.2.12.22. -/
def eCidMeasurementInitiationFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "LMF UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "RAN UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.22 says. -/
def eCidMeasurementInitiationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the E-CID measurement asked for cannot be started" }]

/-- An example of this message, with what its sender knows. -/
def eCidMeasurementInitiationFailureExample : MessageSent "E-CID MEASUREMENT INITIATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the E-CID measurement asked for cannot be started" }]

/-! ## 9.2.12.23 E-CID MEASUREMENT FAILURE INDICATION -/

/-- The table of 9.2.12.23. -/
def eCidMeasurementFailureIndicationTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "LMF UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "RAN UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- What the sender of 9.2.12.23 says. -/
def eCidMeasurementFailureIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the E-CID measurement asked for before can no longer be reported" }]

/-- An example of this message, with what its sender knows. -/
def eCidMeasurementFailureIndicationExample : MessageSent "E-CID MEASUREMENT FAILURE INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the E-CID measurement asked for before can no longer be reported" }]

/-! ## 9.2.12.24 E-CID MEASUREMENT REPORT -/

/-- The table of 9.2.12.24. -/
def eCidMeasurementReportTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "LMF UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "RAN UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "E-CID Measurement Result" (.elsewhere "38.473 9.3.1.199") (some .ignore),
  may_ "Cell Portion ID" (.elsewhere "38.473 9.3.1.200") (some .ignore)]⟩

/-- What the sender of 9.2.12.24 says. -/
def eCidMeasurementReportMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are results of the E-CID measurement asked for" }]

/-- An example of this message, with what its sender knows. -/
def eCidMeasurementReportExample : MessageSent "E-CID MEASUREMENT REPORT" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "E-CID Measurement Result" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "these are results of the E-CID measurement asked for" }]

/-! ## 9.2.12.25 E-CID MEASUREMENT TERMINATION COMMAND -/

/-- The table of 9.2.12.25. -/
def eCidMeasurementTerminationCommandTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "LMF UE Measurement ID" (.integer [(1, 256)]) (some .reject),
  must_ "RAN UE Measurement ID" (.integer [(1, 256)]) (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def eCidMeasurementTerminationCommandExample : MessageSent "E-CID MEASUREMENT TERMINATION COMMAND" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.12.26 POSITIONING INFORMATION UPDATE -/

/-- The table of 9.2.12.26. -/
def positioningInformationUpdateTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "SRS configuration" (.elsewhere "38.473 9.3.1.192") (some .ignore),
  may_ "SFN Initialisation Time" (.elsewhere "38.473 9.3.1.183") (some .ignore)]⟩

/-- What the sender of 9.2.12.26 says. -/
def positioningInformationUpdateMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the SRS configuration has changed" }]

/-- An example of this message, with what its sender knows. -/
def positioningInformationUpdateExample : MessageSent "POSITIONING INFORMATION UPDATE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the SRS configuration has changed" }]

/-! ## 9.2.12.27 PRS CONFIGURATION REQUEST -/

/-- The table of 9.2.12.27. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def prsConfigurationRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "PRS Configuration Request Type" (.words ["configure", "off"]) (some .reject),
  .list "PRS TRP List" .mandatory (some .ignore) "PRS TRP Item" none 1 65535 [
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    if_ "Requested DL PRS Transmission Characteristics" (.elsewhere "38.473 9.3.1.235"),
    if_ "PRS Transmission Off Information" (.elsewhere "38.473 9.3.1.237")]]⟩

/-- When these IEs of 9.2.12.27 are there. -/
def prsConfigurationRequestConditions : List PresenceCondition := [
    { ie := ["PRS TRP List", "Requested DL PRS Transmission Characteristics"], when := (.top (.is "PRS Configuration Request Type" ["configure"])) },
    { ie := ["PRS TRP List", "PRS Transmission Off Information"], when := (.top (.is "PRS Configuration Request Type" ["off"])) }]

/-- An example of this message, with what its sender knows. -/
def prsConfigurationRequestExample : MessageSent "PRS CONFIGURATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, word "PRS Configuration Request Type" "off", list "PRS TRP List" [[num "TRP ID" 7, num "PRS Transmission Off Information" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("PRS Configuration Request Type", .reject)]

/-! ## 9.2.12.28 PRS CONFIGURATION RESPONSE -/

/-- The table of 9.2.12.28. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def prsConfigurationResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "PRS Transmission TRP List" .optional (some .ignore) "PRS Transmission TRP Item" none 1 65535 [
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    must_ "PRS Configuration" (.elsewhere "38.473 9.3.1.177")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.28 says. -/
def prsConfigurationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the PRS transmissions are configured or updated" }]

/-- An example of this message, with what its sender knows. -/
def prsConfigurationResponseExample : MessageSent "PRS CONFIGURATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("PRS Transmission TRP List", .ignore)]
  facts := [
    { what := "the PRS transmissions are configured or updated" }]

/-! ## 9.2.12.29 PRS CONFIGURATION FAILURE -/

/-- The table of 9.2.12.29.
Differs: FiveG.F1ap.f1RemovalFailureTable, FiveG.F1ap.multicastCommonConfigurationRefuseTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def prsConfigurationFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.29 says. -/
def prsConfigurationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU can configure no PRS transmission" }]

/-- An example of this message, with what its sender knows. -/
def prsConfigurationFailureExample : MessageSent "PRS CONFIGURATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the gNB-DU can configure no PRS transmission" }]

/-! ## 9.2.12.30 MEASUREMENT PRECONFIGURATION REQUIRED -/

/-- The table of 9.2.12.30. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def measurementPreconfigurationRequiredTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "TRP PRS Information List" .mandatory (some .ignore) "TRP PRS Information Item" none 1 256 [
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    must_ "NR PCI" (.integer [(0, 1007)]),
    may_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    must_ "PRS Configuration" (.elsewhere "38.473 9.3.1.177")]]⟩

/-- An example of this message, with what its sender knows. -/
def measurementPreconfigurationRequiredExample : MessageSent "MEASUREMENT PRECONFIGURATION REQUIRED" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.12.31 MEASUREMENT PRECONFIGURATION CONFIRM -/

/-- The table of 9.2.12.31. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/22 in problems.json. -/
def measurementPreconfigurationConfirmTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .group "PosMeasGapPreConfigList" .optional (some .ignore) [
    may_ "PosMeasGapPreConfigToAddModList" (.octets none),
    may_ "PosMeasGapPreConfigToReleaseList" (.octets none)],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What these IEs of 9.2.12.31 have in them. -/
def measurementPreconfigurationConfirmContents : List Content := [
    { ie := ["PosMeasGapPreConfigList", "PosMeasGapPreConfigToAddModList"], held := (.holds ["PosMeasGapPreConfigToAddModList"]) },
    { ie := ["PosMeasGapPreConfigList", "PosMeasGapPreConfigToReleaseList"], held := (.holds ["PosMeasGapPreConfigToReleaseList"]) }]

/-- What the sender of 9.2.12.31 says. -/
def measurementPreconfigurationConfirmMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the measurement gap or the PRS processing window of the UE is configured" }]

/-- An example of this message, with what its sender knows. -/
def measurementPreconfigurationConfirmExample : MessageSent "MEASUREMENT PRECONFIGURATION CONFIRM" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "PosMeasGapPreConfigList" [group "PosMeasGapPreConfigToAddModList" [group "PosMeasGapPreConfigToAddModList" []], group "PosMeasGapPreConfigToReleaseList" [group "PosMeasGapPreConfigToReleaseList" []]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the measurement gap or the PRS processing window of the UE is configured" }]

/-! ## 9.2.12.32 MEASUREMENT PRECONFIGURATION REFUSE -/

/-- The table of 9.2.12.32. -/
def measurementPreconfigurationRefuseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.32 says. -/
def measurementPreconfigurationRefuseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the configuration of the measurement gap or of the PRS processing window of the UE was unsuccessful" }]

/-- An example of this message, with what its sender knows. -/
def measurementPreconfigurationRefuseExample : MessageSent "MEASUREMENT PRECONFIGURATION REFUSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the configuration of the measurement gap or of the PRS processing window of the UE was unsuccessful" }]

/-! ## 9.2.12.33 MEASUREMENT ACTIVATION -/

/-- The table of 9.2.12.33. -/
def measurementActivationTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Request Type" (.words ["activate", "deactivate"]) (some .reject),
  .list "PRS Measurement Info List" .optional (some .ignore) "PRS Measurement Info Item" none 1 4 [
    must_ "Point A" (.integer [(0, 3279165)]),
    must_ "MeasPRS Periodicity" (.words ["ms20", "ms40", "ms80", "ms160"]),
    must_ "MeasPRS Offset" (.integer [(0, 159)]),
    must_ "Measurement PRS Length" (.words ["ms1dot5", "ms3", "ms3dot5", "ms4", "ms5dot5", "ms6", "ms10", "ms20"])]]⟩

/-- What the sender of 9.2.12.33 says. -/
def measurementActivationMeanings : List MessageMeaning := [
    { ie := ["PRS Measurement Info List", "MeasPRS Periodicity"], written := .any, fact := "the measurement gap comes with this period, in ms" },
    { ie := ["PRS Measurement Info List", "MeasPRS Offset"], written := .any, fact := "the measurement gap has this offset, in subframes" }]

/-- An example of this message, with what its sender knows. -/
def measurementActivationExample : MessageSent "MEASUREMENT ACTIVATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "Request Type" "activate", list "PRS Measurement Info List" [[num "Point A" 1, word "MeasPRS Periodicity" "ms20", num "MeasPRS Offset" 1, word "Measurement PRS Length" "ms1dot5"]]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the measurement gap comes with this period, in ms", ie := ["PRS Measurement Info List", "MeasPRS Periodicity"], place := [1] },
    { what := "the measurement gap has this offset, in subframes", ie := ["PRS Measurement Info List", "MeasPRS Offset"], place := [1] }]

/-! ## 9.2.12.34 POSITIONING SYSTEM INFORMATION DELIVERY COMMAND -/

/-- The table of 9.2.12.34. -/
def positioningSystemInformationDeliveryCommandTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "NR CGI" (.elsewhere "38.473 9.3.1.12") (some .reject),
  must_ "PosSIType List" (.elsewhere "38.473 9.3.1.278") (some .reject),
  must_ "Confirmed UE ID" (.elsewhere "38.473 9.3.1.5") (some .reject)]⟩

/-- What the sender of 9.2.12.34 says. -/
def positioningSystemInformationDeliveryCommandMeanings : List MessageMeaning := [
    { ie := ["NR CGI"], written := .any, fact := "this identifies the NR cell" }]

/-- An example of this message, with what its sender knows. -/
def positioningSystemInformationDeliveryCommandExample : MessageSent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "NR CGI" 7, num "PosSIType List" 7, num "Confirmed UE ID" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("NR CGI", .reject)]
  facts := [
    { what := "this identifies the NR cell", ie := ["NR CGI"] }]

/-! ## 9.2.12.35 SRS INFORMATION RESERVATION NOTIFICATION -/

/-- The table of 9.2.12.35. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/7 in problems.json. -/
def srsInformationReservationNotificationTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "SRS Reservation Type" (.words ["reserve", "release"]) (some .reject),
  may_ "SRS Information" (.elsewhere "38.473 9.3.1.175") (some .ignore),
  may_ "Preconfigured SRS Information" (.elsewhere "38.473 9.3.1.340") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def srsInformationReservationNotificationExample : MessageSent "SRS INFORMATION RESERVATION NOTIFICATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, word "SRS Reservation Type" "reserve"]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("SRS Reservation Type", .reject)]

end FiveG.F1ap
