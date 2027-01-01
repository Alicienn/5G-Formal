import FiveG.F1ap.Statements

/-! F1AP, delay measurements, QoE, timing synchronisation and cross-link interference: the tables of 38.473 9.2.15.1 to 9.2.18.1, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.15.1 PDC MEASUREMENT INITIATION REQUEST -/

/-- The table of 9.2.15.1. -/
def pdcMeasurementInitiationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "RAN UE PDC Measurement ID" (.integer [(1, 16)]) (some .reject),
  must_ "PDC Report Type" (.words ["OnDemand", "Periodic"]) (some .reject),
  if_ "PDC Measurement Periodicity" (.words ["80ms", "120ms", "160ms", "240ms", "320ms", "480ms", "640ms", "1024ms", "1280ms", "2048ms", "2560ms", "5120ms"]) (some .reject),
  .list "PDC Measurement Quantities" .mandatory (some .reject) "PDC Measurement Quantities" (some .reject) 1 1 [
    must_ "PDC Measurement Quantities Item" (.words ["NR PDC TADV", "gNB RX-TX"])]]⟩

/-- When these IEs of 9.2.15.1 are there. -/
def pdcMeasurementInitiationRequestConditions : List PresenceCondition := [
    { ie := ["PDC Measurement Periodicity"], when := (.is "PDC Report Type" ["Periodic"]) }]

/-- An example of this message, with what its sender knows. -/
def pdcMeasurementInitiationRequestExample : MessageSent "PDC MEASUREMENT INITIATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "Periodic", word "PDC Measurement Periodicity" "80ms", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.15.2 PDC MEASUREMENT INITIATION RESPONSE -/

/-- The table of 9.2.15.2. -/
def pdcMeasurementInitiationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "RAN UE PDC Measurement ID" (.integer [(1, 16)]) (some .reject),
  may_ "PDC Measurement Result" (.elsewhere "38.473 9.3.1.232") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.15.2 says. -/
def pdcMeasurementInitiationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the PDC measurement asked for has begun successfully" }]

/-- An example of this message, with what its sender knows. -/
def pdcMeasurementInitiationResponseExample : MessageSent "PDC MEASUREMENT INITIATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the PDC measurement asked for has begun successfully" }]

/-! ## 9.2.15.3 PDC MEASUREMENT INITIATION FAILURE -/

/-- The table of 9.2.15.3. -/
def pdcMeasurementInitiationFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "RAN UE PDC Measurement ID" (.integer [(1, 16)]) (some .ignore),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.15.3 says. -/
def pdcMeasurementInitiationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the PDC measurement asked for cannot be started" }]

/-- An example of this message, with what its sender knows. -/
def pdcMeasurementInitiationFailureExample : MessageSent "PDC MEASUREMENT INITIATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the PDC measurement asked for cannot be started" }]

/-! ## 9.2.15.4 PDC MEASUREMENT REPORT -/

/-- The table of 9.2.15.4. -/
def pdcMeasurementReportTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "RAN UE PDC Measurement ID" (.integer [(1, 16)]) (some .reject),
  must_ "PDC Measurement Result" (.elsewhere "38.473 9.3.1.232") (some .ignore)]⟩

/-- What the sender of 9.2.15.4 says. -/
def pdcMeasurementReportMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are results of the PDC measurement asked for" }]

/-- An example of this message, with what its sender knows. -/
def pdcMeasurementReportExample : MessageSent "PDC MEASUREMENT REPORT" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "these are results of the PDC measurement asked for" }]

/-! ## 9.2.15.5 PDC MEASUREMENT TERMINATION COMMAND -/

/-- The table of 9.2.15.5. -/
def pdcMeasurementTerminationCommandTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "RAN UE PDC Measurement ID" (.integer [(1, 16)]) (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def pdcMeasurementTerminationCommandExample : MessageSent "PDC MEASUREMENT TERMINATION COMMAND" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.15.6 PDC MEASUREMENT FAILURE INDICATION -/

/-- The table of 9.2.15.6. -/
def pdcMeasurementFailureIndicationTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "RAN UE PDC Measurement ID" (.integer [(1, 16)]) (some .ignore),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- What the sender of 9.2.15.6 says. -/
def pdcMeasurementFailureIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the PDC measurements asked for before can no longer be reported" }]

/-- An example of this message, with what its sender knows. -/
def pdcMeasurementFailureIndicationExample : MessageSent "PDC MEASUREMENT FAILURE INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the PDC measurements asked for before can no longer be reported" }]

/-! ## 9.2.16.1 QOE INFORMATION TRANSFER -/

/-- The table of 9.2.16.1. -/
def qoeInformationTransferTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .list "QoE Information List" .optional (some .ignore) "QoE Information Item" none 1 16 [
    may_ "QoE Metrics" (.elsewhere "38.473 9.3.1.260"),
    .list "DRB List" .optional (some .ignore) "DRB List Item" none 1 64 [
      must_ "DRB ID" (.elsewhere "38.473 9.3.1.8")]]]⟩

/-- What the sender of 9.2.16.1 says. -/
def qoeInformationTransferMeanings : List MessageMeaning := [
    { ie := ["QoE Information List", "DRB List"], written := .any, fact := "the QoE information is about these DRBs" }]

/-- An example of this message, with what its sender knows. -/
def qoeInformationTransferExample : MessageSent "QOE INFORMATION TRANSFER" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "QoE Information List" [[list "DRB List" [[num "DRB ID" 7]]]]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the QoE information is about these DRBs", ie := ["QoE Information List", "DRB List"], place := [1] }]

/-! ## 9.2.16.2 QOE INFORMATION TRANSFER CONTROL -/

/-- The table of 9.2.16.2. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/22 in problems.json. -/
def qoeInformationTransferControlTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .choice "Deactivation Indication" .optional (some .ignore) [
    .group "Per UE" .alternative none [
      .list "Deactivation Indication List" .mandatory none "Deactivation Indication Item" none 1 512 [
        must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
        must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5")]],
    or_ "Deactivate ALL" .parts]]⟩

/-- What the receiver of 9.2.16.2 should do with these IEs. -/
def qoeInformationTransferControlAdvice : List ReceiverDuty := [
    { ie := ["Deactivate ALL"], deed := "deactivates the RAN visible QoE reporting of all the UEs that the gNB-DU serves" }]

/-- An example of this message, with what its sender knows. -/
def qoeInformationTransferControlExample : MessageSent "QOE INFORMATION TRANSFER CONTROL" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, group "Deactivate ALL" []]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject)]

/-! ## 9.2.17.1 TIMING SYNCHRONISATION STATUS REQUEST -/

/-- The table of 9.2.17.1. -/
def timingSynchronisationStatusRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "RAN TSS Request Type" (.words ["start", "stop"]) (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def timingSynchronisationStatusRequestExample : MessageSent "TIMING SYNCHRONISATION STATUS REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, word "RAN TSS Request Type" "start"]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("RAN TSS Request Type", .reject)]

/-! ## 9.2.17.2 TIMING SYNCHRONISATION STATUS RESPONSE -/

/-- The table of 9.2.17.2.
Differs: FiveG.F1ap.f1RemovalResponseTable, FiveG.F1ap.multicastCommonConfigurationResponseTable, FiveG.F1ap.bapMappingConfigurationAcknowledgeTable, FiveG.F1ap.gnbDuResourceConfigurationAcknowledgeTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def timingSynchronisationStatusResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.17.2 says. -/
def timingSynchronisationStatusResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the request to start or to stop the reporting of the RAN timing synchronisation status is confirmed" }]

/-- An example of this message, with what its sender knows. -/
def timingSynchronisationStatusResponseExample : MessageSent "TIMING SYNCHRONISATION STATUS RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Criticality Diagnostics", .ignore)]
  facts := [
    { what := "the request to start or to stop the reporting of the RAN timing synchronisation status is confirmed" }]

/-! ## 9.2.17.3 TIMING SYNCHRONISATION STATUS FAILURE -/

/-- The table of 9.2.17.3.
Differs: FiveG.F1ap.f1RemovalFailureTable, FiveG.F1ap.multicastCommonConfigurationRefuseTable, FiveG.F1ap.prsConfigurationFailureTable, FiveG.F1ap.trpInformationFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def timingSynchronisationStatusFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.17.3 says. -/
def timingSynchronisationStatusFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the reporting of the RAN timing synchronisation status cannot be started" }]

/-- An example of this message, with what its sender knows. -/
def timingSynchronisationStatusFailureExample : MessageSent "TIMING SYNCHRONISATION STATUS FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the reporting of the RAN timing synchronisation status cannot be started" }]

/-! ## 9.2.17.4 TIMING SYNCHRONISATION STATUS REPORT -/

/-- The table of 9.2.17.4. -/
def timingSynchronisationStatusReportTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "RAN Timing Synchronisation Status Information" (.elsewhere "38.473 9.3.1.298") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def timingSynchronisationStatusReportExample : MessageSent "TIMING SYNCHRONISATION STATUS REPORT" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "RAN Timing Synchronisation Status Information" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("RAN Timing Synchronisation Status Information", .ignore)]

/-! ## 9.2.18.1 CLI INDICATION -/

/-- The table of 9.2.18.1. -/
def cliIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "CLI Measurement Result List" .optional (some .ignore) "CLI Measurement Result Item" none 1 512 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    may_ "SSB Index" (.integer [(0, 63)]),
    may_ "NZP CSI-RS Resource Indication" (.integer [(1, 64)]),
    may_ "CLI Mitigation Indication" (.words ["true"])],
  may_ "SRS Resource Indication" (.words ["true"]) (some .ignore)]⟩

/-- What the sender of 9.2.18.1 says. -/
def cliIndicationMeanings : List MessageMeaning := [
    { ie := ["CLI Measurement Result List", "SSB Index"], written := .any, fact := "it is the strongest DL SSB beam" },
    { ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], written := .any, fact := "it is the strongest DL beam of NZP CSI-RS, by the relative index of the CSI-RS resource in the set of resources that was signalled" },
    { ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], written := (.word "true"), fact := "CLI has to be mitigated" },
    { ie := ["SRS Resource Indication"], written := (.word "true"), fact := "the information on the SRS resource configuration is needed" }]

/-- An example of this message, with what its sender knows. -/
def cliIndicationExample : MessageSent "CLI INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "CLI Measurement Result List" [[num "Cell ID" 7, num "SSB Index" 1, num "NZP CSI-RS Resource Indication" 1, word "CLI Mitigation Indication" "true"]], word "SRS Resource Indication" "true"]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("CLI Measurement Result List", .ignore)]
  facts := [
    { what := "it is the strongest DL SSB beam", ie := ["CLI Measurement Result List", "SSB Index"], place := [1] },
    { what := "it is the strongest DL beam of NZP CSI-RS, by the relative index of the CSI-RS resource in the set of resources that was signalled", ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], place := [1] },
    { what := "CLI has to be mitigated", ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], place := [1] },
    { what := "the information on the SRS resource configuration is needed", ie := ["SRS Resource Indication"] }]

end FiveG.F1ap
