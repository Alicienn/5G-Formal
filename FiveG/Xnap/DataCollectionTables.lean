import FiveG.Xnap.Events

/-! XnAP, data collection, OD-SIB1, CLI and SCG failures: the tables of 38.423 9.1.3.26 to 9.1.3.35, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. Where the ASN.1 of 9.3 differs from a table, its value is taken, as 9.3.1 says; the comment of the table names the difference, which `problems/problems.json` has. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.3.26 DATA COLLECTION REQUEST -/

/-- The table of 9.1.3.26. -/
def dataCollectionRequestTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  if_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .ignore),
  must_ "Registration Request for Data Collection" (.words ["start", "stop"]) (some .reject),
  if_ "Report Characteristics for Data Collection" (.bits 32 32) (some .reject),
  .list "Cell To Report List for Data Collection" .optional (some .ignore) "" none 1 16384 [
    must_ "Cell ID" (.elsewhere "38.423 9.2.2.27"),
    .list "Slice To Report List for Data Collection" .optional (some .ignore) "" none 1 12 [
      must_ "PLMN Identity" (.elsewhere "38.423 9.2.2.4"),
      .list "S-NSSAI List" .mandatory none "" none 1 1024 [
        must_ "S-NSSAI" (.elsewhere "38.423 9.2.3.21")]]],
  may_ "Reporting Periodicity for Data Collection" (.words ["500ms", "1000ms", "2000ms", "5000ms", "10000ms"]) (some .ignore),
  may_ "Requested Prediction Time" (.integer [(1, 60)]) (some .ignore),
  may_ "UE Trajectory Collection Configuration" (.elsewhere "38.423 9.2.3.185") (some .ignore),
  may_ "UE Performance Collection Configuration" (.elsewhere "38.423 9.2.3.186") (some .ignore)]⟩

/-- When these IEs of 9.1.3.26 are there, and that they are not there otherwise. -/
def dataCollectionRequestConditions : List PresenceCondition := [
    { ie := ["NG-RAN node2 Measurement ID"], when := (.is "Registration Request for Data Collection" ["stop"]) },
    { ie := ["Report Characteristics for Data Collection"], when := (.is "Registration Request for Data Collection" ["start"]) }]

/-- What the message of 9.1.3.26, and the values of its IEs, say. -/
def dataCollectionRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the reporting of the information of this message is to start, with the parameters that it gives" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" },
    { ie := ["Registration Request for Data Collection"], written := .any, fact := "this is the kind of request for which the information is needed" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 1 true), fact := "NG-RAN node2 is asked to report this: the predicted radio resource status" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 1 false), fact := "NG-RAN node2 is asked to report this: the predicted radio resource status", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 2 true), fact := "NG-RAN node2 is asked to report this: the predicted number of active UEs" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 2 false), fact := "NG-RAN node2 is asked to report this: the predicted number of active UEs", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 3 true), fact := "NG-RAN node2 is asked to report this: the predicted RRC connections" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 3 false), fact := "NG-RAN node2 is asked to report this: the predicted RRC connections", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 4 true), fact := "NG-RAN node2 is asked to report this: the average UE throughput in DL" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 4 false), fact := "NG-RAN node2 is asked to report this: the average UE throughput in DL", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 5 true), fact := "NG-RAN node2 is asked to report this: the average UE throughput in UL" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 5 false), fact := "NG-RAN node2 is asked to report this: the average UE throughput in UL", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 6 true), fact := "NG-RAN node2 is asked to report this: the average packet delay" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 6 false), fact := "NG-RAN node2 is asked to report this: the average packet delay", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 7 true), fact := "NG-RAN node2 is asked to report this: the average packet drop in DL" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 7 false), fact := "NG-RAN node2 is asked to report this: the average packet drop in DL", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 8 true), fact := "NG-RAN node2 is asked to report this: the energy cost" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 8 false), fact := "NG-RAN node2 is asked to report this: the energy cost", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 9 true), fact := "NG-RAN node2 is asked to report this: the measured UE trajectory" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 9 false), fact := "NG-RAN node2 is asked to report this: the measured UE trajectory", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 10 true), fact := "NG-RAN node2 is asked to report this: the average packet loss in UL" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 10 false), fact := "NG-RAN node2 is asked to report this: the average packet loss in UL", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 11 true), fact := "NG-RAN node2 is asked to report this: the predicted slice available capacity" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 11 false), fact := "NG-RAN node2 is asked to report this: the predicted slice available capacity", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 12 true), fact := "NG-RAN node2 is asked to report this: the average UE throughput in DL of slices" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 12 false), fact := "NG-RAN node2 is asked to report this: the average UE throughput in DL of slices", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 13 true), fact := "NG-RAN node2 is asked to report this: the average UE throughput in UL of slices" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 13 false), fact := "NG-RAN node2 is asked to report this: the average UE throughput in UL of slices", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 14 true), fact := "NG-RAN node2 is asked to report this: the average packet delay of slices" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 14 false), fact := "NG-RAN node2 is asked to report this: the average packet delay of slices", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 15 true), fact := "NG-RAN node2 is asked to report this: the average packet drop in DL of slices" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 15 false), fact := "NG-RAN node2 is asked to report this: the average packet drop in DL of slices", so := false },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 16 true), fact := "NG-RAN node2 is asked to report this: the average packet loss in UL of slices" },
    { ie := ["Report Characteristics for Data Collection"], written := (.bit 16 false), fact := "NG-RAN node2 is asked to report this: the average packet loss in UL of slices", so := false },
    { ie := ["Cell To Report List for Data Collection"], written := .any, fact := "the request applies to these cells" },
    { ie := ["Cell To Report List for Data Collection", "Cell ID"], written := .any, fact := "this is the identity of an NR cell" },
    { ie := ["Cell To Report List for Data Collection", "Slice To Report List for Data Collection"], written := .any, fact := "the request applies to these S-NSSAIs" },
    { ie := ["Cell To Report List for Data Collection", "Slice To Report List for Data Collection", "PLMN Identity"], written := .any, fact := "the cell broadcasts this PLMN" },
    { ie := ["Reporting Periodicity for Data Collection"], written := .any, fact := "this period can be used to report the objects asked for" },
    { ie := ["Requested Prediction Time"], written := .any, fact := "the predictions are wanted for the moment that comes so many seconds after this message is received, and, in periodic reporting, one period later with each further DATA COLLECTION UPDATE" }]

/-- What the receiver does with these IEs of 9.1.3.26, or does not do. -/
def dataCollectionRequestDuties : List ReceiverDuty := [
    { ie := ["Report Characteristics for Data Collection"], deed := "takes account of a bit after the sixteenth one", yes := false },
    { ie := ["Reporting Periodicity for Data Collection"], deed := "averages an object, for which it supports this, over another length than this period", yes := false }]

/-- An example of this message, with what its sender knows. -/
def dataCollectionRequestExample : MessageSent "DATA COLLECTION REQUEST" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, word "Registration Request for Data Collection" "stop"]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Measurement ID", .reject), ("Registration Request for Data Collection", .reject)]
  facts := [
    { what := "the reporting of the information of this message is to start, with the parameters that it gives" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.27 DATA COLLECTION RESPONSE -/

/-- The table of 9.1.3.27. -/
def dataCollectionResponseTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  .list "Node Measurement Initiation Result List" .optional (some .reject) "" none 1 124 [
    must_ "Node Measurement Failed Report Characteristics" (.bits 32 32),
    must_ "Cause" (.elsewhere "38.423 9.2.3.2")],
  .list "Cell Measurement Initiation Result List" .optional (some .reject) "" none 1 16384 [
    must_ "Cell ID" (.elsewhere "38.423 9.2.2.27"),
    .list "Cell Measurement Failure Cause List" .optional none "" none 1 124 [
      must_ "Cell Measurement Failed Report Characteristics" (.bits 32 32),
      must_ "Cause" (.elsewhere "38.423 9.2.3.2")],
    may_ "Slice Measurement Initiation Result" (.elsewhere "38.423 9.2.3.235") (some .reject)],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.3.27, and the values of its IEs, say. -/
def dataCollectionResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the reporting has started with success for all the measurement objects that it includes, or for a part of them" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" },
    { ie := ["Node Measurement Initiation Result List"], written := .any, fact := "these are measurement objects that could not be started in the node" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 1 true), fact := "NG-RAN node2 could not start to measure this: the energy cost" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 1 false), fact := "NG-RAN node2 could not start to measure this: the energy cost", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 2 true), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in DL" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 2 false), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in DL", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 3 true), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in UL" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 3 false), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in UL", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 4 true), fact := "NG-RAN node2 could not start to measure this: the average packet delay" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 4 false), fact := "NG-RAN node2 could not start to measure this: the average packet delay", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 5 true), fact := "NG-RAN node2 could not start to measure this: the average packet drop in DL" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 5 false), fact := "NG-RAN node2 could not start to measure this: the average packet drop in DL", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 6 true), fact := "NG-RAN node2 could not start to measure this: the measured UE trajectory" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 6 false), fact := "NG-RAN node2 could not start to measure this: the measured UE trajectory", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 7 true), fact := "NG-RAN node2 could not start to measure this: the average packet loss in UL" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 7 false), fact := "NG-RAN node2 could not start to measure this: the average packet loss in UL", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 8 true), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in DL of slices" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 8 false), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in DL of slices", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 9 true), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in UL of slices" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 9 false), fact := "NG-RAN node2 could not start to measure this: the average UE throughput in UL of slices", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 10 true), fact := "NG-RAN node2 could not start to measure this: the average packet delay of slices" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 10 false), fact := "NG-RAN node2 could not start to measure this: the average packet delay of slices", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 11 true), fact := "NG-RAN node2 could not start to measure this: the average packet drop in DL of slices" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 11 false), fact := "NG-RAN node2 could not start to measure this: the average packet drop in DL of slices", so := false },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 12 true), fact := "NG-RAN node2 could not start to measure this: the average packet loss in UL of slices" },
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], written := (.bit 12 false), fact := "NG-RAN node2 could not start to measure this: the average packet loss in UL of slices", so := false },
    { ie := ["Node Measurement Initiation Result List", "Cause"], written := .any, fact := "for this cause the measurement of these objects cannot start" },
    { ie := ["Cell Measurement Initiation Result List"], written := .any, fact := "these are, for each cell, measurement objects that could not be started" },
    { ie := ["Cell Measurement Initiation Result List", "Cell ID"], written := .any, fact := "this is the identity of an NR cell" },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List"], written := .any, fact := "NG-RAN node2 could not start the measurement in the cell for one or more of the objects that were asked for" },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cell Measurement Failed Report Characteristics"], written := (.bit 1 true), fact := "NG-RAN node2 could not start to measure this: the predicted radio resource status" },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cell Measurement Failed Report Characteristics"], written := (.bit 1 false), fact := "NG-RAN node2 could not start to measure this: the predicted radio resource status", so := false },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cell Measurement Failed Report Characteristics"], written := (.bit 2 true), fact := "NG-RAN node2 could not start to measure this: the predicted number of active UEs" },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cell Measurement Failed Report Characteristics"], written := (.bit 2 false), fact := "NG-RAN node2 could not start to measure this: the predicted number of active UEs", so := false },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cell Measurement Failed Report Characteristics"], written := (.bit 3 true), fact := "NG-RAN node2 could not start to measure this: the predicted RRC connections" },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cell Measurement Failed Report Characteristics"], written := (.bit 3 false), fact := "NG-RAN node2 could not start to measure this: the predicted RRC connections", so := false },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cause"], written := .any, fact := "for this cause the measurement of these objects cannot start" },
    { ie := ["Cell Measurement Initiation Result List", "Slice Measurement Initiation Result"], written := .any, fact := "these are, for each slice, measurement objects that could not be started" }]

/-- What the receiver does with these IEs of 9.1.3.27, or does not do. -/
def dataCollectionResponseDuties : List ReceiverDuty := [
    { ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], deed := "takes account of a bit after the twelfth one", yes := false },
    { ie := ["Cell Measurement Initiation Result List", "Cell Measurement Failure Cause List", "Cell Measurement Failed Report Characteristics"], deed := "takes account of a bit after the third one", yes := false }]

/-- An example of this message, with what its sender knows. -/
def dataCollectionResponseExample : MessageSent "DATA COLLECTION RESPONSE" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Measurement ID", .reject), ("NG-RAN node2 Measurement ID", .reject)]
  facts := [
    { what := "the reporting has started with success for all the measurement objects that it includes, or for a part of them" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.28 DATA COLLECTION FAILURE -/

/-- The table of 9.1.3.28.
Differs: FiveG.Xnap.resourceStatusFailureTable, of another clause: a correction of one leaves the other -/
def dataCollectionFailureTable : Table := ⟨.reject, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore)]⟩

/-- What the message of 9.1.3.28, and the values of its IEs, say. -/
def dataCollectionFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the reporting cannot start for any object that was asked for" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def dataCollectionFailureExample : MessageSent "DATA COLLECTION FAILURE" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .reject), ("NG-RAN node1 Measurement ID", .reject), ("NG-RAN node2 Measurement ID", .reject)]
  facts := [
    { what := "the reporting cannot start for any object that was asked for" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.29 DATA COLLECTION UPDATE -/

/-- The table of 9.1.3.29. -/
def dataCollectionUpdateTable : Table := ⟨.ignore, [
  must_ "NG-RAN node1 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  must_ "NG-RAN node2 Measurement ID" (.integer [(1, 4095)]) (some .reject),
  .list "Cell Measurement Result for Data Collection List" .optional (some .ignore) "" none 1 16384 [
    must_ "Cell ID" (.elsewhere "38.423 9.2.2.27"),
    may_ "Predicted Radio Resource Status" (.elsewhere "38.423 9.2.2.50"),
    may_ "Predicted Number of Active UEs" (.elsewhere "38.423 9.2.2.62"),
    may_ "Predicted RRC Connections" (.elsewhere "38.423 9.2.2.56"),
    may_ "Predicted Slice Available Capacity Group" (.elsewhere "38.423 9.2.3.237") (some .ignore)],
  .list "UE Associated Info Result List" .optional (some .ignore) "" none 1 16 [
    must_ "UE Assistant Identifier" (.elsewhere "38.423 9.2.3.16"),
    may_ "UE Performance" (.elsewhere "38.423 9.2.3.179"),
    may_ "Measured UE Trajectory" (.elsewhere "38.423 9.2.3.182"),
    may_ "Slice UE Performance" (.elsewhere "38.423 9.2.3.236") (some .ignore)],
  .group "Node Associated Info Result" .optional (some .ignore) [
    may_ "Energy Cost" (.integer [(0, 10000)])]]⟩

/-- When these IEs of 9.1.3.29 are there, and that they are not there otherwise. -/
def dataCollectionUpdateConditions : List PresenceCondition := [
    { ie := ["Cell Measurement Result for Data Collection List", "Predicted Radio Resource Status", "ng-eNB"], when := (.not .always), whenever := false },
    { ie := ["Cell Measurement Result for Data Collection List", "Predicted Radio Resource Status", "gNB", "MIMO PRB usage Information"], when := (.not .always), whenever := false },
    { ie := ["Cell Measurement Result for Data Collection List", "Predicted Radio Resource Status", "gNB", "SSB Area Radio Resource Status List", "DL scheduling PDCCH CCE usage"], when := (.not .always), whenever := false },
    { ie := ["Cell Measurement Result for Data Collection List", "Predicted Radio Resource Status", "gNB", "SSB Area Radio Resource Status List", "UL scheduling PDCCH CCE usage"], when := (.not .always), whenever := false }]

/-- What the message of 9.1.3.29, and the values of its IEs, say. -/
def dataCollectionUpdateMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the information that was asked for" },
    { ie := ["NG-RAN node1 Measurement ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["NG-RAN node2 Measurement ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" },
    { ie := ["Cell Measurement Result for Data Collection List", "Cell ID"], written := .any, fact := "this is the identity of an NR cell" },
    { ie := ["UE Associated Info Result List", "UE Assistant Identifier"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["UE Associated Info Result List", "Measured UE Trajectory"], written := .any, fact := "it is about cells to which the UE has connected" },
    { ie := ["Node Associated Info Result", "Energy Cost"], written := .any, fact := "this is the index of the energy consumption measured for the node, from 0 for the least measured to 10000 for the most" }]

/-- An example of this message, with what its sender knows. -/
def dataCollectionUpdateExample : MessageSent "DATA COLLECTION UPDATE" where
  ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, list "Cell Measurement Result for Data Collection List" [[num "Cell ID" 7, num "Predicted Radio Resource Status" 7]]]
  criticality := [("Message Type", .ignore), ("NG-RAN node1 Measurement ID", .reject), ("NG-RAN node2 Measurement ID", .reject)]
  facts := [
    { what := "this is the information that was asked for" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] }]

/-! ## 9.1.3.30 OD-SIB1 CONFIGURATION PROVISION REQUEST -/

/-- The table of 9.1.3.30. -/
def odSib1ConfigurationProvisionRequestTable : Table := ⟨.reject, [
  .choice "Request Type" .mandatory (some .reject) [
    .group "Start" .alternative none [
      must_ "OD-SIB1 Configuration" (.octets none),
      must_ "NES Cell ID" (.elsewhere "38.423 9.2.2.7"),
      may_ "Cell A ID" (.elsewhere "38.423 9.2.2.7")],
    .group "Stop" .alternative none [
      must_ "NES Cell ID" (.elsewhere "38.423 9.2.2.7")]],
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What these IEs of 9.1.3.30 have in them. -/
def odSib1ConfigurationProvisionRequestContents : List Content := [
    { ie := ["Start", "OD-SIB1 Configuration"], held := (.holds ["OD-SIB1-Config"]) }]

/-- What the message of 9.1.3.30, and the values of its IEs, say. -/
def odSib1ConfigurationProvisionRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks to start or to stop the provision of an OD-SIB1 configuration" }]

/-- An example of this message, with what its sender knows. -/
def odSib1ConfigurationProvisionRequestExample : MessageSent "OD-SIB1 CONFIGURATION PROVISION REQUEST" where
  ies := [group "Start" [group "OD-SIB1 Configuration" [group "OD-SIB1-Config" []], num "NES Cell ID" 7]]
  criticality := [("Message Type", .reject), ("CHOICE Request Type", .reject)]
  facts := [
    { what := "the sender asks to start or to stop the provision of an OD-SIB1 configuration" }]

/-! ## 9.1.3.31 OD-SIB1 CONFIGURATION PROVISION RESPONSE -/

/-- The table of 9.1.3.31. -/
def odSib1ConfigurationProvisionResponseTable : Table := ⟨.reject, [
  must_ "NES Cell ID" (.elsewhere "38.423 9.2.2.7") (some .reject),
  may_ "Cell A ID" (.elsewhere "38.423 9.2.2.7") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.31, and the values of its IEs, say. -/
def odSib1ConfigurationProvisionResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "NG-RAN node2 will provide the OD-SIB1 configuration as NG-RAN node1 asked" }]

/-- An example of this message, with what its sender knows. -/
def odSib1ConfigurationProvisionResponseExample : MessageSent "OD-SIB1 CONFIGURATION PROVISION RESPONSE" where
  ies := [num "NES Cell ID" 7]
  criticality := [("Message Type", .reject), ("NES Cell ID", .reject)]
  facts := [
    { what := "NG-RAN node2 will provide the OD-SIB1 configuration as NG-RAN node1 asked" }]

/-! ## 9.1.3.32 OD-SIB1 CONFIGURATION PROVISION FAILURE -/

/-- The table of 9.1.3.32. -/
def odSib1ConfigurationProvisionFailureTable : Table := ⟨.reject, [
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  must_ "NES Cell ID" (.elsewhere "38.423 9.2.2.7") (some .reject),
  may_ "Cell A ID" (.elsewhere "38.423 9.2.2.7") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.32, and the values of its IEs, say. -/
def odSib1ConfigurationProvisionFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "NG-RAN node2 cannot provide the OD-SIB1 configuration as NG-RAN node1 asked" }]

/-- An example of this message, with what its sender knows. -/
def odSib1ConfigurationProvisionFailureExample : MessageSent "OD-SIB1 CONFIGURATION PROVISION FAILURE" where
  ies := [num "Cause" 7, num "NES Cell ID" 7]
  criticality := [("Message Type", .reject), ("Cause", .ignore), ("NES Cell ID", .reject)]
  facts := [
    { what := "NG-RAN node2 cannot provide the OD-SIB1 configuration as NG-RAN node1 asked" }]

/-! ## 9.1.3.33 OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE -/

/-- The table of 9.1.3.33. -/
def odSib1ConfigurationProvisionStatusUpdateTable : Table := ⟨.ignore, [
  must_ "NES Cell ID" (.elsewhere "38.423 9.2.2.7") (some .reject),
  may_ "Cell A ID" (.elsewhere "38.423 9.2.2.7") (some .ignore),
  must_ "Provision Status" (.words ["stopped"]) (some .reject),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.33, and the values of its IEs, say. -/
def odSib1ConfigurationProvisionStatusUpdateMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the provision of an OD-SIB1 configuration, admitted before, is being stopped" },
    { ie := ["Provision Status"], written := .any, fact := "this is the status of the transmission of the OD-SIB1 configuration" }]

/-- An example of this message, with what its sender knows. -/
def odSib1ConfigurationProvisionStatusUpdateExample : MessageSent "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE" where
  ies := [num "NES Cell ID" 7, word "Provision Status" "stopped"]
  criticality := [("Message Type", .ignore), ("NES Cell ID", .reject), ("Provision Status", .reject)]
  facts := [
    { what := "the provision of an OD-SIB1 configuration, admitted before, is being stopped" },
    { what := "this is the status of the transmission of the OD-SIB1 configuration", ie := ["Provision Status"] }]

/-! ## 9.1.3.34 CLI INDICATION -/

/-- The table of 9.1.3.34. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the criticality of the SRS Resource Indication is ignore (38.423/5). -/
def cliIndicationTable : Table := ⟨.ignore, [
  .list "CLI Measurement Result List" .optional (some .ignore) "" none 1 16384 [
    must_ "Cell ID" (.elsewhere "38.423 9.2.2.27"),
    may_ "SSB Index" (.integer [(0, 63)]),
    may_ "NZP CSI-RS Resource Indication" (.integer [(1, 64)]),
    may_ "CLI Mitigation Indication" (.words ["true"])],
  may_ "SRS Resource Indication" (.words ["true"]) (some .ignore)]⟩

/-- What the message of 9.1.3.34, and the values of its IEs, say. -/
def cliIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration" },
    { ie := ["CLI Measurement Result List", "SSB Index"], written := .any, fact := "this is the strongest SSB beam in DL" },
    { ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], written := .any, fact := "this is the strongest NZP CSI-RS beam in DL, by its index within the set of CSI-RS resources that was signalled" },
    { ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], written := .any, fact := "the CLI needs mitigation" },
    { ie := ["SRS Resource Indication"], written := .any, fact := "information on the SRS resource configuration is needed" }]

/-- An example of this message, with what its sender knows. -/
def cliIndicationExample : MessageSent "CLI INDICATION" where
  ies := []
  criticality := [("Message Type", .ignore)]
  facts := [
    { what := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration" }]

/-! ## 9.1.3.35 SCG FAILURE INDICATION -/

/-- The table of 9.1.3.35. -/
def scgFailureIndicationTable : Table := ⟨.ignore, [
  must_ "Target NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  must_ "SCG Failure Report Container" (.octets none) (some .ignore),
  may_ "Failure Type" (.words ["Too Late CPC Execution", "CPC/CPA Execution to wrong PSCell"]) (some .ignore)]⟩

/-- What these IEs of 9.1.3.35 have in them. -/
def scgFailureIndicationContents : List Content := [
    { ie := ["SCG Failure Report Container"], held := (.holds ["SCGFailureInformation of TS 38.331"]) }]

/-- What the message of 9.1.3.35, and the values of its IEs, say. -/
def scgFailureIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "an SCG failure occurred while a CHO with a candidate SCG was configured" },
    { ie := ["Target NG-RAN node UE XnAP ID"], written := .any, fact := "the candidate target NG-RAN node allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def scgFailureIndicationExample : MessageSent "SCG FAILURE INDICATION" where
  ies := [num "Target NG-RAN node UE XnAP ID" 7, group "SCG Failure Report Container" [group "SCGFailureInformation of TS 38.331" []]]
  criticality := [("Message Type", .ignore), ("Target NG-RAN node UE XnAP ID", .ignore), ("SCG Failure Report Container", .ignore)]
  facts := [
    { what := "an SCG failure occurred while a CHO with a candidate SCG was configured" },
    { what := "the candidate target NG-RAN node allocated this ID", ie := ["Target NG-RAN node UE XnAP ID"] }]

end FiveG.Xnap
