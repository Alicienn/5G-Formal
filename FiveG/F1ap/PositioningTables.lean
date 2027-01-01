import FiveG.F1ap.Statements

/-! F1AP, positioning measurements and TRP information: the tables of 38.473 9.2.12.1 to 9.2.12.12, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.12.1 POSITIONING ASSISTANCE INFORMATION CONTROL -/

/-- The table of 9.2.12.1. -/
def positioningAssistanceInformationControlTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Positioning Assistance Information" (.octets none) (some .reject),
  may_ "Broadcast" (.words ["start", "stop"]) (some .reject),
  may_ "Positioning Broadcast Cells" (.elsewhere "38.473 9.3.1.191") (some .reject),
  may_ "Routing ID" (.octets none) (some .reject)]⟩

/-- What these IEs of 9.2.12.1 have in them. -/
def positioningAssistanceInformationControlContents : List Content := [
    { ie := ["Positioning Assistance Information"], held := (.holds ["Assistance Information"]) }]

/-- An example of this message, with what its sender knows. -/
def positioningAssistanceInformationControlExample : MessageSent "POSITIONING ASSISTANCE INFORMATION CONTROL" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, group "Positioning Assistance Information" [group "Assistance Information" []]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("Positioning Assistance Information", .reject)]

/-! ## 9.2.12.2 POSITIONING ASSISTANCE INFORMATION FEEDBACK -/

/-- The table of 9.2.12.2. -/
def positioningAssistanceInformationFeedbackTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  may_ "Positioning Assistance Information Failure List" (.octets none) (some .reject),
  may_ "Positioning Broadcast Cells" (.elsewhere "38.473 9.3.1.191") (some .reject),
  may_ "Routing ID" (.octets none) (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What these IEs of 9.2.12.2 have in them. -/
def positioningAssistanceInformationFeedbackContents : List Content := [
    { ie := ["Positioning Assistance Information Failure List"], held := (.holds ["Assistance Information Failure List"]) }]

/-- What the sender of 9.2.12.2 says. -/
def positioningAssistanceInformationFeedbackMeanings : List MessageMeaning := [
    { ie := ["Positioning Broadcast Cells"], written := .any, fact := "what the Positioning Assistance Information Failure List IE says is about these cells" }]

/-- An example of this message, with what its sender knows. -/
def positioningAssistanceInformationFeedbackExample : MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, group "Positioning Assistance Information Failure List" [group "Assistance Information Failure List" []], num "Positioning Broadcast Cells" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("Positioning Assistance Information Failure List", .reject)]
  facts := [
    { what := "what the Positioning Assistance Information Failure List IE says is about these cells", ie := ["Positioning Broadcast Cells"] }]

/-! ## 9.2.12.3 POSITIONING MEASUREMENT REQUEST -/

/-- The table of 9.2.12.3. -/
def positioningMeasurementRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "LMF Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "RAN Measurement ID" (.integer [(1, 65536)]) (some .reject),
  .list "TRP Measurement Request List" .mandatory (some .reject) "TRP Measurement Request Item" none 1 64 [
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    may_ "Search Window Information" (.elsewhere "38.473 9.3.1.204"),
    may_ "NR CGI" (.elsewhere "38.473 9.3.1.12") (some .ignore),
    may_ "AoA Search Window Information" (.elsewhere "38.473 9.3.1.238") (some .ignore),
    may_ "Number of TRP Rx TEGs" (.words ["2", "3", "4", "6", "8"]) (some .ignore),
    may_ "Number of TRP RxTx TEGs" (.words ["2", "3", "4", "6", "8"]) (some .ignore)],
  must_ "Positioning Report Characteristics" (.words ["OnDemand", "Periodic"]) (some .reject),
  if_ "Positioning Measurement Periodicity" (.words ["120ms", "240ms", "480ms", "640ms", "1024ms", "2048ms", "5120ms", "10240ms", "1min", "6min", "12min", "30min", "20480ms", "40960ms", "extended"]) (some .reject),
  .list "Positioning Measurement Quantities" .mandatory (some .reject) "Positioning Measurement Quantities Item" none 1 16384 [
    must_ "Positioning Measurement Type" (.words ["gNB RX-TX", "UL-SRS-RSRP", "UL AoA", "UL RTOA", "Multiple UL AoA", "UL SRS-RSRPP", "UL-RSCP", "UL SRS-TDCT"]),
    may_ "Timing Reporting Granularity Factor" (.integer [(0, 5)]),
    may_ "Timing Reporting Granularity Factor Extended" (.integer [(-6, -1)]) (some .ignore),
    may_ "Channel Response Information" (.elsewhere "38.473 9.3.1.364") (some .ignore)],
  may_ "SFN Initialisation Time" (.elsewhere "38.473 9.3.1.183") (some .ignore),
  may_ "SRS Configuration" (.elsewhere "38.473 9.3.1.192") (some .ignore),
  may_ "Measurement Beam Information Request" (.words ["true"]) (some .ignore),
  may_ "System Frame Number" (.integer [(0, 1023)]) (some .ignore),
  may_ "Slot Number" (.integer [(0, 79)]) (some .ignore),
  if_ "Measurement Periodicity Extended" (.words ["160ms", "320ms", "1280ms", "2560ms", "61440ms", "81920ms", "368640ms", "737280ms", "1843200ms"]) (some .reject),
  may_ "Response Time" (.elsewhere "38.473 9.3.1.242") (some .ignore),
  may_ "Measurement Characteristics Request Indicator" (.elsewhere "38.473 9.3.1.254") (some .ignore),
  may_ "Measurement Time Occasion" (.words ["o1", "o4"]) (some .ignore),
  may_ "Positioning Measurement Amount" (.words ["0", "1", "2", "4", "8", "16", "32", "64"]) (some .ignore),
  may_ "Time Window Information Measurement List" (.elsewhere "38.473 9.3.1.334") (some .ignore)]⟩

/-- When these IEs of 9.2.12.3 are there. -/
def positioningMeasurementRequestConditions : List PresenceCondition := [
    { ie := ["Positioning Measurement Periodicity"], when := (.is "Positioning Report Characteristics" ["Periodic"]) },
    { ie := ["Measurement Periodicity Extended"], when := (.is "Positioning Measurement Periodicity" ["extended"]) },
    { ie := ["Positioning Measurement Quantities", "Channel Response Information"], when := (.is "Positioning Measurement Type" ["UL SRS-TDCT"]), whenever := false }]

/-- What these IEs of 9.2.12.3 have in them. -/
def positioningMeasurementRequestContents : List Content := [
    { ie := ["Positioning Measurement Periodicity"], held := (.noneOf [.word "120ms", .word "240ms", .word "480ms", .word "1024ms", .word "2048ms", .word "1min", .word "6min", .word "12min", .word "30min"]) },
    { ie := ["Positioning Measurement Quantities", "Positioning Measurement Type"], held := (.noneOf [.word "UL-RSCP"]), when := (.top (.not (.inside "Positioning Measurement Quantities" (.is "Positioning Measurement Type" ["UL RTOA", "gNB RX-TX"])))) }]

/-- What the sender of 9.2.12.3 says. -/
def positioningMeasurementRequestMeanings : List MessageMeaning := [
    { ie := ["TRP Measurement Request List", "NR CGI"], written := .any, fact := "the TRP that the TRP ID IE gives is in this cell" },
    { ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], written := .any, fact := "it is the factor of TS 38.133" },
    { ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor Extended"], written := .any, fact := "a value -n stands for kminusn of TS 38.133" },
    { ie := ["Positioning Measurement Amount"], written := (.word "0"), fact := "the periodic reporting has no end" }]

/-- What the receiver of 9.2.12.3 does with these IEs. -/
def positioningMeasurementRequestDuties : List ReceiverDuty := [
    { ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], deed := "uses the IE", when := (.has "Timing Reporting Granularity Factor Extended"), yes := false },
    { ie := ["Measurement Beam Information Request"], deed := "uses the IE", when := (.has "Measurement Characteristics Request Indicator"), yes := false },
    { ie := ["Response Time"], deed := "uses the IE", when := (.is "Positioning Report Characteristics" ["Periodic"]), yes := false },
    { ie := ["Positioning Measurement Amount"], deed := "uses the IE", when := (.is "Positioning Report Characteristics" ["OnDemand"]), yes := false }]

/-- What may be done with these IEs of 9.2.12.3. -/
def positioningMeasurementRequestLiberties : List ReceiverDuty := [
    { ie := ["SFN Initialisation Time"], deed := "takes its own SFN initialisation time for the value of the IE", when := (.not (.has "SFN Initialisation Time")) }]

/-- An example of this message, with what its sender knows. -/
def positioningMeasurementRequestExample : MessageSent "POSITIONING MEASUREMENT REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7, num "NR CGI" 7]], word "Positioning Report Characteristics" "Periodic", word "Positioning Measurement Periodicity" "extended", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "UL SRS-TDCT", num "Timing Reporting Granularity Factor" 1, below "Timing Reporting Granularity Factor Extended" 6, num "Channel Response Information" 7]], word "Measurement Beam Information Request" "true", word "Measurement Periodicity Extended" "160ms", num "Response Time" 7, num "Measurement Characteristics Request Indicator" 7, word "Positioning Measurement Amount" "0"]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("LMF Measurement ID", .reject)]
  facts := [
    { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["TRP Measurement Request List", "NR CGI"], place := [1] },
    { what := "it is the factor of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], place := [1] },
    { what := "a value -n stands for kminusn of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor Extended"], place := [1] },
    { what := "the periodic reporting has no end", ie := ["Positioning Measurement Amount"] }]

/-! ## 9.2.12.4 POSITIONING MEASUREMENT RESPONSE -/

/-- The table of 9.2.12.4. -/
def positioningMeasurementResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "LMF Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "RAN Measurement ID" (.integer [(1, 65536)]) (some .reject),
  .list "Positioning Measurement Result List" .optional (some .reject) "Positioning Measurement Result List Item" none 1 64 [
    must_ "Positioning Measurement Result" (.elsewhere "38.473 9.3.1.166"),
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    may_ "NR CGI" (.elsewhere "38.473 9.3.1.12") (some .ignore)],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.4 says. -/
def positioningMeasurementResponseMeanings : List MessageMeaning := [
    { ie := ["Positioning Measurement Result List", "NR CGI"], written := .any, fact := "the TRP that the TRP ID IE gives is in this cell" }]

/-- An example of this message, with what its sender knows. -/
def positioningMeasurementResponseExample : MessageSent "POSITIONING MEASUREMENT RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7, num "NR CGI" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("LMF Measurement ID", .reject)]
  facts := [
    { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] }]

/-! ## 9.2.12.5 POSITIONING MEASUREMENT FAILURE -/

/-- The table of 9.2.12.5. -/
def positioningMeasurementFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "LMF Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "RAN Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.5 says. -/
def positioningMeasurementFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the measurement has failed" }]

/-- An example of this message, with what its sender knows. -/
def positioningMeasurementFailureExample : MessageSent "POSITIONING MEASUREMENT FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("LMF Measurement ID", .reject)]
  facts := [
    { what := "the measurement has failed" }]

/-! ## 9.2.12.6 POSITIONING MEASUREMENT REPORT -/

/-- The table of 9.2.12.6. -/
def positioningMeasurementReportTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "LMF Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "RAN Measurement ID" (.integer [(1, 65536)]) (some .reject),
  .list "Positioning Measurement Result List" .mandatory (some .reject) "Positioning Measurement Result List Item" none 1 64 [
    must_ "Positioning Measurement Result" (.elsewhere "38.473 9.3.1.166"),
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    may_ "NR CGI" (.elsewhere "38.473 9.3.1.12") (some .ignore)]]⟩

/-- What the sender of 9.2.12.6 says.
Differs: FiveG.F1ap.positioningMeasurementResponseMeanings, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def positioningMeasurementReportMeanings : List MessageMeaning := [
    { ie := ["Positioning Measurement Result List", "NR CGI"], written := .any, fact := "the TRP that the TRP ID IE gives is in this cell" }]

/-- An example of this message, with what its sender knows. -/
def positioningMeasurementReportExample : MessageSent "POSITIONING MEASUREMENT REPORT" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7, num "NR CGI" 7]]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("LMF Measurement ID", .reject)]
  facts := [
    { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] }]

/-! ## 9.2.12.7 POSITIONING MEASUREMENT ABORT -/

/-- The table of 9.2.12.7. -/
def positioningMeasurementAbortTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "LMF Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "RAN Measurement ID" (.integer [(1, 65536)]) (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def positioningMeasurementAbortExample : MessageSent "POSITIONING MEASUREMENT ABORT" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("LMF Measurement ID", .reject)]

/-! ## 9.2.12.8 POSITIONING MEASUREMENT FAILURE INDICATION -/

/-- The table of 9.2.12.8. -/
def positioningMeasurementFailureIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "LMF Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "RAN Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore)]⟩

/-- What the sender of 9.2.12.8 says. -/
def positioningMeasurementFailureIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the positioning measurements asked for before can no longer be reported" }]

/-- An example of this message, with what its sender knows. -/
def positioningMeasurementFailureIndicationExample : MessageSent "POSITIONING MEASUREMENT FAILURE INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("LMF Measurement ID", .reject)]
  facts := [
    { what := "the positioning measurements asked for before can no longer be reported" }]

/-! ## 9.2.12.9 POSITIONING MEASUREMENT UPDATE -/

/-- The table of 9.2.12.9. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def positioningMeasurementUpdateTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "LMF Measurement ID" (.integer [(1, 65536)]) (some .reject),
  must_ "RAN Measurement ID" (.integer [(1, 65536)]) (some .reject),
  may_ "SRS Configuration" (.elsewhere "38.473 9.3.1.192") (some .ignore),
  .list "TRP Measurement Update List" .optional (some .reject) "TRP Measurement Update Item" none 1 64 [
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    may_ "AoA Search Window Information" (.elsewhere "38.473 9.3.1.238"),
    may_ "Number of TRP Rx TEGs" (.words ["2", "3", "4", "6", "8"]) (some .ignore),
    may_ "Number of TRP RxTx TEGs" (.words ["2", "3", "4", "6", "8"]) (some .ignore)],
  may_ "Measurement Characteristics Request Indicator" (.elsewhere "38.473 9.3.1.254") (some .ignore),
  may_ "Measurement Time Occasion" (.words ["o1", "o4"]) (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def positioningMeasurementUpdateExample : MessageSent "POSITIONING MEASUREMENT UPDATE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("LMF Measurement ID", .reject)]

/-! ## 9.2.12.10 TRP INFORMATION REQUEST -/

/-- The table of 9.2.12.10. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def trpInformationRequestTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "TRP list" .optional (some .ignore) "TRP list Item" none 1 65535 [
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197")],
  .list "TRP Information Type List" .mandatory (some .reject) "TRP Information Type Item" (some .reject) 1 64 [
    must_ "TRP Information Type Item" (.words ["nr pci", "ng-ran cgi", "nr arfcn", "prs config", "ssb config", "sfn init time", "spatial direction info", "geo-coordinates", "trp type", "on-demand prs", "trp Tx teg", "beam antenna info", "mobile TRP location info"])]]⟩

/-- An example of this message, with what its sender knows. -/
def trpInformationRequestExample : MessageSent "TRP INFORMATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("TRP list", .ignore)]

/-! ## 9.2.12.11 TRP INFORMATION RESPONSE -/

/-- The table of 9.2.12.11. -/
def trpInformationResponseTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "TRP Information List" .mandatory (some .ignore) "TRP Information Item" (some .ignore) 1 65535 [
    must_ "TRP Information" (.elsewhere "38.473 9.3.1.176")],
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def trpInformationResponseExample : MessageSent "TRP INFORMATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, list "TRP Information List" [[num "TRP Information" 7]]]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("TRP Information List", .ignore)]

/-! ## 9.2.12.12 TRP INFORMATION FAILURE -/

/-- The table of 9.2.12.12.
Differs: FiveG.F1ap.f1RemovalFailureTable, FiveG.F1ap.multicastCommonConfigurationRefuseTable, FiveG.F1ap.prsConfigurationFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def trpInformationFailureTable : Table := ⟨.reject, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.12 says. -/
def trpInformationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the TRP information asked for cannot be given" }]

/-- An example of this message, with what its sender knows. -/
def trpInformationFailureExample : MessageSent "TRP INFORMATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Transaction ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the TRP information asked for cannot be given" }]

end FiveG.F1ap
