import FiveG.F1ap.Statements

/-! F1AP, paging, traces, radio information, access and mobility, reference time: the tables of 38.473 9.2.6.1 to 9.2.11.2, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.6.1 PAGING -/

/-- The table of 9.2.6.1. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def pagingTable : Table := ⟨.ignore, [
  must_ "UE Identity Index value" (.elsewhere "38.473 9.3.1.39") (some .reject),
  .choice "Paging Identity" .mandatory (some .reject) [
    or_ "RAN UE Paging identity" (.elsewhere "38.473 9.3.1.43"),
    or_ "CN UE paging identity" (.elsewhere "38.473 9.3.1.44")],
  may_ "Paging DRX" (.elsewhere "38.473 9.3.1.40") (some .ignore),
  may_ "Paging Priority" (.elsewhere "38.473 9.3.1.41") (some .ignore),
  .list "Paging Cell List" .mandatory (some .ignore) "Paging Cell Item IEs" (some .ignore) 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    may_ "Last Used Cell Indication" (.words ["true"]) (some .ignore),
    may_ "PEI Subgrouping Support Indication" (.words ["true"]) (some .ignore),
    .list "Recommended SSBs List" .optional (some .ignore) "Recommended SSBs List Item" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)])],
    may_ "LP-WUS Subgrouping Support Indication" (.words ["true"]) (some .ignore),
    may_ "PEI Subgrouping Support Indication - Paging Adaptation" (.words ["true"]) (some .ignore),
    if_ "LP-WUS Supported Band Information" (.elsewhere "38.473 9.3.1.376") (some .ignore)],
  may_ "Paging Origin" (.elsewhere "38.473 9.3.1.79") (some .ignore),
  may_ "RAN UE Paging DRX" (.elsewhere "38.473 9.3.1.40") (some .ignore),
  may_ "CN UE Paging DRX" (.elsewhere "38.473 9.3.1.40") (some .ignore),
  may_ "NR Paging eDRX Information" (.elsewhere "38.473 9.3.1.258") (some .ignore),
  may_ "NR Paging eDRX Information for RRC INACTIVE" (.elsewhere "38.473 9.3.1.259") (some .ignore),
  may_ "Paging Cause" (.words ["voice"]) (some .ignore),
  may_ "PEIPS Assistance Information" (.elsewhere "38.473 9.3.1.269") (some .ignore),
  may_ "UE Paging Capability" (.elsewhere "38.473 9.3.1.270") (some .ignore),
  may_ "Extended UE Identity Index Value" (.elsewhere "38.473 9.3.1.285") (some .ignore),
  may_ "Hashed UE Identity Index Value" (.elsewhere "38.473 9.3.1.286") (some .ignore),
  may_ "MT-SDT Information" (.elsewhere "38.473 9.3.1.289") (some .ignore),
  may_ "NR Paging Long eDRX Information for RRC INACTIVE" (.elsewhere "38.473 9.3.1.325") (some .ignore),
  may_ "LP-WUSPS Assistance Information" (.elsewhere "38.473 9.3.1.354") (some .ignore),
  may_ "Further Extended UE Identity Index Value" (.elsewhere "38.473 9.3.1.355") (some .ignore)]⟩

/-- When these IEs of 9.2.6.1 are there. -/
def pagingConditions : List PresenceCondition := [
    { ie := ["Paging Cell List", "LP-WUS Supported Band Information"], when := (.has "LP-WUS Subgrouping Support Indication") }]

/-- What the sender of 9.2.6.1 says. -/
def pagingMeanings : List MessageMeaning := [
    { ie := ["Paging DRX"], written := .any, fact := "it is the smaller one of the RAN UE Paging DRX and of the CN UE Paging DRX" },
    { ie := ["Paging Cell List", "Recommended SSBs List", "SSB Index"], written := .any, fact := "the SSB beam with this index is recommended for the paging" },
    { ie := ["RAN UE Paging DRX"], written := .any, fact := "it is the RAN paging cycle of TS 38.304" },
    { ie := ["CN UE Paging DRX"], written := .any, fact := "it is the UE specific paging cycle of TS 38.304" },
    { ie := ["Paging Cause"], written := (.word "voice"), fact := "the cause of the paging is IMS voice" }]

/-- What the receiver of 9.2.6.1 does with these IEs. -/
def pagingDuties : List ReceiverDuty := [
    { ie := ["Extended UE Identity Index Value"], deed := "uses the IE", when := (.has "Further Extended UE Identity Index Value"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def pagingExample : MessageSent "PAGING" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, num "Paging DRX" 7, list "Paging Cell List" [[num "NR CGI" 7, list "Recommended SSBs List" [[num "SSB Index" 1]], word "LP-WUS Subgrouping Support Indication" "true", num "LP-WUS Supported Band Information" 7]], num "RAN UE Paging DRX" 7, num "CN UE Paging DRX" 7, num "Extended UE Identity Index Value" 7, num "Further Extended UE Identity Index Value" 7]
  criticality := [("Message Type", .ignore), ("UE Identity Index value", .reject), ("Paging DRX", .ignore)]
  facts := [
    { what := "it is the smaller one of the RAN UE Paging DRX and of the CN UE Paging DRX", ie := ["Paging DRX"] },
    { what := "the SSB beam with this index is recommended for the paging", ie := ["Paging Cell List", "Recommended SSBs List", "SSB Index"], place := [1, 1] },
    { what := "it is the RAN paging cycle of TS 38.304", ie := ["RAN UE Paging DRX"] },
    { what := "it is the UE specific paging cycle of TS 38.304", ie := ["CN UE Paging DRX"] }]

/-! ## 9.2.7.1 TRACE START -/

/-- The table of 9.2.7.1. -/
def traceStartTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Trace Activation" (.elsewhere "38.473 9.3.1.88") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def traceStartExample : MessageSent "TRACE START" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Trace Activation" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.7.2 DEACTIVATE TRACE -/

/-- The table of 9.2.7.2. -/
def deactivateTraceTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Trace ID" (.octets (some (8, 8))) (some .ignore)]⟩

/-- What the sender of 9.2.7.2 says. -/
def deactivateTraceMeanings : List MessageMeaning := [
    { ie := ["Trace ID"], written := .any, fact := "it is the Trace ID that the Trace Activation IE gave" }]

/-- An example of this message, with what its sender knows. -/
def deactivateTraceExample : MessageSent "DEACTIVATE TRACE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "it is the Trace ID that the Trace Activation IE gave", ie := ["Trace ID"] }]

/-! ## 9.2.7.3 CELL TRAFFIC TRACE -/

/-- The table of 9.2.7.3. -/
def cellTrafficTraceTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Trace ID" (.octets (some (8, 8))) (some .ignore),
  must_ "Trace Collection Entity IP Address" (.elsewhere "38.473 9.3.2.3") (some .ignore),
  may_ "Privacy Indicator" (.words ["Immediate MDT", "Logged MDT"]) (some .ignore),
  may_ "Trace Collection Entity URI" (.elsewhere "38.473 9.3.2.6") (some .ignore)]⟩

/-- What the sender of 9.2.7.3 says. -/
def cellTrafficTraceMeanings : List MessageMeaning := [
    { ie := ["Trace ID"], written := .any, fact := "its first 6 octets are the Trace Reference of TS 32.422, with the PLMN encoded as in 9.3.1.14, and its last 2 octets the Trace Recording Session Reference" },
    { ie := ["Trace Collection Entity IP Address"], written := .any, fact := "it is for the reporting by files of TS 32.422" },
    { ie := ["Trace Collection Entity URI"], written := .any, fact := "it is for the reporting by streaming of TS 32.422, and replaces the Trace Collection Entity IP Address" }]

/-- What the receiver of 9.2.7.3 should do with these IEs. -/
def cellTrafficTraceAdvice : List ReceiverDuty := [
    { ie := ["Trace Collection Entity IP Address"], deed := "uses the IE", when := (.has "Trace Collection Entity URI"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def cellTrafficTraceExample : MessageSent "CELL TRAFFIC TRACE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "its first 6 octets are the Trace Reference of TS 32.422, with the PLMN encoded as in 9.3.1.14, and its last 2 octets the Trace Recording Session Reference", ie := ["Trace ID"] },
    { what := "it is for the reporting by files of TS 32.422", ie := ["Trace Collection Entity IP Address"] },
    { what := "it is for the reporting by streaming of TS 32.422, and replaces the Trace Collection Entity IP Address", ie := ["Trace Collection Entity URI"] }]

/-! ## 9.2.8.1 DU-CU RADIO INFORMATION TRANSFER -/

/-- The table of 9.2.8.1. -/
def duCuRadioInformationTransferTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .choice "DU-CU Radio Information Type" .mandatory (some .ignore) [
    .group "RIM" .alternative none [
      must_ "DU-CU RIM Information" (.elsewhere "38.473 9.3.1.91")]]]⟩

/-- An example of this message, with what its sender knows. -/
def duCuRadioInformationTransferExample : MessageSent "DU-CU RADIO INFORMATION TRANSFER" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, group "RIM" [num "DU-CU RIM Information" 7]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject)]

/-! ## 9.2.8.2 CU-DU RADIO INFORMATION TRANSFER -/

/-- The table of 9.2.8.2. -/
def cuDuRadioInformationTransferTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .choice "CU-DU Radio Information Type" .mandatory (some .ignore) [
    .group "RIM" .alternative none [
      must_ "CU-DU RIM Information" (.elsewhere "38.473 9.3.1.92")]]]⟩

/-- An example of this message, with what its sender knows. -/
def cuDuRadioInformationTransferExample : MessageSent "CU-DU RADIO INFORMATION TRANSFER" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, group "RIM" [num "CU-DU RIM Information" 7]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject)]

/-! ## 9.2.10.1 ACCESS AND MOBILITY INDICATION -/

/-- The table of 9.2.10.1. -/
def accessAndMobilityIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "RA Report List" .optional (some .ignore) "RA Report Item" none 1 64 [
    must_ "RA Report Container" (.octets none),
    may_ "UE Assistant Identifier" (.elsewhere "38.473 9.3.1.5")],
  .list "RLF Report Information List" .optional (some .ignore) "RLF Report Information Item" none 1 64 [
    must_ "NR UE RLF Report Container" (.octets none),
    may_ "UE Assistant Identifier" (.elsewhere "38.473 9.3.1.5"),
    may_ "C-RNTI" (.elsewhere "38.473 9.3.1.32") (some .ignore),
    may_ "RLF Report Failure Type" (.words ["too late LTM", "too early LTM", "LTM to wrong cell"]) (some .ignore)],
  .list "Successful HO Report Information List" .optional (some .ignore) "Successful HO Report Information Item" none 1 64 [
    must_ "Successful HO Report Container" (.octets none)],
  .list "Successful PSCell Change Report Information List" .optional (some .ignore) "Successful PSCell Change Report information Item" none 1 64 [
    must_ "Successful PSCell Change Report Container" (.octets none)],
  .group "Failure Reporting without RLF report" .optional (some .ignore) [
    must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5"),
    must_ "Re-establishment or Recovery cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "Failure Type" (.words ["too late LTM", "too early LTM", "LTM to wrong cell"])],
  .group "MRO for LTM Information" .optional (some .ignore) [
    must_ "gNB-CU or gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.371"),
    may_ "BFR SSB Index" (.integer [(0, 63)]),
    may_ "Target SSB Index after Cell Switch Failure" (.integer [(0, 63)]),
    may_ "TA Information" (.integer [(0, 4095)])]]⟩

/-- When these IEs of 9.2.10.1 are there. -/
def accessAndMobilityIndicationConditions : List PresenceCondition := [
    { ie := ["RLF Report Information List", "C-RNTI"], when := (.fact "the gNB-DU responsible for the LTM failure is not the one that served the UE at the time of this failure") }]

/-- What these IEs of 9.2.10.1 have in them. -/
def accessAndMobilityIndicationContents : List Content := [
    { ie := ["RA Report List", "RA Report Container"], held := (.holds ["RA-ReportList-r16"]) },
    { ie := ["RLF Report Information List", "NR UE RLF Report Container"], held := (.holds ["nr-RLF-Report-r16"]) },
    { ie := ["Successful HO Report Information List", "Successful HO Report Container"], held := (.holds ["SuccessHO-Report"]) },
    { ie := ["Successful PSCell Change Report Information List", "Successful PSCell Change Report Container"], held := (.holds ["SuccessPSCell-Report"]) }]

/-- What the sender of 9.2.10.1 says. -/
def accessAndMobilityIndicationMeanings : List MessageMeaning := [
    { ie := ["RLF Report Information List", "C-RNTI"], written := .any, fact := "the source gNB-DU allocated this C-RNTI" },
    { ie := ["Failure Reporting without RLF report", "Re-establishment or Recovery cell ID"], written := .any, fact := "this is the cell of the re-establishment or of the recovery" },
    { ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"], written := .any, fact := "this is the gNB-DU UE F1AP ID" },
    { ie := ["MRO for LTM Information", "BFR SSB Index"], written := .any, fact := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery" },
    { ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"], written := .any, fact := "it is the SSB of the beam of the re-establishment or of the recovery, after the failure of an LTM cell switch" },
    { ie := ["MRO for LTM Information", "TA Information"], written := .any, fact := "this TA value of TS 38.213 was used in the successful random access, when the LTM was recovered or the connection re-established in the same cell after the failure of a cell switch" }]

/-- An example of this message, with what its sender knows. -/
def accessAndMobilityIndicationExample : MessageSent "ACCESS AND MOBILITY INDICATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, list "RA Report List" [[group "RA Report Container" [group "RA-ReportList-r16" []]]], list "RLF Report Information List" [[group "NR UE RLF Report Container" [group "nr-RLF-Report-r16" []], num "C-RNTI" 7]], list "Successful HO Report Information List" [[group "Successful HO Report Container" [group "SuccessHO-Report" []]]], group "Failure Reporting without RLF report" [num "gNB-DU UE F1AP ID" 7, num "Re-establishment or Recovery cell ID" 7, word "Failure Type" "too late LTM"], group "MRO for LTM Information" [num "gNB-CU or gNB-DU UE F1AP ID" 7, num "BFR SSB Index" 1]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("RA Report List", .ignore)]
  facts := [
    { what := "the gNB-DU responsible for the LTM failure is not the one that served the UE at the time of this failure" },
    { what := "the source gNB-DU allocated this C-RNTI", ie := ["RLF Report Information List", "C-RNTI"], place := [1] },
    { what := "this is the cell of the re-establishment or of the recovery", ie := ["Failure Reporting without RLF report", "Re-establishment or Recovery cell ID"] },
    { what := "this is the gNB-DU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] },
    { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] }]

/-! ## 9.2.10.2 DU-CU ACCESS AND MOBILITY INDICATION -/

/-- The table of 9.2.10.2. -/
def duCuAccessAndMobilityIndicationTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  .list "DL LBT Failure Information List" .optional (some .ignore) "DL LBT Failure Information Item" none 1 64 [
    must_ "DL LBT Failure Information" (.elsewhere "38.473 9.3.1.327")],
  .group "MRO for LTM Information" .optional (some .ignore) [
    must_ "gNB-CU or gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.371"),
    may_ "BFR SSB Index" (.integer [(0, 63)]),
    may_ "Target SSB Index after Cell Switch Failure" (.integer [(0, 63)]),
    may_ "TA Information" (.integer [(0, 4095)])]]⟩

/-- What the sender of 9.2.10.2 says. -/
def duCuAccessAndMobilityIndicationMeanings : List MessageMeaning := [
    { ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"], written := .any, fact := "this is the gNB-CU UE F1AP ID" },
    { ie := ["MRO for LTM Information", "BFR SSB Index"], written := .any, fact := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery" },
    { ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"], written := .any, fact := "it is the SSB of the beam of the re-establishment or of the recovery, after the failure of an LTM cell switch" },
    { ie := ["MRO for LTM Information", "TA Information"], written := .any, fact := "this TA value of TS 38.213 was used in the successful random access, when the LTM was recovered or the connection re-established in the same cell after the failure of a cell switch" }]

/-- An example of this message, with what its sender knows. -/
def duCuAccessAndMobilityIndicationExample : MessageSent "DU-CU ACCESS AND MOBILITY INDICATION" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, group "MRO for LTM Information" [num "gNB-CU or gNB-DU UE F1AP ID" 7, num "BFR SSB Index" 1, num "Target SSB Index after Cell Switch Failure" 1, num "TA Information" 1]]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("DL LBT Failure Information List", .ignore)]
  facts := [
    { what := "this is the gNB-CU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] },
    { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] },
    { what := "it is the SSB of the beam of the re-establishment or of the recovery, after the failure of an LTM cell switch", ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"] },
    { what := "this TA value of TS 38.213 was used in the successful random access, when the LTM was recovered or the connection re-established in the same cell after the failure of a cell switch", ie := ["MRO for LTM Information", "TA Information"] }]

/-! ## 9.2.11.1 REFERENCE TIME INFORMATION REPORTING CONTROL -/

/-- The table of 9.2.11.1. -/
def referenceTimeInformationReportingControlTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .reject),
  must_ "Reporting Request Type" (.elsewhere "38.473 9.3.1.147") (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def referenceTimeInformationReportingControlExample : MessageSent "REFERENCE TIME INFORMATION REPORTING CONTROL" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Transaction ID" 7, num "Reporting Request Type" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .reject), ("Reporting Request Type", .reject)]

/-! ## 9.2.11.2 REFERENCE TIME INFORMATION REPORT -/

/-- The table of 9.2.11.2. -/
def referenceTimeInformationReportTable : Table := ⟨.ignore, [
  must_ "Transaction ID" (.elsewhere "38.473 9.3.1.23") (some .ignore),
  must_ "Time Reference Information" (.elsewhere "38.473 9.3.1.148") (some .ignore)]⟩

/-- An example of this message, with what its sender knows. -/
def referenceTimeInformationReportExample : MessageSent "REFERENCE TIME INFORMATION REPORT" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 7, num "Time Reference Information" 7]
  criticality := [("Message Type", .ignore), ("Transaction ID", .ignore), ("Time Reference Information", .ignore)]

end FiveG.F1ap
