import FiveG.F1ap.Elements

/-! F1AP, paging, warnings and system information: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.40 Paging DRX -/

/-- The table of 9.3.1.40. The element is this row: the message writes it once, under its own name for it. -/
def pagingDrxIeTable : List Row := [
  must_ "Paging DRX" (.words ["32", "64", "128", "256"])]

/-- The IEs of the messages that are this element. -/
def pagingDrxIePlaces : ElementPlaces := { ends := [["Paging DRX"], ["RAN UE Paging DRX"], ["CN UE Paging DRX"]], shape := .single "Paging DRX" }

/-- What the sender says by the element of 9.3.1.40. -/
def pagingDrxIeMeanings : List MessageMeaning := [
    { ie := ["Paging DRX"], written := .any, fact := "this is the paging DRX of TS 38.304" },
    { ie := ["Paging DRX"], written := .any, fact := "its unit is in radio frame" }]

/-- An example of this element, with what the sender of the message knows. -/
def pagingDrxIeExample : ElementSent "Paging DRX" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Paging DRX" "32"]
  facts := [
    { what := "this is the paging DRX of TS 38.304", ie := ["Paging DRX"] },
    { what := "its unit is in radio frame", ie := ["Paging DRX"] }]

/-! ## 9.3.1.41 Paging Priority -/

/-- The table of 9.3.1.41. The element is this row: the message writes it once, under its own name for it. -/
def pagingPriorityIeTable : List Row := [
  must_ "Paging Priority" (.words ["PrioLevel1", "PrioLevel2", "PrioLevel3", "PrioLevel4", "PrioLevel5", "PrioLevel6", "PrioLevel7", "PrioLevel8"])]

/-- The IEs of the messages that are this element. -/
def pagingPriorityIePlaces : ElementPlaces := { ends := [["Paging Priority"]], shape := .single "Paging Priority" }

/-- What the sender says by the element of 9.3.1.41. -/
def pagingPriorityIeMeanings : List MessageMeaning := [
    { ie := ["Paging Priority"], written := .any, fact := "this is the priority for paging the UE: the lower the number in it, the higher the priority" }]

/-- An example of this element, with what the sender of the message knows. -/
def pagingPriorityIeExample : ElementSent "Paging Priority" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Paging Priority" "PrioLevel1"]
  facts := [
    { what := "this is the priority for paging the UE: the lower the number in it, the higher the priority", ie := ["Paging Priority"] }]

/-! ## 9.3.1.43 RAN UE Paging identity -/

/-- The table of 9.3.1.43. The element is this row: the message writes it once, under its own name for it. -/
def ranUePagingIdentityIeTable : List Row := [
  must_ "I-RNTI" (.bits 40 40)]

/-- The IEs of the messages that are this element. -/
def ranUePagingIdentityIePlaces : ElementPlaces := { ends := [["RAN UE Paging identity"]], shape := .single "I-RNTI" }

/-- What the sender says by the element of 9.3.1.43. -/
def ranUePagingIdentityIeMeanings : List MessageMeaning := [
    { ie := ["I-RNTI"], written := .any, fact := "this is the identity for RAN paging of the UE" }]

/-- An example of this element, with what the sender of the message knows. -/
def ranUePagingIdentityIeExample : ElementSent "RAN UE Paging identity" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "I-RNTI" "0000000000000000000000000000000000000000"]
  facts := [
    { what := "this is the identity for RAN paging of the UE", ie := ["I-RNTI"] }]

/-! ## 9.3.1.44 CN UE Paging Identity -/

/-- The table of 9.3.1.44. -/
def cnUePagingIdentityIeTable : List Row := [
  .choice "CN UE paging identity" .mandatory none [
    or_ "5G-S-TMSI" (.bits 48 48)]]

/-- The IEs of the messages that are this element. -/
def cnUePagingIdentityIePlaces : ElementPlaces := { ends := [["CN UE paging identity"]] }

/-- What the sender says by the element of 9.3.1.44. -/
def cnUePagingIdentityIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the identity of the UE for CN paging" }]

/-- An example of this element, with what the sender of the message knows. -/
def cnUePagingIdentityIeExample : ElementSent "CN UE Paging Identity" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "5G-S-TMSI" "000000000000000000000000000000000000000000000000"]
  facts := [
    { what := "this is the identity of the UE for CN paging" }]

/-! ## 9.3.1.58 PWS System Information -/

/-- The table of 9.3.1.58. -/
def pwsSystemInformationIeTable : List Row := [
  must_ "SIB type" (.integer [(6, 8)]),
  must_ "SIB message" (.octets none),
  .group "Notification Information" .optional (some .ignore) [
    must_ "Message Identifier" (.elsewhere "38.473 9.3.1.81"),
    must_ "Serial Number" (.elsewhere "38.473 9.3.1.82")],
  may_ "Additional SIB Message List" (.elsewhere "38.473 9.3.1.86") (some .reject)]

/-- The IEs of the messages that are this element. -/
def pwsSystemInformationIePlaces : ElementPlaces := { ends := [["PWS System Information"]] }

/-- What the sender says by the element of 9.3.1.58. -/
def pwsSystemInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this system information is for a public warning" },
    { ie := ["SIB type"], written := .any, fact := "it is the number of the SIB of the public warning: 6 for sibType6, 7 for sibType7, and so on" },
    { ie := ["SIB message"], written := .any, fact := "it is the SIB with the public warning, as TS 38.331 defines it" },
    { ie := ["Additional SIB Message List"], written := .any, fact := "these are further SIB messages with other segments of a public warning message that is cut in segments" }]

/-- An example of this element, with what the sender of the message knows. -/
def pwsSystemInformationIeExample : ElementSent "PWS System Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "SIB type" 6, raw "SIB message" [1]]
  criticality := [("Notification Information", .ignore), ("Additional SIB Message List", .reject)]
  facts := [
    { what := "this system information is for a public warning" },
    { what := "it is the number of the SIB of the public warning: 6 for sibType6, 7 for sibType7, and so on", ie := ["SIB type"] },
    { what := "it is the SIB with the public warning, as TS 38.331 defines it", ie := ["SIB message"] }]

/-! ## 9.3.1.59 Repetition Period -/

/-- The table of 9.3.1.59. The element is this row: the message writes it once, under its own name for it. -/
def repetitionPeriodIeTable : List Row := [
  must_ "Repetition Period" (.integer [(0, 131071)])]

/-- The IEs of the messages that are this element. -/
def repetitionPeriodIePlaces : ElementPlaces := { ends := [["Repetition Period"]], shape := .single "Repetition Period" }

/-- What the sender says by the element of 9.3.1.59. -/
def repetitionPeriodIeMeanings : List MessageMeaning := [
    { ie := ["Repetition Period"], written := .any, fact := "this is the period at which the warning message is to be broadcast" },
    { ie := ["Repetition Period"], written := .any, fact := "a value from 1 on is in seconds" }]

/-- An example of this element, with what the sender of the message knows. -/
def repetitionPeriodIeExample : ElementSent "Repetition Period" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Repetition Period" 1]
  facts := [
    { what := "this is the period at which the warning message is to be broadcast", ie := ["Repetition Period"] },
    { what := "a value from 1 on is in seconds", ie := ["Repetition Period"] }]

/-! ## 9.3.1.60 Number of Broadcasts Requested -/

/-- The table of 9.3.1.60. The element is this row: the message writes it once, under its own name for it. -/
def numberOfBroadcastsRequestedIeTable : List Row := [
  must_ "Number of Broadcasts Requested" (.integer [(0, 65535)])]

/-- The IEs of the messages that are this element. -/
def numberOfBroadcastsRequestedIePlaces : ElementPlaces := { ends := [["Number of Broadcasts Requested"]], shape := .single "Number of Broadcasts Requested" }

/-- What the sender says by the element of 9.3.1.60. -/
def numberOfBroadcastsRequestedIeMeanings : List MessageMeaning := [
    { ie := ["Number of Broadcasts Requested"], written := .any, fact := "the message is to be broadcast this many times" }]

/-- An example of this element, with what the sender of the message knows. -/
def numberOfBroadcastsRequestedIeExample : ElementSent "Number of Broadcasts Requested" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Number of Broadcasts Requested" 1]
  facts := [
    { what := "the message is to be broadcast this many times", ie := ["Number of Broadcasts Requested"] }]

/-! ## 9.3.1.62 SIType List -/

/-- The table of 9.3.1.62. The element is this row: the message writes it once, under its own name for it. -/
def sitypeListIeTable : List Row := [
  .list "SI type item IEs" .mandatory none "" none 1 32 [
    must_ "SI Type" (.integer [(1, 32)])]]

/-- The IEs of the messages that are this element. -/
def sitypeListIePlaces : ElementPlaces := { ends := [["SIType List"]], shape := .listed "SI type item IEs" }

/-- What the sender says by the element of 9.3.1.62. -/
def sitypeListIeMeanings : List MessageMeaning := [
    { ie := ["SI type item IEs"], written := .any, fact := "the gNB-CU tells the gNB-DU to broadcast these SystemInformation messages, those with the other SI among them" },
    { ie := ["SI type item IEs", "SI Type"], written := .any, fact := "it is the place of the SI message in the SI-SchedulingInfo of SIB1: 1 for the first, 2 for the second, and so on" }]

/-- An example of this element, with what the sender of the message knows. -/
def sitypeListIeExample : ElementSent "SIType List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "SI type item IEs" [[num "SI Type" 1]]]
  facts := [
    { what := "the gNB-CU tells the gNB-DU to broadcast these SystemInformation messages, those with the other SI among them", ie := ["SI type item IEs"] },
    { what := "it is the place of the SI message in the SI-SchedulingInfo of SIB1: 1 for the first, 2 for the second, and so on", ie := ["SI type item IEs", "SI Type"], place := [1] }]

/-! ## 9.3.1.79 Paging Origin -/

/-- The table of 9.3.1.79. The element is this row: the message writes it once, under its own name for it. -/
def pagingOriginIeTable : List Row := [
  must_ "Paging Origin" (.words ["non-3GPP"])]

/-- The IEs of the messages that are this element. -/
def pagingOriginIePlaces : ElementPlaces := { ends := [["Paging Origin"]], shape := .single "Paging Origin" }

/-- What the sender says by the element of 9.3.1.79. -/
def pagingOriginIeMeanings : List MessageMeaning := [
    { ie := ["Paging Origin"], written := .any, fact := "the paging comes from PDU sessions of non-3GPP access" }]

/-- An example of this element, with what the sender of the message knows. -/
def pagingOriginIeExample : ElementSent "Paging Origin" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Paging Origin" "non-3GPP"]
  facts := [
    { what := "the paging comes from PDU sessions of non-3GPP access", ie := ["Paging Origin"] }]

/-! ## 9.3.1.81 Message Identifier -/

/-- The table of 9.3.1.81. The element is this row: the message writes it once, under its own name for it. -/
def messageIdentifierIeTable : List Row := [
  must_ "Message Identifier" (.bits 16 16)]

/-- The IEs of the messages that are this element. -/
def messageIdentifierIePlaces : ElementPlaces := { ends := [["Message Identifier"]], shape := .single "Message Identifier" }

/-- What the sender says by the element of 9.3.1.81. -/
def messageIdentifierIeMeanings : List MessageMeaning := [
    { ie := ["Message Identifier"], written := .any, fact := "it identifies the warning message; the 5GC chose it, and the gNB passes it on to the UE" }]

/-- An example of this element, with what the sender of the message knows. -/
def messageIdentifierIeExample : ElementSent "Message Identifier" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Message Identifier" "0000000000000000"]
  facts := [
    { what := "it identifies the warning message; the 5GC chose it, and the gNB passes it on to the UE", ie := ["Message Identifier"] }]

/-! ## 9.3.1.82 Serial Number -/

/-- The table of 9.3.1.82. The element is this row: the message writes it once, under its own name for it. -/
def serialNumberIeTable : List Row := [
  must_ "Serial Number" (.bits 16 16)]

/-- The IEs of the messages that are this element. -/
def serialNumberIePlaces : ElementPlaces := { ends := [["Serial Number"]], shape := .single "Serial Number" }

/-- What the sender says by the element of 9.3.1.82. -/
def serialNumberIeMeanings : List MessageMeaning := [
    { ie := ["Serial Number"], written := .any, fact := "it tells one message from the others of the source and type that the Message Identifier gives, and it changes each time that a message with this Message Identifier changes" }]

/-- An example of this element, with what the sender of the message knows. -/
def serialNumberIeExample : ElementSent "Serial Number" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Serial Number" "0000000000000000"]
  facts := [
    { what := "it tells one message from the others of the source and type that the Message Identifier gives, and it changes each time that a message with this Message Identifier changes", ie := ["Serial Number"] }]

/-! ## 9.3.1.83 UAC Assistance Information -/

/-- The table of 9.3.1.83. The element is this row: the message writes it once, under its own name for it. -/
def uacAssistanceInformationIeTable : List Row := [
  .list "UAC PLMN List" .mandatory none "UAC PLMN Item" none 1 12 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    .list "UAC Type List" .mandatory none "UAC Type Item" none 1 64 [
      must_ "UAC Reduction Indication" (.elsewhere "38.473 9.3.1.85"),
      .choice "UAC Category Type" .mandatory none [
        .group "UAC Standardized" .alternative none [
          must_ "UAC Action" (.elsewhere "38.473 9.3.1.84")],
        .group "UAC Operator Defined" .alternative none [
          must_ "Access Category" (.integer [(32, 63)]),
          must_ "Access Identity" (.bits 7 7)]]],
    may_ "NID" (.elsewhere "38.473 9.3.1.155") (some .ignore)]]

/-- The IEs of the messages that are this element. -/
def uacAssistanceInformationIePlaces : ElementPlaces := { ends := [["UAC Assistance Information"]], shape := .listed "UAC PLMN List" }

/-- What the sender says by the element of 9.3.1.83. -/
def uacAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := ["UAC PLMN List"], written := .any, fact := "it helps the gNB-DU to set the parameters of Unified Access Class barring" },
    { ie := ["UAC PLMN List", "UAC Type List", "UAC Operator Defined", "Access Category"], written := .any, fact := "this is the operator-defined Access Category of TS 38.331 6.3.2" },
    { ie := ["UAC PLMN List", "UAC Type List", "UAC Operator Defined", "Access Identity"], written := .any, fact := "its bits tell for each Access Identity whether an access attempt is allowed, as TS 38.331 6.3.2 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def uacAssistanceInformationIeExample : ElementSent "UAC Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "UAC PLMN List" [[raw "PLMN Identity" [1, 1, 1], list "UAC Type List" [[num "UAC Reduction Indication" 1, group "UAC Operator Defined" [num "Access Category" 32, word "Access Identity" "0000000"]]]]]]
  criticality := [("UAC PLMN List > NID", .ignore)]
  facts := [
    { what := "it helps the gNB-DU to set the parameters of Unified Access Class barring", ie := ["UAC PLMN List"] },
    { what := "this is the operator-defined Access Category of TS 38.331 6.3.2", ie := ["UAC PLMN List", "UAC Type List", "UAC Operator Defined", "Access Category"], place := [1, 1] },
    { what := "its bits tell for each Access Identity whether an access attempt is allowed, as TS 38.331 6.3.2 has it", ie := ["UAC PLMN List", "UAC Type List", "UAC Operator Defined", "Access Identity"], place := [1, 1] }]

/-! ## 9.3.1.84 UAC Action -/

/-- The table of 9.3.1.84. The element is this row: the message writes it once, under its own name for it. -/
def uacActionIeTable : List Row := [
  must_ "UAC Action" (.words ["Reject RRC connection establishments for non-emergency MO DT", "Reject RRC connection establishments for Signalling", "Permit Emergency Sessions and mobile terminated services only", "Permit High Priority Sessions and mobile terminated services only"])]

/-- The IEs of the messages that are this element. -/
def uacActionIePlaces : ElementPlaces := { ends := [["UAC Action"]], shape := .single "UAC Action" }

/-- What the sender says by the element of 9.3.1.84. -/
def uacActionIeMeanings : List MessageMeaning := [
    { ie := ["UAC Action"], written := .any, fact := "this is the signalling traffic that the gNB-CU wants reduced, as TS 38.413 8.7.7 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def uacActionIeExample : ElementSent "UAC Action" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "UAC Action" "Reject RRC connection establishments for non-emergency MO DT"]
  facts := [
    { what := "this is the signalling traffic that the gNB-CU wants reduced, as TS 38.413 8.7.7 has it", ie := ["UAC Action"] }]

/-! ## 9.3.1.85 UAC reduction Indication -/

/-- The table of 9.3.1.85. The element is this row: the message writes it once, under its own name for it. -/
def uacReductionIndicationIeTable : List Row := [
  must_ "UAC reduction Indication" (.integer [(0, 100)])]

/-- The IEs of the messages that are this element. -/
def uacReductionIndicationIePlaces : ElementPlaces := { ends := [["UAC Reduction Indication"]], shape := .single "UAC reduction Indication" }

/-- What the sender says by the element of 9.3.1.85. -/
def uacReductionIndicationIeMeanings : List MessageMeaning := [
    { ie := ["UAC reduction Indication"], written := .any, fact := "the gNB-CU wants the signalling traffic reduced by this percentage of the rate that comes from the gNB-DU at the moment" },
    { ie := ["UAC reduction Indication"], written := (.number 0), fact := "no reduction of the access rate is wished for" },
    { ie := ["UAC reduction Indication"], written := (.number 99), fact := "the highest reduction of the access rate is wished for" }]

/-- An example of this element, with what the sender of the message knows. -/
def uacReductionIndicationIeExample : ElementSent "UAC reduction Indication" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "UAC reduction Indication" 0]
  facts := [
    { what := "the gNB-CU wants the signalling traffic reduced by this percentage of the rate that comes from the gNB-DU at the moment", ie := ["UAC reduction Indication"] },
    { what := "no reduction of the access rate is wished for", ie := ["UAC reduction Indication"] }]

/-! ## 9.3.1.86 Additional SIB Message List -/

/-- The table of 9.3.1.86. The element is this row: the message writes it once, under its own name for it. -/
def additionalSibMessageListIeTable : List Row := [
  .list "Additional SIB Message List Item IEs" .mandatory none "" none 1 63 [
    must_ "Additional SIB" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def additionalSibMessageListIePlaces : ElementPlaces := { ends := [["Additional SIB Message List"]], shape := .listed "Additional SIB Message List Item IEs" }

/-- What the sender says by the element of 9.3.1.86. -/
def additionalSibMessageListIeMeanings : List MessageMeaning := [
    { ie := ["Additional SIB Message List Item IEs"], written := .any, fact := "these SIB messages have all the other segments of a public warning message that is cut in segments" },
    { ie := ["Additional SIB Message List Item IEs", "Additional SIB"], written := .any, fact := "it is the SIB with one segment of a public warning message, as TS 38.331 defines it" }]

/-- An example of this element, with what the sender of the message knows. -/
def additionalSibMessageListIeExample : ElementSent "Additional SIB Message List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Additional SIB Message List Item IEs" [[raw "Additional SIB" [1]]]]
  facts := [
    { what := "these SIB messages have all the other segments of a public warning message that is cut in segments", ie := ["Additional SIB Message List Item IEs"] },
    { what := "it is the SIB with one segment of a public warning message, as TS 38.331 defines it", ie := ["Additional SIB Message List Item IEs", "Additional SIB"], place := [1] }]

/-! ## 9.3.1.258 NR Paging eDRX Information -/

/-- The table of 9.3.1.258. -/
def nrPagingEdrxInformationIeTable : List Row := [
  must_ "NR Paging eDRX Cycle Idle" (.words ["hfquarter", "hfhalf", "hf1", "hf2", "hf4", "hf8", "hf16", "hf32", "hf64", "hf128", "hf256", "hf512", "hf1024"]),
  may_ "NR Paging Time Window" (.words ["s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s12", "s13", "s14", "s15", "s16", "s17", "s18", "s19", "s20", "s21", "s22", "s23", "s24", "s25", "s26", "s27", "s28", "s29", "s30", "s31", "s32"])]

/-- The IEs of the messages that are this element. -/
def nrPagingEdrxInformationIePlaces : ElementPlaces := { ends := [["NR Paging eDRX Information"]] }

/-- What the sender says by the element of 9.3.1.258. -/
def nrPagingEdrxInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the eDRX parameters of NR paging for RRC_IDLE of TS 38.304" },
    { ie := ["NR Paging eDRX Cycle Idle"], written := .any, fact := "it is the T_eDRX,CN of TS 38.304, in hyperframes" },
    { ie := ["NR Paging Time Window"], written := .any, fact := "it is in units of 1.28 s" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrPagingEdrxInformationIeExample : ElementSent "NR Paging eDRX Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "NR Paging eDRX Cycle Idle" "hfquarter", word "NR Paging Time Window" "s1"]
  facts := [
    { what := "these are the eDRX parameters of NR paging for RRC_IDLE of TS 38.304" },
    { what := "it is the T_eDRX,CN of TS 38.304, in hyperframes", ie := ["NR Paging eDRX Cycle Idle"] },
    { what := "it is in units of 1.28 s", ie := ["NR Paging Time Window"] }]

/-! ## 9.3.1.259 NR Paging eDRX Information for RRC INACTIVE -/

/-- The table of 9.3.1.259. The element is this row: the message writes it once, under its own name for it. -/
def nrPagingEdrxInformationForRrcInactiveIeTable : List Row := [
  must_ "NR Paging eDRX Cycle Inactive" (.words ["hfquarter", "hfhalf", "hf1"])]

/-- The IEs of the messages that are this element. -/
def nrPagingEdrxInformationForRrcInactiveIePlaces : ElementPlaces := { ends := [["NR Paging eDRX Information for RRC INACTIVE"]], shape := .single "NR Paging eDRX Cycle Inactive" }

/-- What the sender says by the element of 9.3.1.259. -/
def nrPagingEdrxInformationForRrcInactiveIeMeanings : List MessageMeaning := [
    { ie := ["NR Paging eDRX Cycle Inactive"], written := .any, fact := "these are the eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304" },
    { ie := ["NR Paging eDRX Cycle Inactive"], written := .any, fact := "it is the T_eDRX,RAN of TS 38.304, in hyperframes" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrPagingEdrxInformationForRrcInactiveIeExample : ElementSent "NR Paging eDRX Information for RRC INACTIVE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "NR Paging eDRX Cycle Inactive" "hfquarter"]
  facts := [
    { what := "these are the eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304", ie := ["NR Paging eDRX Cycle Inactive"] },
    { what := "it is the T_eDRX,RAN of TS 38.304, in hyperframes", ie := ["NR Paging eDRX Cycle Inactive"] }]

/-! ## 9.3.1.269 PEIPS Assistance Information -/

/-- The table of 9.3.1.269. The element is this row: the message writes it once, under its own name for it. -/
def peipsAssistanceInformationIeTable : List Row := [
  must_ "CN Subgroup ID" (.integer [(0, 7)])]

/-- The IEs of the messages that are this element. -/
def peipsAssistanceInformationIePlaces : ElementPlaces := { ends := [["PEIPS Assistance Information"]], shape := .single "CN Subgroup ID" }

/-- What the sender says by the element of 9.3.1.269. -/
def peipsAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := ["CN Subgroup ID"], written := .any, fact := "it is about the CN paging subgroup of this UE, as TS 38.304 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def peipsAssistanceInformationIeExample : ElementSent "PEIPS Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "CN Subgroup ID" 1]
  facts := [
    { what := "it is about the CN paging subgroup of this UE, as TS 38.304 has it", ie := ["CN Subgroup ID"] }]

/-! ## 9.3.1.270 UE Paging Capability -/

/-- The table of 9.3.1.270. -/
def uePagingCapabilityIeTable : List Row := [
  may_ "INACTIVE State PO-Determination" (.words ["supported"]),
  may_ "RedCap Indication" (.words ["true"]) (some .ignore),
  may_ "Paging Adaptation Indication" (.words ["supported"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def uePagingCapabilityIePlaces : ElementPlaces := { ends := [["UE Paging Capability"]] }

/-- What the sender says by the element of 9.3.1.270. -/
def uePagingCapabilityIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the paging capabilities of the UE that paging needs" },
    { ie := ["RedCap Indication"], written := .any, fact := "the UE that is paged is a RedCap UE or an eRedCap UE" },
    { ie := ["INACTIVE State PO-Determination"], written := .any, fact := "it has the value of inactiveStatePO-Determination in UERadioPagingInformation of TS 38.331" },
    { ie := ["Paging Adaptation Indication"], written := .any, fact := "it has the value of pagingAdaptation in UERadioPagingInformation of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def uePagingCapabilityIeExample : ElementSent "UE Paging Capability" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "INACTIVE State PO-Determination" "supported", word "RedCap Indication" "true"]
  criticality := [("RedCap Indication", .ignore), ("Paging Adaptation Indication", .ignore)]
  facts := [
    { what := "these are the paging capabilities of the UE that paging needs" },
    { what := "the UE that is paged is a RedCap UE or an eRedCap UE", ie := ["RedCap Indication"] },
    { what := "it has the value of inactiveStatePO-Determination in UERadioPagingInformation of TS 38.331", ie := ["INACTIVE State PO-Determination"] }]

/-! ## 9.3.1.278 PosSIType List -/

/-- The table of 9.3.1.278. The element is this row: the message writes it once, under its own name for it. -/
def possitypeListIeTable : List Row := [
  .list "PosSI type item IEs" .mandatory none "" none 1 32 [
    must_ "PosSI Type" (.integer [(1, 32)]),
    may_ "Delivery Status Request" (.words ["start", "stop"]) (some .reject)]]

/-- The IEs of the messages that are this element. -/
def possitypeListIePlaces : ElementPlaces := { ends := [["PosSIType List"]], shape := .listed "PosSI type item IEs" }

/-- What the sender says by the element of 9.3.1.278. -/
def possitypeListIeMeanings : List MessageMeaning := [
    { ie := ["PosSI type item IEs"], written := .any, fact := "these positioning SI messages are to be broadcast" },
    { ie := ["PosSI type item IEs", "PosSI Type"], written := .any, fact := "it is the place of the positioning SI message in the posSI-SchedulingInfo of SIB1, as TS 38.331 has it: 1 for the first, 2 for the second, and so on" },
    { ie := ["PosSI type item IEs", "Delivery Status Request"], written := .any, fact := "it has the value of deliveryStatusReq in DedicatedSIBRequest of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def possitypeListIeExample : ElementSent "PosSIType List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "PosSI type item IEs" [[num "PosSI Type" 1, word "Delivery Status Request" "start"]]]
  criticality := [("PosSI type item IEs > Delivery Status Request", .reject)]
  facts := [
    { what := "these positioning SI messages are to be broadcast", ie := ["PosSI type item IEs"] },
    { what := "it is the place of the positioning SI message in the posSI-SchedulingInfo of SIB1, as TS 38.331 has it: 1 for the first, 2 for the second, and so on", ie := ["PosSI type item IEs", "PosSI Type"], place := [1] },
    { what := "it has the value of deliveryStatusReq in DedicatedSIBRequest of TS 38.331", ie := ["PosSI type item IEs", "Delivery Status Request"], place := [1] }]

/-! ## 9.3.1.297 Recommended SSBs for Paging List -/

/-- The table of 9.3.1.297. The element is this row: the message writes it once, under its own name for it. -/
def recommendedSsbsForPagingListIeTable : List Row := [
  .list "Recommended SSBs for Paging List Item" .mandatory none "" none 1 512 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
    .list "SSBs for Paging List" .mandatory none "" none 1 64 [
      must_ "SSB Index" (.integer [(0, 63)])]]]

/-- The IEs of the messages that are this element. -/
def recommendedSsbsForPagingListIePlaces : ElementPlaces := { ends := [["Recommended SSBs for Paging List"]], shape := .listed "Recommended SSBs for Paging List Item" }

/-- What the sender says by the element of 9.3.1.297. -/
def recommendedSsbsForPagingListIeMeanings : List MessageMeaning := [
    { ie := ["Recommended SSBs for Paging List Item"], written := .any, fact := "these SSBs are recommended for paging" },
    { ie := ["Recommended SSBs for Paging List Item", "SSBs for Paging List", "SSB Index"], written := .any, fact := "this SSB beam is recommended for paging" }]

/-- An example of this element, with what the sender of the message knows. -/
def recommendedSsbsForPagingListIeExample : ElementSent "Recommended SSBs for Paging List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Recommended SSBs for Paging List Item" [[num "NR CGI" 7, list "SSBs for Paging List" [[num "SSB Index" 1]]]]]
  facts := [
    { what := "these SSBs are recommended for paging", ie := ["Recommended SSBs for Paging List Item"] },
    { what := "this SSB beam is recommended for paging", ie := ["Recommended SSBs for Paging List Item", "SSBs for Paging List", "SSB Index"], place := [1, 1] }]

/-! ## 9.3.1.325 NR Paging Long eDRX Information for RRC INACTIVE -/

/-- The table of 9.3.1.325. -/
def nrPagingLongEdrxInformationForRrcInactiveIeTable : List Row := [
  must_ "NR Paging Long eDRX Cycle for RRC INACTIVE" (.words ["hf2", "hf4", "hf8", "hf16", "hf32", "hf64", "hf128", "hf256", "hf512", "hf1024"]),
  must_ "NR Paging Time Window for RRC INACTIVE" (.words ["s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s12", "s13", "s14", "s15", "s16", "s17", "s18", "s19", "s20", "s21", "s22", "s23", "s24", "s25", "s26", "s27", "s28", "s29", "s30", "s31", "s32"])]

/-- The IEs of the messages that are this element. -/
def nrPagingLongEdrxInformationForRrcInactiveIePlaces : ElementPlaces := { ends := [["NR Paging Long eDRX Information for RRC INACTIVE"]] }

/-- What the sender says by the element of 9.3.1.325. -/
def nrPagingLongEdrxInformationForRrcInactiveIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the long eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304" },
    { ie := ["NR Paging Long eDRX Cycle for RRC INACTIVE"], written := .any, fact := "it is the T_eDRX,RAN of TS 38.304, in hyperframes" },
    { ie := ["NR Paging Time Window for RRC INACTIVE"], written := .any, fact := "it is in units of 1.28 s" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrPagingLongEdrxInformationForRrcInactiveIeExample : ElementSent "NR Paging Long eDRX Information for RRC INACTIVE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "NR Paging Long eDRX Cycle for RRC INACTIVE" "hf2", word "NR Paging Time Window for RRC INACTIVE" "s1"]
  facts := [
    { what := "these are the long eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304" },
    { what := "it is the T_eDRX,RAN of TS 38.304, in hyperframes", ie := ["NR Paging Long eDRX Cycle for RRC INACTIVE"] },
    { what := "it is in units of 1.28 s", ie := ["NR Paging Time Window for RRC INACTIVE"] }]

/-! ## 9.3.1.354 LP-WUSPS Assistance Information -/

/-- The table of 9.3.1.354. The element is this row: the message writes it once, under its own name for it. -/
def lpWuspsAssistanceInformationIeTable : List Row := [
  must_ "LP-WUS CN Subgroup ID" (.integer [(0, 30)])]

/-- The IEs of the messages that are this element. -/
def lpWuspsAssistanceInformationIePlaces : ElementPlaces := { ends := [["LP-WUSPS Assistance Information"]], shape := .single "LP-WUS CN Subgroup ID" }

/-- What the sender says by the element of 9.3.1.354. -/
def lpWuspsAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := ["LP-WUS CN Subgroup ID"], written := .any, fact := "it is about the LP-WUS paging subgroup that the CN assigned to this UE, as TS 38.304 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def lpWuspsAssistanceInformationIeExample : ElementSent "LP-WUSPS Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "LP-WUS CN Subgroup ID" 1]
  facts := [
    { what := "it is about the LP-WUS paging subgroup that the CN assigned to this UE, as TS 38.304 has it", ie := ["LP-WUS CN Subgroup ID"] }]

/-! ## 9.3.1.376 LP-WUS Supported Band Information -/

/-- The table of 9.3.1.376. -/
def lpWusSupportedBandInformationIeTable : List Row := [
  must_ "Minimum Time Gap Indication" (.words ["cap1", "cap2", "cap3"]),
  may_ "OOK Indication" (.words ["supported"]),
  may_ "OFDM Indication" (.words ["supported"]),
  may_ "LP-SS Indication" (.words ["supported"])]

/-- The IEs of the messages that are this element. -/
def lpWusSupportedBandInformationIePlaces : ElementPlaces := { ends := [["LP-WUS Supported Band Information"]] }

/-- What the sender says by the element of 9.3.1.376. -/
def lpWusSupportedBandInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the bands of LP-WUS support, which paging needs" },
    { ie := ["Minimum Time Gap Indication"], written := .any, fact := "it has the value of minimumTimeGap in UERadioPagingInformation of TS 38.331" },
    { ie := ["OOK Indication"], written := .any, fact := "it has the value of lpwus-OOK in UERadioPagingInformation of TS 38.331" },
    { ie := ["OFDM Indication"], written := .any, fact := "it has the value of lpwus-OFDM in UERadioPagingInformation of TS 38.331" },
    { ie := ["LP-SS Indication"], written := .any, fact := "it has the value of lpwus-LP-SS in UERadioPagingInformation of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def lpWusSupportedBandInformationIeExample : ElementSent "LP-WUS Supported Band Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Minimum Time Gap Indication" "cap1", word "OOK Indication" "supported"]
  facts := [
    { what := "these are the bands of LP-WUS support, which paging needs" },
    { what := "it has the value of minimumTimeGap in UERadioPagingInformation of TS 38.331", ie := ["Minimum Time Gap Indication"] },
    { what := "it has the value of lpwus-OOK in UERadioPagingInformation of TS 38.331", ie := ["OOK Indication"] }]

end FiveG.F1ap
