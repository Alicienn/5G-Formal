import FiveG.F1ap.PagingElements

/-! F1AP, paging, warnings and system information: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def pagingDrxIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "PAGING" { what := "this is the paging DRX of TS 38.304", ie := ["Paging DRX"] },
    knows 2 2 "gNB-CU1" 1 "PAGING" { what := "its unit is in radio frame", ie := ["Paging DRX"] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", word "Paging DRX" "32", list "Paging Cell List" [[num "NR CGI" 7]]] },
    knows 4 4 "gNB-CU1" 2 "PAGING" { what := "this is the priority for paging the UE: the lower the number in it, the higher the priority", ie := ["Paging Priority"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 2 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", word "Paging Priority" "PrioLevel1", list "Paging Cell List" [[num "NR CGI" 7]]] },
    knows 6 6 "gNB-CU1" 3 "PAGING" { what := "this is the identity for RAN paging of the UE", ie := ["RAN UE Paging identity"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 3 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]]] },
    knows 8 8 "gNB-CU1" 4 "PAGING" { what := "this is the identity of the UE for CN paging", ie := ["CN UE paging identity"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 4 { name := "PAGING", ies := [num "UE Identity Index value" 7, group "CN UE paging identity" [word "5G-S-TMSI" "000000000000000000000000000000000000000000000000"], list "Paging Cell List" [[num "NR CGI" 7]]] }]
def pagingDrxIeSubject : Subject where
  title := "F1AP elements: Paging DRX, Paging Priority, RAN UE Paging identity, CN UE Paging Identity"
  members := [⟨pagingDrxIeComposition.watch⟩, ⟨pagingDrxIeSaysWhatIsSo.watch⟩, ⟨pagingPriorityIeComposition.watch⟩, ⟨pagingPriorityIeSaysWhatIsSo.watch⟩, ⟨ranUePagingIdentityIeComposition.watch⟩, ⟨ranUePagingIdentityIeSaysWhatIsSo.watch⟩, ⟨cnUePagingIdentityIeComposition.watch⟩, ⟨cnUePagingIdentityIeSaysWhatIsSo.watch⟩]
  scenario := pagingDrxIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def pwsSystemInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "WRITE-REPLACE WARNING REQUEST" { what := "this system information is for a public warning", ie := ["PWS System Information"] },
    knows 2 2 "gNB-CU1" 1 "WRITE-REPLACE WARNING REQUEST" { what := "it is the number of the SIB of the public warning: 6 for sibType6, 7 for sibType7, and so on", ie := ["PWS System Information", "SIB type"] },
    knows 3 3 "gNB-CU1" 1 "WRITE-REPLACE WARNING REQUEST" { what := "it is the SIB with the public warning, as TS 38.331 defines it", ie := ["PWS System Information", "SIB message"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "WRITE-REPLACE WARNING REQUEST", ies := [num "Transaction ID" 1, group "PWS System Information" [num "SIB type" 6, raw "SIB message" [1]], num "Repetition Period" 1, num "Number of Broadcasts Requested" 1], criticality := [("PWS System Information > Notification Information", .ignore), ("PWS System Information > Additional SIB Message List", .reject)] },
    knows 5 5 "gNB-CU1" 2 "WRITE-REPLACE WARNING REQUEST" { what := "this is the period at which the warning message is to be broadcast", ie := ["Repetition Period"] },
    knows 6 6 "gNB-CU1" 2 "WRITE-REPLACE WARNING REQUEST" { what := "a value from 1 on is in seconds", ie := ["Repetition Period"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 2 { name := "WRITE-REPLACE WARNING REQUEST", ies := [num "Transaction ID" 1, num "PWS System Information" 7, num "Repetition Period" 1, num "Number of Broadcasts Requested" 1] },
    knows 8 8 "gNB-CU1" 3 "PWS CANCEL REQUEST" { what := "the message is to be broadcast this many times", ie := ["Number of Broadcasts Requested"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 3 { name := "PWS CANCEL REQUEST", ies := [num "Transaction ID" 1, num "Number of Broadcasts Requested" 1] },
    knows 10 10 "gNB-CU1" 4 "SYSTEM INFORMATION DELIVERY COMMAND" { what := "the gNB-CU tells the gNB-DU to broadcast these SystemInformation messages, those with the other SI among them", ie := ["SIType List"] },
    knows 11 11 "gNB-CU1" 4 "SYSTEM INFORMATION DELIVERY COMMAND" { what := "it is the place of the SI message in the SI-SchedulingInfo of SIB1: 1 for the first, 2 for the second, and so on", ie := ["SIType List", "SI Type"], place := [1] },
    sends 12 12 "gNB-CU1" "gNB-DU1" 4 { name := "SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "Transaction ID" 1, num "NR CGI" 7, list "SIType List" [[num "SI Type" 1]], num "Confirmed UE ID" 1] }]
def pwsSystemInformationIeSubject : Subject where
  title := "F1AP elements: PWS System Information, Repetition Period, Number of Broadcasts Requested, SIType List"
  members := [⟨pwsSystemInformationIeComposition.watch⟩, ⟨pwsSystemInformationIeSaysWhatIsSo.watch⟩, ⟨repetitionPeriodIeComposition.watch⟩, ⟨repetitionPeriodIeSaysWhatIsSo.watch⟩, ⟨numberOfBroadcastsRequestedIeComposition.watch⟩, ⟨numberOfBroadcastsRequestedIeSaysWhatIsSo.watch⟩, ⟨sitypeListIeComposition.watch⟩, ⟨sitypeListIeSaysWhatIsSo.watch⟩]
  scenario := pwsSystemInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def pagingOriginIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "PAGING" { what := "the paging comes from PDU sessions of non-3GPP access", ie := ["Paging Origin"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], word "Paging Origin" "non-3GPP"] },
    knows 3 3 "gNB-CU1" 2 "PWS CANCEL REQUEST" { what := "it identifies the warning message; the 5GC chose it, and the gNB passes it on to the UE", ie := ["Notification Information", "Message Identifier"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "PWS CANCEL REQUEST", ies := [num "Transaction ID" 1, num "Number of Broadcasts Requested" 1, group "Notification Information" [word "Message Identifier" "0000000000000000", word "Serial Number" "0000000000000000"]] },
    knows 5 5 "gNB-CU1" 3 "PWS CANCEL REQUEST" { what := "it tells one message from the others of the source and type that the Message Identifier gives, and it changes each time that a message with this Message Identifier changes", ie := ["Notification Information", "Serial Number"] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 3 { name := "PWS CANCEL REQUEST", ies := [num "Transaction ID" 1, num "Number of Broadcasts Requested" 1, group "Notification Information" [word "Message Identifier" "0000000000000000", word "Serial Number" "0000000000000000"]] },
    knows 7 7 "gNB-CU1" 4 "NETWORK ACCESS RATE REDUCTION" { what := "it helps the gNB-DU to set the parameters of Unified Access Class barring", ie := ["UAC Assistance Information"] },
    knows 8 8 "gNB-CU1" 4 "NETWORK ACCESS RATE REDUCTION" { what := "this is the operator-defined Access Category of TS 38.331 6.3.2", ie := ["UAC Assistance Information", "UAC Type List", "UAC Operator Defined", "Access Category"], place := [1, 1] },
    knows 9 9 "gNB-CU1" 4 "NETWORK ACCESS RATE REDUCTION" { what := "its bits tell for each Access Identity whether an access attempt is allowed, as TS 38.331 6.3.2 has it", ie := ["UAC Assistance Information", "UAC Type List", "UAC Operator Defined", "Access Identity"], place := [1, 1] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "NETWORK ACCESS RATE REDUCTION", ies := [num "Transaction ID" 1, list "UAC Assistance Information" [[raw "PLMN Identity" [1, 1, 1], list "UAC Type List" [[num "UAC Reduction Indication" 1, group "UAC Operator Defined" [num "Access Category" 32, word "Access Identity" "0000000"]]]]]], criticality := [("UAC Assistance Information > NID", .ignore)] }]
def pagingOriginIeSubject : Subject where
  title := "F1AP elements: Paging Origin, Message Identifier, Serial Number, UAC Assistance Information"
  members := [⟨pagingOriginIeComposition.watch⟩, ⟨pagingOriginIeSaysWhatIsSo.watch⟩, ⟨messageIdentifierIeComposition.watch⟩, ⟨messageIdentifierIeSaysWhatIsSo.watch⟩, ⟨serialNumberIeComposition.watch⟩, ⟨serialNumberIeSaysWhatIsSo.watch⟩, ⟨uacAssistanceInformationIeComposition.watch⟩, ⟨uacAssistanceInformationIeSaysWhatIsSo.watch⟩]
  scenario := pagingOriginIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def uacActionIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "NETWORK ACCESS RATE REDUCTION" { what := "this is the signalling traffic that the gNB-CU wants reduced, as TS 38.413 8.7.7 has it", ie := ["UAC Assistance Information", "UAC Type List", "UAC Standardized", "UAC Action"], place := [1, 1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "NETWORK ACCESS RATE REDUCTION", ies := [num "Transaction ID" 1, list "UAC Assistance Information" [[raw "PLMN Identity" [1, 1, 1], list "UAC Type List" [[num "UAC Reduction Indication" 1, group "UAC Standardized" [word "UAC Action" "Reject RRC connection establishments for non-emergency MO DT"]]]]]] },
    knows 3 3 "gNB-CU1" 2 "NETWORK ACCESS RATE REDUCTION" { what := "the gNB-CU wants the signalling traffic reduced by this percentage of the rate that comes from the gNB-DU at the moment", ie := ["UAC Assistance Information", "UAC Type List", "UAC Reduction Indication"], place := [1, 1] },
    knows 4 4 "gNB-CU1" 2 "NETWORK ACCESS RATE REDUCTION" { what := "no reduction of the access rate is wished for", ie := ["UAC Assistance Information", "UAC Type List", "UAC Reduction Indication"], place := [1, 1] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 2 { name := "NETWORK ACCESS RATE REDUCTION", ies := [num "Transaction ID" 1, list "UAC Assistance Information" [[raw "PLMN Identity" [1, 1, 1], list "UAC Type List" [[num "UAC Reduction Indication" 0, group "UAC Standardized" [word "UAC Action" "Reject RRC connection establishments for non-emergency MO DT"]]]]]] },
    knows 6 6 "gNB-CU1" 3 "WRITE-REPLACE WARNING REQUEST" { what := "these SIB messages have all the other segments of a public warning message that is cut in segments", ie := ["PWS System Information", "Additional SIB Message List"] },
    knows 7 7 "gNB-CU1" 3 "WRITE-REPLACE WARNING REQUEST" { what := "it is the SIB with one segment of a public warning message, as TS 38.331 defines it", ie := ["PWS System Information", "Additional SIB Message List", "Additional SIB"], place := [1] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "WRITE-REPLACE WARNING REQUEST", ies := [num "Transaction ID" 1, group "PWS System Information" [num "SIB type" 6, raw "SIB message" [1], list "Additional SIB Message List" [[raw "Additional SIB" [1]]]], num "Repetition Period" 1, num "Number of Broadcasts Requested" 1] },
    knows 9 9 "gNB-CU1" 4 "PAGING" { what := "these are the eDRX parameters of NR paging for RRC_IDLE of TS 38.304", ie := ["NR Paging eDRX Information"] },
    knows 10 10 "gNB-CU1" 4 "PAGING" { what := "it is the T_eDRX,CN of TS 38.304, in hyperframes", ie := ["NR Paging eDRX Information", "NR Paging eDRX Cycle Idle"] },
    knows 11 11 "gNB-CU1" 4 "PAGING" { what := "it is in units of 1.28 s", ie := ["NR Paging eDRX Information", "NR Paging Time Window"] },
    sends 12 12 "gNB-CU1" "gNB-DU1" 4 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], group "NR Paging eDRX Information" [word "NR Paging eDRX Cycle Idle" "hfquarter", word "NR Paging Time Window" "s1"]] }]
def uacActionIeSubject : Subject where
  title := "F1AP elements: UAC Action, UAC reduction Indication, Additional SIB Message List, NR Paging eDRX Information"
  members := [⟨uacActionIeComposition.watch⟩, ⟨uacActionIeSaysWhatIsSo.watch⟩, ⟨uacReductionIndicationIeComposition.watch⟩, ⟨uacReductionIndicationIeSaysWhatIsSo.watch⟩, ⟨additionalSibMessageListIeComposition.watch⟩, ⟨additionalSibMessageListIeSaysWhatIsSo.watch⟩, ⟨nrPagingEdrxInformationIeComposition.watch⟩, ⟨nrPagingEdrxInformationIeSaysWhatIsSo.watch⟩]
  scenario := uacActionIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def nrPagingEdrxInformationForRrcInactiveIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "PAGING" { what := "these are the eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304", ie := ["NR Paging eDRX Information for RRC INACTIVE"] },
    knows 2 2 "gNB-CU1" 1 "PAGING" { what := "it is the T_eDRX,RAN of TS 38.304, in hyperframes", ie := ["NR Paging eDRX Information for RRC INACTIVE"] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], word "NR Paging eDRX Information for RRC INACTIVE" "hfquarter"] },
    knows 4 4 "gNB-CU1" 2 "PAGING" { what := "it is about the CN paging subgroup of this UE, as TS 38.304 has it", ie := ["PEIPS Assistance Information"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 2 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], num "PEIPS Assistance Information" 1] },
    knows 6 6 "gNB-CU1" 3 "PAGING" { what := "these are the paging capabilities of the UE that paging needs", ie := ["UE Paging Capability"] },
    knows 7 7 "gNB-CU1" 3 "PAGING" { what := "the UE that is paged is a RedCap UE or an eRedCap UE", ie := ["UE Paging Capability", "RedCap Indication"] },
    knows 8 8 "gNB-CU1" 3 "PAGING" { what := "it has the value of inactiveStatePO-Determination in UERadioPagingInformation of TS 38.331", ie := ["UE Paging Capability", "INACTIVE State PO-Determination"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 3 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], group "UE Paging Capability" [word "INACTIVE State PO-Determination" "supported", word "RedCap Indication" "true"]], criticality := [("UE Paging Capability > RedCap Indication", .ignore), ("UE Paging Capability > Paging Adaptation Indication", .ignore)] },
    knows 10 10 "gNB-CU1" 4 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "these positioning SI messages are to be broadcast", ie := ["PosSIType List"] },
    knows 11 11 "gNB-CU1" 4 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "it is the place of the positioning SI message in the posSI-SchedulingInfo of SIB1, as TS 38.331 has it: 1 for the first, 2 for the second, and so on", ie := ["PosSIType List", "PosSI Type"], place := [1] },
    knows 12 12 "gNB-CU1" 4 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "it has the value of deliveryStatusReq in DedicatedSIBRequest of TS 38.331", ie := ["PosSIType List", "Delivery Status Request"], place := [1] },
    sends 13 13 "gNB-CU1" "gNB-DU1" 4 { name := "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "Transaction ID" 1, num "NR CGI" 7, list "PosSIType List" [[num "PosSI Type" 1, word "Delivery Status Request" "start"]], num "Confirmed UE ID" 1], criticality := [("PosSIType List > Delivery Status Request", .reject)] }]
def nrPagingEdrxInformationForRrcInactiveIeSubject : Subject where
  title := "F1AP elements: NR Paging eDRX Information for RRC INACTIVE, PEIPS Assistance Information, UE Paging Capability, PosSIType List"
  members := [⟨nrPagingEdrxInformationForRrcInactiveIeComposition.watch⟩, ⟨nrPagingEdrxInformationForRrcInactiveIeSaysWhatIsSo.watch⟩, ⟨peipsAssistanceInformationIeComposition.watch⟩, ⟨peipsAssistanceInformationIeSaysWhatIsSo.watch⟩, ⟨uePagingCapabilityIeComposition.watch⟩, ⟨uePagingCapabilityIeSaysWhatIsSo.watch⟩, ⟨possitypeListIeComposition.watch⟩, ⟨possitypeListIeSaysWhatIsSo.watch⟩]
  scenario := nrPagingEdrxInformationForRrcInactiveIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def recommendedSsbsForPagingListIeCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "UE CONTEXT RELEASE COMPLETE" { what := "these SSBs are recommended for paging", ie := ["Recommended SSBs for Paging List"] },
    knows 2 2 "gNB-DU1" 1 "UE CONTEXT RELEASE COMPLETE" { what := "this SSB beam is recommended for paging", ie := ["Recommended SSBs for Paging List", "SSBs for Paging List", "SSB Index"], place := [1, 1] },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE COMPLETE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "Recommended SSBs for Paging List" [[num "NR CGI" 7, list "SSBs for Paging List" [[num "SSB Index" 1]]]]] },
    knows 4 4 "gNB-CU1" 2 "PAGING" { what := "these are the long eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304", ie := ["NR Paging Long eDRX Information for RRC INACTIVE"] },
    knows 5 5 "gNB-CU1" 2 "PAGING" { what := "it is the T_eDRX,RAN of TS 38.304, in hyperframes", ie := ["NR Paging Long eDRX Information for RRC INACTIVE", "NR Paging Long eDRX Cycle for RRC INACTIVE"] },
    knows 6 6 "gNB-CU1" 2 "PAGING" { what := "it is in units of 1.28 s", ie := ["NR Paging Long eDRX Information for RRC INACTIVE", "NR Paging Time Window for RRC INACTIVE"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 2 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], group "NR Paging Long eDRX Information for RRC INACTIVE" [word "NR Paging Long eDRX Cycle for RRC INACTIVE" "hf2", word "NR Paging Time Window for RRC INACTIVE" "s1"]] },
    knows 8 8 "gNB-CU1" 3 "PAGING" { what := "it is about the LP-WUS paging subgroup that the CN assigned to this UE, as TS 38.304 has it", ie := ["LP-WUSPS Assistance Information"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 3 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], num "LP-WUSPS Assistance Information" 1] },
    knows 10 10 "gNB-CU1" 4 "PAGING" { what := "these are the bands of LP-WUS support, which paging needs", ie := ["Paging Cell List", "LP-WUS Supported Band Information"], place := [1] },
    knows 11 11 "gNB-CU1" 4 "PAGING" { what := "it has the value of minimumTimeGap in UERadioPagingInformation of TS 38.331", ie := ["Paging Cell List", "LP-WUS Supported Band Information", "Minimum Time Gap Indication"], place := [1] },
    knows 12 12 "gNB-CU1" 4 "PAGING" { what := "it has the value of lpwus-OOK in UERadioPagingInformation of TS 38.331", ie := ["Paging Cell List", "LP-WUS Supported Band Information", "OOK Indication"], place := [1] },
    sends 13 13 "gNB-CU1" "gNB-DU1" 4 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7, group "LP-WUS Supported Band Information" [word "Minimum Time Gap Indication" "cap1", word "OOK Indication" "supported"]]]] }]
def recommendedSsbsForPagingListIeSubject : Subject where
  title := "F1AP elements: Recommended SSBs for Paging List, NR Paging Long eDRX Information for RRC INACTIVE, LP-WUSPS Assistance Information, LP-WUS Supported Band Information"
  members := [⟨recommendedSsbsForPagingListIeComposition.watch⟩, ⟨recommendedSsbsForPagingListIeSaysWhatIsSo.watch⟩, ⟨nrPagingLongEdrxInformationForRrcInactiveIeComposition.watch⟩, ⟨nrPagingLongEdrxInformationForRrcInactiveIeSaysWhatIsSo.watch⟩, ⟨lpWuspsAssistanceInformationIeComposition.watch⟩, ⟨lpWuspsAssistanceInformationIeSaysWhatIsSo.watch⟩, ⟨lpWusSupportedBandInformationIeComposition.watch⟩, ⟨lpWusSupportedBandInformationIeSaysWhatIsSo.watch⟩]
  scenario := recommendedSsbsForPagingListIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
