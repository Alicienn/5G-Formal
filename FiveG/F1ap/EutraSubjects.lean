import FiveG.F1ap.Eutra

/-! F1AP, E-UTRA cells beside NR, RIM and timing: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def ratFrequencyPriorityInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the Subscriber Profile ID for RAT/Frequency priority or the Index to RAT/Frequency Selection Priority, from which local configuration for RRM strategies is set", ie := ["RAT-Frequency Priority Information"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "RAT-Frequency Priority Information" [group "EN-DC" [num "Subscriber Profile ID for RAT/Frequency priority" 1]]] },
    knows 3 3 "gNB-CU1" 2 "GNB-CU CONFIGURATION UPDATE" { what := "it is about a served E-UTRA cell, for sharing the spectrum between E-UTRA and NR", ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information"], place := [1, 1] },
    knows 4 4 "gNB-CU1" 2 "GNB-CU CONFIGURATION UPDATE" { what := "this is the offset to the centre of the NR carrier for UL", ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "FDD", "FDD Info", "UL Offset to Point A"], place := [1, 1] },
    knows 5 5 "gNB-CU1" 2 "GNB-CU CONFIGURATION UPDATE" { what := "this is the offset to the centre of the NR carrier for DL", ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "FDD", "FDD Info", "DL Offset to Point A"], place := [1, 1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "GNB-CU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Protected E-UTRA Resources List" [[num "Spectrum Sharing Group ID" 1, list "E-UTRA Cells List" [[word "EUTRA Cell ID" "0000000000000000000000000000", group "Served E-UTRA Cell Information" [group "FDD" [group "FDD Info" [num "UL Offset to Point A" 1, num "DL Offset to Point A" 1]], raw "Protected E-UTRA Resource Indication" [1]]]]]]] },
    knows 7 7 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the E-UTRA - NR resource coordination of a UE", ie := ["Resource Coordination Transfer Information"] },
    knows 8 8 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the E-UTRAN Cell Identifier of the ECGI of TS 36.423 9.2.14", ie := ["Resource Coordination Transfer Information", "MeNB Cell ID"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Resource Coordination Transfer Information" [word "MeNB Cell ID" "0000000000000000000000000000"]] },
    knows 10 10 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "these are the PRACH resources of the E-UTRA cell", ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information", "E-UTRA PRACH Configuration"] },
    knows 11 11 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "the set is the restricted one of TS 36.211 5.7.2", ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information", "E-UTRA PRACH Configuration", "HighSpeedFlag"] },
    sends 12 12 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Resource Coordination Transfer Information" [word "MeNB Cell ID" "0000000000000000000000000000", group "Resource Coordination E-UTRA Cell Information" [group "TDD" [group "TDD Info" [num "EARFCN" 1, word "Transmission Bandwidth" "bw6", word "Subframe Assignment" "sa0", group "Special Subframe Info" [word "Special Subframe Patterns" "ssp0", word "Cyclic Prefix DL" "Normal", word "Cyclic Prefix UL" "Normal"]]], group "E-UTRA PRACH Configuration" [num "RootSequenceIndex" 1, num "ZeroCorrelationZoneConfiguration" 1, word "HighSpeedFlag" "TRUE", num "PRACH-FrequencyOffset" 1, num "PRACH-ConfigurationIndex" 1]]]] }]
def ratFrequencyPriorityInformationIeSubject : Subject where
  title := "F1AP elements: RAT-Frequency Priority Information, Served E-UTRA Cell Information, Resource Coordination Transfer Information, E-UTRA PRACH Configuration"
  members := [⟨ratFrequencyPriorityInformationIeComposition.watch⟩, ⟨ratFrequencyPriorityInformationIeSaysWhatIsSo.watch⟩, ⟨servedEUtraCellInformationIeComposition.watch⟩, ⟨servedEUtraCellInformationIeSaysWhatIsSo.watch⟩, ⟨resourceCoordinationTransferInformationIeComposition.watch⟩, ⟨resourceCoordinationTransferInformationIeSaysWhatIsSo.watch⟩, ⟨eUtraPrachConfigurationIeComposition.watch⟩, ⟨eUtraPrachConfigurationIeIesInTheirCase.watch⟩, ⟨eUtraPrachConfigurationIeSaysWhatIsSo.watch⟩]
  scenario := ratFrequencyPriorityInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def resourceCoordinationEUtraCellInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it is about the E-UTRA cell, for the E-UTRA - NR resource coordination of a UE", ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information"] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "its carrier frequency is the one that TS 36.104 gives to this EARFCN", ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information", "FDD", "FDD Info", "UL EARFCN"] },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "its carrier frequency is the one that TS 36.104 gives to this EARFCN", ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information", "FDD", "FDD Info", "DL EARFCN"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Resource Coordination Transfer Information" [word "MeNB Cell ID" "0000000000000000000000000000", group "Resource Coordination E-UTRA Cell Information" [group "FDD" [group "FDD Info" [num "UL EARFCN" 1, num "DL EARFCN" 1, word "UL Transmission Bandwidth" "bw6", word "DL Transmission Bandwidth" "bw6"]], num "E-UTRA PRACH Configuration" 7]]], criticality := [("Resource Coordination Transfer Information > Resource Coordination E-UTRA Cell Information > Ignore PRACH Configuration", .reject)] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the cell is an NB-IoT one" },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Resource Coordination Transfer Information" [word "MeNB Cell ID" "0000000000000000000000000000", group "Resource Coordination E-UTRA Cell Information" [group "TDD" [group "TDD Info" [num "EARFCN" 1, word "Transmission Bandwidth" "bw6", word "Subframe Assignment" "sa1", group "Special Subframe Info" [word "Special Subframe Patterns" "ssp0", word "Cyclic Prefix DL" "Normal", word "Cyclic Prefix UL" "Normal"]]], num "E-UTRA PRACH Configuration" 7]]] },
    knows 7 7 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "the E-UTRA transmission bandwidth in this direction is 6 resource blocks, NRB of TS 36.104", ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information", "FDD", "FDD Info", "UL Transmission Bandwidth"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Resource Coordination Transfer Information" [word "MeNB Cell ID" "0000000000000000000000000000", group "Resource Coordination E-UTRA Cell Information" [group "FDD" [group "FDD Info" [num "UL EARFCN" 1, num "DL EARFCN" 1, word "UL Transmission Bandwidth" "bw6", word "DL Transmission Bandwidth" "bw6"]], num "E-UTRA PRACH Configuration" 7]]] },
    knows 9 9 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it says something more than the Subscriber Profile ID for RAT/Frequency priority, and apart from it, as TS 36.300 has it", ie := ["Additional RRM Policy Index"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, word "Additional RRM Policy Index" "00000000000000000000000000000000"] },
    knows 11 11 "gNB-DU1" 5 "DU-CU RADIO INFORMATION TRANSFER" { what := "it takes the message of Remote Interference Management from the gNB-DU to the gNB-CU", ie := ["RIM", "DU-CU RIM Information"] },
    knows 12 12 "gNB-DU1" 5 "DU-CU RADIO INFORMATION TRANSFER" { what := "this is whether the gNB-DU detects the RIM-RS", ie := ["RIM", "DU-CU RIM Information", "RIM-RS Detection Status"] },
    sends 13 13 "gNB-DU1" "gNB-CU1" 5 { name := "DU-CU RADIO INFORMATION TRANSFER", ies := [num "Transaction ID" 1, group "RIM" [group "DU-CU RIM Information" [word "Victim gNB Set ID" "0000000000000000000000", word "RIM-RS Detection Status" "RS detected", list "Aggressor Cell List" [[num "Aggressor Cell ID" 7]]]]] }]
def resourceCoordinationEUtraCellInformationIeSubject : Subject where
  title := "F1AP elements: Resource Coordination E-UTRA Cell Information, E-UTRA Transmission Bandwidth, Additional RRM Policy Index, DU-CU RIM Information"
  members := [⟨resourceCoordinationEUtraCellInformationIeComposition.watch⟩, ⟨resourceCoordinationEUtraCellInformationIeIesInTheirCase.watch⟩, ⟨resourceCoordinationEUtraCellInformationIeContentAsSaid.watch⟩, ⟨resourceCoordinationEUtraCellInformationIeSaysWhatIsSo.watch⟩, ⟨eUtraTransmissionBandwidthIeComposition.watch⟩, ⟨eUtraTransmissionBandwidthIeSaysWhatIsSo.watch⟩, ⟨additionalRrmPolicyIndexIeComposition.watch⟩, ⟨additionalRrmPolicyIndexIeSaysWhatIsSo.watch⟩, ⟨duCuRimInformationIeComposition.watch⟩, ⟨duCuRimInformationIeSaysWhatIsSo.watch⟩]
  scenario := resourceCoordinationEUtraCellInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def cuDuRimInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "CU-DU RADIO INFORMATION TRANSFER" { what := "it takes the message of Remote Interference Management from the gNB-CU to the gNB-DU", ie := ["RIM", "CU-DU RIM Information"] },
    knows 2 2 "gNB-CU1" 1 "CU-DU RADIO INFORMATION TRANSFER" { what := "this is whether remote gNBs detect the RIM-RS", ie := ["RIM", "CU-DU RIM Information", "RIM-RS Detection Status"] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU RADIO INFORMATION TRANSFER", ies := [num "Transaction ID" 1, group "RIM" [group "CU-DU RIM Information" [word "Victim gNB Set ID" "0000000000000000000000", word "RIM-RS Detection Status" "RS detected"]]] },
    knows 4 4 "gNB-DU1" 2 "GNB-DU CONFIGURATION UPDATE" { what := "it is the number of a group of gNBs that send the same RIM-RS", ie := ["Served Cells To Add List", "Served Cell Information", "Aggressor gNB Set ID"], place := [1] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 2 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], word "Aggressor gNB Set ID" "0000000000000000000000"]]]] },
    knows 6 6 "gNB-CU1" 3 "REFERENCE TIME INFORMATION REPORTING CONTROL" { what := "this is how the gNB-DU is to report the accurate reference time", ie := ["Reporting Request Type"] },
    knows 7 7 "gNB-CU1" 3 "REFERENCE TIME INFORMATION REPORTING CONTROL" { what := "the accurate reference time is reported with this period, in radio frames", ie := ["Reporting Request Type", "Report Periodicity Value"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "REFERENCE TIME INFORMATION REPORTING CONTROL", ies := [num "Transaction ID" 1, group "Reporting Request Type" [word "Event Type" "periodic", num "Report Periodicity Value" 1]] },
    knows 9 9 "gNB-DU1" 4 "REFERENCE TIME INFORMATION REPORT" { what := "this is a time reference", ie := ["Time Reference Information"] },
    knows 10 10 "gNB-DU1" 4 "REFERENCE TIME INFORMATION REPORT" { what := "it has the value of referenceSFN in ReferenceTimeInfo of TS 38.331", ie := ["Time Reference Information", "Reference SFN"] },
    knows 11 11 "gNB-DU1" 4 "REFERENCE TIME INFORMATION REPORT" { what := "it has the value of uncertainty in ReferenceTimeInfo of TS 38.331", ie := ["Time Reference Information", "Uncertainty"] },
    sends 12 12 "gNB-DU1" "gNB-CU1" 4 { name := "REFERENCE TIME INFORMATION REPORT", ies := [num "Transaction ID" 1, group "Time Reference Information" [raw "Reference Time" [1], num "Reference SFN" 1, num "Uncertainty" 1]] }]
def cuDuRimInformationIeSubject : Subject where
  title := "F1AP elements: CU-DU RIM Information, gNB Set ID, Reporting Request Type, Time Reference Information"
  members := [⟨cuDuRimInformationIeComposition.watch⟩, ⟨cuDuRimInformationIeSaysWhatIsSo.watch⟩, ⟨gnbSetIdIeComposition.watch⟩, ⟨gnbSetIdIeSaysWhatIsSo.watch⟩, ⟨reportingRequestTypeIeComposition.watch⟩, ⟨reportingRequestTypeIeIesInTheirCase.watch⟩, ⟨reportingRequestTypeIeSaysWhatIsSo.watch⟩, ⟨timeReferenceInformationIeComposition.watch⟩, ⟨timeReferenceInformationIeSaysWhatIsSo.watch⟩]
  scenario := cuDuRimInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def referenceTimeIeCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "REFERENCE TIME INFORMATION REPORT" { what := "this is the accurate reference time", ie := ["Time Reference Information", "Reference Time"] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 { name := "REFERENCE TIME INFORMATION REPORT", ies := [num "Transaction ID" 1, group "Time Reference Information" [group "Reference Time" [group "ReferenceTime" []], num "Reference SFN" 1]] },
    knows 3 3 "gNB-DU1" 2 "E-CID MEASUREMENT INITIATION RESPONSE" { what := "this is the cell portion in which the target UE is now; the number is the only one of its kind within the cell", ie := ["Cell Portion ID"] },
    sends 4 4 "gNB-DU1" "gNB-CU1" 2 { name := "E-CID MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cell Portion ID" 1] },
    knows 5 5 "gNB-DU1" 3 "GNB-DU CONFIGURATION UPDATE" { what := "it is the time in microseconds from the absolute time reference, 1980-01-06 T00:00:19 of the International Atomic Time, to the start of SFN0, as if the SFNs had been sent from that reference on", ie := ["Served Cells To Add List", "Served Cell Information", "SFN Offset"], place := [1] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 3 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], word "SFN Offset" "000000000000000000000000"]]]] },
    knows 7 7 "gNB-DU1" 4 "PDC MEASUREMENT INITIATION RESPONSE" { what := "this is the result of the PDC measurement", ie := ["PDC Measurement Result"] },
    knows 8 8 "gNB-DU1" 4 "PDC MEASUREMENT INITIATION RESPONSE" { what := "it is counted in the unit that the table writes as [64*], in ns", ie := ["PDC Measurement Result", "NR PDC Timing Advance"], place := [1] },
    sends 9 9 "gNB-DU1" "gNB-CU1" 4 { name := "PDC MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "RAN UE PDC Measurement ID" 1, list "PDC Measurement Result" [[num "NR PDC Timing Advance" 1]]] }]
def referenceTimeIeSubject : Subject where
  title := "F1AP elements: Reference Time, Cell Portion ID, SFN Offset, PDC Measurement Result"
  members := [⟨referenceTimeIeComposition.watch⟩, ⟨referenceTimeIeContentAsSaid.watch⟩, ⟨referenceTimeIeSaysWhatIsSo.watch⟩, ⟨cellPortionIdIeComposition.watch⟩, ⟨cellPortionIdIeSaysWhatIsSo.watch⟩, ⟨sfnOffsetIeComposition.watch⟩, ⟨sfnOffsetIeSaysWhatIsSo.watch⟩, ⟨pdcMeasurementResultIeComposition.watch⟩, ⟨pdcMeasurementResultIeSaysWhatIsSo.watch⟩]
  scenario := referenceTimeIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def ranTimingSynchronisationStatusInformationIeCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "TIMING SYNCHRONISATION STATUS REPORT" { what := "the gNB-DU tells the gNB-CU the status of the timing synchronisation of the RAN", ie := ["RAN Timing Synchronisation Status Information"] },
    knows 2 2 "gNB-DU1" 1 "TIMING SYNCHRONISATION STATUS REPORT" { what := "it is the offsetScaledLogVariance of TS 23.501", ie := ["RAN Timing Synchronisation Status Information", "Clock Frequency Stability"] },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "TIMING SYNCHRONISATION STATUS REPORT", ies := [num "Transaction ID" 1, group "RAN Timing Synchronisation Status Information" [word "Clock Frequency Stability" "0000000000000000"]] },
    knows 4 4 "gNB-DU1" 2 "TIMING SYNCHRONISATION STATUS REPORT" { what := "it is the clock accuracy of TS 23.501", ie := ["RAN Timing Synchronisation Status Information", "Clock Accuracy"] },
    knows 5 5 "gNB-DU1" 2 "TIMING SYNCHRONISATION STATUS REPORT" { what := "it is the absolute accuracy of the clock, in units of 25 ns", ie := ["RAN Timing Synchronisation Status Information", "Clock Accuracy", "Value", "Clock Accuracy Value"] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 2 { name := "TIMING SYNCHRONISATION STATUS REPORT", ies := [num "Transaction ID" 1, group "RAN Timing Synchronisation Status Information" [group "Clock Accuracy" [group "Value" [num "Clock Accuracy Value" 1]]]] }]
def ranTimingSynchronisationStatusInformationIeSubject : Subject where
  title := "F1AP elements: RAN Timing Synchronisation Status Information, Clock Accuracy"
  members := [⟨ranTimingSynchronisationStatusInformationIeComposition.watch⟩, ⟨ranTimingSynchronisationStatusInformationIeSaysWhatIsSo.watch⟩, ⟨clockAccuracyIeComposition.watch⟩, ⟨clockAccuracyIeSaysWhatIsSo.watch⟩]
  scenario := ranTimingSynchronisationStatusInformationIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
