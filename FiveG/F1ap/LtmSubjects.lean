import FiveG.F1ap.Ltm

/-! F1AP, LTM and what it measures: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def ltmCellsToBeReleasedListIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "these LTM cells are to be released", ie := ["LTM Cells To Be Released List"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "LTM Cells To Be Released List" [[num "LTM Cell ID" 7]]] },
    knows 3 3 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the preparation of LTM: the lower layer reference configuration is asked for, or it is the one that was made", ie := ["LTM Information Modify", "Reference Configuration"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Information Modify" [word "LTM Indicator" "true", group "Reference Configuration" [group "Reference Configuration Information" [group "LTM Reference Configuration" [group "CellGroupConfig" []]]]]] },
    knows 5 5 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "these are the LTM cells, each with its configuration ID", ie := ["LTM Configuration ID Mapping List"] },
    knows 6 6 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of LTM-CandidateId of TS 38.331", ie := ["LTM Configuration ID Mapping List", "LTM Configuration ID"], place := [1] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "LTM Configuration ID Mapping List" [[num "LTM Cell ID" 7, num "LTM Configuration ID" 1]]] },
    knows 8 8 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "these are the configurations of the early UL synchronisation for the UE", ie := ["Early Sync Candidate Cell Information List", "Early UL Sync Configuration"], place := [1] },
    knows 9 9 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the IDs of the source gNB-DU and of the candidate gNB-DUs", ie := ["Early Sync Candidate Cell Information List", "Early UL Sync Configuration", "LTM gNB-DUs List"], place := [1] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "Early Sync Candidate Cell Information List" [[num "Cell ID" 7, group "Early UL Sync Configuration" [group "RACH Configuration" [group "EarlyUL-SyncConfig" []], list "LTM gNB-DUs List" [[num "LTM gNB-DU ID" 1]]]]]], criticality := [("Early Sync Candidate Cell Information List > Early UL Sync Configuration > LTM gNB-DUs List > LTM gNB ID", .reject)] }]
def ltmCellsToBeReleasedListIeSubject : Subject where
  title := "F1AP elements: LTM Cells To Be Released List, Reference Configuration, LTM Configuration ID Mapping List, Early UL Sync Configuration"
  members := [⟨ltmCellsToBeReleasedListIeComposition.watch⟩, ⟨ltmCellsToBeReleasedListIeSaysWhatIsSo.watch⟩, ⟨referenceConfigurationIeComposition.watch⟩, ⟨referenceConfigurationIeContentAsSaid.watch⟩, ⟨referenceConfigurationIeSaysWhatIsSo.watch⟩, ⟨ltmConfigurationIdMappingListIeComposition.watch⟩, ⟨ltmConfigurationIdMappingListIeSaysWhatIsSo.watch⟩, ⟨earlyUlSyncConfigurationIeComposition.watch⟩, ⟨earlyUlSyncConfigurationIeContentAsSaid.watch⟩, ⟨earlyUlSyncConfigurationIeSaysWhatIsSo.watch⟩]
  scenario := ltmCellsToBeReleasedListIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def preambleIndexListIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "these preamble indexes are to be used for the UE", ie := ["Early Sync Candidate Cell Information List", "Early UL Sync Configuration", "LTM gNB-DUs List", "Preamble Index List"], place := [1, 1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "Early Sync Candidate Cell Information List" [[num "Cell ID" 7, group "Early UL Sync Configuration" [raw "RACH Configuration" [1], list "LTM gNB-DUs List" [[num "LTM gNB-DU ID" 1, list "Preamble Index List" [[num "Preamble Index" 1]]]]]]]] },
    knows 3 3 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the CSI resource configuration for LTM", ie := ["LTM Information Modify", "CSI Resource Configuration"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Information Modify" [word "LTM Indicator" "true", group "CSI Resource Configuration" [group "CSI Resource Configuration To AddMod List" [group "ltm-CSI-ResourceConfigToAddModList" []], group "CSI Resource Configuration To Release List" [group "ltm-CSI-ResourceConfigToReleaseList" []]]]] },
    knows 5 5 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the configuration of the L2 reset for the serving cell and the LTM candidate cells", ie := ["LTM Reset Information"] },
    knows 6 6 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the present serving cell", ie := ["LTM Reset Information", "Serving Cell L2 Reset Configuration"] },
    knows 7 7 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the LTM candidate cell with the Cell ID of this item", ie := ["LTM Reset Information", "LTM L2 Reset Configuration List", "LTM L2 Reset Configuration"], place := [1] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Reset Information" [group "Serving Cell L2 Reset Configuration" [group "ltm-ServingCellNoResetID" []], list "LTM L2 Reset Configuration List" [[num "Cell ID" 7, group "LTM L2 Reset Configuration" [group "ltm-NoResetID" []]]]]] },
    knows 9 9 "gNB-CU1" 4 "CU-DU MOBILITY INITIATION REQUEST" { what := "it is a candidate cell with the SSB index that goes with it", ie := ["Mobility Trigger", "Cell Switch Information", "Candidate Cell with Beam Information"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "CU-DU MOBILITY INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Mobility Trigger" [word "Triggering Indication" "00000000", group "Cell Switch Information" [group "Candidate Cell with Beam Information" [num "Candidate Cell ID" 7, num "SSB Index" 1]]]] }]
def preambleIndexListIeSubject : Subject where
  title := "F1AP elements: Preamble Index List, CSI Resource Configuration, LTM Reset Information, Candidate Cell with Beam Information"
  members := [⟨preambleIndexListIeComposition.watch⟩, ⟨preambleIndexListIeSaysWhatIsSo.watch⟩, ⟨csiResourceConfigurationIeComposition.watch⟩, ⟨csiResourceConfigurationIeContentAsSaid.watch⟩, ⟨csiResourceConfigurationIeSaysWhatIsSo.watch⟩, ⟨ltmResetInformationIeComposition.watch⟩, ⟨ltmResetInformationIeContentAsSaid.watch⟩, ⟨ltmResetInformationIeSaysWhatIsSo.watch⟩, ⟨candidateCellWithBeamInformationIeComposition.watch⟩, ⟨candidateCellWithBeamInformationIeSaysWhatIsSo.watch⟩]
  scenario := preambleIndexListIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def candidateCellWithBeamInformationListIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "these are candidate cells with the SSB indexes that go with them", ie := ["Mobility Trigger", "Early UL Sync Information", "Candidate Cell with Beam Information List"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU MOBILITY INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Mobility Trigger" [word "Triggering Indication" "00000000", group "Early UL Sync Information" [list "Candidate Cell with Beam Information List" [[num "Candidate Cell ID" 7, list "SSB Index List" [[num "SSB Index" 1]]]]]]] },
    knows 3 3 "gNB-CU1" 2 "CU-DU MOBILITY INITIATION REQUEST" { what := "it has the value of RSRP-Range of TS 38.331", ie := ["Assistance Information", "Serving Cell Measurements", "SSB Index with Measurements List", "Selected Measurement Quantities", "RSRP"], place := [1] },
    knows 4 4 "gNB-CU1" 2 "CU-DU MOBILITY INITIATION REQUEST" { what := "it has the value of RSRQ-Range of TS 38.331", ie := ["Assistance Information", "Serving Cell Measurements", "SSB Index with Measurements List", "Selected Measurement Quantities", "RSRQ"], place := [1] },
    knows 5 5 "gNB-CU1" 2 "CU-DU MOBILITY INITIATION REQUEST" { what := "it has the value of SINR-Range of TS 38.331", ie := ["Assistance Information", "Serving Cell Measurements", "SSB Index with Measurements List", "Selected Measurement Quantities", "SINR"], place := [1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "CU-DU MOBILITY INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Assistance Information" [group "Serving Cell Measurements" [num "Serving Cell ID" 7, list "SSB Index with Measurements List" [[num "SSB Index" 1, group "Selected Measurement Quantities" [num "RSRP" 1, num "RSRQ" 1, num "SINR" 1]]]], list "Candidate Cell Measurements List" [[num "Candidate Cell ID" 7, list "SSB Index with Measurements List" [[num "SSB Index" 1, num "Selected Measurement Quantities" 7]]]]]] },
    knows 7 7 "gNB-CU1" 3 "GNB-CU CONFIGURATION UPDATE" { what := "this is the configuration of the NZP CSI-RS resources of an NR cell", ie := ["Neighbour Cell Information List", "NZP CSI-RS Resources Configuration"], place := [1] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "GNB-CU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Neighbour Cell Information List" [[num "NR CGI" 7, group "NZP CSI-RS Resources Configuration" [group "NZP-CSI-RS-ResourceSet" [group "NZP-CSI-RS-ResourceSet" []], list "NZP-CSI-RS-Resource List" [[group "NZP-CSI-RS-Resource" [group "NZP-CSI-RS-Resource" []]]]]]]] },
    knows 9 9 "gNB-CU1" 4 "GNB-CU CONFIGURATION UPDATE" { what := "these are SRS resources of UEs in the present cell", ie := ["Neighbour Cell Information List", "SRS Resource Configuration"], place := [1] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "GNB-CU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Neighbour Cell Information List" [[num "NR CGI" 7, list "SRS Resource Configuration" [[group "SRS Resource" [group "SRS-Resource" []]]]]]] }]
def candidateCellWithBeamInformationListIeSubject : Subject where
  title := "F1AP elements: Candidate Cell with Beam Information List, Measurement Quantities, NZP CSI-RS Resources Configuration, SRS Resource Configuration"
  members := [⟨candidateCellWithBeamInformationListIeComposition.watch⟩, ⟨candidateCellWithBeamInformationListIeSaysWhatIsSo.watch⟩, ⟨measurementQuantitiesIeComposition.watch⟩, ⟨measurementQuantitiesIeSaysWhatIsSo.watch⟩, ⟨nzpCsiRsResourcesConfigurationIeComposition.watch⟩, ⟨nzpCsiRsResourcesConfigurationIeContentAsSaid.watch⟩, ⟨nzpCsiRsResourcesConfigurationIeSaysWhatIsSo.watch⟩, ⟨srsResourceConfigurationIeComposition.watch⟩, ⟨srsResourceConfigurationIeContentAsSaid.watch⟩, ⟨srsResourceConfigurationIeSaysWhatIsSo.watch⟩]
  scenario := candidateCellWithBeamInformationListIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def lastVisitedLtmCellsIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "these are the last LTM cell switches in a row: each time a cell that served the UE began an LTM cell switch", ie := ["Last Visited LTM Cells"] },
    knows 2 2 "gNB-CU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "the newest entry is the first of the list", ie := ["Last Visited LTM Cells", "Last Visited LTM Cell List"] },
    knows 3 3 "gNB-CU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "the UE stayed in the cell for this many tenths of a second", ie := ["Last Visited LTM Cells", "Last Visited LTM Cell List", "Time UE Stayed in Cell"], place := [1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU CELL SWITCH NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "Cell ID" 7, group "Last Visited LTM Cells" [list "Last Visited LTM Cell List" [[num "Cell ID" 7, num "Time UE Stayed in Cell" 1]]]] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it helps the UE to make the keys of the AS security during an LTM cell switch to one of the candidate cells", ie := ["LTM Security Information"] },
    knows 6 6 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the NCC of TS 33.501", ie := ["LTM Security Information", "Next Hop Chaining Count"] },
    knows 7 7 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the present serving cell", ie := ["LTM Security Information", "Serving Cell No Security Change ID"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Security Information" [num "Next Hop Chaining Count" 1, group "Serving Cell No Security Change ID" [group "ltm-ServingCellNoSecurityChangeID" []], list "Security Change Candidate Cell Information List" [[num "Cell ID" 7, group "No Security Change ID" [group "ltm-NoSecurityChangeID" []]]]]] },
    knows 9 9 "gNB-DU1" 3 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the CSI-RS resource configuration for LTM", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement"] },
    sends 10 10 "gNB-DU1" "gNB-CU1" 3 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Configuration" [list "SSB Information" [[num "SSB Configuration" 7, num "PCI" 1]], group "CSI-RS Resource Configuration for L1 measurement" [raw "CSI-RS Resource Configuration To Release List" [1]]]] },
    does 11 11 "gNB-CU1" 3 "UE CONTEXT MODIFICATION RESPONSE" { what := "uses the IE", yes := false, ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "CSI-RS Resource Configuration To Release List"] },
    knows 12 12 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "the L1 execution conditions of conditional LTM are asked for, for these LTM candidate cells", ie := ["LTM Information Modify", "Request for L1 Execution Condition"] },
    sends 13 13 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Information Modify" [word "LTM Indicator" "true", list "Request for L1 Execution Condition" [[num "Candidate Cell ID" 7]]]] }]
def lastVisitedLtmCellsIeSubject : Subject where
  title := "F1AP elements: Last visited LTM Cells, LTM Security Information, CSI-RS Resource Configuration, Request for L1 Execution Condition"
  members := [⟨lastVisitedLtmCellsIeComposition.watch⟩, ⟨lastVisitedLtmCellsIeSaysWhatIsSo.watch⟩, ⟨ltmSecurityInformationIeComposition.watch⟩, ⟨ltmSecurityInformationIeContentAsSaid.watch⟩, ⟨ltmSecurityInformationIeSaysWhatIsSo.watch⟩, ⟨csiRsResourceConfigurationIeComposition.watch⟩, ⟨csiRsResourceConfigurationIeSaysWhatIsSo.watch⟩, ⟨csiRsResourceConfigurationIeUse.watch⟩, ⟨requestForL1ExecutionConditionIeComposition.watch⟩, ⟨requestForL1ExecutionConditionIeSaysWhatIsSo.watch⟩]
  scenario := lastVisitedLtmCellsIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def l1ExecutionConditionListIeCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "the UE is to use these L1 execution conditions of conditional LTM", ie := ["LTM Configuration", "L1 Execution Condition List"] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Configuration" [list "SSB Information" [[num "SSB Configuration" 7, num "PCI" 1]], list "L1 Execution Condition List" [[num "LTM Cell ID" 7, group "Execution Condition" [group "LTM-CSI-ReportConfigId-r18" []]]]]] },
    knows 3 3 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is about the residual TA for LTM", ie := ["Early Sync Candidate Cell Information List", "LTM Residual TA Information List"], place := [1] },
    knows 4 4 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the TA value of TS 38.213", ie := ["Early Sync Candidate Cell Information List", "LTM Residual TA Information List", "TA Value"], place := [1, 1] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "its unit is ms", ie := ["Early Sync Candidate Cell Information List", "LTM Residual TA Information List", "TAT Remaining Time"], place := [1, 1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "Early Sync Candidate Cell Information List" [[num "Cell ID" 7, list "LTM Residual TA Information List" [[num "TA Value" 1, num "TAT Remaining Time" 1, group "TAG ID Pointer" [group "tag-Id-ptr" []]]]]]] },
    knows 7 7 "gNB-DU1" 3 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the CSI-RS resource configuration for LTM", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-RS Resource Configuration"] },
    sends 8 8 "gNB-DU1" "gNB-CU1" 3 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Configuration" [list "SSB Information" [[num "SSB Configuration" 7, num "PCI" 1]], group "CSI-RS Resource Configuration for L1 measurement" [group "Periodic CSI-RS Resource Configuration" [group "CSI-RS Resource to AddMod List" [group "ltm-NZP-CSI-RS-ResourceToAddModList" []], group "CSI-RS Resource to Release List" [group "ltm-NZP-CSI-RS-ResourceToReleaseList" []]]]]] },
    knows 9 9 "gNB-DU1" 4 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the CSI-RS resource set configuration for LTM", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-RS Resource Set Configuration"] },
    sends 10 10 "gNB-DU1" "gNB-CU1" 4 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Configuration" [list "SSB Information" [[num "SSB Configuration" 7, num "PCI" 1]], group "CSI-RS Resource Configuration for L1 measurement" [group "Periodic CSI-RS Resource Set Configuration" [group "CSI-RS Resource Set to AddMod List" [group "ltm-NZP-CSI-RS-ResourceSetToAddModList" []], group "CSI-RS Resource Set to Release List" [group "ltm-NZP-CSI-RS-ResourceSetToReleaseList" []]]]]], criticality := [("LTM Configuration > CSI-RS Resource Configuration for L1 measurement > Periodic CSI-RS Resource Set Configuration > CSI-RS Resource Set to Release List", .ignore)] }]
def l1ExecutionConditionListIeSubject : Subject where
  title := "F1AP elements: L1 Execution Condition List, LTM Residual TA Information List, NZP CSI-RS Resource Configuration, NZP CSI-RS Resource Set Configuration"
  members := [⟨l1ExecutionConditionListIeComposition.watch⟩, ⟨l1ExecutionConditionListIeContentAsSaid.watch⟩, ⟨l1ExecutionConditionListIeSaysWhatIsSo.watch⟩, ⟨ltmResidualTaInformationListIeComposition.watch⟩, ⟨ltmResidualTaInformationListIeContentAsSaid.watch⟩, ⟨ltmResidualTaInformationListIeSaysWhatIsSo.watch⟩, ⟨nzpCsiRsResourceConfigurationIeComposition.watch⟩, ⟨nzpCsiRsResourceConfigurationIeContentAsSaid.watch⟩, ⟨nzpCsiRsResourceConfigurationIeSaysWhatIsSo.watch⟩, ⟨nzpCsiRsResourceSetConfigurationIeComposition.watch⟩, ⟨nzpCsiRsResourceSetConfigurationIeContentAsSaid.watch⟩, ⟨nzpCsiRsResourceSetConfigurationIeSaysWhatIsSo.watch⟩]
  scenario := l1ExecutionConditionListIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def csiImResourceConfigurationIeCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the CSI-IM resource configuration for LTM", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-IM Resource Configuration"] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Configuration" [list "SSB Information" [[num "SSB Configuration" 7, num "PCI" 1]], group "CSI-RS Resource Configuration for L1 measurement" [group "Periodic CSI-IM Resource Configuration" [group "CSI-IM Resource to AddMod List" [group "ltm-CSI-IM-ResourceToAddModList" []], group "CSI-IM ResourceSet to AddMod List" [group "ltm-CSI-IM-ResourceSetToAddModList" []], group "CSI-IM Resource to Release List" [group "ltm-CSI-IM-ResourceToReleaseList" []]]]]], criticality := [("LTM Configuration > CSI-RS Resource Configuration for L1 measurement > Periodic CSI-IM Resource Configuration > CSI-IM Resource to Release List", .ignore), ("LTM Configuration > CSI-RS Resource Configuration for L1 measurement > Periodic CSI-IM Resource Configuration > CSI-IM ResourceSet to Release List", .ignore)] },
    knows 3 3 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the early synchronisation resources of these candidate gNB-DUs are to be released", ie := ["Early Sync Candidate Cell Information List", "Early Sync Information Release"], place := [1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "Early Sync Candidate Cell Information List" [[num "Cell ID" 7, list "Early Sync Information Release" [[num "gNB-DU ID" 1]]]]] }]
def csiImResourceConfigurationIeSubject : Subject where
  title := "F1AP elements: CSI-IM Resource Configuration, Early Sync Information Release"
  members := [⟨csiImResourceConfigurationIeComposition.watch⟩, ⟨csiImResourceConfigurationIeContentAsSaid.watch⟩, ⟨csiImResourceConfigurationIeSaysWhatIsSo.watch⟩, ⟨earlySyncInformationReleaseIeComposition.watch⟩, ⟨earlySyncInformationReleaseIeSaysWhatIsSo.watch⟩]
  scenario := csiImResourceConfigurationIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
