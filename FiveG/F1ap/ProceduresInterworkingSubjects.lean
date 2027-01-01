import FiveG.F1ap.ProceduresInterworking

/-! F1AP, the coordination, the status, the removal and the load of the interface: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def gnbDuResourceCoordinationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU RESOURCE COORDINATION REQUEST", ies := [word "Request type" "offer", raw "E-UTRA - NR Cell Resource Coordination Request Container" [1]] },
  does 2 2 "gNB-DU1" 0 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "extracts what is in it", ie := ["E-UTRA - NR Cell Resource Coordination Request Container"] },
  knows 3 3 "gNB-CU1" 0 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "it is to share spectrum between E-UTRA and NR", yes := false },
  omits 4 4 "gNB-CU1" 0 "GNB-DU RESOURCE COORDINATION REQUEST",
  knows 5 5 "gNB-CU1" 0 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "this is the EN-DC case" },
  knows 6 6 "gNB-CU1" 0 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "this is an NG-RAN case" },
  knows 7 7 "gNB-CU1" 0 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "the coordination is initiated by the NR side", ie := ["Ignore Coordination Request Container"] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU RESOURCE COORDINATION REQUEST", ies := [num "Transaction ID" 7, word "Request type" "offer", group "E-UTRA - NR Cell Resource Coordination Request Container" [group "X2AP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" [], group "XnAP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" []], word "Ignore Coordination Request Container" "yes"] }]
def gnbDuResourceCoordinationProcedureSubject : Subject where
  title := "F1AP: gNB-DU Resource Coordination"
  members := [⟨gnbDuResourceCoordinationRequestSignallingInGeneral.watch⟩, ⟨gnbDuResourceCoordinationRequestOccasionsInGeneral.watch⟩, ⟨gnbDuResourceCoordinationRequestPasses.watch⟩, ⟨gnbDuResourceCoordinationRequestHandling.watch⟩, ⟨gnbDuResourceCoordinationRequestIncludes.watch⟩, ⟨gnbDuResourceCoordinationRequestValues.watch⟩]
  scenario := gnbDuResourceCoordinationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def gnbDuStatusIndicationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU STATUS INDICATION", ies := [word "gNB-DU Overload Information" "overloaded"] },
  finds 2 2 "gNB-CU1" 0 "GNB-DU STATUS INDICATION" { what := "a new GNB-DU STATUS INDICATION has told that the overload is over", yes := false, ie := ["gNB-DU Overload Information"] },
  does 3 3 "gNB-CU1" 0 "GNB-DU STATUS INDICATION" { what := "takes measures to reduce the overload", ie := ["gNB-DU Overload Information"] },
  knows 4 4 "gNB-DU1" 0 "GNB-DU STATUS INDICATION" { what := "this is the overload status of the gNB-DU" },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU STATUS INDICATION", ies := [num "Transaction ID" 7, word "gNB-DU Overload Information" "overloaded"] }]
def gnbDuStatusIndicationProcedureSubject : Subject where
  title := "F1AP: gNB-DU Status Indication"
  members := [⟨gnbDuStatusIndicationPassesInGeneral.watch⟩, ⟨gnbDuStatusIndicationSignallingInGeneral.watch⟩, ⟨gnbDuStatusIndicationHandling.watch⟩]
  scenario := gnbDuStatusIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def f1RemovalProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "F1 REMOVAL RESPONSE", ies := [] },
  does 2 2 "gNB-DU1" 0 "F1 REMOVAL RESPONSE" { what := "erases the configuration data of the application that it has for this interface" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "F1 REMOVAL REQUEST", ies := [] },
  finds 4 4 "gNB-CU1" 0 "F1 REMOVAL REQUEST" { what := "it can accept the removal of the interface instance" },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "F1 REMOVAL RESPONSE", ies := [num "Transaction ID" 7] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "F1 REMOVAL REQUEST", ies := [] },
  finds 7 7 "gNB-CU1" 0 "F1 REMOVAL REQUEST" { what := "the other node has received the F1 REMOVAL RESPONSE" },
  does 8 8 "gNB-CU1" 0 "F1 REMOVAL REQUEST" { what := "removes all the resources of this interface instance" },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "F1 REMOVAL RESPONSE", ies := [] },
  does 10 10 "gNB-DU1" 0 "F1 REMOVAL RESPONSE" { what := "starts to remove the TNL association with the other node, if it applies" },
  sends 11 11 "gNB-DU1" "gNB-CU1" 0 { name := "F1 REMOVAL REQUEST", ies := [] },
  finds 12 12 "gNB-CU1" 0 "F1 REMOVAL REQUEST" { what := "it can accept the removal of the interface instance", yes := false },
  sends 13 13 "gNB-CU1" "gNB-DU1" 0 { name := "F1 REMOVAL FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  knows 14 14 "gNB-CU1" 0 "F1 REMOVAL FAILURE" { what := "the sender cannot accept the removal of the interface instance" },
  knows 15 15 "gNB-CU1" 0 "F1 REMOVAL FAILURE" { what := "it tells why the removal is not accepted", ie := ["Cause"] },
  sends 16 16 "gNB-CU1" "gNB-DU1" 0 { name := "F1 REMOVAL FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def f1RemovalProcedureSubject : Subject where
  title := "F1AP: F1 Removal"
  members := [⟨f1RemovalRequestSignallingInGeneral.watch⟩, ⟨f1RemovalResponseHandlingInGeneral.watch⟩, ⟨f1RemovalRequestHandling.watch⟩, ⟨f1RemovalRequestHandlingAllowed.watch⟩, ⟨f1RemovalResponseHandlingAllowed.watch⟩, ⟨f1RemovalRequestHandlingUnsuccessfully.watch⟩, ⟨f1RemovalFailureTellsUnsuccessfully.watch⟩]
  scenario := f1RemovalProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def networkAccessRateReductionProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "NETWORK ACCESS RATE REDUCTION", ies := [num "UAC Assistance Information" 7] },
  does 2 2 "gNB-DU1" 0 "NETWORK ACCESS RATE REDUCTION" { what := "sets with it the parameters of Unified Access Barring", ie := ["UAC Assistance Information"] },
  knows 3 3 "gNB-CU1" 0 "NETWORK ACCESS RATE REDUCTION" { what := "UEs have to access the network at a lower rate" },
  knows 4 4 "gNB-CU1" 0 "NETWORK ACCESS RATE REDUCTION" { what := "the rate at which UEs access the network has to come down from its present level" },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "NETWORK ACCESS RATE REDUCTION", ies := [num "Transaction ID" 7, num "UAC Assistance Information" 7] }]
def networkAccessRateReductionProcedureSubject : Subject where
  title := "F1AP: Network Access Rate Reduction"
  members := [⟨networkAccessRateReductionSignallingInGeneral.watch⟩, ⟨networkAccessRateReductionTellsInGeneral.watch⟩, ⟨networkAccessRateReductionPasses.watch⟩, ⟨networkAccessRateReductionHandlingAdvised.watch⟩]
  scenario := networkAccessRateReductionProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def resourceStatusReportingInitiationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"] },
  finds 2 2 "gNB-DU1" 0 "RESOURCE STATUS REQUEST" { what := "it can provide everything that is requested", ie := ["Registration Request"] },
  does 3 3 "gNB-DU1" 0 "RESOURCE STATUS REQUEST" { what := "initiates the measurement with the parameters of the request", ie := ["Registration Request"] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS UPDATE", ies := [num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, list "Cell Measurement Result" [[num "Cell ID" 7, group "Composite Available Capacity Group" [group "Composite Available Capacity Downlink" [num "Cell Capacity Class Value" 7, num "Capacity Value" 7], num "Composite Available Capacity Uplink" 7]]]] },
  does 5 5 "gNB-CU1" 0 "RESOURCE STATUS UPDATE" { what := "gives with it a weight to the available capacity that the Capacity Value tells", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Cell Capacity Class Value"], place := [1] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"] },
  finds 7 7 "gNB-DU1" 0 "RESOURCE STATUS REQUEST" { what := "it can provide everything that is requested", yes := false },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS FAILURE", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Cause" 7] },
  knows 9 9 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
  knows 10 10 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
  knows 11 11 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "this is the kind of request for which the resource status is needed", ie := ["Registration Request"] },
  knows 12 12 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "the request applies to these cells", ie := ["Cell To Report List"] },
  knows 13 13 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "the Report Characteristics asks for measurements by cell", ie := ["Cell To Report List"] },
  sends 14 14 "gNB-CU1" "gNB-DU1" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, word "Registration Request" "add", list "Cell To Report List" [[num "Cell ID" 7]], word "Reporting Periodicity" "500ms"] },
  sends 15 15 "gNB-CU1" "gNB-DU1" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, word "Registration Request" "start", word "Report Characteristics" "11111110000000000000000000000000"] },
  knows 16 16 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "these are results of the measurements asked for" },
  knows 17 17 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
  knows 18 18 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
  knows 19 19 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "in this part of the NR-U Channel Bandwidth, the access procedure for shared spectrum was performed during the last reporting period", ie := ["Cell Measurement Result", "NR-U Channel List", "NR-U Channel ID"], place := [1, 1] },
  knows 20 20 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 21 21 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] },
  knows 22 22 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] },
  knows 23 23 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] },
  knows 24 24 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "supports it", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"] },
  knows 25 25 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] },
  knows 26 26 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] },
  knows 27 27 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "supports it", ie := ["Cell Measurement Result", "Radio Resource Status"] },
  knows 28 28 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 29 29 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 30 30 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 31 31 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] },
  knows 32 32 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] },
  knows 33 33 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports MIMO", ie := ["Cell Measurement Result", "Radio Resource Status", "MIMO PRB usage Information"], place := [1] },
  knows 34 34 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 35 35 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 36 36 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has only SSB areas of the SSB To Report List", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 37 37 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the slices that the request asks for", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] },
  knows 38 38 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 39 39 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 40 40 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 41 41 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 42 42 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 43 43 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 44 44 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 45 45 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 46 46 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 47 47 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "it has the slices that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] },
  knows 48 48 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "its results are those of the measurements that the preceding initiation has successfully started" },
  sends 49 49 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS UPDATE", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Hardware Load Indicator" 7, num "TNL Capacity Indicator" 7, list "Cell Measurement Result" [[num "Cell ID" 7, group "Radio Resource Status" [list "SSB Area Radio Resource Status List" [[num "SSB Index" 1, num "SSB Area DL GBR PRB usage" 1, num "SSB Area UL GBR PRB usage" 1, num "SSB Area DL non-GBR PRB usage" 1, num "SSB Area UL non-GBR PRB usage" 1, num "SSB Area DL Total PRB usage" 1, num "SSB Area UL Total PRB usage" 1]], list "Slice Radio Resource List" [[num "PLMN Identity" 7, list "S-NSSAI Radio Resource Status List" [[num "S-NSSAI" 7, num "S-NSSAI DL GBR PRB usage" 1, num "S-NSSAI UL GBR PRB usage" 1, num "S-NSSAI DL non-GBR PRB usage" 1, num "S-NSSAI UL non-GBR PRB usage" 1, num "Slice DL Total PRB allocation" 1, num "Slice UL Total PRB allocation" 1]]]], group "MIMO PRB usage Information" [num "DL GBR PRB usage for MIMO" 1, num "UL GBR PRB usage for MIMO" 1, num "DL non-GBR PRB usage for MIMO" 1, num "UL non-GBR PRB usage for MIMO" 1, num "DL Total PRB usage for MIMO" 1, num "UL Total PRB usage for MIMO" 1]], group "Composite Available Capacity Group" [group "Composite Available Capacity Downlink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Supplementary Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]]], list "Slice Available Capacity" [[num "PLMN Identity" 7, list "S-NSSAI Available Capacity List" [[num "S-NSSAI" 7, num "Slice Available Capacity Value Downlink" 1, num "Slice Available Capacity Value Uplink" 1]]]], num "Number of Active UEs" 7, list "NR-U Channel List" [[num "NR-U Channel ID" 1, num "Channel Occupancy Time Percentage DL" 1, below "Energy Detection Threshold DL" 100]]]], group "Node Associated Info Result" [num "Energy Cost" 1]] }]
def resourceStatusReportingInitiationProcedureSubject : Subject where
  title := "F1AP: Resource Status Reporting Initiation"
  members := [⟨resourceStatusRequestSignallingInGeneral.watch⟩, ⟨resourceStatusRequestPasses.watch⟩, ⟨resourceStatusRequestHandling.watch⟩, ⟨resourceStatusRequestIncludes.watch⟩, ⟨resourceStatusUpdateIncludes.watch⟩, ⟨resourceStatusUpdateTells.watch⟩, ⟨resourceStatusUpdateMayInclude.watch⟩, ⟨resourceStatusUpdateHandling.watch⟩, ⟨resourceStatusRequestHandlingUnsuccessfully.watch⟩]
  scenario := resourceStatusReportingInitiationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def resourceStatusReportingInitiationProcedure2Course : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"] },
  finds 2 2 "gNB-DU1" 0 "RESOURCE STATUS REQUEST" { what := "no bit of the Report Characteristics is 1" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS FAILURE", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Cause" 7] },
  knows 4 4 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request" },
  knows 5 5 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "the new request has the content and the Transaction ID of the previous one" },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, word "Registration Request" "add", list "Cell To Report List" [[num "Cell ID" 7]], word "Reporting Periodicity" "500ms"] },
  knows 7 7 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request" },
  knows 8 8 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "it starts the same procedure again" },
  knows 9 9 "gNB-CU1" 0 "RESOURCE STATUS REQUEST" { what := "the new request has the content and the Transaction ID of the previous one", yes := false },
  omits 10 10 "gNB-CU1" 0 "RESOURCE STATUS REQUEST",
  knows 11 11 "gNB-DU1" 0 "RESOURCE STATUS FAILURE" { what := "there is a measurement object asked for whose measurement cannot be started" },
  knows 12 12 "gNB-DU1" 0 "RESOURCE STATUS FAILURE" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
  knows 13 13 "gNB-DU1" 0 "RESOURCE STATUS FAILURE" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
  knows 14 14 "gNB-DU1" 0 "RESOURCE STATUS FAILURE" { what := "it tells why the measurements are not initiated", ie := ["Cause"] },
  sends 15 15 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS FAILURE", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Cause" 7] }]
def resourceStatusReportingInitiationProcedure2Subject : Subject where
  title := "F1AP: Resource Status Reporting Initiation, part 2"
  members := [⟨resourceStatusFailureTellsUnsuccessfully.watch⟩, ⟨resourceStatusRequestAllowedOccasionsAbnormally.watch⟩, ⟨resourceStatusRequestOccasionsAbnormally.watch⟩, ⟨resourceStatusRequestHandlingAbnormally.watch⟩]
  scenario := resourceStatusReportingInitiationProcedure2Course
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def resourceStatusReportingProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS UPDATE", ies := [num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1] },
  finds 2 2 "gNB-CU1" 0 "RESOURCE STATUS UPDATE" { what := "the message lacks some results of the admitted measurements" },
  does 3 3 "gNB-CU1" 0 "RESOURCE STATUS UPDATE" { what := "considers that the gNB-DU did not have these results" },
  knows 4 4 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "a Resource Status Reporting Initiation has succeeded for these measurements", yes := false },
  omits 5 5 "gNB-DU1" 0 "RESOURCE STATUS UPDATE",
  knows 6 6 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "a Resource Status Reporting Initiation has succeeded for these measurements" },
  knows 7 7 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "it has results to report of the admitted measurements" },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS UPDATE", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Hardware Load Indicator" 7, num "TNL Capacity Indicator" 7, list "Cell Measurement Result" [[num "Cell ID" 7, group "Radio Resource Status" [list "SSB Area Radio Resource Status List" [[num "SSB Index" 1, num "SSB Area DL GBR PRB usage" 1, num "SSB Area UL GBR PRB usage" 1, num "SSB Area DL non-GBR PRB usage" 1, num "SSB Area UL non-GBR PRB usage" 1, num "SSB Area DL Total PRB usage" 1, num "SSB Area UL Total PRB usage" 1]], list "Slice Radio Resource List" [[num "PLMN Identity" 7, list "S-NSSAI Radio Resource Status List" [[num "S-NSSAI" 7, num "S-NSSAI DL GBR PRB usage" 1, num "S-NSSAI UL GBR PRB usage" 1, num "S-NSSAI DL non-GBR PRB usage" 1, num "S-NSSAI UL non-GBR PRB usage" 1, num "Slice DL Total PRB allocation" 1, num "Slice UL Total PRB allocation" 1]]]], group "MIMO PRB usage Information" [num "DL GBR PRB usage for MIMO" 1, num "UL GBR PRB usage for MIMO" 1, num "DL non-GBR PRB usage for MIMO" 1, num "UL non-GBR PRB usage for MIMO" 1, num "DL Total PRB usage for MIMO" 1, num "UL Total PRB usage for MIMO" 1]], group "Composite Available Capacity Group" [group "Composite Available Capacity Downlink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Supplementary Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]]], list "Slice Available Capacity" [[num "PLMN Identity" 7, list "S-NSSAI Available Capacity List" [[num "S-NSSAI" 7, num "Slice Available Capacity Value Downlink" 1, num "Slice Available Capacity Value Uplink" 1]]]], num "Number of Active UEs" 7, list "NR-U Channel List" [[num "NR-U Channel ID" 1, num "Channel Occupancy Time Percentage DL" 1, below "Energy Detection Threshold DL" 100]]]], group "Node Associated Info Result" [num "Energy Cost" 1]] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "RESOURCE STATUS REQUEST", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, word "Registration Request" "start", word "Report Characteristics" "11111110000000000000000000000000"] },
  knows 10 10 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "these are results of the measurements asked for" },
  knows 11 11 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
  knows 12 12 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
  knows 13 13 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "in this part of the NR-U Channel Bandwidth, the access procedure for shared spectrum was performed during the last reporting period", ie := ["Cell Measurement Result", "NR-U Channel List", "NR-U Channel ID"], place := [1, 1] },
  knows 14 14 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 15 15 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] },
  knows 16 16 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] },
  knows 17 17 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] },
  knows 18 18 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "supports it", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"] },
  knows 19 19 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] },
  knows 20 20 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] },
  knows 21 21 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "supports it", ie := ["Cell Measurement Result", "Radio Resource Status"] },
  knows 22 22 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 23 23 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 24 24 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 25 25 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] },
  knows 26 26 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] },
  knows 27 27 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the cell supports MIMO", ie := ["Cell Measurement Result", "Radio Resource Status", "MIMO PRB usage Information"], place := [1] },
  knows 28 28 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 29 29 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 30 30 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has only SSB areas of the SSB To Report List", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] },
  knows 31 31 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the slices that the request asks for", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] },
  knows 32 32 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 33 33 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 34 34 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 35 35 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 36 36 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 37 37 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 38 38 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 39 39 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 40 40 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] },
  knows 41 41 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "it has the slices that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] },
  knows 42 42 "gNB-DU1" 0 "RESOURCE STATUS UPDATE" { what := "its results are those of the measurements that the preceding initiation has successfully started" },
  sends 43 43 "gNB-DU1" "gNB-CU1" 0 { name := "RESOURCE STATUS UPDATE", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Hardware Load Indicator" 7, num "TNL Capacity Indicator" 7, list "Cell Measurement Result" [[num "Cell ID" 7, group "Radio Resource Status" [list "SSB Area Radio Resource Status List" [[num "SSB Index" 1, num "SSB Area DL GBR PRB usage" 1, num "SSB Area UL GBR PRB usage" 1, num "SSB Area DL non-GBR PRB usage" 1, num "SSB Area UL non-GBR PRB usage" 1, num "SSB Area DL Total PRB usage" 1, num "SSB Area UL Total PRB usage" 1]], list "Slice Radio Resource List" [[num "PLMN Identity" 7, list "S-NSSAI Radio Resource Status List" [[num "S-NSSAI" 7, num "S-NSSAI DL GBR PRB usage" 1, num "S-NSSAI UL GBR PRB usage" 1, num "S-NSSAI DL non-GBR PRB usage" 1, num "S-NSSAI UL non-GBR PRB usage" 1, num "Slice DL Total PRB allocation" 1, num "Slice UL Total PRB allocation" 1]]]], group "MIMO PRB usage Information" [num "DL GBR PRB usage for MIMO" 1, num "UL GBR PRB usage for MIMO" 1, num "DL non-GBR PRB usage for MIMO" 1, num "UL non-GBR PRB usage for MIMO" 1, num "DL Total PRB usage for MIMO" 1, num "UL Total PRB usage for MIMO" 1]], group "Composite Available Capacity Group" [group "Composite Available Capacity Downlink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Supplementary Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]]], list "Slice Available Capacity" [[num "PLMN Identity" 7, list "S-NSSAI Available Capacity List" [[num "S-NSSAI" 7, num "Slice Available Capacity Value Downlink" 1, num "Slice Available Capacity Value Uplink" 1]]]], num "Number of Active UEs" 7, list "NR-U Channel List" [[num "NR-U Channel ID" 1, num "Channel Occupancy Time Percentage DL" 1, below "Energy Detection Threshold DL" 100]]]], group "Node Associated Info Result" [num "Energy Cost" 1]] }]
def resourceStatusReportingProcedureSubject : Subject where
  title := "F1AP: Resource Status Reporting"
  members := [⟨resourceStatusUpdateSignallingInGeneral.watch⟩, ⟨resourceStatusUpdatePassesInGeneral.watch⟩, ⟨resourceStatusUpdateOccasionsInGeneral.watch⟩, ⟨resourceStatusUpdateOccasions.watch⟩, ⟨resourceStatusUpdateTellsAgain.watch⟩, ⟨resourceStatusUpdateHandlingAgain.watch⟩]
  scenario := resourceStatusReportingProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def duCuTaInformationTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "DU-CU TA INFORMATION TRANSFER", ies := [list "DU to CU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, num "Source gNB-DU ID" 7]]] },
  finds 2 2 "gNB-CU1" 0 "DU-CU TA INFORMATION TRANSFER" { what := "supports it", ie := ["DU to CU TA Information List", "Candidate Cell ID"] },
  does 3 3 "gNB-CU1" 0 "DU-CU TA INFORMATION TRANSFER" { what := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", ie := ["DU to CU TA Information List", "Candidate Cell ID"], place := [1] },
  knows 4 4 "gNB-DU1" 0 "DU-CU TA INFORMATION TRANSFER" { what := "this is the TA value that TS 38.213 defines", ie := ["DU to CU TA Information List", "TA Value"], place := [1] },
  knows 5 5 "gNB-DU1" 0 "DU-CU TA INFORMATION TRANSFER" { what := "this is the RA-RNTI of TS 38.321", ie := ["DU to CU TA Information List", "RA-RNTI"], place := [1] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "DU-CU TA INFORMATION TRANSFER", ies := [num "Transaction ID" 7, list "DU to CU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, num "Source gNB-DU ID" 7, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]] }]
def duCuTaInformationTransferProcedureSubject : Subject where
  title := "F1AP: DU-CU TA Information Transfer"
  members := [⟨duCuTaInformationTransferSignallingInGeneral.watch⟩, ⟨duCuTaInformationTransferPasses.watch⟩, ⟨duCuTaInformationTransferHandling.watch⟩]
  scenario := duCuTaInformationTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def cuDuTaInformationTransferProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "CU-DU TA INFORMATION TRANSFER", ies := [list "CU to DU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1]]] },
  finds 2 2 "gNB-DU1" 0 "CU-DU TA INFORMATION TRANSFER" { what := "supports it", ie := ["CU to DU TA Information List", "Candidate Cell ID"] },
  does 3 3 "gNB-DU1" 0 "CU-DU TA INFORMATION TRANSFER" { what := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", ie := ["CU to DU TA Information List", "Candidate Cell ID"], place := [1] },
  knows 4 4 "gNB-CU1" 0 "CU-DU TA INFORMATION TRANSFER" { what := "this is the TA value that TS 38.213 defines", ie := ["CU to DU TA Information List", "TA Value"], place := [1] },
  knows 5 5 "gNB-CU1" 0 "CU-DU TA INFORMATION TRANSFER" { what := "this is the RA-RNTI of TS 38.321", ie := ["CU to DU TA Information List", "RA-RNTI"], place := [1] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "CU-DU TA INFORMATION TRANSFER", ies := [num "Transaction ID" 7, list "CU to DU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]] }]
def cuDuTaInformationTransferProcedureSubject : Subject where
  title := "F1AP: CU-DU TA Information Transfer"
  members := [⟨cuDuTaInformationTransferSignallingInGeneral.watch⟩, ⟨cuDuTaInformationTransferPasses.watch⟩, ⟨cuDuTaInformationTransferHandling.watch⟩]
  scenario := cuDuTaInformationTransferProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def rachIndicationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "RACH INDICATION", ies := [list "RA Report Indication List" [[num "gNB-CU UE F1AP ID" 7]]] },
  does 2 2 "gNB-CU1" 0 "RACH INDICATION" { what := "asks the UE for its RACH reports" },
  knows 3 3 "gNB-DU1" 0 "RACH INDICATION" { what := "the gNB-DU has performed these random access procedures" },
  knows 4 4 "gNB-DU1" 0 "RACH INDICATION" { what := "it is about random access procedures that have succeeded at the gNB-DU and that the gNB-CU does not know" },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "RACH INDICATION", ies := [num "Transaction ID" 7, list "RA Report Indication List" [[num "gNB-CU UE F1AP ID" 7]]] }]
def rachIndicationProcedureSubject : Subject where
  title := "F1AP: RACH Indication"
  members := [⟨rachIndicationSignallingInGeneral.watch⟩, ⟨rachIndicationPasses.watch⟩, ⟨rachIndicationTells.watch⟩, ⟨rachIndicationHandlingAllowed.watch⟩]
  scenario := rachIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def cliIndicationProcedureCourse : List Event := [
  knows 1 1 "gNB-DU1" 0 "CLI INDICATION" { what := "it is the strongest DL SSB beam", ie := ["CLI Measurement Result List", "SSB Index"], place := [1] },
  knows 2 2 "gNB-DU1" 0 "CLI INDICATION" { what := "it is the strongest DL beam of NZP CSI-RS, by the relative index of the CSI-RS resource in the set of resources that was signalled", ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], place := [1] },
  knows 3 3 "gNB-DU1" 0 "CLI INDICATION" { what := "CLI has to be mitigated", ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], place := [1] },
  knows 4 4 "gNB-DU1" 0 "CLI INDICATION" { what := "the information on the SRS resource configuration is needed", ie := ["SRS Resource Indication"] },
  knows 5 5 "gNB-DU1" 0 "CLI INDICATION" { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-DU has them" },
  knows 6 6 "gNB-DU1" 0 "CLI INDICATION" { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-CU has received them" },
  sends 7 7 "gNB-DU1" "gNB-CU1" 0 { name := "CLI INDICATION", ies := [num "Transaction ID" 7, list "CLI Measurement Result List" [[num "Cell ID" 7, num "SSB Index" 1, num "NZP CSI-RS Resource Indication" 1, word "CLI Mitigation Indication" "true"]], word "SRS Resource Indication" "true"] },
  knows 8 8 "gNB-CU1" 0 "CLI INDICATION" { what := "it is the strongest DL SSB beam", ie := ["CLI Measurement Result List", "SSB Index"], place := [1] },
  knows 9 9 "gNB-CU1" 0 "CLI INDICATION" { what := "it is the strongest DL beam of NZP CSI-RS, by the relative index of the CSI-RS resource in the set of resources that was signalled", ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], place := [1] },
  knows 10 10 "gNB-CU1" 0 "CLI INDICATION" { what := "CLI has to be mitigated", ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], place := [1] },
  knows 11 11 "gNB-CU1" 0 "CLI INDICATION" { what := "the information on the SRS resource configuration is needed", ie := ["SRS Resource Indication"] },
  knows 12 12 "gNB-CU1" 0 "CLI INDICATION" { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-DU has them" },
  knows 13 13 "gNB-CU1" 0 "CLI INDICATION" { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-CU has received them" },
  sends 14 14 "gNB-CU1" "gNB-DU1" 0 { name := "CLI INDICATION", ies := [num "Transaction ID" 7, list "CLI Measurement Result List" [[num "Cell ID" 7, num "SSB Index" 1, num "NZP CSI-RS Resource Indication" 1, word "CLI Mitigation Indication" "true"]], word "SRS Resource Indication" "true"] }]
def cliIndicationProcedureSubject : Subject where
  title := "F1AP: CLI Indication"
  members := [⟨cliIndicationSignallingInGeneral.watch⟩, ⟨cliIndicationTells.watch⟩, ⟨cliIndicationTellsFromCu.watch⟩]
  scenario := cliIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem f1RemovalResponseHandlingInGeneralOrF1RemovalResponseHandlingAllowed : Apart f1RemovalResponseHandlingInGeneral f1RemovalResponseHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1RemovalRequestHandlingOrF1RemovalRequestHandlingAllowed : Apart f1RemovalRequestHandling f1RemovalRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1RemovalRequestHandlingOrF1RemovalRequestHandlingUnsuccessfully : Apart f1RemovalRequestHandling f1RemovalRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1RemovalRequestHandlingAllowedOrF1RemovalRequestHandlingUnsuccessfully : Apart f1RemovalRequestHandlingAllowed f1RemovalRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem resourceStatusRequestHandlingOrResourceStatusRequestHandlingUnsuccessfully : Apart resourceStatusRequestHandling resourceStatusRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem resourceStatusRequestHandlingOrResourceStatusRequestHandlingAbnormally : Apart resourceStatusRequestHandling resourceStatusRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem resourceStatusUpdateHandlingOrResourceStatusUpdateHandlingAgain : Apart resourceStatusUpdateHandling resourceStatusUpdateHandlingAgain := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

def resourceStatusRequestHandlingUnsuccessfullyOrResourceStatusRequestHandlingAbnormally : Agree resourceStatusRequestHandlingUnsuccessfully resourceStatusRequestHandlingAbnormally := ⟨{ node := "gNB-DU", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"], found := [{ what := "it can provide everything that is requested", yes := false }, { what := "no bit of the Report Characteristics is 1" }], deed := { what := "sends RESOURCE STATUS FAILURE" } }, by decide +kernel⟩

theorem resourceStatusRequestAllowedOccasionsAbnormallyOrResourceStatusRequestOccasionsAbnormally : Apart resourceStatusRequestAllowedOccasionsAbnormally resourceStatusRequestOccasionsAbnormally := ⟨fun x h k => moments_apart (by decide +kernel) x h k⟩

theorem resourceStatusUpdateOccasionsInGeneralOrResourceStatusUpdateOccasions : Apart resourceStatusUpdateOccasionsInGeneral resourceStatusUpdateOccasions := ⟨fun x h k => moments_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
