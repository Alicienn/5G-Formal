import FiveG.F1ap.ProceduresCuUpdate

/-! F1AP, the update of the configuration of the gNB-CU: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def gnbCuConfigurationUpdateProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [] },
  does 2 2 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "changes the contexts of the UEs that exist", yes := false },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [] },
  finds 4 4 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "it has updated the configuration data successfully" },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 7, list "Cells Failed to be Activated List" [[num "NR CGI" 7, num "Cause" 7]], list "gNB-CU TNL Association Setup List" [[num "TNL Association Transport Layer Address" 7]], list "gNB-CU TNL Association Failed to Setup List" [[num "TNL Association Transport Layer Address" 7, num "Cause" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [list "Protected E-UTRA Resources List" [[num "Spectrum Sharing Group ID" 1, list "E-UTRA Cells List" [[word "EUTRA Cell ID" "0000000000000000000000000000", group "Served E-UTRA Cell Information" [group "FDD" [group "FDD Info" [num "UL Offset to Point A" 1, num "DL Offset to Point A" 1]], raw "Protected E-UTRA Resource Indication" [1]]]]]]] },
  does 7 7 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "passes it to the lower layers and uses it to coordinate the resources of the cells", ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "Protected E-UTRA Resource Indication"], place := [1, 1] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [group "CCO Assistance Information" [list "Affected Cells and Beams" [[num "NR CGI" 7]]]] },
  finds 9 9 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "the gNB-DU serves the cell", ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], place := [1] },
  does 10 10 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "determines with it a new configuration of cells, of beams or of both", ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], place := [1] },
  sends 11 11 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [] },
  finds 12 12 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the TNL association is operational" },
  finds 13 13 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "a further update has changed these data", yes := false },
  does 14 14 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "stores the updated data and uses them" },
  knows 15 15 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "more than 6 available PLMNs are to be signalled" },
  knows 16 16 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "these are the cells to activate or to modify", ie := ["Cells to be Activated List"] },
  knows 17 17 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
  knows 18 18 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
  knows 19 19 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "the IAB-donor-CU sends this IAB-related configuration", ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], place := [1] },
  knows 20 20 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
  knows 21 21 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "it has all the SIBs that are to be broadcast, and not only those that change", ie := ["Cells to be Activated List", "gNB-CU System Information", "SIB type to Be Updated List"], place := [1] },
  sends 22 22 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, group "gNB-CU System Information" [list "SIB type to Be Updated List" [[num "SIB type" 2, raw "SIB message" [1], num "Value Tag" 1]]], num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "IAB Info IAB-donor-CU" 7, num "Available SNPN ID List" 7]], list "Neighbour Cell Information List" [[num "NR CGI" 7, group "SBFD Frequency Configuration" [group "SBFD-Subband-Allocation-r19" []], group "SSB Resource Configuration" [group "MeasTiming" []]]]] }]
def gnbCuConfigurationUpdateProcedureSubject : Subject where
  title := "F1AP: gNB-CU Configuration Update"
  members := [⟨gnbCuConfigurationUpdateSignallingInGeneral.watch⟩, ⟨gnbCuConfigurationUpdateHandlingInGeneral.watch⟩, ⟨gnbCuConfigurationUpdatePasses.watch⟩, ⟨gnbCuConfigurationUpdateHandling.watch⟩, ⟨gnbCuConfigurationUpdateIncludes.watch⟩, ⟨gnbCuConfigurationUpdateTells.watch⟩, ⟨gnbCuConfigurationUpdateHandlingAdvised.watch⟩, ⟨gnbCuConfigurationUpdateHandlingAllowed.watch⟩, ⟨gnbCuConfigurationUpdateAcknowledgeHandling.watch⟩]
  scenario := gnbCuConfigurationUpdateProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def gnbCuConfigurationUpdateProcedure2Course : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] },
  does 2 2 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", ie := ["Dedicated SI Delivery Needed UE List"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [] },
  finds 4 4 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "it can accept the update", yes := false },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-CU CONFIGURATION UPDATE FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-CU CONFIGURATION UPDATE FAILURE", ies := [num "Cause" 7, num "Time to wait" 7] },
  finds 7 7 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE FAILURE" { what := "the time of the Time To Wait has passed since", yes := false },
  does 8 8 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE FAILURE" { what := "sends GNB-CU CONFIGURATION UPDATE", yes := false },
  finds 9 9 "gNB-CU1" 0 "GNB-CU CONFIGURATION UPDATE FAILURE" { what := "the time of the Time To Wait has passed since" },
  sends 10 10 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [group "Predicted CCO Assistance Information" [word "Predicted CCO Issue" "cancel", num "Predicted Affected Cells and Beams" 7]] },
  finds 11 11 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "it had received one before for the same list of cells and beams", yes := false, ie := ["Predicted CCO Assistance Information"] },
  does 12 12 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE" { what := "ignores the Predicted CCO Assistance Information of the message", ie := ["Predicted CCO Assistance Information"] },
  sends 13 13 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-CU CONFIGURATION UPDATE", ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "gNB-CU System Information" 7]], list "gNB-CU TNL Association To Add List" [[num "TNL Association Transport Layer Information" 7, word "TNL Association Usage" "ue"]]] },
  knows 14 14 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the update of the information of the F1-C interface instance is acknowledged" },
  knows 15 15 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "these are the cells whose activation failed", ie := ["Cells Failed to be Activated List"] },
  knows 16 16 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Setup List", "TNL Association Transport Layer Address"], place := [1] },
  knows 17 17 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Failed to Setup List", "TNL Association Transport Layer Address"], place := [1] },
  knows 18 18 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "at least one SSB beam that the gNB-CU asked for is activated", yes := false, ie := ["Cells with SSBs Activated List"] },
  knows 19 19 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 20 20 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it has established one of these TNL associations", ie := ["gNB-CU TNL Association Setup List"] },
  knows 21 21 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it has failed to establish one of these TNL associations", ie := ["gNB-CU TNL Association Failed to Setup List"] },
  knows 22 22 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the UEs of the list are those that cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 23 23 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it has established the TNL association with this address", ie := ["gNB-CU TNL Association Setup List"] },
  knows 24 24 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it has failed to establish the TNL association with this address", ie := ["gNB-CU TNL Association Failed to Setup List"] },
  sends 25 25 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 7, list "Cells Failed to be Activated List" [[num "NR CGI" 7, num "Cause" 7]], list "gNB-CU TNL Association Setup List" [[num "TNL Association Transport Layer Address" 7]], list "gNB-CU TNL Association Failed to Setup List" [[num "TNL Association Transport Layer Address" 7, num "Cause" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] },
  knows 26 26 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE FAILURE" { what := "the gNB-CU Configuration Update has failed" },
  knows 27 27 "gNB-DU1" 0 "GNB-CU CONFIGURATION UPDATE FAILURE" { what := "it tells why the update is not accepted", ie := ["Cause"] },
  sends 28 28 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-CU CONFIGURATION UPDATE FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def gnbCuConfigurationUpdateProcedure2Subject : Subject where
  title := "F1AP: gNB-CU Configuration Update, part 2"
  members := [⟨gnbCuConfigurationUpdateAcknowledgeIncludes.watch⟩, ⟨gnbCuConfigurationUpdateAcknowledgeTells.watch⟩, ⟨gnbCuConfigurationUpdateAcknowledgeHandlingAdvised.watch⟩, ⟨gnbCuConfigurationUpdateHandlingUnsuccessfully.watch⟩, ⟨gnbCuConfigurationUpdateFailureTellsUnsuccessfully.watch⟩, ⟨gnbCuConfigurationUpdateFailureHandlingUnsuccessfully.watch⟩, ⟨gnbCuConfigurationUpdateHandlingAbnormally.watch⟩]
  scenario := gnbCuConfigurationUpdateProcedure2Course
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem gnbCuConfigurationUpdateHandlingInGeneralOrGnbCuConfigurationUpdateHandling : Apart gnbCuConfigurationUpdateHandlingInGeneral gnbCuConfigurationUpdateHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingInGeneralOrGnbCuConfigurationUpdateHandlingAdvised : Apart gnbCuConfigurationUpdateHandlingInGeneral gnbCuConfigurationUpdateHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingInGeneralOrGnbCuConfigurationUpdateHandlingAllowed : Apart gnbCuConfigurationUpdateHandlingInGeneral gnbCuConfigurationUpdateHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingInGeneralOrGnbCuConfigurationUpdateHandlingUnsuccessfully : Apart gnbCuConfigurationUpdateHandlingInGeneral gnbCuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingInGeneralOrGnbCuConfigurationUpdateHandlingAbnormally : Apart gnbCuConfigurationUpdateHandlingInGeneral gnbCuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingOrGnbCuConfigurationUpdateHandlingAdvised : Apart gnbCuConfigurationUpdateHandling gnbCuConfigurationUpdateHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingOrGnbCuConfigurationUpdateHandlingAllowed : Apart gnbCuConfigurationUpdateHandling gnbCuConfigurationUpdateHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingOrGnbCuConfigurationUpdateHandlingUnsuccessfully : Apart gnbCuConfigurationUpdateHandling gnbCuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingOrGnbCuConfigurationUpdateHandlingAbnormally : Apart gnbCuConfigurationUpdateHandling gnbCuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingAdvisedOrGnbCuConfigurationUpdateHandlingAllowed : Apart gnbCuConfigurationUpdateHandlingAdvised gnbCuConfigurationUpdateHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingAdvisedOrGnbCuConfigurationUpdateHandlingUnsuccessfully : Apart gnbCuConfigurationUpdateHandlingAdvised gnbCuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingAdvisedOrGnbCuConfigurationUpdateHandlingAbnormally : Apart gnbCuConfigurationUpdateHandlingAdvised gnbCuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingAllowedOrGnbCuConfigurationUpdateHandlingUnsuccessfully : Apart gnbCuConfigurationUpdateHandlingAllowed gnbCuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingAllowedOrGnbCuConfigurationUpdateHandlingAbnormally : Apart gnbCuConfigurationUpdateHandlingAllowed gnbCuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateAcknowledgeHandlingOrGnbCuConfigurationUpdateAcknowledgeHandlingAdvised : Apart gnbCuConfigurationUpdateAcknowledgeHandling gnbCuConfigurationUpdateAcknowledgeHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbCuConfigurationUpdateHandlingUnsuccessfullyOrGnbCuConfigurationUpdateHandlingAbnormally : Apart gnbCuConfigurationUpdateHandlingUnsuccessfully gnbCuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
