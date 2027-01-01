import FiveG.F1ap.ProceduresDuUpdate

/-! F1AP, the update of the configuration of the gNB-DU: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def gnbDuConfigurationUpdateProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [] },
  does 2 2 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "changes the contexts of the UEs that exist", yes := false },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [] },
  finds 4 4 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has updated the configuration data successfully" },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, group "gNB-CU System Information" [list "SIB type to Be Updated List" [[num "SIB type" 2, raw "SIB message" [1], num "Value Tag" 1]]], num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]]] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] },
  does 7 7 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", ie := ["Dedicated SI Delivery Needed UE List"] },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "TDD" [group "TDD Info" [num "NR FreqInfo" 7, num "Transmission Bandwidth" 7, num "Intended TDD DL-UL Configuration" 7]], raw "Measurement Timing Configuration" [1]]]]] },
  does 9 9 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "merges it with those received from other gNB-DUs", ie := ["Served Cells To Add List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], place := [1] },
  knows 10 10 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] },
  knows 11 11 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] },
  knows 12 12 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] },
  knows 13 13 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every active cell", ie := ["Cells Status List"] },
  knows 14 14 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the update follows a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 15 15 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 16 16 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "gNB-DU System Information"], place := [1] },
  knows 17 17 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the update follows a SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 18 18 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], place := [1] },
  knows 19 19 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] },
  knows 20 20 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], place := [1] },
  knows 21 21 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] },
  knows 22 22 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] },
  knows 23 23 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] },
  knows 24 24 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has just taken into operational use the data that the message updates" },
  sends 25 25 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 7, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], list "Served Cells To Modify List" [[num "Old NR CGI" 7, group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]]]], list "Served Cells To Delete List" [[num "Old NR CGI" 7]], list "Cells Status List" [[num "NR CGI" 7, num "Service Status" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] }]
def gnbDuConfigurationUpdateProcedureSubject : Subject where
  title := "F1AP: gNB-DU Configuration Update"
  members := [⟨gnbDuConfigurationUpdateSignallingInGeneral.watch⟩, ⟨gnbDuConfigurationUpdateHandlingInGeneral.watch⟩, ⟨gnbDuConfigurationUpdatePasses.watch⟩, ⟨gnbDuConfigurationUpdateTells.watch⟩, ⟨gnbDuConfigurationUpdateHandling.watch⟩, ⟨gnbDuConfigurationUpdateIncludes.watch⟩, ⟨gnbDuConfigurationUpdateHandlingAdvised.watch⟩, ⟨gnbDuConfigurationUpdateMayInclude.watch⟩, ⟨gnbDuConfigurationUpdateHandlingAllowed.watch⟩]
  scenario := gnbDuConfigurationUpdateProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def gnbDuConfigurationUpdateProcedure2Course : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [] },
  finds 2 2 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the TNL association is operational" },
  finds 3 3 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "a further update has changed these data", yes := false },
  does 4 4 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "stores the updated data and uses them" },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Cells for SON List" 7] },
  does 6 6 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "stores it, or updates what it had stored", ie := ["Cells for SON List"] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [] },
  finds 8 8 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it can accept the update", yes := false },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU CONFIGURATION UPDATE FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU CONFIGURATION UPDATE FAILURE", ies := [num "Cause" 7, num "Time to wait" 7] },
  finds 11 11 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE FAILURE" { what := "the time of the Time To Wait has passed since", yes := false },
  does 12 12 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE FAILURE" { what := "sends GNB-DU CONFIGURATION UPDATE", yes := false },
  finds 13 13 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE FAILURE" { what := "the time of the Time To Wait has passed since" },
  sends 14 14 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Future Coverage Modification Notification" 7] },
  finds 15 15 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "some of its causes, but not all, are \"cancel\"", ie := ["Future Coverage Modification Notification"] },
  does 16 16 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "takes it into account for the optimisation of coverage and capacity", yes := false, ie := ["Future Coverage Modification Notification"] },
  knows 17 17 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "more than 6 available PLMNs are to be signalled" },
  knows 18 18 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the update of the information of the F1-C interface instance is acknowledged" },
  knows 19 19 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "these are the cells to activate", ie := ["Cells to be Activated List"] },
  knows 20 20 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
  knows 21 21 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
  knows 22 22 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
  knows 23 23 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it has all the SIBs that are to be broadcast, and not only those that change", ie := ["Cells to be Activated List", "gNB-CU System Information", "SIB type to Be Updated List"], place := [1] },
  sends 24 24 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, group "gNB-CU System Information" [list "SIB type to Be Updated List" [[num "SIB type" 2, raw "SIB message" [1], num "Value Tag" 1]]], num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]]] },
  knows 25 25 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE FAILURE" { what := "the gNB-DU Configuration Update has failed" },
  knows 26 26 "gNB-CU1" 0 "GNB-DU CONFIGURATION UPDATE FAILURE" { what := "it tells why the update is not accepted", ie := ["Cause"] },
  sends 27 27 "gNB-CU1" "gNB-DU1" 0 { name := "GNB-DU CONFIGURATION UPDATE FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def gnbDuConfigurationUpdateProcedure2Subject : Subject where
  title := "F1AP: gNB-DU Configuration Update, part 2"
  members := [⟨gnbDuConfigurationUpdateAcknowledgeHandling.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeIncludes.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeTells.watch⟩, ⟨gnbDuConfigurationUpdateAcknowledgeHandlingAllowed.watch⟩, ⟨gnbDuConfigurationUpdateHandlingUnsuccessfully.watch⟩, ⟨gnbDuConfigurationUpdateFailureTellsUnsuccessfully.watch⟩, ⟨gnbDuConfigurationUpdateFailureHandlingUnsuccessfully.watch⟩, ⟨gnbDuConfigurationUpdateHandlingAbnormally.watch⟩]
  scenario := gnbDuConfigurationUpdateProcedure2Course
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem gnbDuConfigurationUpdateHandlingInGeneralOrGnbDuConfigurationUpdateHandling : Apart gnbDuConfigurationUpdateHandlingInGeneral gnbDuConfigurationUpdateHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingInGeneralOrGnbDuConfigurationUpdateHandlingAdvised : Apart gnbDuConfigurationUpdateHandlingInGeneral gnbDuConfigurationUpdateHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingInGeneralOrGnbDuConfigurationUpdateHandlingAllowed : Apart gnbDuConfigurationUpdateHandlingInGeneral gnbDuConfigurationUpdateHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingInGeneralOrGnbDuConfigurationUpdateHandlingUnsuccessfully : Apart gnbDuConfigurationUpdateHandlingInGeneral gnbDuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingInGeneralOrGnbDuConfigurationUpdateHandlingAbnormally : Apart gnbDuConfigurationUpdateHandlingInGeneral gnbDuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingOrGnbDuConfigurationUpdateHandlingAdvised : Apart gnbDuConfigurationUpdateHandling gnbDuConfigurationUpdateHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingOrGnbDuConfigurationUpdateHandlingAllowed : Apart gnbDuConfigurationUpdateHandling gnbDuConfigurationUpdateHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingOrGnbDuConfigurationUpdateHandlingUnsuccessfully : Apart gnbDuConfigurationUpdateHandling gnbDuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingOrGnbDuConfigurationUpdateHandlingAbnormally : Apart gnbDuConfigurationUpdateHandling gnbDuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingAdvisedOrGnbDuConfigurationUpdateHandlingAllowed : Apart gnbDuConfigurationUpdateHandlingAdvised gnbDuConfigurationUpdateHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingAdvisedOrGnbDuConfigurationUpdateHandlingUnsuccessfully : Apart gnbDuConfigurationUpdateHandlingAdvised gnbDuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingAdvisedOrGnbDuConfigurationUpdateHandlingAbnormally : Apart gnbDuConfigurationUpdateHandlingAdvised gnbDuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingAllowedOrGnbDuConfigurationUpdateHandlingUnsuccessfully : Apart gnbDuConfigurationUpdateHandlingAllowed gnbDuConfigurationUpdateHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingAllowedOrGnbDuConfigurationUpdateHandlingAbnormally : Apart gnbDuConfigurationUpdateHandlingAllowed gnbDuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateAcknowledgeHandlingOrGnbDuConfigurationUpdateAcknowledgeHandlingAllowed : Apart gnbDuConfigurationUpdateAcknowledgeHandling gnbDuConfigurationUpdateAcknowledgeHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem gnbDuConfigurationUpdateHandlingUnsuccessfullyOrGnbDuConfigurationUpdateHandlingAbnormally : Apart gnbDuConfigurationUpdateHandlingUnsuccessfully gnbDuConfigurationUpdateHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
