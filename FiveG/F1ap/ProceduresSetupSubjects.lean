import FiveG.F1ap.ProceduresSetup

/-! F1AP, the setup, the reset and the errors of the interface: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def resetProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]] },
  does 2 2 "gNB-DU1" 0 "RESET" { what := "changes the configuration data that the two nodes had exchanged for the application, such as in the F1 Setup", yes := false },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]] },
  does 4 4 "gNB-DU1" 0 "RESET" { what := "releases all the resources allocated on F1 for the UE associations that the message names or covers" },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]] },
  finds 6 6 "gNB-DU1" 0 "RESET" { what := "it has released the F1 resources and the F1AP IDs of all the UE associations concerned" },
  finds 7 7 "gNB-DU1" 0 "RESET" { what := "some of the radio resources are still to be released" },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "RESET ACKNOWLEDGE", ies := [num "Transaction ID" 7] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "RESET", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]] },
  does 10 10 "gNB-CU1" 0 "RESET" { what := "releases all the resources allocated on F1 for the UE associations that the message names or covers" },
  knows 11 11 "gNB-CU1" 0 "RESET" { what := "a failure of its own has made it lose all or some of the transaction references" },
  sends 12 12 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [num "Transaction ID" 7, num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]] },
  knows 13 13 "gNB-DU1" 0 "RESET" { what := "a failure of its own has made it lose all or some of the transaction references" },
  sends 14 14 "gNB-DU1" "gNB-CU1" 0 { name := "RESET", ies := [num "Transaction ID" 7, num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]] }]
def resetProcedureSubject : Subject where
  title := "F1AP: Reset"
  members := [⟨resetSignallingInGeneral.watch⟩, ⟨resetHandlingInGeneral.watch⟩, ⟨resetOccasions.watch⟩, ⟨resetHandling.watch⟩, ⟨resetHandlingAllowed.watch⟩, ⟨resetOccasionsFromDu.watch⟩, ⟨resetHandlingFromDu.watch⟩]
  scenario := resetProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def errorIndicationProcedureCourse : List Event := [
  knows 1 1 "gNB-CU1" 0 "ERROR INDICATION" { what := "it has detected an error in a message that came" },
  knows 2 2 "gNB-CU1" 0 "ERROR INDICATION" { what := "an appropriate failure message can report the error", yes := false },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "ERROR INDICATION", ies := [num "Transaction ID" 7, num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] },
  knows 4 4 "gNB-CU1" 0 "ERROR INDICATION" { what := "the conditions of clause 10 are fulfilled" },
  knows 5 5 "gNB-CU1" 0 "ERROR INDICATION" { what := "an appropriate failure message can report the error", yes := false },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "ERROR INDICATION", ies := [num "Transaction ID" 7, num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] },
  knows 7 7 "gNB-CU1" 0 "ERROR INDICATION" { what := "the sender has detected an error" },
  knows 8 8 "gNB-CU1" 0 "ERROR INDICATION" { what := "the error is in a message with UE associated signalling", yes := false, ie := ["gNB-CU UE F1AP ID"] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "ERROR INDICATION", ies := [num "Transaction ID" 7, num "Cause" 7] },
  knows 10 10 "gNB-CU1" 0 "ERROR INDICATION" { what := "the sender has detected an error" },
  knows 11 11 "gNB-CU1" 0 "ERROR INDICATION" { what := "the error is in a message with UE associated signalling", ie := ["gNB-CU UE F1AP ID"] },
  knows 12 12 "gNB-CU1" 0 "ERROR INDICATION" { what := "the error is in a message with UE associated signalling", ie := ["gNB-DU UE F1AP ID"] },
  knows 13 13 "gNB-CU1" 0 "ERROR INDICATION" { what := "the error is in a message with MBS associated signalling", ie := ["gNB-CU MBS F1AP ID"] },
  knows 14 14 "gNB-CU1" 0 "ERROR INDICATION" { what := "the error is in a message with MBS associated signalling", ie := ["gNB-DU MBS F1AP ID"] },
  knows 15 15 "gNB-CU1" 0 "ERROR INDICATION" { what := "one of the two UE F1AP IDs, or both, are not correct", ie := ["Cause"] },
  knows 16 16 "gNB-CU1" 0 "ERROR INDICATION" { what := "one of the two MBS F1AP IDs, or both, are not correct", ie := ["Cause"] },
  knows 17 17 "gNB-CU1" 0 "ERROR INDICATION" { what := "its sender is the node that received the faulty message" },
  knows 18 18 "gNB-CU1" 0 "ERROR INDICATION" { what := "the cause tells which identifier is wrong, or that the two do not belong together", ie := ["Cause"] },
  sends 19 19 "gNB-CU1" "gNB-DU1" 0 { name := "ERROR INDICATION", ies := [num "Transaction ID" 7, num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] }]
def errorIndicationProcedureSubject : Subject where
  title := "F1AP: Error Indication"
  members := [⟨errorIndicationOccasionsInGeneral.watch⟩, ⟨errorIndicationIncludesInGeneral.watch⟩, ⟨errorIndicationOccasions.watch⟩, ⟨errorIndicationTells.watch⟩, ⟨errorIndicationIncludes.watch⟩]
  scenario := errorIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def f1SetupProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7] },
  does 2 2 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "erases the configuration data of the application that it had, and replaces them by those received" },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP RESPONSE", ies := [num "gNB-CU RRC version" 7] },
  does 4 4 "gNB-DU1" 0 "F1 SETUP RESPONSE" { what := "erases the configuration data of the application that it had, and replaces them by those received" },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7] },
  finds 6 6 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "it can accept the setup" },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP RESPONSE", ies := [num "Transaction ID" 7, word "gNB-CU Name" "node 1", list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, num "gNB-CU System Information" 7, num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]], group "gNB-CU RRC version" [word "Latest RRC Version" "000", raw "Latest RRC Version Enhanced" [1, 1, 1]], num "BAP Address" 7] },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "gNB-DU ID" 7, word "gNB-DU Name" "node 1", num "gNB-DU RRC version" 7] },
  does 9 9 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "uses it as the human readable name of the gNB-DU", ie := ["gNB-DU Name"] },
  sends 10 10 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "gNB-DU ID" 7, list "gNB-DU Served Cells List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "Cell Direction" 7]]], num "gNB-DU RRC version" 7] },
  does 11 11 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "takes from it whether the cell is for the uplink only or for the downlink only", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Cell Direction"], place := [1] },
  knows 12 12 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the RRC-terminating IAB-donor-CU of the mobile IAB-node is another gNB-CU than the receiver" },
  knows 13 13 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "these are the cells configured in the gNB-DU", ie := ["gNB-DU Served Cells List"] },
  knows 14 14 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "it is about a cell configured in the gNB-DU", ie := ["gNB-DU Served Cells List", "Served Cell Information"], place := [1] },
  knows 15 15 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "it is the RRC container with the system information that the gNB-DU owns", ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], place := [1] },
  knows 16 16 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "this BAP address is assigned to the IAB-node", ie := ["BAP Address"] },
  knows 17 17 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], place := [1] },
  knows 18 18 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Served PLMNs", "TAI Slice Support List"], place := [1, 1] },
  knows 19 19 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Extended Served PLMNs List", "TAI Slice Support List"], place := [1, 1] },
  knows 20 20 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "RANAC"], place := [1] },
  knows 21 21 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] },
  knows 22 22 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] },
  sends 23 23 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "Transaction ID" 7, num "gNB-DU ID" 7, list "gNB-DU Served Cells List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7, num "TAI Slice Support List" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Extended Served PLMNs List" [[num "PLMN Identity" 7, num "TAI Slice Support List" 7]], list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], group "gNB-DU RRC version" [word "Latest RRC Version" "000", raw "Latest RRC Version Enhanced" [1, 1, 1]], num "BAP Address" 7, num "RRC Terminating IAB-Donor gNB-ID" 7] }]
def f1SetupProcedureSubject : Subject where
  title := "F1AP: F1 Setup"
  members := [⟨f1SetupRequestSignallingInGeneral.watch⟩, ⟨f1SetupRequestHandlingInGeneral.watch⟩, ⟨f1SetupResponseHandlingInGeneral.watch⟩, ⟨f1SetupRequestPasses.watch⟩, ⟨f1SetupRequestHandling.watch⟩, ⟨f1SetupRequestHandlingAllowed.watch⟩, ⟨f1SetupRequestIncludes.watch⟩, ⟨f1SetupRequestMayInclude.watch⟩, ⟨f1SetupRequestHandlingAdvised.watch⟩]
  scenario := f1SetupProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def f1SetupProcedure2Course : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP RESPONSE", ies := [num "gNB-CU RRC version" 7] },
  finds 2 2 "gNB-DU1" 0 "F1 SETUP RESPONSE" { what := "the TNL association is operational" },
  does 3 3 "gNB-DU1" 0 "F1 SETUP RESPONSE" { what := "stores the data of the message and uses them" },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP RESPONSE", ies := [num "gNB-CU RRC version" 7] },
  does 5 5 "gNB-DU1" 0 "F1 SETUP RESPONSE" { what := "exchanges other F1AP messages" },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7] },
  finds 7 7 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "it can accept the setup", yes := false },
  sends 8 8 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7] },
  finds 10 10 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "it can accept the setup" },
  does 11 11 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "sends F1 SETUP FAILURE", yes := false },
  finds 12 12 "gNB-CU1" 0 "F1 SETUP REQUEST" { what := "it can accept the setup", yes := false },
  sends 13 13 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP FAILURE", ies := [num "Cause" 7, num "Time to wait" 7] },
  finds 14 14 "gNB-DU1" 0 "F1 SETUP FAILURE" { what := "the time of the Time To Wait has passed since", yes := false },
  does 15 15 "gNB-DU1" 0 "F1 SETUP FAILURE" { what := "sends F1 SETUP REQUEST", yes := false },
  finds 16 16 "gNB-DU1" 0 "F1 SETUP FAILURE" { what := "the time of the Time To Wait has passed since" },
  knows 17 17 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "more than 6 available PLMNs are to be signalled" },
  knows 18 18 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "people can read it as the name of the gNB-CU", ie := ["gNB-CU Name"] },
  knows 19 19 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "these are the cells to activate", ie := ["Cells to be Activated List"] },
  knows 20 20 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] },
  knows 21 21 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
  knows 22 22 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] },
  knows 23 23 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "the request came from an IAB-donor-DU", ie := ["BAP Address"] },
  knows 24 24 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "supports it", ie := ["BAP Address"] },
  knows 25 25 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] },
  knows 26 26 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "Extended Available PLMN List"], place := [1] },
  knows 27 27 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "Available SNPN ID List"], place := [1] },
  knows 28 28 "gNB-CU1" 0 "F1 SETUP RESPONSE" { what := "the gNB-CU asks the gNB-DU to activate this cell", ie := ["Cells to be Activated List", "NR CGI"], place := [1] },
  sends 29 29 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP RESPONSE", ies := [num "Transaction ID" 7, word "gNB-CU Name" "node 1", list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, num "gNB-CU System Information" 7, num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]], group "gNB-CU RRC version" [word "Latest RRC Version" "000", raw "Latest RRC Version Enhanced" [1, 1, 1]], num "BAP Address" 7] },
  knows 30 30 "gNB-CU1" 0 "F1 SETUP FAILURE" { what := "the F1 Setup has failed" },
  knows 31 31 "gNB-CU1" 0 "F1 SETUP FAILURE" { what := "it tells why the setup is not accepted", ie := ["Cause"] },
  sends 32 32 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def f1SetupProcedure2Subject : Subject where
  title := "F1AP: F1 Setup, part 2"
  members := [⟨f1SetupResponseHandling.watch⟩, ⟨f1SetupResponseHandlingAllowed.watch⟩, ⟨f1SetupResponseMayInclude.watch⟩, ⟨f1SetupResponseTells.watch⟩, ⟨f1SetupResponseIncludes.watch⟩, ⟨f1SetupRequestHandlingAdvisedUnsuccessfully.watch⟩, ⟨f1SetupRequestHandlingUnsuccessfully.watch⟩, ⟨f1SetupFailureTellsUnsuccessfully.watch⟩, ⟨f1SetupFailureHandlingUnsuccessfully.watch⟩]
  scenario := f1SetupProcedure2Course
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem resetHandlingInGeneralOrResetHandling : Apart resetHandlingInGeneral resetHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k.2⟩

theorem resetHandlingInGeneralOrResetHandlingAllowed : Apart resetHandlingInGeneral resetHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k.2⟩

theorem resetHandlingInGeneralOrResetHandlingFromDu : Apart resetHandlingInGeneral resetHandlingFromDu := ⟨fun x h k => asked_apart (by decide +kernel) x h k.2⟩

def resetHandlingOrResetHandlingAllowed : Agree resetHandling resetHandlingAllowed := ⟨{ node := "gNB-DU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], found := [{ what := "it has released the F1 resources and the F1AP IDs of all the UE associations concerned" }, { what := "some of the radio resources are still to be released" }], deed := { what := "sends RESET ACKNOWLEDGE" } }, by decide +kernel⟩

def errorIndicationOccasionsInGeneralOrErrorIndicationOccasions : Agree errorIndicationOccasionsInGeneral errorIndicationOccasions := ⟨{ node := "gNB-DU", known := [{ what := "it has detected an error in a message that came" }, { what := "an appropriate failure message can report the error", yes := false }, { what := "the conditions of clause 10 are fulfilled" }], sent := true }, by decide +kernel⟩

theorem f1SetupRequestHandlingInGeneralOrF1SetupRequestHandling : Apart f1SetupRequestHandlingInGeneral f1SetupRequestHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingInGeneralOrF1SetupRequestHandlingAllowed : Apart f1SetupRequestHandlingInGeneral f1SetupRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingInGeneralOrF1SetupRequestHandlingAdvised : Apart f1SetupRequestHandlingInGeneral f1SetupRequestHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingInGeneralOrF1SetupRequestHandlingAdvisedUnsuccessfully : Apart f1SetupRequestHandlingInGeneral f1SetupRequestHandlingAdvisedUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingInGeneralOrF1SetupRequestHandlingUnsuccessfully : Apart f1SetupRequestHandlingInGeneral f1SetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupResponseHandlingInGeneralOrF1SetupResponseHandling : Apart f1SetupResponseHandlingInGeneral f1SetupResponseHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupResponseHandlingInGeneralOrF1SetupResponseHandlingAllowed : Apart f1SetupResponseHandlingInGeneral f1SetupResponseHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingOrF1SetupRequestHandlingAllowed : Apart f1SetupRequestHandling f1SetupRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingOrF1SetupRequestHandlingAdvised : Apart f1SetupRequestHandling f1SetupRequestHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingOrF1SetupRequestHandlingAdvisedUnsuccessfully : Apart f1SetupRequestHandling f1SetupRequestHandlingAdvisedUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingOrF1SetupRequestHandlingUnsuccessfully : Apart f1SetupRequestHandling f1SetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingAllowedOrF1SetupRequestHandlingAdvised : Apart f1SetupRequestHandlingAllowed f1SetupRequestHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingAllowedOrF1SetupRequestHandlingAdvisedUnsuccessfully : Apart f1SetupRequestHandlingAllowed f1SetupRequestHandlingAdvisedUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingAllowedOrF1SetupRequestHandlingUnsuccessfully : Apart f1SetupRequestHandlingAllowed f1SetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingAdvisedOrF1SetupRequestHandlingAdvisedUnsuccessfully : Apart f1SetupRequestHandlingAdvised f1SetupRequestHandlingAdvisedUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingAdvisedOrF1SetupRequestHandlingUnsuccessfully : Apart f1SetupRequestHandlingAdvised f1SetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupResponseHandlingOrF1SetupResponseHandlingAllowed : Apart f1SetupResponseHandling f1SetupResponseHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem f1SetupRequestHandlingAdvisedUnsuccessfullyOrF1SetupRequestHandlingUnsuccessfully : Apart f1SetupRequestHandlingAdvisedUnsuccessfully f1SetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
