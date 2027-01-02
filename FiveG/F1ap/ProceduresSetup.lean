import FiveG.F1ap.Procedures

/-! F1AP, the setup, the reset and the errors of the interface: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.2.1.1 General of Reset -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev resetSignallingInGeneral : Rule (Signalled "Reset") where
  sources := [⟨"38.473", "8.2.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"RESET", []⟩
  broken := ⟨"RESET", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetSignallingInGeneral.watch : Watch resetSignallingInGeneral where read := signalled "Reset" ["RESET", "RESET ACKNOWLEDGE"]

/-- The rows of the rule below. -/
def resetHandlingInGeneralRows : List Duty := [
  { deed := "changes the configuration data that the two nodes had exchanged for the application, such as in the F1 Setup", yes := false }]

/-- What the node that receives it does, and does not do, with a RESET. -/
abbrev resetHandlingInGeneral : Rule (Conduct "RESET") where
  sources := [⟨"38.473", "8.2.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked resetHandlingInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked resetHandlingInGeneralRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], deed := { what := "changes the configuration data that the two nodes had exchanged for the application, such as in the F1 Setup", yes := false } }
  broken := { node := "gNB-DU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], deed := { what := "changes the configuration data that the two nodes had exchanged for the application, such as in the F1 Setup" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetHandlingInGeneral.watch : Watch resetHandlingInGeneral where read := conduct "RESET"

/-! ## 8.2.1.2.1 Reset Procedure Initiated from the gNB-CU of Reset -/

/-- The rows of the rule below. -/
def resetOccasionsRows : List Occasion := [
  { when := .fact "a failure of its own has made it lose all or some of the transaction references" }]

/-- When the gNB-CU sends a RESET, and when it does not. -/
abbrev resetOccasions : Rule (SendingMoment "RESET") where
  sources := [⟨"38.473", "8.2.1.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.node = "gNB-CU" ∧ x.asked resetOccasionsRows ≠ []
  demands x := ∀ yes ∈ x.asked resetOccasionsRows, x.sent = yes
  respected := { node := "gNB-CU", known := [{ what := "a failure of its own has made it lose all or some of the transaction references" }], sent := true }
  broken := { node := "gNB-CU", known := [{ what := "a failure of its own has made it lose all or some of the transaction references" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetOccasions.watch : Watch resetOccasions where read := moments "RESET"

/-- The rows of the rule below. -/
def resetHandlingRows : List Duty := [
  { deed := "releases all the resources allocated on F1 for the UE associations that the message names or covers" },
  { deed := "releases all the radio resources for the UE associations that the message names or covers" },
  { deed := "removes the contexts of the UEs that the message names or covers, with their F1AP IDs" },
  { deed := "sends RESET ACKNOWLEDGE", when := .fact "it has released the F1 resources and the F1AP IDs of all the UE associations concerned" },
  { deed := "sends RESET ACKNOWLEDGE", when := .not (.fact "it has released the F1 resources and the F1AP IDs of all the UE associations concerned"), yes := false },
  { ie := ["Part of F1 interface", "UE-associated logical F1-connection list"], deed := "takes from the gNB-CU UE F1AP ID, the gNB-DU UE F1AP ID or both which UE associations are reset" },
  { deed := "aborts this other procedure", when := .fact "another procedure than a Reset is going on over the same interface for one of these UE associations" }]

/-- What the gNB-DU does, and does not do, with a RESET. -/
abbrev resetHandling : Rule (Conduct "RESET") where
  sources := [⟨"38.473", "8.2.1.2.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.node = "gNB-DU" ∧ x.asked resetHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked resetHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], deed := { what := "releases all the resources allocated on F1 for the UE associations that the message names or covers" } }
  broken := { node := "gNB-DU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], deed := { what := "releases all the resources allocated on F1 for the UE associations that the message names or covers", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetHandling.watch : Watch resetHandling where read := conduct "RESET"

/-- The rows of the rule below. -/
def resetHandlingAllowedRows : List Duty := [
  { deed := "sends RESET ACKNOWLEDGE", when := .both (.fact "it has released the F1 resources and the F1AP IDs of all the UE associations concerned") (.fact "some of the radio resources are still to be released") }]

/-- What the gNB-DU may do with a RESET. -/
abbrev resetHandlingAllowed : Rule (Conduct "RESET") where
  sources := [⟨"38.473", "8.2.1.2.1"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.node = "gNB-DU" ∧ x.asked resetHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], found := [{ what := "it has released the F1 resources and the F1AP IDs of all the UE associations concerned" }, { what := "some of the radio resources are still to be released" }], deed := { what := "sends RESET ACKNOWLEDGE" } }
  broken := { node := "gNB-DU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], found := [{ what := "it has released the F1 resources and the F1AP IDs of all the UE associations concerned" }, { what := "some of the radio resources are still to be released" }], deed := { what := "sends RESET ACKNOWLEDGE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetHandlingAllowed.watch : Watch resetHandlingAllowed where read := conduct "RESET"

/-! ## 8.2.1.2.2 Reset Procedure Initiated from the gNB-DU of Reset -/

/-- The rows of the rule below.
Differs: FiveG.F1ap.resetOccasionsRows, it is about another message or comes from another clause -/
def resetOccasionsFromDuRows : List Occasion := [
  { when := .fact "a failure of its own has made it lose all or some of the transaction references" }]

/-- When the gNB-DU sends a RESET, and when it does not. -/
abbrev resetOccasionsFromDu : Rule (SendingMoment "RESET") where
  sources := [⟨"38.473", "8.2.1.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.node = "gNB-DU" ∧ x.asked resetOccasionsFromDuRows ≠ []
  demands x := ∀ yes ∈ x.asked resetOccasionsFromDuRows, x.sent = yes
  respected := { node := "gNB-DU", known := [{ what := "a failure of its own has made it lose all or some of the transaction references" }], sent := true }
  broken := { node := "gNB-DU", known := [{ what := "a failure of its own has made it lose all or some of the transaction references" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetOccasionsFromDu.watch : Watch resetOccasionsFromDu where read := moments "RESET"

/-- The rows of the rule below. -/
def resetHandlingFromDuRows : List Duty := [
  { deed := "releases all the resources allocated on F1 for the UE associations that the message names or covers" },
  { deed := "removes the F1AP IDs of the UE associations that the message names or covers" },
  { deed := "sends RESET ACKNOWLEDGE", when := .fact "it has released the F1 resources and the F1AP IDs of all the UE associations concerned" },
  { deed := "sends RESET ACKNOWLEDGE", when := .not (.fact "it has released the F1 resources and the F1AP IDs of all the UE associations concerned"), yes := false },
  { ie := ["Part of F1 interface", "UE-associated logical F1-connection list"], deed := "takes from the gNB-CU UE F1AP ID, the gNB-DU UE F1AP ID or both which UE associations are reset" },
  { deed := "aborts this other procedure", when := .fact "another procedure than a Reset is going on over the same interface for one of these UE associations" }]

/-- What the gNB-CU does, and does not do, with a RESET. -/
abbrev resetHandlingFromDu : Rule (Conduct "RESET") where
  sources := [⟨"38.473", "8.2.1.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.node = "gNB-CU" ∧ x.asked resetHandlingFromDuRows ≠ []
  demands x := ∀ yes ∈ x.asked resetHandlingFromDuRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], deed := { what := "releases all the resources allocated on F1 for the UE associations that the message names or covers" } }
  broken := { node := "gNB-CU", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]], deed := { what := "releases all the resources allocated on F1 for the UE associations that the message names or covers", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetHandlingFromDu.watch : Watch resetHandlingFromDu where read := conduct "RESET"

/-! ## 8.2.2.1 General of Error Indication -/

/-- The rows of the rule below. -/
def errorIndicationOccasionsInGeneralRows : List Occasion := [
  { when := .fact "an appropriate failure message can report the error", yes := false },
  { when := .both (.not (.fact "it has detected an error in a message that came")) (.not (.fact "the conditions of clause 10 are fulfilled")), yes := false }]

/-- A node sends no ERROR INDICATION for an error that a failure message can report, nor without an error. When it has to send one is for clause 10. -/
abbrev errorIndicationOccasionsInGeneral : Rule (SendingMoment "ERROR INDICATION") where
  sources := [⟨"38.473", "8.2.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked errorIndicationOccasionsInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked errorIndicationOccasionsInGeneralRows, x.sent = yes
  respected := { node := "gNB-DU", known := [{ what := "it has detected an error in a message that came" }, { what := "an appropriate failure message can report the error" }], sent := false }
  broken := { node := "gNB-DU", known := [{ what := "it has detected an error in a message that came" }, { what := "an appropriate failure message can report the error" }], sent := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationOccasionsInGeneral.watch : Watch errorIndicationOccasionsInGeneral where read := moments "ERROR INDICATION"

/-- The rows of the rule below. -/
def errorIndicationIncludesInGeneralRows : List Inclusion := [
  { ie := ["gNB-CU UE F1AP ID"], when := .not (.fact "the error is in a message with UE associated signalling"), yes := false },
  { ie := ["gNB-DU UE F1AP ID"], when := .not (.fact "the error is in a message with UE associated signalling"), yes := false },
  { ie := ["gNB-CU MBS F1AP ID"], when := .not (.fact "the error is in a message with MBS associated signalling"), yes := false },
  { ie := ["gNB-DU MBS F1AP ID"], when := .not (.fact "the error is in a message with MBS associated signalling"), yes := false }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def errorIndicationAtWork : MessageSent "ERROR INDICATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], facts := [{ what := "the sender has detected an error" }, { what := "the error is in a message with UE associated signalling", ie := ["gNB-CU UE F1AP ID"] }, { what := "the error is in a message with UE associated signalling", ie := ["gNB-DU UE F1AP ID"] }, { what := "the error is in a message with MBS associated signalling", ie := ["gNB-CU MBS F1AP ID"] }, { what := "the error is in a message with MBS associated signalling", ie := ["gNB-DU MBS F1AP ID"] }, { what := "one of the two UE F1AP IDs, or both, are not correct", ie := ["Cause"] }, { what := "one of the two MBS F1AP IDs, or both, are not correct", ie := ["Cause"] }, { what := "its sender is the node that received the faulty message" }, { what := "the cause tells which identifier is wrong, or that the two do not belong together", ie := ["Cause"] }] }

/-- The IEs that the node that sends it writes in a ERROR INDICATION, or leaves out, in each case. -/
abbrev errorIndicationIncludesInGeneral : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.473", "8.2.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.includes errorIndicationIncludesInGeneralRows ≠ []
  demands x := ∀ right ∈ x.includes errorIndicationIncludesInGeneralRows, right = true
  respected := { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the sender has detected an error" }, { what := "the error is in a message with UE associated signalling", yes := false, ie := ["gNB-CU UE F1AP ID"] }] }
  broken := { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "gNB-CU UE F1AP ID" 7, num "Cause" 7], facts := [{ what := "the sender has detected an error" }, { what := "the error is in a message with UE associated signalling", yes := false, ie := ["gNB-CU UE F1AP ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationIncludesInGeneral.watch : Watch errorIndicationIncludesInGeneral where read := sentAfter "ERROR INDICATION"

/-! ## 8.2.2.2 Successful Operation of Error Indication -/

/-- The rows of the rule below. -/
def errorIndicationOccasionsRows : List Occasion := [
  { when := .both (.fact "the conditions of clause 10 are fulfilled") (.not (.fact "an appropriate failure message can report the error")) }]

/-- When the node that sends it sends a ERROR INDICATION, and when it does not. -/
abbrev errorIndicationOccasions : Rule (SendingMoment "ERROR INDICATION") where
  sources := [⟨"38.473", "8.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked errorIndicationOccasionsRows ≠ []
  demands x := ∀ yes ∈ x.asked errorIndicationOccasionsRows, x.sent = yes
  respected := { node := "gNB-DU", known := [{ what := "the conditions of clause 10 are fulfilled" }, { what := "an appropriate failure message can report the error", yes := false }], sent := true }
  broken := { node := "gNB-DU", known := [{ what := "the conditions of clause 10 are fulfilled" }, { what := "an appropriate failure message can report the error", yes := false }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationOccasions.watch : Watch errorIndicationOccasions where read := moments "ERROR INDICATION"

/-- The rows of the rule below. -/
def errorIndicationTellsRows : List Telling := [
  { fact := "its sender is the node that received the faulty message" },
  { ie := ["Cause"], fact := "the cause tells which identifier is wrong, or that the two do not belong together", when := .fact "one of the two UE F1AP IDs, or both, are not correct" },
  { ie := ["Cause"], fact := "the cause tells which identifier is wrong, or that the two do not belong together", when := .fact "one of the two MBS F1AP IDs, or both, are not correct" }]

/-- What the node that sends it says by a ERROR INDICATION, or by an IE in it, is so. -/
abbrev errorIndicationTells : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.473", "8.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.tells errorIndicationTellsRows ≠ []
  demands x := ∀ right ∈ x.tells errorIndicationTellsRows, right = true
  respected := errorIndicationAtWork
  broken := errorIndicationAtWork.denying "its sender is the node that received the faulty message"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationTells.watch : Watch errorIndicationTells where read := sentAfter "ERROR INDICATION"

/-- The rows of the rule below. -/
def errorIndicationIncludesRows : List Inclusion := [
  { ie := ["Cause"], when := .not (.has "Criticality Diagnostics") },
  { ie := ["gNB-CU UE F1AP ID"], when := .fact "the error is in a message with UE associated signalling" },
  { ie := ["gNB-DU UE F1AP ID"], when := .fact "the error is in a message with UE associated signalling" },
  { ie := ["gNB-CU MBS F1AP ID"], when := .fact "the error is in a message with MBS associated signalling" },
  { ie := ["gNB-DU MBS F1AP ID"], when := .fact "the error is in a message with MBS associated signalling" },
  { ie := ["Cause"], when := .fact "one of the two UE F1AP IDs, or both, are not correct" },
  { ie := ["Cause"], when := .fact "one of the two MBS F1AP IDs, or both, are not correct" }]

/-- The IEs that the node that sends it writes in a ERROR INDICATION, or leaves out, in each case. -/
abbrev errorIndicationIncludes : Rule (MessageSent "ERROR INDICATION") where
  sources := [⟨"38.473", "8.2.2.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.includes errorIndicationIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes errorIndicationIncludesRows, right = true
  respected := errorIndicationAtWork
  broken := errorIndicationAtWork.lacking [["Cause"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationIncludes.watch : Watch errorIndicationIncludes where read := sentAfter "ERROR INDICATION"

/-! ## 8.2.3.1 General of F1 Setup -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev f1SetupRequestSignallingInGeneral : Rule (Signalled "F1 Setup") where
  sources := [⟨"38.473", "8.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"F1 SETUP REQUEST", []⟩
  broken := ⟨"F1 SETUP REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestSignallingInGeneral.watch : Watch f1SetupRequestSignallingInGeneral where read := signalled "F1 Setup" ["F1 SETUP REQUEST", "F1 SETUP RESPONSE", "F1 SETUP FAILURE"]

/-- The rows of the rule below. -/
def f1SetupRequestHandlingInGeneralRows : List Duty := [
  { deed := "erases the configuration data of the application that it had, and replaces them by those received" },
  { deed := "initialises again the contexts of the UEs, if it has any, and erases the signalling connections for them, as a Reset would do" }]

/-- What the gNB-CU does, and does not do, with a F1 SETUP REQUEST. -/
abbrev f1SetupRequestHandlingInGeneral : Rule (Conduct "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked f1SetupRequestHandlingInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupRequestHandlingInGeneralRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], deed := { what := "erases the configuration data of the application that it had, and replaces them by those received" } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], deed := { what := "erases the configuration data of the application that it had, and replaces them by those received", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestHandlingInGeneral.watch : Watch f1SetupRequestHandlingInGeneral where read := conduct "F1 SETUP REQUEST"

/-- The rows of the rule below.
Differs: FiveG.F1ap.f1SetupRequestHandlingInGeneralRows, it is about another message or comes from another clause -/
def f1SetupResponseHandlingInGeneralRows : List Duty := [
  { deed := "erases the configuration data of the application that it had, and replaces them by those received" },
  { deed := "initialises again the contexts of the UEs, if it has any, and erases the signalling connections for them, as a Reset would do" }]

/-- What the gNB-DU does, and does not do, with a F1 SETUP RESPONSE. -/
abbrev f1SetupResponseHandlingInGeneral : Rule (Conduct "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "8.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked f1SetupResponseHandlingInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupResponseHandlingInGeneralRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU RRC version" 7], deed := { what := "erases the configuration data of the application that it had, and replaces them by those received" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU RRC version" 7], deed := { what := "erases the configuration data of the application that it had, and replaces them by those received", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseHandlingInGeneral.watch : Watch f1SetupResponseHandlingInGeneral where read := conduct "F1 SETUP RESPONSE"

/-! ## 8.2.3.2 Successful Operation of F1 Setup -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def f1SetupRequestAtWork : MessageSent "F1 SETUP REQUEST" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "gNB-DU ID" 7, list "gNB-DU Served Cells List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7, num "TAI Slice Support List" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Extended Served PLMNs List" [[num "PLMN Identity" 7, num "TAI Slice Support List" 7]], list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], group "gNB-DU RRC version" [word "Latest RRC Version" "000", raw "Latest RRC Version Enhanced" [1, 1, 1]], num "BAP Address" 7, num "RRC Terminating IAB-Donor gNB-ID" 7], facts := [{ what := "the RRC-terminating IAB-donor-CU of the mobile IAB-node is another gNB-CU than the receiver" }, { what := "these are the cells configured in the gNB-DU", ie := ["gNB-DU Served Cells List"] }, { what := "it is about a cell configured in the gNB-DU", ie := ["gNB-DU Served Cells List", "Served Cell Information"], place := [1] }, { what := "it is the RRC container with the system information that the gNB-DU owns", ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], place := [1] }, { what := "this BAP address is assigned to the IAB-node", ie := ["BAP Address"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Served PLMNs", "TAI Slice Support List"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Extended Served PLMNs List", "TAI Slice Support List"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "RANAC"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] }] }

/-- The gNB-DU sends a F1 SETUP REQUEST to the gNB-CU, which starts the procedure. -/
abbrev f1SetupRequestPasses : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := f1SetupRequestAtWork
  broken := { f1SetupRequestAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestPasses.watch : Watch f1SetupRequestPasses where read := sentAfter "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupRequestHandlingRows : List Duty := [
  { deed := "sends F1 SETUP RESPONSE", when := .fact "it can accept the setup" },
  { deed := "sends F1 SETUP RESPONSE", when := .not (.fact "it can accept the setup"), yes := false },
  { deed := "stores the data of the message and uses them", when := .fact "the TNL association is operational" },
  { ie := ["gNB-DU Name"], deed := "uses it as the human readable name of the gNB-DU", when := .has "Extended gNB-DU Name", yes := false },
  { ie := ["gNB-DU Served Cells List"], deed := "takes it into account as TS 38.401 says" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Cell Direction"], deed := "takes the cell as one for both directions", when := .not (.has "Cell Direction"), evenAbsent := true },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "uses it to manage cross link interference, or to coordinate the power of NR-DC, or for both" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "treats its content as valid", when := .not (.fact "the gNB-DU has sent an update of it for the same cell") },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Aggressor gNB Set ID"], deed := "takes it into account", ifSupported := true },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Victim gNB Set ID"], deed := "takes it into account", ifSupported := true },
  { ie := ["Transport Layer Address Info"], deed := "takes it into account to establish IPSec tunnels", ifSupported := true },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "SFN Offset"], deed := "derives from it the SFN0 offset of the cell", ifSupported := true },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Served PLMNs", "TAI NSAG Support List"], deed := "uses it as TS 23.501 says", ifSupported := true },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Extended Served PLMNs List", "TAI NSAG Support List"], deed := "uses it as TS 23.501 says", ifSupported := true },
  { ie := ["Mobile IAB-MT User Location Information"], deed := "takes it into account when it reports to the AMF the location of a UE that the mobile IAB-node serves", ifSupported := true },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "XR Broadcast Information"], deed := "considers for the mobility and the paging of XR UEs that the cell admits no XR UE with 2 receive branches", ifSupported := true },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Provision"], deed := "uses the On-demand SIB1 Config in it to coordinate the transmission of SIB1 on demand, for the energy saving of TS 38.300", ifSupported := true },
  { ie := ["BAP Address"], deed := "considers it to find out which IAB-DU and IAB-MT are in the same place", when := .not (.has "RRC Terminating IAB-Donor gNB-ID"), ifSupported := true },
  { ie := ["BAP Address"], deed := "considers that the gNB-CU of the RRC-terminating IAB-donor with this gNB-ID has assigned the address", when := .has "RRC Terminating IAB-Donor gNB-ID", ifSupported := true },
  { ie := ["BAP Address"], deed := "uses the address and the gNB-ID for the later IAB Transport Migration Management of the mobile IAB-node with that IAB-donor, as in TS 38.423", when := .has "RRC Terminating IAB-Donor gNB-ID", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a F1 SETUP REQUEST. -/
abbrev f1SetupRequestHandling : Rule (Conduct "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked f1SetupRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], found := [{ what := "it can accept the setup" }], deed := { what := "sends F1 SETUP RESPONSE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], found := [{ what := "it can accept the setup" }], deed := { what := "sends F1 SETUP RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestHandling.watch : Watch f1SetupRequestHandling where read := conduct "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupRequestHandlingAllowedRows : List Duty := [
  { ie := ["gNB-DU Name"], deed := "uses it as the human readable name of the gNB-DU", when := .not (.has "Extended gNB-DU Name") },
  { ie := ["Extended gNB-DU Name"], deed := "uses it as the human readable name of the gNB-DU" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "RANAC"], deed := "uses it as TS 38.300 says" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], deed := "uses it as TS 38.300 says" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Supported MBS FSA ID List"], deed := "uses it as TS 38.300 says" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "merges it with those received from other gNB-DUs" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "NR PRACH Configuration"], deed := "stores it" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "NR PRACH Configuration"], deed := "forwards it to other RAN nodes for the optimisation of RACH" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "RedCap Broadcast Information"], deed := "stores it and uses it to choose a target cell for the mobility and the paging of RedCap UEs" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "eRedCap Broadcast Information"], deed := "stores it and uses it to choose a target cell for the mobility and the paging of eRedCap UEs" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Barring Exemption for Emergency Call Information"], deed := "stores it" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Barring Exemption for Emergency Call Information"], deed := "considers that the cell offers emergency bearer services to UEs for which it is otherwise barred, as in TS 38.304" }]

/-- What the gNB-CU may do with a F1 SETUP REQUEST. -/
abbrev f1SetupRequestHandlingAllowed : Rule (Conduct "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked f1SetupRequestHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, word "gNB-DU Name" "node 1", num "gNB-DU RRC version" 7], deed := { what := "uses it as the human readable name of the gNB-DU", ie := ["gNB-DU Name"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, word "gNB-DU Name" "node 1", num "gNB-DU RRC version" 7], deed := { what := "uses it as the human readable name of the gNB-DU", yes := false, ie := ["gNB-DU Name"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestHandlingAllowed.watch : Watch f1SetupRequestHandlingAllowed where read := conduct "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupRequestIncludesRows : List Inclusion := [
  { ie := ["gNB-DU Served Cells List", "gNB-DU System Information"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Served PLMNs", "TAI Slice Support List"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Extended Served PLMNs List", "TAI Slice Support List"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["gNB-DU RRC version", "Latest RRC Version Enhanced"] },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "NR PRACH Configuration", "UL PRACH Configuration", "L139", "L139 Info", "Root Sequence Index"] },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "NR PRACH Configuration", "SUL PRACH Configuration", "L139", "L139 Info", "Root Sequence Index"] }]

/-- The IEs that the gNB-DU writes in a F1 SETUP REQUEST, or leaves out, in each case. -/
abbrev f1SetupRequestIncludes : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes f1SetupRequestIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes f1SetupRequestIncludesRows, right = true
  respected := f1SetupRequestAtWork
  broken := f1SetupRequestAtWork.lacking [["gNB-DU Served Cells List", "gNB-DU System Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestIncludes.watch : Watch f1SetupRequestIncludes where read := sentAfter "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupRequestMayIncludeRows : List Inclusion := [
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "RANAC"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Supported MBS FSA ID List"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" }]

/-- The IEs that the gNB-DU may write in a F1 SETUP REQUEST, each in its case. -/
abbrev f1SetupRequestMayInclude : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.includes f1SetupRequestMayIncludeRows ≠ []
  demands x := true ∈ x.includes f1SetupRequestMayIncludeRows
  respected := f1SetupRequestAtWork
  broken := f1SetupRequestAtWork.lacking [["gNB-DU Served Cells List", "Served Cell Information", "RANAC"], ["gNB-DU Served Cells List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], ["gNB-DU Served Cells List", "Served Cell Information", "Supported MBS FSA ID List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestMayInclude.watch : Watch f1SetupRequestMayInclude where read := sentAfter "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupRequestHandlingAdvisedRows : List Duty := [
  { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Cell Direction"], deed := "takes from it whether the cell is for the uplink only or for the downlink only" }]

/-- What the gNB-CU should do with a F1 SETUP REQUEST. -/
abbrev f1SetupRequestHandlingAdvised : Rule (Conduct "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked f1SetupRequestHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupRequestHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, list "gNB-DU Served Cells List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "Cell Direction" 7]]], num "gNB-DU RRC version" 7], deed := { what := "takes from it whether the cell is for the uplink only or for the downlink only", ie := ["gNB-DU Served Cells List", "Served Cell Information", "Cell Direction"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, list "gNB-DU Served Cells List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "Cell Direction" 7]]], num "gNB-DU RRC version" 7], deed := { what := "takes from it whether the cell is for the uplink only or for the downlink only", yes := false, ie := ["gNB-DU Served Cells List", "Served Cell Information", "Cell Direction"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestHandlingAdvised.watch : Watch f1SetupRequestHandlingAdvised where read := conduct "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupResponseHandlingRows : List Duty := [
  { deed := "stores the data of the message and uses them", when := .fact "the TNL association is operational" },
  { ie := ["gNB-CU Name"], deed := "uses it as the human readable name of the gNB-CU", when := .has "Extended gNB-CU Name", yes := false },
  { ie := ["Cells to be Activated List", "NR CGI"], deed := "activates the cell" },
  { ie := ["Cells to be Activated List", "NR PCI"], deed := "gives this physical cell identity to the cell" },
  { ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU", "IAB STC Info"], deed := "applies it to the cell", ifSupported := true },
  { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "broadcasts only the PLMNs of the Available PLMN List and of the Extended Available PLMN List", when := .fact "these PLMNs are not those that the gNB-DU gave in its request" },
  { ie := ["Cells to be Activated List", "Available SNPN ID List"], deed := "broadcasts only the SNPNs of the list", when := .fact "these SNPNs are not those that the gNB-DU gave in its request" },
  { ie := ["Transport Layer Address Info"], deed := "takes it into account to establish IPSec tunnels", ifSupported := true },
  { ie := ["Uplink BH Non-UP Traffic Mapping"], deed := "uses it to map the uplink traffic that is not user plane traffic", ifSupported := true },
  { ie := ["BAP Address"], deed := "stores it, and uses it as TS 38.340 says", ifSupported := true },
  { ie := ["NCGI to be Updated List"], deed := "changes the NCGI of each cell named by the Old NCGI into the New NCGI", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a F1 SETUP RESPONSE. -/
abbrev f1SetupResponseHandling : Rule (Conduct "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked f1SetupResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU RRC version" 7], found := [{ what := "the TNL association is operational" }], deed := { what := "stores the data of the message and uses them" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU RRC version" 7], found := [{ what := "the TNL association is operational" }], deed := { what := "stores the data of the message and uses them", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseHandling.watch : Watch f1SetupResponseHandling where read := conduct "F1 SETUP RESPONSE"

/-- The rows of the rule below. -/
def f1SetupResponseHandlingAllowedRows : List Duty := [
  { deed := "exchanges other F1AP messages" },
  { ie := ["gNB-CU Name"], deed := "uses it as the human readable name of the gNB-CU", when := .not (.has "Extended gNB-CU Name") },
  { ie := ["Extended gNB-CU Name"], deed := "uses it as the human readable name of the gNB-CU" }]

/-- What the gNB-DU may do with a F1 SETUP RESPONSE. -/
abbrev f1SetupResponseHandlingAllowed : Rule (Conduct "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked f1SetupResponseHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU RRC version" 7], deed := { what := "exchanges other F1AP messages" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU RRC version" 7], deed := { what := "exchanges other F1AP messages", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseHandlingAllowed.watch : Watch f1SetupResponseHandlingAllowed where read := conduct "F1 SETUP RESPONSE"

/-- The rows of the rule below. -/
def f1SetupResponseMayIncludeRows : List Inclusion := [
  { ie := ["Cells to be Activated List"] },
  { ie := ["Cells to be Activated List", "Available PLMN List"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Cells to be Activated List", "Extended Available PLMN List"], when := .both (.fact "the interface is one of the NG-RAN, not of an en-gNB") (.has "Available PLMN List") },
  { ie := ["Cells to be Activated List", "Available SNPN ID List"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def f1SetupResponseAtWork : MessageSent "F1 SETUP RESPONSE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, word "gNB-CU Name" "node 1", list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, num "gNB-CU System Information" 7, num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]], group "gNB-CU RRC version" [word "Latest RRC Version" "000", raw "Latest RRC Version Enhanced" [1, 1, 1]], num "BAP Address" 7], facts := [{ what := "more than 6 available PLMNs are to be signalled" }, { what := "people can read it as the name of the gNB-CU", ie := ["gNB-CU Name"] }, { what := "these are the cells to activate", ie := ["Cells to be Activated List"] }, { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] }, { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }, { what := "the request came from an IAB-donor-DU", ie := ["BAP Address"] }, { what := "supports it", ie := ["BAP Address"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "Available PLMN List"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "Extended Available PLMN List"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "Available SNPN ID List"], place := [1] }, { what := "the gNB-CU asks the gNB-DU to activate this cell", ie := ["Cells to be Activated List", "NR CGI"], place := [1] }] }

/-- The IEs that the gNB-CU may write in a F1 SETUP RESPONSE, each in its case. -/
abbrev f1SetupResponseMayInclude : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.includes f1SetupResponseMayIncludeRows ≠ []
  demands x := true ∈ x.includes f1SetupResponseMayIncludeRows
  respected := f1SetupResponseAtWork
  broken := f1SetupResponseAtWork.lacking [["Cells to be Activated List"], ["Cells to be Activated List", "Available PLMN List"], ["Cells to be Activated List", "Extended Available PLMN List"], ["Cells to be Activated List", "Available SNPN ID List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseMayInclude.watch : Watch f1SetupResponseMayInclude where read := sentAfter "F1 SETUP RESPONSE"

/-- The rows of the rule below. -/
def f1SetupResponseTellsRows : List Telling := [
  { ie := ["Cells to be Activated List", "NR CGI"], fact := "the gNB-CU asks the gNB-DU to activate this cell" }]

/-- What the gNB-CU says by a F1 SETUP RESPONSE, or by an IE in it, is so. -/
abbrev f1SetupResponseTells : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells f1SetupResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells f1SetupResponseTellsRows, right = true
  respected := f1SetupResponseAtWork
  broken := f1SetupResponseAtWork.denying "the gNB-CU asks the gNB-DU to activate this cell"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseTells.watch : Watch f1SetupResponseTells where read := sentAfter "F1 SETUP RESPONSE"

/-- The rows of the rule below. -/
def f1SetupResponseIncludesRows : List Inclusion := [
  { ie := ["Cells to be Activated List", "gNB-CU System Information"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Cells to be Activated List", "Extended Available PLMN List"], when := .not (.has "Available PLMN List"), yes := false },
  { ie := ["gNB-CU RRC version", "Latest RRC Version Enhanced"] },
  { ie := ["BAP Address"], when := .fact "the request came from an IAB-donor-DU", ifSupported := true }]

/-- The IEs that the gNB-CU writes in a F1 SETUP RESPONSE, or leaves out, in each case. -/
abbrev f1SetupResponseIncludes : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "8.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes f1SetupResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes f1SetupResponseIncludesRows, right = true
  respected := f1SetupResponseAtWork
  broken := f1SetupResponseAtWork.lacking [["Cells to be Activated List", "gNB-CU System Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponseIncludes.watch : Watch f1SetupResponseIncludes where read := sentAfter "F1 SETUP RESPONSE"

/-! ## 8.2.3.3 Unsuccessful Operation of F1 Setup -/

/-- The rows of the rule below. -/
def f1SetupRequestHandlingAdvisedUnsuccessfullyRows : List Duty := [
  { deed := "sends F1 SETUP FAILURE", when := .not (.fact "it can accept the setup") }]

/-- What the gNB-CU should do with a F1 SETUP REQUEST. -/
abbrev f1SetupRequestHandlingAdvisedUnsuccessfully : Rule (Conduct "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.3"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked f1SetupRequestHandlingAdvisedUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupRequestHandlingAdvisedUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], found := [{ what := "it can accept the setup", yes := false }], deed := { what := "sends F1 SETUP FAILURE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], found := [{ what := "it can accept the setup", yes := false }], deed := { what := "sends F1 SETUP FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestHandlingAdvisedUnsuccessfully.watch : Watch f1SetupRequestHandlingAdvisedUnsuccessfully where read := conduct "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends F1 SETUP FAILURE", when := .fact "it can accept the setup", yes := false }]

/-- What the gNB-CU does, and does not do, with a F1 SETUP REQUEST. -/
abbrev f1SetupRequestHandlingUnsuccessfully : Rule (Conduct "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "8.2.3.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked f1SetupRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], found := [{ what := "it can accept the setup" }], deed := { what := "sends F1 SETUP FAILURE", yes := false } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU ID" 7, num "gNB-DU RRC version" 7], found := [{ what := "it can accept the setup" }], deed := { what := "sends F1 SETUP FAILURE" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestHandlingUnsuccessfully.watch : Watch f1SetupRequestHandlingUnsuccessfully where read := conduct "F1 SETUP REQUEST"

/-- The rows of the rule below. -/
def f1SetupFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the setup is not accepted" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def f1SetupFailureAtWork : MessageSent "F1 SETUP FAILURE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the F1 Setup has failed" }, { what := "it tells why the setup is not accepted", ie := ["Cause"] }] }

/-- The Cause of a F1 SETUP FAILURE should be an appropriate one. -/
abbrev f1SetupFailureTellsUnsuccessfully : Rule (MessageSent "F1 SETUP FAILURE") where
  sources := [⟨"38.473", "8.2.3.3"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.tells f1SetupFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells f1SetupFailureTellsUnsuccessfullyRows, right = true
  respected := f1SetupFailureAtWork
  broken := f1SetupFailureAtWork.denying "it tells why the setup is not accepted"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupFailureTellsUnsuccessfully.watch : Watch f1SetupFailureTellsUnsuccessfully where read := sentAfter "F1 SETUP FAILURE"

/-- The rows of the rule below. -/
def f1SetupFailureHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends F1 SETUP REQUEST", when := .both (.has "Time to wait") (.not (.fact "the time of the Time To Wait has passed since")), yes := false }]

/-- What the gNB-DU does, and does not do, with a F1 SETUP FAILURE. -/
abbrev f1SetupFailureHandlingUnsuccessfully : Rule (Conduct "F1 SETUP FAILURE") where
  sources := [⟨"38.473", "8.2.3.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked f1SetupFailureHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked f1SetupFailureHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends F1 SETUP REQUEST", yes := false } }
  broken := { node := "gNB-DU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends F1 SETUP REQUEST" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupFailureHandlingUnsuccessfully.watch : Watch f1SetupFailureHandlingUnsuccessfully where read := conduct "F1 SETUP FAILURE"

end FiveG.F1ap
