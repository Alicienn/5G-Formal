import FiveG.F1ap.Procedures

/-! F1AP, what the two nodes tell each other about a UE: activity, quality, cells and beams: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.3.6.1 General of UE Inactivity Notification -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev ueInactivityNotificationSignallingInGeneral : Rule (Signalled "UE Inactivity Notification") where
  sources := [⟨"38.473", "8.3.6.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"UE INACTIVITY NOTIFICATION", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"UE INACTIVITY NOTIFICATION", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationSignallingInGeneral.watch : Watch ueInactivityNotificationSignallingInGeneral where read := signalled "UE Inactivity Notification" ["UE INACTIVITY NOTIFICATION"]

/-- The rows of the rule below. -/
def ueInactivityNotificationTellsInGeneralRows : List Telling := [
  { fact := "it tells of an event in the activity of the UE, or asks to end an SDT session" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueInactivityNotificationAtWork : MessageSent "UE INACTIVITY NOTIFICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Activity List" [[num "DRB ID" 7, word "DRB Activity" "Active"]], word "SDT Termination Request" "radio link problem"], facts := [{ what := "for this reason, the end of the SDT under way is asked for", ie := ["SDT Termination Request"] }, { what := "it tells of an event in the activity of the UE, or asks to end an SDT session" }] }

/-- What the gNB-DU says by a UE INACTIVITY NOTIFICATION, or by an IE in it, is so. -/
abbrev ueInactivityNotificationTellsInGeneral : Rule (MessageSent "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "8.3.6.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells ueInactivityNotificationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells ueInactivityNotificationTellsInGeneralRows, right = true
  respected := ueInactivityNotificationAtWork
  broken := ueInactivityNotificationAtWork.denying "it tells of an event in the activity of the UE, or asks to end an SDT session"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationTellsInGeneral.watch : Watch ueInactivityNotificationTellsInGeneral where read := sentAfter "UE INACTIVITY NOTIFICATION"

/-! ## 8.3.6.2 Successful Operation of UE Inactivity Notification -/

/-- The gNB-DU sends a UE INACTIVITY NOTIFICATION to the gNB-CU, which starts the procedure. -/
abbrev ueInactivityNotificationPasses : Rule (MessageSent "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "8.3.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueInactivityNotificationAtWork
  broken := { ueInactivityNotificationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationPasses.watch : Watch ueInactivityNotificationPasses where read := sentAfter "UE INACTIVITY NOTIFICATION"

/-- The rows of the rule below. -/
def ueInactivityNotificationIncludesRows : List Inclusion := [
  { ie := ["DRB Activity List", "DRB Activity"], when := .has "DRB ID" }]

/-- The IEs that the gNB-DU writes in a UE INACTIVITY NOTIFICATION, or leaves out, in each case. -/
abbrev ueInactivityNotificationIncludes : Rule (MessageSent "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "8.3.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes ueInactivityNotificationIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes ueInactivityNotificationIncludesRows, right = true
  respected := ueInactivityNotificationAtWork
  broken := ueInactivityNotificationAtWork.lacking [["DRB Activity List", "DRB Activity"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationIncludes.watch : Watch ueInactivityNotificationIncludes where read := sentAfter "UE INACTIVITY NOTIFICATION"

/-- The rows of the rule below. -/
def ueInactivityNotificationHandlingRows : List Duty := [
  { ie := ["SDT Termination Request"], deed := "considers that the gNB-DU asks to end the SDT transaction of the UE, and acts as TS 38.300 says", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a UE INACTIVITY NOTIFICATION. -/
abbrev ueInactivityNotificationHandling : Rule (Conduct "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "8.3.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueInactivityNotificationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueInactivityNotificationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Activity List" [[num "DRB ID" 7, word "DRB Activity" "Active"]], word "SDT Termination Request" "radio link problem"], found := [{ what := "supports it", ie := ["SDT Termination Request"] }], deed := { what := "considers that the gNB-DU asks to end the SDT transaction of the UE, and acts as TS 38.300 says", ie := ["SDT Termination Request"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Activity List" [[num "DRB ID" 7, word "DRB Activity" "Active"]], word "SDT Termination Request" "radio link problem"], found := [{ what := "supports it", ie := ["SDT Termination Request"] }], deed := { what := "considers that the gNB-DU asks to end the SDT transaction of the UE, and acts as TS 38.300 says", yes := false, ie := ["SDT Termination Request"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationHandling.watch : Watch ueInactivityNotificationHandling where read := conduct "UE INACTIVITY NOTIFICATION"

/-! ## 8.3.7.1 General of Notify -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev notifySignallingInGeneral : Rule (Signalled "Notify") where
  sources := [⟨"38.473", "8.3.7.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"NOTIFY", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"NOTIFY", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifySignallingInGeneral.watch : Watch notifySignallingInGeneral where read := signalled "Notify" ["NOTIFY"]

/-! ## 8.3.7.2 Successful Operation of Notify -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def notifyAtWork : MessageSent "NOTIFY" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Notify List" [[num "DRB ID" 7, word "Notification Cause" "Fulfilled", num "Current QoS Parameters Set Index" 0, num "TSC Traffic Characteristics Feedback" 7]]], facts := [{ what := "the QoS of established DRBs with notification control is no longer fulfilled, or is fulfilled again" }, { what := "this alternative set of QoS parameters is the one fulfilled now", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] }, { what := "the NG-RAN cannot fulfil even the lowest alternative set of parameters", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] }, { what := "it is a GBR DRB with notification control whose QoS is no longer fulfilled, or is fulfilled again", ie := ["DRB Notify List", "DRB ID"], place := [1] }, { what := "it has all the GBR DRBs with notification control whose QoS has come to be fulfilled or not fulfilled", ie := ["DRB Notify List"] }, { what := "it is an alternative set of QoS parameters that the gNB-DU can fulfil now", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] }] }

/-- The gNB-DU sends a NOTIFY to the gNB-CU, which starts the procedure. -/
abbrev notifyPasses : Rule (MessageSent "NOTIFY") where
  sources := [⟨"38.473", "8.3.7.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := notifyAtWork
  broken := { notifyAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifyPasses.watch : Watch notifyPasses where read := sentAfter "NOTIFY"

/-- The rows of the rule below. -/
def notifyTellsRows : List Telling := [
  { ie := ["DRB Notify List", "DRB ID"], fact := "it is a GBR DRB with notification control whose QoS is no longer fulfilled, or is fulfilled again" },
  { ie := ["DRB Notify List"], fact := "it has all the GBR DRBs with notification control whose QoS has come to be fulfilled or not fulfilled" },
  { ie := ["DRB Notify List", "Current QoS Parameters Set Index"], fact := "it is an alternative set of QoS parameters that the gNB-DU can fulfil now" }]

/-- What the gNB-DU says by a NOTIFY, or by an IE in it, is so. -/
abbrev notifyTells : Rule (MessageSent "NOTIFY") where
  sources := [⟨"38.473", "8.3.7.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells notifyTellsRows ≠ []
  demands x := ∀ right ∈ x.tells notifyTellsRows, right = true
  respected := notifyAtWork
  broken := notifyAtWork.denying "it is a GBR DRB with notification control whose QoS is no longer fulfilled, or is fulfilled again"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifyTells.watch : Watch notifyTells where read := sentAfter "NOTIFY"

/-- The rows of the rule below. -/
def notifyMayIncludeRows : List Inclusion := [
  { ie := ["DRB Notify List", "Current QoS Parameters Set Index"] },
  { ie := ["DRB Notify List", "TSC Traffic Characteristics Feedback"] }]

/-- The IEs that the gNB-DU may write in a NOTIFY, each in its case. -/
abbrev notifyMayInclude : Rule (MessageSent "NOTIFY") where
  sources := [⟨"38.473", "8.3.7.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.includes notifyMayIncludeRows ≠ []
  demands x := true ∈ x.includes notifyMayIncludeRows
  respected := notifyAtWork
  broken := notifyAtWork.lacking [["DRB Notify List", "Current QoS Parameters Set Index"], ["DRB Notify List", "TSC Traffic Characteristics Feedback"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifyMayInclude.watch : Watch notifyMayInclude where read := sentAfter "NOTIFY"

/-- The rows of the rule below. -/
def notifyHandlingAllowedRows : List Duty := [
  { ie := ["DRB Notify List", "DRB ID"], deed := "finds out which PDU sessions and QoS flows are concerned" },
  { ie := ["DRB Notify List", "DRB ID"], deed := "tells the 5GC that the QoS of these PDU sessions or QoS flows is no longer fulfilled, or is fulfilled again" }]

/-- What the gNB-CU may do with a NOTIFY. -/
abbrev notifyHandlingAllowed : Rule (Conduct "NOTIFY") where
  sources := [⟨"38.473", "8.3.7.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked notifyHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Notify List" [[num "DRB ID" 7, word "Notification Cause" "Fulfilled"]]], deed := { what := "finds out which PDU sessions and QoS flows are concerned", ie := ["DRB Notify List", "DRB ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Notify List" [[num "DRB ID" 7, word "Notification Cause" "Fulfilled"]]], deed := { what := "finds out which PDU sessions and QoS flows are concerned", yes := false, ie := ["DRB Notify List", "DRB ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifyHandlingAllowed.watch : Watch notifyHandlingAllowed where read := conduct "NOTIFY"

/-! ## 8.3.8.1 General of Access Success -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev accessSuccessSignallingInGeneral : Rule (Signalled "Access Success") where
  sources := [⟨"38.473", "8.3.8.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"ACCESS SUCCESS", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"ACCESS SUCCESS", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessSignallingInGeneral.watch : Watch accessSuccessSignallingInGeneral where read := signalled "Access Success" ["ACCESS SUCCESS"]

/-! ## 8.3.8.2 Successful Operation of Access Success -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def accessSuccessAtWork : MessageSent "ACCESS SUCCESS" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7], facts := [{ what := "the UE has successfully accessed this cell" }] }

/-- The gNB-DU sends a ACCESS SUCCESS to the gNB-CU, which starts the procedure. -/
abbrev accessSuccessPasses : Rule (MessageSent "ACCESS SUCCESS") where
  sources := [⟨"38.473", "8.3.8.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := accessSuccessAtWork
  broken := { accessSuccessAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessPasses.watch : Watch accessSuccessPasses where read := sentAfter "ACCESS SUCCESS"

/-- The rows of the rule below. -/
def accessSuccessHandlingRows : List Duty := [
  { ie := ["NR CGI"], deed := "considers that the UE has accessed this cell of the gNB-DU", when := .fact "the context that the message names exists" },
  { ie := ["NR CGI"], deed := "considers as cancelled all the other preparations of a conditional handover or of a conditional addition or change of PSCell that this gNB-DU had accepted for the UE over the same UE-associated signalling connection", when := .both (.fact "the context that the message names exists") (.not (.fact "the mobility is a subsequent one")) },
  { ie := ["NR CGI"], deed := "keeps the other preparations that this gNB-DU had accepted for the UE over the same UE-associated signalling connection", when := .both (.fact "the context that the message names exists") (.fact "the mobility is a subsequent one") }]

/-- What the gNB-CU does, and does not do, with a ACCESS SUCCESS. -/
abbrev accessSuccessHandling : Rule (Conduct "ACCESS SUCCESS") where
  sources := [⟨"38.473", "8.3.8.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked accessSuccessHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked accessSuccessHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7], found := [{ what := "the context that the message names exists", ie := ["NR CGI"] }], deed := { what := "considers that the UE has accessed this cell of the gNB-DU", ie := ["NR CGI"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7], found := [{ what := "the context that the message names exists", ie := ["NR CGI"] }], deed := { what := "considers that the UE has accessed this cell of the gNB-DU", yes := false, ie := ["NR CGI"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessHandling.watch : Watch accessSuccessHandling where read := conduct "ACCESS SUCCESS"

/-- The rows of the rule below. -/
def accessSuccessHandlingAllowedRows : List Duty := [
  { deed := "starts the UE Context Release procedure towards them", when := .fact "the UE has other signalling connections, or other candidate gNB-DUs" }]

/-- What the gNB-CU may do with a ACCESS SUCCESS. -/
abbrev accessSuccessHandlingAllowed : Rule (Conduct "ACCESS SUCCESS") where
  sources := [⟨"38.473", "8.3.8.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked accessSuccessHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7], found := [{ what := "the UE has other signalling connections, or other candidate gNB-DUs" }], deed := { what := "starts the UE Context Release procedure towards them" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7], found := [{ what := "the UE has other signalling connections, or other candidate gNB-DUs" }], deed := { what := "starts the UE Context Release procedure towards them", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessHandlingAllowed.watch : Watch accessSuccessHandlingAllowed where read := conduct "ACCESS SUCCESS"

/-! ## 8.3.8.3 Abnormal Conditions of Access Success -/

/-- The rows of the rule below. -/
def accessSuccessHandlingAbnormallyRows : List Duty := [
  { deed := "ignores the message", when := .not (.fact "the context that the message names exists") }]

/-- What the gNB-CU does, and does not do, with a ACCESS SUCCESS. -/
abbrev accessSuccessHandlingAbnormally : Rule (Conduct "ACCESS SUCCESS") where
  sources := [⟨"38.473", "8.3.8.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked accessSuccessHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked accessSuccessHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7], found := [{ what := "the context that the message names exists", yes := false }], deed := { what := "ignores the message" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7], found := [{ what := "the context that the message names exists", yes := false }], deed := { what := "ignores the message", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessHandlingAbnormally.watch : Watch accessSuccessHandlingAbnormally where read := conduct "ACCESS SUCCESS"

/-! ## 8.3.9.1 General of DU-CU Cell Switch Notification -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev duCuCellSwitchNotificationSignallingInGeneral : Rule (Signalled "DU-CU Cell Switch Notification") where
  sources := [⟨"38.473", "8.3.9.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"DU-CU CELL SWITCH NOTIFICATION", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"DU-CU CELL SWITCH NOTIFICATION", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCellSwitchNotificationSignallingInGeneral.watch : Watch duCuCellSwitchNotificationSignallingInGeneral where read := signalled "DU-CU Cell Switch Notification" ["DU-CU CELL SWITCH NOTIFICATION"]

/-! ## 8.3.9.2 Successful Operation of DU-CU Cell Switch Notification -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def duCuCellSwitchNotificationAtWork : MessageSent "DU-CU CELL SWITCH NOTIFICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "TCI-StateId" []], group "UL TCI State ID" [group "TCI-UL-StateId" []]], list "TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]], facts := [{ what := "the cell switch command to the UE is initiated" }, { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] }] }

/-- The gNB-DU sends a DU-CU CELL SWITCH NOTIFICATION to the gNB-CU, which starts the procedure. -/
abbrev duCuCellSwitchNotificationPasses : Rule (MessageSent "DU-CU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "8.3.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuCellSwitchNotificationAtWork
  broken := { duCuCellSwitchNotificationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCellSwitchNotificationPasses.watch : Watch duCuCellSwitchNotificationPasses where read := sentAfter "DU-CU CELL SWITCH NOTIFICATION"

/-- The rows of the rule below. -/
def duCuCellSwitchNotificationHandlingRows : List Duty := [
  { ie := ["Cell ID"], deed := "considers that the UE was sent a command to switch to this cell", ifSupported := true },
  { ie := ["LTM Cell Switch Information"], deed := "forwards it to the target gNB-DU in a CU-DU CELL SWITCH NOTIFICATION", ifSupported := true },
  { ie := ["TA Information List"], deed := "forwards it to the target gNB-DU in a CU-DU CELL SWITCH NOTIFICATION", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a DU-CU CELL SWITCH NOTIFICATION. -/
abbrev duCuCellSwitchNotificationHandling : Rule (Conduct "DU-CU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "8.3.9.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked duCuCellSwitchNotificationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked duCuCellSwitchNotificationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7], found := [{ what := "supports it", ie := ["Cell ID"] }], deed := { what := "considers that the UE was sent a command to switch to this cell", ie := ["Cell ID"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7], found := [{ what := "supports it", ie := ["Cell ID"] }], deed := { what := "considers that the UE was sent a command to switch to this cell", yes := false, ie := ["Cell ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCellSwitchNotificationHandling.watch : Watch duCuCellSwitchNotificationHandling where read := conduct "DU-CU CELL SWITCH NOTIFICATION"

/-! ## 8.3.10.1 General of CU-DU Cell Switch Notification -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev cuDuCellSwitchNotificationSignallingInGeneral : Rule (Signalled "CU-DU Cell Switch Notification") where
  sources := [⟨"38.473", "8.3.10.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"CU-DU CELL SWITCH NOTIFICATION", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"CU-DU CELL SWITCH NOTIFICATION", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationSignallingInGeneral.watch : Watch cuDuCellSwitchNotificationSignallingInGeneral where read := signalled "CU-DU Cell Switch Notification" ["CU-DU CELL SWITCH NOTIFICATION"]

/-! ## 8.3.10.2 Successful Operation of CU-DU Cell Switch Notification -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cuDuCellSwitchNotificationAtWork : MessageSent "CU-DU CELL SWITCH NOTIFICATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "TCI-StateId" []], group "UL TCI State ID" [group "TCI-UL-StateId" []]], list "TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]], facts := [{ what := "the cell switch command to the UE is initiated" }, { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] }] }

/-- The gNB-CU sends a CU-DU CELL SWITCH NOTIFICATION to the gNB-DU, which starts the procedure. -/
abbrev cuDuCellSwitchNotificationPasses : Rule (MessageSent "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "8.3.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuCellSwitchNotificationAtWork
  broken := { cuDuCellSwitchNotificationAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationPasses.watch : Watch cuDuCellSwitchNotificationPasses where read := sentAfter "CU-DU CELL SWITCH NOTIFICATION"

/-- The rows of the rule below. -/
def cuDuCellSwitchNotificationHandlingRows : List Duty := [
  { ie := ["Cell ID"], deed := "considers that the UE was sent a command to switch to this cell", ifSupported := true },
  { ie := ["LTM Cell Switch Information"], deed := "uses it as TS 38.401 says", ifSupported := true },
  { ie := ["TA Information List"], deed := "uses it as TS 38.401 says", ifSupported := true },
  { ie := ["TA Information List", "Tag ID Pointer"], deed := "considers it to find the TAG to which the TA value belongs", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a CU-DU CELL SWITCH NOTIFICATION. -/
abbrev cuDuCellSwitchNotificationHandling : Rule (Conduct "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "8.3.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked cuDuCellSwitchNotificationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked cuDuCellSwitchNotificationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7], found := [{ what := "supports it", ie := ["Cell ID"] }], deed := { what := "considers that the UE was sent a command to switch to this cell", ie := ["Cell ID"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7], found := [{ what := "supports it", ie := ["Cell ID"] }], deed := { what := "considers that the UE was sent a command to switch to this cell", yes := false, ie := ["Cell ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationHandling.watch : Watch cuDuCellSwitchNotificationHandling where read := conduct "CU-DU CELL SWITCH NOTIFICATION"

/-- The rows of the rule below. -/
def cuDuCellSwitchNotificationHandlingAllowedRows : List Duty := [
  { ie := ["Last Visited LTM Cells", "Mobility Issue"], deed := "takes it into account to solve the mobility problem that the gNB-CU has detected" }]

/-- What the gNB-DU may do with a CU-DU CELL SWITCH NOTIFICATION. -/
abbrev cuDuCellSwitchNotificationHandlingAllowed : Rule (Conduct "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "8.3.10.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked cuDuCellSwitchNotificationHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "Last Visited LTM Cells" [list "Last Visited LTM Cell List" [[num "Cell ID" 7, num "Time UE Stayed in Cell" 1]], word "Mobility Issue" "ping-pong"]], deed := { what := "takes it into account to solve the mobility problem that the gNB-CU has detected", ie := ["Last Visited LTM Cells", "Mobility Issue"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "Last Visited LTM Cells" [list "Last Visited LTM Cell List" [[num "Cell ID" 7, num "Time UE Stayed in Cell" 1]], word "Mobility Issue" "ping-pong"]], deed := { what := "takes it into account to solve the mobility problem that the gNB-CU has detected", yes := false, ie := ["Last Visited LTM Cells", "Mobility Issue"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationHandlingAllowed.watch : Watch cuDuCellSwitchNotificationHandlingAllowed where read := conduct "CU-DU CELL SWITCH NOTIFICATION"

/-! ## 8.3.11.1 General of CU-DU Mobility Initiation -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev cuDuMobilityInitiationRequestSignallingInGeneral : Rule (Signalled "CU-DU Mobility Initiation") where
  sources := [⟨"38.473", "8.3.11.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"CU-DU MOBILITY INITIATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"CU-DU MOBILITY INITIATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestSignallingInGeneral.watch : Watch cuDuMobilityInitiationRequestSignallingInGeneral where read := signalled "CU-DU Mobility Initiation" ["CU-DU MOBILITY INITIATION REQUEST"]

/-- The rows of the rule below. -/
def cuDuMobilityInitiationRequestTellsInGeneralRows : List Telling := [
  { ie := ["Mobility Trigger"], fact := "it triggers the early synchronisation for the UE", when := .fact "the mobility is a conditional LTM" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cuDuMobilityInitiationRequestAtWork : MessageSent "CU-DU MOBILITY INITIATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "11100000", group "Cell Switch Information" [num "Candidate Cell with Beam Information" 7], group "Early UL Sync Information" [num "Candidate Cell with Beam Information List" 7], group "Early DL Sync Information" [num "Candidate Cell with Beam Information List" 7]]], facts := [{ what := "the procedure is triggered for an early UL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] }, { what := "the procedure is triggered for an early DL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] }, { what := "the procedure is triggered for a cell switch", ie := ["Mobility Trigger", "Triggering Indication"] }, { what := "the mobility is a conditional LTM", ie := ["Mobility Trigger"] }, { what := "it triggers the early synchronisation for the UE", ie := ["Mobility Trigger"] }] }

/-- What the gNB-CU says by a CU-DU MOBILITY INITIATION REQUEST, or by an IE in it, is so. -/
abbrev cuDuMobilityInitiationRequestTellsInGeneral : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "8.3.11.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells cuDuMobilityInitiationRequestTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells cuDuMobilityInitiationRequestTellsInGeneralRows, right = true
  respected := cuDuMobilityInitiationRequestAtWork
  broken := cuDuMobilityInitiationRequestAtWork.denying "it triggers the early synchronisation for the UE"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestTellsInGeneral.watch : Watch cuDuMobilityInitiationRequestTellsInGeneral where read := sentAfter "CU-DU MOBILITY INITIATION REQUEST"

/-! ## 8.3.11.2 Successful Operation of CU-DU Mobility Initiation -/

/-- The gNB-CU sends a CU-DU MOBILITY INITIATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev cuDuMobilityInitiationRequestPasses : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "8.3.11.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuMobilityInitiationRequestAtWork
  broken := { cuDuMobilityInitiationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestPasses.watch : Watch cuDuMobilityInitiationRequestPasses where read := sentAfter "CU-DU MOBILITY INITIATION REQUEST"

/-- The rows of the rule below. -/
def cuDuMobilityInitiationRequestHandlingRows : List Duty := [
  { ie := ["Mobility Trigger"], deed := "triggers the LTM procedures that it indicates", when := .not (.fact "all the bits of the Triggering Indication are 0") },
  { ie := ["Assistance Information"], deed := "takes it into account to trigger LTM procedures" }]

/-- What the gNB-DU does, and does not do, with a CU-DU MOBILITY INITIATION REQUEST. -/
abbrev cuDuMobilityInitiationRequestHandling : Rule (Conduct "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "8.3.11.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked cuDuMobilityInitiationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked cuDuMobilityInitiationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "00000000"]], found := [{ what := "all the bits of the Triggering Indication are 0", yes := false, ie := ["Mobility Trigger"] }], deed := { what := "triggers the LTM procedures that it indicates", ie := ["Mobility Trigger"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "00000000"]], found := [{ what := "all the bits of the Triggering Indication are 0", yes := false, ie := ["Mobility Trigger"] }], deed := { what := "triggers the LTM procedures that it indicates", yes := false, ie := ["Mobility Trigger"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestHandling.watch : Watch cuDuMobilityInitiationRequestHandling where read := conduct "CU-DU MOBILITY INITIATION REQUEST"

/-! ## 8.3.11.4 Abnormal Conditions of CU-DU Mobility Initiation -/

/-- The rows of the rule below. -/
def cuDuMobilityInitiationRequestHandlingAbnormallyRows : List Duty := [
  { ie := ["Mobility Trigger", "Triggering Indication"], deed := "sends an ERROR INDICATION with an appropriate cause", when := .fact "all the bits of the Triggering Indication are 0" }]

/-- What the gNB-DU does, and does not do, with a CU-DU MOBILITY INITIATION REQUEST. -/
abbrev cuDuMobilityInitiationRequestHandlingAbnormally : Rule (Conduct "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "8.3.11.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked cuDuMobilityInitiationRequestHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked cuDuMobilityInitiationRequestHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "00000000"]], found := [{ what := "all the bits of the Triggering Indication are 0", ie := ["Mobility Trigger", "Triggering Indication"] }], deed := { what := "sends an ERROR INDICATION with an appropriate cause", ie := ["Mobility Trigger", "Triggering Indication"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "00000000"]], found := [{ what := "all the bits of the Triggering Indication are 0", ie := ["Mobility Trigger", "Triggering Indication"] }], deed := { what := "sends an ERROR INDICATION with an appropriate cause", yes := false, ie := ["Mobility Trigger", "Triggering Indication"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestHandlingAbnormally.watch : Watch cuDuMobilityInitiationRequestHandlingAbnormally where read := conduct "CU-DU MOBILITY INITIATION REQUEST"

/-! ## 8.3.12.1 General of DU-CU CSI-RS Coordination -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev duCuCsiRsCoordinationRequestSignallingInGeneral : Rule (Signalled "DU-CU CSI-RS Coordination") where
  sources := [⟨"38.473", "8.3.12.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"DU-CU CSI-RS COORDINATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"DU-CU CSI-RS COORDINATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestSignallingInGeneral.watch : Watch duCuCsiRsCoordinationRequestSignallingInGeneral where read := signalled "DU-CU CSI-RS Coordination" ["DU-CU CSI-RS COORDINATION REQUEST"]

/-! ## 8.3.12.2 Successful Operation of DU-CU CSI-RS Coordination -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def duCuCsiRsCoordinationRequestAtWork : MessageSent "DU-CU CSI-RS COORDINATION REQUEST" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Resource Coordination List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]]]], facts := [{ what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] }] }

/-- The gNB-DU sends a DU-CU CSI-RS COORDINATION REQUEST to the gNB-CU, which starts the procedure. -/
abbrev duCuCsiRsCoordinationRequestPasses : Rule (MessageSent "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.3.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuCsiRsCoordinationRequestAtWork
  broken := { duCuCsiRsCoordinationRequestAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestPasses.watch : Watch duCuCsiRsCoordinationRequestPasses where read := sentAfter "DU-CU CSI-RS COORDINATION REQUEST"

/-- The rows of the rule below. -/
def duCuCsiRsCoordinationRequestHandlingRows : List Duty := [
  { ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], deed := "uses it to activate the Semi-Persistent CSI-RS", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a DU-CU CSI-RS COORDINATION REQUEST. -/
abbrev duCuCsiRsCoordinationRequestHandling : Rule (Conduct "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.3.12.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked duCuCsiRsCoordinationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked duCuCsiRsCoordinationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Resource Coordination List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[raw "Joint or DL TCI State ID" [1]]]]]], found := [{ what := "supports it", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"] }], deed := { what := "uses it to activate the Semi-Persistent CSI-RS", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Resource Coordination List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[raw "Joint or DL TCI State ID" [1]]]]]], found := [{ what := "supports it", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"] }], deed := { what := "uses it to activate the Semi-Persistent CSI-RS", yes := false, ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestHandling.watch : Watch duCuCsiRsCoordinationRequestHandling where read := conduct "DU-CU CSI-RS COORDINATION REQUEST"

/-! ## 8.3.13.1 General of CU-DU CSI-RS Coordination -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev cuDuCsiRsCoordinationRequestSignallingInGeneral : Rule (Signalled "CU-DU CSI-RS Coordination") where
  sources := [⟨"38.473", "8.3.13.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"CU-DU CSI-RS COORDINATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"CU-DU CSI-RS COORDINATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestSignallingInGeneral.watch : Watch cuDuCsiRsCoordinationRequestSignallingInGeneral where read := signalled "CU-DU CSI-RS Coordination" ["CU-DU CSI-RS COORDINATION REQUEST"]

/-! ## 8.3.13.2 Successful Operation of CU-DU CSI-RS Coordination -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cuDuCsiRsCoordinationRequestAtWork : MessageSent "CU-DU CSI-RS COORDINATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Request List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]]]], facts := [{ what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] }] }

/-- The gNB-CU sends a CU-DU CSI-RS COORDINATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev cuDuCsiRsCoordinationRequestPasses : Rule (MessageSent "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.3.13.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuCsiRsCoordinationRequestAtWork
  broken := { cuDuCsiRsCoordinationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestPasses.watch : Watch cuDuCsiRsCoordinationRequestPasses where read := sentAfter "CU-DU CSI-RS COORDINATION REQUEST"

/-- The rows of the rule below. -/
def cuDuCsiRsCoordinationRequestHandlingRows : List Duty := [
  { ie := ["CSI-RS Coordination Request List", "TCI State Information List"], deed := "uses it to activate the Semi-Persistent CSI-RS", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a CU-DU CSI-RS COORDINATION REQUEST. -/
abbrev cuDuCsiRsCoordinationRequestHandling : Rule (Conduct "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.3.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked cuDuCsiRsCoordinationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked cuDuCsiRsCoordinationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Request List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[raw "Joint or DL TCI State ID" [1]]]]]], found := [{ what := "supports it", ie := ["CSI-RS Coordination Request List", "TCI State Information List"] }], deed := { what := "uses it to activate the Semi-Persistent CSI-RS", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Request List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[raw "Joint or DL TCI State ID" [1]]]]]], found := [{ what := "supports it", ie := ["CSI-RS Coordination Request List", "TCI State Information List"] }], deed := { what := "uses it to activate the Semi-Persistent CSI-RS", yes := false, ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestHandling.watch : Watch cuDuCsiRsCoordinationRequestHandling where read := conduct "CU-DU CSI-RS COORDINATION REQUEST"

end FiveG.F1ap
