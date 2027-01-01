import FiveG.F1ap.Procedures

/-! F1AP, the warnings, the system information and the paging: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.5.1.1 General of Write-Replace Warning -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev writeReplaceWarningRequestSignallingInGeneral : Rule (Signalled "Write-Replace Warning") where
  sources := [⟨"38.473", "8.5.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"WRITE-REPLACE WARNING REQUEST", []⟩
  broken := ⟨"WRITE-REPLACE WARNING REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestSignallingInGeneral.watch : Watch writeReplaceWarningRequestSignallingInGeneral where read := signalled "Write-Replace Warning" ["WRITE-REPLACE WARNING REQUEST", "WRITE-REPLACE WARNING RESPONSE"]

/-! ## 8.5.1.2 Successful Operation of Write-Replace Warning -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def writeReplaceWarningRequestAtWork : MessageSent "WRITE-REPLACE WARNING REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "PWS System Information" 7, num "Repetition Period" 7, num "Number of Broadcasts Requested" 7], facts := [{ what := "it has the system information for public warning of TS 38.331", ie := ["PWS System Information"] }] }

/-- The gNB-CU sends a WRITE-REPLACE WARNING REQUEST to the gNB-DU, which starts the procedure. -/
abbrev writeReplaceWarningRequestPasses : Rule (MessageSent "WRITE-REPLACE WARNING REQUEST") where
  sources := [⟨"38.473", "8.5.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := writeReplaceWarningRequestAtWork
  broken := { writeReplaceWarningRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestPasses.watch : Watch writeReplaceWarningRequestPasses where read := sentAfter "WRITE-REPLACE WARNING REQUEST"

/-- The rows of the rule below. -/
def writeReplaceWarningRequestHandlingRows : List Duty := [
  { deed := "gives priority in its resources to the processing of the warning message" },
  { deed := "sends WRITE-REPLACE WARNING RESPONSE" },
  { ie := ["PWS System Information", "Notification Information"], deed := "uses it to avoid that a duplicate starts a new broadcast or replaces one that goes on" },
  { ie := ["PWS System Information", "Notification Information"], deed := "broadcasts the warning message at the same time as those that are being broadcast", when := .both (.fact "the SIB type is 8") (.fact "it is not that of a warning message that is being broadcast") },
  { ie := ["PWS System Information", "Notification Information"], deed := "replaces by the new warning message the one of the same SIB type that is being broadcast", when := .both (.not (.fact "the SIB type is 8")) (.fact "it is not that of a warning message that is being broadcast") },
  { ie := ["Number of Broadcasts Requested"], deed := "broadcasts the warning message without end", when := .both (.both (.fact "the SIB type is 8") (.fact "the number is 0")) (.fact "the Repetition Period is not 0") },
  { ie := ["PWS System Information", "Additional SIB Message List"], deed := "stores all the SIB messages of the PWS System Information" },
  { ie := ["PWS System Information", "Additional SIB Message List"], deed := "takes the SIB message as the first segment of the warning message, and the items of this list as the other segments in their order" }]

/-- What the gNB-DU does, and does not do, with a WRITE-REPLACE WARNING REQUEST. -/
abbrev writeReplaceWarningRequestHandling : Rule (Conduct "WRITE-REPLACE WARNING REQUEST") where
  sources := [⟨"38.473", "8.5.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked writeReplaceWarningRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked writeReplaceWarningRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "PWS System Information" 7, num "Repetition Period" 7, num "Number of Broadcasts Requested" 7], deed := { what := "gives priority in its resources to the processing of the warning message" } }
  broken := { node := "gNB-DU", ies := [num "PWS System Information" 7, num "Repetition Period" 7, num "Number of Broadcasts Requested" 7], deed := { what := "gives priority in its resources to the processing of the warning message", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestHandling.watch : Watch writeReplaceWarningRequestHandling where read := conduct "WRITE-REPLACE WARNING REQUEST"

/-- The rows of the rule below. -/
def writeReplaceWarningResponseIncludesRows : List Inclusion := [
  { ie := ["Dedicated SI Delivery Needed UE List"], when := .fact "some UEs cannot receive the system information by broadcast" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def writeReplaceWarningResponseAtWork : MessageSent "WRITE-REPLACE WARNING RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], facts := [{ what := "the gNB-DU acknowledges the request to start or to overwrite a warning message" }, { what := "these UEs cannot receive the system information that is broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "the UEs of the list are those that cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }] }

/-- The IEs that the gNB-DU writes in a WRITE-REPLACE WARNING RESPONSE, or leaves out, in each case. -/
abbrev writeReplaceWarningResponseIncludes : Rule (MessageSent "WRITE-REPLACE WARNING RESPONSE") where
  sources := [⟨"38.473", "8.5.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes writeReplaceWarningResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes writeReplaceWarningResponseIncludesRows, right = true
  respected := writeReplaceWarningResponseAtWork
  broken := writeReplaceWarningResponseAtWork.lacking [["Dedicated SI Delivery Needed UE List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningResponseIncludes.watch : Watch writeReplaceWarningResponseIncludes where read := sentAfter "WRITE-REPLACE WARNING RESPONSE"

/-- The rows of the rule below. -/
def writeReplaceWarningResponseTellsRows : List Telling := [
  { ie := ["Dedicated SI Delivery Needed UE List"], fact := "the UEs of the list are those that cannot receive the system information by broadcast" }]

/-- What the gNB-DU says by a WRITE-REPLACE WARNING RESPONSE, or by an IE in it, is so. -/
abbrev writeReplaceWarningResponseTells : Rule (MessageSent "WRITE-REPLACE WARNING RESPONSE") where
  sources := [⟨"38.473", "8.5.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells writeReplaceWarningResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells writeReplaceWarningResponseTellsRows, right = true
  respected := writeReplaceWarningResponseAtWork
  broken := writeReplaceWarningResponseAtWork.denying "the UEs of the list are those that cannot receive the system information by broadcast"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningResponseTells.watch : Watch writeReplaceWarningResponseTells where read := sentAfter "WRITE-REPLACE WARNING RESPONSE"

/-- The rows of the rule below.
Differs: FiveG.F1ap.gnbCuConfigurationUpdateAcknowledgeHandlingAdvisedRows, it is about another message or comes from another clause -/
def writeReplaceWarningResponseHandlingAdvisedRows : List Duty := [
  { ie := ["Dedicated SI Delivery Needed UE List"], deed := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message" }]

/-- What the gNB-CU should do with a WRITE-REPLACE WARNING RESPONSE. -/
abbrev writeReplaceWarningResponseHandlingAdvised : Rule (Conduct "WRITE-REPLACE WARNING RESPONSE") where
  sources := [⟨"38.473", "8.5.1.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked writeReplaceWarningResponseHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked writeReplaceWarningResponseHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], deed := { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", ie := ["Dedicated SI Delivery Needed UE List"] } }
  broken := { node := "gNB-CU", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], deed := { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", yes := false, ie := ["Dedicated SI Delivery Needed UE List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningResponseHandlingAdvised.watch : Watch writeReplaceWarningResponseHandlingAdvised where read := conduct "WRITE-REPLACE WARNING RESPONSE"

/-! ## 8.5.1.4 Abnormal Conditions of Write-Replace Warning -/

/-- The rows of the rule below. -/
def writeReplaceWarningRequestHandlingAbnormallyRows : List Duty := [
  { ie := ["PWS System Information"], deed := "treats the message as one with a logical error", when := .not (.inside "PWS System Information" (.has "Notification Information")) }]

/-- What the gNB-DU does, and does not do, with a WRITE-REPLACE WARNING REQUEST. -/
abbrev writeReplaceWarningRequestHandlingAbnormally : Rule (Conduct "WRITE-REPLACE WARNING REQUEST") where
  sources := [⟨"38.473", "8.5.1.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked writeReplaceWarningRequestHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked writeReplaceWarningRequestHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [group "PWS System Information" [num "SIB type" 6, raw "SIB message" [1]], num "Repetition Period" 7, num "Number of Broadcasts Requested" 7], deed := { what := "treats the message as one with a logical error", ie := ["PWS System Information"] } }
  broken := { node := "gNB-DU", ies := [group "PWS System Information" [num "SIB type" 6, raw "SIB message" [1]], num "Repetition Period" 7, num "Number of Broadcasts Requested" 7], deed := { what := "treats the message as one with a logical error", yes := false, ie := ["PWS System Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestHandlingAbnormally.watch : Watch writeReplaceWarningRequestHandlingAbnormally where read := conduct "WRITE-REPLACE WARNING REQUEST"

/-! ## 8.5.2.1 General of PWS Cancel -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev pwsCancelRequestSignallingInGeneral : Rule (Signalled "PWS Cancel") where
  sources := [⟨"38.473", "8.5.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"PWS CANCEL REQUEST", []⟩
  broken := ⟨"PWS CANCEL REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestSignallingInGeneral.watch : Watch pwsCancelRequestSignallingInGeneral where read := signalled "PWS Cancel" ["PWS CANCEL REQUEST", "PWS CANCEL RESPONSE"]

/-! ## 8.5.2.2 Successful Operation of PWS Cancel -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pwsCancelRequestAtWork : MessageSent "PWS CANCEL REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, word "Cancel-all Warning Messages Indicator" "true", group "Notification Information" [num "Message Identifier" 7, num "Serial Number" 7]] }

/-- The gNB-CU sends a PWS CANCEL REQUEST to the gNB-DU, which starts the procedure. -/
abbrev pwsCancelRequestPasses : Rule (MessageSent "PWS CANCEL REQUEST") where
  sources := [⟨"38.473", "8.5.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pwsCancelRequestAtWork
  broken := { pwsCancelRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestPasses.watch : Watch pwsCancelRequestPasses where read := sentAfter "PWS CANCEL REQUEST"

/-- The rows of the rule below. -/
def pwsCancelRequestHandlingRows : List Duty := [
  { deed := "sends PWS CANCEL RESPONSE" },
  { ie := ["Cancel-all Warning Messages Indicator"], deed := "stops to broadcast all the warning messages in the area of the Cell Broadcast To Be Cancelled List, and discards them", when := .has "Cell Broadcast To Be Cancelled List" },
  { ie := ["Cancel-all Warning Messages Indicator"], deed := "stops to broadcast all the warning messages in all its cells, and discards them", when := .not (.has "Cell Broadcast To Be Cancelled List") },
  { ie := ["Notification Information"], deed := "cancels the broadcast of the warning message that it names" },
  { ie := ["Notification Information"], deed := "stops to broadcast in all its cells the warning message that it names, and discards this message", when := .not (.has "Cell Broadcast To Be Cancelled List") }]

/-- What the gNB-DU does, and does not do, with a PWS CANCEL REQUEST. -/
abbrev pwsCancelRequestHandling : Rule (Conduct "PWS CANCEL REQUEST") where
  sources := [⟨"38.473", "8.5.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked pwsCancelRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked pwsCancelRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "Number of Broadcasts Requested" 7], deed := { what := "sends PWS CANCEL RESPONSE" } }
  broken := { node := "gNB-DU", ies := [num "Number of Broadcasts Requested" 7], deed := { what := "sends PWS CANCEL RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestHandling.watch : Watch pwsCancelRequestHandling where read := conduct "PWS CANCEL REQUEST"

/-- The rows of the rule below. -/
def pwsCancelResponseIncludesRows : List Inclusion := [
  { ie := ["Cell Broadcast Cancelled List"], when := .both (.inside "PWS CANCEL REQUEST" (.has "Cancel-all Warning Messages Indicator")) (.fact "there is an area to report where a broadcast that went on was stopped") }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pwsCancelResponseAtWork : MessageSent "PWS CANCEL RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 0]], group "PWS CANCEL REQUEST" [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, word "Cancel-all Warning Messages Indicator" "true"]], facts := [{ what := "no valid result is known or available for the cell" }, { what := "there is an area to report where a broadcast that went on was stopped", ie := ["Cell Broadcast Cancelled List"] }] }

/-- The IEs that the gNB-DU writes in a PWS CANCEL RESPONSE, or leaves out, in each case. -/
abbrev pwsCancelResponseIncludes : Rule (MessageSent "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "8.5.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes pwsCancelResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes pwsCancelResponseIncludesRows, right = true
  respected := pwsCancelResponseAtWork
  broken := pwsCancelResponseAtWork.lacking [["Cell Broadcast Cancelled List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponseIncludes.watch : Watch pwsCancelResponseIncludes where read := fun l => sentAfter "PWS CANCEL RESPONSE" l (earlier := ["PWS CANCEL REQUEST"])

/-- The rows of the rule below. -/
def pwsCancelResponseValuesRows : List Content := [
  { ie := ["Cell Broadcast Cancelled List", "Number of Broadcasts"], held := .oneOf [.number 0], when := .top (.inside "PWS CANCEL REQUEST" (.has "Cancel-all Warning Messages Indicator")) }]

/-- The values that the gNB-DU gives to IEs of a PWS CANCEL RESPONSE. -/
abbrev pwsCancelResponseValues : Rule (MessageSent "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "8.5.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ pwsCancelResponseValuesRows, c.cases x ≠ []
  demands x := x.misfilled pwsCancelResponseValuesRows = []
  respected := pwsCancelResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, word "Number of Broadcasts" "another value"]], group "PWS CANCEL REQUEST" [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, word "Cancel-all Warning Messages Indicator" "true"]], facts := [{ what := "no valid result is known or available for the cell" }, { what := "there is an area to report where a broadcast that went on was stopped", ie := ["Cell Broadcast Cancelled List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponseValues.watch : Watch pwsCancelResponseValues where read := fun l => sentAfter "PWS CANCEL RESPONSE" l (earlier := ["PWS CANCEL REQUEST"])

/-- The rows of the rule below. -/
def pwsCancelResponseHandlingRows : List Duty := [
  { deed := "considers that the gNB-DU had in that area no broadcast to stop for the warning message of the Notification Information of the request", when := .both (.both (.inside "PWS CANCEL REQUEST" (.has "Cell Broadcast To Be Cancelled List")) (.has "Cell Broadcast Cancelled List")) (.fact "an area of the Cell Broadcast To Be Cancelled List of the request is not in the Cell Broadcast Cancelled List") },
  { deed := "considers that the gNB-DU had no broadcast to stop for the warning message of the Notification Information of the request", when := .not (.has "Cell Broadcast Cancelled List") }]

/-- What the gNB-CU does, and does not do, with a PWS CANCEL RESPONSE. -/
abbrev pwsCancelResponseHandling : Rule (Conduct "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "8.5.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked pwsCancelResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked pwsCancelResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 1]], group "PWS CANCEL REQUEST" [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, list "Cell Broadcast To Be Cancelled List" [[num "NR CGI" 7]]]], found := [{ what := "an area of the Cell Broadcast To Be Cancelled List of the request is not in the Cell Broadcast Cancelled List" }], deed := { what := "considers that the gNB-DU had in that area no broadcast to stop for the warning message of the Notification Information of the request" } }
  broken := { node := "gNB-CU", ies := [list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 1]], group "PWS CANCEL REQUEST" [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, list "Cell Broadcast To Be Cancelled List" [[num "NR CGI" 7]]]], found := [{ what := "an area of the Cell Broadcast To Be Cancelled List of the request is not in the Cell Broadcast Cancelled List" }], deed := { what := "considers that the gNB-DU had in that area no broadcast to stop for the warning message of the Notification Information of the request", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponseHandling.watch : Watch pwsCancelResponseHandling where read := fun l => conduct "PWS CANCEL RESPONSE" l (earlier := ["PWS CANCEL REQUEST"])

/-! ## 8.5.2.3 Unsuccessful Operation of PWS Cancel -/

/-- The rows of the rule below. -/
def pwsCancelRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "treats the message as one with a logical error", when := .both (.not (.has "Cancel-all Warning Messages Indicator")) (.not (.has "Notification Information")) }]

/-- What the gNB-DU does, and does not do, with a PWS CANCEL REQUEST. -/
abbrev pwsCancelRequestHandlingUnsuccessfully : Rule (Conduct "PWS CANCEL REQUEST") where
  sources := [⟨"38.473", "8.5.2.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked pwsCancelRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked pwsCancelRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "Number of Broadcasts Requested" 7], deed := { what := "treats the message as one with a logical error" } }
  broken := { node := "gNB-DU", ies := [num "Number of Broadcasts Requested" 7], deed := { what := "treats the message as one with a logical error", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestHandlingUnsuccessfully.watch : Watch pwsCancelRequestHandlingUnsuccessfully where read := conduct "PWS CANCEL REQUEST"

/-! ## 8.5.3.1 General of PWS Restart Indication -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev pwsRestartIndicationSignallingInGeneral : Rule (Signalled "PWS Restart Indication") where
  sources := [⟨"38.473", "8.5.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"PWS RESTART INDICATION", []⟩
  broken := ⟨"PWS RESTART INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartIndicationSignallingInGeneral.watch : Watch pwsRestartIndicationSignallingInGeneral where read := signalled "PWS Restart Indication" ["PWS RESTART INDICATION"]

/-- The rows of the rule below. -/
def pwsRestartIndicationTellsInGeneralRows : List Telling := [
  { ie := ["NR CGI List for Restart List", "NR CGI"], fact := "the PWS information of this cell can be loaded again from the CBC if that is needed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pwsRestartIndicationAtWork : MessageSent "PWS RESTART INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "NR CGI List for Restart List" [[num "NR CGI" 7]]], facts := [{ what := "PWS information for cells of the gNB-DU is available if it is needed" }, { what := "the PWS information of this cell can be loaded again from the CBC if that is needed", ie := ["NR CGI List for Restart List", "NR CGI"], place := [1] }] }

/-- What the gNB-DU says by a PWS RESTART INDICATION, or by an IE in it, is so. -/
abbrev pwsRestartIndicationTellsInGeneral : Rule (MessageSent "PWS RESTART INDICATION") where
  sources := [⟨"38.473", "8.5.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells pwsRestartIndicationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells pwsRestartIndicationTellsInGeneralRows, right = true
  respected := pwsRestartIndicationAtWork
  broken := pwsRestartIndicationAtWork.denying "the PWS information of this cell can be loaded again from the CBC if that is needed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartIndicationTellsInGeneral.watch : Watch pwsRestartIndicationTellsInGeneral where read := sentAfter "PWS RESTART INDICATION"

/-! ## 8.5.3.2 Successful Operation of PWS Restart Indication -/

/-- The gNB-DU sends a PWS RESTART INDICATION to the gNB-CU, which starts the procedure. -/
abbrev pwsRestartIndicationPasses : Rule (MessageSent "PWS RESTART INDICATION") where
  sources := [⟨"38.473", "8.5.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pwsRestartIndicationAtWork
  broken := { pwsRestartIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartIndicationPasses.watch : Watch pwsRestartIndicationPasses where read := sentAfter "PWS RESTART INDICATION"

/-! ## 8.5.4.1 General of PWS Failure Indication -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev pwsFailureIndicationSignallingInGeneral : Rule (Signalled "PWS Failure Indication") where
  sources := [⟨"38.473", "8.5.4.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"PWS FAILURE INDICATION", []⟩
  broken := ⟨"PWS FAILURE INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsFailureIndicationSignallingInGeneral.watch : Watch pwsFailureIndicationSignallingInGeneral where read := signalled "PWS Failure Indication" ["PWS FAILURE INDICATION"]

/-- The rows of the rule below. -/
def pwsFailureIndicationTellsInGeneralRows : List Telling := [
  { ie := ["PWS failed NR CGI List", "NR CGI"], fact := "the PWS operation that went on in this cell has failed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pwsFailureIndicationAtWork : MessageSent "PWS FAILURE INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "PWS failed NR CGI List" [[num "NR CGI" 7, num "Number of Broadcasts" 1]]], facts := [{ what := "the PWS operation under way has failed in cells of the gNB-DU" }, { what := "the PWS operation that went on in this cell has failed", ie := ["PWS failed NR CGI List", "NR CGI"], place := [1] }] }

/-- What the gNB-DU says by a PWS FAILURE INDICATION, or by an IE in it, is so. -/
abbrev pwsFailureIndicationTellsInGeneral : Rule (MessageSent "PWS FAILURE INDICATION") where
  sources := [⟨"38.473", "8.5.4.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells pwsFailureIndicationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells pwsFailureIndicationTellsInGeneralRows, right = true
  respected := pwsFailureIndicationAtWork
  broken := pwsFailureIndicationAtWork.denying "the PWS operation that went on in this cell has failed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsFailureIndicationTellsInGeneral.watch : Watch pwsFailureIndicationTellsInGeneral where read := sentAfter "PWS FAILURE INDICATION"

/-! ## 8.5.4.2 Successful Operation of PWS Failure Indication -/

/-- The gNB-DU sends a PWS FAILURE INDICATION to the gNB-CU, which starts the procedure. -/
abbrev pwsFailureIndicationPasses : Rule (MessageSent "PWS FAILURE INDICATION") where
  sources := [⟨"38.473", "8.5.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pwsFailureIndicationAtWork
  broken := { pwsFailureIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsFailureIndicationPasses.watch : Watch pwsFailureIndicationPasses where read := sentAfter "PWS FAILURE INDICATION"

/-! ## 8.6.1.1 General of System Information Delivery -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev systemInformationDeliveryCommandSignallingInGeneral : Rule (Signalled "System Information Delivery") where
  sources := [⟨"38.473", "8.6.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"SYSTEM INFORMATION DELIVERY COMMAND", []⟩
  broken := ⟨"SYSTEM INFORMATION DELIVERY COMMAND", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandSignallingInGeneral.watch : Watch systemInformationDeliveryCommandSignallingInGeneral where read := signalled "System Information Delivery" ["SYSTEM INFORMATION DELIVERY COMMAND"]

/-! ## 8.6.1.2 Successful Operation of System Information Delivery -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def systemInformationDeliveryCommandAtWork : MessageSent "SYSTEM INFORMATION DELIVERY COMMAND" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7], facts := [{ what := "this identifies the NR cell", ie := ["NR CGI"] }] }

/-- The gNB-CU sends a SYSTEM INFORMATION DELIVERY COMMAND to the gNB-DU, which starts the procedure. -/
abbrev systemInformationDeliveryCommandPasses : Rule (MessageSent "SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "8.6.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := systemInformationDeliveryCommandAtWork
  broken := { systemInformationDeliveryCommandAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandPasses.watch : Watch systemInformationDeliveryCommandPasses where read := sentAfter "SYSTEM INFORMATION DELIVERY COMMAND"

/-- The rows of the rule below. -/
def systemInformationDeliveryCommandHandlingRows : List Duty := [
  { ie := ["SIType List"], deed := "broadcasts the SystemInformation messages that it names, the Other SI included" },
  { ie := ["Confirmed UE ID"], deed := "deletes the context of the UE", when := .both (.not (.fact "the UE is in the RRC connected state")) (.fact "it has a context for the UE") }]

/-- What the gNB-DU does, and does not do, with a SYSTEM INFORMATION DELIVERY COMMAND. -/
abbrev systemInformationDeliveryCommandHandling : Rule (Conduct "SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "8.6.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked systemInformationDeliveryCommandHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked systemInformationDeliveryCommandHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7], deed := { what := "broadcasts the SystemInformation messages that it names, the Other SI included", ie := ["SIType List"] } }
  broken := { node := "gNB-DU", ies := [num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7], deed := { what := "broadcasts the SystemInformation messages that it names, the Other SI included", yes := false, ie := ["SIType List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandHandling.watch : Watch systemInformationDeliveryCommandHandling where read := conduct "SYSTEM INFORMATION DELIVERY COMMAND"

/-- The rows of the rule below.
Differs: FiveG.F1ap.positioningSystemInformationDeliveryCommandHandlingAllowedRows, it is about another message or comes from another clause -/
def systemInformationDeliveryCommandHandlingAllowedRows : List Duty := [
  { deed := "starts the gNB-DU Configuration Update procedure" }]

/-- What the gNB-DU may do with a SYSTEM INFORMATION DELIVERY COMMAND. -/
abbrev systemInformationDeliveryCommandHandlingAllowed : Rule (Conduct "SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "8.6.1.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked systemInformationDeliveryCommandHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7], deed := { what := "starts the gNB-DU Configuration Update procedure" } }
  broken := { node := "gNB-DU", ies := [num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7], deed := { what := "starts the gNB-DU Configuration Update procedure", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandHandlingAllowed.watch : Watch systemInformationDeliveryCommandHandlingAllowed where read := conduct "SYSTEM INFORMATION DELIVERY COMMAND"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateInWarningIncludesRows : List Inclusion := [
  { ie := ["Dedicated SI Delivery Needed UE List"], when := .both (.fact "the update follows a SYSTEM INFORMATION DELIVERY COMMAND") (.fact "some UEs cannot receive the system information by broadcast") }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew.
Differs: FiveG.F1ap.gnbDuConfigurationUpdateInUePositioningAtWork, FiveG.F1ap.gnbDuConfigurationUpdateAtWork, the same example in another file, which this one does not import -/
def gnbDuConfigurationUpdateInWarningAtWork : MessageSent "GNB-DU CONFIGURATION UPDATE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], list "Served Cells To Modify List" [[num "Old NR CGI" 7, group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]]]], list "Served Cells To Delete List" [[num "Old NR CGI" 7]], list "Cells Status List" [[num "NR CGI" 7, num "Service Status" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], facts := [{ what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] }, { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] }, { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] }, { what := "it has every active cell", ie := ["Cells Status List"] }, { what := "the update follows a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "gNB-DU System Information"], place := [1] }, { what := "the update follows a SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] }, { what := "it has just taken into operational use the data that the message updates" }] }

/-- The IEs that the gNB-DU writes in a GNB-DU CONFIGURATION UPDATE, or leaves out, in each case. -/
abbrev gnbDuConfigurationUpdateInWarningIncludes : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.6.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes gnbDuConfigurationUpdateInWarningIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes gnbDuConfigurationUpdateInWarningIncludesRows, right = true
  respected := gnbDuConfigurationUpdateInWarningAtWork
  broken := gnbDuConfigurationUpdateInWarningAtWork.lacking [["Dedicated SI Delivery Needed UE List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateInWarningIncludes.watch : Watch gnbDuConfigurationUpdateInWarningIncludes where read := sentAfter "GNB-DU CONFIGURATION UPDATE"

/-! ## 8.7.1.1 General of Paging -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev pagingSignallingInGeneral : Rule (Signalled "Paging") where
  sources := [⟨"38.473", "8.7.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"PAGING", []⟩
  broken := ⟨"PAGING", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingSignallingInGeneral.watch : Watch pagingSignallingInGeneral where read := signalled "Paging" ["PAGING"]

/-! ## 8.7.1.2 Successful Operation of Paging -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pagingAtWork : MessageSent "PAGING" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, num "Paging DRX" 7, num "Paging Priority" 7, list "Paging Cell List" [[num "NR CGI" 7, word "Last Used Cell Indication" "true", word "PEI Subgrouping Support Indication" "true", list "Recommended SSBs List" [[num "SSB Index" 1]], word "LP-WUS Subgrouping Support Indication" "true", word "PEI Subgrouping Support Indication - Paging Adaptation" "true", num "LP-WUS Supported Band Information" 7]], num "Paging Origin" 7, num "RAN UE Paging DRX" 7, num "CN UE Paging DRX" 7, num "NR Paging eDRX Information" 7, num "NR Paging eDRX Information for RRC INACTIVE" 7, word "Paging Cause" "voice", num "PEIPS Assistance Information" 7, group "UE Paging Capability" [word "RedCap Indication" "true", word "Paging Adaptation Indication" "supported"], num "Extended UE Identity Index Value" 7, num "Hashed UE Identity Index Value" 7, num "MT-SDT Information" 7, num "NR Paging Long eDRX Information for RRC INACTIVE" 7, num "LP-WUSPS Assistance Information" 7, num "Further Extended UE Identity Index Value" 7], facts := [{ what := "it is the smaller one of the RAN UE Paging DRX and of the CN UE Paging DRX", ie := ["Paging DRX"] }, { what := "the SSB beam with this index is recommended for the paging", ie := ["Paging Cell List", "Recommended SSBs List", "SSB Index"], place := [1, 1] }, { what := "it is the RAN paging cycle of TS 38.304", ie := ["RAN UE Paging DRX"] }, { what := "it is the UE specific paging cycle of TS 38.304", ie := ["CN UE Paging DRX"] }] }

/-- The gNB-CU sends a PAGING to the gNB-DU, which starts the procedure. -/
abbrev pagingPasses : Rule (MessageSent "PAGING") where
  sources := [⟨"38.473", "8.7.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pagingAtWork
  broken := { pagingAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingPasses.watch : Watch pagingPasses where read := sentAfter "PAGING"

/-- The rows of the rule below. -/
def pagingHandlingRows : List Duty := [
  { ie := ["Paging Cell List", "NR CGI"], deed := "pages the UE in this cell" },
  { ie := ["Paging Origin"], deed := "passes it to the UE" },
  { ie := ["NR Paging eDRX Information for RRC INACTIVE"], deed := "uses it as TS 38.304 says", ifSupported := true },
  { ie := ["Paging Cause"], deed := "sends it to the UE, as in TS 38.331", ifSupported := true },
  { ie := ["PEIPS Assistance Information"], deed := "uses it to find the paging subgroup of the UE, as in TS 38.300", ifSupported := true },
  { ie := ["UE Paging Capability", "RedCap Indication"], deed := "uses it to page the RedCap UE or the eRedCap UE", ifSupported := true },
  { ie := ["UE Paging Capability", "Paging Adaptation Indication"], deed := "uses it to adapt the paging to the UE", ifSupported := true },
  { ie := ["Paging Cell List", "Last Used Cell Indication"], deed := "considers that this cell is the last one that the UE has used, and uses it as TS 38.331 says", ifSupported := true },
  { ie := ["Paging Cell List", "Recommended SSBs List"], deed := "sends the paging message over the SSB beams that it names", ifSupported := true },
  { ie := ["Paging Cell List", "PEI Subgrouping Support Indication"], deed := "considers that the UE supports to receive in this cell the paging early indication, as in TS 38.300 and TS 38.304", ifSupported := true },
  { ie := ["Paging Cell List", "PEI Subgrouping Support Indication - Paging Adaptation"], deed := "considers that the UE supports to receive in this cell the paging early indication of paging adaptation, as in TS 38.300 and TS 38.304", ifSupported := true },
  { ie := ["UE Paging Capability"], deed := "takes it into account when it pages the UE", ifSupported := true },
  { ie := ["Extended UE Identity Index Value"], deed := "uses it as TS 38.304 says", ifSupported := true },
  { ie := ["Hashed UE Identity Index Value"], deed := "uses it as TS 38.304 says", ifSupported := true },
  { ie := ["MT-SDT Information"], deed := "uses it for an MT-SDT paging, as in TS 38.331", ifSupported := true },
  { ie := ["NR Paging Long eDRX Information for RRC INACTIVE"], deed := "uses it as TS 38.304 says", ifSupported := true },
  { ie := ["LP-WUSPS Assistance Information"], deed := "uses it to find the LP-WUS paging subgroup of the UE, as in TS 38.300", ifSupported := true },
  { ie := ["Paging Cell List", "LP-WUS Subgrouping Support Indication"], deed := "considers that the UE supports to receive in this cell the LP-WUS, as in TS 38.300 and TS 38.304", ifSupported := true },
  { ie := ["Paging Cell List", "LP-WUS Supported Band Information"], deed := "takes it into account for the LP-WUS that pages the UE in this cell", ifSupported := true },
  { ie := ["Further Extended UE Identity Index Value"], deed := "uses it as TS 38.304 says", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a PAGING. -/
abbrev pagingHandling : Rule (Conduct "PAGING") where
  sources := [⟨"38.473", "8.7.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked pagingHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked pagingHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, list "Paging Cell List" [[num "NR CGI" 7]]], deed := { what := "pages the UE in this cell", ie := ["Paging Cell List", "NR CGI"], place := [1] } }
  broken := { node := "gNB-DU", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, list "Paging Cell List" [[num "NR CGI" 7]]], deed := { what := "pages the UE in this cell", yes := false, ie := ["Paging Cell List", "NR CGI"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingHandling.watch : Watch pagingHandling where read := conduct "PAGING"

/-- The rows of the rule below. -/
def pagingMayIncludeRows : List Inclusion := [
  { ie := ["Paging DRX"] },
  { ie := ["Paging Priority"] },
  { ie := ["Paging Origin"] },
  { ie := ["RAN UE Paging DRX"] },
  { ie := ["CN UE Paging DRX"] },
  { ie := ["NR Paging eDRX Information"] },
  { ie := ["NR Paging eDRX Information for RRC INACTIVE"] },
  { ie := ["Paging Cause"] },
  { ie := ["PEIPS Assistance Information"] },
  { ie := ["UE Paging Capability", "RedCap Indication"] },
  { ie := ["UE Paging Capability", "Paging Adaptation Indication"] },
  { ie := ["Paging Cell List", "Last Used Cell Indication"] },
  { ie := ["Paging Cell List", "Recommended SSBs List"] },
  { ie := ["Paging Cell List", "PEI Subgrouping Support Indication"] },
  { ie := ["Paging Cell List", "PEI Subgrouping Support Indication - Paging Adaptation"] },
  { ie := ["UE Paging Capability"] },
  { ie := ["Extended UE Identity Index Value"] },
  { ie := ["Hashed UE Identity Index Value"] },
  { ie := ["MT-SDT Information"] },
  { ie := ["NR Paging Long eDRX Information for RRC INACTIVE"] },
  { ie := ["LP-WUSPS Assistance Information"] },
  { ie := ["Paging Cell List", "LP-WUS Subgrouping Support Indication"] },
  { ie := ["Paging Cell List", "LP-WUS Supported Band Information"] },
  { ie := ["Further Extended UE Identity Index Value"] }]

/-- The IEs that the gNB-CU may write in a PAGING, each in its case. -/
abbrev pagingMayInclude : Rule (MessageSent "PAGING") where
  sources := [⟨"38.473", "8.7.1.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.includes pagingMayIncludeRows ≠ []
  demands x := true ∈ x.includes pagingMayIncludeRows
  respected := pagingAtWork
  broken := pagingAtWork.lacking [["Paging DRX"], ["Paging Priority"], ["Paging Origin"], ["RAN UE Paging DRX"], ["CN UE Paging DRX"], ["NR Paging eDRX Information"], ["NR Paging eDRX Information for RRC INACTIVE"], ["Paging Cause"], ["PEIPS Assistance Information"], ["UE Paging Capability", "RedCap Indication"], ["UE Paging Capability", "Paging Adaptation Indication"], ["Paging Cell List", "Last Used Cell Indication"], ["Paging Cell List", "Recommended SSBs List"], ["Paging Cell List", "PEI Subgrouping Support Indication"], ["Paging Cell List", "PEI Subgrouping Support Indication - Paging Adaptation"], ["UE Paging Capability"], ["Extended UE Identity Index Value"], ["Hashed UE Identity Index Value"], ["MT-SDT Information"], ["NR Paging Long eDRX Information for RRC INACTIVE"], ["LP-WUSPS Assistance Information"], ["Paging Cell List", "LP-WUS Subgrouping Support Indication"], ["Paging Cell List", "LP-WUS Supported Band Information"], ["Further Extended UE Identity Index Value"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingMayInclude.watch : Watch pagingMayInclude where read := sentAfter "PAGING"

/-- The rows of the rule below. -/
def pagingHandlingAllowedRows : List Duty := [
  { ie := ["Paging DRX"], deed := "determines with it the final paging cycle of the UE" },
  { ie := ["Paging Priority"], deed := "uses it as TS 23.501 says" },
  { ie := ["RAN UE Paging DRX"], deed := "uses it as TS 38.304 says" },
  { ie := ["CN UE Paging DRX"], deed := "uses it as TS 38.304 says" },
  { ie := ["NR Paging eDRX Information"], deed := "uses it as TS 38.304 says" }]

/-- What the gNB-DU may do with a PAGING. -/
abbrev pagingHandlingAllowed : Rule (Conduct "PAGING") where
  sources := [⟨"38.473", "8.7.1.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked pagingHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, num "Paging DRX" 7, list "Paging Cell List" [[num "NR CGI" 7]]], deed := { what := "determines with it the final paging cycle of the UE", ie := ["Paging DRX"] } }
  broken := { node := "gNB-DU", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, num "Paging DRX" 7, list "Paging Cell List" [[num "NR CGI" 7]]], deed := { what := "determines with it the final paging cycle of the UE", yes := false, ie := ["Paging DRX"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingHandlingAllowed.watch : Watch pagingHandlingAllowed where read := conduct "PAGING"

end FiveG.F1ap
