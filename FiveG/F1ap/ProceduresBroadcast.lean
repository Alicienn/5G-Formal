import FiveG.F1ap.Procedures

/-! F1AP, the contexts of the MBS sessions of broadcast: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.14.1.1 General of Broadcast Context Setup -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev broadcastContextSetupRequestSignallingInGeneral : Rule (Signalled "Broadcast Context Setup") where
  sources := [⟨"38.473", "8.14.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"BROADCAST CONTEXT SETUP REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"BROADCAST CONTEXT SETUP REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestSignallingInGeneral.watch : Watch broadcastContextSetupRequestSignallingInGeneral where read := signalled "Broadcast Context Setup" ["BROADCAST CONTEXT SETUP REQUEST", "BROADCAST CONTEXT SETUP RESPONSE", "BROADCAST CONTEXT SETUP FAILURE"]

/-! ## 8.14.1.2 Successful Operation of Broadcast Context Setup -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastContextSetupRequestAtWork : MessageSent "BROADCAST CONTEXT SETUP REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]], facts := [{ what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }] }

/-- The gNB-CU sends a BROADCAST CONTEXT SETUP REQUEST to the gNB-DU, which starts the procedure. -/
abbrev broadcastContextSetupRequestPasses : Rule (MessageSent "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := broadcastContextSetupRequestAtWork
  broken := { broadcastContextSetupRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestPasses.watch : Watch broadcastContextSetupRequestPasses where read := sentAfter "BROADCAST CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def broadcastContextSetupRequestHandlingRows : List Duty := [
  { deed := "sends BROADCAST CONTEXT SETUP RESPONSE", when := .fact "it can establish the context of the MBS session for at least one MRB in at least one of its cells" },
  { deed := "sends BROADCAST CONTEXT SETUP RESPONSE", when := .not (.fact "it can establish the context of the MBS session for at least one MRB in at least one of its cells"), yes := false },
  { ie := ["MBS Service Area"], deed := "takes it into account to assign the shared F1-U tunnels" },
  { ie := ["Supported UE Type List"], deed := "stores it, and uses it to configure the resources of the MBS session", ifSupported := true },
  { ie := ["Associated Session ID"], deed := "takes it into account to find whether the resources of the MBS session can be shared, as in TS 38.401", ifSupported := true },
  { ie := ["Associated Session ID"], deed := "puts in the BROADCAST CONTEXT SETUP RESPONSE the F1-U Tunnel Not Established with the value true", when := .fact "it decides to establish no F1-U tunnel towards the gNB-CU" }]

/-- What the gNB-DU does, and does not do, with a BROADCAST CONTEXT SETUP REQUEST. -/
abbrev broadcastContextSetupRequestHandling : Rule (Conduct "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked broadcastContextSetupRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextSetupRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]], found := [{ what := "it can establish the context of the MBS session for at least one MRB in at least one of its cells" }], deed := { what := "sends BROADCAST CONTEXT SETUP RESPONSE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]], found := [{ what := "it can establish the context of the MBS session for at least one MRB in at least one of its cells" }], deed := { what := "sends BROADCAST CONTEXT SETUP RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestHandling.watch : Watch broadcastContextSetupRequestHandling where read := conduct "BROADCAST CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def broadcastContextSetupRequestHandlingAllowedRows : List Duty := [
  { ie := ["RAN Sharing Assistance Information"], deed := "stores it, and uses it to decide whether to set up shared F1-U tunnel resources" }]

/-- What the gNB-DU may do with a BROADCAST CONTEXT SETUP REQUEST. -/
abbrev broadcastContextSetupRequestHandlingAllowed : Rule (Conduct "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.1.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked broadcastContextSetupRequestHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], num "RAN Sharing Assistance Information" 7], deed := { what := "stores it, and uses it to decide whether to set up shared F1-U tunnel resources", ie := ["RAN Sharing Assistance Information"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], num "RAN Sharing Assistance Information" 7], deed := { what := "stores it, and uses it to decide whether to set up shared F1-U tunnel resources", yes := false, ie := ["RAN Sharing Assistance Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestHandlingAllowed.watch : Watch broadcastContextSetupRequestHandlingAllowed where read := conduct "BROADCAST CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def broadcastContextSetupResponseAccountsRows : List Accounting := [
  { each := [["BROADCAST CONTEXT SETUP REQUEST", "Broadcast MRB To Be Setup List", "MRB ID"]], among := [["Broadcast MRB Setup List", "MRB ID"], ["Broadcast MRB Failed To Be Setup List", "MRB ID"]] }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastContextSetupResponseAtWork : MessageSent "BROADCAST CONTEXT SETUP RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]], num "Broadcast Area Scope" 7, group "BROADCAST CONTEXT SETUP REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]]], facts := [{ what := "the broadcast context is set up" }, { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "the gNB-DU has established the resources of the MBS session in all the cells that it serves", yes := false, ie := ["Broadcast Area Scope"] }, { what := "it has done for it what the request asks", ie := ["Broadcast MRB Setup List", "MRB ID"], place := [1] }, { what := "it tells the cells where the gNB-DU has established the resources of the MBS session", ie := ["Broadcast Area Scope"] }] }

/-- What one place of a BROADCAST CONTEXT SETUP RESPONSE, or of the request before it, lists is listed in another one. -/
abbrev broadcastContextSetupResponseAccounts : Rule (MessageSent "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ a ∈ broadcastContextSetupResponseAccountsRows, a.speaks x = true
  demands x := ∀ a ∈ broadcastContextSetupResponseAccountsRows, a.speaks x = true → a.fits x = true
  respected := broadcastContextSetupResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 99, num "BC Bearer Context F1-U TNL Info at DU" 7]], num "Broadcast Area Scope" 7, group "BROADCAST CONTEXT SETUP REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]]], facts := [{ what := "the broadcast context is set up" }, { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "the gNB-DU has established the resources of the MBS session in all the cells that it serves", yes := false, ie := ["Broadcast Area Scope"] }, { what := "it has done for it what the request asks", ie := ["Broadcast MRB Setup List", "MRB ID"], place := [1] }, { what := "it tells the cells where the gNB-DU has established the resources of the MBS session", ie := ["Broadcast Area Scope"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponseAccounts.watch : Watch broadcastContextSetupResponseAccounts where read := fun l => sentAfter "BROADCAST CONTEXT SETUP RESPONSE" l (earlier := ["BROADCAST CONTEXT SETUP REQUEST"])

/-- The rows of the rule below. -/
def broadcastContextSetupResponseTellsRows : List Telling := [
  { ie := ["Broadcast MRB Setup List", "MRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], fact := "it could not do for it what the request asks" },
  { ie := ["Broadcast Area Scope"], fact := "it tells the cells where the gNB-DU has established the resources of the MBS session" }]

/-- What the gNB-DU says by a BROADCAST CONTEXT SETUP RESPONSE, or by an IE in it, is so. -/
abbrev broadcastContextSetupResponseTells : Rule (MessageSent "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells broadcastContextSetupResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells broadcastContextSetupResponseTellsRows, right = true
  respected := broadcastContextSetupResponseAtWork
  broken := broadcastContextSetupResponseAtWork.denying "it has done for it what the request asks"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponseTells.watch : Watch broadcastContextSetupResponseTells where read := sentAfter "BROADCAST CONTEXT SETUP RESPONSE"

/-- The rows of the rule below. -/
def broadcastContextSetupResponseHandlingRows : List Duty := [
  { ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], deed := "considers that what was asked for this MRB has failed, for the cause that goes with it" }]

/-- What the gNB-CU does, and does not do, with a BROADCAST CONTEXT SETUP RESPONSE. -/
abbrev broadcastContextSetupResponseHandling : Rule (Conduct "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked broadcastContextSetupResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextSetupResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", yes := false, ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponseHandling.watch : Watch broadcastContextSetupResponseHandling where read := conduct "BROADCAST CONTEXT SETUP RESPONSE"

/-- The rows of the rule below. -/
def broadcastContextSetupResponseIncludesRows : List Inclusion := [
  { ie := ["Broadcast Area Scope"], when := .inside "BROADCAST CONTEXT SETUP REQUEST" (.has "MBS Service Area") },
  { ie := ["Broadcast Area Scope"], when := .both (.inside "BROADCAST CONTEXT SETUP REQUEST" (.not (.has "MBS Service Area"))) (.not (.fact "the gNB-DU has established the resources of the MBS session in all the cells that it serves")) }]

/-- The IEs that the gNB-DU writes in a BROADCAST CONTEXT SETUP RESPONSE, or leaves out, in each case. -/
abbrev broadcastContextSetupResponseIncludes : Rule (MessageSent "BROADCAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes broadcastContextSetupResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes broadcastContextSetupResponseIncludesRows, right = true
  respected := broadcastContextSetupResponseAtWork
  broken := broadcastContextSetupResponseAtWork.lacking [["Broadcast Area Scope"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupResponseIncludes.watch : Watch broadcastContextSetupResponseIncludes where read := fun l => sentAfter "BROADCAST CONTEXT SETUP RESPONSE" l (earlier := ["BROADCAST CONTEXT SETUP REQUEST"])

/-! ## 8.14.1.3 Unsuccessful Operation of Broadcast Context Setup -/

/-- The rows of the rule below. -/
def broadcastContextSetupRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends BROADCAST CONTEXT SETUP FAILURE", when := .not (.fact "it can establish the context of the MBS session for at least one MRB in at least one of its cells") },
  { deed := "sends BROADCAST CONTEXT SETUP FAILURE", when := .fact "it can establish the context of the MBS session for at least one MRB in at least one of its cells", yes := false },
  { deed := "considers that the procedure has failed", when := .not (.fact "it can establish the context of the MBS session for at least one MRB in at least one of its cells") }]

/-- What the gNB-DU does, and does not do, with a BROADCAST CONTEXT SETUP REQUEST. -/
abbrev broadcastContextSetupRequestHandlingUnsuccessfully : Rule (Conduct "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.1.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked broadcastContextSetupRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextSetupRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]], found := [{ what := "it can establish the context of the MBS session for at least one MRB in at least one of its cells", yes := false }], deed := { what := "sends BROADCAST CONTEXT SETUP FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]], found := [{ what := "it can establish the context of the MBS session for at least one MRB in at least one of its cells", yes := false }], deed := { what := "sends BROADCAST CONTEXT SETUP FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestHandlingUnsuccessfully.watch : Watch broadcastContextSetupRequestHandlingUnsuccessfully where read := conduct "BROADCAST CONTEXT SETUP REQUEST"

/-! ## 8.14.2.1 General of Broadcast Context Release -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev broadcastContextReleaseCommandSignallingInGeneral : Rule (Signalled "Broadcast Context Release") where
  sources := [⟨"38.473", "8.14.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"BROADCAST CONTEXT RELEASE COMMAND", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"BROADCAST CONTEXT RELEASE COMMAND", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCommandSignallingInGeneral.watch : Watch broadcastContextReleaseCommandSignallingInGeneral where read := signalled "Broadcast Context Release" ["BROADCAST CONTEXT RELEASE COMMAND", "BROADCAST CONTEXT RELEASE COMPLETE"]

/-! ## 8.14.2.2 Successful Operation of Broadcast Context Release -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastContextReleaseCommandAtWork : MessageSent "BROADCAST CONTEXT RELEASE COMMAND" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }

/-- The gNB-CU sends a BROADCAST CONTEXT RELEASE COMMAND to the gNB-DU, which starts the procedure. -/
abbrev broadcastContextReleaseCommandPasses : Rule (MessageSent "BROADCAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.14.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := broadcastContextReleaseCommandAtWork
  broken := { broadcastContextReleaseCommandAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCommandPasses.watch : Watch broadcastContextReleaseCommandPasses where read := sentAfter "BROADCAST CONTEXT RELEASE COMMAND"

/-- The rows of the rule below. -/
def broadcastContextReleaseCommandHandlingRows : List Duty := [
  { deed := "releases all the resources of signalling and of user data transport that belong to the context" },
  { deed := "sends BROADCAST CONTEXT RELEASE COMPLETE" }]

/-- What the gNB-DU does, and does not do, with a BROADCAST CONTEXT RELEASE COMMAND. -/
abbrev broadcastContextReleaseCommandHandling : Rule (Conduct "BROADCAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.14.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked broadcastContextReleaseCommandHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextReleaseCommandHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "releases all the resources of signalling and of user data transport that belong to the context" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "releases all the resources of signalling and of user data transport that belong to the context", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCommandHandling.watch : Watch broadcastContextReleaseCommandHandling where read := conduct "BROADCAST CONTEXT RELEASE COMMAND"

/-! ## 8.14.3.1 General of Broadcast Context Release Request -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev broadcastContextReleaseRequestSignallingInGeneral : Rule (Signalled "Broadcast Context Release Request") where
  sources := [⟨"38.473", "8.14.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"BROADCAST CONTEXT RELEASE REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"BROADCAST CONTEXT RELEASE REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseRequestSignallingInGeneral.watch : Watch broadcastContextReleaseRequestSignallingInGeneral where read := signalled "Broadcast Context Release Request" ["BROADCAST CONTEXT RELEASE REQUEST"]

/-! ## 8.14.3.2 Successful Operation of Broadcast Context Release Request -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastContextReleaseRequestAtWork : MessageSent "BROADCAST CONTEXT RELEASE REQUEST" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }

/-- The gNB-DU sends a BROADCAST CONTEXT RELEASE REQUEST to the gNB-CU, which starts the procedure. -/
abbrev broadcastContextReleaseRequestPasses : Rule (MessageSent "BROADCAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.14.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastContextReleaseRequestAtWork
  broken := { broadcastContextReleaseRequestAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseRequestPasses.watch : Watch broadcastContextReleaseRequestPasses where read := sentAfter "BROADCAST CONTEXT RELEASE REQUEST"

/-- The rows of the rule below. -/
def broadcastContextReleaseRequestHandlingAdvisedRows : List Duty := [
  { deed := "starts the Broadcast Context Release procedure" }]

/-- What the gNB-CU should do with a BROADCAST CONTEXT RELEASE REQUEST. -/
abbrev broadcastContextReleaseRequestHandlingAdvised : Rule (Conduct "BROADCAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.14.3.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked broadcastContextReleaseRequestHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextReleaseRequestHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "starts the Broadcast Context Release procedure" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "starts the Broadcast Context Release procedure", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseRequestHandlingAdvised.watch : Watch broadcastContextReleaseRequestHandlingAdvised where read := conduct "BROADCAST CONTEXT RELEASE REQUEST"

/-! ## 8.14.4.1 General of Broadcast Context Modification -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev broadcastContextModificationRequestSignallingInGeneral : Rule (Signalled "Broadcast Context Modification") where
  sources := [⟨"38.473", "8.14.4.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"BROADCAST CONTEXT MODIFICATION REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"BROADCAST CONTEXT MODIFICATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestSignallingInGeneral.watch : Watch broadcastContextModificationRequestSignallingInGeneral where read := signalled "Broadcast Context Modification" ["BROADCAST CONTEXT MODIFICATION REQUEST", "BROADCAST CONTEXT MODIFICATION RESPONSE", "BROADCAST CONTEXT MODIFICATION FAILURE"]

/-! ## 8.14.4.2 Successful Operation of Broadcast Context Modification -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastContextModificationRequestAtWork : MessageSent "BROADCAST CONTEXT MODIFICATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Service Area" 7, num "MBS CU to DU RRC Information" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], list "Broadcast MRB To Be Modified List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at CU" 7]]], facts := [{ what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }, { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }, { what := "these endpoints are updated", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] }] }

/-- The gNB-CU sends a BROADCAST CONTEXT MODIFICATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev broadcastContextModificationRequestPasses : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "8.14.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := broadcastContextModificationRequestAtWork
  broken := { broadcastContextModificationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestPasses.watch : Watch broadcastContextModificationRequestPasses where read := sentAfter "BROADCAST CONTEXT MODIFICATION REQUEST"

/-- The rows of the rule below. -/
def broadcastContextModificationRequestHandlingRows : List Duty := [
  { deed := "performs the modifications that are asked for" },
  { deed := "sends BROADCAST CONTEXT MODIFICATION RESPONSE", when := .fact "it can perform at least one of the modifications that are asked for" },
  { deed := "sends BROADCAST CONTEXT MODIFICATION RESPONSE", when := .not (.fact "it can perform at least one of the modifications that are asked for"), yes := false },
  { ie := ["Broadcast MRB To Be Setup List", "MRB ID"], deed := "sets up the resources of this MRB" },
  { ie := ["Broadcast MRB To Be Modified List", "MRB ID"], deed := "updates the context and the resources of this MRB" },
  { ie := ["MBS Service Area"], deed := "releases the resources of the MBS session in the cells that are not in it" },
  { ie := ["MBS Service Area"], deed := "establishes the resources of the MBS session in the cells that were not in the service area received before" },
  { ie := ["MBS Service Area"], deed := "puts it in the place of the service area that it had received before" },
  { ie := ["Supported UE Type List"], deed := "stores it, and uses it to configure the resources of the MBS session", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a BROADCAST CONTEXT MODIFICATION REQUEST. -/
abbrev broadcastContextModificationRequestHandling : Rule (Conduct "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "8.14.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked broadcastContextModificationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextModificationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7], deed := { what := "performs the modifications that are asked for" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7], deed := { what := "performs the modifications that are asked for", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestHandling.watch : Watch broadcastContextModificationRequestHandling where read := conduct "BROADCAST CONTEXT MODIFICATION REQUEST"

/-- The rows of the rule below. -/
def broadcastContextModificationResponseAccountsRows : List Accounting := [
  { each := [["BROADCAST CONTEXT MODIFICATION REQUEST", "Broadcast MRB To Be Setup List", "MRB ID"]], among := [["Broadcast MRB Setup List", "MRB ID"], ["Broadcast MRB Failed To Be Setup List", "MRB ID"]] },
  { each := [["BROADCAST CONTEXT MODIFICATION REQUEST", "Broadcast MRB To Be Modified List", "MRB ID"]], among := [["Broadcast MRB Modified List", "MRB ID"], ["Broadcast MRB Failed To Be Modified List", "MRB ID"]] }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastContextModificationResponseAtWork : MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 21, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]], list "Broadcast MRB Modified List" [[num "MRB ID" 21, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Modified List" [[num "MRB ID" 7]], num "Broadcast Area Scope" 7, group "BROADCAST CONTEXT MODIFICATION REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 21, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], list "Broadcast MRB To Be Modified List" [[num "MRB ID" 21]]]], facts := [{ what := "the broadcast context is modified" }, { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "these endpoints are updated", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "the gNB-DU has released or established resources of the MBS session in at least one cell", ie := ["Broadcast Area Scope"] }, { what := "it has done for it what the request asks", ie := ["Broadcast MRB Setup List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["Broadcast MRB Modified List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Broadcast MRB Failed To Be Modified List", "MRB ID"], place := [1] }, { what := "it tells the cells where the resources of the MBS session are established now in the gNB-DU", ie := ["Broadcast Area Scope"] }] }

/-- What one place of a BROADCAST CONTEXT MODIFICATION RESPONSE, or of the request before it, lists is listed in another one. -/
abbrev broadcastContextModificationResponseAccounts : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ a ∈ broadcastContextModificationResponseAccountsRows, a.speaks x = true
  demands x := ∀ a ∈ broadcastContextModificationResponseAccountsRows, a.speaks x = true → a.fits x = true
  respected := broadcastContextModificationResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 99, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 99]], list "Broadcast MRB Modified List" [[num "MRB ID" 21, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Modified List" [[num "MRB ID" 7]], num "Broadcast Area Scope" 7, group "BROADCAST CONTEXT MODIFICATION REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 21, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], list "Broadcast MRB To Be Modified List" [[num "MRB ID" 21]]]], facts := [{ what := "the broadcast context is modified" }, { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "these endpoints are updated", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }, { what := "the gNB-DU has released or established resources of the MBS session in at least one cell", ie := ["Broadcast Area Scope"] }, { what := "it has done for it what the request asks", ie := ["Broadcast MRB Setup List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["Broadcast MRB Modified List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Broadcast MRB Failed To Be Modified List", "MRB ID"], place := [1] }, { what := "it tells the cells where the resources of the MBS session are established now in the gNB-DU", ie := ["Broadcast Area Scope"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponseAccounts.watch : Watch broadcastContextModificationResponseAccounts where read := fun l => sentAfter "BROADCAST CONTEXT MODIFICATION RESPONSE" l (earlier := ["BROADCAST CONTEXT MODIFICATION REQUEST"])

/-- The rows of the rule below. -/
def broadcastContextModificationResponseTellsRows : List Telling := [
  { ie := ["Broadcast MRB Setup List", "MRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], fact := "it could not do for it what the request asks" },
  { ie := ["Broadcast MRB Modified List", "MRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["Broadcast MRB Failed To Be Modified List", "MRB ID"], fact := "it could not do for it what the request asks" },
  { ie := ["Broadcast Area Scope"], fact := "it tells the cells where the resources of the MBS session are established now in the gNB-DU" }]

/-- What the gNB-DU says by a BROADCAST CONTEXT MODIFICATION RESPONSE, or by an IE in it, is so. -/
abbrev broadcastContextModificationResponseTells : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells broadcastContextModificationResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells broadcastContextModificationResponseTellsRows, right = true
  respected := broadcastContextModificationResponseAtWork
  broken := broadcastContextModificationResponseAtWork.denying "it has done for it what the request asks"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponseTells.watch : Watch broadcastContextModificationResponseTells where read := sentAfter "BROADCAST CONTEXT MODIFICATION RESPONSE"

/-- The rows of the rule below. -/
def broadcastContextModificationResponseHandlingRows : List Duty := [
  { ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], deed := "considers that what was asked for this MRB has failed, for the cause that goes with it" },
  { ie := ["Broadcast MRB Failed To Be Modified List", "MRB ID"], deed := "considers that what was asked for this MRB has failed, for the cause that goes with it" }]

/-- What the gNB-CU does, and does not do, with a BROADCAST CONTEXT MODIFICATION RESPONSE. -/
abbrev broadcastContextModificationResponseHandling : Rule (Conduct "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked broadcastContextModificationResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextModificationResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", yes := false, ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponseHandling.watch : Watch broadcastContextModificationResponseHandling where read := conduct "BROADCAST CONTEXT MODIFICATION RESPONSE"

/-- The rows of the rule below. -/
def broadcastContextModificationResponseIncludesRows : List Inclusion := [
  { ie := ["Broadcast Area Scope"], when := .inside "BROADCAST CONTEXT MODIFICATION REQUEST" (.has "MBS Service Area") },
  { ie := ["Broadcast Area Scope"], when := .both (.inside "BROADCAST CONTEXT MODIFICATION REQUEST" (.not (.has "MBS Service Area"))) (.fact "the gNB-DU has released or established resources of the MBS session in at least one cell") }]

/-- The IEs that the gNB-DU writes in a BROADCAST CONTEXT MODIFICATION RESPONSE, or leaves out, in each case. -/
abbrev broadcastContextModificationResponseIncludes : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes broadcastContextModificationResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes broadcastContextModificationResponseIncludesRows, right = true
  respected := broadcastContextModificationResponseAtWork
  broken := broadcastContextModificationResponseAtWork.lacking [["Broadcast Area Scope"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationResponseIncludes.watch : Watch broadcastContextModificationResponseIncludes where read := fun l => sentAfter "BROADCAST CONTEXT MODIFICATION RESPONSE" l (earlier := ["BROADCAST CONTEXT MODIFICATION REQUEST"])

/-! ## 8.14.4.3 Unsuccessful Operation of Broadcast Context Modification -/

/-- The rows of the rule below. -/
def broadcastContextModificationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends BROADCAST CONTEXT MODIFICATION FAILURE", when := .not (.fact "it can perform at least one of the modifications that are asked for") },
  { deed := "sends BROADCAST CONTEXT MODIFICATION FAILURE", when := .fact "it can perform at least one of the modifications that are asked for", yes := false }]

/-- What the gNB-DU does, and does not do, with a BROADCAST CONTEXT MODIFICATION REQUEST. -/
abbrev broadcastContextModificationRequestHandlingUnsuccessfully : Rule (Conduct "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "8.14.4.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked broadcastContextModificationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastContextModificationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7], found := [{ what := "it can perform at least one of the modifications that are asked for", yes := false }], deed := { what := "sends BROADCAST CONTEXT MODIFICATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7], found := [{ what := "it can perform at least one of the modifications that are asked for", yes := false }], deed := { what := "sends BROADCAST CONTEXT MODIFICATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestHandlingUnsuccessfully.watch : Watch broadcastContextModificationRequestHandlingUnsuccessfully where read := conduct "BROADCAST CONTEXT MODIFICATION REQUEST"

/-- The rows of the rule below. -/
def broadcastContextModificationFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why no modification is performed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastContextModificationFailureAtWork : MessageSent "BROADCAST CONTEXT MODIFICATION FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], facts := [{ what := "the modification of the broadcast context has failed" }, { what := "it tells why no modification is performed", ie := ["Cause"] }] }

/-- What the gNB-DU says by a BROADCAST CONTEXT MODIFICATION FAILURE, or by an IE in it, is so. -/
abbrev broadcastContextModificationFailureTellsUnsuccessfully : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "8.14.4.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells broadcastContextModificationFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells broadcastContextModificationFailureTellsUnsuccessfullyRows, right = true
  respected := broadcastContextModificationFailureAtWork
  broken := broadcastContextModificationFailureAtWork.denying "it tells why no modification is performed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationFailureTellsUnsuccessfully.watch : Watch broadcastContextModificationFailureTellsUnsuccessfully where read := sentAfter "BROADCAST CONTEXT MODIFICATION FAILURE"

/-! ## 8.14.14.1 General of Broadcast Transport Resource Request -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev broadcastTransportResourceRequestSignallingInGeneral : Rule (Signalled "Broadcast Transport Resource Request") where
  sources := [⟨"38.473", "8.14.14.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"BROADCAST TRANSPORT RESOURCE REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"BROADCAST TRANSPORT RESOURCE REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestSignallingInGeneral.watch : Watch broadcastTransportResourceRequestSignallingInGeneral where read := signalled "Broadcast Transport Resource Request" ["BROADCAST TRANSPORT RESOURCE REQUEST"]

/-! ## 8.14.14.2 Successful Operation of Broadcast Transport Resource Request -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def broadcastTransportResourceRequestAtWork : MessageSent "BROADCAST TRANSPORT RESOURCE REQUEST" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Transport Request List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]]], facts := [{ what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Transport Request List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] }] }

/-- The gNB-DU sends a BROADCAST TRANSPORT RESOURCE REQUEST to the gNB-CU, which starts the procedure. -/
abbrev broadcastTransportResourceRequestPasses : Rule (MessageSent "BROADCAST TRANSPORT RESOURCE REQUEST") where
  sources := [⟨"38.473", "8.14.14.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := broadcastTransportResourceRequestAtWork
  broken := { broadcastTransportResourceRequestAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestPasses.watch : Watch broadcastTransportResourceRequestPasses where read := sentAfter "BROADCAST TRANSPORT RESOURCE REQUEST"

/-- The rows of the rule below. -/
def broadcastTransportResourceRequestHandlingAdvisedRows : List Duty := [
  { deed := "starts the Broadcast Context Modification procedure to establish the F1-U resources of the broadcast session" }]

/-- What the gNB-CU should do with a BROADCAST TRANSPORT RESOURCE REQUEST. -/
abbrev broadcastTransportResourceRequestHandlingAdvised : Rule (Conduct "BROADCAST TRANSPORT RESOURCE REQUEST") where
  sources := [⟨"38.473", "8.14.14.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked broadcastTransportResourceRequestHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastTransportResourceRequestHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], deed := { what := "starts the Broadcast Context Modification procedure to establish the F1-U resources of the broadcast session" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], deed := { what := "starts the Broadcast Context Modification procedure to establish the F1-U resources of the broadcast session", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestHandlingAdvised.watch : Watch broadcastTransportResourceRequestHandlingAdvised where read := conduct "BROADCAST TRANSPORT RESOURCE REQUEST"

/-- The rows of the rule below. -/
def broadcastTransportResourceRequestHandlingRows : List Duty := [
  { ie := ["F1-U Path Failure"], deed := "considers that the gNB-DU has released the shared F1-U resources that were established before, and acts as TS 38.401 says", when := .is "F1-U Path Failure" ["true"], ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a BROADCAST TRANSPORT RESOURCE REQUEST. -/
abbrev broadcastTransportResourceRequestHandling : Rule (Conduct "BROADCAST TRANSPORT RESOURCE REQUEST") where
  sources := [⟨"38.473", "8.14.14.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked broadcastTransportResourceRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked broadcastTransportResourceRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, word "F1-U Path Failure" "true"], found := [{ what := "supports it", ie := ["F1-U Path Failure"] }], deed := { what := "considers that the gNB-DU has released the shared F1-U resources that were established before, and acts as TS 38.401 says", ie := ["F1-U Path Failure"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, word "F1-U Path Failure" "true"], found := [{ what := "supports it", ie := ["F1-U Path Failure"] }], deed := { what := "considers that the gNB-DU has released the shared F1-U resources that were established before, and acts as TS 38.401 says", yes := false, ie := ["F1-U Path Failure"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestHandling.watch : Watch broadcastTransportResourceRequestHandling where read := conduct "BROADCAST TRANSPORT RESOURCE REQUEST"

end FiveG.F1ap
