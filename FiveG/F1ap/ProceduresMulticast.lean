import FiveG.F1ap.Procedures

/-! F1AP, the contexts of the MBS sessions of multicast: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.14.5.1 General of Multicast Group Paging -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev multicastGroupPagingSignallingInGeneral : Rule (Signalled "Multicast Group Paging") where
  sources := [⟨"38.473", "8.14.5.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"MULTICAST GROUP PAGING", []⟩
  broken := ⟨"MULTICAST GROUP PAGING", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGroupPagingSignallingInGeneral.watch : Watch multicastGroupPagingSignallingInGeneral where read := signalled "Multicast Group Paging" ["MULTICAST GROUP PAGING"]

/-! ## 8.14.5.2 Successful Operation of Multicast Group Paging -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastGroupPagingAtWork : MessageSent "MULTICAST GROUP PAGING" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "MBS Session ID" 7, word "Indication for Multicast RRC_INACTIVE Reception" "true"], facts := [{ what := "it says what the inactiveReceptionAllowed of TS 38.331 says", ie := ["Indication for Multicast RRC_INACTIVE Reception"] }] }

/-- The gNB-CU sends a MULTICAST GROUP PAGING to the gNB-DU, which starts the procedure. -/
abbrev multicastGroupPagingPasses : Rule (MessageSent "MULTICAST GROUP PAGING") where
  sources := [⟨"38.473", "8.14.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastGroupPagingAtWork
  broken := { multicastGroupPagingAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGroupPagingPasses.watch : Watch multicastGroupPagingPasses where read := sentAfter "MULTICAST GROUP PAGING"

/-- The rows of the rule below. -/
def multicastGroupPagingHandlingRows : List Duty := [
  { ie := ["MBS Session ID"], deed := "pages for this MBS session" },
  { ie := ["MBS Session ID"], deed := "pages for this MBS session in all the cells that it serves of the PLMN that the MBS Session ID names", when := .not (.has "MC Paging Cell List") },
  { ie := ["MC Paging Cell List", "NR CGI"], deed := "pages for the MBS session in this cell", ifSupported := true },
  { ie := ["MC Paging Cell List"], deed := "pages for the MBS session in a cell that is not in this list", ifSupported := true, yes := false },
  { ie := ["UE Identity List for Paging", "Paging DRX"], deed := "uses it as TS 38.304 says" },
  { ie := ["UE Identity List for Paging"], deed := "uses it as TS 38.304 says", ifSupported := true },
  { deed := "pages for the MBS session in all the paging occasions of at least one default paging cycle, as in TS 38.304", when := .not (.has "UE Identity List for Paging") }]

/-- What the gNB-DU does, and does not do, with a MULTICAST GROUP PAGING. -/
abbrev multicastGroupPagingHandling : Rule (Conduct "MULTICAST GROUP PAGING") where
  sources := [⟨"38.473", "8.14.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastGroupPagingHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastGroupPagingHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "MBS Session ID" 7], deed := { what := "pages for this MBS session", ie := ["MBS Session ID"] } }
  broken := { node := "gNB-DU", ies := [num "MBS Session ID" 7], deed := { what := "pages for this MBS session", yes := false, ie := ["MBS Session ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGroupPagingHandling.watch : Watch multicastGroupPagingHandling where read := conduct "MULTICAST GROUP PAGING"

/-! ## 8.14.6.1 General of Multicast Context Setup -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev multicastContextSetupRequestSignallingInGeneral : Rule (Signalled "Multicast Context Setup") where
  sources := [⟨"38.473", "8.14.6.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"MULTICAST CONTEXT SETUP REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"MULTICAST CONTEXT SETUP REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupRequestSignallingInGeneral.watch : Watch multicastContextSetupRequestSignallingInGeneral where read := signalled "Multicast Context Setup" ["MULTICAST CONTEXT SETUP REQUEST", "MULTICAST CONTEXT SETUP RESPONSE", "MULTICAST CONTEXT SETUP FAILURE"]

/-! ## 8.14.6.2 Successful Operation of Multicast Context Setup -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextSetupRequestAtWork : MessageSent "MULTICAST CONTEXT SETUP REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]] }

/-- The gNB-CU sends a MULTICAST CONTEXT SETUP REQUEST to the gNB-DU, which starts the procedure. -/
abbrev multicastContextSetupRequestPasses : Rule (MessageSent "MULTICAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextSetupRequestAtWork
  broken := { multicastContextSetupRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupRequestPasses.watch : Watch multicastContextSetupRequestPasses where read := sentAfter "MULTICAST CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def multicastContextSetupRequestHandlingRows : List Duty := [
  { deed := "sends MULTICAST CONTEXT SETUP RESPONSE", when := .fact "it can establish the context of the MBS session" },
  { deed := "sends MULTICAST CONTEXT SETUP RESPONSE", when := .not (.fact "it can establish the context of the MBS session"), yes := false },
  { ie := ["MBS Service Area"], deed := "takes it into account to assign the shared F1-U tunnels" },
  { deed := "starts the Multicast Distribution Setup procedure, for a cell, for an MBS Area Session ID or for the whole gNB-DU, to establish a shared F1-U tunnel for each accepted MRB", when := .fact "it has accepted an MRB of the request" }]

/-- What the gNB-DU does, and does not do, with a MULTICAST CONTEXT SETUP REQUEST. -/
abbrev multicastContextSetupRequestHandling : Rule (Conduct "MULTICAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastContextSetupRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextSetupRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]], found := [{ what := "it can establish the context of the MBS session" }], deed := { what := "sends MULTICAST CONTEXT SETUP RESPONSE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]], found := [{ what := "it can establish the context of the MBS session" }], deed := { what := "sends MULTICAST CONTEXT SETUP RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupRequestHandling.watch : Watch multicastContextSetupRequestHandling where read := conduct "MULTICAST CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def multicastContextSetupResponseAccountsRows : List Accounting := [
  { each := [["MULTICAST CONTEXT SETUP REQUEST", "Multicast MRBs To Be Setup List", "MRB ID"]], among := [["Multicast MRB Setup List", "MRB ID"], ["Multicast MRB Failed To Be Setup List", "MRB ID"]] }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextSetupResponseAtWork : MessageSent "MULTICAST CONTEXT SETUP RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 7]], group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [word "MBS Multicast Configuration not available" "not available"]]]], group "MULTICAST CONTEXT SETUP REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]], group "Multicast CU to DU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, word "MBS Multicast Configuration Request" "query"]]]]], facts := [{ what := "the multicast context is set up" }, { what := "the gNB-DU can give information on the requested resources", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "it has done for it what the request asks", ie := ["Multicast MRB Setup List", "MRB ID"], place := [1] }] }

/-- What one place of a MULTICAST CONTEXT SETUP RESPONSE, or of the request before it, lists is listed in another one. -/
abbrev multicastContextSetupResponseAccounts : Rule (MessageSent "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ a ∈ multicastContextSetupResponseAccountsRows, a.speaks x = true
  demands x := ∀ a ∈ multicastContextSetupResponseAccountsRows, a.speaks x = true → a.fits x = true
  respected := multicastContextSetupResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 99]], group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [word "MBS Multicast Configuration not available" "not available"]]]], group "MULTICAST CONTEXT SETUP REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]], group "Multicast CU to DU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, word "MBS Multicast Configuration Request" "query"]]]]], facts := [{ what := "the multicast context is set up" }, { what := "the gNB-DU can give information on the requested resources", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "it has done for it what the request asks", ie := ["Multicast MRB Setup List", "MRB ID"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponseAccounts.watch : Watch multicastContextSetupResponseAccounts where read := fun l => sentAfter "MULTICAST CONTEXT SETUP RESPONSE" l (earlier := ["MULTICAST CONTEXT SETUP REQUEST"])

/-- The rows of the rule below. -/
def multicastContextSetupResponseTellsRows : List Telling := [
  { ie := ["Multicast MRB Setup List", "MRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], fact := "it could not do for it what the request asks" }]

/-- What the gNB-DU says by a MULTICAST CONTEXT SETUP RESPONSE, or by an IE in it, is so. -/
abbrev multicastContextSetupResponseTells : Rule (MessageSent "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells multicastContextSetupResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells multicastContextSetupResponseTellsRows, right = true
  respected := multicastContextSetupResponseAtWork
  broken := multicastContextSetupResponseAtWork.denying "it has done for it what the request asks"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponseTells.watch : Watch multicastContextSetupResponseTells where read := sentAfter "MULTICAST CONTEXT SETUP RESPONSE"

/-- The rows of the rule below. -/
def multicastContextSetupResponseHandlingRows : List Duty := [
  { ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], deed := "considers that what was asked for this MRB has failed, for the cause that goes with it" }]

/-- What the gNB-CU does, and does not do, with a MULTICAST CONTEXT SETUP RESPONSE. -/
abbrev multicastContextSetupResponseHandling : Rule (Conduct "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked multicastContextSetupResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextSetupResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 7]], list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 7]], list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", yes := false, ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponseHandling.watch : Watch multicastContextSetupResponseHandling where read := conduct "MULTICAST CONTEXT SETUP RESPONSE"

/-- The rows of the rule below. -/
def multicastContextSetupResponseIncludesRows : List Inclusion := [
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], when := .both (.top (.inside "MULTICAST CONTEXT SETUP REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information"], when := .both (.inside "MULTICAST CONTEXT SETUP REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"])))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"], when := .both (.top (.inside "MULTICAST CONTEXT SETUP REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"], when := .both (.top (.inside "MULTICAST CONTEXT SETUP REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], when := .both (.top (.inside "MULTICAST CONTEXT SETUP REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.not (.fact "the gNB-DU can give information on the requested resources")), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information"], when := .both (.inside "MULTICAST CONTEXT SETUP REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"])))) (.not (.fact "the gNB-DU can give information on the requested resources")), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"], when := .both (.top (.inside "MULTICAST CONTEXT SETUP REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.not (.fact "the gNB-DU can give information on the requested resources")), ifSupported := true }]

/-- The IEs that the gNB-DU writes in a MULTICAST CONTEXT SETUP RESPONSE, or leaves out, in each case. -/
abbrev multicastContextSetupResponseIncludes : Rule (MessageSent "MULTICAST CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.14.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes multicastContextSetupResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes multicastContextSetupResponseIncludesRows, right = true
  respected := multicastContextSetupResponseAtWork
  broken := multicastContextSetupResponseAtWork.lacking [["Multicast DU to CU RRC Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupResponseIncludes.watch : Watch multicastContextSetupResponseIncludes where read := fun l => sentAfter "MULTICAST CONTEXT SETUP RESPONSE" l (earlier := ["MULTICAST CONTEXT SETUP REQUEST"])

/-! ## 8.14.6.3 Unsuccessful Operation of Multicast Context Setup -/

/-- The rows of the rule below. -/
def multicastContextSetupRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends MULTICAST CONTEXT SETUP FAILURE", when := .not (.fact "it can establish the context of the MBS session") },
  { deed := "sends MULTICAST CONTEXT SETUP FAILURE", when := .fact "it can establish the context of the MBS session", yes := false },
  { deed := "considers that the procedure has failed", when := .not (.fact "it can establish the context of the MBS session") }]

/-- What the gNB-DU does, and does not do, with a MULTICAST CONTEXT SETUP REQUEST. -/
abbrev multicastContextSetupRequestHandlingUnsuccessfully : Rule (Conduct "MULTICAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.6.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastContextSetupRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextSetupRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]], found := [{ what := "it can establish the context of the MBS session", yes := false }], deed := { what := "sends MULTICAST CONTEXT SETUP FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]], found := [{ what := "it can establish the context of the MBS session", yes := false }], deed := { what := "sends MULTICAST CONTEXT SETUP FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupRequestHandlingUnsuccessfully.watch : Watch multicastContextSetupRequestHandlingUnsuccessfully where read := conduct "MULTICAST CONTEXT SETUP REQUEST"

/-! ## 8.14.7.1 General of Multicast Context Release -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev multicastContextReleaseCommandSignallingInGeneral : Rule (Signalled "Multicast Context Release") where
  sources := [⟨"38.473", "8.14.7.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"MULTICAST CONTEXT RELEASE COMMAND", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"MULTICAST CONTEXT RELEASE COMMAND", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCommandSignallingInGeneral.watch : Watch multicastContextReleaseCommandSignallingInGeneral where read := signalled "Multicast Context Release" ["MULTICAST CONTEXT RELEASE COMMAND", "MULTICAST CONTEXT RELEASE COMPLETE"]

/-! ## 8.14.7.2 Successful Operation of Multicast Context Release -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextReleaseCommandAtWork : MessageSent "MULTICAST CONTEXT RELEASE COMMAND" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }

/-- The gNB-CU sends a MULTICAST CONTEXT RELEASE COMMAND to the gNB-DU, which starts the procedure. -/
abbrev multicastContextReleaseCommandPasses : Rule (MessageSent "MULTICAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.14.7.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextReleaseCommandAtWork
  broken := { multicastContextReleaseCommandAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCommandPasses.watch : Watch multicastContextReleaseCommandPasses where read := sentAfter "MULTICAST CONTEXT RELEASE COMMAND"

/-- The rows of the rule below. -/
def multicastContextReleaseCommandHandlingRows : List Duty := [
  { deed := "releases all the resources of signalling and of user data transport that belong to the context" },
  { deed := "sends MULTICAST CONTEXT RELEASE COMPLETE" }]

/-- What the gNB-DU does, and does not do, with a MULTICAST CONTEXT RELEASE COMMAND. -/
abbrev multicastContextReleaseCommandHandling : Rule (Conduct "MULTICAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.14.7.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastContextReleaseCommandHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextReleaseCommandHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "releases all the resources of signalling and of user data transport that belong to the context" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "releases all the resources of signalling and of user data transport that belong to the context", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCommandHandling.watch : Watch multicastContextReleaseCommandHandling where read := conduct "MULTICAST CONTEXT RELEASE COMMAND"

/-! ## 8.14.8.1 General of Multicast Context Release Request -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev multicastContextReleaseRequestSignallingInGeneral : Rule (Signalled "Multicast Context Release Request") where
  sources := [⟨"38.473", "8.14.8.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"MULTICAST CONTEXT RELEASE REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"MULTICAST CONTEXT RELEASE REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseRequestSignallingInGeneral.watch : Watch multicastContextReleaseRequestSignallingInGeneral where read := signalled "Multicast Context Release Request" ["MULTICAST CONTEXT RELEASE REQUEST"]

/-! ## 8.14.8.2 Successful Operation of Multicast Context Release Request -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextReleaseRequestAtWork : MessageSent "MULTICAST CONTEXT RELEASE REQUEST" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }

/-- The gNB-DU sends a MULTICAST CONTEXT RELEASE REQUEST to the gNB-CU, which starts the procedure. -/
abbrev multicastContextReleaseRequestPasses : Rule (MessageSent "MULTICAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.14.8.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextReleaseRequestAtWork
  broken := { multicastContextReleaseRequestAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseRequestPasses.watch : Watch multicastContextReleaseRequestPasses where read := sentAfter "MULTICAST CONTEXT RELEASE REQUEST"

/-- The rows of the rule below. -/
def multicastContextReleaseRequestHandlingAdvisedRows : List Duty := [
  { deed := "starts the Multicast Context Release procedure" }]

/-- What the gNB-CU should do with a MULTICAST CONTEXT RELEASE REQUEST. -/
abbrev multicastContextReleaseRequestHandlingAdvised : Rule (Conduct "MULTICAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.14.8.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked multicastContextReleaseRequestHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextReleaseRequestHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "starts the Multicast Context Release procedure" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], deed := { what := "starts the Multicast Context Release procedure", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseRequestHandlingAdvised.watch : Watch multicastContextReleaseRequestHandlingAdvised where read := conduct "MULTICAST CONTEXT RELEASE REQUEST"

/-! ## 8.14.9.1 General of Multicast Context Modification -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev multicastContextModificationRequestSignallingInGeneral : Rule (Signalled "Multicast Context Modification") where
  sources := [⟨"38.473", "8.14.9.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"MULTICAST CONTEXT MODIFICATION REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"MULTICAST CONTEXT MODIFICATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationRequestSignallingInGeneral.watch : Watch multicastContextModificationRequestSignallingInGeneral where read := signalled "Multicast Context Modification" ["MULTICAST CONTEXT MODIFICATION REQUEST", "MULTICAST CONTEXT MODIFICATION RESPONSE", "MULTICAST CONTEXT MODIFICATION FAILURE"]

/-! ## 8.14.9.2 Successful Operation of Multicast Context Modification -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextModificationRequestAtWork : MessageSent "MULTICAST CONTEXT MODIFICATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] }

/-- The gNB-CU sends a MULTICAST CONTEXT MODIFICATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev multicastContextModificationRequestPasses : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "8.14.9.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastContextModificationRequestAtWork
  broken := { multicastContextModificationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationRequestPasses.watch : Watch multicastContextModificationRequestPasses where read := sentAfter "MULTICAST CONTEXT MODIFICATION REQUEST"

/-- The rows of the rule below. -/
def multicastContextModificationRequestHandlingRows : List Duty := [
  { deed := "performs the modifications that are asked for" },
  { deed := "sends MULTICAST CONTEXT MODIFICATION RESPONSE", when := .fact "it can perform at least one of the modifications that are asked for" },
  { deed := "sends MULTICAST CONTEXT MODIFICATION RESPONSE", when := .not (.fact "it can perform at least one of the modifications that are asked for"), yes := false },
  { ie := ["Multicast MRB To Be Setup List", "MRB ID"], deed := "sets up the resources of this MRB" },
  { ie := ["Multicast MRB To Be Modified List", "MRB ID"], deed := "updates the context and the resources of this MRB" }]

/-- What the gNB-DU does, and does not do, with a MULTICAST CONTEXT MODIFICATION REQUEST. -/
abbrev multicastContextModificationRequestHandling : Rule (Conduct "MULTICAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "8.14.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastContextModificationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextModificationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], deed := { what := "performs the modifications that are asked for" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], deed := { what := "performs the modifications that are asked for", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationRequestHandling.watch : Watch multicastContextModificationRequestHandling where read := conduct "MULTICAST CONTEXT MODIFICATION REQUEST"

/-- The rows of the rule below. -/
def multicastContextModificationResponseAccountsRows : List Accounting := [
  { each := [["MULTICAST CONTEXT MODIFICATION REQUEST", "Multicast MRB To Be Setup List", "MRB ID"]], among := [["Multicast MRB Setup List", "MRB ID"], ["Multicast MRB Failed To Be Setup List", "MRB ID"]] },
  { each := [["MULTICAST CONTEXT MODIFICATION REQUEST", "Multicast MRB To Be Modified List", "MRB ID"]], among := [["Multicast MRB Modified List", "MRB ID"], ["Multicast MRB Failed To Be Modified List", "MRB ID"]] }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextModificationResponseAtWork : MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 21]], list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]], list "Multicast MRB Modified List" [[num "MRB ID" 21]], list "Multicast MRB Failed To Be Modified List" [[num "MRB ID" 7]], group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [word "MBS Multicast Configuration not available" "not available"]]]], group "MULTICAST CONTEXT MODIFICATION REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB To Be Setup List" [[num "MRB ID" 21, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]], list "Multicast MRB To Be Modified List" [[num "MRB ID" 21]], group "Multicast CU to DU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, word "MBS Multicast Configuration Request" "query"]]]]], facts := [{ what := "the multicast context is modified" }, { what := "the gNB-DU can give information on the requested resources", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "it has done for it what the request asks", ie := ["Multicast MRB Setup List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["Multicast MRB Modified List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Multicast MRB Failed To Be Modified List", "MRB ID"], place := [1] }] }

/-- What one place of a MULTICAST CONTEXT MODIFICATION RESPONSE, or of the request before it, lists is listed in another one. -/
abbrev multicastContextModificationResponseAccounts : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ a ∈ multicastContextModificationResponseAccountsRows, a.speaks x = true
  demands x := ∀ a ∈ multicastContextModificationResponseAccountsRows, a.speaks x = true → a.fits x = true
  respected := multicastContextModificationResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 99]], list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 99]], list "Multicast MRB Modified List" [[num "MRB ID" 21]], list "Multicast MRB Failed To Be Modified List" [[num "MRB ID" 7]], group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [word "MBS Multicast Configuration not available" "not available"]]]], group "MULTICAST CONTEXT MODIFICATION REQUEST" [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB To Be Setup List" [[num "MRB ID" 21, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]], list "Multicast MRB To Be Modified List" [[num "MRB ID" 21]], group "Multicast CU to DU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, word "MBS Multicast Configuration Request" "query"]]]]], facts := [{ what := "the multicast context is modified" }, { what := "the gNB-DU can give information on the requested resources", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], place := [1] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"] }, { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information"] }, { what := "supports it", ie := ["Multicast DU to CU RRC Information"] }, { what := "it has done for it what the request asks", ie := ["Multicast MRB Setup List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["Multicast MRB Modified List", "MRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Multicast MRB Failed To Be Modified List", "MRB ID"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponseAccounts.watch : Watch multicastContextModificationResponseAccounts where read := fun l => sentAfter "MULTICAST CONTEXT MODIFICATION RESPONSE" l (earlier := ["MULTICAST CONTEXT MODIFICATION REQUEST"])

/-- The rows of the rule below. -/
def multicastContextModificationResponseTellsRows : List Telling := [
  { ie := ["Multicast MRB Setup List", "MRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], fact := "it could not do for it what the request asks" },
  { ie := ["Multicast MRB Modified List", "MRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["Multicast MRB Failed To Be Modified List", "MRB ID"], fact := "it could not do for it what the request asks" }]

/-- What the gNB-DU says by a MULTICAST CONTEXT MODIFICATION RESPONSE, or by an IE in it, is so. -/
abbrev multicastContextModificationResponseTells : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells multicastContextModificationResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells multicastContextModificationResponseTellsRows, right = true
  respected := multicastContextModificationResponseAtWork
  broken := multicastContextModificationResponseAtWork.denying "it has done for it what the request asks"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponseTells.watch : Watch multicastContextModificationResponseTells where read := sentAfter "MULTICAST CONTEXT MODIFICATION RESPONSE"

/-- The rows of the rule below. -/
def multicastContextModificationResponseHandlingRows : List Duty := [
  { ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], deed := "considers that what was asked for this MRB has failed, for the cause that goes with it" },
  { ie := ["Multicast MRB Failed To Be Modified List", "MRB ID"], deed := "considers that what was asked for this MRB has failed, for the cause that goes with it" }]

/-- What the gNB-CU does, and does not do, with a MULTICAST CONTEXT MODIFICATION RESPONSE. -/
abbrev multicastContextModificationResponseHandling : Rule (Conduct "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.9.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked multicastContextModificationResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextModificationResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]]], deed := { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", yes := false, ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponseHandling.watch : Watch multicastContextModificationResponseHandling where read := conduct "MULTICAST CONTEXT MODIFICATION RESPONSE"

/-- The rows of the rule below. -/
def multicastContextModificationResponseIncludesRows : List Inclusion := [
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], when := .both (.top (.inside "MULTICAST CONTEXT MODIFICATION REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information"], when := .both (.inside "MULTICAST CONTEXT MODIFICATION REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"])))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"], when := .both (.top (.inside "MULTICAST CONTEXT MODIFICATION REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"], when := .both (.top (.inside "MULTICAST CONTEXT MODIFICATION REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.fact "the gNB-DU can give information on the requested resources"), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], when := .both (.top (.inside "MULTICAST CONTEXT MODIFICATION REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.not (.fact "the gNB-DU can give information on the requested resources")), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information"], when := .both (.inside "MULTICAST CONTEXT MODIFICATION REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"])))) (.not (.fact "the gNB-DU can give information on the requested resources")), ifSupported := true },
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"], when := .both (.top (.inside "MULTICAST CONTEXT MODIFICATION REQUEST" (.inside "Multicast CU to DU RRC Information" (.inside "MBS Multicast Cell List" (.is "MBS Multicast Configuration Request" ["query"]))))) (.not (.fact "the gNB-DU can give information on the requested resources")), ifSupported := true }]

/-- The IEs that the gNB-DU writes in a MULTICAST CONTEXT MODIFICATION RESPONSE, or leaves out, in each case. -/
abbrev multicastContextModificationResponseIncludes : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION RESPONSE") where
  sources := [⟨"38.473", "8.14.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes multicastContextModificationResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes multicastContextModificationResponseIncludesRows, right = true
  respected := multicastContextModificationResponseAtWork
  broken := multicastContextModificationResponseAtWork.lacking [["Multicast DU to CU RRC Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationResponseIncludes.watch : Watch multicastContextModificationResponseIncludes where read := fun l => sentAfter "MULTICAST CONTEXT MODIFICATION RESPONSE" l (earlier := ["MULTICAST CONTEXT MODIFICATION REQUEST"])

/-! ## 8.14.9.3 Unsuccessful Operation of Multicast Context Modification -/

/-- The rows of the rule below. -/
def multicastContextModificationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends MULTICAST CONTEXT MODIFICATION FAILURE", when := .not (.fact "it can perform at least one of the modifications that are asked for") },
  { deed := "sends MULTICAST CONTEXT MODIFICATION FAILURE", when := .fact "it can perform at least one of the modifications that are asked for", yes := false }]

/-- What the gNB-DU does, and does not do, with a MULTICAST CONTEXT MODIFICATION REQUEST. -/
abbrev multicastContextModificationRequestHandlingUnsuccessfully : Rule (Conduct "MULTICAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "8.14.9.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastContextModificationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextModificationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], found := [{ what := "it can perform at least one of the modifications that are asked for", yes := false }], deed := { what := "sends MULTICAST CONTEXT MODIFICATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], found := [{ what := "it can perform at least one of the modifications that are asked for", yes := false }], deed := { what := "sends MULTICAST CONTEXT MODIFICATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationRequestHandlingUnsuccessfully.watch : Watch multicastContextModificationRequestHandlingUnsuccessfully where read := conduct "MULTICAST CONTEXT MODIFICATION REQUEST"

/-- The rows of the rule below.
Differs: FiveG.F1ap.broadcastContextModificationFailureTellsUnsuccessfullyRows, it is about another message or comes from another clause -/
def multicastContextModificationFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why no modification is performed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextModificationFailureAtWork : MessageSent "MULTICAST CONTEXT MODIFICATION FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7], facts := [{ what := "the modification of the multicast context has failed" }, { what := "it tells why no modification is performed", ie := ["Cause"] }] }

/-- What the gNB-DU says by a MULTICAST CONTEXT MODIFICATION FAILURE, or by an IE in it, is so. -/
abbrev multicastContextModificationFailureTellsUnsuccessfully : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION FAILURE") where
  sources := [⟨"38.473", "8.14.9.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells multicastContextModificationFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells multicastContextModificationFailureTellsUnsuccessfullyRows, right = true
  respected := multicastContextModificationFailureAtWork
  broken := multicastContextModificationFailureAtWork.denying "it tells why no modification is performed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationFailureTellsUnsuccessfully.watch : Watch multicastContextModificationFailureTellsUnsuccessfully where read := sentAfter "MULTICAST CONTEXT MODIFICATION FAILURE"

/-! ## 8.14.10.1 General of Multicast Distribution Setup -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev multicastDistributionSetupRequestSignallingInGeneral : Rule (Signalled "Multicast Distribution Setup") where
  sources := [⟨"38.473", "8.14.10.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"MULTICAST DISTRIBUTION SETUP REQUEST", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"MULTICAST DISTRIBUTION SETUP REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestSignallingInGeneral.watch : Watch multicastDistributionSetupRequestSignallingInGeneral where read := signalled "Multicast Distribution Setup" ["MULTICAST DISTRIBUTION SETUP REQUEST", "MULTICAST DISTRIBUTION SETUP RESPONSE", "MULTICAST DISTRIBUTION SETUP FAILURE"]

/-! ## 8.14.10.2 Successful Operation of Multicast Distribution Setup -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastDistributionSetupRequestAtWork : MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, group "MBS Multicast F1-U Context Descriptor" [word "MC F1-U Context usage" "ptp forwarding"], list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7, num "MRB Progress Information" 7]]], facts := [{ what := "it is the endpoint of the gNB-DU for the F1-U transport bearer", ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], place := [1] }, { what := "it is an MRB that the gNB-DU has accepted for the MBS session", ie := ["Multicast F1-U Context To Be Setup List", "MRB ID"], place := [1] }, { what := "it is the F1-U TNL information of this MRB", ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], place := [1] }, { what := "it tells whether the shared F1-U tunnels of the MRBs are for an NR CGI, for an MBS Area Session ID or for a point-to-point leg of an MRB", ie := ["MBS Multicast F1-U Context Descriptor"] }] }

/-- The gNB-DU sends a MULTICAST DISTRIBUTION SETUP REQUEST to the gNB-CU, which starts the procedure. -/
abbrev multicastDistributionSetupRequestPasses : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastDistributionSetupRequestAtWork
  broken := { multicastDistributionSetupRequestAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestPasses.watch : Watch multicastDistributionSetupRequestPasses where read := sentAfter "MULTICAST DISTRIBUTION SETUP REQUEST"

/-- The rows of the rule below. -/
def multicastDistributionSetupRequestTellsRows : List Telling := [
  { ie := ["Multicast F1-U Context To Be Setup List", "MRB ID"], fact := "it is an MRB that the gNB-DU has accepted for the MBS session" },
  { ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], fact := "it is the F1-U TNL information of this MRB" },
  { ie := ["MBS Multicast F1-U Context Descriptor"], fact := "it tells whether the shared F1-U tunnels of the MRBs are for an NR CGI, for an MBS Area Session ID or for a point-to-point leg of an MRB" }]

/-- What the gNB-DU says by a MULTICAST DISTRIBUTION SETUP REQUEST, or by an IE in it, is so. -/
abbrev multicastDistributionSetupRequestTells : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells multicastDistributionSetupRequestTellsRows ≠ []
  demands x := ∀ right ∈ x.tells multicastDistributionSetupRequestTellsRows, right = true
  respected := multicastDistributionSetupRequestAtWork
  broken := multicastDistributionSetupRequestAtWork.denying "it is an MRB that the gNB-DU has accepted for the MBS session"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestTells.watch : Watch multicastDistributionSetupRequestTells where read := sentAfter "MULTICAST DISTRIBUTION SETUP REQUEST"

/-- The rows of the rule below. -/
def multicastDistributionSetupRequestHandlingRows : List Duty := [
  { deed := "allocates the F1-U resources", when := .fact "it can provide the requested resources" },
  { deed := "sends MULTICAST DISTRIBUTION SETUP RESPONSE", when := .fact "it can provide the requested resources" },
  { deed := "sends MULTICAST DISTRIBUTION SETUP RESPONSE", when := .not (.fact "it can provide the requested resources"), yes := false },
  { ie := ["Multicast F1-U Context To Be Setup List", "MRB Progress Information"], deed := "finds with it the PDCP SN from which it starts to send the multicast data to the gNB-DU", when := .top (.inside "MBS Multicast F1-U Context Descriptor" (.is "MC F1-U Context usage" ["ptp forwarding"])), ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a MULTICAST DISTRIBUTION SETUP REQUEST. -/
abbrev multicastDistributionSetupRequestHandling : Rule (Conduct "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked multicastDistributionSetupRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastDistributionSetupRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]], found := [{ what := "it can provide the requested resources" }], deed := { what := "allocates the F1-U resources" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]], found := [{ what := "it can provide the requested resources" }], deed := { what := "allocates the F1-U resources", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestHandling.watch : Watch multicastDistributionSetupRequestHandling where read := conduct "MULTICAST DISTRIBUTION SETUP REQUEST"

/-! ## 8.14.10.3 Unsuccessful Operation of Multicast Distribution Setup -/

/-- The rows of the rule below. -/
def multicastDistributionSetupRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends MULTICAST DISTRIBUTION SETUP FAILURE", when := .not (.fact "it can provide the requested resources") },
  { deed := "sends MULTICAST DISTRIBUTION SETUP FAILURE", when := .fact "it can provide the requested resources", yes := false },
  { deed := "considers that the procedure has failed", when := .not (.fact "it can provide the requested resources") }]

/-- What the gNB-CU does, and does not do, with a MULTICAST DISTRIBUTION SETUP REQUEST. -/
abbrev multicastDistributionSetupRequestHandlingUnsuccessfully : Rule (Conduct "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.10.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked multicastDistributionSetupRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastDistributionSetupRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]], found := [{ what := "it can provide the requested resources", yes := false }], deed := { what := "sends MULTICAST DISTRIBUTION SETUP FAILURE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]], found := [{ what := "it can provide the requested resources", yes := false }], deed := { what := "sends MULTICAST DISTRIBUTION SETUP FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestHandlingUnsuccessfully.watch : Watch multicastDistributionSetupRequestHandlingUnsuccessfully where read := conduct "MULTICAST DISTRIBUTION SETUP REQUEST"

/-! ## 8.14.11.1 General of Multicast Distribution Release -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev multicastDistributionReleaseCommandSignallingInGeneral : Rule (Signalled "Multicast Distribution Release") where
  sources := [⟨"38.473", "8.14.11.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"MULTICAST DISTRIBUTION RELEASE COMMAND", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"MULTICAST DISTRIBUTION RELEASE COMMAND", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCommandSignallingInGeneral.watch : Watch multicastDistributionReleaseCommandSignallingInGeneral where read := signalled "Multicast Distribution Release" ["MULTICAST DISTRIBUTION RELEASE COMMAND", "MULTICAST DISTRIBUTION RELEASE COMPLETE"]

/-! ## 8.14.11.2 Successful Operation of Multicast Distribution Release -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastDistributionReleaseCommandAtWork : MessageSent "MULTICAST DISTRIBUTION RELEASE COMMAND" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7] }

/-- The gNB-DU sends a MULTICAST DISTRIBUTION RELEASE COMMAND to the gNB-CU, which starts the procedure. -/
abbrev multicastDistributionReleaseCommandPasses : Rule (MessageSent "MULTICAST DISTRIBUTION RELEASE COMMAND") where
  sources := [⟨"38.473", "8.14.11.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastDistributionReleaseCommandAtWork
  broken := { multicastDistributionReleaseCommandAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCommandPasses.watch : Watch multicastDistributionReleaseCommandPasses where read := sentAfter "MULTICAST DISTRIBUTION RELEASE COMMAND"

/-- The rows of the rule below. -/
def multicastDistributionReleaseCommandHandlingRows : List Duty := [
  { deed := "releases all the resources of signalling and of user data transport that belong to the context" },
  { deed := "sends MULTICAST DISTRIBUTION RELEASE COMPLETE" }]

/-- What the gNB-CU does, and does not do, with a MULTICAST DISTRIBUTION RELEASE COMMAND. -/
abbrev multicastDistributionReleaseCommandHandling : Rule (Conduct "MULTICAST DISTRIBUTION RELEASE COMMAND") where
  sources := [⟨"38.473", "8.14.11.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked multicastDistributionReleaseCommandHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastDistributionReleaseCommandHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7], deed := { what := "releases all the resources of signalling and of user data transport that belong to the context" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7], deed := { what := "releases all the resources of signalling and of user data transport that belong to the context", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCommandHandling.watch : Watch multicastDistributionReleaseCommandHandling where read := conduct "MULTICAST DISTRIBUTION RELEASE COMMAND"

/-! ## 8.14.12.1 General of Multicast Context Notification -/

/-- The messages of the procedure use the signalling of one MBS session: they name it by an identifier of the F1 interface at least. -/
abbrev multicastContextNotificationIndicationSignallingInGeneral : Rule (Signalled "Multicast Context Notification") where
  sources := [⟨"38.473", "8.14.12.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ mbsIdentifiers
  respected := ⟨"MULTICAST CONTEXT NOTIFICATION INDICATION", ["gNB-CU MBS F1AP ID"]⟩
  broken := ⟨"MULTICAST CONTEXT NOTIFICATION INDICATION", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationIndicationSignallingInGeneral.watch : Watch multicastContextNotificationIndicationSignallingInGeneral where read := signalled "Multicast Context Notification" ["MULTICAST CONTEXT NOTIFICATION INDICATION", "MULTICAST CONTEXT NOTIFICATION CONFIRM", "MULTICAST CONTEXT NOTIFICATION REFUSE"]

/-! ## 8.14.12.2 Successful Operation of Multicast Context Notification -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastContextNotificationIndicationAtWork : MessageSent "MULTICAST CONTEXT NOTIFICATION INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], facts := [{ what := "the multicast context has changed" }] }

/-- The gNB-DU sends a MULTICAST CONTEXT NOTIFICATION INDICATION to the gNB-CU, which starts the procedure. -/
abbrev multicastContextNotificationIndicationPasses : Rule (MessageSent "MULTICAST CONTEXT NOTIFICATION INDICATION") where
  sources := [⟨"38.473", "8.14.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := multicastContextNotificationIndicationAtWork
  broken := { multicastContextNotificationIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationIndicationPasses.watch : Watch multicastContextNotificationIndicationPasses where read := sentAfter "MULTICAST CONTEXT NOTIFICATION INDICATION"

/-- The rows of the rule below. -/
def multicastContextNotificationIndicationHandlingRows : List Duty := [
  { ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Notification"], deed := "puts it, for this cell, in the place of the multicast configuration information that it had received before" },
  { deed := "sends MULTICAST CONTEXT NOTIFICATION CONFIRM", when := .fact "it can execute the requested functions" },
  { deed := "sends MULTICAST CONTEXT NOTIFICATION CONFIRM", when := .not (.fact "it can execute the requested functions"), yes := false }]

/-- What the gNB-CU does, and does not do, with a MULTICAST CONTEXT NOTIFICATION INDICATION. -/
abbrev multicastContextNotificationIndicationHandling : Rule (Conduct "MULTICAST CONTEXT NOTIFICATION INDICATION") where
  sources := [⟨"38.473", "8.14.12.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked multicastContextNotificationIndicationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextNotificationIndicationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, num "MBS Multicast Configuration Notification" 7]]]], deed := { what := "puts it, for this cell, in the place of the multicast configuration information that it had received before", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Notification"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, num "MBS Multicast Configuration Notification" 7]]]], deed := { what := "puts it, for this cell, in the place of the multicast configuration information that it had received before", yes := false, ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Notification"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationIndicationHandling.watch : Watch multicastContextNotificationIndicationHandling where read := conduct "MULTICAST CONTEXT NOTIFICATION INDICATION"

/-! ## 8.14.12.3 Unsuccessful Operation of Multicast Context Notification -/

/-- The rows of the rule below. -/
def multicastContextNotificationIndicationHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends MULTICAST CONTEXT NOTIFICATION REFUSE", when := .not (.fact "it can execute the requested functions") },
  { deed := "sends MULTICAST CONTEXT NOTIFICATION REFUSE", when := .fact "it can execute the requested functions", yes := false }]

/-- What the gNB-CU does, and does not do, with a MULTICAST CONTEXT NOTIFICATION INDICATION. -/
abbrev multicastContextNotificationIndicationHandlingUnsuccessfully : Rule (Conduct "MULTICAST CONTEXT NOTIFICATION INDICATION") where
  sources := [⟨"38.473", "8.14.12.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked multicastContextNotificationIndicationHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastContextNotificationIndicationHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], found := [{ what := "it can execute the requested functions", yes := false }], deed := { what := "sends MULTICAST CONTEXT NOTIFICATION REFUSE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7], found := [{ what := "it can execute the requested functions", yes := false }], deed := { what := "sends MULTICAST CONTEXT NOTIFICATION REFUSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextNotificationIndicationHandlingUnsuccessfully.watch : Watch multicastContextNotificationIndicationHandlingUnsuccessfully where read := conduct "MULTICAST CONTEXT NOTIFICATION INDICATION"

/-! ## 8.14.13.1 General of Multicast Common Configuration -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev multicastCommonConfigurationRequestSignallingInGeneral : Rule (Signalled "Multicast Common Configuration") where
  sources := [⟨"38.473", "8.14.13.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"MULTICAST COMMON CONFIGURATION REQUEST", []⟩
  broken := ⟨"MULTICAST COMMON CONFIGURATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRequestSignallingInGeneral.watch : Watch multicastCommonConfigurationRequestSignallingInGeneral where read := signalled "Multicast Common Configuration" ["MULTICAST COMMON CONFIGURATION REQUEST", "MULTICAST COMMON CONFIGURATION RESPONSE", "MULTICAST COMMON CONFIGURATION REFUSE"]

/-! ## 8.14.13.2 Successful Operation of Multicast Common Configuration -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def multicastCommonConfigurationRequestAtWork : MessageSent "MULTICAST COMMON CONFIGURATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7] }

/-- The gNB-CU sends a MULTICAST COMMON CONFIGURATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev multicastCommonConfigurationRequestPasses : Rule (MessageSent "MULTICAST COMMON CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "8.14.13.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := multicastCommonConfigurationRequestAtWork
  broken := { multicastCommonConfigurationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRequestPasses.watch : Watch multicastCommonConfigurationRequestPasses where read := sentAfter "MULTICAST COMMON CONFIGURATION REQUEST"

/-- The rows of the rule below. -/
def multicastCommonConfigurationRequestHandlingRows : List Duty := [
  { ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List"], deed := "configures by it the resources of the MBS sessions", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a MULTICAST COMMON CONFIGURATION REQUEST. -/
abbrev multicastCommonConfigurationRequestHandling : Rule (Conduct "MULTICAST COMMON CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "8.14.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastCommonConfigurationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastCommonConfigurationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [group "Multicast CU to DU Common RRC Information" [list "Multicast Common CU2DU Cell List" [[num "NR CGI" 7, group "Multicast Common CU2DU Cell Information" []]]]], found := [{ what := "supports it", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List"] }], deed := { what := "configures by it the resources of the MBS sessions", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List"] } }
  broken := { node := "gNB-DU", ies := [group "Multicast CU to DU Common RRC Information" [list "Multicast Common CU2DU Cell List" [[num "NR CGI" 7, group "Multicast Common CU2DU Cell Information" []]]]], found := [{ what := "supports it", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List"] }], deed := { what := "configures by it the resources of the MBS sessions", yes := false, ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRequestHandling.watch : Watch multicastCommonConfigurationRequestHandling where read := conduct "MULTICAST COMMON CONFIGURATION REQUEST"

/-! ## 8.14.13.3 Unsuccessful Operation of Multicast Common Configuration -/

/-- The rows of the rule below. -/
def multicastCommonConfigurationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends MULTICAST COMMON CONFIGURATION REFUSE", when := .not (.fact "it can execute the requested functions") },
  { deed := "sends MULTICAST COMMON CONFIGURATION REFUSE", when := .fact "it can execute the requested functions", yes := false }]

/-- What the gNB-DU does, and does not do, with a MULTICAST COMMON CONFIGURATION REQUEST. -/
abbrev multicastCommonConfigurationRequestHandlingUnsuccessfully : Rule (Conduct "MULTICAST COMMON CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "8.14.13.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked multicastCommonConfigurationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked multicastCommonConfigurationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can execute the requested functions", yes := false }], deed := { what := "sends MULTICAST COMMON CONFIGURATION REFUSE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can execute the requested functions", yes := false }], deed := { what := "sends MULTICAST COMMON CONFIGURATION REFUSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRequestHandlingUnsuccessfully.watch : Watch multicastCommonConfigurationRequestHandlingUnsuccessfully where read := conduct "MULTICAST COMMON CONFIGURATION REQUEST"

end FiveG.F1ap
