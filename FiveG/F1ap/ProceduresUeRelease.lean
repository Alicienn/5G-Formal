import FiveG.F1ap.Procedures

/-! F1AP, the release of the context of a UE, and the changes that the gNB-DU asks for: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.3.2.1 General of UE Context Release Request (gNB-DU initiated) -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev ueContextReleaseRequestSignallingInGeneral : Rule (Signalled "UE Context Release Request (gNB-DU initiated)") where
  sources := [⟨"38.473", "8.3.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"UE CONTEXT RELEASE REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"UE CONTEXT RELEASE REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestSignallingInGeneral.watch : Watch ueContextReleaseRequestSignallingInGeneral where read := signalled "UE Context Release Request (gNB-DU initiated)" ["UE CONTEXT RELEASE REQUEST"]

/-! ## 8.3.2.2 Successful Operation of UE Context Release Request (gNB-DU initiated) -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextReleaseRequestAtWork : MessageSent "UE CONTEXT RELEASE REQUEST" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], facts := [{ what := "it is appropriate to the reason of the request", ie := ["Cause"] }] }

/-- The gNB-DU sends a UE CONTEXT RELEASE REQUEST to the gNB-CU, which starts the procedure. -/
abbrev ueContextReleaseRequestPasses : Rule (MessageSent "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.3.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextReleaseRequestAtWork
  broken := { ueContextReleaseRequestAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestPasses.watch : Watch ueContextReleaseRequestPasses where read := sentAfter "UE CONTEXT RELEASE REQUEST"

/-- The rows of the rule below. -/
def ueContextReleaseRequestAllowedOccasionsRows : List Occasion := [
  { when := .fact "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" }]

/-- When the gNB-DU may send a UE CONTEXT RELEASE REQUEST. -/
abbrev ueContextReleaseRequestAllowedOccasions : Rule (SendingMoment "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.3.2.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked ueContextReleaseRequestAllowedOccasionsRows ≠ []
  demands x := x.sent = true
  respected := { node := "gNB-DU", known := [{ what := "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" }], sent := true }
  broken := { node := "gNB-DU", known := [{ what := "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestAllowedOccasions.watch : Watch ueContextReleaseRequestAllowedOccasions where read := moments "UE CONTEXT RELEASE REQUEST"

/-- The rows of the rule below. -/
def ueContextReleaseRequestTellsRows : List Telling := [
  { ie := ["Cause"], fact := "it is appropriate to the reason of the request" }]

/-- What the gNB-DU says by a UE CONTEXT RELEASE REQUEST, or by an IE in it, is so. -/
abbrev ueContextReleaseRequestTells : Rule (MessageSent "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.3.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells ueContextReleaseRequestTellsRows ≠ []
  demands x := ∀ right ∈ x.tells ueContextReleaseRequestTellsRows, right = true
  respected := ueContextReleaseRequestAtWork
  broken := ueContextReleaseRequestAtWork.denying "it is appropriate to the reason of the request"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestTells.watch : Watch ueContextReleaseRequestTells where read := sentAfter "UE CONTEXT RELEASE REQUEST"

/-- The rows of the rule below. -/
def ueContextReleaseRequestHandlingRows : List Duty := [
  { ie := ["Candidate Cells To Be Cancelled List"], deed := "considers that, of what is reserved under these two UE F1AP IDs, the gNB-DU is about to release only the resources for the candidate cells of the list" },
  { ie := ["LTM Cells To Be Released List"], deed := "considers that, of what is reserved under these two UE F1AP IDs, the gNB-DU is about to release only the resources for the LTM cells of the list", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT RELEASE REQUEST. -/
abbrev ueContextReleaseRequestHandling : Rule (Conduct "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.3.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextReleaseRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextReleaseRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], deed := { what := "considers that, of what is reserved under these two UE F1AP IDs, the gNB-DU is about to release only the resources for the candidate cells of the list", ie := ["Candidate Cells To Be Cancelled List"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], deed := { what := "considers that, of what is reserved under these two UE F1AP IDs, the gNB-DU is about to release only the resources for the candidate cells of the list", yes := false, ie := ["Candidate Cells To Be Cancelled List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestHandling.watch : Watch ueContextReleaseRequestHandling where read := conduct "UE CONTEXT RELEASE REQUEST"

/-- The rows of the rule below. -/
def ueContextReleaseRequestHandlingAllowedRows : List Duty := [
  { deed := "sends UE CONTEXT RELEASE COMMAND" }]

/-- What the gNB-CU may do with a UE CONTEXT RELEASE REQUEST. -/
abbrev ueContextReleaseRequestHandlingAllowed : Rule (Conduct "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.3.2.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked ueContextReleaseRequestHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], deed := { what := "sends UE CONTEXT RELEASE COMMAND" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], deed := { what := "sends UE CONTEXT RELEASE COMMAND", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestHandlingAllowed.watch : Watch ueContextReleaseRequestHandlingAllowed where read := conduct "UE CONTEXT RELEASE REQUEST"

/-! ## 8.3.2.3 Abnormal Conditions of UE Context Release Request (gNB-DU initiated) -/

/-- The rows of the rule below. -/
def ueContextReleaseRequestHandlingAbnormallyRows : List Duty := [
  { ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], deed := "ignores this candidate cell", when := .not (.fact "the cell was prepared over the same UE-associated signalling connection") },
  { ie := ["LTM Cells To Be Released List", "LTM Cell ID"], deed := "ignores this LTM cell", when := .not (.fact "the cell was prepared over the same UE-associated signalling connection") }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT RELEASE REQUEST. -/
abbrev ueContextReleaseRequestHandlingAbnormally : Rule (Conduct "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "8.3.2.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextReleaseRequestHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextReleaseRequestHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], found := [{ what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] }], deed := { what := "ignores this candidate cell", ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], found := [{ what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] }], deed := { what := "ignores this candidate cell", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestHandlingAbnormally.watch : Watch ueContextReleaseRequestHandlingAbnormally where read := conduct "UE CONTEXT RELEASE REQUEST"

/-! ## 8.3.3.1 General of UE Context Release (gNB-CU initiated) -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev ueContextReleaseCommandSignallingInGeneral : Rule (Signalled "UE Context Release (gNB-CU initiated)") where
  sources := [⟨"38.473", "8.3.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"UE CONTEXT RELEASE COMMAND", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"UE CONTEXT RELEASE COMMAND", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandSignallingInGeneral.watch : Watch ueContextReleaseCommandSignallingInGeneral where read := signalled "UE Context Release (gNB-CU initiated)" ["UE CONTEXT RELEASE COMMAND", "UE CONTEXT RELEASE COMPLETE"]

/-! ## 8.3.3.2 Successful Operation of UE Context Release (gNB-CU initiated) -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextReleaseCommandAtWork : MessageSent "UE CONTEXT RELEASE COMMAND" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Cause" [group "Radio Network Layer" [word "Radio Network Layer Cause" "UE rejection"]], group "RRC-Container" [group "DL-DCCH-Message" []], num "SRB ID" 7, num "old gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true", word "RRC Delivery Status Request" "true"], facts := [{ what := "an RRCReestablishmentRequest is not accepted" }, { what := "duplication is configured for the UE" }, { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] }, { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] }, { what := "the gNB-CU rejects the access of the UE", ie := ["Cause", "Radio Network Layer", "Radio Network Layer Cause"] }] }

/-- The gNB-CU sends a UE CONTEXT RELEASE COMMAND to the gNB-DU, which starts the procedure. -/
abbrev ueContextReleaseCommandPasses : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.3.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := ueContextReleaseCommandAtWork
  broken := { ueContextReleaseCommandAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandPasses.watch : Watch ueContextReleaseCommandPasses where read := sentAfter "UE CONTEXT RELEASE COMMAND"

/-- The rows of the rule below.
Differs: FiveG.F1ap.ueContextReleaseRequestAllowedOccasionsRows, it is about another message or comes from another clause -/
def ueContextReleaseCommandAllowedOccasionsRows : List Occasion := [
  { when := .fact "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" }]

/-- When the gNB-CU may send a UE CONTEXT RELEASE COMMAND. -/
abbrev ueContextReleaseCommandAllowedOccasions : Rule (SendingMoment "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.3.3.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked ueContextReleaseCommandAllowedOccasionsRows ≠ []
  demands x := x.sent = true
  respected := { node := "gNB-CU", known := [{ what := "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" }], sent := true }
  broken := { node := "gNB-CU", known := [{ what := "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandAllowedOccasions.watch : Watch ueContextReleaseCommandAllowedOccasions where read := moments "UE CONTEXT RELEASE COMMAND"

/-- The rows of the rule below. -/
def ueContextReleaseCommandOccasionsRows : List Occasion := [
  { when := .fact "the gNB-CU rejects the access of the UE" }]

/-- When the gNB-CU sends a UE CONTEXT RELEASE COMMAND, and when it does not. -/
abbrev ueContextReleaseCommandOccasions : Rule (SendingMoment "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.3.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextReleaseCommandOccasionsRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextReleaseCommandOccasionsRows, x.sent = yes
  respected := { node := "gNB-CU", known := [{ what := "the gNB-CU rejects the access of the UE" }], sent := true }
  broken := { node := "gNB-CU", known := [{ what := "the gNB-CU rejects the access of the UE" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandOccasions.watch : Watch ueContextReleaseCommandOccasions where read := moments "UE CONTEXT RELEASE COMMAND"

/-- The rows of the rule below. -/
def ueContextReleaseCommandValuesRows : List Content := [
  { ie := ["Cause", "Radio Network Layer", "Radio Network Layer Cause"], held := .oneOf [.word "UE rejection"], when := .fact "the gNB-CU rejects the access of the UE" }]

/-- The values that the gNB-CU gives to IEs of a UE CONTEXT RELEASE COMMAND. -/
abbrev ueContextReleaseCommandValues : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.3.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ueContextReleaseCommandValuesRows, c.cases x ≠ []
  demands x := x.misfilled ueContextReleaseCommandValuesRows = []
  respected := ueContextReleaseCommandAtWork
  broken := { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Cause" [group "Radio Network Layer" [word "Radio Network Layer Cause" "another value"]], group "RRC-Container" [group "DL-DCCH-Message" []], num "SRB ID" 7, num "old gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true", word "RRC Delivery Status Request" "true"], facts := [{ what := "an RRCReestablishmentRequest is not accepted" }, { what := "duplication is configured for the UE" }, { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] }, { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] }, { what := "the gNB-CU rejects the access of the UE", ie := ["Cause", "Radio Network Layer", "Radio Network Layer Cause"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandValues.watch : Watch ueContextReleaseCommandValues where read := sentAfter "UE CONTEXT RELEASE COMMAND"

/-- The rows of the rule below. -/
def ueContextReleaseCommandHandlingRows : List Duty := [
  { deed := "releases all the resources for signalling and for user data that go with the context", when := .both (.not (.has "Candidate Cells To Be Cancelled List")) (.not (.has "LTM Cells To Be Released List")) },
  { deed := "sends UE CONTEXT RELEASE COMPLETE" },
  { ie := ["CG-SDT Kept Indicator"], deed := "considers that the UE goes to RRC_INACTIVE with a configuration of CG-SDT", when := .is "CG-SDT Kept Indicator" ["true"], ifSupported := true },
  { ie := ["CG-SDT Kept Indicator"], deed := "stores, while it releases the context, the configured CG-SDT resources, the C-RNTI, the CG-SDT-CS-RNTI, and the RLC configurations and the F1-U connections of the SDT bearers", when := .is "CG-SDT Kept Indicator" ["true"], ifSupported := true },
  { ie := ["old gNB-DU UE F1AP ID"], deed := "releases also the context of the UE that has this old ID" },
  { ie := ["RRC-Container"], deed := "sends what it holds to the UE over the SRB that the SRB ID names" },
  { ie := ["Execute Duplication"], deed := "duplicates the RRC-Container for its SRB, over CA or over the multi-path relay", when := .fact "duplication is configured" },
  { ie := ["Candidate Cells To Be Cancelled List"], deed := "considers that the gNB-CU cancels, under these two UE F1AP IDs, only the conditional handover, the conditional addition or change of PSCell or the subsequent CPAC for the cells of the list" },
  { ie := ["Positioning Context Reservation Indication"], deed := "releases the positioning context of the UE with its SRS configuration", yes := false },
  { ie := ["LTM Cells To Be Released List"], deed := "considers that the gNB-CU cancels, under these two UE F1AP IDs, only the LTM cells of the list", ifSupported := true },
  { ie := ["DL LBT Failure Information Request"], deed := "considers that the gNB-CU asks for information on DL LBT failures to analyse the MRO events of the UE, and acts as TS 38.401 says", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a UE CONTEXT RELEASE COMMAND. -/
abbrev ueContextReleaseCommandHandling : Rule (Conduct "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.3.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked ueContextReleaseCommandHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextReleaseCommandHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], deed := { what := "releases all the resources for signalling and for user data that go with the context" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], deed := { what := "releases all the resources for signalling and for user data that go with the context", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandHandling.watch : Watch ueContextReleaseCommandHandling where read := conduct "UE CONTEXT RELEASE COMMAND"

/-- The rows of the rule below. -/
def ueContextReleaseCompleteHandlingRows : List Duty := [
  { ie := ["Recommended SSBs for Paging List"], deed := "stores it", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT RELEASE COMPLETE. -/
abbrev ueContextReleaseCompleteHandling : Rule (Conduct "UE CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "8.3.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextReleaseCompleteHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextReleaseCompleteHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Recommended SSBs for Paging List" 7], found := [{ what := "supports it", ie := ["Recommended SSBs for Paging List"] }], deed := { what := "stores it", ie := ["Recommended SSBs for Paging List"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Recommended SSBs for Paging List" 7], found := [{ what := "supports it", ie := ["Recommended SSBs for Paging List"] }], deed := { what := "stores it", yes := false, ie := ["Recommended SSBs for Paging List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCompleteHandling.watch : Watch ueContextReleaseCompleteHandling where read := conduct "UE CONTEXT RELEASE COMPLETE"

/-- The rows of the rule below. -/
def ueContextReleaseCompleteHandlingAllowedRows : List Duty := [
  { ie := ["Recommended SSBs for Paging List"], deed := "uses it to help a later paging" }]

/-- What the gNB-CU may do with a UE CONTEXT RELEASE COMPLETE. -/
abbrev ueContextReleaseCompleteHandlingAllowed : Rule (Conduct "UE CONTEXT RELEASE COMPLETE") where
  sources := [⟨"38.473", "8.3.3.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked ueContextReleaseCompleteHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Recommended SSBs for Paging List" 7], deed := { what := "uses it to help a later paging", ie := ["Recommended SSBs for Paging List"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Recommended SSBs for Paging List" 7], deed := { what := "uses it to help a later paging", yes := false, ie := ["Recommended SSBs for Paging List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCompleteHandlingAllowed.watch : Watch ueContextReleaseCompleteHandlingAllowed where read := conduct "UE CONTEXT RELEASE COMPLETE"

/-! ## 8.3.3.4 Abnormal Conditions of UE Context Release (gNB-CU initiated) -/

/-- The rows of the rule below.
Differs: FiveG.F1ap.ueContextReleaseRequestHandlingAbnormallyRows, it is about another message or comes from another clause -/
def ueContextReleaseCommandHandlingAbnormallyRows : List Duty := [
  { ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], deed := "ignores this candidate cell", when := .not (.fact "the cell was prepared over the same UE-associated signalling connection") },
  { ie := ["LTM Cells To Be Released List", "LTM Cell ID"], deed := "ignores this LTM cell", when := .not (.fact "the cell was prepared over the same UE-associated signalling connection") }]

/-- What the gNB-DU does, and does not do, with a UE CONTEXT RELEASE COMMAND. -/
abbrev ueContextReleaseCommandHandlingAbnormally : Rule (Conduct "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "8.3.3.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked ueContextReleaseCommandHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextReleaseCommandHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], found := [{ what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] }], deed := { what := "ignores this candidate cell", ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], found := [{ what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] }], deed := { what := "ignores this candidate cell", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandHandlingAbnormally.watch : Watch ueContextReleaseCommandHandlingAbnormally where read := conduct "UE CONTEXT RELEASE COMMAND"

/-! ## 8.3.5.1 General of UE Context Modification Required (gNB-DU initiated) -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev ueContextModificationRequiredSignallingInGeneral : Rule (Signalled "UE Context Modification Required (gNB-DU initiated)") where
  sources := [⟨"38.473", "8.3.5.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"UE CONTEXT MODIFICATION REQUIRED", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"UE CONTEXT MODIFICATION REQUIRED", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredSignallingInGeneral.watch : Watch ueContextModificationRequiredSignallingInGeneral where read := signalled "UE Context Modification Required (gNB-DU initiated)" ["UE CONTEXT MODIFICATION REQUIRED", "UE CONTEXT MODIFICATION CONFIRM", "UE CONTEXT MODIFICATION REFUSE"]

/-! ## 8.3.5.2 Successful Operation of UE Context Modification Required (gNB-DU initiated) -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextModificationRequiredAtWork : MessageSent "UE CONTEXT MODIFICATION REQUIRED" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Required to Be Modified List" [[num "DRB ID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], num "RLC Status" 7, list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], num "Cause" 7, list "PC5 RLC Channel Required to be Modified List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "PC5 RLC Channel Required to be Released List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "UE Multicast MRB Required to Be Modified List" [[num "MRB ID" 7, word "MRB type reconfiguration" "true", num "MRB Reconfigured RLC mode" 7]], list "LTM Configurations to Modify List" [[num "Candidate Cell ID" 7, group "TCI States Configurations List" [group "LTM-TCI-Info" []]]]], facts := [{ what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" }, { what := "this is the EN-DC case" }, { what := "this is the NGEN-DC or the NE-DC case" }, { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], place := [1, 1] }, { what := "the RLC has been re-established at the gNB-DU", ie := ["DRB Required to Be Modified List", "RLC Status"], place := [1] }, { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] }, { what := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication", ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], place := [1] }, { what := "the F1AP IDs are those of a U2N Relay UE", ie := ["PC5 RLC Channel Required to be Modified List", "Remote UE Local ID"], place := [1] }, { what := "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE", ie := ["PC5 RLC Channel Required to be Modified List", "Remote UE Local ID"], place := [1] }, { what := "the F1AP IDs are those of a U2N Relay UE", ie := ["PC5 RLC Channel Required to be Released List", "Remote UE Local ID"], place := [1] }, { what := "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE", ie := ["PC5 RLC Channel Required to be Released List", "Remote UE Local ID"], place := [1] }] }

/-- The gNB-DU sends a UE CONTEXT MODIFICATION REQUIRED to the gNB-CU, which starts the procedure. -/
abbrev ueContextModificationRequiredPasses : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "8.3.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueContextModificationRequiredAtWork
  broken := { ueContextModificationRequiredAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredPasses.watch : Watch ueContextModificationRequiredPasses where read := sentAfter "UE CONTEXT MODIFICATION REQUIRED"

/-- The rows of the rule below. -/
def ueContextModificationRequiredHandlingRows : List Duty := [
  { deed := "sends UE CONTEXT MODIFICATION CONFIRM", when := .fact "it can perform at least one of the changes that are asked for" },
  { deed := "sends UE CONTEXT MODIFICATION CONFIRM", when := .not (.fact "it can perform at least one of the changes that are asked for"), yes := false },
  { ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List"], deed := "uses them, with the UL UP TNL Information of its answer, for the packet duplication by CA inside the gNB-DU or by multi-path relay, as in TS 38.470", when := .fact "the list has two items" },
  { ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List"], deed := "takes the tunnel of the first item for the primary path", when := .fact "the list has two items" },
  { ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List"], deed := "uses them, with those of its answer, for the packet duplication by CA inside the gNB-DU or by multi-path relay, as in TS 38.470", ifSupported := true },
  { ie := ["Resource Coordination Transfer Container"], deed := "transfers it transparently, to coordinate the resources as in TS 36.423 and TS 38.423" },
  { ie := ["DU To CU RRC Information"], deed := "performs an RRC Reconfiguration, as in TS 38.331" },
  { ie := ["DU To CU RRC Information", "CellGroupConfig"], deed := "passes it to the UE as it is, as in TS 38.331" },
  { ie := ["DU To CU RRC Information", "ServCellInfoList"], deed := "takes it into account to generate what it puts in CG-Config or CG-ConfigInfo, as in TS 38.331" },
  { ie := ["DRB Required to Be Modified List", "RLC Status"], deed := "assumes that the gNB-DU has established RLC again" },
  { ie := ["Candidate Cells To Be Cancelled List"], deed := "considers that, of what is reserved under these two UE F1AP IDs, the gNB-DU is about to release only the resources for the candidate cells of the list" },
  { ie := ["UE Multicast MRB Required to Be Modified List", "MRB Reconfigured RLC mode"], deed := "takes it into account to reconfigure the UE, and to decide whether it asks for a PDCP status report, as in TS 38.300", when := .is "MRB type reconfiguration" ["true"] },
  { ie := ["UE Multicast MRB Required to Be Modified List", "Multicast F1-U Context Reference CU"], deed := "puts it in the place of what it had, and takes it into account when it retrieves the progress of the MRB", ifSupported := true },
  { ie := ["LTM Cells To Be Released List"], deed := "considers that the gNB-DU is about to release the configured candidate cells of the list", ifSupported := true },
  { ie := ["LTM Configurations to Modify List"], deed := "puts what it gives in the place of the LTM configurations that it had received, and acts on it as TS 38.401 says", ifSupported := true },
  { ie := ["LTM Configurations to Modify List", "Early Sync Information Release"], deed := "considers that the early synchronisation resources of this candidate cell that were allocated for the entity that the item names are released", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT MODIFICATION REQUIRED. -/
abbrev ueContextModificationRequiredHandling : Rule (Conduct "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "8.3.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextModificationRequiredHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextModificationRequiredHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], found := [{ what := "it can perform at least one of the changes that are asked for" }], deed := { what := "sends UE CONTEXT MODIFICATION CONFIRM" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], found := [{ what := "it can perform at least one of the changes that are asked for" }], deed := { what := "sends UE CONTEXT MODIFICATION CONFIRM", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredHandling.watch : Watch ueContextModificationRequiredHandling where read := conduct "UE CONTEXT MODIFICATION REQUIRED"

/-- The rows of the rule below. -/
def ueContextModificationRequiredHandlingAllowedRows : List Duty := [
  { ie := ["DRB Required to Be Modified List", "RLC Status"], deed := "triggers a PDCP data recovery" }]

/-- What the gNB-CU may do with a UE CONTEXT MODIFICATION REQUIRED. -/
abbrev ueContextModificationRequiredHandlingAllowed : Rule (Conduct "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "8.3.5.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked ueContextModificationRequiredHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Required to Be Modified List" [[num "DRB ID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], num "RLC Status" 7]], num "Cause" 7], deed := { what := "triggers a PDCP data recovery", ie := ["DRB Required to Be Modified List", "RLC Status"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Required to Be Modified List" [[num "DRB ID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], num "RLC Status" 7]], num "Cause" 7], deed := { what := "triggers a PDCP data recovery", yes := false, ie := ["DRB Required to Be Modified List", "RLC Status"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredHandlingAllowed.watch : Watch ueContextModificationRequiredHandlingAllowed where read := conduct "UE CONTEXT MODIFICATION REQUIRED"

/-- The rows of the rule below. -/
def ueContextModificationRequiredIncludesRows : List Inclusion := [
  { ie := ["PC5 RLC Channel Required to be Modified List", "Remote UE Local ID"], when := .both (.fact "the F1AP IDs are those of a U2N Relay UE") (.fact "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE") },
  { ie := ["PC5 RLC Channel Required to be Released List", "Remote UE Local ID"], when := .both (.fact "the F1AP IDs are those of a U2N Relay UE") (.fact "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE") }]

/-- The IEs that the gNB-DU writes in a UE CONTEXT MODIFICATION REQUIRED, or leaves out, in each case. -/
abbrev ueContextModificationRequiredIncludes : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "8.3.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes ueContextModificationRequiredIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes ueContextModificationRequiredIncludesRows, right = true
  respected := ueContextModificationRequiredAtWork
  broken := ueContextModificationRequiredAtWork.lacking [["PC5 RLC Channel Required to be Modified List", "Remote UE Local ID"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredIncludes.watch : Watch ueContextModificationRequiredIncludes where read := sentAfter "UE CONTEXT MODIFICATION REQUIRED"

/-- The rows of the rule below. -/
def ueContextModificationConfirmTellsRows : List Telling := [
  { ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], fact := "the list has two items", when := .fact "the request has two DL UP TNL Information for this DRB, which had already the duplication by CA or by multi-path relay" },
  { ie := ["DRB Modified List"], fact := "the item of the DRB has one or two Additional PDCP Duplication UP TNL Information", when := .fact "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, which had already the duplication, and the gNB-CU supports it" },
  { ie := ["Resource Coordination Transfer Container"], fact := "it is what the gNB-CU has received, passed on as it came" },
  { ie := ["UE Multicast MRB Confirmed to Be Modified List"], fact := "the item of this MRB has the MBS PTP Retransmission Tunnel Required", when := .fact "the request has for an MRB the MRB type reconfiguration \"true\"" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextModificationConfirmAtWork : MessageSent "UE CONTEXT MODIFICATION CONFIRM" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "MeNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Modified List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7, num "DRB Mapping Info" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7]]]], group "RRC-Container" [group "DL-DCCH-Message" []], word "Execute Duplication" "true", list "PC5 RLC Channel Modified List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "UE Multicast MRB Confirmed to Be Modified List" [[num "MRB ID" 7]]], facts := [{ what := "duplication is configured for the UE" }, { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" }, { what := "this is the EN-DC case" }, { what := "this is the NGEN-DC or the NE-DC case" }, { what := "the modification was successful" }, { what := "these DRBs are modified", ie := ["DRB Modified List"] }, { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], place := [1, 1] }, { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] }, { what := "the gNB-CU has received the MeNB Resource Coordination Information of TS 36.423", ie := ["Resource Coordination Transfer Container"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Resource Coordination Transfer Container"] }, { what := "the gNB-CU has received the MR-DC Resource Coordination Information of TS 38.423", ie := ["Resource Coordination Transfer Container"] }, { what := "the F1AP IDs are those of a U2N Relay UE", ie := ["PC5 RLC Channel Modified List", "Remote UE Local ID"], place := [1] }, { what := "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE", ie := ["PC5 RLC Channel Modified List", "Remote UE Local ID"], place := [1] }, { what := "the request has two DL UP TNL Information for this DRB, which had already the duplication by CA or by multi-path relay", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] }, { what := "the list has two items", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] }, { what := "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, which had already the duplication, and the gNB-CU supports it", ie := ["DRB Modified List"] }, { what := "the item of the DRB has one or two Additional PDCP Duplication UP TNL Information", ie := ["DRB Modified List"] }, { what := "it is what the gNB-CU has received, passed on as it came", ie := ["Resource Coordination Transfer Container"] }, { what := "the request has for an MRB the MRB type reconfiguration \"true\"", ie := ["UE Multicast MRB Confirmed to Be Modified List"] }, { what := "the item of this MRB has the MBS PTP Retransmission Tunnel Required", ie := ["UE Multicast MRB Confirmed to Be Modified List"] }] }

/-- What the gNB-CU says by a UE CONTEXT MODIFICATION CONFIRM, or by an IE in it, is so. -/
abbrev ueContextModificationConfirmTells : Rule (MessageSent "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "8.3.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells ueContextModificationConfirmTellsRows ≠ []
  demands x := ∀ right ∈ x.tells ueContextModificationConfirmTellsRows, right = true
  respected := ueContextModificationConfirmAtWork
  broken := ueContextModificationConfirmAtWork.denying "the list has two items"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmTells.watch : Watch ueContextModificationConfirmTells where read := sentAfter "UE CONTEXT MODIFICATION CONFIRM"

/-- The rows of the rule below. -/
def ueContextModificationConfirmHandlingRows : List Duty := [
  { ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], deed := "uses them, with the DL UP TNL Information of its request, for the packet duplication by CA inside the gNB-DU or by multi-path relay, as in TS 38.470", when := .fact "the list has two items" },
  { ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], deed := "takes the tunnel of the first item for the primary path", when := .fact "the list has two items" },
  { ie := ["DRB Modified List", "Additional PDCP Duplication TNL List"], deed := "uses them, with those of its request, for the packet duplication by CA inside the gNB-DU or by multi-path relay, as in TS 38.470", ifSupported := true },
  { ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "BH Information"], deed := "sends the GTP-U packets concerned to the IAB-donor with this BAP Routing ID and over this BH RLC channel, as in TS 38.340", ifSupported := true },
  { ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "BH Information"], deed := "sends the GTP-U packets concerned to the IAB-donor with this BAP Routing ID and over this BH RLC channel, as in TS 38.340", ifSupported := true },
  { ie := ["Resource Coordination Transfer Information"], deed := "uses it to coordinate the resources", ifSupported := true },
  { ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information"], deed := "stores it in the place of what it had received for the same E-UTRA cell, and uses it to coordinate the resources", when := .not (.fact "the interface is one of the NG-RAN, not of an en-gNB") },
  { ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information", "E-UTRA PRACH Configuration"], deed := "ignores it", when := .both (.not (.fact "the interface is one of the NG-RAN, not of an en-gNB")) (.is "Ignore PRACH Configuration" ["true"]) },
  { ie := ["Resource Coordination Transfer Container"], deed := "uses it to receive the MeNB Resource Coordination Information at the gNB that is the secondary node, as in TS 36.423", when := .not (.fact "the interface is one of the NG-RAN, not of an en-gNB") },
  { ie := ["Resource Coordination Transfer Container"], deed := "uses it to receive the MR-DC Resource Coordination Information at the gNB, as in TS 38.423", when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Execute Duplication"], deed := "duplicates the RRC-Container for its SRB, over CA or over the multi-path relay", when := .fact "duplication is configured" },
  { ie := ["UE Multicast MRB Confirmed to Be Modified List", "MBS PTP Retransmission Tunnel Required"], deed := "triggers the Multicast Distribution Setup procedure to set up the F1-U resources that are asked for", when := .fact "it applies", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a UE CONTEXT MODIFICATION CONFIRM. -/
abbrev ueContextModificationConfirmHandling : Rule (Conduct "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "8.3.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked ueContextModificationConfirmHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextModificationConfirmHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Modified List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]]]]], found := [{ what := "the list has two items", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] }], deed := { what := "uses them, with the DL UP TNL Information of its request, for the packet duplication by CA inside the gNB-DU or by multi-path relay, as in TS 38.470", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Modified List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]]]]], found := [{ what := "the list has two items", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] }], deed := { what := "uses them, with the DL UP TNL Information of its request, for the packet duplication by CA inside the gNB-DU or by multi-path relay, as in TS 38.470", yes := false, ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmHandling.watch : Watch ueContextModificationConfirmHandling where read := conduct "UE CONTEXT MODIFICATION CONFIRM"

/-- The rows of the rule below. -/
def ueContextModificationConfirmIncludesRows : List Inclusion := [
  { ie := ["Resource Coordination Transfer Container"], when := .both (.not (.fact "the interface is one of the NG-RAN, not of an en-gNB")) (.fact "the gNB-CU has received the MeNB Resource Coordination Information of TS 36.423") },
  { ie := ["Resource Coordination Transfer Container"], when := .both (.fact "the interface is one of the NG-RAN, not of an en-gNB") (.fact "the gNB-CU has received the MR-DC Resource Coordination Information of TS 38.423") },
  { ie := ["PC5 RLC Channel Modified List", "Remote UE Local ID"], when := .both (.fact "the F1AP IDs are those of a U2N Relay UE") (.fact "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE") }]

/-- The IEs that the gNB-CU writes in a UE CONTEXT MODIFICATION CONFIRM, or leaves out, in each case. -/
abbrev ueContextModificationConfirmIncludes : Rule (MessageSent "UE CONTEXT MODIFICATION CONFIRM") where
  sources := [⟨"38.473", "8.3.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes ueContextModificationConfirmIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes ueContextModificationConfirmIncludesRows, right = true
  respected := ueContextModificationConfirmAtWork
  broken := ueContextModificationConfirmAtWork.lacking [["Resource Coordination Transfer Container"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationConfirmIncludes.watch : Watch ueContextModificationConfirmIncludes where read := sentAfter "UE CONTEXT MODIFICATION CONFIRM"

/-! ## 8.3.5.2A Unsuccessful Operation of UE Context Modification Required (gNB-DU initiated) -/

/-- The rows of the rule below. -/
def ueContextModificationRequiredHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends UE CONTEXT MODIFICATION REFUSE", when := .not (.fact "it can perform at least one of the changes that are asked for") },
  { deed := "sends UE CONTEXT MODIFICATION REFUSE", when := .fact "it can perform at least one of the changes that are asked for", yes := false }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT MODIFICATION REQUIRED. -/
abbrev ueContextModificationRequiredHandlingUnsuccessfully : Rule (Conduct "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "8.3.5.2A"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextModificationRequiredHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextModificationRequiredHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], found := [{ what := "it can perform at least one of the changes that are asked for", yes := false }], deed := { what := "sends UE CONTEXT MODIFICATION REFUSE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], found := [{ what := "it can perform at least one of the changes that are asked for", yes := false }], deed := { what := "sends UE CONTEXT MODIFICATION REFUSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredHandlingUnsuccessfully.watch : Watch ueContextModificationRequiredHandlingUnsuccessfully where read := conduct "UE CONTEXT MODIFICATION REQUIRED"

/-- The rows of the rule below. -/
def ueContextModificationRefuseTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why none of the changes is performed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextModificationRefuseAtWork : MessageSent "UE CONTEXT MODIFICATION REFUSE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], facts := [{ what := "the modification of the UE context was unsuccessful" }, { what := "it tells why none of the changes is performed", ie := ["Cause"] }] }

/-- What the gNB-CU says by a UE CONTEXT MODIFICATION REFUSE, or by an IE in it, is so. -/
abbrev ueContextModificationRefuseTellsUnsuccessfully : Rule (MessageSent "UE CONTEXT MODIFICATION REFUSE") where
  sources := [⟨"38.473", "8.3.5.2A"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells ueContextModificationRefuseTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells ueContextModificationRefuseTellsUnsuccessfullyRows, right = true
  respected := ueContextModificationRefuseAtWork
  broken := ueContextModificationRefuseAtWork.denying "it tells why none of the changes is performed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRefuseTellsUnsuccessfully.watch : Watch ueContextModificationRefuseTellsUnsuccessfully where read := sentAfter "UE CONTEXT MODIFICATION REFUSE"

/-! ## 8.3.5.3 Abnormal Conditions of UE Context Modification Required (gNB-DU initiated) -/

/-- The rows of the rule below.
Differs: FiveG.F1ap.ueContextReleaseRequestHandlingAbnormallyRows, FiveG.F1ap.ueContextReleaseCommandHandlingAbnormallyRows, it is about another message or comes from another clause -/
def ueContextModificationRequiredHandlingAbnormallyRows : List Duty := [
  { ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], deed := "ignores this candidate cell", when := .not (.fact "the cell was prepared over the same UE-associated signalling connection") },
  { ie := ["LTM Cells To Be Released List", "LTM Cell ID"], deed := "ignores this LTM cell", when := .not (.fact "the cell was prepared over the same UE-associated signalling connection") }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT MODIFICATION REQUIRED. -/
abbrev ueContextModificationRequiredHandlingAbnormally : Rule (Conduct "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "8.3.5.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextModificationRequiredHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextModificationRequiredHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], found := [{ what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] }], deed := { what := "ignores this candidate cell", ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]], found := [{ what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] }], deed := { what := "ignores this candidate cell", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredHandlingAbnormally.watch : Watch ueContextModificationRequiredHandlingAbnormally where read := conduct "UE CONTEXT MODIFICATION REQUIRED"

end FiveG.F1ap
