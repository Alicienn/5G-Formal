import FiveG.F1ap.Procedures

/-! F1AP, the transfer of RRC messages and the trace: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.4.1.1 General of Initial UL RRC Message Transfer -/

/-- The rows of the rule below. -/
def initialUlRrcMessageTransferTellsInGeneralRows : List Telling := [
  { fact := "it goes over the signalling that is associated with no UE" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def initialUlRrcMessageTransferAtWork : MessageSent "INITIAL UL RRC MESSAGE TRANSFER" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, group "RRC-Container" [group "UL-CCCH-Message" []], group "DU to CU RRC Container" [group "CellGroupConfig" []], num "Transaction ID" 7, group "RRC-Container-RRCSetupComplete" [group "UL-DCCH-Message" []]], facts := [{ what := "this is the cell where the UE is, by its NG-RAN Cell Global Identifier", ie := ["NR CGI"] }, { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] }, { what := "it has at least the configuration of SRB1, and no ReconfigurationWithSync", ie := ["DU to CU RRC Container"] }, { what := "the UL-DCCH-Message in it includes an RRCSetupComplete message", ie := ["RRC-Container-RRCSetupComplete"] }, { what := "the gNB-DU can serve the UE", ie := ["DU to CU RRC Container"] }, { what := "it goes over the signalling that is associated with no UE" }, { what := "its CellGroupConfig has the field ReconfigurationWithSync", yes := false, ie := ["DU to CU RRC Container"] }] }

/-- What the gNB-DU says by a INITIAL UL RRC MESSAGE TRANSFER, or by an IE in it, is so. -/
abbrev initialUlRrcMessageTransferTellsInGeneral : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.1.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells initialUlRrcMessageTransferTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells initialUlRrcMessageTransferTellsInGeneralRows, right = true
  respected := initialUlRrcMessageTransferAtWork
  broken := initialUlRrcMessageTransferAtWork.denying "it goes over the signalling that is associated with no UE"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferTellsInGeneral.watch : Watch initialUlRrcMessageTransferTellsInGeneral where read := sentAfter "INITIAL UL RRC MESSAGE TRANSFER"

/-! ## 8.4.1.2 Successful operation of Initial UL RRC Message Transfer -/

/-- The gNB-DU sends a INITIAL UL RRC MESSAGE TRANSFER to the gNB-CU, which starts the procedure. -/
abbrev initialUlRrcMessageTransferPasses : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := initialUlRrcMessageTransferAtWork
  broken := { initialUlRrcMessageTransferAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferPasses.watch : Watch initialUlRrcMessageTransferPasses where read := sentAfter "INITIAL UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def initialUlRrcMessageTransferHandlingRows : List Duty := [
  { deed := "establishes with the gNB-DU the UE-associated logical F1-connection as part of the procedure" },
  { deed := "configures the UE as TS 38.331 says", when := .either (.has "DU to CU RRC Container") (.inside "Sidelink Relay Configuration" (.has "Sidelink Configuration Container")) },
  { ie := ["SUL Access Indication"], deed := "considers that the UE has made its access on the SUL carrier" },
  { ie := ["RAN UE ID"], deed := "stores it and uses it as TS 38.401 says", ifSupported := true },
  { ie := ["RRC-Container-RRCSetupComplete"], deed := "takes it into account as TS 38.401 says" },
  { ie := ["NR RedCap UE Indication"], deed := "considers that the UE is a RedCap UE", ifSupported := true },
  { ie := ["NR eRedCap UE Indication"], deed := "considers that the UE is an eRedCap UE", ifSupported := true },
  { ie := ["SDT Information"], deed := "considers that the UE makes its access for SDT, as TS 38.300 defines it", ifSupported := true },
  { ie := ["Sidelink Relay Configuration"], deed := "considers that the UE is the NR ProSe Layer-2 U2N Remote UE that the Remote UE Local ID names, connected to the U2N Relay UE that the gNB-DU UE F1AP ID of Relay UE names", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a INITIAL UL RRC MESSAGE TRANSFER. -/
abbrev initialUlRrcMessageTransferHandling : Rule (Conduct "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked initialUlRrcMessageTransferHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked initialUlRrcMessageTransferHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7], deed := { what := "establishes with the gNB-DU the UE-associated logical F1-connection as part of the procedure" } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7], deed := { what := "establishes with the gNB-DU the UE-associated logical F1-connection as part of the procedure", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferHandling.watch : Watch initialUlRrcMessageTransferHandling where read := conduct "INITIAL UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def initialUlRrcMessageTransferHandlingAdvisedRows : List Duty := [
  { deed := "rejects the UE, as one that the gNB-DU cannot serve", when := .both (.not (.has "DU to CU RRC Container")) (.not (.inside "Sidelink Relay Configuration" (.has "Sidelink Configuration Container"))) }]

/-- What the gNB-CU should do with a INITIAL UL RRC MESSAGE TRANSFER. -/
abbrev initialUlRrcMessageTransferHandlingAdvised : Rule (Conduct "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.1.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked initialUlRrcMessageTransferHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked initialUlRrcMessageTransferHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7], deed := { what := "rejects the UE, as one that the gNB-DU cannot serve" } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7], deed := { what := "rejects the UE, as one that the gNB-DU cannot serve", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferHandlingAdvised.watch : Watch initialUlRrcMessageTransferHandlingAdvised where read := conduct "INITIAL UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def initialUlRrcMessageTransferIncludesRows : List Inclusion := [
  { ie := ["DU to CU RRC Container"], when := .both (.fact "the gNB-DU can serve the UE") (.not (.inside "Sidelink Relay Configuration" (.has "Sidelink Configuration Container"))) }]

/-- The IEs that the gNB-DU writes in a INITIAL UL RRC MESSAGE TRANSFER, or leaves out, in each case. -/
abbrev initialUlRrcMessageTransferIncludes : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes initialUlRrcMessageTransferIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes initialUlRrcMessageTransferIncludesRows, right = true
  respected := initialUlRrcMessageTransferAtWork
  broken := initialUlRrcMessageTransferAtWork.lacking [["DU to CU RRC Container"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferIncludes.watch : Watch initialUlRrcMessageTransferIncludes where read := sentAfter "INITIAL UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def initialUlRrcMessageTransferTellsRows : List Telling := [
  { ie := ["DU to CU RRC Container"], fact := "its CellGroupConfig has the field ReconfigurationWithSync", yes := false }]

/-- What the gNB-DU says by a INITIAL UL RRC MESSAGE TRANSFER, or by an IE in it, is so. -/
abbrev initialUlRrcMessageTransferTells : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells initialUlRrcMessageTransferTellsRows ≠ []
  demands x := ∀ right ∈ x.tells initialUlRrcMessageTransferTellsRows, right = true
  respected := initialUlRrcMessageTransferAtWork
  broken := initialUlRrcMessageTransferAtWork.denying "its CellGroupConfig has the field ReconfigurationWithSync"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferTells.watch : Watch initialUlRrcMessageTransferTells where read := sentAfter "INITIAL UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def initialUlRrcMessageTransferHandlingAllowedRows : List Duty := [
  { ie := ["SDT Information", "SDT Assistant Information"], deed := "uses it to retrieve the context" }]

/-- What the gNB-CU may do with a INITIAL UL RRC MESSAGE TRANSFER. -/
abbrev initialUlRrcMessageTransferHandlingAllowed : Rule (Conduct "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.1.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked initialUlRrcMessageTransferHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7, group "SDT Information" [word "SDT Indicator" "true", word "SDT Assistant Information" "single packet"]], deed := { what := "uses it to retrieve the context", ie := ["SDT Information", "SDT Assistant Information"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7, num "C-RNTI" 7, num "RRC-Container" 7, group "SDT Information" [word "SDT Indicator" "true", word "SDT Assistant Information" "single packet"]], deed := { what := "uses it to retrieve the context", yes := false, ie := ["SDT Information", "SDT Assistant Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferHandlingAllowed.watch : Watch initialUlRrcMessageTransferHandlingAllowed where read := conduct "INITIAL UL RRC MESSAGE TRANSFER"

/-! ## 8.4.2.1 General of DL RRC Message Transfer -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev dlRrcMessageTransferSignallingInGeneral : Rule (Signalled "DL RRC Message Transfer") where
  sources := [⟨"38.473", "8.4.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"DL RRC MESSAGE TRANSFER", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"DL RRC MESSAGE TRANSFER", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferSignallingInGeneral.watch : Watch dlRrcMessageTransferSignallingInGeneral where read := signalled "DL RRC Message Transfer" ["DL RRC MESSAGE TRANSFER"]

/-! ## 8.4.2.2 Successful operation of DL RRC Message Transfer -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def dlRrcMessageTransferAtWork : MessageSent "DL RRC MESSAGE TRANSFER" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "old gNB-DU UE F1AP ID" 7, num "SRB ID" 7, word "Execute Duplication" "true", group "RRC-Container" [group "DL-DCCH-Message" []], word "RRC Delivery Status Request" "true", word "UE Context not retrievable" "true", group "Redirected RRC message" [group "UL-CCCH-Message" []], num "SRB Mapping Info" 7, num "PLMN Index NR Assistance Info for Network Sharing" 1], facts := [{ what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] }, { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] }, { what := "SRB0 or SRB1 of the Remote UE is mapped to this Uu Relay RLC channel", ie := ["SRB Mapping Info"] }, { what := "this is the index, in SIB1, of the PLMN or of the NPN", ie := ["PLMN Index NR Assistance Info for Network Sharing"] }, { what := "a UE-associated logical F1-connection exists for the UE", ie := ["gNB-DU UE F1AP ID"] }, { what := "the gNB-CU has an old gNB-DU UE F1AP ID of the UE, whose RRC connection is being established again", ie := ["old gNB-DU UE F1AP ID"] }, { what := "the duplication of the SRB is activated", ie := ["Execute Duplication"] }, { what := "the gNB-CU has it", ie := ["PLMN Assistance Info for Network Sharing"] }, { what := "the gNB-CU has it", ie := ["PLMN Index NR Assistance Info for Network Sharing"] }] }

/-- The gNB-CU sends a DL RRC MESSAGE TRANSFER to the gNB-DU, which starts the procedure. -/
abbrev dlRrcMessageTransferPasses : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := dlRrcMessageTransferAtWork
  broken := { dlRrcMessageTransferAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferPasses.watch : Watch dlRrcMessageTransferPasses where read := sentAfter "DL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def dlRrcMessageTransferIncludesRows : List Inclusion := [
  { ie := ["gNB-DU UE F1AP ID"], when := .fact "a UE-associated logical F1-connection exists for the UE" },
  { ie := ["old gNB-DU UE F1AP ID"], when := .fact "the gNB-CU has an old gNB-DU UE F1AP ID of the UE, whose RRC connection is being established again" },
  { ie := ["Execute Duplication"], when := .fact "the duplication of the SRB is activated" },
  { ie := ["PLMN Index NR Assistance Info for Network Sharing"], when := .has "PLMN Assistance Info for Network Sharing", yes := false }]

/-- The IEs that the gNB-CU writes in a DL RRC MESSAGE TRANSFER, or leaves out, in each case. -/
abbrev dlRrcMessageTransferIncludes : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes dlRrcMessageTransferIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes dlRrcMessageTransferIncludesRows, right = true
  respected := dlRrcMessageTransferAtWork
  broken := dlRrcMessageTransferAtWork.lacking [["gNB-DU UE F1AP ID"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferIncludes.watch : Watch dlRrcMessageTransferIncludes where read := sentAfter "DL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def dlRrcMessageTransferHandlingAdvisedRows : List Duty := [
  { ie := ["gNB-DU UE F1AP ID"], deed := "finds by it the context of the UE that it has stored", when := .fact "a UE-associated logical F1-connection exists for the UE" }]

/-- What the gNB-DU should do with a DL RRC MESSAGE TRANSFER. -/
abbrev dlRrcMessageTransferHandlingAdvised : Rule (Conduct "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.2.2"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.asked dlRrcMessageTransferHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked dlRrcMessageTransferHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7], found := [{ what := "a UE-associated logical F1-connection exists for the UE", ie := ["gNB-DU UE F1AP ID"] }], deed := { what := "finds by it the context of the UE that it has stored", ie := ["gNB-DU UE F1AP ID"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7], found := [{ what := "a UE-associated logical F1-connection exists for the UE", ie := ["gNB-DU UE F1AP ID"] }], deed := { what := "finds by it the context of the UE that it has stored", yes := false, ie := ["gNB-DU UE F1AP ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferHandlingAdvised.watch : Watch dlRrcMessageTransferHandlingAdvised where read := conduct "DL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def dlRrcMessageTransferHandlingRows : List Duty := [
  { deed := "establishes the UE-associated logical F1-connection", when := .not (.fact "a UE-associated logical F1-connection exists for the UE") },
  { ie := ["old gNB-DU UE F1AP ID"], deed := "releases this old ID and the configurations that go with it", when := .fact "it identifies the UE-associated logical F1-connection by the gNB-DU UE F1AP ID" },
  { ie := ["New gNB-CU UE F1AP ID"], deed := "replaces by it the value of the gNB-CU UE F1AP ID that it has received, and uses it in the signalling that follows", ifSupported := true },
  { ie := ["SRB Mapping Info"], deed := "uses it to transfer the SRB0 or the SRB1 of the Remote UE", ifSupported := true },
  { ie := ["Area-specific Semi-persistent SRS Positioning Information"], deed := "takes it into account to activate or deactivate the semi-persistent SRS transmission of the area-specific SRS configuration", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a DL RRC MESSAGE TRANSFER. -/
abbrev dlRrcMessageTransferHandling : Rule (Conduct "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked dlRrcMessageTransferHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked dlRrcMessageTransferHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7], found := [{ what := "a UE-associated logical F1-connection exists for the UE", yes := false }], deed := { what := "establishes the UE-associated logical F1-connection" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7], found := [{ what := "a UE-associated logical F1-connection exists for the UE", yes := false }], deed := { what := "establishes the UE-associated logical F1-connection", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferHandling.watch : Watch dlRrcMessageTransferHandling where read := conduct "DL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def dlRrcMessageTransferHandlingAllowedRows : List Duty := [
  { ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"], deed := "uses it to manage the radio resources" },
  { ie := ["Additional RRM Policy Index"], deed := "uses it to manage the radio resources" },
  { ie := ["Execute Duplication"], deed := "duplicates the RRC message for the SRB, over CA or over the multi-path relay" },
  { ie := ["Redirected RRC message"], deed := "uses it as TS 38.401 says", when := .is "UE Context not retrievable" ["true"] },
  { ie := ["PLMN Assistance Info for Network Sharing"], deed := "uses it as TS 38.401 says", when := .is "UE Context not retrievable" ["true"] },
  { ie := ["PLMN Index NR Assistance Info for Network Sharing"], deed := "uses it as TS 38.401 says", when := .is "UE Context not retrievable" ["true"] },
  { ie := ["UE Context not retrievable"], deed := "starts the UE Context Release Request procedure, as in TS 38.401", when := .is "UE Context not retrievable" ["true"] }]

/-- What the gNB-DU may do with a DL RRC MESSAGE TRANSFER. -/
abbrev dlRrcMessageTransferHandlingAllowed : Rule (Conduct "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.2.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked dlRrcMessageTransferHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]]], deed := { what := "uses it to manage the radio resources", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]]], deed := { what := "uses it to manage the radio resources", yes := false, ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferHandlingAllowed.watch : Watch dlRrcMessageTransferHandlingAllowed where read := conduct "DL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def dlRrcMessageTransferMayIncludeRows : List Inclusion := [
  { ie := ["Redirected RRC message"], when := .is "UE Context not retrievable" ["true"] },
  { ie := ["PLMN Assistance Info for Network Sharing"], when := .both (.is "UE Context not retrievable" ["true"]) (.fact "the gNB-CU has it") },
  { ie := ["PLMN Index NR Assistance Info for Network Sharing"], when := .both (.both (.is "UE Context not retrievable" ["true"]) (.not (.has "PLMN Assistance Info for Network Sharing"))) (.fact "the gNB-CU has it") }]

/-- The IEs that the gNB-CU may write in a DL RRC MESSAGE TRANSFER, each in its case. -/
abbrev dlRrcMessageTransferMayInclude : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.2.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.includes dlRrcMessageTransferMayIncludeRows ≠ []
  demands x := true ∈ x.includes dlRrcMessageTransferMayIncludeRows
  respected := dlRrcMessageTransferAtWork
  broken := dlRrcMessageTransferAtWork.lacking [["Redirected RRC message"], ["PLMN Assistance Info for Network Sharing"], ["PLMN Index NR Assistance Info for Network Sharing"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferMayInclude.watch : Watch dlRrcMessageTransferMayInclude where read := sentAfter "DL RRC MESSAGE TRANSFER"

/-! ## 8.4.3.1 General of UL RRC Message Transfer -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev ulRrcMessageTransferSignallingInGeneral : Rule (Signalled "UL RRC Message Transfer") where
  sources := [⟨"38.473", "8.4.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"UL RRC MESSAGE TRANSFER", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"UL RRC MESSAGE TRANSFER", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferSignallingInGeneral.watch : Watch ulRrcMessageTransferSignallingInGeneral where read := signalled "UL RRC Message Transfer" ["UL RRC MESSAGE TRANSFER"]

/-! ## 8.4.3.2 Successful operation of UL RRC Message Transfer -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ulRrcMessageTransferAtWork : MessageSent "UL RRC MESSAGE TRANSFER" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, group "RRC-Container" [group "UL-DCCH-Message" []]], facts := [{ what := "the message is for a CG-SDT" }, { what := "what it has of a UL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] }, { what := "it is the RRC message that the gNB-DU has received from the UE", ie := ["RRC-Container"] }] }

/-- The gNB-DU sends a UL RRC MESSAGE TRANSFER to the gNB-CU, which starts the procedure. -/
abbrev ulRrcMessageTransferPasses : Rule (MessageSent "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ulRrcMessageTransferAtWork
  broken := { ulRrcMessageTransferAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferPasses.watch : Watch ulRrcMessageTransferPasses where read := sentAfter "UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def ulRrcMessageTransferOccasionsRows : List Occasion := [
  { when := .fact "it has received over the radio an RRC message of a UE that has a UE-associated logical F1-connection" }]

/-- When the gNB-DU sends a UL RRC MESSAGE TRANSFER, and when it does not. -/
abbrev ulRrcMessageTransferOccasions : Rule (SendingMoment "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked ulRrcMessageTransferOccasionsRows ≠ []
  demands x := ∀ yes ∈ x.asked ulRrcMessageTransferOccasionsRows, x.sent = yes
  respected := { node := "gNB-DU", known := [{ what := "it has received over the radio an RRC message of a UE that has a UE-associated logical F1-connection" }], sent := true }
  broken := { node := "gNB-DU", known := [{ what := "it has received over the radio an RRC message of a UE that has a UE-associated logical F1-connection" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferOccasions.watch : Watch ulRrcMessageTransferOccasions where read := moments "UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def ulRrcMessageTransferTellsRows : List Telling := [
  { ie := ["RRC-Container"], fact := "it is the RRC message that the gNB-DU has received from the UE" }]

/-- What the gNB-DU says by a UL RRC MESSAGE TRANSFER, or by an IE in it, is so. -/
abbrev ulRrcMessageTransferTells : Rule (MessageSent "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells ulRrcMessageTransferTellsRows ≠ []
  demands x := ∀ right ∈ x.tells ulRrcMessageTransferTellsRows, right = true
  respected := ulRrcMessageTransferAtWork
  broken := ulRrcMessageTransferAtWork.denying "it is the RRC message that the gNB-DU has received from the UE"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferTells.watch : Watch ulRrcMessageTransferTells where read := sentAfter "UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def ulRrcMessageTransferHandlingAllowedRows : List Duty := [
  { ie := ["Selected PLMN ID"], deed := "uses it as TS 38.401 says" }]

/-- What the gNB-CU may do with a UL RRC MESSAGE TRANSFER. -/
abbrev ulRrcMessageTransferHandlingAllowed : Rule (Conduct "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.3.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked ulRrcMessageTransferHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, num "Selected PLMN ID" 7], deed := { what := "uses it as TS 38.401 says", ie := ["Selected PLMN ID"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, num "Selected PLMN ID" 7], deed := { what := "uses it as TS 38.401 says", yes := false, ie := ["Selected PLMN ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferHandlingAllowed.watch : Watch ulRrcMessageTransferHandlingAllowed where read := conduct "UL RRC MESSAGE TRANSFER"

/-- The rows of the rule below. -/
def ulRrcMessageTransferHandlingRows : List Duty := [
  { ie := ["New gNB-DU UE F1AP ID"], deed := "replaces by it the value of the gNB-DU UE F1AP ID that it has received, and uses it in the signalling that follows", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a UL RRC MESSAGE TRANSFER. -/
abbrev ulRrcMessageTransferHandling : Rule (Conduct "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "8.4.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ulRrcMessageTransferHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ulRrcMessageTransferHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, num "New gNB-DU UE F1AP ID" 7], found := [{ what := "supports it", ie := ["New gNB-DU UE F1AP ID"] }], deed := { what := "replaces by it the value of the gNB-DU UE F1AP ID that it has received, and uses it in the signalling that follows", ie := ["New gNB-DU UE F1AP ID"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 7, num "RRC-Container" 7, num "New gNB-DU UE F1AP ID" 7], found := [{ what := "supports it", ie := ["New gNB-DU UE F1AP ID"] }], deed := { what := "replaces by it the value of the gNB-DU UE F1AP ID that it has received, and uses it in the signalling that follows", yes := false, ie := ["New gNB-DU UE F1AP ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferHandling.watch : Watch ulRrcMessageTransferHandling where read := conduct "UL RRC MESSAGE TRANSFER"

/-! ## 8.4.4.1 General of RRC Delivery Report -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev rrcDeliveryReportSignallingInGeneral : Rule (Signalled "RRC Delivery Report") where
  sources := [⟨"38.473", "8.4.4.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"RRC DELIVERY REPORT", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"RRC DELIVERY REPORT", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryReportSignallingInGeneral.watch : Watch rrcDeliveryReportSignallingInGeneral where read := signalled "RRC Delivery Report" ["RRC DELIVERY REPORT"]

/-! ## 8.4.4.2 Successful operation of RRC Delivery Report -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def rrcDeliveryReportAtWork : MessageSent "RRC DELIVERY REPORT" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RRC Delivery Status" 7, num "SRB ID" 7], facts := [{ what := "this is how the delivery of DL RRC messages went" }] }

/-- The gNB-DU sends a RRC DELIVERY REPORT to the gNB-CU, which starts the procedure. -/
abbrev rrcDeliveryReportPasses : Rule (MessageSent "RRC DELIVERY REPORT") where
  sources := [⟨"38.473", "8.4.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := rrcDeliveryReportAtWork
  broken := { rrcDeliveryReportAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryReportPasses.watch : Watch rrcDeliveryReportPasses where read := sentAfter "RRC DELIVERY REPORT"

/-- The rows of the rule below. -/
def rrcDeliveryReportOccasionsRows : List Occasion := [
  { when := .fact "it has delivered to the UE an RRC message for which the gNB-CU has asked a delivery report" }]

/-- When the gNB-DU sends a RRC DELIVERY REPORT, and when it does not. -/
abbrev rrcDeliveryReportOccasions : Rule (SendingMoment "RRC DELIVERY REPORT") where
  sources := [⟨"38.473", "8.4.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked rrcDeliveryReportOccasionsRows ≠ []
  demands x := ∀ yes ∈ x.asked rrcDeliveryReportOccasionsRows, x.sent = yes
  respected := { node := "gNB-DU", known := [{ what := "it has delivered to the UE an RRC message for which the gNB-CU has asked a delivery report" }], sent := true }
  broken := { node := "gNB-DU", known := [{ what := "it has delivered to the UE an RRC message for which the gNB-CU has asked a delivery report" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryReportOccasions.watch : Watch rrcDeliveryReportOccasions where read := moments "RRC DELIVERY REPORT"

/-- The rows of the rule below. -/
def rrcDeliveryReportIncludesRows : List Inclusion := [
  { ie := ["RRC Delivery Status"] },
  { ie := ["SRB ID"] }]

/-- The IEs that the gNB-DU writes in a RRC DELIVERY REPORT, or leaves out, in each case. -/
abbrev rrcDeliveryReportIncludes : Rule (MessageSent "RRC DELIVERY REPORT") where
  sources := [⟨"38.473", "8.4.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes rrcDeliveryReportIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes rrcDeliveryReportIncludesRows, right = true
  respected := rrcDeliveryReportAtWork
  broken := rrcDeliveryReportAtWork.lacking [["RRC Delivery Status"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcDeliveryReportIncludes.watch : Watch rrcDeliveryReportIncludes where read := sentAfter "RRC DELIVERY REPORT"

/-! ## 8.8.1.1 General of Trace Start -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev traceStartSignallingInGeneral : Rule (Signalled "Trace Start") where
  sources := [⟨"38.473", "8.8.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"TRACE START", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"TRACE START", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartSignallingInGeneral.watch : Watch traceStartSignallingInGeneral where read := signalled "Trace Start" ["TRACE START"]

/-! ## 8.8.1.2 Successful Operation of Trace Start -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def traceStartAtWork : MessageSent "TRACE START" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Trace Activation" 7] }

/-- The gNB-CU sends a TRACE START to the gNB-DU, which starts the procedure. -/
abbrev traceStartPasses : Rule (MessageSent "TRACE START") where
  sources := [⟨"38.473", "8.8.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := traceStartAtWork
  broken := { traceStartAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartPasses.watch : Watch traceStartPasses where read := sentAfter "TRACE START"

/-- The rows of the rule below. -/
def traceStartHandlingRows : List Duty := [
  { ie := ["Trace Activation"], deed := "starts for the UE the trace session that is asked for, as in TS 32.422", when := .not (.inside "Trace Activation" (.inside "MDT Configuration" (.is "MDT Activation" ["Immediate MDT only"]))) },
  { ie := ["Trace Activation", "MDT Configuration", "MDT Activation"], deed := "starts the trace session and the MDT session that are asked for, as in TS 32.422", when := .is "MDT Activation" ["Immediate MDT and Trace"], ifSupported := true },
  { ie := ["Trace Activation", "MDT Configuration", "MDT Activation"], deed := "starts the MDT session that is asked for, as in TS 32.422", when := .is "MDT Activation" ["Immediate MDT only"], ifSupported := true },
  { ie := ["Trace Activation", "Interfaces To Trace"], deed := "ignores it", when := .inside "MDT Configuration" (.is "MDT Activation" ["Immediate MDT only"]), ifSupported := true },
  { ie := ["Trace Activation", "Trace Depth"], deed := "ignores it", when := .inside "MDT Configuration" (.is "MDT Activation" ["Immediate MDT only"]), ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a TRACE START. -/
abbrev traceStartHandling : Rule (Conduct "TRACE START") where
  sources := [⟨"38.473", "8.8.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked traceStartHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked traceStartHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Trace Activation" [raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], word "Interfaces To Trace" "00000000", word "Trace Depth" "minimum", num "Trace Collection Entity IP Address" 7]], deed := { what := "starts for the UE the trace session that is asked for, as in TS 32.422", ie := ["Trace Activation"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Trace Activation" [raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], word "Interfaces To Trace" "00000000", word "Trace Depth" "minimum", num "Trace Collection Entity IP Address" 7]], deed := { what := "starts for the UE the trace session that is asked for, as in TS 32.422", yes := false, ie := ["Trace Activation"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartHandling.watch : Watch traceStartHandling where read := conduct "TRACE START"

/-! ## 8.8.2.1 General of Deactivate Trace -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev deactivateTraceSignallingInGeneral : Rule (Signalled "Deactivate Trace") where
  sources := [⟨"38.473", "8.8.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"DEACTIVATE TRACE", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"DEACTIVATE TRACE", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTraceSignallingInGeneral.watch : Watch deactivateTraceSignallingInGeneral where read := signalled "Deactivate Trace" ["DEACTIVATE TRACE"]

/-! ## 8.8.2.2 Successful Operation of Deactivate Trace -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def deactivateTraceAtWork : MessageSent "DEACTIVATE TRACE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1]], facts := [{ what := "it is the Trace ID that the Trace Activation IE gave", ie := ["Trace ID"] }] }

/-- The gNB-CU sends a DEACTIVATE TRACE to the gNB-DU, which starts the procedure. -/
abbrev deactivateTracePasses : Rule (MessageSent "DEACTIVATE TRACE") where
  sources := [⟨"38.473", "8.8.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := deactivateTraceAtWork
  broken := { deactivateTraceAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTracePasses.watch : Watch deactivateTracePasses where read := sentAfter "DEACTIVATE TRACE"

/-- The rows of the rule below. -/
def deactivateTraceHandlingRows : List Duty := [
  { ie := ["Trace ID"], deed := "stops the trace session of this trace reference, as in TS 32.422" }]

/-- What the gNB-DU does, and does not do, with a DEACTIVATE TRACE. -/
abbrev deactivateTraceHandling : Rule (Conduct "DEACTIVATE TRACE") where
  sources := [⟨"38.473", "8.8.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked deactivateTraceHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked deactivateTraceHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1]], deed := { what := "stops the trace session of this trace reference, as in TS 32.422", ie := ["Trace ID"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1]], deed := { what := "stops the trace session of this trace reference, as in TS 32.422", yes := false, ie := ["Trace ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTraceHandling.watch : Watch deactivateTraceHandling where read := conduct "DEACTIVATE TRACE"

/-! ## 8.8.3.1 General of Cell Traffic Trace -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev cellTrafficTraceSignallingInGeneral : Rule (Signalled "Cell Traffic Trace") where
  sources := [⟨"38.473", "8.8.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"CELL TRAFFIC TRACE", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"CELL TRAFFIC TRACE", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceSignallingInGeneral.watch : Watch cellTrafficTraceSignallingInGeneral where read := signalled "Cell Traffic Trace" ["CELL TRAFFIC TRACE"]

/-- The rows of the rule below. -/
def cellTrafficTraceTellsInGeneralRows : List Telling := [
  { ie := ["Trace ID"], fact := "it has the Trace Reference and the Trace Recording Session Reference that are allocated" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cellTrafficTraceAtWork : MessageSent "CELL TRAFFIC TRACE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], num "Trace Collection Entity IP Address" 7, num "Trace Collection Entity URI" 7], facts := [{ what := "its first 6 octets are the Trace Reference of TS 32.422, with the PLMN encoded as in 9.3.1.14, and its last 2 octets the Trace Recording Session Reference", ie := ["Trace ID"] }, { what := "it is for the reporting by files of TS 32.422", ie := ["Trace Collection Entity IP Address"] }, { what := "it is for the reporting by streaming of TS 32.422, and replaces the Trace Collection Entity IP Address", ie := ["Trace Collection Entity URI"] }, { what := "it has the Trace Reference and the Trace Recording Session Reference that are allocated", ie := ["Trace ID"] }] }

/-- What the gNB-DU says by a CELL TRAFFIC TRACE, or by an IE in it, is so. -/
abbrev cellTrafficTraceTellsInGeneral : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "8.8.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells cellTrafficTraceTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells cellTrafficTraceTellsInGeneralRows, right = true
  respected := cellTrafficTraceAtWork
  broken := cellTrafficTraceAtWork.denying "it has the Trace Reference and the Trace Recording Session Reference that are allocated"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceTellsInGeneral.watch : Watch cellTrafficTraceTellsInGeneral where read := sentAfter "CELL TRAFFIC TRACE"

/-! ## 8.8.3.2 Successful Operation of Cell Traffic Trace -/

/-- The gNB-DU sends a CELL TRAFFIC TRACE to the gNB-CU, which starts the procedure. -/
abbrev cellTrafficTracePasses : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "8.8.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := cellTrafficTraceAtWork
  broken := { cellTrafficTraceAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTracePasses.watch : Watch cellTrafficTracePasses where read := sentAfter "CELL TRAFFIC TRACE"

/-- The rows of the rule below. -/
def cellTrafficTraceHandlingRows : List Duty := [
  { ie := ["Privacy Indicator"], deed := "stores it so that it can be passed to the AMF" }]

/-- What the gNB-CU does, and does not do, with a CELL TRAFFIC TRACE. -/
abbrev cellTrafficTraceHandling : Rule (Conduct "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "8.8.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked cellTrafficTraceHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked cellTrafficTraceHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], num "Trace Collection Entity IP Address" 7, word "Privacy Indicator" "Immediate MDT"], deed := { what := "stores it so that it can be passed to the AMF", ie := ["Privacy Indicator"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, raw "Trace ID" [1, 1, 1, 1, 1, 1, 1, 1], num "Trace Collection Entity IP Address" 7, word "Privacy Indicator" "Immediate MDT"], deed := { what := "stores it so that it can be passed to the AMF", yes := false, ie := ["Privacy Indicator"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTraceHandling.watch : Watch cellTrafficTraceHandling where read := conduct "CELL TRAFFIC TRACE"

end FiveG.F1ap
