import FiveG.F1ap.Procedures

/-! F1AP, the radio information between gNBs and the procedures of IAB: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.9.1.1 General of DU-CU Radio Information Transfer -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev duCuRadioInformationTransferSignallingInGeneral : Rule (Signalled "DU-CU Radio Information Transfer") where
  sources := [⟨"38.473", "8.9.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"DU-CU RADIO INFORMATION TRANSFER", []⟩
  broken := ⟨"DU-CU RADIO INFORMATION TRANSFER", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRadioInformationTransferSignallingInGeneral.watch : Watch duCuRadioInformationTransferSignallingInGeneral where read := signalled "DU-CU Radio Information Transfer" ["DU-CU RADIO INFORMATION TRANSFER"]

/-! ## 8.9.1.2 Successful operation of DU-CU Radio Information Transfer -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def duCuRadioInformationTransferAtWork : MessageSent "DU-CU RADIO INFORMATION TRANSFER" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, group "RIM" [num "DU-CU RIM Information" 7]] }

/-- The gNB-DU sends a DU-CU RADIO INFORMATION TRANSFER to the gNB-CU, which starts the procedure. -/
abbrev duCuRadioInformationTransferPasses : Rule (MessageSent "DU-CU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.9.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuRadioInformationTransferAtWork
  broken := { duCuRadioInformationTransferAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRadioInformationTransferPasses.watch : Watch duCuRadioInformationTransferPasses where read := sentAfter "DU-CU RADIO INFORMATION TRANSFER"

/-- The rows of the rule below. -/
def duCuRadioInformationTransferHandlingRows : List Duty := [
  { ie := ["RIM", "DU-CU RIM Information", "RIM-RS Detection Status"], deed := "considers that it tells whether the RIM-RS is detected in the cells that the Aggressor Cell ID names" }]

/-- What the gNB-CU does, and does not do, with a DU-CU RADIO INFORMATION TRANSFER. -/
abbrev duCuRadioInformationTransferHandling : Rule (Conduct "DU-CU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.9.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked duCuRadioInformationTransferHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked duCuRadioInformationTransferHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [group "RIM" [group "DU-CU RIM Information" [num "Victim gNB Set ID" 7, word "RIM-RS Detection Status" "RS detected", list "Aggressor Cell List" [[num "Aggressor Cell ID" 7]]]]], deed := { what := "considers that it tells whether the RIM-RS is detected in the cells that the Aggressor Cell ID names", ie := ["RIM", "DU-CU RIM Information", "RIM-RS Detection Status"] } }
  broken := { node := "gNB-CU", ies := [group "RIM" [group "DU-CU RIM Information" [num "Victim gNB Set ID" 7, word "RIM-RS Detection Status" "RS detected", list "Aggressor Cell List" [[num "Aggressor Cell ID" 7]]]]], deed := { what := "considers that it tells whether the RIM-RS is detected in the cells that the Aggressor Cell ID names", yes := false, ie := ["RIM", "DU-CU RIM Information", "RIM-RS Detection Status"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRadioInformationTransferHandling.watch : Watch duCuRadioInformationTransferHandling where read := conduct "DU-CU RADIO INFORMATION TRANSFER"

/-! ## 8.9.2.1 General of CU-DU Radio Information Transfer -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev cuDuRadioInformationTransferSignallingInGeneral : Rule (Signalled "CU-DU Radio Information Transfer") where
  sources := [⟨"38.473", "8.9.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"CU-DU RADIO INFORMATION TRANSFER", []⟩
  broken := ⟨"CU-DU RADIO INFORMATION TRANSFER", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRadioInformationTransferSignallingInGeneral.watch : Watch cuDuRadioInformationTransferSignallingInGeneral where read := signalled "CU-DU Radio Information Transfer" ["CU-DU RADIO INFORMATION TRANSFER"]

/-! ## 8.9.2.2 Successful operation of CU-DU Radio Information Transfer -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cuDuRadioInformationTransferAtWork : MessageSent "CU-DU RADIO INFORMATION TRANSFER" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, group "RIM" [num "CU-DU RIM Information" 7]] }

/-- The gNB-CU sends a CU-DU RADIO INFORMATION TRANSFER to the gNB-DU, which starts the procedure. -/
abbrev cuDuRadioInformationTransferPasses : Rule (MessageSent "CU-DU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.9.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuRadioInformationTransferAtWork
  broken := { cuDuRadioInformationTransferAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRadioInformationTransferPasses.watch : Watch cuDuRadioInformationTransferPasses where read := sentAfter "CU-DU RADIO INFORMATION TRANSFER"

/-- The rows of the rule below. -/
def cuDuRadioInformationTransferHandlingRows : List Duty := [
  { ie := ["RIM", "CU-DU RIM Information", "RIM-RS Detection Status"], deed := "considers that it tells whether the RIM-RS of the Victim gNB Set ID is detected" }]

/-- What the gNB-DU does, and does not do, with a CU-DU RADIO INFORMATION TRANSFER. -/
abbrev cuDuRadioInformationTransferHandling : Rule (Conduct "CU-DU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.9.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked cuDuRadioInformationTransferHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked cuDuRadioInformationTransferHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [group "RIM" [group "CU-DU RIM Information" [num "Victim gNB Set ID" 7, word "RIM-RS Detection Status" "RS detected"]]], deed := { what := "considers that it tells whether the RIM-RS of the Victim gNB Set ID is detected", ie := ["RIM", "CU-DU RIM Information", "RIM-RS Detection Status"] } }
  broken := { node := "gNB-DU", ies := [group "RIM" [group "CU-DU RIM Information" [num "Victim gNB Set ID" 7, word "RIM-RS Detection Status" "RS detected"]]], deed := { what := "considers that it tells whether the RIM-RS of the Victim gNB Set ID is detected", yes := false, ie := ["RIM", "CU-DU RIM Information", "RIM-RS Detection Status"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRadioInformationTransferHandling.watch : Watch cuDuRadioInformationTransferHandling where read := conduct "CU-DU RADIO INFORMATION TRANSFER"

/-! ## 8.10.1.1 General of BAP Mapping Configuration -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev bapMappingConfigurationSignallingInGeneral : Rule (Signalled "BAP Mapping Configuration") where
  sources := [⟨"38.473", "8.10.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"BAP MAPPING CONFIGURATION", []⟩
  broken := ⟨"BAP MAPPING CONFIGURATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationSignallingInGeneral.watch : Watch bapMappingConfigurationSignallingInGeneral where read := signalled "BAP Mapping Configuration" ["BAP MAPPING CONFIGURATION", "BAP MAPPING CONFIGURATION ACKNOWLEDGE", "BAP MAPPING CONFIGURATION FAILURE"]

/-! ## 8.10.1.2 Successful Operation of BAP Mapping Configuration -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def bapMappingConfigurationAtWork : MessageSent "BAP MAPPING CONFIGURATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "BH Routing Information Added List" [[num "BAP Routing ID" 7, num "Next-Hop BAP Address" 7, word "Non-F1-Terminating IAB-donor Topology Indicator" "true"]], num "Buffer Size Threshold" 1, list "BAP Header Rewriting Added List" [[num "Ingress BAP Routing ID" 7, num "Egress BAP Routing ID" 7, word "Non-F1-terminating IAB-donor Topology Indicator" "true"]]], facts := [{ what := "the next hop, an IAB-node or an IAB-donor-DU, has this BAP address", ie := ["BH Routing Information Added List", "Next-Hop BAP Address"], place := [1] }, { what := "the routing entry applies to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BH Routing Information Added List", "Non-F1-Terminating IAB-donor Topology Indicator"], place := [1] }, { what := "it is the buffer size, in kilobytes, for the local rerouting of DL that hop-by-hop flow control feedback triggers", ie := ["Buffer Size Threshold"] }, { what := "the egress BAP Routing ID of the entry belongs to the topology of the IAB-donor where the F1 of the boundary IAB-node does not end", ie := ["BAP Header Rewriting Added List", "Non-F1-terminating IAB-donor Topology Indicator"], place := [1] }] }

/-- The gNB-CU sends a BAP MAPPING CONFIGURATION to the gNB-DU, which starts the procedure. -/
abbrev bapMappingConfigurationPasses : Rule (MessageSent "BAP MAPPING CONFIGURATION") where
  sources := [⟨"38.473", "8.10.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := bapMappingConfigurationAtWork
  broken := { bapMappingConfigurationAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationPasses.watch : Watch bapMappingConfigurationPasses where read := sentAfter "BAP MAPPING CONFIGURATION"

/-- The rows of the rule below. -/
def bapMappingConfigurationHandlingRows : List Duty := [
  { deed := "sends BAP MAPPING CONFIGURATION ACKNOWLEDGE", when := .fact "it can accept the configuration" },
  { deed := "sends BAP MAPPING CONFIGURATION ACKNOWLEDGE", when := .not (.fact "it can accept the configuration"), yes := false },
  { ie := ["BH Routing Information Added List", "BAP Routing ID"], deed := "stores the BH routing information of the item, and forwards the downlink and uplink traffic by it, as in TS 38.340", ifSupported := true },
  { ie := ["BH Routing Information Added List", "BAP Routing ID"], deed := "puts that of the item in its place", when := .fact "it has already routing information for this BAP Routing ID", ifSupported := true },
  { ie := ["BH Routing Information Removed List", "BAP Routing ID"], deed := "removes the BH routing information of this BAP Routing ID", ifSupported := true },
  { ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add"], deed := "stores this mapping", ifSupported := true },
  { ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Remove"], deed := "removes what it had stored of the mapping, as the item indicates", ifSupported := true },
  { ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info"], deed := "uses the stored mapping to map IP traffic to layer 2, as in TS 38.340", ifSupported := true },
  { ie := ["Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Add"], deed := "stores this mapping", ifSupported := true },
  { ie := ["Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Remove"], deed := "removes what it had stored of the mapping, as the item indicates", ifSupported := true },
  { ie := ["Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info"], deed := "uses the stored mapping when it forwards traffic on the BAP sublayer, as in TS 38.340", ifSupported := true },
  { ie := ["Buffer Size Threshold"], deed := "determines with it the downlink congestion from the flow control feedback of the child IAB-nodes, as in TS 38.340", ifSupported := true },
  { ie := ["BAP Header Rewriting Added List", "Ingress BAP Routing ID"], deed := "stores the configuration that the item gives to rewrite the BAP header, and uses it as TS 38.340 says", ifSupported := true },
  { ie := ["BAP Header Rewriting Added List", "Ingress BAP Routing ID"], deed := "puts that of the item in its place", when := .fact "it has already such a configuration for this ingress BAP Routing ID", ifSupported := true },
  { ie := ["BAP Header Rewriting Removed List", "Ingress BAP Routing ID"], deed := "removes the configuration to rewrite the BAP header for this ingress BAP Routing ID", ifSupported := true },
  { ie := ["Re-routing Enable Indicator"], deed := "disables the re-routing between donor-DUs", when := .is "Re-routing Enable Indicator" ["false"], ifSupported := true },
  { ie := ["Re-routing Enable Indicator"], deed := "enables the re-routing between donor-DUs, as in TS 38.340", when := .is "Re-routing Enable Indicator" ["true"], ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a BAP MAPPING CONFIGURATION. -/
abbrev bapMappingConfigurationHandling : Rule (Conduct "BAP MAPPING CONFIGURATION") where
  sources := [⟨"38.473", "8.10.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked bapMappingConfigurationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked bapMappingConfigurationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration" }], deed := { what := "sends BAP MAPPING CONFIGURATION ACKNOWLEDGE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration" }], deed := { what := "sends BAP MAPPING CONFIGURATION ACKNOWLEDGE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationHandling.watch : Watch bapMappingConfigurationHandling where read := conduct "BAP MAPPING CONFIGURATION"

/-! ## 8.10.1.A Unsuccessful Operation of BAP Mapping Configuration -/

/-- The rows of the rule below. -/
def bapMappingConfigurationHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends BAP MAPPING CONFIGURATION FAILURE", when := .not (.fact "it can accept the configuration") },
  { deed := "sends BAP MAPPING CONFIGURATION FAILURE", when := .fact "it can accept the configuration", yes := false }]

/-- What the gNB-DU does, and does not do, with a BAP MAPPING CONFIGURATION. -/
abbrev bapMappingConfigurationHandlingUnsuccessfully : Rule (Conduct "BAP MAPPING CONFIGURATION") where
  sources := [⟨"38.473", "8.10.1.A Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked bapMappingConfigurationHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked bapMappingConfigurationHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration", yes := false }], deed := { what := "sends BAP MAPPING CONFIGURATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration", yes := false }], deed := { what := "sends BAP MAPPING CONFIGURATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationHandlingUnsuccessfully.watch : Watch bapMappingConfigurationHandlingUnsuccessfully where read := conduct "BAP MAPPING CONFIGURATION"

/-- The rows of the rule below. -/
def bapMappingConfigurationFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the configuration is not accepted" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def bapMappingConfigurationFailureAtWork : MessageSent "BAP MAPPING CONFIGURATION FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the BAP mapping configuration has failed" }, { what := "it tells why the configuration is not accepted", ie := ["Cause"] }] }

/-- What the gNB-DU says by a BAP MAPPING CONFIGURATION FAILURE, or by an IE in it, is so. -/
abbrev bapMappingConfigurationFailureTellsUnsuccessfully : Rule (MessageSent "BAP MAPPING CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "8.10.1.A Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells bapMappingConfigurationFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells bapMappingConfigurationFailureTellsUnsuccessfullyRows, right = true
  respected := bapMappingConfigurationFailureAtWork
  broken := bapMappingConfigurationFailureAtWork.denying "it tells why the configuration is not accepted"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationFailureTellsUnsuccessfully.watch : Watch bapMappingConfigurationFailureTellsUnsuccessfully where read := sentAfter "BAP MAPPING CONFIGURATION FAILURE"

/-- The rows of the rule below. -/
def bapMappingConfigurationFailureHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends BAP MAPPING CONFIGURATION", when := .both (.has "Time to wait") (.not (.fact "the time of the Time To Wait has passed since")), yes := false }]

/-- What the gNB-CU does, and does not do, with a BAP MAPPING CONFIGURATION FAILURE. -/
abbrev bapMappingConfigurationFailureHandlingUnsuccessfully : Rule (Conduct "BAP MAPPING CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "8.10.1.A Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked bapMappingConfigurationFailureHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked bapMappingConfigurationFailureHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends BAP MAPPING CONFIGURATION", yes := false } }
  broken := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends BAP MAPPING CONFIGURATION" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationFailureHandlingUnsuccessfully.watch : Watch bapMappingConfigurationFailureHandlingUnsuccessfully where read := conduct "BAP MAPPING CONFIGURATION FAILURE"

/-! ## 8.10.2.1 General of gNB-DU Resource Configuration -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev gnbDuResourceConfigurationSignallingInGeneral : Rule (Signalled "gNB-DU Resource Configuration") where
  sources := [⟨"38.473", "8.10.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"GNB-DU RESOURCE CONFIGURATION", []⟩
  broken := ⟨"GNB-DU RESOURCE CONFIGURATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationSignallingInGeneral.watch : Watch gnbDuResourceConfigurationSignallingInGeneral where read := signalled "gNB-DU Resource Configuration" ["GNB-DU RESOURCE CONFIGURATION", "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", "GNB-DU RESOURCE CONFIGURATION FAILURE"]

/-- The rows of the rule below. -/
def gnbDuResourceConfigurationTellsInGeneralRows : List Telling := [
  { fact := "it configures resources of IAB" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbDuResourceConfigurationAtWork : MessageSent "GNB-DU RESOURCE CONFIGURATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "Activated Cells to Be Updated List" [[num "NR CGI" 7, num "IAB-DU Cell Resource Configuration-Mode-Info" 7]], list "Child-Nodes List" [[num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "Child-Node Cells List" [[num "NR CGI" 7, group "RACH Config Common" [group "rach-ConfigCommon" []], group "RACH Config Common IAB" [group "rach-ConfigCommonIAB" []], group "CSI-RS Configuration" [group "NZP-CSI-RS-Resource" []]]]]], list "Serving Cells List" [[num "NR CGI" 7, group "FDD" [group "FDD Info" [num "gNB-DU Cell NA Resource Configuration-FDD-UL" 7, num "gNB-DU Cell NA Resource Configuration-FDD-DL" 7, num "UL Transmission Bandwidth" 7, num "UL Carrier List" 7, num "DL Transmission Bandwidth" 7, num "DL Carrier List" 7]]]]], facts := [{ what := "these are activated cells that the IAB-DU or the IAB-donor-DU serves and whose resource configuration is updated", ie := ["Activated Cells to Be Updated List"] }, { what := "for FDD, it has nothing but the gNB-DU Cell Resource Configuration-FDD-UL and the gNB-DU Cell Resource Configuration-FDD-DL", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] }, { what := "for TDD, it has nothing but the gNB-DU Cell Resource Configuration-TDD", ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], place := [1] }, { what := "these are child IAB-nodes that the IAB-DU or the IAB-donor-DU serves", ie := ["Child-Nodes List"] }, { what := "it configures resources of IAB" }] }

/-- What the gNB-CU says by a GNB-DU RESOURCE CONFIGURATION, or by an IE in it, is so. -/
abbrev gnbDuResourceConfigurationTellsInGeneral : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "8.10.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells gnbDuResourceConfigurationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells gnbDuResourceConfigurationTellsInGeneralRows, right = true
  respected := gnbDuResourceConfigurationAtWork
  broken := gnbDuResourceConfigurationAtWork.denying "it configures resources of IAB"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationTellsInGeneral.watch : Watch gnbDuResourceConfigurationTellsInGeneral where read := sentAfter "GNB-DU RESOURCE CONFIGURATION"

/-! ## 8.10.2.2 Successful Operation of gNB-DU Resource Configuration -/

/-- The gNB-CU sends a GNB-DU RESOURCE CONFIGURATION to the gNB-DU, which starts the procedure. -/
abbrev gnbDuResourceConfigurationPasses : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "8.10.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbDuResourceConfigurationAtWork
  broken := { gnbDuResourceConfigurationAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationPasses.watch : Watch gnbDuResourceConfigurationPasses where read := sentAfter "GNB-DU RESOURCE CONFIGURATION"

/-- The rows of the rule below. -/
def gnbDuResourceConfigurationHandlingRows : List Duty := [
  { deed := "sends GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", when := .fact "it can accept the configuration" },
  { deed := "sends GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", when := .not (.fact "it can accept the configuration"), yes := false },
  { ie := ["Activated Cells to Be Updated List", "IAB-DU Cell Resource Configuration-Mode-Info"], deed := "stores this configuration of the resources of the cell, and schedules by it in the cell, as in TS 38.213" },
  { ie := ["Child-Nodes List", "Child-Node Cells List", "NR CGI"], deed := "stores what the item gives on this cell of this child node, and schedules with it, as in clause 14 of TS 38.213" },
  { ie := ["Neighbour-Node Cells List", "NR CGI"], deed := "stores what the item gives on this cell, and uses it to manage cross link interference, to coordinate the resources in a semi-static way, or for both" },
  { ie := ["Neighbour-Node Cells List", "Peer Parent-Node Indicator"], deed := "considers that the cell is served by the peer parent node of the IAB-node that the two UE F1AP IDs of the item name", when := .is "Peer Parent-Node Indicator" ["true"] },
  { ie := ["Serving Cells List", "NR CGI"], deed := "stores what the item gives on this cell, and schedules with it, as in clause 14 of TS 38.213" }]

/-- What the gNB-DU does, and does not do, with a GNB-DU RESOURCE CONFIGURATION. -/
abbrev gnbDuResourceConfigurationHandling : Rule (Conduct "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "8.10.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbDuResourceConfigurationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuResourceConfigurationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration" }], deed := { what := "sends GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration" }], deed := { what := "sends GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationHandling.watch : Watch gnbDuResourceConfigurationHandling where read := conduct "GNB-DU RESOURCE CONFIGURATION"

/-! ## 8.10.2.B Unsuccessful Operation of gNB-DU Resource Configuration -/

/-- The rows of the rule below. -/
def gnbDuResourceConfigurationHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends GNB-DU RESOURCE CONFIGURATION FAILURE", when := .not (.fact "it can accept the configuration") },
  { deed := "sends GNB-DU RESOURCE CONFIGURATION FAILURE", when := .fact "it can accept the configuration", yes := false }]

/-- What the gNB-DU does, and does not do, with a GNB-DU RESOURCE CONFIGURATION. -/
abbrev gnbDuResourceConfigurationHandlingUnsuccessfully : Rule (Conduct "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "8.10.2.B Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbDuResourceConfigurationHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuResourceConfigurationHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration", yes := false }], deed := { what := "sends GNB-DU RESOURCE CONFIGURATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the configuration", yes := false }], deed := { what := "sends GNB-DU RESOURCE CONFIGURATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationHandlingUnsuccessfully.watch : Watch gnbDuResourceConfigurationHandlingUnsuccessfully where read := conduct "GNB-DU RESOURCE CONFIGURATION"

/-- The rows of the rule below.
Differs: FiveG.F1ap.bapMappingConfigurationFailureTellsUnsuccessfullyRows, it is about another message or comes from another clause -/
def gnbDuResourceConfigurationFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the configuration is not accepted" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbDuResourceConfigurationFailureAtWork : MessageSent "GNB-DU RESOURCE CONFIGURATION FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the gNB-DU resource configuration has failed" }, { what := "it tells why the configuration is not accepted", ie := ["Cause"] }] }

/-- What the gNB-DU says by a GNB-DU RESOURCE CONFIGURATION FAILURE, or by an IE in it, is so. -/
abbrev gnbDuResourceConfigurationFailureTellsUnsuccessfully : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "8.10.2.B Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells gnbDuResourceConfigurationFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells gnbDuResourceConfigurationFailureTellsUnsuccessfullyRows, right = true
  respected := gnbDuResourceConfigurationFailureAtWork
  broken := gnbDuResourceConfigurationFailureAtWork.denying "it tells why the configuration is not accepted"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationFailureTellsUnsuccessfully.watch : Watch gnbDuResourceConfigurationFailureTellsUnsuccessfully where read := sentAfter "GNB-DU RESOURCE CONFIGURATION FAILURE"

/-- The rows of the rule below. -/
def gnbDuResourceConfigurationFailureHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends GNB-DU RESOURCE CONFIGURATION", when := .both (.has "Time to wait") (.not (.fact "the time of the Time To Wait has passed since")), yes := false }]

/-- What the gNB-CU does, and does not do, with a GNB-DU RESOURCE CONFIGURATION FAILURE. -/
abbrev gnbDuResourceConfigurationFailureHandlingUnsuccessfully : Rule (Conduct "GNB-DU RESOURCE CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "8.10.2.B Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuResourceConfigurationFailureHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuResourceConfigurationFailureHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends GNB-DU RESOURCE CONFIGURATION", yes := false } }
  broken := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends GNB-DU RESOURCE CONFIGURATION" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationFailureHandlingUnsuccessfully.watch : Watch gnbDuResourceConfigurationFailureHandlingUnsuccessfully where read := conduct "GNB-DU RESOURCE CONFIGURATION FAILURE"

/-! ## 8.10.3.1 General of IAB TNL Address Allocation -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev iabTnlAddressRequestSignallingInGeneral : Rule (Signalled "IAB TNL Address Allocation") where
  sources := [⟨"38.473", "8.10.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"IAB TNL ADDRESS REQUEST", []⟩
  broken := ⟨"IAB TNL ADDRESS REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressRequestSignallingInGeneral.watch : Watch iabTnlAddressRequestSignallingInGeneral where read := signalled "IAB TNL Address Allocation" ["IAB TNL ADDRESS REQUEST", "IAB TNL ADDRESS RESPONSE", "IAB TNL ADDRESS FAILURE"]

/-! ## 8.10.3.2 Successful Operation of IAB TNL Address Allocation -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def iabTnlAddressRequestAtWork : MessageSent "IAB TNL ADDRESS REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7] }

/-- The gNB-CU sends a IAB TNL ADDRESS REQUEST to the gNB-DU, which starts the procedure. -/
abbrev iabTnlAddressRequestPasses : Rule (MessageSent "IAB TNL ADDRESS REQUEST") where
  sources := [⟨"38.473", "8.10.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := iabTnlAddressRequestAtWork
  broken := { iabTnlAddressRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressRequestPasses.watch : Watch iabTnlAddressRequestPasses where read := sentAfter "IAB TNL ADDRESS REQUEST"

/-- The rows of the rule below. -/
def iabTnlAddressRequestHandlingRows : List Duty := [
  { deed := "sends IAB TNL ADDRESS RESPONSE", when := .fact "it can accept the request" },
  { deed := "sends IAB TNL ADDRESS RESPONSE", when := .not (.fact "it can accept the request"), yes := false },
  { ie := ["IAB IPv4 Addresses Requested"], deed := "allocates the TNL addresses that it asks for" },
  { ie := ["IPv6 Address", "IAB IPv6 Addresses Requested"], deed := "allocates the IPv6 addresses that it asks for" },
  { ie := ["IPv6 Prefix", "IAB IPv6 Address Prefixes Requested"], deed := "allocates the prefixes of IPv6 addresses that it asks for" },
  { ie := ["IAB TNL Addresses To Remove List", "IAB TNL Address"], deed := "considers that the IAB-nodes no longer use this TNL address or this prefix" },
  { ie := ["IAB TNL Address Exception", "IAB TNL Address"], deed := "exempts this address from the filtering of TNL addresses and forwards the packets that have it, as in TS 38.401", when := .fact "the gNB-DU is an IAB-donor-DU", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a IAB TNL ADDRESS REQUEST. -/
abbrev iabTnlAddressRequestHandling : Rule (Conduct "IAB TNL ADDRESS REQUEST") where
  sources := [⟨"38.473", "8.10.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked iabTnlAddressRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked iabTnlAddressRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the request" }], deed := { what := "sends IAB TNL ADDRESS RESPONSE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the request" }], deed := { what := "sends IAB TNL ADDRESS RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressRequestHandling.watch : Watch iabTnlAddressRequestHandling where read := conduct "IAB TNL ADDRESS REQUEST"

/-- The rows of the rule below. -/
def iabTnlAddressResponseIncludesRows : List Inclusion := [
  { ie := ["IAB Allocated TNL Address List"], when := .inside "IAB TNL ADDRESS REQUEST" (.either (.either (.has "IAB IPv4 Addresses Requested") (.inside "IPv6 Address" (.has "IAB IPv6 Addresses Requested"))) (.inside "IPv6 Prefix" (.has "IAB IPv6 Address Prefixes Requested"))) }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def iabTnlAddressResponseAtWork : MessageSent "IAB TNL ADDRESS RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "IAB Allocated TNL Address List" [[num "IAB TNL Address" 7, word "IAB TNL Address Usage" "F1-C"]], group "IAB TNL ADDRESS REQUEST" [num "Transaction ID" 7, num "IAB IPv4 Addresses Requested" 7, group "IPv6 Address" [num "IAB IPv6 Addresses Requested" 7]]], facts := [{ what := "these TNL addresses are allocated to IAB-nodes" }, { what := "the address or the prefix that is allocated is for this use", ie := ["IAB Allocated TNL Address List", "IAB TNL Address Usage"], place := [1] }, { what := "it has the IPv4 addresses that the gNB-DU has allocated for the request", ie := ["IAB Allocated TNL Address List"] }, { what := "it has the IPv6 addresses, or the prefixes, that the gNB-DU has allocated for the request", ie := ["IAB Allocated TNL Address List"] }] }

/-- The IEs that the gNB-DU writes in a IAB TNL ADDRESS RESPONSE, or leaves out, in each case. -/
abbrev iabTnlAddressResponseIncludes : Rule (MessageSent "IAB TNL ADDRESS RESPONSE") where
  sources := [⟨"38.473", "8.10.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes iabTnlAddressResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes iabTnlAddressResponseIncludesRows, right = true
  respected := iabTnlAddressResponseAtWork
  broken := iabTnlAddressResponseAtWork.lacking [["IAB Allocated TNL Address List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressResponseIncludes.watch : Watch iabTnlAddressResponseIncludes where read := fun l => sentAfter "IAB TNL ADDRESS RESPONSE" l (earlier := ["IAB TNL ADDRESS REQUEST"])

/-- The rows of the rule below. -/
def iabTnlAddressResponseTellsRows : List Telling := [
  { ie := ["IAB Allocated TNL Address List"], fact := "it has the IPv4 addresses that the gNB-DU has allocated for the request", when := .inside "IAB TNL ADDRESS REQUEST" (.has "IAB IPv4 Addresses Requested") },
  { ie := ["IAB Allocated TNL Address List"], fact := "it has the IPv6 addresses, or the prefixes, that the gNB-DU has allocated for the request", when := .inside "IAB TNL ADDRESS REQUEST" (.either (.inside "IPv6 Address" (.has "IAB IPv6 Addresses Requested")) (.inside "IPv6 Prefix" (.has "IAB IPv6 Address Prefixes Requested"))) }]

/-- What the gNB-DU says by a IAB TNL ADDRESS RESPONSE, or by an IE in it, is so. -/
abbrev iabTnlAddressResponseTells : Rule (MessageSent "IAB TNL ADDRESS RESPONSE") where
  sources := [⟨"38.473", "8.10.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells iabTnlAddressResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells iabTnlAddressResponseTellsRows, right = true
  respected := iabTnlAddressResponseAtWork
  broken := iabTnlAddressResponseAtWork.denying "it has the IPv4 addresses that the gNB-DU has allocated for the request"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressResponseTells.watch : Watch iabTnlAddressResponseTells where read := fun l => sentAfter "IAB TNL ADDRESS RESPONSE" l (earlier := ["IAB TNL ADDRESS REQUEST"])

/-- The rows of the rule below. -/
def iabTnlAddressResponseHandlingRows : List Duty := [
  { ie := ["IAB Allocated TNL Address List"], deed := "ignores it", when := .inside "IAB TNL ADDRESS REQUEST" (.both (.both (.both (.both (.has "IAB TNL Addresses To Remove List") (.not (.has "IAB IPv4 Addresses Requested"))) (.not (.has "IPv6 Address"))) (.not (.has "IPv6 Prefix"))) (.not (.has "IAB TNL Address Exception"))) },
  { ie := ["IAB Allocated TNL Address List", "IAB TNL Address Usage"], deed := "considers it when it gives this TNL address to an IAB-node" },
  { ie := ["IAB Allocated TNL Address List", "IAB TNL Address"], deed := "considers that the address can serve for all traffic when it gives it to an IAB-node", when := .not (.has "IAB TNL Address Usage") }]

/-- What the gNB-CU does, and does not do, with a IAB TNL ADDRESS RESPONSE. -/
abbrev iabTnlAddressResponseHandling : Rule (Conduct "IAB TNL ADDRESS RESPONSE") where
  sources := [⟨"38.473", "8.10.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked iabTnlAddressResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked iabTnlAddressResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "IAB Allocated TNL Address List" [[num "IAB TNL Address" 7]], group "IAB TNL ADDRESS REQUEST" [num "Transaction ID" 7, list "IAB TNL Addresses To Remove List" [[num "IAB TNL Address" 7]]]], deed := { what := "ignores it", ie := ["IAB Allocated TNL Address List"] } }
  broken := { node := "gNB-CU", ies := [list "IAB Allocated TNL Address List" [[num "IAB TNL Address" 7]], group "IAB TNL ADDRESS REQUEST" [num "Transaction ID" 7, list "IAB TNL Addresses To Remove List" [[num "IAB TNL Address" 7]]]], deed := { what := "ignores it", yes := false, ie := ["IAB Allocated TNL Address List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressResponseHandling.watch : Watch iabTnlAddressResponseHandling where read := fun l => conduct "IAB TNL ADDRESS RESPONSE" l (earlier := ["IAB TNL ADDRESS REQUEST"])

/-! ## 8.10.3.C Unsuccessful Operation of IAB TNL Address Allocation -/

/-- The rows of the rule below. -/
def iabTnlAddressRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends IAB TNL ADDRESS FAILURE", when := .not (.fact "it can accept the request") },
  { deed := "sends IAB TNL ADDRESS FAILURE", when := .fact "it can accept the request", yes := false }]

/-- What the gNB-DU does, and does not do, with a IAB TNL ADDRESS REQUEST. -/
abbrev iabTnlAddressRequestHandlingUnsuccessfully : Rule (Conduct "IAB TNL ADDRESS REQUEST") where
  sources := [⟨"38.473", "8.10.3.C Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked iabTnlAddressRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked iabTnlAddressRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the request", yes := false }], deed := { what := "sends IAB TNL ADDRESS FAILURE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the request", yes := false }], deed := { what := "sends IAB TNL ADDRESS FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressRequestHandlingUnsuccessfully.watch : Watch iabTnlAddressRequestHandlingUnsuccessfully where read := conduct "IAB TNL ADDRESS REQUEST"

/-- The rows of the rule below. -/
def iabTnlAddressFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the request is not accepted" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def iabTnlAddressFailureAtWork : MessageSent "IAB TNL ADDRESS FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the allocation of TNL addresses for IAB has failed" }, { what := "it tells why the request is not accepted", ie := ["Cause"] }] }

/-- What the gNB-DU says by a IAB TNL ADDRESS FAILURE, or by an IE in it, is so. -/
abbrev iabTnlAddressFailureTellsUnsuccessfully : Rule (MessageSent "IAB TNL ADDRESS FAILURE") where
  sources := [⟨"38.473", "8.10.3.C Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells iabTnlAddressFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells iabTnlAddressFailureTellsUnsuccessfullyRows, right = true
  respected := iabTnlAddressFailureAtWork
  broken := iabTnlAddressFailureAtWork.denying "it tells why the request is not accepted"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressFailureTellsUnsuccessfully.watch : Watch iabTnlAddressFailureTellsUnsuccessfully where read := sentAfter "IAB TNL ADDRESS FAILURE"

/-- The rows of the rule below. -/
def iabTnlAddressFailureHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends IAB TNL ADDRESS REQUEST", when := .both (.has "Time to wait") (.not (.fact "the time of the Time To Wait has passed since")), yes := false }]

/-- What the gNB-CU does, and does not do, with a IAB TNL ADDRESS FAILURE. -/
abbrev iabTnlAddressFailureHandlingUnsuccessfully : Rule (Conduct "IAB TNL ADDRESS FAILURE") where
  sources := [⟨"38.473", "8.10.3.C Unsuccessful Operation"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked iabTnlAddressFailureHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked iabTnlAddressFailureHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends IAB TNL ADDRESS REQUEST", yes := false } }
  broken := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends IAB TNL ADDRESS REQUEST" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressFailureHandlingUnsuccessfully.watch : Watch iabTnlAddressFailureHandlingUnsuccessfully where read := conduct "IAB TNL ADDRESS FAILURE"

/-! ## 8.10.4.1 General of IAB UP Configuration Update -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev iabUpConfigurationUpdateRequestSignallingInGeneral : Rule (Signalled "IAB UP Configuration Update") where
  sources := [⟨"38.473", "8.10.4.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"IAB UP CONFIGURATION UPDATE REQUEST", []⟩
  broken := ⟨"IAB UP CONFIGURATION UPDATE REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestSignallingInGeneral.watch : Watch iabUpConfigurationUpdateRequestSignallingInGeneral where read := signalled "IAB UP Configuration Update" ["IAB UP CONFIGURATION UPDATE REQUEST", "IAB UP CONFIGURATION UPDATE RESPONSE", "IAB UP CONFIGURATION UPDATE FAILURE"]

/-! ## 8.10.4.2 Successful Operation of IAB UP Configuration Update -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def iabUpConfigurationUpdateRequestAtWork : MessageSent "IAB UP CONFIGURATION UPDATE REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "UL UP TNL Information to Update List" [[num "UL UP TNL Information" 7, num "New UL UP TNL Information" 7, num "BH Information" 7]], list "UL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]], facts := [{ what := "this was in use before the configuration update", ie := ["UL UP TNL Information to Update List", "UL UP TNL Information"], place := [1] }, { what := "this is in use after the configuration update", ie := ["UL UP TNL Information to Update List", "New UL UP TNL Information"], place := [1] }, { what := "the gNB-CU had this address for the UL GTP tunnel of F1-U before the update", ie := ["UL UP TNL Address to Update List", "Old TNL Address"], place := [1] }, { what := "this address replaces the old one", ie := ["UL UP TNL Address to Update List", "New TNL Address"], place := [1] }] }

/-- The gNB-CU sends a IAB UP CONFIGURATION UPDATE REQUEST to the gNB-DU, which starts the procedure. -/
abbrev iabUpConfigurationUpdateRequestPasses : Rule (MessageSent "IAB UP CONFIGURATION UPDATE REQUEST") where
  sources := [⟨"38.473", "8.10.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := iabUpConfigurationUpdateRequestAtWork
  broken := { iabUpConfigurationUpdateRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestPasses.watch : Watch iabUpConfigurationUpdateRequestPasses where read := sentAfter "IAB UP CONFIGURATION UPDATE REQUEST"

/-- The rows of the rule below. -/
def iabUpConfigurationUpdateRequestHandlingRows : List Duty := [
  { deed := "sends IAB UP CONFIGURATION UPDATE RESPONSE", when := .fact "it can perform at least one of the updates" },
  { deed := "sends IAB UP CONFIGURATION UPDATE RESPONSE", when := .not (.fact "it can perform at least one of the updates"), yes := false },
  { ie := ["UL UP TNL Information to Update List", "UL UP TNL Information"], deed := "maps the traffic of this F1-U GTP tunnel by the new BH Information of the item" },
  { ie := ["UL UP TNL Information to Update List", "New UL UP TNL Information"], deed := "puts it in the place of the information of the uplink F1-U GTP tunnel that the UL UP TNL Information of the item names" },
  { ie := ["UL UP TNL Address to Update List", "New TNL Address"], deed := "puts it in the place of the Old TNL Address for all the uplink F1-U GTP tunnels that have the old one" }]

/-- What the gNB-DU does, and does not do, with a IAB UP CONFIGURATION UPDATE REQUEST. -/
abbrev iabUpConfigurationUpdateRequestHandling : Rule (Conduct "IAB UP CONFIGURATION UPDATE REQUEST") where
  sources := [⟨"38.473", "8.10.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked iabUpConfigurationUpdateRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked iabUpConfigurationUpdateRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can perform at least one of the updates" }], deed := { what := "sends IAB UP CONFIGURATION UPDATE RESPONSE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can perform at least one of the updates" }], deed := { what := "sends IAB UP CONFIGURATION UPDATE RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestHandling.watch : Watch iabUpConfigurationUpdateRequestHandling where read := conduct "IAB UP CONFIGURATION UPDATE REQUEST"

/-- The rows of the rule below. -/
def iabUpConfigurationUpdateResponseHandlingRows : List Duty := [
  { ie := ["DL UP TNL Address to Update List", "New TNL Address"], deed := "puts it in the place of the Old TNL Address for all the downlink F1-U GTP tunnels that have the old one" }]

/-- What the gNB-CU does, and does not do, with a IAB UP CONFIGURATION UPDATE RESPONSE. -/
abbrev iabUpConfigurationUpdateResponseHandling : Rule (Conduct "IAB UP CONFIGURATION UPDATE RESPONSE") where
  sources := [⟨"38.473", "8.10.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked iabUpConfigurationUpdateResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked iabUpConfigurationUpdateResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "DL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]], deed := { what := "puts it in the place of the Old TNL Address for all the downlink F1-U GTP tunnels that have the old one", ie := ["DL UP TNL Address to Update List", "New TNL Address"], place := [1] } }
  broken := { node := "gNB-CU", ies := [list "DL UP TNL Address to Update List" [[num "Old TNL Address" 7, num "New TNL Address" 7]]], deed := { what := "puts it in the place of the Old TNL Address for all the downlink F1-U GTP tunnels that have the old one", yes := false, ie := ["DL UP TNL Address to Update List", "New TNL Address"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateResponseHandling.watch : Watch iabUpConfigurationUpdateResponseHandling where read := conduct "IAB UP CONFIGURATION UPDATE RESPONSE"

/-! ## 8.10.4.3 Unsuccessful Operation of IAB UP Configuration Update -/

/-- The rows of the rule below. -/
def iabUpConfigurationUpdateRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends IAB UP CONFIGURATION UPDATE FAILURE", when := .not (.fact "it can perform at least one of the updates") },
  { deed := "sends IAB UP CONFIGURATION UPDATE FAILURE", when := .fact "it can perform at least one of the updates", yes := false }]

/-- What the gNB-DU does, and does not do, with a IAB UP CONFIGURATION UPDATE REQUEST. -/
abbrev iabUpConfigurationUpdateRequestHandlingUnsuccessfully : Rule (Conduct "IAB UP CONFIGURATION UPDATE REQUEST") where
  sources := [⟨"38.473", "8.10.4.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked iabUpConfigurationUpdateRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked iabUpConfigurationUpdateRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can perform at least one of the updates", yes := false }], deed := { what := "sends IAB UP CONFIGURATION UPDATE FAILURE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can perform at least one of the updates", yes := false }], deed := { what := "sends IAB UP CONFIGURATION UPDATE FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestHandlingUnsuccessfully.watch : Watch iabUpConfigurationUpdateRequestHandlingUnsuccessfully where read := conduct "IAB UP CONFIGURATION UPDATE REQUEST"

/-- The rows of the rule below. -/
def iabUpConfigurationUpdateFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why no update is performed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def iabUpConfigurationUpdateFailureAtWork : MessageSent "IAB UP CONFIGURATION UPDATE FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the IAB UP configuration update has failed" }, { what := "it tells why no update is performed", ie := ["Cause"] }] }

/-- What the gNB-DU says by a IAB UP CONFIGURATION UPDATE FAILURE, or by an IE in it, is so. -/
abbrev iabUpConfigurationUpdateFailureTellsUnsuccessfully : Rule (MessageSent "IAB UP CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "8.10.4.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells iabUpConfigurationUpdateFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells iabUpConfigurationUpdateFailureTellsUnsuccessfullyRows, right = true
  respected := iabUpConfigurationUpdateFailureAtWork
  broken := iabUpConfigurationUpdateFailureAtWork.denying "it tells why no update is performed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateFailureTellsUnsuccessfully.watch : Watch iabUpConfigurationUpdateFailureTellsUnsuccessfully where read := sentAfter "IAB UP CONFIGURATION UPDATE FAILURE"

/-- The rows of the rule below. -/
def iabUpConfigurationUpdateFailureHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends IAB UP CONFIGURATION UPDATE REQUEST", when := .both (.has "Time to wait") (.not (.fact "the time of the Time To Wait has passed since")), yes := false }]

/-- What the gNB-CU does, and does not do, with a IAB UP CONFIGURATION UPDATE FAILURE. -/
abbrev iabUpConfigurationUpdateFailureHandlingUnsuccessfully : Rule (Conduct "IAB UP CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "8.10.4.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked iabUpConfigurationUpdateFailureHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked iabUpConfigurationUpdateFailureHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends IAB UP CONFIGURATION UPDATE REQUEST", yes := false } }
  broken := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends IAB UP CONFIGURATION UPDATE REQUEST" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateFailureHandlingUnsuccessfully.watch : Watch iabUpConfigurationUpdateFailureHandlingUnsuccessfully where read := conduct "IAB UP CONFIGURATION UPDATE FAILURE"

/-! ## 8.10.5.1 General of Mobile IAB F1 Setup Triggering -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev miabF1SetupTriggeringSignallingInGeneral : Rule (Signalled "Mobile IAB F1 Setup Triggering") where
  sources := [⟨"38.473", "8.10.5.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"MIAB F1 SETUP TRIGGERING", []⟩
  broken := ⟨"MIAB F1 SETUP TRIGGERING", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupTriggeringSignallingInGeneral.watch : Watch miabF1SetupTriggeringSignallingInGeneral where read := signalled "Mobile IAB F1 Setup Triggering" ["MIAB F1 SETUP TRIGGERING"]

/-! ## 8.10.5.2 Successful Operation of Mobile IAB F1 Setup Triggering -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def miabF1SetupTriggeringAtWork : MessageSent "MIAB F1 SETUP TRIGGERING" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "Target gNB ID" 7] }

/-- The gNB-CU sends a MIAB F1 SETUP TRIGGERING to the gNB-DU, which starts the procedure. -/
abbrev miabF1SetupTriggeringPasses : Rule (MessageSent "MIAB F1 SETUP TRIGGERING") where
  sources := [⟨"38.473", "8.10.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := miabF1SetupTriggeringAtWork
  broken := { miabF1SetupTriggeringAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupTriggeringPasses.watch : Watch miabF1SetupTriggeringPasses where read := sentAfter "MIAB F1 SETUP TRIGGERING"

/-- The rows of the rule below. -/
def miabF1SetupTriggeringHandlingRows : List Duty := [
  { ie := ["Target gNB ID"], deed := "has the target logical gNB-DU in the same place establish the TNL connection and set up F1 with the target IAB-donor-CU that it names", ifSupported := true },
  { ie := ["Target gNB IP Address"], deed := "has the target logical gNB-DU in the same place store the address and use it for the TNL connection with the target IAB-donor-CU", ifSupported := true },
  { ie := ["Target SeGW IP Address"], deed := "has the target logical gNB-DU in the same place store the address and use it for the security connection that protects F1 towards the target IAB-donor-CU", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a MIAB F1 SETUP TRIGGERING. -/
abbrev miabF1SetupTriggeringHandling : Rule (Conduct "MIAB F1 SETUP TRIGGERING") where
  sources := [⟨"38.473", "8.10.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked miabF1SetupTriggeringHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked miabF1SetupTriggeringHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "Target gNB ID" 7], found := [{ what := "supports it", ie := ["Target gNB ID"] }], deed := { what := "has the target logical gNB-DU in the same place establish the TNL connection and set up F1 with the target IAB-donor-CU that it names", ie := ["Target gNB ID"] } }
  broken := { node := "gNB-DU", ies := [num "Target gNB ID" 7], found := [{ what := "supports it", ie := ["Target gNB ID"] }], deed := { what := "has the target logical gNB-DU in the same place establish the TNL connection and set up F1 with the target IAB-donor-CU that it names", yes := false, ie := ["Target gNB ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupTriggeringHandling.watch : Watch miabF1SetupTriggeringHandling where read := conduct "MIAB F1 SETUP TRIGGERING"

/-! ## 8.10.6.1 General of Mobile IAB F1 Setup Outcome Notification -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev miabF1SetupOutcomeNotificationSignallingInGeneral : Rule (Signalled "Mobile IAB F1 Setup Outcome Notification") where
  sources := [⟨"38.473", "8.10.6.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"MIAB F1 SETUP OUTCOME NOTIFICATION", []⟩
  broken := ⟨"MIAB F1 SETUP OUTCOME NOTIFICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupOutcomeNotificationSignallingInGeneral.watch : Watch miabF1SetupOutcomeNotificationSignallingInGeneral where read := signalled "Mobile IAB F1 Setup Outcome Notification" ["MIAB F1 SETUP OUTCOME NOTIFICATION"]

/-! ## 8.10.6.2 Successful Operation of Mobile IAB F1 Setup Outcome Notification -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def miabF1SetupOutcomeNotificationAtWork : MessageSent "MIAB F1 SETUP OUTCOME NOTIFICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, word "F1 Setup Outcome" "success", list "Activated Cells Mapping List" [[num "NR CGI for Target Logical gNB-DU" 7, num "NR CGI for Source Logical gNB-DU" 7]], num "Target F1 Terminating IAB-Donor gNB ID" 7], facts := [{ what := "OAM triggered the migration of the mobile IAB-DU" }, { what := "this is the outcome of the F1 setup between the co-located target logical gNB-DU and a target F1-terminating IAB-donor-CU" }, { what := "these are activated cells", ie := ["Activated Cells Mapping List"] }, { what := "this activated cell belongs to the target logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Target Logical gNB-DU"], place := [1] }, { what := "this activated cell belongs to the source logical gNB-DU of the mobile IAB-node", ie := ["Activated Cells Mapping List", "NR CGI for Source Logical gNB-DU"], place := [1] }] }

/-- The gNB-DU sends a MIAB F1 SETUP OUTCOME NOTIFICATION to the gNB-CU, which starts the procedure. -/
abbrev miabF1SetupOutcomeNotificationPasses : Rule (MessageSent "MIAB F1 SETUP OUTCOME NOTIFICATION") where
  sources := [⟨"38.473", "8.10.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := miabF1SetupOutcomeNotificationAtWork
  broken := { miabF1SetupOutcomeNotificationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupOutcomeNotificationPasses.watch : Watch miabF1SetupOutcomeNotificationPasses where read := sentAfter "MIAB F1 SETUP OUTCOME NOTIFICATION"

/-- The rows of the rule below. -/
def miabF1SetupOutcomeNotificationHandlingRows : List Duty := [
  { ie := ["F1 Setup Outcome"], deed := "considers it as the outcome of the F1 setup of the target logical gNB-DU in the same place, for what follows of the migration of the mobile IAB-DU, as in TS 38.401", ifSupported := true },
  { ie := ["Activated Cells Mapping List"], deed := "takes it into account when it later hands over the UEs of this gNB-DU to the target logical gNB-DU in the same place", ifSupported := true },
  { ie := ["Target F1 Terminating IAB-Donor gNB ID"], deed := "takes it into account when it later hands over the UEs of this gNB-DU to the target logical gNB-DU in the same place", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a MIAB F1 SETUP OUTCOME NOTIFICATION. -/
abbrev miabF1SetupOutcomeNotificationHandling : Rule (Conduct "MIAB F1 SETUP OUTCOME NOTIFICATION") where
  sources := [⟨"38.473", "8.10.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked miabF1SetupOutcomeNotificationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked miabF1SetupOutcomeNotificationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [word "F1 Setup Outcome" "success"], found := [{ what := "supports it", ie := ["F1 Setup Outcome"] }], deed := { what := "considers it as the outcome of the F1 setup of the target logical gNB-DU in the same place, for what follows of the migration of the mobile IAB-DU, as in TS 38.401", ie := ["F1 Setup Outcome"] } }
  broken := { node := "gNB-CU", ies := [word "F1 Setup Outcome" "success"], found := [{ what := "supports it", ie := ["F1 Setup Outcome"] }], deed := { what := "considers it as the outcome of the F1 setup of the target logical gNB-DU in the same place, for what follows of the migration of the mobile IAB-DU, as in TS 38.401", yes := false, ie := ["F1 Setup Outcome"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupOutcomeNotificationHandling.watch : Watch miabF1SetupOutcomeNotificationHandling where read := conduct "MIAB F1 SETUP OUTCOME NOTIFICATION"

end FiveG.F1ap
