import FiveG.F1ap.Procedures

/-! F1AP, the update of the configuration of the gNB-DU: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.2.4.1 General of gNB-DU Configuration Update -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev gnbDuConfigurationUpdateSignallingInGeneral : Rule (Signalled "gNB-DU Configuration Update") where
  sources := [⟨"38.473", "8.2.4.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"GNB-DU CONFIGURATION UPDATE", []⟩
  broken := ⟨"GNB-DU CONFIGURATION UPDATE", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateSignallingInGeneral.watch : Watch gnbDuConfigurationUpdateSignallingInGeneral where read := signalled "gNB-DU Configuration Update" ["GNB-DU CONFIGURATION UPDATE", "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-DU CONFIGURATION UPDATE FAILURE"]

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateHandlingInGeneralRows : List Duty := [
  { deed := "changes the contexts of the UEs that exist", yes := false }]

/-- What the gNB-CU does, and does not do, with a GNB-DU CONFIGURATION UPDATE. -/
abbrev gnbDuConfigurationUpdateHandlingInGeneral : Rule (Conduct "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuConfigurationUpdateHandlingInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuConfigurationUpdateHandlingInGeneralRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [], deed := { what := "changes the contexts of the UEs that exist", yes := false } }
  broken := { node := "gNB-CU", ies := [], deed := { what := "changes the contexts of the UEs that exist" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateHandlingInGeneral.watch : Watch gnbDuConfigurationUpdateHandlingInGeneral where read := conduct "GNB-DU CONFIGURATION UPDATE"

/-! ## 8.2.4.2 Successful Operation of gNB-DU Configuration Update -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbDuConfigurationUpdateAtWork : MessageSent "GNB-DU CONFIGURATION UPDATE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], list "Served Cells To Modify List" [[num "Old NR CGI" 7, group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]]]], list "Served Cells To Delete List" [[num "Old NR CGI" 7]], list "Cells Status List" [[num "NR CGI" 7, num "Service Status" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], facts := [{ what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] }, { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] }, { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] }, { what := "it has every active cell", ie := ["Cells Status List"] }, { what := "the update follows a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "gNB-DU System Information"], place := [1] }, { what := "the update follows a SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] }, { what := "it has just taken into operational use the data that the message updates" }] }

/-- The gNB-DU sends a GNB-DU CONFIGURATION UPDATE to the gNB-CU, which starts the procedure. -/
abbrev gnbDuConfigurationUpdatePasses : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbDuConfigurationUpdateAtWork
  broken := { gnbDuConfigurationUpdateAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdatePasses.watch : Watch gnbDuConfigurationUpdatePasses where read := sentAfter "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateTellsRows : List Telling := [
  { fact := "it has just taken into operational use the data that the message updates" }]

/-- What the gNB-DU says by a GNB-DU CONFIGURATION UPDATE, or by an IE in it, is so. -/
abbrev gnbDuConfigurationUpdateTells : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells gnbDuConfigurationUpdateTellsRows ≠ []
  demands x := ∀ right ∈ x.tells gnbDuConfigurationUpdateTellsRows, right = true
  respected := gnbDuConfigurationUpdateAtWork
  broken := gnbDuConfigurationUpdateAtWork.denying "it has just taken into operational use the data that the message updates"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateTells.watch : Watch gnbDuConfigurationUpdateTells where read := sentAfter "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateHandlingRows : List Duty := [
  { deed := "sends GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", when := .fact "it has updated the configuration data successfully" },
  { deed := "sends GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", when := .not (.fact "it has updated the configuration data successfully"), yes := false },
  { deed := "keeps the data for which the message has no IE as they are, and goes on using them on the interface" },
  { deed := "stores the updated data and uses them", when := .both (.fact "the TNL association is operational") (.not (.fact "a further update has changed these data")) },
  { ie := ["gNB-DU ID"], deed := "associates this association with the gNB-DU that has this ID", when := .fact "the message came over an SCTP association that is newly established" },
  { ie := ["Served Cells To Add List", "Served Cell Information"], deed := "adds the cell, as its Served Cell Information describes it" },
  { ie := ["Served Cells To Modify List", "Served Cell Information"], deed := "replaces the information of the cell named by the Old NR CGI by the Served Cell Information of the item" },
  { ie := ["Served Cells To Modify List", "gNB-DU System Information"], deed := "stores it in the place of what it had received before" },
  { ie := ["Served Cells To Delete List", "Old NR CGI"], deed := "deletes the information of the cell named by the Old NR CGI" },
  { ie := ["Cells Status List", "NR CGI"], deed := "updates the information about the cell, as TS 38.401 says" },
  { ie := ["Cells Status List", "Service Status", "Switching Off Ongoing"], deed := "uses it", when := .is "Service State" ["Out-of-Service"], yes := false },
  { ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], deed := "stores it in the place of the one that it had" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], deed := "stores it in the place of the one that it had" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], deed := "stores it in the place of the one that it had" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], deed := "stores it in the place of the one that it had" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], deed := "stores it in the place of the one that it had" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], deed := "stores it in the place of the one that it had" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Cell Direction"], deed := "takes the cell as one for both directions", when := .not (.has "Cell Direction"), evenAbsent := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Cell Direction"], deed := "takes the cell as one for both directions", when := .not (.has "Cell Direction"), evenAbsent := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "uses it to manage cross link interference, or to coordinate the power of NR-DC, or for both" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "uses it to manage cross link interference, or to coordinate the power of NR-DC, or for both" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "treats its content as valid", when := .not (.fact "the gNB-DU has sent an update of it for the same cell") },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "treats its content as valid", when := .not (.fact "the gNB-DU has sent an update of it for the same cell") },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Aggressor gNB Set ID"], deed := "takes it into account", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Aggressor gNB Set ID"], deed := "takes it into account", ifSupported := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Victim gNB Set ID"], deed := "takes it into account", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Victim gNB Set ID"], deed := "takes it into account", ifSupported := true },
  { ie := ["Transport Layer Address Info"], deed := "takes it into account to establish IPSec tunnels", ifSupported := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "SFN Offset"], deed := "derives from it the SFN0 offset of the cell", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "SFN Offset"], deed := "derives from it the SFN0 offset of the cell", ifSupported := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Served PLMNs", "TAI NSAG Support List"], deed := "uses it as TS 23.501 says", ifSupported := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Extended Served PLMNs List", "TAI NSAG Support List"], deed := "uses it as TS 23.501 says", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Served PLMNs", "TAI NSAG Support List"], deed := "uses it as TS 23.501 says", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Extended Served PLMNs List", "TAI NSAG Support List"], deed := "uses it as TS 23.501 says", ifSupported := true },
  { ie := ["Mobile IAB-MT User Location Information"], deed := "takes it into account when it reports to the AMF the location of a UE that the mobile IAB-node serves", ifSupported := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "XR Broadcast Information"], deed := "considers for the mobility and the paging of XR UEs that the cell admits no XR UE with 2 receive branches", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "XR Broadcast Information"], deed := "considers for the mobility and the paging of XR UEs that the cell admits no XR UE with 2 receive branches", ifSupported := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Provision"], deed := "uses the On-demand SIB1 Config in it to coordinate the transmission of SIB1 on demand, for the energy saving of TS 38.300", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Provision"], deed := "uses the On-demand SIB1 Config in it to coordinate the transmission of SIB1 on demand, for the energy saving of TS 38.300", ifSupported := true },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Stop provision"], deed := "stops the coordination of the transmission of SIB1 on demand, for the energy saving of TS 38.300", ifSupported := true },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Stop provision"], deed := "stops the coordination of the transmission of SIB1 on demand, for the energy saving of TS 38.300", ifSupported := true },
  { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "starts to remove the TNL associations between the endpoints of the gNB-DU and those of the gNB-CU that the item gives", when := .has "TNL Association Transport Layer Address gNB-CU", ifSupported := true },
  { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "starts to remove all the TNL associations of the endpoints of the gNB-DU that the item gives", when := .not (.has "TNL Association Transport Layer Address gNB-CU"), ifSupported := true },
  { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "takes as the endpoint of the gNB-DU the one with this address and this port number", when := .inside "TNL Association Transport Layer Address" (.has "Endpoint-IP-address-and-port"), ifSupported := true },
  { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "takes as the endpoints of the gNB-DU all those with this address, whatever their port number", when := .inside "TNL Association Transport Layer Address" (.has "Endpoint-IP-address"), ifSupported := true },
  { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address gNB-CU"], deed := "takes as the endpoint of the gNB-CU the one with this address and this port number", when := .inside "TNL Association Transport Layer Address gNB-CU" (.has "Endpoint-IP-address-and-port"), ifSupported := true },
  { ie := ["gNB-DU TNL Association To Remove List", "TNL Association Transport Layer Address gNB-CU"], deed := "takes as the endpoints of the gNB-CU all those with this address, whatever their port number", when := .inside "TNL Association Transport Layer Address gNB-CU" (.has "Endpoint-IP-address"), ifSupported := true },
  { ie := ["Coverage Modification Notification"], deed := "takes it into account for the optimisation of coverage and capacity and for the energy saving of the network", ifSupported := true },
  { ie := ["gNB-DU Name"], deed := "stores it, or updates what it had, and uses it as the human readable name of the gNB-DU", when := .has "Extended gNB-DU Name", yes := false },
  { ie := ["RRC Terminating IAB-Donor Related Info"], deed := "considers that the gNB-CU of the RRC-terminating IAB-donor with the gNB-ID of the IE has assigned the Mobile IAB-MT BAP Address", ifSupported := true },
  { ie := ["RRC Terminating IAB-Donor Related Info"], deed := "uses the address and the gNB-ID for the later IAB Transport Migration Management of the mobile IAB-node with that IAB-donor as needed, as in TS 38.423", ifSupported := true },
  { ie := ["Future Coverage Modification Notification"], deed := "takes it into account for the optimisation of coverage and capacity", when := .not (.fact "some of its causes, but not all, are \"cancel\""), ifSupported := true },
  { ie := ["Future Coverage Modification Notification"], deed := "considers that the gNB-DU has given up the future changes of coverage for the cells, and the beams if any, that it lists, as in TS 38.401", when := .fact "all its causes are \"cancel\"", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a GNB-DU CONFIGURATION UPDATE. -/
abbrev gnbDuConfigurationUpdateHandling : Rule (Conduct "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuConfigurationUpdateHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuConfigurationUpdateHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [], found := [{ what := "it has updated the configuration data successfully" }], deed := { what := "sends GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" } }
  broken := { node := "gNB-CU", ies := [], found := [{ what := "it has updated the configuration data successfully" }], deed := { what := "sends GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateHandling.watch : Watch gnbDuConfigurationUpdateHandling where read := conduct "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateIncludesRows : List Inclusion := [
  { ie := ["Served Cells To Add List", "gNB-DU System Information"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "NR PRACH Configuration", "UL PRACH Configuration", "L139", "L139 Info", "Root Sequence Index"] },
  { ie := ["Served Cells To Add List", "Served Cell Information", "NR PRACH Configuration", "SUL PRACH Configuration", "L139", "L139 Info", "Root Sequence Index"] },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "NR PRACH Configuration", "UL PRACH Configuration", "L139", "L139 Info", "Root Sequence Index"] },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "NR PRACH Configuration", "SUL PRACH Configuration", "L139", "L139 Info", "Root Sequence Index"] }]

/-- The IEs that the gNB-DU writes in a GNB-DU CONFIGURATION UPDATE, or leaves out, in each case. -/
abbrev gnbDuConfigurationUpdateIncludes : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes gnbDuConfigurationUpdateIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes gnbDuConfigurationUpdateIncludesRows, right = true
  respected := gnbDuConfigurationUpdateAtWork
  broken := gnbDuConfigurationUpdateAtWork.lacking [["Served Cells To Add List", "gNB-DU System Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateIncludes.watch : Watch gnbDuConfigurationUpdateIncludes where read := sentAfter "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateHandlingAdvisedRows : List Duty := [
  { ie := ["Dedicated SI Delivery Needed UE List"], deed := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Cell Direction"], deed := "takes from it whether the cell is for the uplink only or for the downlink only" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Cell Direction"], deed := "takes from it whether the cell is for the uplink only or for the downlink only" }]

/-- What the gNB-CU should do with a GNB-DU CONFIGURATION UPDATE. -/
abbrev gnbDuConfigurationUpdateHandlingAdvised : Rule (Conduct "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuConfigurationUpdateHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuConfigurationUpdateHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], deed := { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", ie := ["Dedicated SI Delivery Needed UE List"] } }
  broken := { node := "gNB-CU", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], deed := { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", yes := false, ie := ["Dedicated SI Delivery Needed UE List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateHandlingAdvised.watch : Watch gnbDuConfigurationUpdateHandlingAdvised where read := conduct "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateMayIncludeRows : List Inclusion := [
  { ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" }]

/-- The IEs that the gNB-DU may write in a GNB-DU CONFIGURATION UPDATE, each in its case. -/
abbrev gnbDuConfigurationUpdateMayInclude : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.includes gnbDuConfigurationUpdateMayIncludeRows ≠ []
  demands x := true ∈ x.includes gnbDuConfigurationUpdateMayIncludeRows
  respected := gnbDuConfigurationUpdateAtWork
  broken := gnbDuConfigurationUpdateAtWork.lacking [["Served Cells To Add List", "Served Cell Information", "RANAC"], ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], ["Served Cells To Modify List", "Served Cell Information", "RANAC"], ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateMayInclude.watch : Watch gnbDuConfigurationUpdateMayInclude where read := sentAfter "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateHandlingAllowedRows : List Duty := [
  { ie := ["Served Cells To Add List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "merges it with those received from other gNB-DUs" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], deed := "merges it with those received from other gNB-DUs" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "NR PRACH Configuration"], deed := "stores it" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "NR PRACH Configuration"], deed := "stores it" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "NR PRACH Configuration"], deed := "forwards it to other RAN nodes for the optimisation of RACH" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "NR PRACH Configuration"], deed := "forwards it to other RAN nodes for the optimisation of RACH" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "RedCap Broadcast Information"], deed := "stores it and uses it to choose a target cell for the mobility and the paging of RedCap UEs" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "RedCap Broadcast Information"], deed := "stores it and uses it to choose a target cell for the mobility and the paging of RedCap UEs" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "eRedCap Broadcast Information"], deed := "stores it and uses it to choose a target cell for the mobility and the paging of eRedCap UEs" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "eRedCap Broadcast Information"], deed := "stores it and uses it to choose a target cell for the mobility and the paging of eRedCap UEs" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Barring Exemption for Emergency Call Information"], deed := "stores it" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Barring Exemption for Emergency Call Information"], deed := "stores it" },
  { ie := ["Served Cells To Add List", "Served Cell Information", "Barring Exemption for Emergency Call Information"], deed := "considers that the cell offers emergency bearer services to UEs for which it is otherwise barred, as in TS 38.304" },
  { ie := ["Served Cells To Modify List", "Served Cell Information", "Barring Exemption for Emergency Call Information"], deed := "considers that the cell offers emergency bearer services to UEs for which it is otherwise barred, as in TS 38.304" },
  { ie := ["Coverage Modification Notification", "Coverage Modification Cause"], deed := "considers that the SSB beams that are deactivated are so for the energy saving of the network", when := .is "Coverage Modification Cause" ["network energy saving"] },
  { ie := ["gNB-DU Name"], deed := "stores it, or updates what it had, and uses it as the human readable name of the gNB-DU", when := .not (.has "Extended gNB-DU Name") },
  { ie := ["Extended gNB-DU Name"], deed := "stores it, or updates what it had, and uses it as the human readable name of the gNB-DU" }]

/-- What the gNB-CU may do with a GNB-DU CONFIGURATION UPDATE. -/
abbrev gnbDuConfigurationUpdateHandlingAllowed : Rule (Conduct "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuConfigurationUpdateHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "TDD" [group "TDD Info" [num "NR FreqInfo" 7, num "Transmission Bandwidth" 7, num "Intended TDD DL-UL Configuration" 7]], raw "Measurement Timing Configuration" [1]]]]], deed := { what := "merges it with those received from other gNB-DUs", ie := ["Served Cells To Add List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], place := [1] } }
  broken := { node := "gNB-CU", ies := [list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "TDD" [group "TDD Info" [num "NR FreqInfo" 7, num "Transmission Bandwidth" 7, num "Intended TDD DL-UL Configuration" 7]], raw "Measurement Timing Configuration" [1]]]]], deed := { what := "merges it with those received from other gNB-DUs", yes := false, ie := ["Served Cells To Add List", "Served Cell Information", "TDD", "TDD Info", "Intended TDD DL-UL Configuration"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateHandlingAllowed.watch : Watch gnbDuConfigurationUpdateHandlingAllowed where read := conduct "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateAcknowledgeHandlingRows : List Duty := [
  { deed := "stores the updated data and uses them", when := .both (.fact "the TNL association is operational") (.not (.fact "a further update has changed these data")) },
  { ie := ["Cells to be Activated List", "NR CGI"], deed := "activates the cell", when := .not (.fact "the cell is already active") },
  { ie := ["Cells to be Activated List", "NR PCI"], deed := "gives this physical cell identity to the cell" },
  { ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU", "IAB STC Info"], deed := "applies it to the cell", ifSupported := true },
  { ie := ["Cells to be Activated List", "NR CGI"], deed := "updates the information of the cell with what the item gives", when := .fact "the cell is already active" },
  { ie := ["Cells to be Deactivated List", "NR CGI"], deed := "deactivates the cell" },
  { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "replaces by it, with the Extended Available PLMN List if it is there, the whole list of available PLMNs that it has" },
  { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "updates the system information that depends on the available PLMNs" },
  { ie := ["Cells to be Activated List", "Available SNPN ID List"], deed := "replaces by it the whole list of available SNPNs that it has" },
  { ie := ["Cells to be Activated List", "Available SNPN ID List"], deed := "updates the system information that depends on the available SNPNs" },
  { ie := ["Transport Layer Address Info"], deed := "takes it into account to establish IPSec tunnels", ifSupported := true },
  { ie := ["Uplink BH Non-UP Traffic Mapping"], deed := "uses it to map the uplink traffic that is not user plane traffic", ifSupported := true },
  { ie := ["BAP Address"], deed := "stores it, and uses it as TS 38.340 says", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE. -/
abbrev gnbDuConfigurationUpdateAcknowledgeHandling : Rule (Conduct "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbDuConfigurationUpdateAcknowledgeHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuConfigurationUpdateAcknowledgeHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "the TNL association is operational" }, { what := "a further update has changed these data", yes := false }], deed := { what := "stores the updated data and uses them" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "the TNL association is operational" }, { what := "a further update has changed these data", yes := false }], deed := { what := "stores the updated data and uses them", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeHandling.watch : Watch gnbDuConfigurationUpdateAcknowledgeHandling where read := conduct "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateAcknowledgeIncludesRows : List Inclusion := [
  { ie := ["Cells to be Activated List", "gNB-CU System Information"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbDuConfigurationUpdateAcknowledgeAtWork : MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, group "gNB-CU System Information" [list "SIB type to Be Updated List" [[num "SIB type" 2, raw "SIB message" [1], num "Value Tag" 1]]], num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "Available SNPN ID List" 7, num "SSBs within the cell to be Activated List" 7]]], facts := [{ what := "more than 6 available PLMNs are to be signalled" }, { what := "the update of the information of the F1-C interface instance is acknowledged" }, { what := "these are the cells to activate", ie := ["Cells to be Activated List"] }, { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] }, { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }, { what := "it has all the SIBs that are to be broadcast, and not only those that change", ie := ["Cells to be Activated List", "gNB-CU System Information", "SIB type to Be Updated List"], place := [1] }] }

/-- The IEs that the gNB-CU writes in a GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE, or leaves out, in each case. -/
abbrev gnbDuConfigurationUpdateAcknowledgeIncludes : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes gnbDuConfigurationUpdateAcknowledgeIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes gnbDuConfigurationUpdateAcknowledgeIncludesRows, right = true
  respected := gnbDuConfigurationUpdateAcknowledgeAtWork
  broken := gnbDuConfigurationUpdateAcknowledgeAtWork.lacking [["Cells to be Activated List", "gNB-CU System Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeIncludes.watch : Watch gnbDuConfigurationUpdateAcknowledgeIncludes where read := sentAfter "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateAcknowledgeTellsRows : List Telling := [
  { ie := ["Cells to be Activated List", "gNB-CU System Information", "SIB type to Be Updated List"], fact := "it has all the SIBs that are to be broadcast, and not only those that change" }]

/-- What the gNB-CU says by a GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE, or by an IE in it, is so. -/
abbrev gnbDuConfigurationUpdateAcknowledgeTells : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells gnbDuConfigurationUpdateAcknowledgeTellsRows ≠ []
  demands x := ∀ right ∈ x.tells gnbDuConfigurationUpdateAcknowledgeTellsRows, right = true
  respected := gnbDuConfigurationUpdateAcknowledgeAtWork
  broken := gnbDuConfigurationUpdateAcknowledgeAtWork.denying "it has all the SIBs that are to be broadcast, and not only those that change"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeTells.watch : Watch gnbDuConfigurationUpdateAcknowledgeTells where read := sentAfter "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateAcknowledgeHandlingAllowedRows : List Duty := [
  { ie := ["Cells for SON List"], deed := "stores it, or updates what it had stored" },
  { ie := ["Cells for SON List", "NR CGI"], deed := "adjusts the PRACH configuration of this served cell" },
  { ie := ["Cells for SON List", "Neighbour NR Cells for SON List"], deed := "considers the PRACH configurations of these neighbours when it adjusts that of the served cell" }]

/-- What the gNB-DU may do with a GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE. -/
abbrev gnbDuConfigurationUpdateAcknowledgeHandlingAllowed : Rule (Conduct "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.4.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked gnbDuConfigurationUpdateAcknowledgeHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "Cells for SON List" 7], deed := { what := "stores it, or updates what it had stored", ie := ["Cells for SON List"] } }
  broken := { node := "gNB-DU", ies := [num "Cells for SON List" 7], deed := { what := "stores it, or updates what it had stored", yes := false, ie := ["Cells for SON List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateAcknowledgeHandlingAllowed.watch : Watch gnbDuConfigurationUpdateAcknowledgeHandlingAllowed where read := conduct "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE"

/-! ## 8.2.4.3 Unsuccessful Operation of gNB-DU Configuration Update -/

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends GNB-DU CONFIGURATION UPDATE FAILURE", when := .not (.fact "it can accept the update") },
  { deed := "sends GNB-DU CONFIGURATION UPDATE FAILURE", when := .fact "it can accept the update", yes := false }]

/-- What the gNB-CU does, and does not do, with a GNB-DU CONFIGURATION UPDATE. -/
abbrev gnbDuConfigurationUpdateHandlingUnsuccessfully : Rule (Conduct "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuConfigurationUpdateHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuConfigurationUpdateHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [], found := [{ what := "it can accept the update", yes := false }], deed := { what := "sends GNB-DU CONFIGURATION UPDATE FAILURE" } }
  broken := { node := "gNB-CU", ies := [], found := [{ what := "it can accept the update", yes := false }], deed := { what := "sends GNB-DU CONFIGURATION UPDATE FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateHandlingUnsuccessfully.watch : Watch gnbDuConfigurationUpdateHandlingUnsuccessfully where read := conduct "GNB-DU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the update is not accepted" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbDuConfigurationUpdateFailureAtWork : MessageSent "GNB-DU CONFIGURATION UPDATE FAILURE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the gNB-DU Configuration Update has failed" }, { what := "it tells why the update is not accepted", ie := ["Cause"] }] }

/-- What the gNB-CU says by a GNB-DU CONFIGURATION UPDATE FAILURE, or by an IE in it, is so. -/
abbrev gnbDuConfigurationUpdateFailureTellsUnsuccessfully : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "8.2.4.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells gnbDuConfigurationUpdateFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells gnbDuConfigurationUpdateFailureTellsUnsuccessfullyRows, right = true
  respected := gnbDuConfigurationUpdateFailureAtWork
  broken := gnbDuConfigurationUpdateFailureAtWork.denying "it tells why the update is not accepted"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateFailureTellsUnsuccessfully.watch : Watch gnbDuConfigurationUpdateFailureTellsUnsuccessfully where read := sentAfter "GNB-DU CONFIGURATION UPDATE FAILURE"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateFailureHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends GNB-DU CONFIGURATION UPDATE", when := .both (.has "Time to wait") (.not (.fact "the time of the Time To Wait has passed since")), yes := false }]

/-- What the gNB-DU does, and does not do, with a GNB-DU CONFIGURATION UPDATE FAILURE. -/
abbrev gnbDuConfigurationUpdateFailureHandlingUnsuccessfully : Rule (Conduct "GNB-DU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "8.2.4.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbDuConfigurationUpdateFailureHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuConfigurationUpdateFailureHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends GNB-DU CONFIGURATION UPDATE", yes := false } }
  broken := { node := "gNB-DU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends GNB-DU CONFIGURATION UPDATE" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateFailureHandlingUnsuccessfully.watch : Watch gnbDuConfigurationUpdateFailureHandlingUnsuccessfully where read := conduct "GNB-DU CONFIGURATION UPDATE FAILURE"

/-! ## 8.2.4.4 Abnormal Conditions of gNB-DU Configuration Update -/

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateHandlingAbnormallyRows : List Duty := [
  { ie := ["Future Coverage Modification Notification"], deed := "takes it into account for the optimisation of coverage and capacity", when := .fact "some of its causes, but not all, are \"cancel\"", yes := false },
  { ie := ["Future Coverage Modification Notification", "Time for Future Coverage Modification"], deed := "uses it", when := .is "Future Coverage Modification Cause" ["cancel"], yes := false }]

/-- What the gNB-CU does, and does not do, with a GNB-DU CONFIGURATION UPDATE. -/
abbrev gnbDuConfigurationUpdateHandlingAbnormally : Rule (Conduct "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.4.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuConfigurationUpdateHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuConfigurationUpdateHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "Future Coverage Modification Notification" 7], found := [{ what := "some of its causes, but not all, are \"cancel\"", ie := ["Future Coverage Modification Notification"] }], deed := { what := "takes it into account for the optimisation of coverage and capacity", yes := false, ie := ["Future Coverage Modification Notification"] } }
  broken := { node := "gNB-CU", ies := [num "Future Coverage Modification Notification" 7], found := [{ what := "some of its causes, but not all, are \"cancel\"", ie := ["Future Coverage Modification Notification"] }], deed := { what := "takes it into account for the optimisation of coverage and capacity", ie := ["Future Coverage Modification Notification"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateHandlingAbnormally.watch : Watch gnbDuConfigurationUpdateHandlingAbnormally where read := conduct "GNB-DU CONFIGURATION UPDATE"

end FiveG.F1ap
