import FiveG.F1ap.Procedures

/-! F1AP, the update of the configuration of the gNB-CU: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.2.5.1 General of gNB-CU Configuration Update -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev gnbCuConfigurationUpdateSignallingInGeneral : Rule (Signalled "gNB-CU Configuration Update") where
  sources := [⟨"38.473", "8.2.5.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"GNB-CU CONFIGURATION UPDATE", []⟩
  broken := ⟨"GNB-CU CONFIGURATION UPDATE", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateSignallingInGeneral.watch : Watch gnbCuConfigurationUpdateSignallingInGeneral where read := signalled "gNB-CU Configuration Update" ["GNB-CU CONFIGURATION UPDATE", "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-CU CONFIGURATION UPDATE FAILURE"]

/-- The rows of the rule below.
Differs: FiveG.F1ap.gnbDuConfigurationUpdateHandlingInGeneralRows, it is about another message or comes from another clause -/
def gnbCuConfigurationUpdateHandlingInGeneralRows : List Duty := [
  { deed := "changes the contexts of the UEs that exist", yes := false }]

/-- What the gNB-DU does, and does not do, with a GNB-CU CONFIGURATION UPDATE. -/
abbrev gnbCuConfigurationUpdateHandlingInGeneral : Rule (Conduct "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbCuConfigurationUpdateHandlingInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateHandlingInGeneralRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], deed := { what := "changes the contexts of the UEs that exist", yes := false } }
  broken := { node := "gNB-DU", ies := [], deed := { what := "changes the contexts of the UEs that exist" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateHandlingInGeneral.watch : Watch gnbCuConfigurationUpdateHandlingInGeneral where read := conduct "GNB-CU CONFIGURATION UPDATE"

/-! ## 8.2.5.2 Successful Operation of gNB-CU Configuration Update -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbCuConfigurationUpdateAtWork : MessageSent "GNB-CU CONFIGURATION UPDATE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "NR PCI" 1, group "gNB-CU System Information" [list "SIB type to Be Updated List" [[num "SIB type" 2, raw "SIB message" [1], num "Value Tag" 1]]], num "Available PLMN List" 7, num "Extended Available PLMN List" 7, num "IAB Info IAB-donor-CU" 7, num "Available SNPN ID List" 7]], list "Neighbour Cell Information List" [[num "NR CGI" 7, group "SBFD Frequency Configuration" [group "SBFD-Subband-Allocation-r19" []], group "SSB Resource Configuration" [group "MeasTiming" []]]]], facts := [{ what := "more than 6 available PLMNs are to be signalled" }, { what := "these are the cells to activate or to modify", ie := ["Cells to be Activated List"] }, { what := "this is the physical cell ID of the cell", ie := ["Cells to be Activated List", "NR PCI"], place := [1] }, { what := "it is the RRC container with the system information that the gNB-CU owns", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }, { what := "the IAB-donor-CU sends this IAB-related configuration", ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Cells to be Activated List", "gNB-CU System Information"], place := [1] }, { what := "it has all the SIBs that are to be broadcast, and not only those that change", ie := ["Cells to be Activated List", "gNB-CU System Information", "SIB type to Be Updated List"], place := [1] }] }

/-- The gNB-CU sends a GNB-CU CONFIGURATION UPDATE to the gNB-DU, which starts the procedure. -/
abbrev gnbCuConfigurationUpdatePasses : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbCuConfigurationUpdateAtWork
  broken := { gnbCuConfigurationUpdateAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdatePasses.watch : Watch gnbCuConfigurationUpdatePasses where read := sentAfter "GNB-CU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateHandlingRows : List Duty := [
  { deed := "sends GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", when := .fact "it has updated the configuration data successfully" },
  { deed := "sends GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", when := .not (.fact "it has updated the configuration data successfully"), yes := false },
  { deed := "keeps the data for which the message has no IE as they are, and goes on using them on the interface" },
  { deed := "stores the updated data and uses them", when := .both (.fact "the TNL association is operational") (.not (.fact "a further update has changed these data")) },
  { ie := ["Cells to be Activated List", "NR CGI"], deed := "activates the cell", when := .not (.fact "the cell is already active") },
  { ie := ["Cells to be Activated List", "NR PCI"], deed := "gives this physical cell identity to the cell" },
  { ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU", "IAB STC Info"], deed := "applies it to the cell", ifSupported := true },
  { ie := ["Cells to be Activated List", "SSBs within the cell to be Activated List"], deed := "activates the SSB beams of the list", ifSupported := true },
  { ie := ["Cells to be Activated List", "SSBs within the cell to be Activated List"], deed := "activates another SSB beam of the cell than those of the list", ifSupported := true, yes := false },
  { ie := ["Cells to be Deactivated List", "NR CGI"], deed := "deactivates the cell" },
  { ie := ["Cells to be Activated List", "NR CGI"], deed := "updates the information of the cell with what the item gives", when := .fact "the cell is already active" },
  { ie := ["Cells Allowed to be Deactivated List"], deed := "considers that it may deactivate the SSB beams in the cells of the list to save energy", ifSupported := true },
  { ie := ["gNB-CU TNL Association To Add List"], deed := "establishes with it the TNL associations with the gNB-CU", ifSupported := true },
  { ie := ["gNB-CU TNL Association To Add List", "TNL Association Transport Layer Information"], deed := "takes 38472 as the port number of the endpoint", when := .inside "TNL Association Transport Layer Information" (.has "Endpoint-IP-address") },
  { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "starts to remove the TNL associations between the endpoints of the gNB-CU and those of the gNB-DU that the item gives", when := .has "TNL Association Transport Layer Address gNB-DU", ifSupported := true },
  { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "starts to remove all the TNL associations of the endpoints of the gNB-CU that the item gives", when := .not (.has "TNL Association Transport Layer Address gNB-DU"), ifSupported := true },
  { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "takes as the endpoint of the gNB-CU the one with this address and this port number", when := .inside "TNL Association Transport Layer Address" (.has "Endpoint-IP-address-and-port"), ifSupported := true },
  { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address"], deed := "takes as the endpoints of the gNB-CU all those with this address, whatever their port number", when := .inside "TNL Association Transport Layer Address" (.has "Endpoint-IP-address"), ifSupported := true },
  { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address gNB-DU"], deed := "takes as the endpoint of the gNB-DU the one with this address and this port number", when := .inside "TNL Association Transport Layer Address gNB-DU" (.has "Endpoint-IP-address-and-port"), ifSupported := true },
  { ie := ["gNB-CU TNL Association To Remove List", "TNL Association Transport Layer Address gNB-DU"], deed := "takes as the endpoints of the gNB-DU all those with this address, whatever their port number", when := .inside "TNL Association Transport Layer Address gNB-DU" (.has "Endpoint-IP-address"), ifSupported := true },
  { ie := ["gNB-CU TNL Association To Update List"], deed := "replaces by it what it had stored for the TNL associations concerned", ifSupported := true },
  { ie := ["gNB-CU TNL Association To Update List", "TNL Association Transport Layer Address"], deed := "takes as the endpoint of the gNB-CU the one with this address and this port number", when := .inside "TNL Association Transport Layer Address" (.has "Endpoint-IP-address-and-port"), ifSupported := true },
  { ie := ["gNB-CU TNL Association To Update List", "TNL Association Transport Layer Address"], deed := "takes as the endpoints of the gNB-CU all those with this address, whatever their port number", when := .inside "TNL Association Transport Layer Address" (.has "Endpoint-IP-address"), ifSupported := true },
  { ie := ["gNB-CU TNL Association To Add List", "TNL Association Usage"], deed := "uses it as TS 38.472 says", ifSupported := true },
  { ie := ["gNB-CU TNL Association To Update List", "TNL Association Usage"], deed := "uses it as TS 38.472 says", ifSupported := true },
  { ie := ["Protected E-UTRA Resources List"], deed := "protects these resources of the cells of the E-UTRA Cells List, for the spectrum that E-UTRA and NR share" },
  { ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "Protected E-UTRA Resource Indication"], deed := "considers it when it tells which allocation of resources it wants in the gNB-DU Resource Coordination" },
  { ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "Protected E-UTRA Resource Indication"], deed := "treats its content as valid", when := .not (.fact "a new update of it has come for this gNB-DU") },
  { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "replaces by it, with the Extended Available PLMN List if it is there, the whole list of available PLMNs that it has" },
  { ie := ["Cells to be Activated List", "Available PLMN List"], deed := "updates the system information that depends on the available PLMNs" },
  { ie := ["Cells to be Activated List", "Available SNPN ID List"], deed := "replaces by it the whole list of available SNPNs that it has" },
  { ie := ["Cells to be Activated List", "Available SNPN ID List"], deed := "updates the system information that depends on the available SNPNs" },
  { ie := ["Neighbour Cell Information List"], deed := "uses it to manage cross link interference, or to coordinate the power of NR-DC, or for both" },
  { ie := ["Neighbour Cell Information List"], deed := "treats its content as valid", when := .not (.fact "an update of it has come for the same cell") },
  { ie := ["Neighbour Cell Information List", "NR CGI"], deed := "removes the information that it had stored on this neighbour cell", when := .not (.has "Intended TDD DL-UL Configuration") },
  { ie := ["Transport Layer Address Info"], deed := "takes it into account to establish IPSec tunnels", ifSupported := true },
  { ie := ["Uplink BH Non-UP Traffic Mapping"], deed := "uses it to map the uplink traffic that is not user plane traffic", ifSupported := true },
  { ie := ["Cells to be barred List", "IAB Barred"], deed := "takes from it whether the cell lets IAB-nodes access", ifSupported := true },
  { ie := ["BAP Address"], deed := "stores it, and uses it as TS 38.340 says", ifSupported := true },
  { ie := ["gNB-CU Name"], deed := "stores it, or updates what it had, and uses it as the human readable name of the gNB-CU", when := .has "Extended gNB-CU Name", yes := false },
  { ie := ["Cells to be barred List", "Mobile IAB Barred"], deed := "takes from it whether the cell lets mobile IAB-nodes access", ifSupported := true },
  { ie := ["On-demand SIB1 Cell"], deed := "starts or stops the operation of SIB1 on demand in the cell, as the indicator of the item tells", ifSupported := true },
  { ie := ["Predicted CCO Assistance Information"], deed := "discards the Predicted CCO Assistance Information that it had received before with the same list of cells and beams", when := .both (.inside "Predicted CCO Assistance Information" (.is "Predicted CCO Issue" ["cancel"])) (.fact "it had received one before for the same list of cells and beams") },
  { ie := ["Predicted CCO Assistance Information"], deed := "assumes that the issue will come shortly after the message", when := .not (.inside "Predicted CCO Assistance Information" (.has "Time for Predicted CCO Issue")) },
  { ie := ["Neighbour Future Coverage Modification Notification"], deed := "takes it into account for the optimisation of coverage and capacity", ifSupported := true },
  { ie := ["Neighbour Future Coverage Modification Notification", "Future Coverage Modification Cause"], deed := "considers that the future changes of coverage listed there are cancelled, as in TS 38.401", when := .is "Future Coverage Modification Cause" ["cancel"] }]

/-- What the gNB-DU does, and does not do, with a GNB-CU CONFIGURATION UPDATE. -/
abbrev gnbCuConfigurationUpdateHandling : Rule (Conduct "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbCuConfigurationUpdateHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it has updated the configuration data successfully" }], deed := { what := "sends GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it has updated the configuration data successfully" }], deed := { what := "sends GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateHandling.watch : Watch gnbCuConfigurationUpdateHandling where read := conduct "GNB-CU CONFIGURATION UPDATE"

/-- The rows of the rule below.
Differs: FiveG.F1ap.gnbDuConfigurationUpdateAcknowledgeIncludesRows, it is about another message or comes from another clause -/
def gnbCuConfigurationUpdateIncludesRows : List Inclusion := [
  { ie := ["Cells to be Activated List", "gNB-CU System Information"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" }]

/-- The IEs that the gNB-CU writes in a GNB-CU CONFIGURATION UPDATE, or leaves out, in each case. -/
abbrev gnbCuConfigurationUpdateIncludes : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes gnbCuConfigurationUpdateIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes gnbCuConfigurationUpdateIncludesRows, right = true
  respected := gnbCuConfigurationUpdateAtWork
  broken := gnbCuConfigurationUpdateAtWork.lacking [["Cells to be Activated List", "gNB-CU System Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateIncludes.watch : Watch gnbCuConfigurationUpdateIncludes where read := sentAfter "GNB-CU CONFIGURATION UPDATE"

/-- The rows of the rule below.
Differs: FiveG.F1ap.gnbDuConfigurationUpdateAcknowledgeTellsRows, it is about another message or comes from another clause -/
def gnbCuConfigurationUpdateTellsRows : List Telling := [
  { ie := ["Cells to be Activated List", "gNB-CU System Information", "SIB type to Be Updated List"], fact := "it has all the SIBs that are to be broadcast, and not only those that change" }]

/-- What the gNB-CU says by a GNB-CU CONFIGURATION UPDATE, or by an IE in it, is so. -/
abbrev gnbCuConfigurationUpdateTells : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells gnbCuConfigurationUpdateTellsRows ≠ []
  demands x := ∀ right ∈ x.tells gnbCuConfigurationUpdateTellsRows, right = true
  respected := gnbCuConfigurationUpdateAtWork
  broken := gnbCuConfigurationUpdateAtWork.denying "it has all the SIBs that are to be broadcast, and not only those that change"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateTells.watch : Watch gnbCuConfigurationUpdateTells where read := sentAfter "GNB-CU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateHandlingAdvisedRows : List Duty := [
  { ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "Protected E-UTRA Resource Indication"], deed := "passes it to the lower layers and uses it to coordinate the resources of the cells" },
  { ie := ["Predicted CCO Assistance Information"], deed := "cancels these future coverage states for the same list of cells and beams, as in TS 38.401", when := .both (.both (.inside "Predicted CCO Assistance Information" (.is "Predicted CCO Issue" ["cancel"])) (.fact "it had received one before for the same list of cells and beams")) (.fact "it has not applied yet the future coverage states for this issue") },
  { ie := ["Predicted CCO Assistance Information", "Time for Predicted CCO Issue"], deed := "takes it into account to choose when the future configuration of its cells, and beams if any, begins" },
  { ie := ["Predicted CCO Assistance Information"], deed := "applies a future configuration of its cells, and beams if any, as soon as it can", when := .not (.inside "Predicted CCO Assistance Information" (.has "Time for Predicted CCO Issue")) }]

/-- What the gNB-DU should do with a GNB-CU CONFIGURATION UPDATE. -/
abbrev gnbCuConfigurationUpdateHandlingAdvised : Rule (Conduct "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.asked gnbCuConfigurationUpdateHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [list "Protected E-UTRA Resources List" [[num "Spectrum Sharing Group ID" 1, list "E-UTRA Cells List" [[word "EUTRA Cell ID" "0000000000000000000000000000", group "Served E-UTRA Cell Information" [group "FDD" [group "FDD Info" [num "UL Offset to Point A" 1, num "DL Offset to Point A" 1]], raw "Protected E-UTRA Resource Indication" [1]]]]]]], deed := { what := "passes it to the lower layers and uses it to coordinate the resources of the cells", ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "Protected E-UTRA Resource Indication"], place := [1, 1] } }
  broken := { node := "gNB-DU", ies := [list "Protected E-UTRA Resources List" [[num "Spectrum Sharing Group ID" 1, list "E-UTRA Cells List" [[word "EUTRA Cell ID" "0000000000000000000000000000", group "Served E-UTRA Cell Information" [group "FDD" [group "FDD Info" [num "UL Offset to Point A" 1, num "DL Offset to Point A" 1]], raw "Protected E-UTRA Resource Indication" [1]]]]]]], deed := { what := "passes it to the lower layers and uses it to coordinate the resources of the cells", yes := false, ie := ["Protected E-UTRA Resources List", "E-UTRA Cells List", "Served E-UTRA Cell Information", "Protected E-UTRA Resource Indication"], place := [1, 1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateHandlingAdvised.watch : Watch gnbCuConfigurationUpdateHandlingAdvised where read := conduct "GNB-CU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateHandlingAllowedRows : List Duty := [
  { ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], deed := "determines with it a new configuration of cells, of beams or of both", when := .fact "the gNB-DU serves the cell" },
  { ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], deed := "adjusts with it the coverage of its own cells", when := .not (.fact "the gNB-DU serves the cell") },
  { ie := ["CCO Assistance Information"], deed := "considers that the SSB beams that it lists are deactivated to save energy", when := .inside "CCO Assistance Information" (.is "CCO issue detection" ["network energy saving"]) },
  { ie := ["Cells for SON List"], deed := "stores it, or updates what it had stored" },
  { ie := ["Cells for SON List", "NR CGI"], deed := "adjusts the PRACH configuration of this served cell" },
  { ie := ["Cells for SON List", "Neighbour NR Cells for SON List"], deed := "considers the PRACH configurations of these neighbours when it adjusts that of the served cell" },
  { ie := ["gNB-CU Name"], deed := "stores it, or updates what it had, and uses it as the human readable name of the gNB-CU", when := .not (.has "Extended gNB-CU Name") },
  { ie := ["Extended gNB-CU Name"], deed := "stores it, or updates what it had, and uses it as the human readable name of the gNB-CU" },
  { ie := ["Predicted CCO Assistance Information"], deed := "determines with it a future configuration of its cells, and of beams if any", when := .not (.inside "Predicted CCO Assistance Information" (.is "Predicted CCO Issue" ["cancel"])) }]

/-- What the gNB-DU may do with a GNB-CU CONFIGURATION UPDATE. -/
abbrev gnbCuConfigurationUpdateHandlingAllowed : Rule (Conduct "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked gnbCuConfigurationUpdateHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [group "CCO Assistance Information" [list "Affected Cells and Beams" [[num "NR CGI" 7]]]], found := [{ what := "the gNB-DU serves the cell", ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], place := [1] }], deed := { what := "determines with it a new configuration of cells, of beams or of both", ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], place := [1] } }
  broken := { node := "gNB-DU", ies := [group "CCO Assistance Information" [list "Affected Cells and Beams" [[num "NR CGI" 7]]]], found := [{ what := "the gNB-DU serves the cell", ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], place := [1] }], deed := { what := "determines with it a new configuration of cells, of beams or of both", yes := false, ie := ["CCO Assistance Information", "Affected Cells and Beams", "NR CGI"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateHandlingAllowed.watch : Watch gnbCuConfigurationUpdateHandlingAllowed where read := conduct "GNB-CU CONFIGURATION UPDATE"

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateAcknowledgeHandlingRows : List Duty := [
  { deed := "stores the updated data and uses them", when := .both (.fact "the TNL association is operational") (.not (.fact "a further update has changed these data")) },
  { ie := ["Cells with SSBs Activated List", "SSBs activated List"], deed := "considers these SSB beams as activated" },
  { ie := ["Cells Failed to be Activated List", "NR CGI"], deed := "considers that the cell is out of service, as TS 38.401 defines it" },
  { ie := ["Transport Layer Address Info"], deed := "takes it into account to establish IPSec tunnels", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE. -/
abbrev gnbCuConfigurationUpdateAcknowledgeHandling : Rule (Conduct "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbCuConfigurationUpdateAcknowledgeHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateAcknowledgeHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [], found := [{ what := "the TNL association is operational" }, { what := "a further update has changed these data", yes := false }], deed := { what := "stores the updated data and uses them" } }
  broken := { node := "gNB-CU", ies := [], found := [{ what := "the TNL association is operational" }, { what := "a further update has changed these data", yes := false }], deed := { what := "stores the updated data and uses them", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgeHandling.watch : Watch gnbCuConfigurationUpdateAcknowledgeHandling where read := conduct "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateAcknowledgeIncludesRows : List Inclusion := [
  { ie := ["Cells with SSBs Activated List"], when := .fact "at least one SSB beam that the gNB-CU asked for is activated" },
  { ie := ["Cells with SSBs Activated List"], when := .not (.fact "at least one SSB beam that the gNB-CU asked for is activated"), yes := false },
  { ie := ["Dedicated SI Delivery Needed UE List"], when := .both (.inside "GNB-CU CONFIGURATION UPDATE" (.inside "Cells to be Activated List" (.has "gNB-CU System Information"))) (.fact "some UEs cannot receive the system information by broadcast") },
  { ie := ["gNB-CU TNL Association Setup List"], when := .both (.inside "GNB-CU CONFIGURATION UPDATE" (.has "gNB-CU TNL Association To Add List")) (.fact "it has established one of these TNL associations") },
  { ie := ["gNB-CU TNL Association Failed to Setup List"], when := .both (.inside "GNB-CU CONFIGURATION UPDATE" (.has "gNB-CU TNL Association To Add List")) (.fact "it has failed to establish one of these TNL associations") }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbCuConfigurationUpdateAcknowledgeAtWork : MessageSent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "Cells Failed to be Activated List" [[num "NR CGI" 7, num "Cause" 7]], list "gNB-CU TNL Association Setup List" [[num "TNL Association Transport Layer Address" 7]], list "gNB-CU TNL Association Failed to Setup List" [[num "TNL Association Transport Layer Address" 7, num "Cause" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]], group "GNB-CU CONFIGURATION UPDATE" [num "Transaction ID" 7, list "Cells to be Activated List" [[num "NR CGI" 7, num "gNB-CU System Information" 7]], list "gNB-CU TNL Association To Add List" [[num "TNL Association Transport Layer Information" 7, word "TNL Association Usage" "ue"]]]], facts := [{ what := "the update of the information of the F1-C interface instance is acknowledged" }, { what := "these are the cells whose activation failed", ie := ["Cells Failed to be Activated List"] }, { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Setup List", "TNL Association Transport Layer Address"], place := [1] }, { what := "this transport layer address is one of the gNB-CU", ie := ["gNB-CU TNL Association Failed to Setup List", "TNL Association Transport Layer Address"], place := [1] }, { what := "at least one SSB beam that the gNB-CU asked for is activated", yes := false, ie := ["Cells with SSBs Activated List"] }, { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "it has established one of these TNL associations", ie := ["gNB-CU TNL Association Setup List"] }, { what := "it has failed to establish one of these TNL associations", ie := ["gNB-CU TNL Association Failed to Setup List"] }, { what := "the UEs of the list are those that cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "it has established the TNL association with this address", ie := ["gNB-CU TNL Association Setup List"] }, { what := "it has failed to establish the TNL association with this address", ie := ["gNB-CU TNL Association Failed to Setup List"] }] }

/-- The IEs that the gNB-DU writes in a GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE, or leaves out, in each case. -/
abbrev gnbCuConfigurationUpdateAcknowledgeIncludes : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes gnbCuConfigurationUpdateAcknowledgeIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes gnbCuConfigurationUpdateAcknowledgeIncludesRows, right = true
  respected := gnbCuConfigurationUpdateAcknowledgeAtWork
  broken := gnbCuConfigurationUpdateAcknowledgeAtWork.lacking [["Dedicated SI Delivery Needed UE List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgeIncludes.watch : Watch gnbCuConfigurationUpdateAcknowledgeIncludes where read := fun l => sentAfter "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE" l (earlier := ["GNB-CU CONFIGURATION UPDATE"])

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateAcknowledgeTellsRows : List Telling := [
  { ie := ["Dedicated SI Delivery Needed UE List"], fact := "the UEs of the list are those that cannot receive the system information by broadcast" },
  { ie := ["gNB-CU TNL Association Setup List"], fact := "it has established the TNL association with this address" },
  { ie := ["gNB-CU TNL Association Failed to Setup List"], fact := "it has failed to establish the TNL association with this address" }]

/-- What the gNB-DU says by a GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE, or by an IE in it, is so. -/
abbrev gnbCuConfigurationUpdateAcknowledgeTells : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells gnbCuConfigurationUpdateAcknowledgeTellsRows ≠ []
  demands x := ∀ right ∈ x.tells gnbCuConfigurationUpdateAcknowledgeTellsRows, right = true
  respected := gnbCuConfigurationUpdateAcknowledgeAtWork
  broken := gnbCuConfigurationUpdateAcknowledgeAtWork.denying "the UEs of the list are those that cannot receive the system information by broadcast"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgeTells.watch : Watch gnbCuConfigurationUpdateAcknowledgeTells where read := sentAfter "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE"

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateAcknowledgeHandlingAdvisedRows : List Duty := [
  { ie := ["Dedicated SI Delivery Needed UE List"], deed := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message" }]

/-- What the gNB-CU should do with a GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE. -/
abbrev gnbCuConfigurationUpdateAcknowledgeHandlingAdvised : Rule (Conduct "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.5.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked gnbCuConfigurationUpdateAcknowledgeHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateAcknowledgeHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], deed := { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", ie := ["Dedicated SI Delivery Needed UE List"] } }
  broken := { node := "gNB-CU", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], deed := { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", yes := false, ie := ["Dedicated SI Delivery Needed UE List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateAcknowledgeHandlingAdvised.watch : Watch gnbCuConfigurationUpdateAcknowledgeHandlingAdvised where read := conduct "GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE"

/-! ## 8.2.5.3 Unsuccessful Operation of gNB-CU Configuration Update -/

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends GNB-CU CONFIGURATION UPDATE FAILURE", when := .not (.fact "it can accept the update") },
  { deed := "sends GNB-CU CONFIGURATION UPDATE FAILURE", when := .fact "it can accept the update", yes := false }]

/-- What the gNB-DU does, and does not do, with a GNB-CU CONFIGURATION UPDATE. -/
abbrev gnbCuConfigurationUpdateHandlingUnsuccessfully : Rule (Conduct "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbCuConfigurationUpdateHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the update", yes := false }], deed := { what := "sends GNB-CU CONFIGURATION UPDATE FAILURE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the update", yes := false }], deed := { what := "sends GNB-CU CONFIGURATION UPDATE FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateHandlingUnsuccessfully.watch : Watch gnbCuConfigurationUpdateHandlingUnsuccessfully where read := conduct "GNB-CU CONFIGURATION UPDATE"

/-- The rows of the rule below.
Differs: FiveG.F1ap.gnbDuConfigurationUpdateFailureTellsUnsuccessfullyRows, it is about another message or comes from another clause -/
def gnbCuConfigurationUpdateFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the update is not accepted" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbCuConfigurationUpdateFailureAtWork : MessageSent "GNB-CU CONFIGURATION UPDATE FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the gNB-CU Configuration Update has failed" }, { what := "it tells why the update is not accepted", ie := ["Cause"] }] }

/-- What the gNB-DU says by a GNB-CU CONFIGURATION UPDATE FAILURE, or by an IE in it, is so. -/
abbrev gnbCuConfigurationUpdateFailureTellsUnsuccessfully : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "8.2.5.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells gnbCuConfigurationUpdateFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells gnbCuConfigurationUpdateFailureTellsUnsuccessfullyRows, right = true
  respected := gnbCuConfigurationUpdateFailureAtWork
  broken := gnbCuConfigurationUpdateFailureAtWork.denying "it tells why the update is not accepted"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateFailureTellsUnsuccessfully.watch : Watch gnbCuConfigurationUpdateFailureTellsUnsuccessfully where read := sentAfter "GNB-CU CONFIGURATION UPDATE FAILURE"

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateFailureHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends GNB-CU CONFIGURATION UPDATE", when := .both (.has "Time to wait") (.not (.fact "the time of the Time To Wait has passed since")), yes := false }]

/-- What the gNB-CU does, and does not do, with a GNB-CU CONFIGURATION UPDATE FAILURE. -/
abbrev gnbCuConfigurationUpdateFailureHandlingUnsuccessfully : Rule (Conduct "GNB-CU CONFIGURATION UPDATE FAILURE") where
  sources := [⟨"38.473", "8.2.5.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbCuConfigurationUpdateFailureHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateFailureHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends GNB-CU CONFIGURATION UPDATE", yes := false } }
  broken := { node := "gNB-CU", ies := [num "Cause" 7, num "Time to wait" 7], found := [{ what := "the time of the Time To Wait has passed since", yes := false }], deed := { what := "sends GNB-CU CONFIGURATION UPDATE" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateFailureHandlingUnsuccessfully.watch : Watch gnbCuConfigurationUpdateFailureHandlingUnsuccessfully where read := conduct "GNB-CU CONFIGURATION UPDATE FAILURE"

/-! ## 8.2.5.4 Abnormal Conditions of gNB-CU Configuration Update -/

/-- The rows of the rule below. -/
def gnbCuConfigurationUpdateHandlingAbnormallyRows : List Duty := [
  { ie := ["Predicted CCO Assistance Information"], deed := "ignores the Predicted CCO Assistance Information of the message", when := .both (.inside "Predicted CCO Assistance Information" (.is "Predicted CCO Issue" ["cancel"])) (.not (.fact "it had received one before for the same list of cells and beams")) },
  { ie := ["Predicted CCO Assistance Information"], deed := "discards the Predicted CCO Assistance Information of the message", when := .both (.inside "Predicted CCO Assistance Information" (.has "Predicted Affected Cells and Beams")) (.fact "the list has cells or beams that the gNB-DU does not serve") },
  { ie := ["Neighbour Future Coverage Modification Notification"], deed := "discards the Neighbour Future Coverage Modification Notification of the message", when := .fact "the list has cells or beams that the gNB-DU serves" },
  { ie := ["CCO Assistance Information"], deed := "discards the CCO Assistance Information of the message", when := .both (.both (.inside "CCO Assistance Information" (.has "Affected Cells and Beams")) (.not (.inside "CCO Assistance Information" (.has "CCO issue detection")))) (.fact "the gNB-DU serves a cell of the Affected Cells and Beams") },
  { ie := ["CCO Assistance Information"], deed := "discards the CCO Assistance Information of the message", when := .both (.inside "CCO Assistance Information" (.has "CCO issue detection")) (.not (.inside "CCO Assistance Information" (.has "Affected Cells and Beams"))) }]

/-- What the gNB-DU does, and does not do, with a GNB-CU CONFIGURATION UPDATE. -/
abbrev gnbCuConfigurationUpdateHandlingAbnormally : Rule (Conduct "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.2.5.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbCuConfigurationUpdateHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbCuConfigurationUpdateHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [group "Predicted CCO Assistance Information" [word "Predicted CCO Issue" "cancel", num "Predicted Affected Cells and Beams" 7]], found := [{ what := "it had received one before for the same list of cells and beams", yes := false, ie := ["Predicted CCO Assistance Information"] }], deed := { what := "ignores the Predicted CCO Assistance Information of the message", ie := ["Predicted CCO Assistance Information"] } }
  broken := { node := "gNB-DU", ies := [group "Predicted CCO Assistance Information" [word "Predicted CCO Issue" "cancel", num "Predicted Affected Cells and Beams" 7]], found := [{ what := "it had received one before for the same list of cells and beams", yes := false, ie := ["Predicted CCO Assistance Information"] }], deed := { what := "ignores the Predicted CCO Assistance Information of the message", yes := false, ie := ["Predicted CCO Assistance Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdateHandlingAbnormally.watch : Watch gnbCuConfigurationUpdateHandlingAbnormally where read := conduct "GNB-CU CONFIGURATION UPDATE"

end FiveG.F1ap
