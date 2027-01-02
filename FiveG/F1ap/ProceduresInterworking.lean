import FiveG.F1ap.Procedures

/-! F1AP, the coordination, the status, the removal and the load of the interface: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.2.6.1 General of gNB-DU Resource Coordination -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev gnbDuResourceCoordinationRequestSignallingInGeneral : Rule (Signalled "gNB-DU Resource Coordination") where
  sources := [⟨"38.473", "8.2.6.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"GNB-DU RESOURCE COORDINATION REQUEST", []⟩
  broken := ⟨"GNB-DU RESOURCE COORDINATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestSignallingInGeneral.watch : Watch gnbDuResourceCoordinationRequestSignallingInGeneral where read := signalled "gNB-DU Resource Coordination" ["GNB-DU RESOURCE COORDINATION REQUEST", "GNB-DU RESOURCE COORDINATION RESPONSE"]

/-- The rows of the rule below. -/
def gnbDuResourceCoordinationRequestOccasionsInGeneralRows : List Occasion := [
  { when := .not (.fact "it is to share spectrum between E-UTRA and NR"), yes := false }]

/-- When the gNB-CU sends a GNB-DU RESOURCE COORDINATION REQUEST, and when it does not. -/
abbrev gnbDuResourceCoordinationRequestOccasionsInGeneral : Rule (SendingMoment "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.2.6.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuResourceCoordinationRequestOccasionsInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuResourceCoordinationRequestOccasionsInGeneralRows, x.sent = yes
  respected := { node := "gNB-CU", known := [{ what := "it is to share spectrum between E-UTRA and NR", yes := false }], sent := false }
  broken := { node := "gNB-CU", known := [{ what := "it is to share spectrum between E-UTRA and NR", yes := false }], sent := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestOccasionsInGeneral.watch : Watch gnbDuResourceCoordinationRequestOccasionsInGeneral where read := moments "GNB-DU RESOURCE COORDINATION REQUEST"

/-! ## 8.2.6.2 Successful Operation of gNB-DU Resource Coordination -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbDuResourceCoordinationRequestAtWork : MessageSent "GNB-DU RESOURCE COORDINATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, word "Request type" "offer", group "E-UTRA - NR Cell Resource Coordination Request Container" [group "X2AP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" [], group "XnAP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" []], word "Ignore Coordination Request Container" "yes"], facts := [{ what := "this is the EN-DC case" }, { what := "this is an NG-RAN case" }, { what := "the coordination is initiated by the NR side", ie := ["Ignore Coordination Request Container"] }] }

/-- The gNB-CU sends a GNB-DU RESOURCE COORDINATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev gnbDuResourceCoordinationRequestPasses : Rule (MessageSent "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.2.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := gnbDuResourceCoordinationRequestAtWork
  broken := { gnbDuResourceCoordinationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestPasses.watch : Watch gnbDuResourceCoordinationRequestPasses where read := sentAfter "GNB-DU RESOURCE COORDINATION REQUEST"

/-- The rows of the rule below. -/
def gnbDuResourceCoordinationRequestHandlingRows : List Duty := [
  { ie := ["E-UTRA - NR Cell Resource Coordination Request Container"], deed := "extracts what is in it", when := .not (.is "Ignore Coordination Request Container" ["yes"]) },
  { deed := "sends GNB-DU RESOURCE COORDINATION RESPONSE" },
  { ie := ["E-UTRA - NR Cell Resource Coordination Request Container"], deed := "extracts what is in it", when := .is "Ignore Coordination Request Container" ["yes"], yes := false }]

/-- What the gNB-DU does, and does not do, with a GNB-DU RESOURCE COORDINATION REQUEST. -/
abbrev gnbDuResourceCoordinationRequestHandling : Rule (Conduct "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.2.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked gnbDuResourceCoordinationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuResourceCoordinationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "Request type" "offer", raw "E-UTRA - NR Cell Resource Coordination Request Container" [1]], deed := { what := "extracts what is in it", ie := ["E-UTRA - NR Cell Resource Coordination Request Container"] } }
  broken := { node := "gNB-DU", ies := [word "Request type" "offer", raw "E-UTRA - NR Cell Resource Coordination Request Container" [1]], deed := { what := "extracts what is in it", yes := false, ie := ["E-UTRA - NR Cell Resource Coordination Request Container"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestHandling.watch : Watch gnbDuResourceCoordinationRequestHandling where read := conduct "GNB-DU RESOURCE COORDINATION REQUEST"

/-- The rows of the rule below. -/
def gnbDuResourceCoordinationRequestIncludesRows : List Inclusion := [
  { ie := ["Ignore Coordination Request Container"], when := .fact "the coordination is initiated by the NR side" }]

/-- The IEs that the gNB-CU writes in a GNB-DU RESOURCE COORDINATION REQUEST, or leaves out, in each case. -/
abbrev gnbDuResourceCoordinationRequestIncludes : Rule (MessageSent "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.2.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes gnbDuResourceCoordinationRequestIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes gnbDuResourceCoordinationRequestIncludesRows, right = true
  respected := gnbDuResourceCoordinationRequestAtWork
  broken := gnbDuResourceCoordinationRequestAtWork.lacking [["Ignore Coordination Request Container"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestIncludes.watch : Watch gnbDuResourceCoordinationRequestIncludes where read := sentAfter "GNB-DU RESOURCE COORDINATION REQUEST"

/-- The rows of the rule below. -/
def gnbDuResourceCoordinationRequestValuesRows : List Content := [
  { ie := ["Ignore Coordination Request Container"], held := .oneOf [.word "yes"], when := .fact "the coordination is initiated by the NR side" }]

/-- The values that the gNB-CU gives to IEs of a GNB-DU RESOURCE COORDINATION REQUEST. -/
abbrev gnbDuResourceCoordinationRequestValues : Rule (MessageSent "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "8.2.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gnbDuResourceCoordinationRequestValuesRows, c.cases x ≠ []
  demands x := x.misfilled gnbDuResourceCoordinationRequestValuesRows = []
  respected := gnbDuResourceCoordinationRequestAtWork
  broken := { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, word "Request type" "offer", group "E-UTRA - NR Cell Resource Coordination Request Container" [group "X2AP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" [], group "XnAP E-UTRA - NR CELL RESOURCE COORDINATION REQUEST" []], word "Ignore Coordination Request Container" "another value"], facts := [{ what := "this is the EN-DC case" }, { what := "this is an NG-RAN case" }, { what := "the coordination is initiated by the NR side", ie := ["Ignore Coordination Request Container"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestValues.watch : Watch gnbDuResourceCoordinationRequestValues where read := sentAfter "GNB-DU RESOURCE COORDINATION REQUEST"

/-! ## 8.2.7.1 General of gNB-DU Status Indication -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def gnbDuStatusIndicationAtWork : MessageSent "GNB-DU STATUS INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, word "gNB-DU Overload Information" "overloaded"], facts := [{ what := "this is the overload status of the gNB-DU" }] }

/-- The gNB-DU sends a GNB-DU STATUS INDICATION to the gNB-CU, which starts the procedure. -/
abbrev gnbDuStatusIndicationPassesInGeneral : Rule (MessageSent "GNB-DU STATUS INDICATION") where
  sources := [⟨"38.473", "8.2.7.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := gnbDuStatusIndicationAtWork
  broken := { gnbDuStatusIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuStatusIndicationPassesInGeneral.watch : Watch gnbDuStatusIndicationPassesInGeneral where read := sentAfter "GNB-DU STATUS INDICATION"

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev gnbDuStatusIndicationSignallingInGeneral : Rule (Signalled "gNB-DU Status Indication") where
  sources := [⟨"38.473", "8.2.7.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"GNB-DU STATUS INDICATION", []⟩
  broken := ⟨"GNB-DU STATUS INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuStatusIndicationSignallingInGeneral.watch : Watch gnbDuStatusIndicationSignallingInGeneral where read := signalled "gNB-DU Status Indication" ["GNB-DU STATUS INDICATION"]

/-! ## 8.2.7.2 Successful Operation of gNB-DU Status Indication -/

/-- The rows of the rule below. -/
def gnbDuStatusIndicationHandlingRows : List Duty := [
  { ie := ["gNB-DU Overload Information"], deed := "takes measures to reduce the overload", when := .both (.is "gNB-DU Overload Information" ["overloaded"]) (.not (.fact "a new GNB-DU STATUS INDICATION has told that the overload is over")) },
  { ie := ["IAB Congestion Indication", "Child Node Identifier"], deed := "considers that the backhaul link between the gNB-DU and this child node is congested", when := .both (.fact "the gNB-DU is an IAB-DU or an IAB-donor-DU") (.not (.has "BH RLC CH List")), ifSupported := true },
  { ie := ["IAB Congestion Indication", "Child Node Identifier"], deed := "considers that these BH RLC channels are congested on the link towards this child node", when := .has "BH RLC CH List", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a GNB-DU STATUS INDICATION. -/
abbrev gnbDuStatusIndicationHandling : Rule (Conduct "GNB-DU STATUS INDICATION") where
  sources := [⟨"38.473", "8.2.7.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked gnbDuStatusIndicationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked gnbDuStatusIndicationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [word "gNB-DU Overload Information" "overloaded"], found := [{ what := "a new GNB-DU STATUS INDICATION has told that the overload is over", yes := false, ie := ["gNB-DU Overload Information"] }], deed := { what := "takes measures to reduce the overload", ie := ["gNB-DU Overload Information"] } }
  broken := { node := "gNB-CU", ies := [word "gNB-DU Overload Information" "overloaded"], found := [{ what := "a new GNB-DU STATUS INDICATION has told that the overload is over", yes := false, ie := ["gNB-DU Overload Information"] }], deed := { what := "takes measures to reduce the overload", yes := false, ie := ["gNB-DU Overload Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuStatusIndicationHandling.watch : Watch gnbDuStatusIndicationHandling where read := conduct "GNB-DU STATUS INDICATION"

/-! ## 8.2.8.1 General of F1 Removal -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev f1RemovalRequestSignallingInGeneral : Rule (Signalled "F1 Removal") where
  sources := [⟨"38.473", "8.2.8.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"F1 REMOVAL REQUEST", []⟩
  broken := ⟨"F1 REMOVAL REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalRequestSignallingInGeneral.watch : Watch f1RemovalRequestSignallingInGeneral where read := signalled "F1 Removal" ["F1 REMOVAL REQUEST", "F1 REMOVAL RESPONSE", "F1 REMOVAL FAILURE"]

/-- The rows of the rule below. -/
def f1RemovalResponseHandlingInGeneralRows : List Duty := [
  { deed := "erases the configuration data of the application that it has for this interface" }]

/-- What the node that receives it does, and does not do, with a F1 REMOVAL RESPONSE. -/
abbrev f1RemovalResponseHandlingInGeneral : Rule (Conduct "F1 REMOVAL RESPONSE") where
  sources := [⟨"38.473", "8.2.8.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked f1RemovalResponseHandlingInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked f1RemovalResponseHandlingInGeneralRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], deed := { what := "erases the configuration data of the application that it has for this interface" } }
  broken := { node := "gNB-DU", ies := [], deed := { what := "erases the configuration data of the application that it has for this interface", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalResponseHandlingInGeneral.watch : Watch f1RemovalResponseHandlingInGeneral where read := conduct "F1 REMOVAL RESPONSE"

/-! ## 8.2.8.2 Successful Operation of F1 Removal -/

/-- The rows of the rule below. -/
def f1RemovalRequestHandlingRows : List Duty := [
  { deed := "sends F1 REMOVAL RESPONSE", when := .fact "it can accept the removal of the interface instance" },
  { deed := "sends F1 REMOVAL RESPONSE", when := .not (.fact "it can accept the removal of the interface instance"), yes := false }]

/-- What the node that receives it does, and does not do, with a F1 REMOVAL REQUEST. -/
abbrev f1RemovalRequestHandling : Rule (Conduct "F1 REMOVAL REQUEST") where
  sources := [⟨"38.473", "8.2.8.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked f1RemovalRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked f1RemovalRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the removal of the interface instance" }], deed := { what := "sends F1 REMOVAL RESPONSE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the removal of the interface instance" }], deed := { what := "sends F1 REMOVAL RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalRequestHandling.watch : Watch f1RemovalRequestHandling where read := conduct "F1 REMOVAL REQUEST"

/-- The rows of the rule below. -/
def f1RemovalRequestHandlingAllowedRows : List Duty := [
  { deed := "removes all the resources of this interface instance", when := .fact "the other node has received the F1 REMOVAL RESPONSE" }]

/-- What the node that receives it may do with a F1 REMOVAL REQUEST. -/
abbrev f1RemovalRequestHandlingAllowed : Rule (Conduct "F1 REMOVAL REQUEST") where
  sources := [⟨"38.473", "8.2.8.2"⟩]
  strength := .may
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked f1RemovalRequestHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [], found := [{ what := "the other node has received the F1 REMOVAL RESPONSE" }], deed := { what := "removes all the resources of this interface instance" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "the other node has received the F1 REMOVAL RESPONSE" }], deed := { what := "removes all the resources of this interface instance", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalRequestHandlingAllowed.watch : Watch f1RemovalRequestHandlingAllowed where read := conduct "F1 REMOVAL REQUEST"

/-- The rows of the rule below. -/
def f1RemovalResponseHandlingAllowedRows : List Duty := [
  { deed := "starts to remove the TNL association with the other node, if it applies" },
  { deed := "removes all the resources of this interface instance" }]

/-- What the node that receives it may do with a F1 REMOVAL RESPONSE. -/
abbrev f1RemovalResponseHandlingAllowed : Rule (Conduct "F1 REMOVAL RESPONSE") where
  sources := [⟨"38.473", "8.2.8.2"⟩]
  strength := .may
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked f1RemovalResponseHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [], deed := { what := "starts to remove the TNL association with the other node, if it applies" } }
  broken := { node := "gNB-DU", ies := [], deed := { what := "starts to remove the TNL association with the other node, if it applies", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalResponseHandlingAllowed.watch : Watch f1RemovalResponseHandlingAllowed where read := conduct "F1 REMOVAL RESPONSE"

/-! ## 8.2.8.3 Unsuccessful Operation of F1 Removal -/

/-- The rows of the rule below. -/
def f1RemovalRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends F1 REMOVAL FAILURE", when := .not (.fact "it can accept the removal of the interface instance") },
  { deed := "sends F1 REMOVAL FAILURE", when := .fact "it can accept the removal of the interface instance", yes := false }]

/-- What the node that receives it does, and does not do, with a F1 REMOVAL REQUEST. -/
abbrev f1RemovalRequestHandlingUnsuccessfully : Rule (Conduct "F1 REMOVAL REQUEST") where
  sources := [⟨"38.473", "8.2.8.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked f1RemovalRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked f1RemovalRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the removal of the interface instance", yes := false }], deed := { what := "sends F1 REMOVAL FAILURE" } }
  broken := { node := "gNB-DU", ies := [], found := [{ what := "it can accept the removal of the interface instance", yes := false }], deed := { what := "sends F1 REMOVAL FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalRequestHandlingUnsuccessfully.watch : Watch f1RemovalRequestHandlingUnsuccessfully where read := conduct "F1 REMOVAL REQUEST"

/-- The rows of the rule below. -/
def f1RemovalFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the removal is not accepted" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def f1RemovalFailureAtWork : MessageSent "F1 REMOVAL FAILURE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the sender cannot accept the removal of the interface instance" }, { what := "it tells why the removal is not accepted", ie := ["Cause"] }] }

/-- What the node that sends it says by a F1 REMOVAL FAILURE, or by an IE in it, is so. -/
abbrev f1RemovalFailureTellsUnsuccessfully : Rule (MessageSent "F1 REMOVAL FAILURE") where
  sources := [⟨"38.473", "8.2.8.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.tells f1RemovalFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells f1RemovalFailureTellsUnsuccessfullyRows, right = true
  respected := f1RemovalFailureAtWork
  broken := f1RemovalFailureAtWork.denying "it tells why the removal is not accepted"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalFailureTellsUnsuccessfully.watch : Watch f1RemovalFailureTellsUnsuccessfully where read := sentAfter "F1 REMOVAL FAILURE"

/-! ## 8.2.9.1 General of Network Access Rate Reduction -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev networkAccessRateReductionSignallingInGeneral : Rule (Signalled "Network Access Rate Reduction") where
  sources := [⟨"38.473", "8.2.9.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"NETWORK ACCESS RATE REDUCTION", []⟩
  broken := ⟨"NETWORK ACCESS RATE REDUCTION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAccessRateReductionSignallingInGeneral.watch : Watch networkAccessRateReductionSignallingInGeneral where read := signalled "Network Access Rate Reduction" ["NETWORK ACCESS RATE REDUCTION"]

/-- The rows of the rule below. -/
def networkAccessRateReductionTellsInGeneralRows : List Telling := [
  { fact := "the rate at which UEs access the network has to come down from its present level" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def networkAccessRateReductionAtWork : MessageSent "NETWORK ACCESS RATE REDUCTION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "UAC Assistance Information" 7], facts := [{ what := "UEs have to access the network at a lower rate" }, { what := "the rate at which UEs access the network has to come down from its present level" }] }

/-- What the gNB-CU says by a NETWORK ACCESS RATE REDUCTION, or by an IE in it, is so. -/
abbrev networkAccessRateReductionTellsInGeneral : Rule (MessageSent "NETWORK ACCESS RATE REDUCTION") where
  sources := [⟨"38.473", "8.2.9.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells networkAccessRateReductionTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells networkAccessRateReductionTellsInGeneralRows, right = true
  respected := networkAccessRateReductionAtWork
  broken := networkAccessRateReductionAtWork.denying "the rate at which UEs access the network has to come down from its present level"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAccessRateReductionTellsInGeneral.watch : Watch networkAccessRateReductionTellsInGeneral where read := sentAfter "NETWORK ACCESS RATE REDUCTION"

/-! ## 8.2.9.2 Successful operation of Network Access Rate Reduction -/

/-- The gNB-CU sends a NETWORK ACCESS RATE REDUCTION to the gNB-DU, which starts the procedure. -/
abbrev networkAccessRateReductionPasses : Rule (MessageSent "NETWORK ACCESS RATE REDUCTION") where
  sources := [⟨"38.473", "8.2.9.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := networkAccessRateReductionAtWork
  broken := { networkAccessRateReductionAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAccessRateReductionPasses.watch : Watch networkAccessRateReductionPasses where read := sentAfter "NETWORK ACCESS RATE REDUCTION"

/-- The rows of the rule below. -/
def networkAccessRateReductionHandlingAdvisedRows : List Duty := [
  { ie := ["UAC Assistance Information"], deed := "sets with it the parameters of Unified Access Barring" },
  { ie := ["UAC Assistance Information", "NID"], deed := "identifies the SNPN by the NID together with the PLMN Identity" },
  { ie := ["UAC Assistance Information", "UAC PLMN List", "NID"], deed := "identifies the SNPN by the NID together with the PLMN Identity" }]

/-- What the gNB-DU should do with a NETWORK ACCESS RATE REDUCTION. -/
abbrev networkAccessRateReductionHandlingAdvised : Rule (Conduct "NETWORK ACCESS RATE REDUCTION") where
  sources := [⟨"38.473", "8.2.9.2"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.asked networkAccessRateReductionHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked networkAccessRateReductionHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "UAC Assistance Information" 7], deed := { what := "sets with it the parameters of Unified Access Barring", ie := ["UAC Assistance Information"] } }
  broken := { node := "gNB-DU", ies := [num "UAC Assistance Information" 7], deed := { what := "sets with it the parameters of Unified Access Barring", yes := false, ie := ["UAC Assistance Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAccessRateReductionHandlingAdvised.watch : Watch networkAccessRateReductionHandlingAdvised where read := conduct "NETWORK ACCESS RATE REDUCTION"

/-! ## 8.2.10.1 General of Resource Status Reporting Initiation -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev resourceStatusRequestSignallingInGeneral : Rule (Signalled "Resource Status Reporting Initiation") where
  sources := [⟨"38.473", "8.2.10.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"RESOURCE STATUS REQUEST", []⟩
  broken := ⟨"RESOURCE STATUS REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestSignallingInGeneral.watch : Watch resourceStatusRequestSignallingInGeneral where read := signalled "Resource Status Reporting Initiation" ["RESOURCE STATUS REQUEST", "RESOURCE STATUS RESPONSE", "RESOURCE STATUS FAILURE"]

/-! ## 8.2.10.2 Successful Operation of Resource Status Reporting Initiation -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def resourceStatusRequestAtWork : MessageSent "RESOURCE STATUS REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, word "Registration Request" "add", list "Cell To Report List" [[num "Cell ID" 7]], word "Reporting Periodicity" "500ms"], facts := [{ what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] }, { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] }, { what := "this is the kind of request for which the resource status is needed", ie := ["Registration Request"] }, { what := "the request applies to these cells", ie := ["Cell To Report List"] }, { what := "the Report Characteristics asks for measurements by cell", ie := ["Cell To Report List"] }] }

/-- The gNB-CU sends a RESOURCE STATUS REQUEST to the gNB-DU, which starts the procedure. -/
abbrev resourceStatusRequestPasses : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "8.2.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := resourceStatusRequestAtWork
  broken := { resourceStatusRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestPasses.watch : Watch resourceStatusRequestPasses where read := sentAfter "RESOURCE STATUS REQUEST"

/-- The rows of the rule below. -/
def resourceStatusRequestHandlingRows : List Duty := [
  { ie := ["Registration Request"], deed := "initiates the measurement with the parameters of the request", when := .both (.is "Registration Request" ["start"]) (.fact "it can provide everything that is requested") },
  { ie := ["Registration Request"], deed := "stops the measurements of all cells and ends the reporting", when := .is "Registration Request" ["stop"] },
  { ie := ["Registration Request"], deed := "adds the cells of the Cell To Report List to the measurements that it had initiated for these measurement IDs", when := .is "Registration Request" ["add"] },
  { ie := ["Cell To Report List", "Cell ID"], deed := "uses the item", when := .both (.top (.is "Registration Request" ["add"])) (.fact "the measurements are already initiated for this cell"), yes := false },
  { deed := "sends RESOURCE STATUS RESPONSE", when := .both (.both (.fact "it can provide everything that is requested") (.not (.fact "no bit of the Report Characteristics is 1"))) (.not (.both (.is "Registration Request" ["start"]) (.fact "a load reporting with this gNB-CU Measurement ID goes on, and was asked with another Transaction ID"))) },
  { deed := "sends RESOURCE STATUS RESPONSE", when := .not (.fact "it can provide everything that is requested"), yes := false },
  { deed := "sends RESOURCE STATUS RESPONSE", when := .fact "no bit of the Report Characteristics is 1", yes := false },
  { deed := "sends RESOURCE STATUS RESPONSE", when := .both (.is "Registration Request" ["start"]) (.fact "a load reporting with this gNB-CU Measurement ID goes on, and was asked with another Transaction ID"), yes := false },
  { ie := ["Reporting Periodicity"], deed := "takes it as the period of the reports on periodic measurements" },
  { deed := "sends RESOURCE STATUS UPDATE", when := .both (.not (.has "Reporting Periodicity")) (.fact "it has reported once"), yes := false }]

/-- What the gNB-DU does, and does not do, with a RESOURCE STATUS REQUEST. -/
abbrev resourceStatusRequestHandling : Rule (Conduct "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "8.2.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked resourceStatusRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"], found := [{ what := "it can provide everything that is requested", ie := ["Registration Request"] }], deed := { what := "initiates the measurement with the parameters of the request", ie := ["Registration Request"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"], found := [{ what := "it can provide everything that is requested", ie := ["Registration Request"] }], deed := { what := "initiates the measurement with the parameters of the request", yes := false, ie := ["Registration Request"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestHandling.watch : Watch resourceStatusRequestHandling where read := conduct "RESOURCE STATUS REQUEST"

/-- The rows of the rule below. -/
def resourceStatusRequestIncludesRows : List Inclusion := [
  { ie := ["Cell To Report List"], when := .both (.is "Registration Request" ["start"]) (.fact "the Report Characteristics asks for measurements by cell") },
  { ie := ["Cell To Report List"], when := .is "Registration Request" ["add"] }]

/-- The IEs that the gNB-CU writes in a RESOURCE STATUS REQUEST, or leaves out, in each case. -/
abbrev resourceStatusRequestIncludes : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "8.2.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes resourceStatusRequestIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes resourceStatusRequestIncludesRows, right = true
  respected := resourceStatusRequestAtWork
  broken := resourceStatusRequestAtWork.lacking [["Cell To Report List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestIncludes.watch : Watch resourceStatusRequestIncludes where read := sentAfter "RESOURCE STATUS REQUEST"

/-- The rows of the rule below. -/
def resourceStatusUpdateIncludesRows : List Inclusion := [
  { ie := ["Cell Measurement Result", "Radio Resource Status"], when := .top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1)) },
  { ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1))) (.fact "the cell supports more than one SSB") },
  { ie := ["Cell Measurement Result", "Radio Resource Status"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1))) (.fact "the cell supports more than one SSB") },
  { ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1))) (.fact "the request has an SSB To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Radio Resource Status"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1))) (.fact "the request has an SSB To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], when := .both (.both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1))) (.fact "the cell supports more than one slice")) (.fact "the request has a Slice To Report List for this cell"), ifSupported := true },
  { ie := ["Cell Measurement Result", "Radio Resource Status"], when := .both (.both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1))) (.fact "the cell supports more than one slice")) (.fact "the request has a Slice To Report List for this cell"), ifSupported := true },
  { ie := ["TNL Capacity Indicator"], when := .inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 2) },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group"], when := .top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3)) },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the cell supports more than one SSB") },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the cell supports more than one SSB") },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the cell supports more than one SSB") },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the request has an SSB To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the request has an SSB To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the request has an SSB To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Slice Available Capacity"], when := .both (.both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the cell supports more than one slice")) (.fact "the request has a Slice To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Slice Available Capacity", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], when := .both (.both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the cell supports more than one slice")) (.fact "the request has a Slice To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Slice Available Capacity", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Uplink"], when := .both (.both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 3))) (.fact "the cell supports more than one slice")) (.fact "the request has a Slice To Report List for this cell") },
  { ie := ["Hardware Load Indicator"], when := .inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 4) },
  { ie := ["Cell Measurement Result", "Number of Active UEs"], when := .top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 5)) },
  { ie := ["Cell Measurement Result", "NR-U Channel List"], when := .top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 6)) },
  { ie := ["Node Associated Info Result"], when := .inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 7) },
  { ie := ["Node Associated Info Result", "Energy Cost"], when := .top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 7)) }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def resourceStatusUpdateAtWork : MessageSent "RESOURCE STATUS UPDATE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Hardware Load Indicator" 7, num "TNL Capacity Indicator" 7, list "Cell Measurement Result" [[num "Cell ID" 7, group "Radio Resource Status" [list "SSB Area Radio Resource Status List" [[num "SSB Index" 1, num "SSB Area DL GBR PRB usage" 1, num "SSB Area UL GBR PRB usage" 1, num "SSB Area DL non-GBR PRB usage" 1, num "SSB Area UL non-GBR PRB usage" 1, num "SSB Area DL Total PRB usage" 1, num "SSB Area UL Total PRB usage" 1]], list "Slice Radio Resource List" [[num "PLMN Identity" 7, list "S-NSSAI Radio Resource Status List" [[num "S-NSSAI" 7, num "S-NSSAI DL GBR PRB usage" 1, num "S-NSSAI UL GBR PRB usage" 1, num "S-NSSAI DL non-GBR PRB usage" 1, num "S-NSSAI UL non-GBR PRB usage" 1, num "Slice DL Total PRB allocation" 1, num "Slice UL Total PRB allocation" 1]]]], group "MIMO PRB usage Information" [num "DL GBR PRB usage for MIMO" 1, num "UL GBR PRB usage for MIMO" 1, num "DL non-GBR PRB usage for MIMO" 1, num "UL non-GBR PRB usage for MIMO" 1, num "DL Total PRB usage for MIMO" 1, num "UL Total PRB usage for MIMO" 1]], group "Composite Available Capacity Group" [group "Composite Available Capacity Downlink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]], group "Composite Available Capacity Supplementary Uplink" [group "Capacity Value" [num "Capacity Value" 1, list "SSB Area Capacity Value List" [[num "SSB Index" 1, num "SSB Area Capacity Value" 1]]]]], list "Slice Available Capacity" [[num "PLMN Identity" 7, list "S-NSSAI Available Capacity List" [[num "S-NSSAI" 7, num "Slice Available Capacity Value Downlink" 1, num "Slice Available Capacity Value Uplink" 1]]]], num "Number of Active UEs" 7, list "NR-U Channel List" [[num "NR-U Channel ID" 1, num "Channel Occupancy Time Percentage DL" 1, below "Energy Detection Threshold DL" 100]]]], group "Node Associated Info Result" [num "Energy Cost" 1], group "RESOURCE STATUS REQUEST" [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, word "Registration Request" "start", word "Report Characteristics" "11111110000000000000000000000000"]], facts := [{ what := "these are results of the measurements asked for" }, { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] }, { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] }, { what := "in this part of the NR-U Channel Bandwidth, the access procedure for shared spectrum was performed during the last reporting period", ie := ["Cell Measurement Result", "NR-U Channel List", "NR-U Channel ID"], place := [1, 1] }, { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] }, { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] }, { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] }, { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] }, { what := "supports it", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"] }, { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] }, { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status"], place := [1] }, { what := "supports it", ie := ["Cell Measurement Result", "Radio Resource Status"] }, { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the cell supports more than one SSB", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the cell supports more than one slice", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] }, { what := "the request has a Slice To Report List for this cell", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] }, { what := "the cell supports MIMO", ie := ["Cell Measurement Result", "Radio Resource Status", "MIMO PRB usage Information"], place := [1] }, { what := "the list has all the SSB areas that the cell supports", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] }, { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] }, { what := "the list has only SSB areas of the SSB To Report List", ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], place := [1] }, { what := "the list has the slices that the request asks for", ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], place := [1] }, { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the request has an SSB To Report List for this cell", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], place := [1] }, { what := "it has the slices that the request asks for, each with its capacity relative to the Cell Capacity Class Value", ie := ["Cell Measurement Result", "Slice Available Capacity"], place := [1] }, { what := "its results are those of the measurements that the preceding initiation has successfully started" }] }

/-- The IEs that the gNB-DU writes in a RESOURCE STATUS UPDATE, or leaves out, in each case. -/
abbrev resourceStatusUpdateIncludes : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes resourceStatusUpdateIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes resourceStatusUpdateIncludesRows, right = true
  respected := resourceStatusUpdateAtWork
  broken := resourceStatusUpdateAtWork.lacking [["Cell Measurement Result", "Radio Resource Status"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateIncludes.watch : Watch resourceStatusUpdateIncludes where read := fun l => sentAfter "RESOURCE STATUS UPDATE" l (earlier := ["RESOURCE STATUS REQUEST"])

/-- The rows of the rule below. -/
def resourceStatusUpdateTellsRows : List Telling := [
  { ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], fact := "the list has all the SSB areas that the cell supports", when := .both (.fact "the cell supports more than one SSB") (.not (.fact "the request has an SSB To Report List for this cell")) },
  { ie := ["Cell Measurement Result", "Radio Resource Status", "SSB Area Radio Resource Status List"], fact := "the list has only SSB areas of the SSB To Report List", when := .fact "the request has an SSB To Report List for this cell" },
  { ie := ["Cell Measurement Result", "Radio Resource Status", "Slice Radio Resource List"], fact := "the list has the slices that the request asks for", when := .both (.fact "the cell supports more than one slice") (.fact "the request has a Slice To Report List for this cell") },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], fact := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", when := .both (.fact "the cell supports more than one SSB") (.not (.fact "the request has an SSB To Report List for this cell")) },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], fact := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", when := .both (.fact "the cell supports more than one SSB") (.not (.fact "the request has an SSB To Report List for this cell")) },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], fact := "the list has all the SSB areas that the cell supports, each with its capacity relative to the Cell Capacity Class Value", when := .both (.fact "the cell supports more than one SSB") (.not (.fact "the request has an SSB To Report List for this cell")) },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Capacity Value", "SSB Area Capacity Value List"], fact := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", when := .fact "the request has an SSB To Report List for this cell" },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Capacity Value", "SSB Area Capacity Value List"], fact := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", when := .fact "the request has an SSB To Report List for this cell" },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Capacity Value", "SSB Area Capacity Value List"], fact := "the list has the SSB areas that the request asks for, each with its capacity relative to the Cell Capacity Class Value", when := .fact "the request has an SSB To Report List for this cell" },
  { ie := ["Cell Measurement Result", "Slice Available Capacity"], fact := "it has the slices that the request asks for, each with its capacity relative to the Cell Capacity Class Value", when := .both (.fact "the cell supports more than one slice") (.fact "the request has a Slice To Report List for this cell") }]

/-- What the gNB-DU says by a RESOURCE STATUS UPDATE, or by an IE in it, is so. -/
abbrev resourceStatusUpdateTells : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells resourceStatusUpdateTellsRows ≠ []
  demands x := ∀ right ∈ x.tells resourceStatusUpdateTellsRows, right = true
  respected := resourceStatusUpdateAtWork
  broken := resourceStatusUpdateAtWork.denying "the list has only SSB areas of the SSB To Report List"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateTells.watch : Watch resourceStatusUpdateTells where read := sentAfter "RESOURCE STATUS UPDATE"

/-- The rows of the rule below. -/
def resourceStatusUpdateMayIncludeRows : List Inclusion := [
  { ie := ["Cell Measurement Result", "Radio Resource Status", "MIMO PRB usage Information"], when := .both (.top (.inside "RESOURCE STATUS REQUEST" (.bit "Report Characteristics" 1))) (.fact "the cell supports MIMO") }]

/-- The IEs that the gNB-DU may write in a RESOURCE STATUS UPDATE, each in its case. -/
abbrev resourceStatusUpdateMayInclude : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.10.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.includes resourceStatusUpdateMayIncludeRows ≠ []
  demands x := true ∈ x.includes resourceStatusUpdateMayIncludeRows
  respected := resourceStatusUpdateAtWork
  broken := resourceStatusUpdateAtWork.lacking [["Cell Measurement Result", "Radio Resource Status", "MIMO PRB usage Information"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateMayInclude.watch : Watch resourceStatusUpdateMayInclude where read := fun l => sentAfter "RESOURCE STATUS UPDATE" l (earlier := ["RESOURCE STATUS REQUEST"])

/-- The rows of the rule below. -/
def resourceStatusUpdateHandlingRows : List Duty := [
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Cell Capacity Class Value"], deed := "gives with it a weight to the available capacity that the Capacity Value tells" },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Uplink", "Cell Capacity Class Value"], deed := "gives with it a weight to the available capacity that the Capacity Value tells" },
  { ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Supplementary Uplink", "Cell Capacity Class Value"], deed := "gives with it a weight to the available capacity that the Capacity Value tells" }]

/-- What the gNB-CU does, and does not do, with a RESOURCE STATUS UPDATE. -/
abbrev resourceStatusUpdateHandling : Rule (Conduct "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked resourceStatusUpdateHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusUpdateHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, list "Cell Measurement Result" [[num "Cell ID" 7, group "Composite Available Capacity Group" [group "Composite Available Capacity Downlink" [num "Cell Capacity Class Value" 7, num "Capacity Value" 7], num "Composite Available Capacity Uplink" 7]]]], deed := { what := "gives with it a weight to the available capacity that the Capacity Value tells", ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Cell Capacity Class Value"], place := [1] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, list "Cell Measurement Result" [[num "Cell ID" 7, group "Composite Available Capacity Group" [group "Composite Available Capacity Downlink" [num "Cell Capacity Class Value" 7, num "Capacity Value" 7], num "Composite Available Capacity Uplink" 7]]]], deed := { what := "gives with it a weight to the available capacity that the Capacity Value tells", yes := false, ie := ["Cell Measurement Result", "Composite Available Capacity Group", "Composite Available Capacity Downlink", "Cell Capacity Class Value"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateHandling.watch : Watch resourceStatusUpdateHandling where read := conduct "RESOURCE STATUS UPDATE"

/-! ## 8.2.10.3 Unsuccessful Operation of Resource Status Reporting Initiation -/

/-- The rows of the rule below. -/
def resourceStatusRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends RESOURCE STATUS FAILURE", when := .not (.fact "it can provide everything that is requested") },
  { deed := "sends RESOURCE STATUS FAILURE", when := .both (.both (.fact "it can provide everything that is requested") (.not (.fact "no bit of the Report Characteristics is 1"))) (.not (.both (.is "Registration Request" ["start"]) (.fact "a load reporting with this gNB-CU Measurement ID goes on, and was asked with another Transaction ID"))), yes := false }]

/-- What the gNB-DU does, and does not do, with a RESOURCE STATUS REQUEST. -/
abbrev resourceStatusRequestHandlingUnsuccessfully : Rule (Conduct "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "8.2.10.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked resourceStatusRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"], found := [{ what := "it can provide everything that is requested", yes := false }], deed := { what := "sends RESOURCE STATUS FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"], found := [{ what := "it can provide everything that is requested", yes := false }], deed := { what := "sends RESOURCE STATUS FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestHandlingUnsuccessfully.watch : Watch resourceStatusRequestHandlingUnsuccessfully where read := conduct "RESOURCE STATUS REQUEST"

/-- The rows of the rule below. -/
def resourceStatusFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the measurements are not initiated" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def resourceStatusFailureAtWork : MessageSent "RESOURCE STATUS FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1, num "Cause" 7], facts := [{ what := "there is a measurement object asked for whose measurement cannot be started" }, { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] }, { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] }, { what := "it tells why the measurements are not initiated", ie := ["Cause"] }] }

/-- What the gNB-DU says by a RESOURCE STATUS FAILURE, or by an IE in it, is so. -/
abbrev resourceStatusFailureTellsUnsuccessfully : Rule (MessageSent "RESOURCE STATUS FAILURE") where
  sources := [⟨"38.473", "8.2.10.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells resourceStatusFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells resourceStatusFailureTellsUnsuccessfullyRows, right = true
  respected := resourceStatusFailureAtWork
  broken := resourceStatusFailureAtWork.denying "it tells why the measurements are not initiated"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusFailureTellsUnsuccessfully.watch : Watch resourceStatusFailureTellsUnsuccessfully where read := sentAfter "RESOURCE STATUS FAILURE"

/-! ## 8.2.10.4 Abnormal Conditions of Resource Status Reporting Initiation -/

/-- The rows of the rule below. -/
def resourceStatusRequestAllowedOccasionsAbnormallyRows : List Occasion := [
  { when := .both (.fact "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request") (.fact "the new request has the content and the Transaction ID of the previous one") }]

/-- When the gNB-CU may send a RESOURCE STATUS REQUEST. -/
abbrev resourceStatusRequestAllowedOccasionsAbnormally : Rule (SendingMoment "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "8.2.10.4"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked resourceStatusRequestAllowedOccasionsAbnormallyRows ≠ []
  demands x := x.sent = true
  respected := { node := "gNB-CU", known := [{ what := "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request" }, { what := "the new request has the content and the Transaction ID of the previous one" }], sent := true }
  broken := { node := "gNB-CU", known := [{ what := "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request" }, { what := "the new request has the content and the Transaction ID of the previous one" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestAllowedOccasionsAbnormally.watch : Watch resourceStatusRequestAllowedOccasionsAbnormally where read := moments "RESOURCE STATUS REQUEST"

/-- The rows of the rule below. -/
def resourceStatusRequestOccasionsAbnormallyRows : List Occasion := [
  { when := .both (.both (.fact "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request") (.fact "it starts the same procedure again")) (.not (.fact "the new request has the content and the Transaction ID of the previous one")), yes := false }]

/-- When the gNB-CU sends a RESOURCE STATUS REQUEST, and when it does not. -/
abbrev resourceStatusRequestOccasionsAbnormally : Rule (SendingMoment "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "8.2.10.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked resourceStatusRequestOccasionsAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusRequestOccasionsAbnormallyRows, x.sent = yes
  respected := { node := "gNB-CU", known := [{ what := "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request" }, { what := "it starts the same procedure again" }, { what := "the new request has the content and the Transaction ID of the previous one", yes := false }], sent := false }
  broken := { node := "gNB-CU", known := [{ what := "neither a RESOURCE STATUS RESPONSE nor a RESOURCE STATUS FAILURE has come for the previous request" }, { what := "it starts the same procedure again" }, { what := "the new request has the content and the Transaction ID of the previous one", yes := false }], sent := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestOccasionsAbnormally.watch : Watch resourceStatusRequestOccasionsAbnormally where read := moments "RESOURCE STATUS REQUEST"

/-- The rows of the rule below. -/
def resourceStatusRequestHandlingAbnormallyRows : List Duty := [
  { deed := "sends RESOURCE STATUS FAILURE", when := .fact "no bit of the Report Characteristics is 1" },
  { deed := "sends RESOURCE STATUS FAILURE", when := .both (.is "Registration Request" ["start"]) (.fact "a load reporting with this gNB-CU Measurement ID goes on, and was asked with another Transaction ID") }]

/-- What the gNB-DU does, and does not do, with a RESOURCE STATUS REQUEST. -/
abbrev resourceStatusRequestHandlingAbnormally : Rule (Conduct "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "8.2.10.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked resourceStatusRequestHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusRequestHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"], found := [{ what := "no bit of the Report Characteristics is 1" }], deed := { what := "sends RESOURCE STATUS FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU Measurement ID" 1, word "Registration Request" "start"], found := [{ what := "no bit of the Report Characteristics is 1" }], deed := { what := "sends RESOURCE STATUS FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestHandlingAbnormally.watch : Watch resourceStatusRequestHandlingAbnormally where read := conduct "RESOURCE STATUS REQUEST"

/-! ## 8.2.11.1 General of Resource Status Reporting -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev resourceStatusUpdateSignallingInGeneral : Rule (Signalled "Resource Status Reporting") where
  sources := [⟨"38.473", "8.2.11.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"RESOURCE STATUS UPDATE", []⟩
  broken := ⟨"RESOURCE STATUS UPDATE", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateSignallingInGeneral.watch : Watch resourceStatusUpdateSignallingInGeneral where read := signalled "Resource Status Reporting" ["RESOURCE STATUS UPDATE"]

/-- The gNB-DU sends a RESOURCE STATUS UPDATE to the gNB-CU, which starts the procedure. -/
abbrev resourceStatusUpdatePassesInGeneral : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.11.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := resourceStatusUpdateAtWork
  broken := { resourceStatusUpdateAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdatePassesInGeneral.watch : Watch resourceStatusUpdatePassesInGeneral where read := sentAfter "RESOURCE STATUS UPDATE"

/-- The rows of the rule below. -/
def resourceStatusUpdateOccasionsInGeneralRows : List Occasion := [
  { when := .not (.fact "a Resource Status Reporting Initiation has succeeded for these measurements"), yes := false }]

/-- When the gNB-DU sends a RESOURCE STATUS UPDATE, and when it does not. -/
abbrev resourceStatusUpdateOccasionsInGeneral : Rule (SendingMoment "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.11.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked resourceStatusUpdateOccasionsInGeneralRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusUpdateOccasionsInGeneralRows, x.sent = yes
  respected := { node := "gNB-DU", known := [{ what := "a Resource Status Reporting Initiation has succeeded for these measurements", yes := false }], sent := false }
  broken := { node := "gNB-DU", known := [{ what := "a Resource Status Reporting Initiation has succeeded for these measurements", yes := false }], sent := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateOccasionsInGeneral.watch : Watch resourceStatusUpdateOccasionsInGeneral where read := moments "RESOURCE STATUS UPDATE"

/-! ## 8.2.11.2 Successful Operation of Resource Status Reporting -/

/-- The rows of the rule below. -/
def resourceStatusUpdateOccasionsRows : List Occasion := [
  { when := .both (.fact "a Resource Status Reporting Initiation has succeeded for these measurements") (.fact "it has results to report of the admitted measurements") }]

/-- When the gNB-DU sends a RESOURCE STATUS UPDATE, and when it does not. -/
abbrev resourceStatusUpdateOccasions : Rule (SendingMoment "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.11.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked resourceStatusUpdateOccasionsRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusUpdateOccasionsRows, x.sent = yes
  respected := { node := "gNB-DU", known := [{ what := "a Resource Status Reporting Initiation has succeeded for these measurements" }, { what := "it has results to report of the admitted measurements" }], sent := true }
  broken := { node := "gNB-DU", known := [{ what := "a Resource Status Reporting Initiation has succeeded for these measurements" }, { what := "it has results to report of the admitted measurements" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateOccasions.watch : Watch resourceStatusUpdateOccasions where read := moments "RESOURCE STATUS UPDATE"

/-- The rows of the rule below. -/
def resourceStatusUpdateTellsAgainRows : List Telling := [
  { fact := "its results are those of the measurements that the preceding initiation has successfully started" }]

/-- What the gNB-DU says by a RESOURCE STATUS UPDATE, or by an IE in it, is so. -/
abbrev resourceStatusUpdateTellsAgain : Rule (MessageSent "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.11.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells resourceStatusUpdateTellsAgainRows ≠ []
  demands x := ∀ right ∈ x.tells resourceStatusUpdateTellsAgainRows, right = true
  respected := resourceStatusUpdateAtWork
  broken := resourceStatusUpdateAtWork.denying "its results are those of the measurements that the preceding initiation has successfully started"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateTellsAgain.watch : Watch resourceStatusUpdateTellsAgain where read := sentAfter "RESOURCE STATUS UPDATE"

/-- The rows of the rule below. -/
def resourceStatusUpdateHandlingAgainRows : List Duty := [
  { deed := "considers that the gNB-DU did not have these results", when := .fact "the message lacks some results of the admitted measurements" }]

/-- What the gNB-CU does, and does not do, with a RESOURCE STATUS UPDATE. -/
abbrev resourceStatusUpdateHandlingAgain : Rule (Conduct "RESOURCE STATUS UPDATE") where
  sources := [⟨"38.473", "8.2.11.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked resourceStatusUpdateHandlingAgainRows ≠ []
  demands x := ∀ yes ∈ x.asked resourceStatusUpdateHandlingAgainRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1], found := [{ what := "the message lacks some results of the admitted measurements" }], deed := { what := "considers that the gNB-DU did not have these results" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU Measurement ID" 1, num "gNB-DU Measurement ID" 1], found := [{ what := "the message lacks some results of the admitted measurements" }], deed := { what := "considers that the gNB-DU did not have these results", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusUpdateHandlingAgain.watch : Watch resourceStatusUpdateHandlingAgain where read := conduct "RESOURCE STATUS UPDATE"

/-! ## 8.2.12.1 General of DU-CU TA Information Transfer -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev duCuTaInformationTransferSignallingInGeneral : Rule (Signalled "DU-CU TA Information Transfer") where
  sources := [⟨"38.473", "8.2.12.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"DU-CU TA INFORMATION TRANSFER", []⟩
  broken := ⟨"DU-CU TA INFORMATION TRANSFER", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferSignallingInGeneral.watch : Watch duCuTaInformationTransferSignallingInGeneral where read := signalled "DU-CU TA Information Transfer" ["DU-CU TA INFORMATION TRANSFER"]

/-! ## 8.2.12.2 Successful Operation of DU-CU TA Information Transfer -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def duCuTaInformationTransferAtWork : MessageSent "DU-CU TA INFORMATION TRANSFER" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "DU to CU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, num "Source gNB-DU ID" 7, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]], facts := [{ what := "this is the TA value that TS 38.213 defines", ie := ["DU to CU TA Information List", "TA Value"], place := [1] }, { what := "this is the RA-RNTI of TS 38.321", ie := ["DU to CU TA Information List", "RA-RNTI"], place := [1] }] }

/-- The gNB-DU sends a DU-CU TA INFORMATION TRANSFER to the gNB-CU, which starts the procedure. -/
abbrev duCuTaInformationTransferPasses : Rule (MessageSent "DU-CU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.2.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuTaInformationTransferAtWork
  broken := { duCuTaInformationTransferAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferPasses.watch : Watch duCuTaInformationTransferPasses where read := sentAfter "DU-CU TA INFORMATION TRANSFER"

/-- The rows of the rule below. -/
def duCuTaInformationTransferHandlingRows : List Duty := [
  { ie := ["DU to CU TA Information List", "Candidate Cell ID"], deed := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", ifSupported := true },
  { ie := ["DU to CU TA Information List", "Tag ID Pointer"], deed := "considers it to find the TAG to which the TA value belongs", ifSupported := true },
  { ie := ["DU to CU TA Information List", "LTM gNB ID"], deed := "considers that the TA information is to be forwarded to this gNB", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a DU-CU TA INFORMATION TRANSFER. -/
abbrev duCuTaInformationTransferHandling : Rule (Conduct "DU-CU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.2.12.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked duCuTaInformationTransferHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked duCuTaInformationTransferHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "DU to CU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, num "Source gNB-DU ID" 7]]], found := [{ what := "supports it", ie := ["DU to CU TA Information List", "Candidate Cell ID"] }], deed := { what := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", ie := ["DU to CU TA Information List", "Candidate Cell ID"], place := [1] } }
  broken := { node := "gNB-CU", ies := [list "DU to CU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, num "Source gNB-DU ID" 7]]], found := [{ what := "supports it", ie := ["DU to CU TA Information List", "Candidate Cell ID"] }], deed := { what := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", yes := false, ie := ["DU to CU TA Information List", "Candidate Cell ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferHandling.watch : Watch duCuTaInformationTransferHandling where read := conduct "DU-CU TA INFORMATION TRANSFER"

/-! ## 8.2.13.1 General of CU-DU TA Information Transfer -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev cuDuTaInformationTransferSignallingInGeneral : Rule (Signalled "CU-DU TA Information Transfer") where
  sources := [⟨"38.473", "8.2.13.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"CU-DU TA INFORMATION TRANSFER", []⟩
  broken := ⟨"CU-DU TA INFORMATION TRANSFER", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferSignallingInGeneral.watch : Watch cuDuTaInformationTransferSignallingInGeneral where read := signalled "CU-DU TA Information Transfer" ["CU-DU TA INFORMATION TRANSFER"]

/-! ## 8.2.13.2 Successful Operation of CU-DU TA Information Transfer -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cuDuTaInformationTransferAtWork : MessageSent "CU-DU TA INFORMATION TRANSFER" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "CU to DU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]], facts := [{ what := "this is the TA value that TS 38.213 defines", ie := ["CU to DU TA Information List", "TA Value"], place := [1] }, { what := "this is the RA-RNTI of TS 38.321", ie := ["CU to DU TA Information List", "RA-RNTI"], place := [1] }] }

/-- The gNB-CU sends a CU-DU TA INFORMATION TRANSFER to the gNB-DU, which starts the procedure. -/
abbrev cuDuTaInformationTransferPasses : Rule (MessageSent "CU-DU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.2.13.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuTaInformationTransferAtWork
  broken := { cuDuTaInformationTransferAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferPasses.watch : Watch cuDuTaInformationTransferPasses where read := sentAfter "CU-DU TA INFORMATION TRANSFER"

/-- The rows of the rule below. -/
def cuDuTaInformationTransferHandlingRows : List Duty := [
  { ie := ["CU to DU TA Information List", "Candidate Cell ID"], deed := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", ifSupported := true },
  { ie := ["CU to DU TA Information List", "Tag ID Pointer"], deed := "considers it to find the TAG to which the TA value belongs", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a CU-DU TA INFORMATION TRANSFER. -/
abbrev cuDuTaInformationTransferHandling : Rule (Conduct "CU-DU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.2.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked cuDuTaInformationTransferHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked cuDuTaInformationTransferHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [list "CU to DU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1]]], found := [{ what := "supports it", ie := ["CU to DU TA Information List", "Candidate Cell ID"] }], deed := { what := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", ie := ["CU to DU TA Information List", "Candidate Cell ID"], place := [1] } }
  broken := { node := "gNB-DU", ies := [list "CU to DU TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, num "Preamble Index" 1, num "RA-RNTI" 1]]], found := [{ what := "supports it", ie := ["CU to DU TA Information List", "Candidate Cell ID"] }], deed := { what := "considers that it is the TA information of the candidate cell that the Candidate Cell ID names", yes := false, ie := ["CU to DU TA Information List", "Candidate Cell ID"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferHandling.watch : Watch cuDuTaInformationTransferHandling where read := conduct "CU-DU TA INFORMATION TRANSFER"

/-! ## 8.2.14.1 General of RACH Indication -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev rachIndicationSignallingInGeneral : Rule (Signalled "RACH Indication") where
  sources := [⟨"38.473", "8.2.14.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"RACH INDICATION", []⟩
  broken := ⟨"RACH INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationSignallingInGeneral.watch : Watch rachIndicationSignallingInGeneral where read := signalled "RACH Indication" ["RACH INDICATION"]

/-! ## 8.2.14.2 Successful Operation of RACH Indication -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def rachIndicationAtWork : MessageSent "RACH INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "RA Report Indication List" [[num "gNB-CU UE F1AP ID" 7]]], facts := [{ what := "the gNB-DU has performed these random access procedures" }, { what := "it is about random access procedures that have succeeded at the gNB-DU and that the gNB-CU does not know" }] }

/-- The gNB-DU sends a RACH INDICATION to the gNB-CU, which starts the procedure. -/
abbrev rachIndicationPasses : Rule (MessageSent "RACH INDICATION") where
  sources := [⟨"38.473", "8.2.14.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := rachIndicationAtWork
  broken := { rachIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationPasses.watch : Watch rachIndicationPasses where read := sentAfter "RACH INDICATION"

/-- The rows of the rule below. -/
def rachIndicationTellsRows : List Telling := [
  { fact := "it is about random access procedures that have succeeded at the gNB-DU and that the gNB-CU does not know" }]

/-- What the gNB-DU says by a RACH INDICATION, or by an IE in it, is so. -/
abbrev rachIndicationTells : Rule (MessageSent "RACH INDICATION") where
  sources := [⟨"38.473", "8.2.14.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells rachIndicationTellsRows ≠ []
  demands x := ∀ right ∈ x.tells rachIndicationTellsRows, right = true
  respected := rachIndicationAtWork
  broken := rachIndicationAtWork.denying "it is about random access procedures that have succeeded at the gNB-DU and that the gNB-CU does not know"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationTells.watch : Watch rachIndicationTells where read := sentAfter "RACH INDICATION"

/-- The rows of the rule below. -/
def rachIndicationHandlingAllowedRows : List Duty := [
  { deed := "asks the UE for its RACH reports" }]

/-- What the gNB-CU may do with a RACH INDICATION. -/
abbrev rachIndicationHandlingAllowed : Rule (Conduct "RACH INDICATION") where
  sources := [⟨"38.473", "8.2.14.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked rachIndicationHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [list "RA Report Indication List" [[num "gNB-CU UE F1AP ID" 7]]], deed := { what := "asks the UE for its RACH reports" } }
  broken := { node := "gNB-CU", ies := [list "RA Report Indication List" [[num "gNB-CU UE F1AP ID" 7]]], deed := { what := "asks the UE for its RACH reports", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachIndicationHandlingAllowed.watch : Watch rachIndicationHandlingAllowed where read := conduct "RACH INDICATION"

/-! ## 8.2.15.1 General of CLI Indication -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev cliIndicationSignallingInGeneral : Rule (Signalled "CLI Indication") where
  sources := [⟨"38.473", "8.2.15.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"CLI INDICATION", []⟩
  broken := ⟨"CLI INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationSignallingInGeneral.watch : Watch cliIndicationSignallingInGeneral where read := signalled "CLI Indication" ["CLI INDICATION"]

/-! ## 8.2.15.2 Successful Operation of CLI Indication -/

/-- The rows of the rule below. -/
def cliIndicationTellsRows : List Telling := [
  { fact := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-DU has them" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cliIndicationAtWorkFromDu : MessageSent "CLI INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "CLI Measurement Result List" [[num "Cell ID" 7, num "SSB Index" 1, num "NZP CSI-RS Resource Indication" 1, word "CLI Mitigation Indication" "true"]], word "SRS Resource Indication" "true"], facts := [{ what := "it is the strongest DL SSB beam", ie := ["CLI Measurement Result List", "SSB Index"], place := [1] }, { what := "it is the strongest DL beam of NZP CSI-RS, by the relative index of the CSI-RS resource in the set of resources that was signalled", ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], place := [1] }, { what := "CLI has to be mitigated", ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], place := [1] }, { what := "the information on the SRS resource configuration is needed", ie := ["SRS Resource Indication"] }, { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-DU has them" }, { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-CU has received them" }] }

/-- What the gNB-DU says by a CLI INDICATION, or by an IE in it, is so. -/
abbrev cliIndicationTells : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.473", "8.2.15.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.source = "gNB-DU" ∧ x.tells cliIndicationTellsRows ≠ []
  demands x := ∀ right ∈ x.tells cliIndicationTellsRows, right = true
  respected := cliIndicationAtWorkFromDu
  broken := cliIndicationAtWorkFromDu.denying "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-DU has them"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationTells.watch : Watch cliIndicationTells where read := sentAfter "CLI INDICATION"

/-- The rows of the rule below. -/
def cliIndicationTellsFromCuRows : List Telling := [
  { fact := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-CU has received them" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def cliIndicationAtWorkFromCu : MessageSent "CLI INDICATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "CLI Measurement Result List" [[num "Cell ID" 7, num "SSB Index" 1, num "NZP CSI-RS Resource Indication" 1, word "CLI Mitigation Indication" "true"]], word "SRS Resource Indication" "true"], facts := [{ what := "it is the strongest DL SSB beam", ie := ["CLI Measurement Result List", "SSB Index"], place := [1] }, { what := "it is the strongest DL beam of NZP CSI-RS, by the relative index of the CSI-RS resource in the set of resources that was signalled", ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], place := [1] }, { what := "CLI has to be mitigated", ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], place := [1] }, { what := "the information on the SRS resource configuration is needed", ie := ["SRS Resource Indication"] }, { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-DU has them" }, { what := "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-CU has received them" }] }

/-- What the gNB-CU says by a CLI INDICATION, or by an IE in it, is so. -/
abbrev cliIndicationTellsFromCu : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.473", "8.2.15.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.source = "gNB-CU" ∧ x.tells cliIndicationTellsFromCuRows ≠ []
  demands x := ∀ right ∈ x.tells cliIndicationTellsFromCuRows, right = true
  respected := cliIndicationAtWorkFromCu
  broken := cliIndicationAtWorkFromCu.denying "it has the results of the CLI measurements between gNBs, the need to mitigate CLI if there is one, and the SRS Resource Indication, as the gNB-CU has received them"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationTellsFromCu.watch : Watch cliIndicationTellsFromCu where read := sentAfter "CLI INDICATION"

end FiveG.F1ap
