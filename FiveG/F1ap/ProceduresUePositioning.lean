import FiveG.F1ap.Procedures

/-! F1AP, the positioning of a UE, its SRS and its E-CID measurements, the PRS and the positioning system information: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.13.9.1 General of Positioning Information Exchange -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev positioningInformationRequestSignallingInGeneral : Rule (Signalled "Positioning Information Exchange") where
  sources := [⟨"38.473", "8.13.9.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"POSITIONING INFORMATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"POSITIONING INFORMATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestSignallingInGeneral.watch : Watch positioningInformationRequestSignallingInGeneral where read := signalled "Positioning Information Exchange" ["POSITIONING INFORMATION REQUEST", "POSITIONING INFORMATION RESPONSE", "POSITIONING INFORMATION FAILURE"]

/-! ## 8.13.9.2 Successful Operation of Positioning Information Exchange -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningInformationRequestAtWork : MessageSent "POSITIONING INFORMATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Requested SRS Transmission Characteristics" 7, word "SRS Positioning INACTIVE Query Indication" "true"] }

/-- The gNB-CU sends a POSITIONING INFORMATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev positioningInformationRequestPasses : Rule (MessageSent "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "8.13.9.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningInformationRequestAtWork
  broken := { positioningInformationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestPasses.watch : Watch positioningInformationRequestPasses where read := sentAfter "POSITIONING INFORMATION REQUEST"

/-- The rows of the rule below. -/
def positioningInformationRequestHandlingAllowedRows : List Duty := [
  { ie := ["Requested SRS Transmission Characteristics"], deed := "takes it into account when it configures the SRS transmissions of the UE" },
  { ie := ["UE Reporting Information"], deed := "takes it into account to allocate suitable CG-SDT resources when it positions the UE" },
  { deed := "starts the UE Context Modification Required procedure before it sends the POSITIONING INFORMATION RESPONSE" }]

/-- What the gNB-DU may do with a POSITIONING INFORMATION REQUEST. -/
abbrev positioningInformationRequestHandlingAllowed : Rule (Conduct "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "8.13.9.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked positioningInformationRequestHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Requested SRS Transmission Characteristics" 7], deed := { what := "takes it into account when it configures the SRS transmissions of the UE", ie := ["Requested SRS Transmission Characteristics"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Requested SRS Transmission Characteristics" 7], deed := { what := "takes it into account when it configures the SRS transmissions of the UE", yes := false, ie := ["Requested SRS Transmission Characteristics"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestHandlingAllowed.watch : Watch positioningInformationRequestHandlingAllowed where read := conduct "POSITIONING INFORMATION REQUEST"

/-- The rows of the rule below. -/
def positioningInformationRequestHandlingRows : List Duty := [
  { ie := ["Requested SRS Transmission Characteristics", "SRS Resource Set List", "Periodicity List"], deed := "considers that the items of this list match one to one those of the Spatial Relation Information per SRS Resource", when := .has "Spatial Relation Information per SRS Resource" },
  { ie := ["Time Window Information SRS List"], deed := "configures the UE to start its UL SRS transmission at the time that it tells", ifSupported := true },
  { ie := ["Requested SRS Transmission Characteristics", "Positioning Validity Area Cell List"], deed := "takes the two IEs into account to configure the SRS transmissions of the UE in this validity area", when := .has "Validity Area specific SRS Information", ifSupported := true },
  { ie := ["Requested SRS Transmission Characteristics", "Positioning Validity Area Cell List"], deed := "gives the cells of the validity area in the POSITIONING INFORMATION RESPONSE", when := .has "Validity Area specific SRS Information", ifSupported := true },
  { ie := ["Requested SRS Preconfiguration Characteristics List"], deed := "takes it into account when it configures in advance the SRS of the UE for an area", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a POSITIONING INFORMATION REQUEST. -/
abbrev positioningInformationRequestHandling : Rule (Conduct "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "8.13.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningInformationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningInformationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Requested SRS Transmission Characteristics" [word "Resource Type" "periodic", group "FR1" [word "FR1 Bandwidth" "5"], list "SRS Resource Set List" [[list "Periodicity List" [[word "PeriodicitySRS" "0.125"]], num "Spatial Relation Information per SRS Resource" 7]]]], deed := { what := "considers that the items of this list match one to one those of the Spatial Relation Information per SRS Resource", ie := ["Requested SRS Transmission Characteristics", "SRS Resource Set List", "Periodicity List"], place := [1] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Requested SRS Transmission Characteristics" [word "Resource Type" "periodic", group "FR1" [word "FR1 Bandwidth" "5"], list "SRS Resource Set List" [[list "Periodicity List" [[word "PeriodicitySRS" "0.125"]], num "Spatial Relation Information per SRS Resource" 7]]]], deed := { what := "considers that the items of this list match one to one those of the Spatial Relation Information per SRS Resource", yes := false, ie := ["Requested SRS Transmission Characteristics", "SRS Resource Set List", "Periodicity List"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestHandling.watch : Watch positioningInformationRequestHandling where read := conduct "POSITIONING INFORMATION REQUEST"

/-- The rows of the rule below. -/
def positioningInformationResponseIncludesRows : List Inclusion := [
  { ie := ["SRS Configuration"], when := .inside "POSITIONING INFORMATION REQUEST" (.has "Requested SRS Transmission Characteristics") },
  { ie := ["SFN Initialisation Time"], when := .inside "POSITIONING INFORMATION REQUEST" (.has "Requested SRS Transmission Characteristics") },
  { ie := ["SRS-PosRRC-InactiveConfig"], when := .inside "POSITIONING INFORMATION REQUEST" (.both (.has "Requested SRS Transmission Characteristics") (.is "SRS Positioning INACTIVE Query Indication" ["true"])), ifSupported := true },
  { ie := ["SRS-PosRRC-InactiveValidityAreaConfig"], when := .inside "POSITIONING INFORMATION REQUEST" (.both (.inside "Requested SRS Transmission Characteristics" (.has "Positioning Validity Area Cell List")) (.inside "Requested SRS Transmission Characteristics" (.has "Validity Area specific SRS Information"))), ifSupported := true },
  { ie := ["SFN Initialisation Time"], when := .inside "POSITIONING INFORMATION REQUEST" (.both (.inside "Requested SRS Transmission Characteristics" (.has "Positioning Validity Area Cell List")) (.inside "Requested SRS Transmission Characteristics" (.has "Validity Area specific SRS Information"))), ifSupported := true },
  { ie := ["SRS Preconfiguration List"], when := .inside "POSITIONING INFORMATION REQUEST" (.has "Requested SRS Preconfiguration Characteristics List"), ifSupported := true }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningInformationResponseAtWork : MessageSent "POSITIONING INFORMATION RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRS Configuration" 7, num "SFN Initialisation Time" 7, group "SRS-PosRRC-InactiveConfig" [group "SRS-PosRRC-InactiveConfig" []], group "SRS-PosRRC-InactiveValidityAreaConfig" [group "SRS-PosRRC-InactiveValidityAreaConfig" []], num "SRS Preconfiguration List" 7, group "POSITIONING INFORMATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Requested SRS Transmission Characteristics" [word "Resource Type" "periodic", group "FR1" [word "FR1 Bandwidth" "5"], num "Positioning Validity Area Cell List" 7, num "Validity Area specific SRS Information" 7], word "SRS Positioning INACTIVE Query Indication" "true", num "Requested SRS Preconfiguration Characteristics List" 7]], facts := [{ what := "supports it", ie := ["SRS-PosRRC-InactiveConfig"] }, { what := "supports it", ie := ["SRS-PosRRC-InactiveValidityAreaConfig"] }, { what := "supports it", ie := ["SFN Initialisation Time"] }, { what := "supports it", ie := ["SRS Preconfiguration List"] }] }

/-- The IEs that the gNB-DU writes in a POSITIONING INFORMATION RESPONSE, or leaves out, in each case. -/
abbrev positioningInformationResponseIncludes : Rule (MessageSent "POSITIONING INFORMATION RESPONSE") where
  sources := [⟨"38.473", "8.13.9.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes positioningInformationResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes positioningInformationResponseIncludesRows, right = true
  respected := positioningInformationResponseAtWork
  broken := positioningInformationResponseAtWork.lacking [["SRS Configuration"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationResponseIncludes.watch : Watch positioningInformationResponseIncludes where read := fun l => sentAfter "POSITIONING INFORMATION RESPONSE" l (earlier := ["POSITIONING INFORMATION REQUEST"])

/-! ## 8.13.9.3 Unsuccessful Operation of Positioning Information Exchange -/

/-- The rows of the rule below. -/
def positioningInformationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends POSITIONING INFORMATION FAILURE", when := .not (.fact "it can provide some of the requested information") },
  { deed := "sends POSITIONING INFORMATION FAILURE", when := .both (.fact "it can provide some of the requested information") (.not (.both (.has "Requested SRS Transmission Characteristics") (.not (.fact "it can configure an SRS transmission for the UE")))), yes := false }]

/-- What the gNB-DU does, and does not do, with a POSITIONING INFORMATION REQUEST. -/
abbrev positioningInformationRequestHandlingUnsuccessfully : Rule (Conduct "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "8.13.9.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningInformationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningInformationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7], found := [{ what := "it can provide some of the requested information", yes := false }], deed := { what := "sends POSITIONING INFORMATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7], found := [{ what := "it can provide some of the requested information", yes := false }], deed := { what := "sends POSITIONING INFORMATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestHandlingUnsuccessfully.watch : Watch positioningInformationRequestHandlingUnsuccessfully where read := conduct "POSITIONING INFORMATION REQUEST"

/-- The rows of the rule below. -/
def positioningInformationFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the request has failed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningInformationFailureAtWork : MessageSent "POSITIONING INFORMATION FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], facts := [{ what := "no SRS transmission could be configured for the UE" }, { what := "it tells why the request has failed", ie := ["Cause"] }] }

/-- What the gNB-DU says by a POSITIONING INFORMATION FAILURE, or by an IE in it, is so. -/
abbrev positioningInformationFailureTellsUnsuccessfully : Rule (MessageSent "POSITIONING INFORMATION FAILURE") where
  sources := [⟨"38.473", "8.13.9.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells positioningInformationFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells positioningInformationFailureTellsUnsuccessfullyRows, right = true
  respected := positioningInformationFailureAtWork
  broken := positioningInformationFailureAtWork.denying "it tells why the request has failed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationFailureTellsUnsuccessfully.watch : Watch positioningInformationFailureTellsUnsuccessfully where read := sentAfter "POSITIONING INFORMATION FAILURE"

/-! ## 8.13.10.1 General of Positioning Activation -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev positioningActivationRequestSignallingInGeneral : Rule (Signalled "Positioning Activation") where
  sources := [⟨"38.473", "8.13.10.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"POSITIONING ACTIVATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"POSITIONING ACTIVATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestSignallingInGeneral.watch : Watch positioningActivationRequestSignallingInGeneral where read := signalled "Positioning Activation" ["POSITIONING ACTIVATION REQUEST", "POSITIONING ACTIVATION RESPONSE", "POSITIONING ACTIVATION FAILURE"]

/-! ## 8.13.10.2 Successful Operation of Positioning Activation -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningActivationRequestAtWork : MessageSent "POSITIONING ACTIVATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Semi-persistent" [num "SRS Resource Set ID" 7, num "SRS Spatial Relation" 7, num "Spatial Relation Information per SRS Resource" 7, num "Aggregated Positioning SRS Resource Set List" 7], num "Activation Time" 7], facts := [{ what := "the SRS activation is asked to start at this time", ie := ["Activation Time"] }, { what := "it is the UL SRS resource set to activate", ie := ["Semi-persistent", "SRS Resource Set ID"] }] }

/-- The gNB-CU sends a POSITIONING ACTIVATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev positioningActivationRequestPasses : Rule (MessageSent "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "8.13.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningActivationRequestAtWork
  broken := { positioningActivationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestPasses.watch : Watch positioningActivationRequestPasses where read := sentAfter "POSITIONING ACTIVATION REQUEST"

/-- The rows of the rule below. -/
def positioningActivationRequestTellsRows : List Telling := [
  { ie := ["Semi-persistent", "SRS Resource Set ID"], fact := "it is the UL SRS resource set to activate" }]

/-- What the gNB-CU says by a POSITIONING ACTIVATION REQUEST, or by an IE in it, is so. -/
abbrev positioningActivationRequestTells : Rule (MessageSent "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "8.13.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells positioningActivationRequestTellsRows ≠ []
  demands x := ∀ right ∈ x.tells positioningActivationRequestTellsRows, right = true
  respected := positioningActivationRequestAtWork
  broken := positioningActivationRequestAtWork.denying "it is the UL SRS resource set to activate"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestTells.watch : Watch positioningActivationRequestTells where read := sentAfter "POSITIONING ACTIVATION REQUEST"

/-- The rows of the rule below. -/
def positioningActivationRequestMayIncludeRows : List Inclusion := [
  { ie := ["Semi-persistent", "SRS Spatial Relation"] },
  { ie := ["Semi-persistent", "Spatial Relation Information per SRS Resource"] }]

/-- The IEs that the gNB-CU may write in a POSITIONING ACTIVATION REQUEST, each in its case. -/
abbrev positioningActivationRequestMayInclude : Rule (MessageSent "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "8.13.10.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.includes positioningActivationRequestMayIncludeRows ≠ []
  demands x := true ∈ x.includes positioningActivationRequestMayIncludeRows
  respected := positioningActivationRequestAtWork
  broken := positioningActivationRequestAtWork.lacking [["Semi-persistent", "SRS Spatial Relation"], ["Semi-persistent", "Spatial Relation Information per SRS Resource"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestMayInclude.watch : Watch positioningActivationRequestMayInclude where read := sentAfter "POSITIONING ACTIVATION REQUEST"

/-- The rows of the rule below. -/
def positioningActivationRequestHandlingRows : List Duty := [
  { ie := ["Aperiodic", "SRS Resource Trigger"], deed := "takes it into account when it triggers the aperiodic SRS transmission of the UE" },
  { ie := ["Activation Time"], deed := "takes it as the time at which the SRS transmission of the UE is asked to be activated" },
  { ie := ["Semi-persistent", "Aggregated Positioning SRS Resource Set List"], deed := "activates these SRS resource sets in the UE", when := .fact "SRS bandwidth aggregation is configured in the UE", ifSupported := true },
  { ie := ["Aperiodic", "Aggregated Positioning SRS Resource Set List"], deed := "activates these SRS resource sets in the UE", when := .fact "SRS bandwidth aggregation is configured in the UE", ifSupported := true },
  { deed := "sends POSITIONING ACTIVATION RESPONSE", when := .fact "the UL SRS transmission is activated in the UE" },
  { deed := "sends POSITIONING ACTIVATION RESPONSE", when := .not (.fact "the UL SRS transmission is activated in the UE"), yes := false }]

/-- What the gNB-DU does, and does not do, with a POSITIONING ACTIVATION REQUEST. -/
abbrev positioningActivationRequestHandling : Rule (Conduct "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "8.13.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningActivationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningActivationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Aperiodic" [word "Aperiodic" "true", num "SRS Resource Trigger" 7]], deed := { what := "takes it into account when it triggers the aperiodic SRS transmission of the UE", ie := ["Aperiodic", "SRS Resource Trigger"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Aperiodic" [word "Aperiodic" "true", num "SRS Resource Trigger" 7]], deed := { what := "takes it into account when it triggers the aperiodic SRS transmission of the UE", yes := false, ie := ["Aperiodic", "SRS Resource Trigger"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestHandling.watch : Watch positioningActivationRequestHandling where read := conduct "POSITIONING ACTIVATION REQUEST"

/-- The rows of the rule below. -/
def positioningActivationResponseHandlingRows : List Duty := [
  { ie := ["System Frame Number"], deed := "considers that it tells the time at which the SRS transmission of the UE is activated" },
  { ie := ["Slot Number"], deed := "considers that it tells the time at which the SRS transmission of the UE is activated" }]

/-- What the gNB-CU does, and does not do, with a POSITIONING ACTIVATION RESPONSE. -/
abbrev positioningActivationResponseHandling : Rule (Conduct "POSITIONING ACTIVATION RESPONSE") where
  sources := [⟨"38.473", "8.13.10.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked positioningActivationResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningActivationResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "System Frame Number" 1], deed := { what := "considers that it tells the time at which the SRS transmission of the UE is activated", ie := ["System Frame Number"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "System Frame Number" 1], deed := { what := "considers that it tells the time at which the SRS transmission of the UE is activated", yes := false, ie := ["System Frame Number"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationResponseHandling.watch : Watch positioningActivationResponseHandling where read := conduct "POSITIONING ACTIVATION RESPONSE"

/-! ## 8.13.10.3 Unsuccessful Operation of Positioning Activation -/

/-- The rows of the rule below. -/
def positioningActivationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends POSITIONING ACTIVATION FAILURE", when := .not (.fact "the UL SRS transmission is activated in the UE") },
  { deed := "sends POSITIONING ACTIVATION FAILURE", when := .fact "the UL SRS transmission is activated in the UE", yes := false }]

/-- What the gNB-DU does, and does not do, with a POSITIONING ACTIVATION REQUEST. -/
abbrev positioningActivationRequestHandlingUnsuccessfully : Rule (Conduct "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "8.13.10.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningActivationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningActivationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Semi-persistent" [num "SRS Resource Set ID" 7]], found := [{ what := "the UL SRS transmission is activated in the UE", yes := false }], deed := { what := "sends POSITIONING ACTIVATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Semi-persistent" [num "SRS Resource Set ID" 7]], found := [{ what := "the UL SRS transmission is activated in the UE", yes := false }], deed := { what := "sends POSITIONING ACTIVATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestHandlingUnsuccessfully.watch : Watch positioningActivationRequestHandlingUnsuccessfully where read := conduct "POSITIONING ACTIVATION REQUEST"

/-- The rows of the rule below. -/
def positioningActivationFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why the activation has failed", when := .fact "the gNB-DU cannot trigger the aperiodic SRS transmission with the SRS Resource Trigger of the request" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningActivationFailureAtWork : MessageSent "POSITIONING ACTIVATION FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7], facts := [{ what := "the activation of the UL SRS transmission in the UE was unsuccessful" }, { what := "the gNB-DU cannot trigger the aperiodic SRS transmission with the SRS Resource Trigger of the request", ie := ["Cause"] }, { what := "it tells why the activation has failed", ie := ["Cause"] }] }

/-- What the gNB-DU says by a POSITIONING ACTIVATION FAILURE, or by an IE in it, is so. -/
abbrev positioningActivationFailureTellsUnsuccessfully : Rule (MessageSent "POSITIONING ACTIVATION FAILURE") where
  sources := [⟨"38.473", "8.13.10.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells positioningActivationFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells positioningActivationFailureTellsUnsuccessfullyRows, right = true
  respected := positioningActivationFailureAtWork
  broken := positioningActivationFailureAtWork.denying "it tells why the activation has failed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationFailureTellsUnsuccessfully.watch : Watch positioningActivationFailureTellsUnsuccessfully where read := sentAfter "POSITIONING ACTIVATION FAILURE"

/-! ## 8.13.11.1 General of Positioning Deactivation -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev positioningDeactivationSignallingInGeneral : Rule (Signalled "Positioning Deactivation") where
  sources := [⟨"38.473", "8.13.11.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"POSITIONING DEACTIVATION", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"POSITIONING DEACTIVATION", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningDeactivationSignallingInGeneral.watch : Watch positioningDeactivationSignallingInGeneral where read := signalled "Positioning Deactivation" ["POSITIONING DEACTIVATION"]

/-- The rows of the rule below. -/
def positioningDeactivationTellsInGeneralRows : List Telling := [
  { fact := "the UL SRS transmission that it names is to be deactivated in the UE" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningDeactivationAtWork : MessageSent "POSITIONING DEACTIVATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "SRS Resource Set ID deactivation" [num "SRS Resource Set ID" 7]], facts := [{ what := "the UL SRS transmission that it names is to be deactivated in the UE" }, { what := "it names the UL SRS resource sets to deactivate, or asks to release all the resources" }] }

/-- What the gNB-CU says by a POSITIONING DEACTIVATION, or by an IE in it, is so. -/
abbrev positioningDeactivationTellsInGeneral : Rule (MessageSent "POSITIONING DEACTIVATION") where
  sources := [⟨"38.473", "8.13.11.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells positioningDeactivationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells positioningDeactivationTellsInGeneralRows, right = true
  respected := positioningDeactivationAtWork
  broken := positioningDeactivationAtWork.denying "the UL SRS transmission that it names is to be deactivated in the UE"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningDeactivationTellsInGeneral.watch : Watch positioningDeactivationTellsInGeneral where read := sentAfter "POSITIONING DEACTIVATION"

/-! ## 8.13.11.2 Successful Operation of Positioning Deactivation -/

/-- The gNB-CU sends a POSITIONING DEACTIVATION to the gNB-DU, which starts the procedure. -/
abbrev positioningDeactivationPasses : Rule (MessageSent "POSITIONING DEACTIVATION") where
  sources := [⟨"38.473", "8.13.11.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningDeactivationAtWork
  broken := { positioningDeactivationAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningDeactivationPasses.watch : Watch positioningDeactivationPasses where read := sentAfter "POSITIONING DEACTIVATION"

/-- The rows of the rule below. -/
def positioningDeactivationTellsRows : List Telling := [
  { fact := "it names the UL SRS resource sets to deactivate, or asks to release all the resources" }]

/-- What the gNB-CU says by a POSITIONING DEACTIVATION, or by an IE in it, is so. -/
abbrev positioningDeactivationTells : Rule (MessageSent "POSITIONING DEACTIVATION") where
  sources := [⟨"38.473", "8.13.11.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells positioningDeactivationTellsRows ≠ []
  demands x := ∀ right ∈ x.tells positioningDeactivationTellsRows, right = true
  respected := positioningDeactivationAtWork
  broken := positioningDeactivationAtWork.denying "it names the UL SRS resource sets to deactivate, or asks to release all the resources"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningDeactivationTells.watch : Watch positioningDeactivationTells where read := sentAfter "POSITIONING DEACTIVATION"

/-! ## 8.13.12.1 General of E-CID Measurement Initiation -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev eCidMeasurementInitiationRequestSignallingInGeneral : Rule (Signalled "E-CID Measurement Initiation") where
  sources := [⟨"38.473", "8.13.12.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"E-CID MEASUREMENT INITIATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"E-CID MEASUREMENT INITIATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestSignallingInGeneral.watch : Watch eCidMeasurementInitiationRequestSignallingInGeneral where read := signalled "E-CID Measurement Initiation" ["E-CID MEASUREMENT INITIATION REQUEST", "E-CID MEASUREMENT INITIATION RESPONSE", "E-CID MEASUREMENT INITIATION FAILURE"]

/-! ## 8.13.12.2 Successful Operation of E-CID Measurement Initiation -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def eCidMeasurementInitiationRequestAtWork : MessageSent "E-CID MEASUREMENT INITIATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", word "E-CID Measurement Periodicity" "120ms", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]], facts := [{ what := "the Measured Results List can be left out of the responses and of the reports, if no other quantity is asked for", ie := ["E-CID Measurement Quantities", "E-CID Measurement Quantities Item"], place := [1] }] }

/-- The gNB-CU sends a E-CID MEASUREMENT INITIATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev eCidMeasurementInitiationRequestPasses : Rule (MessageSent "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "8.13.12.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := eCidMeasurementInitiationRequestAtWork
  broken := { eCidMeasurementInitiationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestPasses.watch : Watch eCidMeasurementInitiationRequestPasses where read := sentAfter "E-CID MEASUREMENT INITIATION REQUEST"

/-- The rows of the rule below. -/
def eCidMeasurementInitiationRequestHandlingRows : List Duty := [
  { deed := "sends E-CID MEASUREMENT INITIATION RESPONSE", when := .fact "it can initiate at least one of the requested E-CID measurements" },
  { deed := "sends E-CID MEASUREMENT INITIATION RESPONSE", when := .not (.fact "it can initiate at least one of the requested E-CID measurements"), yes := false },
  { ie := ["E-CID Report Characteristics"], deed := "initiates the requested measurements, and then starts the E-CID Measurement Report procedure for them again and again, with the period that is asked for", when := .both (.is "E-CID Report Characteristics" ["Periodic"]) (.fact "it can initiate at least one of the requested E-CID measurements") }]

/-- What the gNB-DU does, and does not do, with a E-CID MEASUREMENT INITIATION REQUEST. -/
abbrev eCidMeasurementInitiationRequestHandling : Rule (Conduct "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "8.13.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked eCidMeasurementInitiationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked eCidMeasurementInitiationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]], found := [{ what := "it can initiate at least one of the requested E-CID measurements" }], deed := { what := "sends E-CID MEASUREMENT INITIATION RESPONSE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]], found := [{ what := "it can initiate at least one of the requested E-CID measurements" }], deed := { what := "sends E-CID MEASUREMENT INITIATION RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestHandling.watch : Watch eCidMeasurementInitiationRequestHandling where read := conduct "E-CID MEASUREMENT INITIATION REQUEST"

/-- The rows of the rule below. -/
def eCidMeasurementInitiationResponseIncludesRows : List Inclusion := [
  { ie := ["E-CID Measurement Result"], when := .inside "E-CID MEASUREMENT INITIATION REQUEST" (.is "E-CID Report Characteristics" ["OnDemand"]) },
  { ie := ["E-CID Measurement Result", "Geographical Coordinates"], when := .both (.top (.inside "E-CID MEASUREMENT INITIATION REQUEST" (.is "E-CID Report Characteristics" ["OnDemand"]))) (.fact "the gNB-DU has geographical coordinates") },
  { ie := ["E-CID Measurement Result"], when := .both (.inside "E-CID MEASUREMENT INITIATION REQUEST" (.is "E-CID Report Characteristics" ["OnDemand"])) (.fact "the gNB-DU has geographical coordinates") },
  { ie := ["Cell Portion ID"], when := .both (.inside "E-CID MEASUREMENT INITIATION REQUEST" (.is "E-CID Report Characteristics" ["OnDemand"])) (.fact "the gNB-DU has a cell portion ID") },
  { ie := ["E-CID Measurement Result", "Measured Results List"], when := .top (.inside "E-CID MEASUREMENT INITIATION REQUEST" (.both (.is "E-CID Report Characteristics" ["OnDemand"]) (.inside "E-CID Measurement Quantities" (.is "E-CID Measurement Quantities Item" ["NR Angle of Arrival", "NR Timing Advance", "NR Angle of Arrival per TRP"])))) },
  { ie := ["E-CID Measurement Result"], when := .inside "E-CID MEASUREMENT INITIATION REQUEST" (.both (.is "E-CID Report Characteristics" ["OnDemand"]) (.inside "E-CID Measurement Quantities" (.is "E-CID Measurement Quantities Item" ["NR Angle of Arrival", "NR Timing Advance", "NR Angle of Arrival per TRP"]))) },
  { ie := ["E-CID Measurement Result"], when := .inside "E-CID MEASUREMENT INITIATION REQUEST" (.is "E-CID Report Characteristics" ["Periodic"]), yes := false },
  { ie := ["Cell Portion ID"], when := .inside "E-CID MEASUREMENT INITIATION REQUEST" (.is "E-CID Report Characteristics" ["Periodic"]), yes := false }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def eCidMeasurementInitiationResponseAtWork : MessageSent "E-CID MEASUREMENT INITIATION RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, group "E-CID MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "NR Angle of Arrival"]]]], facts := [{ what := "the E-CID measurement asked for has begun successfully" }, { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result", "Geographical Coordinates"] }, { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result"] }, { what := "the gNB-DU has a cell portion ID", ie := ["Cell Portion ID"] }] }

/-- The IEs that the gNB-DU writes in a E-CID MEASUREMENT INITIATION RESPONSE, or leaves out, in each case. -/
abbrev eCidMeasurementInitiationResponseIncludes : Rule (MessageSent "E-CID MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "8.13.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes eCidMeasurementInitiationResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes eCidMeasurementInitiationResponseIncludesRows, right = true
  respected := eCidMeasurementInitiationResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "E-CID Measurement Result" 7, group "E-CID MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "NR Angle of Arrival"]]]], facts := [{ what := "the E-CID measurement asked for has begun successfully" }, { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result", "Geographical Coordinates"] }, { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result"] }, { what := "the gNB-DU has a cell portion ID", ie := ["Cell Portion ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationResponseIncludes.watch : Watch eCidMeasurementInitiationResponseIncludes where read := fun l => sentAfter "E-CID MEASUREMENT INITIATION RESPONSE" l (earlier := ["E-CID MEASUREMENT INITIATION REQUEST"])

/-- The rows of the rule below. -/
def eCidMeasurementInitiationResponseHandlingRows : List Duty := [
  { deed := "considers that the gNB-DU has ended the E-CID measurements for the UE", when := .inside "E-CID MEASUREMENT INITIATION REQUEST" (.is "E-CID Report Characteristics" ["OnDemand"]) }]

/-- What the gNB-CU does, and does not do, with a E-CID MEASUREMENT INITIATION RESPONSE. -/
abbrev eCidMeasurementInitiationResponseHandling : Rule (Conduct "E-CID MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "8.13.12.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked eCidMeasurementInitiationResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked eCidMeasurementInitiationResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "E-CID Measurement Result" 7, group "E-CID MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]]], deed := { what := "considers that the gNB-DU has ended the E-CID measurements for the UE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "E-CID Measurement Result" 7, group "E-CID MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]]], deed := { what := "considers that the gNB-DU has ended the E-CID measurements for the UE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationResponseHandling.watch : Watch eCidMeasurementInitiationResponseHandling where read := fun l => conduct "E-CID MEASUREMENT INITIATION RESPONSE" l (earlier := ["E-CID MEASUREMENT INITIATION REQUEST"])

/-! ## 8.13.12.3 Unsuccessful Operation of E-CID Measurement Initiation -/

/-- The rows of the rule below. -/
def eCidMeasurementInitiationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends E-CID MEASUREMENT INITIATION FAILURE", when := .not (.fact "it can initiate at least one of the requested E-CID measurements") },
  { deed := "sends E-CID MEASUREMENT INITIATION FAILURE", when := .fact "it can initiate at least one of the requested E-CID measurements", yes := false }]

/-- What the gNB-DU does, and does not do, with a E-CID MEASUREMENT INITIATION REQUEST. -/
abbrev eCidMeasurementInitiationRequestHandlingUnsuccessfully : Rule (Conduct "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "8.13.12.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked eCidMeasurementInitiationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked eCidMeasurementInitiationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]], found := [{ what := "it can initiate at least one of the requested E-CID measurements", yes := false }], deed := { what := "sends E-CID MEASUREMENT INITIATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]], found := [{ what := "it can initiate at least one of the requested E-CID measurements", yes := false }], deed := { what := "sends E-CID MEASUREMENT INITIATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestHandlingUnsuccessfully.watch : Watch eCidMeasurementInitiationRequestHandlingUnsuccessfully where read := conduct "E-CID MEASUREMENT INITIATION REQUEST"

/-! ## 8.13.13.1 General of E-CID Measurement Failure Indication -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev eCidMeasurementFailureIndicationSignallingInGeneral : Rule (Signalled "E-CID Measurement Failure Indication") where
  sources := [⟨"38.473", "8.13.13.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"E-CID MEASUREMENT FAILURE INDICATION", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"E-CID MEASUREMENT FAILURE INDICATION", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementFailureIndicationSignallingInGeneral.watch : Watch eCidMeasurementFailureIndicationSignallingInGeneral where read := signalled "E-CID Measurement Failure Indication" ["E-CID MEASUREMENT FAILURE INDICATION"]

/-- The rows of the rule below. -/
def eCidMeasurementFailureIndicationTellsInGeneralRows : List Telling := [
  { ie := ["RAN UE Measurement ID"], fact := "the measurements were requested with the E-CID Measurement Initiation procedure and can no longer be reported" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def eCidMeasurementFailureIndicationAtWork : MessageSent "E-CID MEASUREMENT FAILURE INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7], facts := [{ what := "the E-CID measurement asked for before can no longer be reported" }, { what := "the measurements were requested with the E-CID Measurement Initiation procedure and can no longer be reported", ie := ["RAN UE Measurement ID"] }] }

/-- What the gNB-DU says by a E-CID MEASUREMENT FAILURE INDICATION, or by an IE in it, is so. -/
abbrev eCidMeasurementFailureIndicationTellsInGeneral : Rule (MessageSent "E-CID MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.13.13.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells eCidMeasurementFailureIndicationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells eCidMeasurementFailureIndicationTellsInGeneralRows, right = true
  respected := eCidMeasurementFailureIndicationAtWork
  broken := eCidMeasurementFailureIndicationAtWork.denying "the measurements were requested with the E-CID Measurement Initiation procedure and can no longer be reported"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementFailureIndicationTellsInGeneral.watch : Watch eCidMeasurementFailureIndicationTellsInGeneral where read := sentAfter "E-CID MEASUREMENT FAILURE INDICATION"

/-! ## 8.13.13.2 Successful Operation of E-CID Measurement Failure Indication -/

/-- The gNB-DU sends a E-CID MEASUREMENT FAILURE INDICATION to the gNB-CU, which starts the procedure. -/
abbrev eCidMeasurementFailureIndicationPasses : Rule (MessageSent "E-CID MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.13.13.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := eCidMeasurementFailureIndicationAtWork
  broken := { eCidMeasurementFailureIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementFailureIndicationPasses.watch : Watch eCidMeasurementFailureIndicationPasses where read := sentAfter "E-CID MEASUREMENT FAILURE INDICATION"

/-- The rows of the rule below. -/
def eCidMeasurementFailureIndicationHandlingRows : List Duty := [
  { deed := "considers that the gNB-DU has ended the E-CID measurements for the UE" }]

/-- What the gNB-CU does, and does not do, with a E-CID MEASUREMENT FAILURE INDICATION. -/
abbrev eCidMeasurementFailureIndicationHandling : Rule (Conduct "E-CID MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.13.13.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked eCidMeasurementFailureIndicationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked eCidMeasurementFailureIndicationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7], deed := { what := "considers that the gNB-DU has ended the E-CID measurements for the UE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7], deed := { what := "considers that the gNB-DU has ended the E-CID measurements for the UE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementFailureIndicationHandling.watch : Watch eCidMeasurementFailureIndicationHandling where read := conduct "E-CID MEASUREMENT FAILURE INDICATION"

/-! ## 8.13.14.1 General of E-CID Measurement Report -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev eCidMeasurementReportSignallingInGeneral : Rule (Signalled "E-CID Measurement Report") where
  sources := [⟨"38.473", "8.13.14.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"E-CID MEASUREMENT REPORT", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"E-CID MEASUREMENT REPORT", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementReportSignallingInGeneral.watch : Watch eCidMeasurementReportSignallingInGeneral where read := signalled "E-CID Measurement Report" ["E-CID MEASUREMENT REPORT"]

/-! ## 8.13.14.2 Successful Operation of E-CID Measurement Report -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def eCidMeasurementReportAtWork : MessageSent "E-CID MEASUREMENT REPORT" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, group "E-CID Measurement Result" [num "Geographical Coordinates" 7, list "Measured Results List" [[num "Value Angle of Arrival NR" 7]], num "Mobile Access Point Location Information" 7], num "Cell Portion ID" 7, group "E-CID MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "NR Angle of Arrival"]]]], facts := [{ what := "these are results of the E-CID measurement asked for" }, { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result", "Geographical Coordinates"] }, { what := "the gNB-DU has a cell portion ID", ie := ["Cell Portion ID"] }, { what := "the gNB-DU has the location of the mobile access point", ie := ["E-CID Measurement Result", "Mobile Access Point Location Information"] }, { what := "the results are those of the measurement configuration of the E-CID MEASUREMENT INITIATION REQUEST to which the report belongs", ie := ["E-CID Measurement Result"] }] }

/-- The gNB-DU sends a E-CID MEASUREMENT REPORT to the gNB-CU, which starts the procedure. -/
abbrev eCidMeasurementReportPasses : Rule (MessageSent "E-CID MEASUREMENT REPORT") where
  sources := [⟨"38.473", "8.13.14.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := eCidMeasurementReportAtWork
  broken := { eCidMeasurementReportAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementReportPasses.watch : Watch eCidMeasurementReportPasses where read := sentAfter "E-CID MEASUREMENT REPORT"

/-- The rows of the rule below. -/
def eCidMeasurementReportTellsRows : List Telling := [
  { ie := ["E-CID Measurement Result"], fact := "the results are those of the measurement configuration of the E-CID MEASUREMENT INITIATION REQUEST to which the report belongs" }]

/-- What the gNB-DU says by a E-CID MEASUREMENT REPORT, or by an IE in it, is so. -/
abbrev eCidMeasurementReportTells : Rule (MessageSent "E-CID MEASUREMENT REPORT") where
  sources := [⟨"38.473", "8.13.14.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells eCidMeasurementReportTellsRows ≠ []
  demands x := ∀ right ∈ x.tells eCidMeasurementReportTellsRows, right = true
  respected := eCidMeasurementReportAtWork
  broken := eCidMeasurementReportAtWork.denying "the results are those of the measurement configuration of the E-CID MEASUREMENT INITIATION REQUEST to which the report belongs"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementReportTells.watch : Watch eCidMeasurementReportTells where read := sentAfter "E-CID MEASUREMENT REPORT"

/-- The rows of the rule below. -/
def eCidMeasurementReportIncludesRows : List Inclusion := [
  { ie := ["E-CID Measurement Result", "Measured Results List"], when := .top (.inside "E-CID MEASUREMENT INITIATION REQUEST" (.inside "E-CID Measurement Quantities" (.is "E-CID Measurement Quantities Item" ["NR Angle of Arrival", "NR Timing Advance", "NR Angle of Arrival per TRP"]))) },
  { ie := ["E-CID Measurement Result", "Geographical Coordinates"], when := .fact "the gNB-DU has geographical coordinates" },
  { ie := ["Cell Portion ID"], when := .fact "the gNB-DU has a cell portion ID" },
  { ie := ["E-CID Measurement Result", "Mobile Access Point Location Information"], when := .fact "the gNB-DU has the location of the mobile access point" }]

/-- The IEs that the gNB-DU writes in a E-CID MEASUREMENT REPORT, or leaves out, in each case. -/
abbrev eCidMeasurementReportIncludes : Rule (MessageSent "E-CID MEASUREMENT REPORT") where
  sources := [⟨"38.473", "8.13.14.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes eCidMeasurementReportIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes eCidMeasurementReportIncludesRows, right = true
  respected := eCidMeasurementReportAtWork
  broken := eCidMeasurementReportAtWork.lacking [["E-CID Measurement Result", "Measured Results List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementReportIncludes.watch : Watch eCidMeasurementReportIncludes where read := fun l => sentAfter "E-CID MEASUREMENT REPORT" l (earlier := ["E-CID MEASUREMENT INITIATION REQUEST"])

/-! ## 8.13.15.1 General of E-CID Measurement Termination -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev eCidMeasurementTerminationCommandSignallingInGeneral : Rule (Signalled "E-CID Measurement Termination") where
  sources := [⟨"38.473", "8.13.15.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"E-CID MEASUREMENT TERMINATION COMMAND", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"E-CID MEASUREMENT TERMINATION COMMAND", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementTerminationCommandSignallingInGeneral.watch : Watch eCidMeasurementTerminationCommandSignallingInGeneral where read := signalled "E-CID Measurement Termination" ["E-CID MEASUREMENT TERMINATION COMMAND"]

/-- The rows of the rule below. -/
def eCidMeasurementTerminationCommandTellsInGeneralRows : List Telling := [
  { ie := ["RAN UE Measurement ID"], fact := "the measurements that are to end are periodical E-CID measurements that the gNB-DU performs for the UE" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def eCidMeasurementTerminationCommandAtWork : MessageSent "E-CID MEASUREMENT TERMINATION COMMAND" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1], facts := [{ what := "the measurements that are to end are periodical E-CID measurements that the gNB-DU performs for the UE", ie := ["RAN UE Measurement ID"] }] }

/-- What the gNB-CU says by a E-CID MEASUREMENT TERMINATION COMMAND, or by an IE in it, is so. -/
abbrev eCidMeasurementTerminationCommandTellsInGeneral : Rule (MessageSent "E-CID MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "8.13.15.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells eCidMeasurementTerminationCommandTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells eCidMeasurementTerminationCommandTellsInGeneralRows, right = true
  respected := eCidMeasurementTerminationCommandAtWork
  broken := eCidMeasurementTerminationCommandAtWork.denying "the measurements that are to end are periodical E-CID measurements that the gNB-DU performs for the UE"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementTerminationCommandTellsInGeneral.watch : Watch eCidMeasurementTerminationCommandTellsInGeneral where read := sentAfter "E-CID MEASUREMENT TERMINATION COMMAND"

/-! ## 8.13.15.2 Successful Operation of E-CID Measurement Termination -/

/-- The gNB-CU sends a E-CID MEASUREMENT TERMINATION COMMAND to the gNB-DU, which starts the procedure. -/
abbrev eCidMeasurementTerminationCommandPasses : Rule (MessageSent "E-CID MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "8.13.15.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := eCidMeasurementTerminationCommandAtWork
  broken := { eCidMeasurementTerminationCommandAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementTerminationCommandPasses.watch : Watch eCidMeasurementTerminationCommandPasses where read := sentAfter "E-CID MEASUREMENT TERMINATION COMMAND"

/-! ## 8.13.16.1 General of Positioning Information Update -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev positioningInformationUpdateSignallingInGeneral : Rule (Signalled "Positioning Information Update") where
  sources := [⟨"38.473", "8.13.16.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"POSITIONING INFORMATION UPDATE", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"POSITIONING INFORMATION UPDATE", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationUpdateSignallingInGeneral.watch : Watch positioningInformationUpdateSignallingInGeneral where read := signalled "Positioning Information Update" ["POSITIONING INFORMATION UPDATE"]

/-- The rows of the rule below. -/
def positioningInformationUpdateTellsInGeneralRows : List Telling := [
  { fact := "the SRS configuration of the UE has changed" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningInformationUpdateAtWork : MessageSent "POSITIONING INFORMATION UPDATE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7], facts := [{ what := "the SRS configuration has changed" }, { what := "the SRS configuration of the UE has changed" }] }

/-- What the gNB-DU says by a POSITIONING INFORMATION UPDATE, or by an IE in it, is so. -/
abbrev positioningInformationUpdateTellsInGeneral : Rule (MessageSent "POSITIONING INFORMATION UPDATE") where
  sources := [⟨"38.473", "8.13.16.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells positioningInformationUpdateTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells positioningInformationUpdateTellsInGeneralRows, right = true
  respected := positioningInformationUpdateAtWork
  broken := positioningInformationUpdateAtWork.denying "the SRS configuration of the UE has changed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationUpdateTellsInGeneral.watch : Watch positioningInformationUpdateTellsInGeneral where read := sentAfter "POSITIONING INFORMATION UPDATE"

/-! ## 8.13.16.2 Successful Operation of Positioning Information Update -/

/-- The gNB-DU sends a POSITIONING INFORMATION UPDATE to the gNB-CU, which starts the procedure. -/
abbrev positioningInformationUpdatePasses : Rule (MessageSent "POSITIONING INFORMATION UPDATE") where
  sources := [⟨"38.473", "8.13.16.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningInformationUpdateAtWork
  broken := { positioningInformationUpdateAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationUpdatePasses.watch : Watch positioningInformationUpdatePasses where read := sentAfter "POSITIONING INFORMATION UPDATE"

/-- The rows of the rule below. -/
def positioningInformationUpdateHandlingRows : List Duty := [
  { ie := ["SRS configuration"], deed := "considers it as the updated SRS configuration of the UE" },
  { ie := ["SFN Initialisation Time"], deed := "considers it as the SFN initialisation time that goes with the SRS configuration" }]

/-- What the gNB-CU does, and does not do, with a POSITIONING INFORMATION UPDATE. -/
abbrev positioningInformationUpdateHandling : Rule (Conduct "POSITIONING INFORMATION UPDATE") where
  sources := [⟨"38.473", "8.13.16.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked positioningInformationUpdateHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningInformationUpdateHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRS configuration" 7], deed := { what := "considers it as the updated SRS configuration of the UE", ie := ["SRS configuration"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRS configuration" 7], deed := { what := "considers it as the updated SRS configuration of the UE", yes := false, ie := ["SRS configuration"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationUpdateHandling.watch : Watch positioningInformationUpdateHandling where read := conduct "POSITIONING INFORMATION UPDATE"

/-! ## 8.13.17.1 General of PRS Configuration Exchange -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev prsConfigurationRequestSignallingInGeneral : Rule (Signalled "PRS Configuration Exchange") where
  sources := [⟨"38.473", "8.13.17.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"PRS CONFIGURATION REQUEST", []⟩
  broken := ⟨"PRS CONFIGURATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestSignallingInGeneral.watch : Watch prsConfigurationRequestSignallingInGeneral where read := signalled "PRS Configuration Exchange" ["PRS CONFIGURATION REQUEST", "PRS CONFIGURATION RESPONSE", "PRS CONFIGURATION FAILURE"]

/-! ## 8.13.17.2 Successful Operation of PRS Configuration Exchange -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def prsConfigurationRequestAtWork : MessageSent "PRS CONFIGURATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, word "PRS Configuration Request Type" "off", list "PRS TRP List" [[num "TRP ID" 7, num "PRS Transmission Off Information" 7]]] }

/-- The gNB-CU sends a PRS CONFIGURATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev prsConfigurationRequestPasses : Rule (MessageSent "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "8.13.17.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := prsConfigurationRequestAtWork
  broken := { prsConfigurationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestPasses.watch : Watch prsConfigurationRequestPasses where read := sentAfter "PRS CONFIGURATION REQUEST"

/-- The rows of the rule below. -/
def prsConfigurationRequestHandlingAdvisedRows : List Duty := [
  { ie := ["PRS TRP List", "Requested DL PRS Transmission Characteristics"], deed := "configures with it the DL-PRS transmission of this TRP", when := .top (.is "PRS Configuration Request Type" ["configure"]) },
  { ie := ["PRS TRP List", "PRS Transmission Off Information"], deed := "turns off with it the DL-PRS transmission of this TRP, of its PRS resource sets or of its PRS resources", when := .top (.is "PRS Configuration Request Type" ["off"]), ifSupported := true }]

/-- What the gNB-DU should do with a PRS CONFIGURATION REQUEST. -/
abbrev prsConfigurationRequestHandlingAdvised : Rule (Conduct "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "8.13.17.2"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.asked prsConfigurationRequestHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked prsConfigurationRequestHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7, num "Requested DL PRS Transmission Characteristics" 7]]], deed := { what := "configures with it the DL-PRS transmission of this TRP", ie := ["PRS TRP List", "Requested DL PRS Transmission Characteristics"], place := [1] } }
  broken := { node := "gNB-DU", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7, num "Requested DL PRS Transmission Characteristics" 7]]], deed := { what := "configures with it the DL-PRS transmission of this TRP", yes := false, ie := ["PRS TRP List", "Requested DL PRS Transmission Characteristics"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestHandlingAdvised.watch : Watch prsConfigurationRequestHandlingAdvised where read := conduct "PRS CONFIGURATION REQUEST"

/-- The rows of the rule below. -/
def prsConfigurationRequestHandlingRows : List Duty := [
  { deed := "sends PRS CONFIGURATION RESPONSE", when := .fact "it has configured or updated the DL-PRS transmission of at least one of the TRPs" },
  { deed := "sends PRS CONFIGURATION RESPONSE", when := .not (.fact "it has configured or updated the DL-PRS transmission of at least one of the TRPs"), yes := false }]

/-- What the gNB-DU does, and does not do, with a PRS CONFIGURATION REQUEST. -/
abbrev prsConfigurationRequestHandling : Rule (Conduct "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "8.13.17.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked prsConfigurationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked prsConfigurationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7]]], found := [{ what := "it has configured or updated the DL-PRS transmission of at least one of the TRPs" }], deed := { what := "sends PRS CONFIGURATION RESPONSE" } }
  broken := { node := "gNB-DU", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7]]], found := [{ what := "it has configured or updated the DL-PRS transmission of at least one of the TRPs" }], deed := { what := "sends PRS CONFIGURATION RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestHandling.watch : Watch prsConfigurationRequestHandling where read := conduct "PRS CONFIGURATION REQUEST"

/-! ## 8.13.17.3 Unsuccessful Operation of PRS Configuration Exchange -/

/-- The rows of the rule below. -/
def prsConfigurationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends PRS CONFIGURATION FAILURE", when := .not (.fact "it has configured or updated the DL-PRS transmission of at least one of the TRPs") },
  { deed := "sends PRS CONFIGURATION FAILURE", when := .fact "it has configured or updated the DL-PRS transmission of at least one of the TRPs", yes := false }]

/-- What the gNB-DU does, and does not do, with a PRS CONFIGURATION REQUEST. -/
abbrev prsConfigurationRequestHandlingUnsuccessfully : Rule (Conduct "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "8.13.17.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked prsConfigurationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked prsConfigurationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7]]], found := [{ what := "it has configured or updated the DL-PRS transmission of at least one of the TRPs", yes := false }], deed := { what := "sends PRS CONFIGURATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7]]], found := [{ what := "it has configured or updated the DL-PRS transmission of at least one of the TRPs", yes := false }], deed := { what := "sends PRS CONFIGURATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestHandlingUnsuccessfully.watch : Watch prsConfigurationRequestHandlingUnsuccessfully where read := conduct "PRS CONFIGURATION REQUEST"

/-- The rows of the rule below. -/
def prsConfigurationFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Cause"], fact := "it tells why no DL-PRS transmission is configured or updated" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def prsConfigurationFailureAtWork : MessageSent "PRS CONFIGURATION FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the gNB-DU can configure no PRS transmission" }, { what := "it tells why no DL-PRS transmission is configured or updated", ie := ["Cause"] }] }

/-- What the gNB-DU says by a PRS CONFIGURATION FAILURE, or by an IE in it, is so. -/
abbrev prsConfigurationFailureTellsUnsuccessfully : Rule (MessageSent "PRS CONFIGURATION FAILURE") where
  sources := [⟨"38.473", "8.13.17.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells prsConfigurationFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells prsConfigurationFailureTellsUnsuccessfullyRows, right = true
  respected := prsConfigurationFailureAtWork
  broken := prsConfigurationFailureAtWork.denying "it tells why no DL-PRS transmission is configured or updated"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationFailureTellsUnsuccessfully.watch : Watch prsConfigurationFailureTellsUnsuccessfully where read := sentAfter "PRS CONFIGURATION FAILURE"

/-! ## 8.13.18.2 Successful Operation of Measurement Preconfiguration -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def measurementPreconfigurationRequiredAtWork : MessageSent "MEASUREMENT PRECONFIGURATION REQUIRED" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]] }

/-- The gNB-CU sends a MEASUREMENT PRECONFIGURATION REQUIRED to the gNB-DU, which starts the procedure. -/
abbrev measurementPreconfigurationRequiredPasses : Rule (MessageSent "MEASUREMENT PRECONFIGURATION REQUIRED") where
  sources := [⟨"38.473", "8.13.18.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := measurementPreconfigurationRequiredAtWork
  broken := { measurementPreconfigurationRequiredAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRequiredPasses.watch : Watch measurementPreconfigurationRequiredPasses where read := sentAfter "MEASUREMENT PRECONFIGURATION REQUIRED"

/-- The rows of the rule below. -/
def measurementPreconfigurationRequiredHandlingRows : List Duty := [
  { deed := "sends MEASUREMENT PRECONFIGURATION CONFIRM", when := .fact "it can configure a measurement gap or a PRS processing window" },
  { deed := "sends MEASUREMENT PRECONFIGURATION CONFIRM", when := .not (.fact "it can configure a measurement gap or a PRS processing window"), yes := false }]

/-- What the gNB-DU does, and does not do, with a MEASUREMENT PRECONFIGURATION REQUIRED. -/
abbrev measurementPreconfigurationRequiredHandling : Rule (Conduct "MEASUREMENT PRECONFIGURATION REQUIRED") where
  sources := [⟨"38.473", "8.13.18.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked measurementPreconfigurationRequiredHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked measurementPreconfigurationRequiredHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]], found := [{ what := "it can configure a measurement gap or a PRS processing window" }], deed := { what := "sends MEASUREMENT PRECONFIGURATION CONFIRM" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]], found := [{ what := "it can configure a measurement gap or a PRS processing window" }], deed := { what := "sends MEASUREMENT PRECONFIGURATION CONFIRM", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRequiredHandling.watch : Watch measurementPreconfigurationRequiredHandling where read := conduct "MEASUREMENT PRECONFIGURATION REQUIRED"

/-- The rows of the rule below. -/
def measurementPreconfigurationConfirmHandlingRows : List Duty := [
  { ie := ["PosMeasGapPreConfigList"], deed := "takes into account the measurement gaps that it configures in advance", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a MEASUREMENT PRECONFIGURATION CONFIRM. -/
abbrev measurementPreconfigurationConfirmHandling : Rule (Conduct "MEASUREMENT PRECONFIGURATION CONFIRM") where
  sources := [⟨"38.473", "8.13.18.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked measurementPreconfigurationConfirmHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked measurementPreconfigurationConfirmHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "PosMeasGapPreConfigList" []], found := [{ what := "supports it", ie := ["PosMeasGapPreConfigList"] }], deed := { what := "takes into account the measurement gaps that it configures in advance", ie := ["PosMeasGapPreConfigList"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "PosMeasGapPreConfigList" []], found := [{ what := "supports it", ie := ["PosMeasGapPreConfigList"] }], deed := { what := "takes into account the measurement gaps that it configures in advance", yes := false, ie := ["PosMeasGapPreConfigList"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationConfirmHandling.watch : Watch measurementPreconfigurationConfirmHandling where read := conduct "MEASUREMENT PRECONFIGURATION CONFIRM"

/-! ## 8.13.18.3 Unsuccessful Operation of Measurement Preconfiguration -/

/-- The rows of the rule below. -/
def measurementPreconfigurationRequiredHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends MEASUREMENT PRECONFIGURATION REFUSE", when := .not (.fact "it can configure a measurement gap or a PRS processing window") },
  { deed := "sends MEASUREMENT PRECONFIGURATION REFUSE", when := .fact "it can configure a measurement gap or a PRS processing window", yes := false }]

/-- What the gNB-DU does, and does not do, with a MEASUREMENT PRECONFIGURATION REQUIRED. -/
abbrev measurementPreconfigurationRequiredHandlingUnsuccessfully : Rule (Conduct "MEASUREMENT PRECONFIGURATION REQUIRED") where
  sources := [⟨"38.473", "8.13.18.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked measurementPreconfigurationRequiredHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked measurementPreconfigurationRequiredHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]], found := [{ what := "it can configure a measurement gap or a PRS processing window", yes := false }], deed := { what := "sends MEASUREMENT PRECONFIGURATION REFUSE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]], found := [{ what := "it can configure a measurement gap or a PRS processing window", yes := false }], deed := { what := "sends MEASUREMENT PRECONFIGURATION REFUSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRequiredHandlingUnsuccessfully.watch : Watch measurementPreconfigurationRequiredHandlingUnsuccessfully where read := conduct "MEASUREMENT PRECONFIGURATION REQUIRED"

/-! ## 8.13.19.2 Successful Operation of Measurement Activation -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def measurementActivationAtWork : MessageSent "MEASUREMENT ACTIVATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "Request Type" "activate", list "PRS Measurement Info List" [[num "Point A" 1, word "MeasPRS Periodicity" "ms20", num "MeasPRS Offset" 1, word "Measurement PRS Length" "ms1dot5"]]], facts := [{ what := "the measurement gap comes with this period, in ms", ie := ["PRS Measurement Info List", "MeasPRS Periodicity"], place := [1] }, { what := "the measurement gap has this offset, in subframes", ie := ["PRS Measurement Info List", "MeasPRS Offset"], place := [1] }] }

/-- The gNB-CU sends a MEASUREMENT ACTIVATION to the gNB-DU, which starts the procedure. -/
abbrev measurementActivationPasses : Rule (MessageSent "MEASUREMENT ACTIVATION") where
  sources := [⟨"38.473", "8.13.19.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := measurementActivationAtWork
  broken := { measurementActivationAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementActivationPasses.watch : Watch measurementActivationPasses where read := sentAfter "MEASUREMENT ACTIVATION"

/-- The rows of the rule below. -/
def measurementActivationHandlingAllowedRows : List Duty := [
  { ie := ["PRS Measurement Info List"], deed := "takes it into account when it activates in the UE the measurement gap that was configured in advance" }]

/-- What the gNB-DU may do with a MEASUREMENT ACTIVATION. -/
abbrev measurementActivationHandlingAllowed : Rule (Conduct "MEASUREMENT ACTIVATION") where
  sources := [⟨"38.473", "8.13.19.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked measurementActivationHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "Request Type" "activate", list "PRS Measurement Info List" [[num "Point A" 1, word "MeasPRS Periodicity" "ms20", num "MeasPRS Offset" 1, word "Measurement PRS Length" "ms1dot5"]]], deed := { what := "takes it into account when it activates in the UE the measurement gap that was configured in advance", ie := ["PRS Measurement Info List"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "Request Type" "activate", list "PRS Measurement Info List" [[num "Point A" 1, word "MeasPRS Periodicity" "ms20", num "MeasPRS Offset" 1, word "Measurement PRS Length" "ms1dot5"]]], deed := { what := "takes it into account when it activates in the UE the measurement gap that was configured in advance", yes := false, ie := ["PRS Measurement Info List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementActivationHandlingAllowed.watch : Watch measurementActivationHandlingAllowed where read := conduct "MEASUREMENT ACTIVATION"

/-! ## 8.13.20.1 General of Positioning System Information Delivery -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningSystemInformationDeliveryCommandSignallingInGeneral : Rule (Signalled "Positioning System Information Delivery") where
  sources := [⟨"38.473", "8.13.20.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", []⟩
  broken := ⟨"POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandSignallingInGeneral.watch : Watch positioningSystemInformationDeliveryCommandSignallingInGeneral where read := signalled "Positioning System Information Delivery" ["POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"]

/-! ## 8.13.20.2 Successful Operation of Positioning System Information Delivery -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningSystemInformationDeliveryCommandAtWork : MessageSent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "NR CGI" 7, num "PosSIType List" 7, num "Confirmed UE ID" 7], facts := [{ what := "this identifies the NR cell", ie := ["NR CGI"] }] }

/-- The gNB-CU sends a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND to the gNB-DU, which starts the procedure. -/
abbrev positioningSystemInformationDeliveryCommandPasses : Rule (MessageSent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "8.13.20.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningSystemInformationDeliveryCommandAtWork
  broken := { positioningSystemInformationDeliveryCommandAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandPasses.watch : Watch positioningSystemInformationDeliveryCommandPasses where read := sentAfter "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"

/-- The rows of the rule below. -/
def positioningSystemInformationDeliveryCommandHandlingRows : List Duty := [
  { ie := ["PosSIType List"], deed := "broadcasts the Positioning SI messages that it names", when := .not (.inside "PosSIType List" (.has "Delivery Status Request")) },
  { ie := ["Confirmed UE ID"], deed := "deletes the context of the UE", when := .both (.not (.fact "the UE is in the RRC connected state")) (.fact "it has a context for the UE") },
  { ie := ["PosSIType List", "Delivery Status Request"], deed := "starts to broadcast the Positioning SI message of the PosSI Type, as in TS 38.331", when := .is "Delivery Status Request" ["start"], ifSupported := true },
  { ie := ["PosSIType List", "Delivery Status Request"], deed := "stops to broadcast the Positioning SI message of the PosSI Type, as in TS 38.331", when := .is "Delivery Status Request" ["stop"], ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND. -/
abbrev positioningSystemInformationDeliveryCommandHandling : Rule (Conduct "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "8.13.20.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningSystemInformationDeliveryCommandHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningSystemInformationDeliveryCommandHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "NR CGI" 7, list "PosSIType List" [[num "PosSI Type" 1]], num "Confirmed UE ID" 7], deed := { what := "broadcasts the Positioning SI messages that it names", ie := ["PosSIType List"] } }
  broken := { node := "gNB-DU", ies := [num "NR CGI" 7, list "PosSIType List" [[num "PosSI Type" 1]], num "Confirmed UE ID" 7], deed := { what := "broadcasts the Positioning SI messages that it names", yes := false, ie := ["PosSIType List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandHandling.watch : Watch positioningSystemInformationDeliveryCommandHandling where read := conduct "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"

/-- The rows of the rule below. -/
def positioningSystemInformationDeliveryCommandHandlingAllowedRows : List Duty := [
  { deed := "starts the gNB-DU Configuration Update procedure" }]

/-- What the gNB-DU may do with a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND. -/
abbrev positioningSystemInformationDeliveryCommandHandlingAllowed : Rule (Conduct "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "8.13.20.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked positioningSystemInformationDeliveryCommandHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "NR CGI" 7, num "PosSIType List" 7, num "Confirmed UE ID" 7], deed := { what := "starts the gNB-DU Configuration Update procedure" } }
  broken := { node := "gNB-DU", ies := [num "NR CGI" 7, num "PosSIType List" 7, num "Confirmed UE ID" 7], deed := { what := "starts the gNB-DU Configuration Update procedure", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandHandlingAllowed.watch : Watch positioningSystemInformationDeliveryCommandHandlingAllowed where read := conduct "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"

/-- The rows of the rule below. -/
def gnbDuConfigurationUpdateInUePositioningIncludesRows : List Inclusion := [
  { ie := ["Dedicated SI Delivery Needed UE List"], when := .both (.fact "the update follows a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") (.fact "some UEs cannot receive the system information by broadcast") }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew.
Differs: FiveG.F1ap.gnbDuConfigurationUpdateAtWork, FiveG.F1ap.gnbDuConfigurationUpdateInWarningAtWork, the same example in another file, which this one does not import -/
def gnbDuConfigurationUpdateInUePositioningAtWork : MessageSent "GNB-DU CONFIGURATION UPDATE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], list "Served Cells To Modify List" [[num "Old NR CGI" 7, group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]]]], list "Served Cells To Delete List" [[num "Old NR CGI" 7]], list "Cells Status List" [[num "NR CGI" 7, num "Service Status" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]], facts := [{ what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] }, { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] }, { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] }, { what := "it has every active cell", ie := ["Cells Status List"] }, { what := "the update follows a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "gNB-DU System Information"], place := [1] }, { what := "the update follows a SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] }, { what := "it has just taken into operational use the data that the message updates" }] }

/-- The IEs that the gNB-DU writes in a GNB-DU CONFIGURATION UPDATE, or leaves out, in each case. -/
abbrev gnbDuConfigurationUpdateInUePositioningIncludes : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "8.13.20.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes gnbDuConfigurationUpdateInUePositioningIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes gnbDuConfigurationUpdateInUePositioningIncludesRows, right = true
  respected := gnbDuConfigurationUpdateInUePositioningAtWork
  broken := gnbDuConfigurationUpdateInUePositioningAtWork.lacking [["Dedicated SI Delivery Needed UE List"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdateInUePositioningIncludes.watch : Watch gnbDuConfigurationUpdateInUePositioningIncludes where read := sentAfter "GNB-DU CONFIGURATION UPDATE"

/-! ## 8.13.21.2 Successful Operation of SRS Information Reservation Notification -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def srsInformationReservationNotificationAtWork : MessageSent "SRS INFORMATION RESERVATION NOTIFICATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, word "SRS Reservation Type" "reserve"] }

/-- The gNB-CU sends a SRS INFORMATION RESERVATION NOTIFICATION to the gNB-DU, which starts the procedure. -/
abbrev srsInformationReservationNotificationPasses : Rule (MessageSent "SRS INFORMATION RESERVATION NOTIFICATION") where
  sources := [⟨"38.473", "8.13.21.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := srsInformationReservationNotificationAtWork
  broken := { srsInformationReservationNotificationAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsInformationReservationNotificationPasses.watch : Watch srsInformationReservationNotificationPasses where read := sentAfter "SRS INFORMATION RESERVATION NOTIFICATION"

/-- The rows of the rule below. -/
def srsInformationReservationNotificationHandlingRows : List Duty := [
  { ie := ["SRS Reservation Type"], deed := "reserves the SRS information that the message names, the preconfigured one too, in the cells of the Positioning Validity Area Cell List", when := .is "SRS Reservation Type" ["reserve"] },
  { ie := ["SRS Reservation Type"], deed := "releases the SRS information that the message names, the preconfigured one too, in the cells of the Positioning Validity Area Cell List", when := .is "SRS Reservation Type" ["release"] }]

/-- What the gNB-DU does, and does not do, with a SRS INFORMATION RESERVATION NOTIFICATION. -/
abbrev srsInformationReservationNotificationHandling : Rule (Conduct "SRS INFORMATION RESERVATION NOTIFICATION") where
  sources := [⟨"38.473", "8.13.21.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked srsInformationReservationNotificationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked srsInformationReservationNotificationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "SRS Reservation Type" "reserve"], deed := { what := "reserves the SRS information that the message names, the preconfigured one too, in the cells of the Positioning Validity Area Cell List", ie := ["SRS Reservation Type"] } }
  broken := { node := "gNB-DU", ies := [word "SRS Reservation Type" "reserve"], deed := { what := "reserves the SRS information that the message names, the preconfigured one too, in the cells of the Positioning Validity Area Cell List", yes := false, ie := ["SRS Reservation Type"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsInformationReservationNotificationHandling.watch : Watch srsInformationReservationNotificationHandling where read := conduct "SRS INFORMATION RESERVATION NOTIFICATION"

end FiveG.F1ap
