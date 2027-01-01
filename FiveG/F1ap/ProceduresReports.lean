import FiveG.F1ap.Procedures

/-! F1AP, the self-optimisation, the reference time, the propagation delay, the QoE and the timing synchronisation: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.11.1.1 General of Access and Mobility Indication -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev accessAndMobilityIndicationSignallingInGeneral : Rule (Signalled "Access and Mobility Indication") where
  sources := [⟨"38.473", "8.11.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"ACCESS AND MOBILITY INDICATION", []⟩
  broken := ⟨"ACCESS AND MOBILITY INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationSignallingInGeneral.watch : Watch accessAndMobilityIndicationSignallingInGeneral where read := signalled "Access and Mobility Indication" ["ACCESS AND MOBILITY INDICATION"]

/-! ## 8.11.1.2 Successful Operation of Access and Mobility Indication -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def accessAndMobilityIndicationAtWork : MessageSent "ACCESS AND MOBILITY INDICATION" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "RA Report List" [[group "RA Report Container" [group "RA-ReportList-r16" []]]], list "RLF Report Information List" [[group "NR UE RLF Report Container" [group "nr-RLF-Report-r16" []], num "C-RNTI" 7]], list "Successful HO Report Information List" [[group "Successful HO Report Container" [group "SuccessHO-Report" []]]], group "Failure Reporting without RLF report" [num "gNB-DU UE F1AP ID" 7, num "Re-establishment or Recovery cell ID" 7, word "Failure Type" "too late LTM"], group "MRO for LTM Information" [num "gNB-CU or gNB-DU UE F1AP ID" 7, num "BFR SSB Index" 1]], facts := [{ what := "the gNB-DU responsible for the LTM failure is not the one that served the UE at the time of this failure" }, { what := "the source gNB-DU allocated this C-RNTI", ie := ["RLF Report Information List", "C-RNTI"], place := [1] }, { what := "this is the cell of the re-establishment or of the recovery", ie := ["Failure Reporting without RLF report", "Re-establishment or Recovery cell ID"] }, { what := "this is the gNB-DU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] }, { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] }] }

/-- The gNB-CU sends a ACCESS AND MOBILITY INDICATION to the gNB-DU, which starts the procedure. -/
abbrev accessAndMobilityIndicationPasses : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "8.11.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := accessAndMobilityIndicationAtWork
  broken := { accessAndMobilityIndicationAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationPasses.watch : Watch accessAndMobilityIndicationPasses where read := sentAfter "ACCESS AND MOBILITY INDICATION"

/-- The rows of the rule below. -/
def accessAndMobilityIndicationHandlingRows : List Duty := [
  { ie := ["RA Report List"], deed := "takes it into account to optimise the RACH access procedures" },
  { ie := ["RLF Report Information List"], deed := "takes it into account to optimise the parameters of mobility" },
  { ie := ["MRO for LTM Information", "BFR SSB Index"], deed := "considers that the UE named with it has recovered in the target DU from a beam failure after a successful LTM cell switch", ifSupported := true },
  { ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"], deed := "considers that the UE named with it has recovered, or was established again, in this SSB after the failure of an LTM cell switch", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a ACCESS AND MOBILITY INDICATION. -/
abbrev accessAndMobilityIndicationHandling : Rule (Conduct "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "8.11.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked accessAndMobilityIndicationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked accessAndMobilityIndicationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [list "RA Report List" [[raw "RA Report Container" [1]]]], deed := { what := "takes it into account to optimise the RACH access procedures", ie := ["RA Report List"] } }
  broken := { node := "gNB-DU", ies := [list "RA Report List" [[raw "RA Report Container" [1]]]], deed := { what := "takes it into account to optimise the RACH access procedures", yes := false, ie := ["RA Report List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationHandling.watch : Watch accessAndMobilityIndicationHandling where read := conduct "ACCESS AND MOBILITY INDICATION"

/-- The rows of the rule below. -/
def accessAndMobilityIndicationHandlingAllowedRows : List Duty := [
  { ie := ["Successful HO Report Information List"], deed := "takes it into account to optimise the parameters of mobility" },
  { ie := ["Successful PSCell Change Report Information List"], deed := "takes it into account to optimise the parameters of the change and the addition of a PSCell" },
  { ie := ["MRO for LTM Information", "BFR SSB Index"], deed := "takes it into account to optimise the choice of the target beam" },
  { ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"], deed := "takes it into account to optimise, for the UE named with it, the choice of the target beam or the parameters of the timing advance" },
  { ie := ["MRO for LTM Information", "TA Information"], deed := "takes it into account to optimise, for the UE named with it, the parameters of the timing advance or the choice of the target beam" }]

/-- What the gNB-DU may do with a ACCESS AND MOBILITY INDICATION. -/
abbrev accessAndMobilityIndicationHandlingAllowed : Rule (Conduct "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "8.11.1.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked accessAndMobilityIndicationHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [list "Successful HO Report Information List" [[raw "Successful HO Report Container" [1]]]], deed := { what := "takes it into account to optimise the parameters of mobility", ie := ["Successful HO Report Information List"] } }
  broken := { node := "gNB-DU", ies := [list "Successful HO Report Information List" [[raw "Successful HO Report Container" [1]]]], deed := { what := "takes it into account to optimise the parameters of mobility", yes := false, ie := ["Successful HO Report Information List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationHandlingAllowed.watch : Watch accessAndMobilityIndicationHandlingAllowed where read := conduct "ACCESS AND MOBILITY INDICATION"

/-! ## 8.11.2.1 General of DU-CU Access and Mobility Indication -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev duCuAccessAndMobilityIndicationSignallingInGeneral : Rule (Signalled "DU-CU Access and Mobility Indication") where
  sources := [⟨"38.473", "8.11.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"DU-CU ACCESS AND MOBILITY INDICATION", []⟩
  broken := ⟨"DU-CU ACCESS AND MOBILITY INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuAccessAndMobilityIndicationSignallingInGeneral.watch : Watch duCuAccessAndMobilityIndicationSignallingInGeneral where read := signalled "DU-CU Access and Mobility Indication" ["DU-CU ACCESS AND MOBILITY INDICATION"]

/-! ## 8.11.2.2 Successful Operation of DU-CU Access and Mobility Indication -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def duCuAccessAndMobilityIndicationAtWork : MessageSent "DU-CU ACCESS AND MOBILITY INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, group "MRO for LTM Information" [num "gNB-CU or gNB-DU UE F1AP ID" 7, num "BFR SSB Index" 1, num "Target SSB Index after Cell Switch Failure" 1, num "TA Information" 1]], facts := [{ what := "this is the gNB-CU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] }, { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] }, { what := "it is the SSB of the beam of the re-establishment or of the recovery, after the failure of an LTM cell switch", ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"] }, { what := "this TA value of TS 38.213 was used in the successful random access, when the LTM was recovered or the connection re-established in the same cell after the failure of a cell switch", ie := ["MRO for LTM Information", "TA Information"] }] }

/-- The gNB-DU sends a DU-CU ACCESS AND MOBILITY INDICATION to the gNB-CU, which starts the procedure. -/
abbrev duCuAccessAndMobilityIndicationPasses : Rule (MessageSent "DU-CU ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "8.11.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuAccessAndMobilityIndicationAtWork
  broken := { duCuAccessAndMobilityIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuAccessAndMobilityIndicationPasses.watch : Watch duCuAccessAndMobilityIndicationPasses where read := sentAfter "DU-CU ACCESS AND MOBILITY INDICATION"

/-- The rows of the rule below. -/
def duCuAccessAndMobilityIndicationHandlingRows : List Duty := [
  { ie := ["DL LBT Failure Information List"], deed := "takes it into account to optimise the parameters of mobility" }]

/-- What the gNB-CU does, and does not do, with a DU-CU ACCESS AND MOBILITY INDICATION. -/
abbrev duCuAccessAndMobilityIndicationHandling : Rule (Conduct "DU-CU ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "8.11.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked duCuAccessAndMobilityIndicationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked duCuAccessAndMobilityIndicationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [list "DL LBT Failure Information List" [[num "DL LBT Failure Information" 7]]], deed := { what := "takes it into account to optimise the parameters of mobility", ie := ["DL LBT Failure Information List"] } }
  broken := { node := "gNB-CU", ies := [list "DL LBT Failure Information List" [[num "DL LBT Failure Information" 7]]], deed := { what := "takes it into account to optimise the parameters of mobility", yes := false, ie := ["DL LBT Failure Information List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuAccessAndMobilityIndicationHandling.watch : Watch duCuAccessAndMobilityIndicationHandling where read := conduct "DU-CU ACCESS AND MOBILITY INDICATION"

/-! ## 8.12.1.1 General of Reference Time Information Reporting Control -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev referenceTimeInformationReportingControlSignallingInGeneral : Rule (Signalled "Reference Time Information Reporting Control") where
  sources := [⟨"38.473", "8.12.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"REFERENCE TIME INFORMATION REPORTING CONTROL", []⟩
  broken := ⟨"REFERENCE TIME INFORMATION REPORTING CONTROL", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportingControlSignallingInGeneral.watch : Watch referenceTimeInformationReportingControlSignallingInGeneral where read := signalled "Reference Time Information Reporting Control" ["REFERENCE TIME INFORMATION REPORTING CONTROL"]

/-! ## 8.12.1.2 Successful Operation of Reference Time Information Reporting Control -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def referenceTimeInformationReportingControlAtWork : MessageSent "REFERENCE TIME INFORMATION REPORTING CONTROL" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "Reporting Request Type" 7] }

/-- The gNB-CU sends a REFERENCE TIME INFORMATION REPORTING CONTROL to the gNB-DU, which starts the procedure. -/
abbrev referenceTimeInformationReportingControlPasses : Rule (MessageSent "REFERENCE TIME INFORMATION REPORTING CONTROL") where
  sources := [⟨"38.473", "8.12.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := referenceTimeInformationReportingControlAtWork
  broken := { referenceTimeInformationReportingControlAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportingControlPasses.watch : Watch referenceTimeInformationReportingControlPasses where read := sentAfter "REFERENCE TIME INFORMATION REPORTING CONTROL"

/-- The rows of the rule below. -/
def referenceTimeInformationReportingControlHandlingRows : List Duty := [
  { ie := ["Reporting Request Type", "Event Type"], deed := "reports the reference time information once, as an answer to this demand", when := .is "Event Type" ["on demand"], ifSupported := true },
  { ie := ["Reporting Request Type", "Event Type"], deed := "reports the reference time information again and again, with the period of the Report Periodicity Value", when := .is "Event Type" ["periodic"], ifSupported := true },
  { ie := ["Reporting Request Type", "Event Type"], deed := "stops the periodic reporting of the reference time information", when := .is "Event Type" ["stop"], ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a REFERENCE TIME INFORMATION REPORTING CONTROL. -/
abbrev referenceTimeInformationReportingControlHandling : Rule (Conduct "REFERENCE TIME INFORMATION REPORTING CONTROL") where
  sources := [⟨"38.473", "8.12.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked referenceTimeInformationReportingControlHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked referenceTimeInformationReportingControlHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [group "Reporting Request Type" [word "Event Type" "on demand"]], found := [{ what := "supports it", ie := ["Reporting Request Type", "Event Type"] }], deed := { what := "reports the reference time information once, as an answer to this demand", ie := ["Reporting Request Type", "Event Type"] } }
  broken := { node := "gNB-DU", ies := [group "Reporting Request Type" [word "Event Type" "on demand"]], found := [{ what := "supports it", ie := ["Reporting Request Type", "Event Type"] }], deed := { what := "reports the reference time information once, as an answer to this demand", yes := false, ie := ["Reporting Request Type", "Event Type"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportingControlHandling.watch : Watch referenceTimeInformationReportingControlHandling where read := conduct "REFERENCE TIME INFORMATION REPORTING CONTROL"

/-! ## 8.12.2.1 General of Reference Time Information Report -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev referenceTimeInformationReportSignallingInGeneral : Rule (Signalled "Reference Time Information Report") where
  sources := [⟨"38.473", "8.12.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"REFERENCE TIME INFORMATION REPORT", []⟩
  broken := ⟨"REFERENCE TIME INFORMATION REPORT", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportSignallingInGeneral.watch : Watch referenceTimeInformationReportSignallingInGeneral where read := signalled "Reference Time Information Report" ["REFERENCE TIME INFORMATION REPORT"]

/-! ## 8.12.2.2 Successful Operation of Reference Time Information Report -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def referenceTimeInformationReportAtWork : MessageSent "REFERENCE TIME INFORMATION REPORT" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Time Reference Information" 7] }

/-- The gNB-DU sends a REFERENCE TIME INFORMATION REPORT to the gNB-CU, which starts the procedure. -/
abbrev referenceTimeInformationReportPasses : Rule (MessageSent "REFERENCE TIME INFORMATION REPORT") where
  sources := [⟨"38.473", "8.12.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := referenceTimeInformationReportAtWork
  broken := { referenceTimeInformationReportAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportPasses.watch : Watch referenceTimeInformationReportPasses where read := sentAfter "REFERENCE TIME INFORMATION REPORT"

/-- The rows of the rule below. -/
def referenceTimeInformationReportAllowedOccasionsRows : List Occasion := [
  { when := .fact "the gNB-CU has sent a REFERENCE TIME INFORMATION REPORTING CONTROL, to which the report answers" }]

/-- When the gNB-DU may send a REFERENCE TIME INFORMATION REPORT. -/
abbrev referenceTimeInformationReportAllowedOccasions : Rule (SendingMoment "REFERENCE TIME INFORMATION REPORT") where
  sources := [⟨"38.473", "8.12.2.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked referenceTimeInformationReportAllowedOccasionsRows ≠ []
  demands x := x.sent = true
  respected := { node := "gNB-DU", known := [{ what := "the gNB-CU has sent a REFERENCE TIME INFORMATION REPORTING CONTROL, to which the report answers" }], sent := true }
  broken := { node := "gNB-DU", known := [{ what := "the gNB-CU has sent a REFERENCE TIME INFORMATION REPORTING CONTROL, to which the report answers" }], sent := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportAllowedOccasions.watch : Watch referenceTimeInformationReportAllowedOccasions where read := moments "REFERENCE TIME INFORMATION REPORT"

/-! ## 8.15.1.1 General of PDC Measurement Initiation -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev pdcMeasurementInitiationRequestSignallingInGeneral : Rule (Signalled "PDC Measurement Initiation") where
  sources := [⟨"38.473", "8.15.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"PDC MEASUREMENT INITIATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"PDC MEASUREMENT INITIATION REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestSignallingInGeneral.watch : Watch pdcMeasurementInitiationRequestSignallingInGeneral where read := signalled "PDC Measurement Initiation" ["PDC MEASUREMENT INITIATION REQUEST", "PDC MEASUREMENT INITIATION RESPONSE", "PDC MEASUREMENT INITIATION FAILURE"]

/-! ## 8.15.1.2 Successful Operation of PDC Measurement Initiation -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pdcMeasurementInitiationRequestAtWork : MessageSent "PDC MEASUREMENT INITIATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "Periodic", word "PDC Measurement Periodicity" "80ms", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]] }

/-- The gNB-CU sends a PDC MEASUREMENT INITIATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev pdcMeasurementInitiationRequestPasses : Rule (MessageSent "PDC MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "8.15.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pdcMeasurementInitiationRequestAtWork
  broken := { pdcMeasurementInitiationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestPasses.watch : Watch pdcMeasurementInitiationRequestPasses where read := sentAfter "PDC MEASUREMENT INITIATION REQUEST"

/-- The rows of the rule below. -/
def pdcMeasurementInitiationRequestHandlingRows : List Duty := [
  { deed := "sends PDC MEASUREMENT INITIATION RESPONSE", when := .fact "it can initiate at least one of the requested PDC measurements" },
  { deed := "sends PDC MEASUREMENT INITIATION RESPONSE", when := .not (.fact "it can initiate at least one of the requested PDC measurements"), yes := false },
  { ie := ["PDC Report Type"], deed := "initiates the requested measurements, and then starts the PDC Measurement Report procedure for them again and again, with the period that is asked for", when := .both (.is "PDC Report Type" ["Periodic"]) (.fact "it can initiate at least one of the requested PDC measurements") }]

/-- What the gNB-DU does, and does not do, with a PDC MEASUREMENT INITIATION REQUEST. -/
abbrev pdcMeasurementInitiationRequestHandling : Rule (Conduct "PDC MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "8.15.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked pdcMeasurementInitiationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked pdcMeasurementInitiationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]], found := [{ what := "it can initiate at least one of the requested PDC measurements" }], deed := { what := "sends PDC MEASUREMENT INITIATION RESPONSE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]], found := [{ what := "it can initiate at least one of the requested PDC measurements" }], deed := { what := "sends PDC MEASUREMENT INITIATION RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestHandling.watch : Watch pdcMeasurementInitiationRequestHandling where read := conduct "PDC MEASUREMENT INITIATION REQUEST"

/-- The rows of the rule below. -/
def pdcMeasurementInitiationResponseIncludesRows : List Inclusion := [
  { ie := ["PDC Measurement Result"], when := .inside "PDC MEASUREMENT INITIATION REQUEST" (.is "PDC Report Type" ["OnDemand"]) },
  { ie := ["PDC Measurement Result"], when := .inside "PDC MEASUREMENT INITIATION REQUEST" (.is "PDC Report Type" ["Periodic"]), yes := false }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pdcMeasurementInitiationResponseAtWork : MessageSent "PDC MEASUREMENT INITIATION RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, group "PDC MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "Periodic", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]]], facts := [{ what := "the PDC measurement asked for has begun successfully" }] }

/-- The IEs that the gNB-DU writes in a PDC MEASUREMENT INITIATION RESPONSE, or leaves out, in each case. -/
abbrev pdcMeasurementInitiationResponseIncludes : Rule (MessageSent "PDC MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "8.15.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes pdcMeasurementInitiationResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes pdcMeasurementInitiationResponseIncludesRows, right = true
  respected := pdcMeasurementInitiationResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7, group "PDC MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "Periodic", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]]], facts := [{ what := "the PDC measurement asked for has begun successfully" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationResponseIncludes.watch : Watch pdcMeasurementInitiationResponseIncludes where read := fun l => sentAfter "PDC MEASUREMENT INITIATION RESPONSE" l (earlier := ["PDC MEASUREMENT INITIATION REQUEST"])

/-- The rows of the rule below. -/
def pdcMeasurementInitiationResponseHandlingRows : List Duty := [
  { deed := "considers that the gNB-DU has ended the PDC measurements for the UE", when := .inside "PDC MEASUREMENT INITIATION REQUEST" (.is "PDC Report Type" ["OnDemand"]) }]

/-- What the gNB-CU does, and does not do, with a PDC MEASUREMENT INITIATION RESPONSE. -/
abbrev pdcMeasurementInitiationResponseHandling : Rule (Conduct "PDC MEASUREMENT INITIATION RESPONSE") where
  sources := [⟨"38.473", "8.15.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked pdcMeasurementInitiationResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked pdcMeasurementInitiationResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7, group "PDC MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]]], deed := { what := "considers that the gNB-DU has ended the PDC measurements for the UE" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7, group "PDC MEASUREMENT INITIATION REQUEST" [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]]], deed := { what := "considers that the gNB-DU has ended the PDC measurements for the UE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationResponseHandling.watch : Watch pdcMeasurementInitiationResponseHandling where read := fun l => conduct "PDC MEASUREMENT INITIATION RESPONSE" l (earlier := ["PDC MEASUREMENT INITIATION REQUEST"])

/-! ## 8.15.1.3 Unsuccessful Operation of PDC Measurement Initiation -/

/-- The rows of the rule below. -/
def pdcMeasurementInitiationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends PDC MEASUREMENT INITIATION FAILURE", when := .not (.fact "it can initiate at least one of the requested PDC measurements") },
  { deed := "sends PDC MEASUREMENT INITIATION FAILURE", when := .fact "it can initiate at least one of the requested PDC measurements", yes := false }]

/-- What the gNB-DU does, and does not do, with a PDC MEASUREMENT INITIATION REQUEST. -/
abbrev pdcMeasurementInitiationRequestHandlingUnsuccessfully : Rule (Conduct "PDC MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "8.15.1.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked pdcMeasurementInitiationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked pdcMeasurementInitiationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]], found := [{ what := "it can initiate at least one of the requested PDC measurements", yes := false }], deed := { what := "sends PDC MEASUREMENT INITIATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, word "PDC Report Type" "OnDemand", list "PDC Measurement Quantities" [[word "PDC Measurement Quantities Item" "NR PDC TADV"]]], found := [{ what := "it can initiate at least one of the requested PDC measurements", yes := false }], deed := { what := "sends PDC MEASUREMENT INITIATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestHandlingUnsuccessfully.watch : Watch pdcMeasurementInitiationRequestHandlingUnsuccessfully where read := conduct "PDC MEASUREMENT INITIATION REQUEST"

/-! ## 8.15.2.1 General of PDC Measurement Report -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev pdcMeasurementReportSignallingInGeneral : Rule (Signalled "PDC Measurement Report") where
  sources := [⟨"38.473", "8.15.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"PDC MEASUREMENT REPORT", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"PDC MEASUREMENT REPORT", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementReportSignallingInGeneral.watch : Watch pdcMeasurementReportSignallingInGeneral where read := signalled "PDC Measurement Report" ["PDC MEASUREMENT REPORT"]

/-! ## 8.15.2.2 Successful Operation of PDC Measurement Report -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pdcMeasurementReportAtWork : MessageSent "PDC MEASUREMENT REPORT" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "PDC Measurement Result" 7], facts := [{ what := "these are results of the PDC measurement asked for" }, { what := "the results are those of the measurement configuration of the PDC MEASUREMENT INITIATION REQUEST to which the report belongs", ie := ["PDC Measurement Result"] }] }

/-- The gNB-DU sends a PDC MEASUREMENT REPORT to the gNB-CU, which starts the procedure. -/
abbrev pdcMeasurementReportPasses : Rule (MessageSent "PDC MEASUREMENT REPORT") where
  sources := [⟨"38.473", "8.15.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pdcMeasurementReportAtWork
  broken := { pdcMeasurementReportAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementReportPasses.watch : Watch pdcMeasurementReportPasses where read := sentAfter "PDC MEASUREMENT REPORT"

/-- The rows of the rule below. -/
def pdcMeasurementReportTellsRows : List Telling := [
  { ie := ["PDC Measurement Result"], fact := "the results are those of the measurement configuration of the PDC MEASUREMENT INITIATION REQUEST to which the report belongs" }]

/-- What the gNB-DU says by a PDC MEASUREMENT REPORT, or by an IE in it, is so. -/
abbrev pdcMeasurementReportTells : Rule (MessageSent "PDC MEASUREMENT REPORT") where
  sources := [⟨"38.473", "8.15.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells pdcMeasurementReportTellsRows ≠ []
  demands x := ∀ right ∈ x.tells pdcMeasurementReportTellsRows, right = true
  respected := pdcMeasurementReportAtWork
  broken := pdcMeasurementReportAtWork.denying "the results are those of the measurement configuration of the PDC MEASUREMENT INITIATION REQUEST to which the report belongs"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementReportTells.watch : Watch pdcMeasurementReportTells where read := sentAfter "PDC MEASUREMENT REPORT"

/-! ## 8.15.3.1 General of PDC Measurement Termination -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev pdcMeasurementTerminationCommandSignallingInGeneral : Rule (Signalled "PDC Measurement Termination") where
  sources := [⟨"38.473", "8.15.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"PDC MEASUREMENT TERMINATION COMMAND", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"PDC MEASUREMENT TERMINATION COMMAND", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandSignallingInGeneral.watch : Watch pdcMeasurementTerminationCommandSignallingInGeneral where read := signalled "PDC Measurement Termination" ["PDC MEASUREMENT TERMINATION COMMAND"]

/-! ## 8.15.3.2 Successful Operation of PDC Measurement Termination -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pdcMeasurementTerminationCommandAtWork : MessageSent "PDC MEASUREMENT TERMINATION COMMAND" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1] }

/-- The gNB-CU sends a PDC MEASUREMENT TERMINATION COMMAND to the gNB-DU, which starts the procedure. -/
abbrev pdcMeasurementTerminationCommandPasses : Rule (MessageSent "PDC MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "8.15.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := pdcMeasurementTerminationCommandAtWork
  broken := { pdcMeasurementTerminationCommandAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandPasses.watch : Watch pdcMeasurementTerminationCommandPasses where read := sentAfter "PDC MEASUREMENT TERMINATION COMMAND"

/-- The rows of the rule below. -/
def pdcMeasurementTerminationCommandHandlingRows : List Duty := [
  { ie := ["RAN UE PDC Measurement ID"], deed := "ends this PDC measurement", when := .fact "it can identify the measurement that was requested before" }]

/-- What the gNB-DU does, and does not do, with a PDC MEASUREMENT TERMINATION COMMAND. -/
abbrev pdcMeasurementTerminationCommandHandling : Rule (Conduct "PDC MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "8.15.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked pdcMeasurementTerminationCommandHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked pdcMeasurementTerminationCommandHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN UE PDC Measurement ID"] }], deed := { what := "ends this PDC measurement", ie := ["RAN UE PDC Measurement ID"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN UE PDC Measurement ID"] }], deed := { what := "ends this PDC measurement", yes := false, ie := ["RAN UE PDC Measurement ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandHandling.watch : Watch pdcMeasurementTerminationCommandHandling where read := conduct "PDC MEASUREMENT TERMINATION COMMAND"

/-- The rows of the rule below. -/
def pdcMeasurementTerminationCommandHandlingAllowedRows : List Duty := [
  { ie := ["RAN UE PDC Measurement ID"], deed := "releases the resources that it had allocated for this measurement", when := .fact "it can identify the measurement that was requested before" }]

/-- What the gNB-DU may do with a PDC MEASUREMENT TERMINATION COMMAND. -/
abbrev pdcMeasurementTerminationCommandHandlingAllowed : Rule (Conduct "PDC MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "8.15.3.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked pdcMeasurementTerminationCommandHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN UE PDC Measurement ID"] }], deed := { what := "releases the resources that it had allocated for this measurement", ie := ["RAN UE PDC Measurement ID"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN UE PDC Measurement ID"] }], deed := { what := "releases the resources that it had allocated for this measurement", yes := false, ie := ["RAN UE PDC Measurement ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandHandlingAllowed.watch : Watch pdcMeasurementTerminationCommandHandlingAllowed where read := conduct "PDC MEASUREMENT TERMINATION COMMAND"

/-! ## 8.15.3.4 Abnormal Conditions of PDC Measurement Termination -/

/-- The rows of the rule below. -/
def pdcMeasurementTerminationCommandHandlingAbnormallyRows : List Duty := [
  { deed := "ignores the message", when := .not (.fact "it can identify the measurement that was requested before") }]

/-- What the gNB-DU does, and does not do, with a PDC MEASUREMENT TERMINATION COMMAND. -/
abbrev pdcMeasurementTerminationCommandHandlingAbnormally : Rule (Conduct "PDC MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "8.15.3.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked pdcMeasurementTerminationCommandHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked pdcMeasurementTerminationCommandHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", yes := false }], deed := { what := "ignores the message" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", yes := false }], deed := { what := "ignores the message", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandHandlingAbnormally.watch : Watch pdcMeasurementTerminationCommandHandlingAbnormally where read := conduct "PDC MEASUREMENT TERMINATION COMMAND"

/-! ## 8.15.4.1 General of PDC Measurement Failure Indication -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev pdcMeasurementFailureIndicationSignallingInGeneral : Rule (Signalled "PDC Measurement Failure Indication") where
  sources := [⟨"38.473", "8.15.4.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"PDC MEASUREMENT FAILURE INDICATION", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"PDC MEASUREMENT FAILURE INDICATION", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementFailureIndicationSignallingInGeneral.watch : Watch pdcMeasurementFailureIndicationSignallingInGeneral where read := signalled "PDC Measurement Failure Indication" ["PDC MEASUREMENT FAILURE INDICATION"]

/-- The rows of the rule below. -/
def pdcMeasurementFailureIndicationTellsInGeneralRows : List Telling := [
  { ie := ["RAN UE PDC Measurement ID"], fact := "the measurement was requested with the PDC Measurement Initiation procedure and can no longer be reported" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def pdcMeasurementFailureIndicationAtWork : MessageSent "PDC MEASUREMENT FAILURE INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7], facts := [{ what := "the PDC measurements asked for before can no longer be reported" }, { what := "the measurement was requested with the PDC Measurement Initiation procedure and can no longer be reported", ie := ["RAN UE PDC Measurement ID"] }] }

/-- What the gNB-DU says by a PDC MEASUREMENT FAILURE INDICATION, or by an IE in it, is so. -/
abbrev pdcMeasurementFailureIndicationTellsInGeneral : Rule (MessageSent "PDC MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.15.4.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells pdcMeasurementFailureIndicationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells pdcMeasurementFailureIndicationTellsInGeneralRows, right = true
  respected := pdcMeasurementFailureIndicationAtWork
  broken := pdcMeasurementFailureIndicationAtWork.denying "the measurement was requested with the PDC Measurement Initiation procedure and can no longer be reported"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementFailureIndicationTellsInGeneral.watch : Watch pdcMeasurementFailureIndicationTellsInGeneral where read := sentAfter "PDC MEASUREMENT FAILURE INDICATION"

/-! ## 8.15.4.2 Successful Operation of PDC Measurement Failure Indication -/

/-- The gNB-DU sends a PDC MEASUREMENT FAILURE INDICATION to the gNB-CU, which starts the procedure. -/
abbrev pdcMeasurementFailureIndicationPasses : Rule (MessageSent "PDC MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.15.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := pdcMeasurementFailureIndicationAtWork
  broken := { pdcMeasurementFailureIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementFailureIndicationPasses.watch : Watch pdcMeasurementFailureIndicationPasses where read := sentAfter "PDC MEASUREMENT FAILURE INDICATION"

/-- The rows of the rule below. -/
def pdcMeasurementFailureIndicationHandlingRows : List Duty := [
  { ie := ["RAN UE PDC Measurement ID"], deed := "considers that the gNB-DU has ended these PDC measurements" }]

/-- What the gNB-CU does, and does not do, with a PDC MEASUREMENT FAILURE INDICATION. -/
abbrev pdcMeasurementFailureIndicationHandling : Rule (Conduct "PDC MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.15.4.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked pdcMeasurementFailureIndicationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked pdcMeasurementFailureIndicationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7], deed := { what := "considers that the gNB-DU has ended these PDC measurements", ie := ["RAN UE PDC Measurement ID"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "RAN UE PDC Measurement ID" 1, num "Cause" 7], deed := { what := "considers that the gNB-DU has ended these PDC measurements", yes := false, ie := ["RAN UE PDC Measurement ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementFailureIndicationHandling.watch : Watch pdcMeasurementFailureIndicationHandling where read := conduct "PDC MEASUREMENT FAILURE INDICATION"

/-! ## 8.16.1.1 General of QoE Information Transfer -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev qoeInformationTransferSignallingInGeneral : Rule (Signalled "QoE Information Transfer") where
  sources := [⟨"38.473", "8.16.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"QOE INFORMATION TRANSFER", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"QOE INFORMATION TRANSFER", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferSignallingInGeneral.watch : Watch qoeInformationTransferSignallingInGeneral where read := signalled "QoE Information Transfer" ["QOE INFORMATION TRANSFER"]

/-! ## 8.16.1.2 Successful operation of QoE Information Transfer -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def qoeInformationTransferAtWork : MessageSent "QOE INFORMATION TRANSFER" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "QoE Information List" [[list "DRB List" [[num "DRB ID" 7]]]]], facts := [{ what := "the QoE information is about these DRBs", ie := ["QoE Information List", "DRB List"], place := [1] }] }

/-- The gNB-CU sends a QOE INFORMATION TRANSFER to the gNB-DU, which starts the procedure. -/
abbrev qoeInformationTransferPasses : Rule (MessageSent "QOE INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.16.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := qoeInformationTransferAtWork
  broken := { qoeInformationTransferAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferPasses.watch : Watch qoeInformationTransferPasses where read := sentAfter "QOE INFORMATION TRANSFER"

/-- The rows of the rule below. -/
def qoeInformationTransferHandlingAllowedRows : List Duty := [
  { ie := ["QoE Information List"], deed := "takes it into account as TS 38.300 says" }]

/-- What the gNB-DU may do with a QOE INFORMATION TRANSFER. -/
abbrev qoeInformationTransferHandlingAllowed : Rule (Conduct "QOE INFORMATION TRANSFER") where
  sources := [⟨"38.473", "8.16.1.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked qoeInformationTransferHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "QoE Information List" [[]]], deed := { what := "takes it into account as TS 38.300 says", ie := ["QoE Information List"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "QoE Information List" [[]]], deed := { what := "takes it into account as TS 38.300 says", yes := false, ie := ["QoE Information List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferHandlingAllowed.watch : Watch qoeInformationTransferHandlingAllowed where read := conduct "QOE INFORMATION TRANSFER"

/-! ## 8.16.2.1 General of QoE Information Transfer Control -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev qoeInformationTransferControlSignallingInGeneral : Rule (Signalled "QoE Information Transfer Control") where
  sources := [⟨"38.473", "8.16.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"QOE INFORMATION TRANSFER CONTROL", []⟩
  broken := ⟨"QOE INFORMATION TRANSFER CONTROL", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferControlSignallingInGeneral.watch : Watch qoeInformationTransferControlSignallingInGeneral where read := signalled "QoE Information Transfer Control" ["QOE INFORMATION TRANSFER CONTROL"]

/-! ## 8.16.2.2 Successful operation of QoE Information Transfer Control -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def qoeInformationTransferControlAtWork : MessageSent "QOE INFORMATION TRANSFER CONTROL" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, group "Deactivate ALL" []] }

/-- The gNB-DU sends a QOE INFORMATION TRANSFER CONTROL to the gNB-CU, which starts the procedure. -/
abbrev qoeInformationTransferControlPasses : Rule (MessageSent "QOE INFORMATION TRANSFER CONTROL") where
  sources := [⟨"38.473", "8.16.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := qoeInformationTransferControlAtWork
  broken := { qoeInformationTransferControlAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferControlPasses.watch : Watch qoeInformationTransferControlPasses where read := sentAfter "QOE INFORMATION TRANSFER CONTROL"

/-- The rows of the rule below. -/
def qoeInformationTransferControlHandlingRows : List Duty := [
  { ie := ["Per UE", "Deactivation Indication List"], deed := "stops to transfer QoE information to the gNB-DU for the UEs of this list", ifSupported := true },
  { ie := ["Deactivate ALL"], deed := "stops to transfer QoE information to the gNB-DU for all the UEs that this gNB-DU serves", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a QOE INFORMATION TRANSFER CONTROL. -/
abbrev qoeInformationTransferControlHandling : Rule (Conduct "QOE INFORMATION TRANSFER CONTROL") where
  sources := [⟨"38.473", "8.16.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked qoeInformationTransferControlHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked qoeInformationTransferControlHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [group "Per UE" [list "Deactivation Indication List" [[num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7]]]], found := [{ what := "supports it", ie := ["Per UE", "Deactivation Indication List"] }], deed := { what := "stops to transfer QoE information to the gNB-DU for the UEs of this list", ie := ["Per UE", "Deactivation Indication List"] } }
  broken := { node := "gNB-CU", ies := [group "Per UE" [list "Deactivation Indication List" [[num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7]]]], found := [{ what := "supports it", ie := ["Per UE", "Deactivation Indication List"] }], deed := { what := "stops to transfer QoE information to the gNB-DU for the UEs of this list", yes := false, ie := ["Per UE", "Deactivation Indication List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferControlHandling.watch : Watch qoeInformationTransferControlHandling where read := conduct "QOE INFORMATION TRANSFER CONTROL"

/-! ## 8.17.1.1 General of Timing Synchronisation Status -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev timingSynchronisationStatusRequestSignallingInGeneral : Rule (Signalled "Timing Synchronisation Status") where
  sources := [⟨"38.473", "8.17.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"TIMING SYNCHRONISATION STATUS REQUEST", []⟩
  broken := ⟨"TIMING SYNCHRONISATION STATUS REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusRequestSignallingInGeneral.watch : Watch timingSynchronisationStatusRequestSignallingInGeneral where read := signalled "Timing Synchronisation Status" ["TIMING SYNCHRONISATION STATUS REQUEST", "TIMING SYNCHRONISATION STATUS RESPONSE", "TIMING SYNCHRONISATION STATUS FAILURE"]

/-! ## 8.17.1.2 Successful Operation of Timing Synchronisation Status -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def timingSynchronisationStatusRequestAtWork : MessageSent "TIMING SYNCHRONISATION STATUS REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, word "RAN TSS Request Type" "start"] }

/-- The gNB-CU sends a TIMING SYNCHRONISATION STATUS REQUEST to the gNB-DU, which starts the procedure. -/
abbrev timingSynchronisationStatusRequestPasses : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REQUEST") where
  sources := [⟨"38.473", "8.17.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := timingSynchronisationStatusRequestAtWork
  broken := { timingSynchronisationStatusRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusRequestPasses.watch : Watch timingSynchronisationStatusRequestPasses where read := sentAfter "TIMING SYNCHRONISATION STATUS REQUEST"

/-- The rows of the rule below. -/
def timingSynchronisationStatusRequestHandlingRows : List Duty := [
  { ie := ["RAN TSS Request Type"], deed := "starts to report the RAN timing synchronisation status", when := .both (.is "RAN TSS Request Type" ["start"]) (.fact "it can report the timing synchronisation status") },
  { ie := ["RAN TSS Request Type"], deed := "stops to report the RAN timing synchronisation status", when := .is "RAN TSS Request Type" ["stop"] },
  { deed := "sends TIMING SYNCHRONISATION STATUS RESPONSE", when := .fact "it can report the timing synchronisation status" },
  { deed := "sends TIMING SYNCHRONISATION STATUS RESPONSE", when := .not (.fact "it can report the timing synchronisation status"), yes := false }]

/-- What the gNB-DU does, and does not do, with a TIMING SYNCHRONISATION STATUS REQUEST. -/
abbrev timingSynchronisationStatusRequestHandling : Rule (Conduct "TIMING SYNCHRONISATION STATUS REQUEST") where
  sources := [⟨"38.473", "8.17.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked timingSynchronisationStatusRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked timingSynchronisationStatusRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "RAN TSS Request Type" "start"], found := [{ what := "it can report the timing synchronisation status", ie := ["RAN TSS Request Type"] }], deed := { what := "starts to report the RAN timing synchronisation status", ie := ["RAN TSS Request Type"] } }
  broken := { node := "gNB-DU", ies := [word "RAN TSS Request Type" "start"], found := [{ what := "it can report the timing synchronisation status", ie := ["RAN TSS Request Type"] }], deed := { what := "starts to report the RAN timing synchronisation status", yes := false, ie := ["RAN TSS Request Type"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusRequestHandling.watch : Watch timingSynchronisationStatusRequestHandling where read := conduct "TIMING SYNCHRONISATION STATUS REQUEST"

/-! ## 8.17.1.3 Unsuccessful Operation of Timing Synchronisation Status -/

/-- The rows of the rule below. -/
def timingSynchronisationStatusRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends TIMING SYNCHRONISATION STATUS FAILURE", when := .not (.fact "it can report the timing synchronisation status") },
  { deed := "sends TIMING SYNCHRONISATION STATUS FAILURE", when := .fact "it can report the timing synchronisation status", yes := false },
  { deed := "considers that the procedure has failed", when := .not (.fact "it can report the timing synchronisation status") }]

/-- What the gNB-DU does, and does not do, with a TIMING SYNCHRONISATION STATUS REQUEST. -/
abbrev timingSynchronisationStatusRequestHandlingUnsuccessfully : Rule (Conduct "TIMING SYNCHRONISATION STATUS REQUEST") where
  sources := [⟨"38.473", "8.17.1.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked timingSynchronisationStatusRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked timingSynchronisationStatusRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "RAN TSS Request Type" "start"], found := [{ what := "it can report the timing synchronisation status", yes := false }], deed := { what := "sends TIMING SYNCHRONISATION STATUS FAILURE" } }
  broken := { node := "gNB-DU", ies := [word "RAN TSS Request Type" "start"], found := [{ what := "it can report the timing synchronisation status", yes := false }], deed := { what := "sends TIMING SYNCHRONISATION STATUS FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusRequestHandlingUnsuccessfully.watch : Watch timingSynchronisationStatusRequestHandlingUnsuccessfully where read := conduct "TIMING SYNCHRONISATION STATUS REQUEST"

/-! ## 8.17.2.1 General of Timing Synchronisation Status Report -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev timingSynchronisationStatusReportSignallingInGeneral : Rule (Signalled "Timing Synchronisation Status Report") where
  sources := [⟨"38.473", "8.17.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"TIMING SYNCHRONISATION STATUS REPORT", []⟩
  broken := ⟨"TIMING SYNCHRONISATION STATUS REPORT", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusReportSignallingInGeneral.watch : Watch timingSynchronisationStatusReportSignallingInGeneral where read := signalled "Timing Synchronisation Status Report" ["TIMING SYNCHRONISATION STATUS REPORT"]

/-! ## 8.17.2.2 Successful Operation of Timing Synchronisation Status Report -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def timingSynchronisationStatusReportAtWork : MessageSent "TIMING SYNCHRONISATION STATUS REPORT" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "RAN Timing Synchronisation Status Information" 7] }

/-- The gNB-DU sends a TIMING SYNCHRONISATION STATUS REPORT to the gNB-CU, which starts the procedure. -/
abbrev timingSynchronisationStatusReportPasses : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REPORT") where
  sources := [⟨"38.473", "8.17.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := timingSynchronisationStatusReportAtWork
  broken := { timingSynchronisationStatusReportAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusReportPasses.watch : Watch timingSynchronisationStatusReportPasses where read := sentAfter "TIMING SYNCHRONISATION STATUS REPORT"

end FiveG.F1ap
