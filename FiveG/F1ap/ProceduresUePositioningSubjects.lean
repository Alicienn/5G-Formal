import FiveG.F1ap.ProceduresUePositioning

/-! F1AP, the positioning of a UE, its SRS and its E-CID measurements, the PRS and the positioning system information: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def positioningInformationExchangeProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING INFORMATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Requested SRS Transmission Characteristics" 7] },
  does 2 2 "gNB-DU1" 1 "POSITIONING INFORMATION REQUEST" { what := "takes it into account when it configures the SRS transmissions of the UE", ie := ["Requested SRS Transmission Characteristics"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING INFORMATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Requested SRS Transmission Characteristics" [word "Resource Type" "periodic", group "FR1" [word "FR1 Bandwidth" "5"], list "SRS Resource Set List" [[list "Periodicity List" [[word "PeriodicitySRS" "0.125"]], num "Spatial Relation Information per SRS Resource" 7]]]] },
  does 4 4 "gNB-DU1" 1 "POSITIONING INFORMATION REQUEST" { what := "considers that the items of this list match one to one those of the Spatial Relation Information per SRS Resource", ie := ["Requested SRS Transmission Characteristics", "SRS Resource Set List", "Periodicity List"], place := [1] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING INFORMATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7] },
  finds 6 6 "gNB-DU1" 1 "POSITIONING INFORMATION REQUEST" { what := "it can provide some of the requested information", yes := false },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING INFORMATION FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING INFORMATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Requested SRS Transmission Characteristics" 7, word "SRS Positioning INACTIVE Query Indication" "true"] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING INFORMATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Requested SRS Transmission Characteristics" [word "Resource Type" "periodic", group "FR1" [word "FR1 Bandwidth" "5"], num "Positioning Validity Area Cell List" 7, num "Validity Area specific SRS Information" 7], word "SRS Positioning INACTIVE Query Indication" "true", num "Requested SRS Preconfiguration Characteristics List" 7] },
  knows 10 10 "gNB-DU1" 1 "POSITIONING INFORMATION RESPONSE" { what := "supports it", ie := ["SRS-PosRRC-InactiveConfig"] },
  knows 11 11 "gNB-DU1" 1 "POSITIONING INFORMATION RESPONSE" { what := "supports it", ie := ["SRS-PosRRC-InactiveValidityAreaConfig"] },
  knows 12 12 "gNB-DU1" 1 "POSITIONING INFORMATION RESPONSE" { what := "supports it", ie := ["SFN Initialisation Time"] },
  knows 13 13 "gNB-DU1" 1 "POSITIONING INFORMATION RESPONSE" { what := "supports it", ie := ["SRS Preconfiguration List"] },
  sends 14 14 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING INFORMATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRS Configuration" 7, num "SFN Initialisation Time" 7, group "SRS-PosRRC-InactiveConfig" [group "SRS-PosRRC-InactiveConfig" []], group "SRS-PosRRC-InactiveValidityAreaConfig" [group "SRS-PosRRC-InactiveValidityAreaConfig" []], num "SRS Preconfiguration List" 7] },
  knows 15 15 "gNB-DU1" 1 "POSITIONING INFORMATION FAILURE" { what := "no SRS transmission could be configured for the UE" },
  knows 16 16 "gNB-DU1" 1 "POSITIONING INFORMATION FAILURE" { what := "it tells why the request has failed", ie := ["Cause"] },
  sends 17 17 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING INFORMATION FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] }]
def positioningInformationExchangeProcedureSubject : Subject where
  title := "F1AP: Positioning Information Exchange"
  members := [⟨positioningInformationRequestSignallingInGeneral.watch⟩, ⟨positioningInformationRequestPasses.watch⟩, ⟨positioningInformationRequestHandlingAllowed.watch⟩, ⟨positioningInformationRequestHandling.watch⟩, ⟨positioningInformationResponseIncludes.watch⟩, ⟨positioningInformationRequestHandlingUnsuccessfully.watch⟩, ⟨positioningInformationFailureTellsUnsuccessfully.watch⟩]
  scenario := positioningInformationExchangeProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningActivationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING ACTIVATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Aperiodic" [word "Aperiodic" "true", num "SRS Resource Trigger" 7]] },
  does 2 2 "gNB-DU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "takes it into account when it triggers the aperiodic SRS transmission of the UE", ie := ["Aperiodic", "SRS Resource Trigger"] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING ACTIVATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "System Frame Number" 1] },
  does 4 4 "gNB-CU1" 1 "POSITIONING ACTIVATION RESPONSE" { what := "considers that it tells the time at which the SRS transmission of the UE is activated", ie := ["System Frame Number"] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING ACTIVATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Semi-persistent" [num "SRS Resource Set ID" 7]] },
  finds 6 6 "gNB-DU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "the UL SRS transmission is activated in the UE", yes := false },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING ACTIVATION FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  knows 8 8 "gNB-CU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "the SRS activation is asked to start at this time", ie := ["Activation Time"] },
  knows 9 9 "gNB-CU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "it is the UL SRS resource set to activate", ie := ["Semi-persistent", "SRS Resource Set ID"] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING ACTIVATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Semi-persistent" [num "SRS Resource Set ID" 7, num "SRS Spatial Relation" 7, num "Spatial Relation Information per SRS Resource" 7, num "Aggregated Positioning SRS Resource Set List" 7], num "Activation Time" 7] },
  knows 11 11 "gNB-DU1" 1 "POSITIONING ACTIVATION FAILURE" { what := "the activation of the UL SRS transmission in the UE was unsuccessful" },
  knows 12 12 "gNB-DU1" 1 "POSITIONING ACTIVATION FAILURE" { what := "the gNB-DU cannot trigger the aperiodic SRS transmission with the SRS Resource Trigger of the request", ie := ["Cause"] },
  knows 13 13 "gNB-DU1" 1 "POSITIONING ACTIVATION FAILURE" { what := "it tells why the activation has failed", ie := ["Cause"] },
  sends 14 14 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING ACTIVATION FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] }]
def positioningActivationProcedureSubject : Subject where
  title := "F1AP: Positioning Activation"
  members := [⟨positioningActivationRequestSignallingInGeneral.watch⟩, ⟨positioningActivationRequestPasses.watch⟩, ⟨positioningActivationRequestTells.watch⟩, ⟨positioningActivationRequestMayInclude.watch⟩, ⟨positioningActivationRequestHandling.watch⟩, ⟨positioningActivationResponseHandling.watch⟩, ⟨positioningActivationRequestHandlingUnsuccessfully.watch⟩, ⟨positioningActivationFailureTellsUnsuccessfully.watch⟩]
  scenario := positioningActivationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningDeactivationProcedureCourse : List Event := [
  knows 1 1 "gNB-CU1" 1 "POSITIONING DEACTIVATION" { what := "the UL SRS transmission that it names is to be deactivated in the UE" },
  knows 2 2 "gNB-CU1" 1 "POSITIONING DEACTIVATION" { what := "it names the UL SRS resource sets to deactivate, or asks to release all the resources" },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "POSITIONING DEACTIVATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "SRS Resource Set ID deactivation" [num "SRS Resource Set ID" 7]] }]
def positioningDeactivationProcedureSubject : Subject where
  title := "F1AP: Positioning Deactivation"
  members := [⟨positioningDeactivationSignallingInGeneral.watch⟩, ⟨positioningDeactivationTellsInGeneral.watch⟩, ⟨positioningDeactivationPasses.watch⟩, ⟨positioningDeactivationTells.watch⟩]
  scenario := positioningDeactivationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def eCidMeasurementInitiationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "E-CID MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]] },
  finds 2 2 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION REQUEST" { what := "it can initiate at least one of the requested E-CID measurements" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "E-CID Measurement Result" 7] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "E-CID MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "E-CID Measurement Result" 7] },
  does 6 6 "gNB-CU1" 1 "E-CID MEASUREMENT INITIATION RESPONSE" { what := "considers that the gNB-DU has ended the E-CID measurements for the UE" },
  sends 7 7 "gNB-CU1" "gNB-DU1" 1 { name := "E-CID MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]] },
  finds 8 8 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION REQUEST" { what := "it can initiate at least one of the requested E-CID measurements", yes := false },
  sends 9 9 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT INITIATION FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7] },
  knows 10 10 "gNB-CU1" 1 "E-CID MEASUREMENT INITIATION REQUEST" { what := "the Measured Results List can be left out of the responses and of the reports, if no other quantity is asked for", ie := ["E-CID Measurement Quantities", "E-CID Measurement Quantities Item"], place := [1] },
  sends 11 11 "gNB-CU1" "gNB-DU1" 1 { name := "E-CID MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", word "E-CID Measurement Periodicity" "120ms", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "Default"]]] },
  sends 12 12 "gNB-CU1" "gNB-DU1" 1 { name := "E-CID MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "Periodic", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "NR Angle of Arrival"]]] },
  knows 13 13 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION RESPONSE" { what := "the E-CID measurement asked for has begun successfully" },
  knows 14 14 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION RESPONSE" { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result", "Geographical Coordinates"] },
  knows 15 15 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION RESPONSE" { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result"] },
  knows 16 16 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION RESPONSE" { what := "the gNB-DU has a cell portion ID", ie := ["Cell Portion ID"] },
  sends 17 17 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT INITIATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1] }]
def eCidMeasurementInitiationProcedureSubject : Subject where
  title := "F1AP: E-CID Measurement Initiation"
  members := [⟨eCidMeasurementInitiationRequestSignallingInGeneral.watch⟩, ⟨eCidMeasurementInitiationRequestPasses.watch⟩, ⟨eCidMeasurementInitiationRequestHandling.watch⟩, ⟨eCidMeasurementInitiationResponseIncludes.watch⟩, ⟨eCidMeasurementInitiationResponseHandling.watch⟩, ⟨eCidMeasurementInitiationRequestHandlingUnsuccessfully.watch⟩]
  scenario := eCidMeasurementInitiationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def eCidMeasurementFailureIndicationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT FAILURE INDICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7] },
  does 2 2 "gNB-CU1" 1 "E-CID MEASUREMENT FAILURE INDICATION" { what := "considers that the gNB-DU has ended the E-CID measurements for the UE" },
  knows 3 3 "gNB-DU1" 1 "E-CID MEASUREMENT FAILURE INDICATION" { what := "the E-CID measurement asked for before can no longer be reported" },
  knows 4 4 "gNB-DU1" 1 "E-CID MEASUREMENT FAILURE INDICATION" { what := "the measurements were requested with the E-CID Measurement Initiation procedure and can no longer be reported", ie := ["RAN UE Measurement ID"] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT FAILURE INDICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, num "Cause" 7] }]
def eCidMeasurementFailureIndicationProcedureSubject : Subject where
  title := "F1AP: E-CID Measurement Failure Indication"
  members := [⟨eCidMeasurementFailureIndicationSignallingInGeneral.watch⟩, ⟨eCidMeasurementFailureIndicationTellsInGeneral.watch⟩, ⟨eCidMeasurementFailureIndicationPasses.watch⟩, ⟨eCidMeasurementFailureIndicationHandling.watch⟩]
  scenario := eCidMeasurementFailureIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def eCidMeasurementReportProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "E-CID MEASUREMENT INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, word "E-CID Report Characteristics" "OnDemand", list "E-CID Measurement Quantities" [[word "E-CID Measurement Quantities Item" "NR Angle of Arrival"]]] },
  knows 2 2 "gNB-DU1" 1 "E-CID MEASUREMENT REPORT" { what := "these are results of the E-CID measurement asked for" },
  knows 3 3 "gNB-DU1" 1 "E-CID MEASUREMENT REPORT" { what := "the gNB-DU has geographical coordinates", ie := ["E-CID Measurement Result", "Geographical Coordinates"] },
  knows 4 4 "gNB-DU1" 1 "E-CID MEASUREMENT REPORT" { what := "the gNB-DU has a cell portion ID", ie := ["Cell Portion ID"] },
  knows 5 5 "gNB-DU1" 1 "E-CID MEASUREMENT REPORT" { what := "the gNB-DU has the location of the mobile access point", ie := ["E-CID Measurement Result", "Mobile Access Point Location Information"] },
  knows 6 6 "gNB-DU1" 1 "E-CID MEASUREMENT REPORT" { what := "the results are those of the measurement configuration of the E-CID MEASUREMENT INITIATION REQUEST to which the report belongs", ie := ["E-CID Measurement Result"] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT REPORT", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1, group "E-CID Measurement Result" [num "Geographical Coordinates" 7, list "Measured Results List" [[num "Value Angle of Arrival NR" 7]], num "Mobile Access Point Location Information" 7], num "Cell Portion ID" 7] }]
def eCidMeasurementReportProcedureSubject : Subject where
  title := "F1AP: E-CID Measurement Report"
  members := [⟨eCidMeasurementReportSignallingInGeneral.watch⟩, ⟨eCidMeasurementReportPasses.watch⟩, ⟨eCidMeasurementReportTells.watch⟩, ⟨eCidMeasurementReportIncludes.watch⟩]
  scenario := eCidMeasurementReportProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def eCidMeasurementTerminationProcedureCourse : List Event := [
  knows 1 1 "gNB-CU1" 1 "E-CID MEASUREMENT TERMINATION COMMAND" { what := "the measurements that are to end are periodical E-CID measurements that the gNB-DU performs for the UE", ie := ["RAN UE Measurement ID"] },
  sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "E-CID MEASUREMENT TERMINATION COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "LMF UE Measurement ID" 1, num "RAN UE Measurement ID" 1] }]
def eCidMeasurementTerminationProcedureSubject : Subject where
  title := "F1AP: E-CID Measurement Termination"
  members := [⟨eCidMeasurementTerminationCommandSignallingInGeneral.watch⟩, ⟨eCidMeasurementTerminationCommandTellsInGeneral.watch⟩, ⟨eCidMeasurementTerminationCommandPasses.watch⟩]
  scenario := eCidMeasurementTerminationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningInformationUpdateProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING INFORMATION UPDATE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRS configuration" 7] },
  does 2 2 "gNB-CU1" 1 "POSITIONING INFORMATION UPDATE" { what := "considers it as the updated SRS configuration of the UE", ie := ["SRS configuration"] },
  knows 3 3 "gNB-DU1" 1 "POSITIONING INFORMATION UPDATE" { what := "the SRS configuration has changed" },
  knows 4 4 "gNB-DU1" 1 "POSITIONING INFORMATION UPDATE" { what := "the SRS configuration of the UE has changed" },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING INFORMATION UPDATE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7] }]
def positioningInformationUpdateProcedureSubject : Subject where
  title := "F1AP: Positioning Information Update"
  members := [⟨positioningInformationUpdateSignallingInGeneral.watch⟩, ⟨positioningInformationUpdateTellsInGeneral.watch⟩, ⟨positioningInformationUpdatePasses.watch⟩, ⟨positioningInformationUpdateHandling.watch⟩]
  scenario := positioningInformationUpdateProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def prsConfigurationExchangeProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "PRS CONFIGURATION REQUEST", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7, num "Requested DL PRS Transmission Characteristics" 7]]] },
  does 2 2 "gNB-DU1" 0 "PRS CONFIGURATION REQUEST" { what := "configures with it the DL-PRS transmission of this TRP", ie := ["PRS TRP List", "Requested DL PRS Transmission Characteristics"], place := [1] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "PRS CONFIGURATION REQUEST", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7]]] },
  finds 4 4 "gNB-DU1" 0 "PRS CONFIGURATION REQUEST" { what := "it has configured or updated the DL-PRS transmission of at least one of the TRPs" },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "PRS CONFIGURATION RESPONSE", ies := [num "Transaction ID" 7] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "PRS CONFIGURATION REQUEST", ies := [word "PRS Configuration Request Type" "configure", list "PRS TRP List" [[num "TRP ID" 7]]] },
  finds 7 7 "gNB-DU1" 0 "PRS CONFIGURATION REQUEST" { what := "it has configured or updated the DL-PRS transmission of at least one of the TRPs", yes := false },
  sends 8 8 "gNB-DU1" "gNB-CU1" 0 { name := "PRS CONFIGURATION FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "PRS CONFIGURATION REQUEST", ies := [num "Transaction ID" 7, word "PRS Configuration Request Type" "off", list "PRS TRP List" [[num "TRP ID" 7, num "PRS Transmission Off Information" 7]]] },
  knows 10 10 "gNB-DU1" 0 "PRS CONFIGURATION FAILURE" { what := "the gNB-DU can configure no PRS transmission" },
  knows 11 11 "gNB-DU1" 0 "PRS CONFIGURATION FAILURE" { what := "it tells why no DL-PRS transmission is configured or updated", ie := ["Cause"] },
  sends 12 12 "gNB-DU1" "gNB-CU1" 0 { name := "PRS CONFIGURATION FAILURE", ies := [num "Transaction ID" 7, num "Cause" 7] }]
def prsConfigurationExchangeProcedureSubject : Subject where
  title := "F1AP: PRS Configuration Exchange"
  members := [⟨prsConfigurationRequestSignallingInGeneral.watch⟩, ⟨prsConfigurationRequestPasses.watch⟩, ⟨prsConfigurationRequestHandlingAdvised.watch⟩, ⟨prsConfigurationRequestHandling.watch⟩, ⟨prsConfigurationRequestHandlingUnsuccessfully.watch⟩, ⟨prsConfigurationFailureTellsUnsuccessfully.watch⟩]
  scenario := prsConfigurationExchangeProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def measurementPreconfigurationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "MEASUREMENT PRECONFIGURATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]] },
  finds 2 2 "gNB-DU1" 0 "MEASUREMENT PRECONFIGURATION REQUIRED" { what := "it can configure a measurement gap or a PRS processing window" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "MEASUREMENT PRECONFIGURATION CONFIRM", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "PosMeasGapPreConfigList" [group "PosMeasGapPreConfigToAddModList" [group "PosMeasGapPreConfigToAddModList" []], group "PosMeasGapPreConfigToReleaseList" [group "PosMeasGapPreConfigToReleaseList" []]]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 0 { name := "MEASUREMENT PRECONFIGURATION CONFIRM", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "PosMeasGapPreConfigList" []] },
  finds 5 5 "gNB-CU1" 0 "MEASUREMENT PRECONFIGURATION CONFIRM" { what := "supports it", ie := ["PosMeasGapPreConfigList"] },
  does 6 6 "gNB-CU1" 0 "MEASUREMENT PRECONFIGURATION CONFIRM" { what := "takes into account the measurement gaps that it configures in advance", ie := ["PosMeasGapPreConfigList"] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "MEASUREMENT PRECONFIGURATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]] },
  finds 8 8 "gNB-DU1" 0 "MEASUREMENT PRECONFIGURATION REQUIRED" { what := "it can configure a measurement gap or a PRS processing window", yes := false },
  sends 9 9 "gNB-DU1" "gNB-CU1" 0 { name := "MEASUREMENT PRECONFIGURATION REFUSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 0 { name := "MEASUREMENT PRECONFIGURATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "TRP PRS Information List" [[num "TRP ID" 7, num "NR PCI" 1, num "PRS Configuration" 7]]] }]
def measurementPreconfigurationProcedureSubject : Subject where
  title := "F1AP: Measurement Preconfiguration"
  members := [⟨measurementPreconfigurationRequiredPasses.watch⟩, ⟨measurementPreconfigurationRequiredHandling.watch⟩, ⟨measurementPreconfigurationConfirmHandling.watch⟩, ⟨measurementPreconfigurationRequiredHandlingUnsuccessfully.watch⟩]
  scenario := measurementPreconfigurationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def measurementActivationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "MEASUREMENT ACTIVATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "Request Type" "activate", list "PRS Measurement Info List" [[num "Point A" 1, word "MeasPRS Periodicity" "ms20", num "MeasPRS Offset" 1, word "Measurement PRS Length" "ms1dot5"]]] },
  does 2 2 "gNB-DU1" 0 "MEASUREMENT ACTIVATION" { what := "takes it into account when it activates in the UE the measurement gap that was configured in advance", ie := ["PRS Measurement Info List"] },
  knows 3 3 "gNB-CU1" 0 "MEASUREMENT ACTIVATION" { what := "the measurement gap comes with this period, in ms", ie := ["PRS Measurement Info List", "MeasPRS Periodicity"], place := [1] },
  knows 4 4 "gNB-CU1" 0 "MEASUREMENT ACTIVATION" { what := "the measurement gap has this offset, in subframes", ie := ["PRS Measurement Info List", "MeasPRS Offset"], place := [1] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "MEASUREMENT ACTIVATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, word "Request Type" "activate", list "PRS Measurement Info List" [[num "Point A" 1, word "MeasPRS Periodicity" "ms20", num "MeasPRS Offset" 1, word "Measurement PRS Length" "ms1dot5"]]] }]
def measurementActivationProcedureSubject : Subject where
  title := "F1AP: Measurement Activation"
  members := [⟨measurementActivationPasses.watch⟩, ⟨measurementActivationHandlingAllowed.watch⟩]
  scenario := measurementActivationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def positioningSystemInformationDeliveryProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "NR CGI" 7, list "PosSIType List" [[num "PosSI Type" 1]], num "Confirmed UE ID" 7] },
  does 2 2 "gNB-DU1" 0 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "broadcasts the Positioning SI messages that it names", ie := ["PosSIType List"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "NR CGI" 7, num "PosSIType List" 7, num "Confirmed UE ID" 7] },
  does 4 4 "gNB-DU1" 0 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "starts the gNB-DU Configuration Update procedure" },
  knows 5 5 "gNB-CU1" 0 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "this identifies the NR cell", ie := ["NR CGI"] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "Transaction ID" 7, num "NR CGI" 7, num "PosSIType List" 7, num "Confirmed UE ID" 7] },
  knows 7 7 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] },
  knows 8 8 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] },
  knows 9 9 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] },
  knows 10 10 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every active cell", ie := ["Cells Status List"] },
  knows 11 11 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the update follows a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 12 12 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 13 13 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "gNB-DU System Information"], place := [1] },
  knows 14 14 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the update follows a SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 15 15 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], place := [1] },
  knows 16 16 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] },
  knows 17 17 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], place := [1] },
  knows 18 18 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] },
  knows 19 19 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] },
  knows 20 20 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] },
  knows 21 21 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has just taken into operational use the data that the message updates" },
  sends 22 22 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 7, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], list "Served Cells To Modify List" [[num "Old NR CGI" 7, group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]]]], list "Served Cells To Delete List" [[num "Old NR CGI" 7]], list "Cells Status List" [[num "NR CGI" 7, num "Service Status" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] }]
def positioningSystemInformationDeliveryProcedureSubject : Subject where
  title := "F1AP: Positioning System Information Delivery"
  members := [⟨positioningSystemInformationDeliveryCommandSignallingInGeneral.watch⟩, ⟨positioningSystemInformationDeliveryCommandPasses.watch⟩, ⟨positioningSystemInformationDeliveryCommandHandling.watch⟩, ⟨positioningSystemInformationDeliveryCommandHandlingAllowed.watch⟩, ⟨gnbDuConfigurationUpdateInUePositioningIncludes.watch⟩]
  scenario := positioningSystemInformationDeliveryProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def srsInformationReservationNotificationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "SRS INFORMATION RESERVATION NOTIFICATION", ies := [word "SRS Reservation Type" "reserve"] },
  does 2 2 "gNB-DU1" 0 "SRS INFORMATION RESERVATION NOTIFICATION" { what := "reserves the SRS information that the message names, the preconfigured one too, in the cells of the Positioning Validity Area Cell List", ie := ["SRS Reservation Type"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "SRS INFORMATION RESERVATION NOTIFICATION", ies := [num "Transaction ID" 7, word "SRS Reservation Type" "reserve"] }]
def srsInformationReservationNotificationProcedureSubject : Subject where
  title := "F1AP: SRS Information Reservation Notification"
  members := [⟨srsInformationReservationNotificationPasses.watch⟩, ⟨srsInformationReservationNotificationHandling.watch⟩]
  scenario := srsInformationReservationNotificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem positioningInformationRequestHandlingAllowedOrPositioningInformationRequestHandling : Apart positioningInformationRequestHandlingAllowed positioningInformationRequestHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningInformationRequestHandlingAllowedOrPositioningInformationRequestHandlingUnsuccessfully : Apart positioningInformationRequestHandlingAllowed positioningInformationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningInformationRequestHandlingOrPositioningInformationRequestHandlingUnsuccessfully : Apart positioningInformationRequestHandling positioningInformationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningActivationRequestHandlingOrPositioningActivationRequestHandlingUnsuccessfully : Apart positioningActivationRequestHandling positioningActivationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem eCidMeasurementInitiationRequestHandlingOrECidMeasurementInitiationRequestHandlingUnsuccessfully : Apart eCidMeasurementInitiationRequestHandling eCidMeasurementInitiationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem prsConfigurationRequestHandlingAdvisedOrPrsConfigurationRequestHandling : Apart prsConfigurationRequestHandlingAdvised prsConfigurationRequestHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem prsConfigurationRequestHandlingAdvisedOrPrsConfigurationRequestHandlingUnsuccessfully : Apart prsConfigurationRequestHandlingAdvised prsConfigurationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem prsConfigurationRequestHandlingOrPrsConfigurationRequestHandlingUnsuccessfully : Apart prsConfigurationRequestHandling prsConfigurationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem measurementPreconfigurationRequiredHandlingOrMeasurementPreconfigurationRequiredHandlingUnsuccessfully : Apart measurementPreconfigurationRequiredHandling measurementPreconfigurationRequiredHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem positioningSystemInformationDeliveryCommandHandlingOrPositioningSystemInformationDeliveryCommandHandlingAllowed : Apart positioningSystemInformationDeliveryCommandHandling positioningSystemInformationDeliveryCommandHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
