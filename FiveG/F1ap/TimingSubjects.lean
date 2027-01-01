import FiveG.F1ap.Timing

/-! F1AP, delay measurements, QoE, timing synchronisation and cross-link interference: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def pdcMeasurementInitiationRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 pdcMeasurementInitiationRequestExample.message,
    knows 2 2 "gNB-DU1" 1 "PDC MEASUREMENT INITIATION RESPONSE" { what := "the PDC measurement asked for has begun successfully" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 pdcMeasurementInitiationResponseExample.message,
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 pdcMeasurementInitiationRequestExample.message,
    knows 5 5 "gNB-DU1" 1 "PDC MEASUREMENT INITIATION FAILURE" { what := "the PDC measurement asked for cannot be started" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 pdcMeasurementInitiationFailureExample.message]
def pdcMeasurementInitiationRequestSubject : Subject where
  title := "F1AP: PDC MEASUREMENT INITIATION REQUEST, PDC MEASUREMENT INITIATION RESPONSE, PDC MEASUREMENT INITIATION FAILURE"
  members := [⟨pdcMeasurementInitiationRequestPassage.watch⟩, ⟨pdcMeasurementInitiationRequestComposition.watch⟩, ⟨pdcMeasurementInitiationRequestIesInTheirCase.watch⟩, ⟨pdcMeasurementInitiationResponsePassage.watch⟩, ⟨pdcMeasurementInitiationResponseComposition.watch⟩, ⟨pdcMeasurementInitiationResponseSaysWhatIsSo.watch⟩, ⟨pdcMeasurementInitiationResponseAnswers.watch⟩, ⟨pdcMeasurementInitiationFailurePassage.watch⟩, ⟨pdcMeasurementInitiationFailureComposition.watch⟩, ⟨pdcMeasurementInitiationFailureSaysWhatIsSo.watch⟩, ⟨pdcMeasurementInitiationFailureAnswers.watch⟩]
  scenario := pdcMeasurementInitiationRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def pdcMeasurementReportCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "PDC MEASUREMENT REPORT" { what := "these are results of the PDC measurement asked for" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 pdcMeasurementReportExample.message,
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 pdcMeasurementTerminationCommandExample.message,
    knows 4 4 "gNB-DU1" 1 "PDC MEASUREMENT FAILURE INDICATION" { what := "the PDC measurements asked for before can no longer be reported" },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 pdcMeasurementFailureIndicationExample.message,
    knows 6 6 "gNB-CU1" 1 "QOE INFORMATION TRANSFER" { what := "the QoE information is about these DRBs", ie := ["QoE Information List", "DRB List"], place := [1] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 qoeInformationTransferExample.message]
def pdcMeasurementReportSubject : Subject where
  title := "F1AP: PDC MEASUREMENT REPORT, PDC MEASUREMENT TERMINATION COMMAND, PDC MEASUREMENT FAILURE INDICATION, QOE INFORMATION TRANSFER"
  members := [⟨pdcMeasurementReportPassage.watch⟩, ⟨pdcMeasurementReportComposition.watch⟩, ⟨pdcMeasurementReportSaysWhatIsSo.watch⟩, ⟨pdcMeasurementTerminationCommandPassage.watch⟩, ⟨pdcMeasurementTerminationCommandComposition.watch⟩, ⟨pdcMeasurementFailureIndicationPassage.watch⟩, ⟨pdcMeasurementFailureIndicationComposition.watch⟩, ⟨pdcMeasurementFailureIndicationSaysWhatIsSo.watch⟩, ⟨qoeInformationTransferPassage.watch⟩, ⟨qoeInformationTransferComposition.watch⟩, ⟨qoeInformationTransferSaysWhatIsSo.watch⟩]
  scenario := pdcMeasurementReportCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def qoeInformationTransferControlCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 qoeInformationTransferControlExample.message,
    does 2 2 "gNB-CU1" 1 "QOE INFORMATION TRANSFER CONTROL" { what := "deactivates the RAN visible QoE reporting of all the UEs that the gNB-DU serves", ie := ["Deactivate ALL"] }]
def qoeInformationTransferControlSubject : Subject where
  title := "F1AP: QOE INFORMATION TRANSFER CONTROL"
  members := [⟨qoeInformationTransferControlPassage.watch⟩, ⟨qoeInformationTransferControlComposition.watch⟩, ⟨qoeInformationTransferControlUseAdvised.watch⟩]
  scenario := qoeInformationTransferControlCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def timingSynchronisationStatusRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 timingSynchronisationStatusRequestExample.message,
    knows 2 2 "gNB-DU1" 1 "TIMING SYNCHRONISATION STATUS RESPONSE" { what := "the request to start or to stop the reporting of the RAN timing synchronisation status is confirmed" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 timingSynchronisationStatusResponseExample.message,
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 timingSynchronisationStatusRequestExample.message,
    knows 5 5 "gNB-DU1" 1 "TIMING SYNCHRONISATION STATUS FAILURE" { what := "the reporting of the RAN timing synchronisation status cannot be started" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 timingSynchronisationStatusFailureExample.message]
def timingSynchronisationStatusRequestSubject : Subject where
  title := "F1AP: TIMING SYNCHRONISATION STATUS REQUEST, TIMING SYNCHRONISATION STATUS RESPONSE, TIMING SYNCHRONISATION STATUS FAILURE"
  members := [⟨timingSynchronisationStatusRequestPassage.watch⟩, ⟨timingSynchronisationStatusRequestComposition.watch⟩, ⟨timingSynchronisationStatusResponsePassage.watch⟩, ⟨timingSynchronisationStatusResponseComposition.watch⟩, ⟨timingSynchronisationStatusResponseSaysWhatIsSo.watch⟩, ⟨timingSynchronisationStatusResponseAnswers.watch⟩, ⟨timingSynchronisationStatusFailurePassage.watch⟩, ⟨timingSynchronisationStatusFailureComposition.watch⟩, ⟨timingSynchronisationStatusFailureSaysWhatIsSo.watch⟩, ⟨timingSynchronisationStatusFailureAnswers.watch⟩]
  scenario := timingSynchronisationStatusRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def timingSynchronisationStatusReportCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 timingSynchronisationStatusReportExample.message,
    knows 2 2 "gNB-DU1" 1 "CLI INDICATION" { what := "it is the strongest DL SSB beam", ie := ["CLI Measurement Result List", "SSB Index"], place := [1] },
    knows 3 3 "gNB-DU1" 1 "CLI INDICATION" { what := "it is the strongest DL beam of NZP CSI-RS, by the relative index of the CSI-RS resource in the set of resources that was signalled", ie := ["CLI Measurement Result List", "NZP CSI-RS Resource Indication"], place := [1] },
    knows 4 4 "gNB-DU1" 1 "CLI INDICATION" { what := "CLI has to be mitigated", ie := ["CLI Measurement Result List", "CLI Mitigation Indication"], place := [1] },
    knows 5 5 "gNB-DU1" 1 "CLI INDICATION" { what := "the information on the SRS resource configuration is needed", ie := ["SRS Resource Indication"] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 cliIndicationExample.message]
def timingSynchronisationStatusReportSubject : Subject where
  title := "F1AP: TIMING SYNCHRONISATION STATUS REPORT, CLI INDICATION"
  members := [⟨timingSynchronisationStatusReportPassage.watch⟩, ⟨timingSynchronisationStatusReportComposition.watch⟩, ⟨cliIndicationPassage.watch⟩, ⟨cliIndicationComposition.watch⟩, ⟨cliIndicationSaysWhatIsSo.watch⟩]
  scenario := timingSynchronisationStatusReportCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
