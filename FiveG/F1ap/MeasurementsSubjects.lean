import FiveG.F1ap.Measurements

/-! F1AP, E-CID measurements, PRS and measurement gaps: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def eCidMeasurementInitiationRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "E-CID MEASUREMENT INITIATION REQUEST" { what := "the Measured Results List can be left out of the responses and of the reports, if no other quantity is asked for", ie := ["E-CID Measurement Quantities", "E-CID Measurement Quantities Item"], place := [1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 eCidMeasurementInitiationRequestExample.message,
    does 3 3 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION REQUEST" { what := "applies the period to the measurement of the NR Angle of Arrival", yes := false, ie := ["E-CID Measurement Periodicity"] },
    knows 4 4 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION RESPONSE" { what := "the E-CID measurement asked for has begun successfully" },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 eCidMeasurementInitiationResponseExample.message,
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 eCidMeasurementInitiationRequestExample.message,
    knows 7 7 "gNB-DU1" 1 "E-CID MEASUREMENT INITIATION FAILURE" { what := "the E-CID measurement asked for cannot be started" },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 eCidMeasurementInitiationFailureExample.message]
def eCidMeasurementInitiationRequestSubject : Subject where
  title := "F1AP: E-CID MEASUREMENT INITIATION REQUEST, E-CID MEASUREMENT INITIATION RESPONSE, E-CID MEASUREMENT INITIATION FAILURE"
  members := [⟨eCidMeasurementInitiationRequestPassage.watch⟩, ⟨eCidMeasurementInitiationRequestComposition.watch⟩, ⟨eCidMeasurementInitiationRequestIesInTheirCase.watch⟩, ⟨eCidMeasurementInitiationRequestContentAsSaid.watch⟩, ⟨eCidMeasurementInitiationRequestSaysWhatIsSo.watch⟩, ⟨eCidMeasurementInitiationRequestUse.watch⟩, ⟨eCidMeasurementInitiationResponsePassage.watch⟩, ⟨eCidMeasurementInitiationResponseComposition.watch⟩, ⟨eCidMeasurementInitiationResponseSaysWhatIsSo.watch⟩, ⟨eCidMeasurementInitiationResponseAnswers.watch⟩, ⟨eCidMeasurementInitiationFailurePassage.watch⟩, ⟨eCidMeasurementInitiationFailureComposition.watch⟩, ⟨eCidMeasurementInitiationFailureSaysWhatIsSo.watch⟩, ⟨eCidMeasurementInitiationFailureAnswers.watch⟩]
  scenario := eCidMeasurementInitiationRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def eCidMeasurementFailureIndicationCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "E-CID MEASUREMENT FAILURE INDICATION" { what := "the E-CID measurement asked for before can no longer be reported" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 eCidMeasurementFailureIndicationExample.message,
    knows 3 3 "gNB-DU1" 1 "E-CID MEASUREMENT REPORT" { what := "these are results of the E-CID measurement asked for" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 eCidMeasurementReportExample.message,
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 eCidMeasurementTerminationCommandExample.message,
    knows 6 6 "gNB-DU1" 1 "POSITIONING INFORMATION UPDATE" { what := "the SRS configuration has changed" },
    sends 7 7 "gNB-DU1" "gNB-CU1" 1 positioningInformationUpdateExample.message]
def eCidMeasurementFailureIndicationSubject : Subject where
  title := "F1AP: E-CID MEASUREMENT FAILURE INDICATION, E-CID MEASUREMENT REPORT, E-CID MEASUREMENT TERMINATION COMMAND, POSITIONING INFORMATION UPDATE"
  members := [⟨eCidMeasurementFailureIndicationPassage.watch⟩, ⟨eCidMeasurementFailureIndicationComposition.watch⟩, ⟨eCidMeasurementFailureIndicationSaysWhatIsSo.watch⟩, ⟨eCidMeasurementReportPassage.watch⟩, ⟨eCidMeasurementReportComposition.watch⟩, ⟨eCidMeasurementReportSaysWhatIsSo.watch⟩, ⟨eCidMeasurementTerminationCommandPassage.watch⟩, ⟨eCidMeasurementTerminationCommandComposition.watch⟩, ⟨positioningInformationUpdatePassage.watch⟩, ⟨positioningInformationUpdateComposition.watch⟩, ⟨positioningInformationUpdateSaysWhatIsSo.watch⟩]
  scenario := eCidMeasurementFailureIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def prsConfigurationRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 prsConfigurationRequestExample.message,
    knows 2 2 "gNB-DU1" 1 "PRS CONFIGURATION RESPONSE" { what := "the PRS transmissions are configured or updated" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 prsConfigurationResponseExample.message,
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 prsConfigurationRequestExample.message,
    knows 5 5 "gNB-DU1" 1 "PRS CONFIGURATION FAILURE" { what := "the gNB-DU can configure no PRS transmission" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 prsConfigurationFailureExample.message]
def prsConfigurationRequestSubject : Subject where
  title := "F1AP: PRS CONFIGURATION REQUEST, PRS CONFIGURATION RESPONSE, PRS CONFIGURATION FAILURE"
  members := [⟨prsConfigurationRequestPassage.watch⟩, ⟨prsConfigurationRequestComposition.watch⟩, ⟨prsConfigurationRequestIesInTheirCase.watch⟩, ⟨prsConfigurationResponsePassage.watch⟩, ⟨prsConfigurationResponseComposition.watch⟩, ⟨prsConfigurationResponseSaysWhatIsSo.watch⟩, ⟨prsConfigurationResponseAnswers.watch⟩, ⟨prsConfigurationFailurePassage.watch⟩, ⟨prsConfigurationFailureComposition.watch⟩, ⟨prsConfigurationFailureSaysWhatIsSo.watch⟩, ⟨prsConfigurationFailureAnswers.watch⟩]
  scenario := prsConfigurationRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def measurementPreconfigurationRequiredCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 measurementPreconfigurationRequiredExample.message,
    knows 2 2 "gNB-DU1" 1 "MEASUREMENT PRECONFIGURATION CONFIRM" { what := "the measurement gap or the PRS processing window of the UE is configured" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 measurementPreconfigurationConfirmExample.message,
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 measurementPreconfigurationRequiredExample.message,
    knows 5 5 "gNB-DU1" 1 "MEASUREMENT PRECONFIGURATION REFUSE" { what := "the configuration of the measurement gap or of the PRS processing window of the UE was unsuccessful" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 measurementPreconfigurationRefuseExample.message]
def measurementPreconfigurationRequiredSubject : Subject where
  title := "F1AP: MEASUREMENT PRECONFIGURATION REQUIRED, MEASUREMENT PRECONFIGURATION CONFIRM, MEASUREMENT PRECONFIGURATION REFUSE"
  members := [⟨measurementPreconfigurationRequiredPassage.watch⟩, ⟨measurementPreconfigurationRequiredComposition.watch⟩, ⟨measurementPreconfigurationConfirmPassage.watch⟩, ⟨measurementPreconfigurationConfirmComposition.watch⟩, ⟨measurementPreconfigurationConfirmContentAsSaid.watch⟩, ⟨measurementPreconfigurationConfirmSaysWhatIsSo.watch⟩, ⟨measurementPreconfigurationConfirmAnswers.watch⟩, ⟨measurementPreconfigurationRefusePassage.watch⟩, ⟨measurementPreconfigurationRefuseComposition.watch⟩, ⟨measurementPreconfigurationRefuseSaysWhatIsSo.watch⟩, ⟨measurementPreconfigurationRefuseAnswers.watch⟩]
  scenario := measurementPreconfigurationRequiredCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def measurementActivationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MEASUREMENT ACTIVATION" { what := "the measurement gap comes with this period, in ms", ie := ["PRS Measurement Info List", "MeasPRS Periodicity"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "MEASUREMENT ACTIVATION" { what := "the measurement gap has this offset, in subframes", ie := ["PRS Measurement Info List", "MeasPRS Offset"], place := [1] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 measurementActivationExample.message,
    knows 4 4 "gNB-CU1" 1 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "this identifies the NR cell", ie := ["NR CGI"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 positioningSystemInformationDeliveryCommandExample.message,
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 srsInformationReservationNotificationExample.message]
def measurementActivationSubject : Subject where
  title := "F1AP: MEASUREMENT ACTIVATION, POSITIONING SYSTEM INFORMATION DELIVERY COMMAND, SRS INFORMATION RESERVATION NOTIFICATION"
  members := [⟨measurementActivationPassage.watch⟩, ⟨measurementActivationComposition.watch⟩, ⟨measurementActivationSaysWhatIsSo.watch⟩, ⟨positioningSystemInformationDeliveryCommandPassage.watch⟩, ⟨positioningSystemInformationDeliveryCommandComposition.watch⟩, ⟨positioningSystemInformationDeliveryCommandSaysWhatIsSo.watch⟩, ⟨srsInformationReservationNotificationPassage.watch⟩, ⟨srsInformationReservationNotificationComposition.watch⟩]
  scenario := measurementActivationCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
