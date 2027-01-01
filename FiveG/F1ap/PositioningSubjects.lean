import FiveG.F1ap.Positioning

/-! F1AP, positioning measurements and TRP information: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- One message of each kind. -/
def positioningAssistanceInformationControlCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 positioningAssistanceInformationControlExample.message,
    knows 2 2 "gNB-DU1" 1 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "what the Positioning Assistance Information Failure List IE says is about these cells", ie := ["Positioning Broadcast Cells"] },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 positioningAssistanceInformationFeedbackExample.message]
def positioningAssistanceInformationControlSubject : Subject where
  title := "F1AP: POSITIONING ASSISTANCE INFORMATION CONTROL, POSITIONING ASSISTANCE INFORMATION FEEDBACK"
  members := [⟨positioningAssistanceInformationControlPassage.watch⟩, ⟨positioningAssistanceInformationControlComposition.watch⟩, ⟨positioningAssistanceInformationControlContentAsSaid.watch⟩, ⟨positioningAssistanceInformationFeedbackPassage.watch⟩, ⟨positioningAssistanceInformationFeedbackComposition.watch⟩, ⟨positioningAssistanceInformationFeedbackContentAsSaid.watch⟩, ⟨positioningAssistanceInformationFeedbackSaysWhatIsSo.watch⟩]
  scenario := positioningAssistanceInformationControlCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def positioningMeasurementRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["TRP Measurement Request List", "NR CGI"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "it is the factor of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], place := [1] },
    knows 3 3 "gNB-CU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "a value -n stands for kminusn of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor Extended"], place := [1] },
    knows 4 4 "gNB-CU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "the periodic reporting has no end", ie := ["Positioning Measurement Amount"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 positioningMeasurementRequestExample.message,
    does 6 6 "gNB-DU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "uses the IE", yes := false, ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], place := [1] },
    does 7 7 "gNB-DU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "uses the IE", yes := false, ie := ["Measurement Beam Information Request"] },
    does 8 8 "gNB-DU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "uses the IE", yes := false, ie := ["Response Time"] },
    does 9 9 "gNB-DU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "takes its own SFN initialisation time for the value of the IE", ie := ["SFN Initialisation Time"] },
    knows 10 10 "gNB-DU1" 1 "POSITIONING MEASUREMENT RESPONSE" { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] },
    sends 11 11 "gNB-DU1" "gNB-CU1" 1 positioningMeasurementResponseExample.message,
    sends 12 12 "gNB-CU1" "gNB-DU1" 1 positioningMeasurementRequestExample.message,
    knows 13 13 "gNB-DU1" 1 "POSITIONING MEASUREMENT FAILURE" { what := "the measurement has failed" },
    sends 14 14 "gNB-DU1" "gNB-CU1" 1 positioningMeasurementFailureExample.message]
def positioningMeasurementRequestSubject : Subject where
  title := "F1AP: POSITIONING MEASUREMENT REQUEST, POSITIONING MEASUREMENT RESPONSE, POSITIONING MEASUREMENT FAILURE"
  members := [⟨positioningMeasurementRequestPassage.watch⟩, ⟨positioningMeasurementRequestComposition.watch⟩, ⟨positioningMeasurementRequestIesInTheirCase.watch⟩, ⟨positioningMeasurementRequestContentAsSaid.watch⟩, ⟨positioningMeasurementRequestSaysWhatIsSo.watch⟩, ⟨positioningMeasurementRequestUse.watch⟩, ⟨positioningMeasurementRequestUseAllowed.watch⟩, ⟨positioningMeasurementResponsePassage.watch⟩, ⟨positioningMeasurementResponseComposition.watch⟩, ⟨positioningMeasurementResponseSaysWhatIsSo.watch⟩, ⟨positioningMeasurementFailurePassage.watch⟩, ⟨positioningMeasurementFailureComposition.watch⟩, ⟨positioningMeasurementFailureSaysWhatIsSo.watch⟩, ⟨positioningMeasurementFailureAnswers.watch⟩]
  scenario := positioningMeasurementRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def positioningMeasurementReportCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "POSITIONING MEASUREMENT REPORT" { what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 positioningMeasurementReportExample.message,
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 positioningMeasurementAbortExample.message,
    knows 4 4 "gNB-DU1" 1 "POSITIONING MEASUREMENT FAILURE INDICATION" { what := "the positioning measurements asked for before can no longer be reported" },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 positioningMeasurementFailureIndicationExample.message,
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 positioningMeasurementUpdateExample.message]
def positioningMeasurementReportSubject : Subject where
  title := "F1AP: POSITIONING MEASUREMENT REPORT, POSITIONING MEASUREMENT ABORT, POSITIONING MEASUREMENT FAILURE INDICATION, POSITIONING MEASUREMENT UPDATE"
  members := [⟨positioningMeasurementReportPassage.watch⟩, ⟨positioningMeasurementReportComposition.watch⟩, ⟨positioningMeasurementReportSaysWhatIsSo.watch⟩, ⟨positioningMeasurementAbortPassage.watch⟩, ⟨positioningMeasurementAbortComposition.watch⟩, ⟨positioningMeasurementFailureIndicationPassage.watch⟩, ⟨positioningMeasurementFailureIndicationComposition.watch⟩, ⟨positioningMeasurementFailureIndicationSaysWhatIsSo.watch⟩, ⟨positioningMeasurementUpdatePassage.watch⟩, ⟨positioningMeasurementUpdateComposition.watch⟩]
  scenario := positioningMeasurementReportCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def trpInformationRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 trpInformationRequestExample.message,
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 trpInformationResponseExample.message,
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 trpInformationRequestExample.message,
    knows 4 4 "gNB-DU1" 1 "TRP INFORMATION FAILURE" { what := "the TRP information asked for cannot be given" },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 trpInformationFailureExample.message]
def trpInformationRequestSubject : Subject where
  title := "F1AP: TRP INFORMATION REQUEST, TRP INFORMATION RESPONSE, TRP INFORMATION FAILURE"
  members := [⟨trpInformationRequestPassage.watch⟩, ⟨trpInformationRequestComposition.watch⟩, ⟨trpInformationResponsePassage.watch⟩, ⟨trpInformationResponseComposition.watch⟩, ⟨trpInformationFailurePassage.watch⟩, ⟨trpInformationFailureComposition.watch⟩, ⟨trpInformationFailureSaysWhatIsSo.watch⟩, ⟨trpInformationFailureAnswers.watch⟩]
  scenario := trpInformationRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
