import FiveG.F1ap.SrsPositioning

/-! F1AP, SRS for positioning: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def positioningInformationRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 positioningInformationRequestExample.message,
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 positioningInformationResponseExample.message,
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 positioningInformationRequestExample.message,
    knows 4 4 "gNB-DU1" 1 "POSITIONING INFORMATION FAILURE" { what := "no SRS transmission could be configured for the UE" },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 positioningInformationFailureExample.message]
def positioningInformationRequestSubject : Subject where
  title := "F1AP: POSITIONING INFORMATION REQUEST, POSITIONING INFORMATION RESPONSE, POSITIONING INFORMATION FAILURE"
  members := [⟨positioningInformationRequestPassage.watch⟩, ⟨positioningInformationRequestComposition.watch⟩, ⟨positioningInformationRequestIesInTheirCase.watch⟩, ⟨positioningInformationResponsePassage.watch⟩, ⟨positioningInformationResponseComposition.watch⟩, ⟨positioningInformationResponseContentAsSaid.watch⟩, ⟨positioningInformationFailurePassage.watch⟩, ⟨positioningInformationFailureComposition.watch⟩, ⟨positioningInformationFailureSaysWhatIsSo.watch⟩, ⟨positioningInformationFailureAnswers.watch⟩]
  scenario := positioningInformationRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def positioningActivationRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "the SRS activation is asked to start at this time", ie := ["Activation Time"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 positioningActivationRequestExample.message,
    does 3 3 "gNB-DU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "uses the IE", yes := false, ie := ["Semi-persistent", "SRS Resource Set ID"] },
    does 4 4 "gNB-DU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "uses the IE", yes := false, ie := ["Semi-persistent", "SRS Spatial Relation"] },
    knows 5 5 "gNB-DU1" 1 "POSITIONING ACTIVATION RESPONSE" { what := "the UL SRS is activated in the UE" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 positioningActivationResponseExample.message,
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 positioningActivationRequestExample.message,
    knows 8 8 "gNB-DU1" 1 "POSITIONING ACTIVATION FAILURE" { what := "the activation of the UL SRS transmission in the UE was unsuccessful" },
    sends 9 9 "gNB-DU1" "gNB-CU1" 1 positioningActivationFailureExample.message]
def positioningActivationRequestSubject : Subject where
  title := "F1AP: POSITIONING ACTIVATION REQUEST, POSITIONING ACTIVATION RESPONSE, POSITIONING ACTIVATION FAILURE"
  members := [⟨positioningActivationRequestPassage.watch⟩, ⟨positioningActivationRequestComposition.watch⟩, ⟨positioningActivationRequestSaysWhatIsSo.watch⟩, ⟨positioningActivationRequestUse.watch⟩, ⟨positioningActivationResponsePassage.watch⟩, ⟨positioningActivationResponseComposition.watch⟩, ⟨positioningActivationResponseSaysWhatIsSo.watch⟩, ⟨positioningActivationResponseAnswers.watch⟩, ⟨positioningActivationFailurePassage.watch⟩, ⟨positioningActivationFailureComposition.watch⟩, ⟨positioningActivationFailureSaysWhatIsSo.watch⟩, ⟨positioningActivationFailureAnswers.watch⟩]
  scenario := positioningActivationRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def positioningDeactivationCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 positioningDeactivationExample.message]
def positioningDeactivationSubject : Subject where
  title := "F1AP: POSITIONING DEACTIVATION"
  members := [⟨positioningDeactivationPassage.watch⟩, ⟨positioningDeactivationComposition.watch⟩]
  scenario := positioningDeactivationCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
