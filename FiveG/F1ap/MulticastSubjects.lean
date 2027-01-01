import FiveG.F1ap.Multicast

/-! F1AP, the MBS multicast context: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- One message of each kind. -/
def multicastGroupPagingCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST GROUP PAGING" { what := "it says what the inactiveReceptionAllowed of TS 38.331 says", ie := ["Indication for Multicast RRC_INACTIVE Reception"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 multicastGroupPagingExample.message]
def multicastGroupPagingSubject : Subject where
  title := "F1AP: MULTICAST GROUP PAGING"
  members := [⟨multicastGroupPagingPassage.watch⟩, ⟨multicastGroupPagingComposition.watch⟩, ⟨multicastGroupPagingSaysWhatIsSo.watch⟩]
  scenario := multicastGroupPagingCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def multicastContextSetupRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 multicastContextSetupRequestExample.message,
    knows 2 2 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "the multicast context is set up" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 multicastContextSetupResponseExample.message,
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 multicastContextSetupRequestExample.message,
    knows 5 5 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP FAILURE" { what := "the setup of the multicast context was unsuccessful" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 multicastContextSetupFailureExample.message]
def multicastContextSetupRequestSubject : Subject where
  title := "F1AP: MULTICAST CONTEXT SETUP REQUEST, MULTICAST CONTEXT SETUP RESPONSE, MULTICAST CONTEXT SETUP FAILURE"
  members := [⟨multicastContextSetupRequestPassage.watch⟩, ⟨multicastContextSetupRequestComposition.watch⟩, ⟨multicastContextSetupResponsePassage.watch⟩, ⟨multicastContextSetupResponseComposition.watch⟩, ⟨multicastContextSetupResponseSaysWhatIsSo.watch⟩, ⟨multicastContextSetupResponseAnswers.watch⟩, ⟨multicastContextSetupFailurePassage.watch⟩, ⟨multicastContextSetupFailureComposition.watch⟩, ⟨multicastContextSetupFailureSaysWhatIsSo.watch⟩, ⟨multicastContextSetupFailureAnswers.watch⟩]
  scenario := multicastContextSetupRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def multicastContextReleaseCommandCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 multicastContextReleaseCommandExample.message,
    knows 2 2 "gNB-DU1" 1 "MULTICAST CONTEXT RELEASE COMPLETE" { what := "the multicast context is released" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 multicastContextReleaseCompleteExample.message]
def multicastContextReleaseCommandSubject : Subject where
  title := "F1AP: MULTICAST CONTEXT RELEASE COMMAND, MULTICAST CONTEXT RELEASE COMPLETE"
  members := [⟨multicastContextReleaseCommandPassage.watch⟩, ⟨multicastContextReleaseCommandComposition.watch⟩, ⟨multicastContextReleaseCompletePassage.watch⟩, ⟨multicastContextReleaseCompleteComposition.watch⟩, ⟨multicastContextReleaseCompleteSaysWhatIsSo.watch⟩, ⟨multicastContextReleaseCompleteAnswers.watch⟩]
  scenario := multicastContextReleaseCommandCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def multicastContextReleaseRequestCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 multicastContextReleaseRequestExample.message]
def multicastContextReleaseRequestSubject : Subject where
  title := "F1AP: MULTICAST CONTEXT RELEASE REQUEST"
  members := [⟨multicastContextReleaseRequestPassage.watch⟩, ⟨multicastContextReleaseRequestComposition.watch⟩]
  scenario := multicastContextReleaseRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def multicastContextModificationRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 multicastContextModificationRequestExample.message,
    knows 2 2 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "the multicast context is modified" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 multicastContextModificationResponseExample.message,
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 multicastContextModificationRequestExample.message,
    knows 5 5 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION FAILURE" { what := "the modification of the multicast context has failed" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 multicastContextModificationFailureExample.message]
def multicastContextModificationRequestSubject : Subject where
  title := "F1AP: MULTICAST CONTEXT MODIFICATION REQUEST, MULTICAST CONTEXT MODIFICATION RESPONSE, MULTICAST CONTEXT MODIFICATION FAILURE"
  members := [⟨multicastContextModificationRequestPassage.watch⟩, ⟨multicastContextModificationRequestComposition.watch⟩, ⟨multicastContextModificationResponsePassage.watch⟩, ⟨multicastContextModificationResponseComposition.watch⟩, ⟨multicastContextModificationResponseSaysWhatIsSo.watch⟩, ⟨multicastContextModificationResponseAnswers.watch⟩, ⟨multicastContextModificationFailurePassage.watch⟩, ⟨multicastContextModificationFailureComposition.watch⟩, ⟨multicastContextModificationFailureSaysWhatIsSo.watch⟩, ⟨multicastContextModificationFailureAnswers.watch⟩]
  scenario := multicastContextModificationRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
