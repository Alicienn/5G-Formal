import FiveG.F1ap.Broadcast

/-! F1AP, the MBS broadcast context: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def broadcastContextSetupRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BROADCAST CONTEXT SETUP REQUEST" { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 broadcastContextSetupRequestExample.message,
    knows 3 3 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "the broadcast context is set up" },
    knows 4 4 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 broadcastContextSetupResponseExample.message,
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 broadcastContextSetupRequestExample.message,
    knows 7 7 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP FAILURE" { what := "the setup of the broadcast context was unsuccessful" },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 broadcastContextSetupFailureExample.message]
def broadcastContextSetupRequestSubject : Subject where
  title := "F1AP: BROADCAST CONTEXT SETUP REQUEST, BROADCAST CONTEXT SETUP RESPONSE, BROADCAST CONTEXT SETUP FAILURE"
  members := [⟨broadcastContextSetupRequestPassage.watch⟩, ⟨broadcastContextSetupRequestComposition.watch⟩, ⟨broadcastContextSetupRequestSaysWhatIsSo.watch⟩, ⟨broadcastContextSetupResponsePassage.watch⟩, ⟨broadcastContextSetupResponseComposition.watch⟩, ⟨broadcastContextSetupResponseSaysWhatIsSo.watch⟩, ⟨broadcastContextSetupResponseAnswers.watch⟩, ⟨broadcastContextSetupFailurePassage.watch⟩, ⟨broadcastContextSetupFailureComposition.watch⟩, ⟨broadcastContextSetupFailureSaysWhatIsSo.watch⟩, ⟨broadcastContextSetupFailureAnswers.watch⟩]
  scenario := broadcastContextSetupRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def broadcastContextReleaseCommandCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 broadcastContextReleaseCommandExample.message,
    knows 2 2 "gNB-DU1" 1 "BROADCAST CONTEXT RELEASE COMPLETE" { what := "the broadcast context is released" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 broadcastContextReleaseCompleteExample.message]
def broadcastContextReleaseCommandSubject : Subject where
  title := "F1AP: BROADCAST CONTEXT RELEASE COMMAND, BROADCAST CONTEXT RELEASE COMPLETE"
  members := [⟨broadcastContextReleaseCommandPassage.watch⟩, ⟨broadcastContextReleaseCommandComposition.watch⟩, ⟨broadcastContextReleaseCompletePassage.watch⟩, ⟨broadcastContextReleaseCompleteComposition.watch⟩, ⟨broadcastContextReleaseCompleteSaysWhatIsSo.watch⟩, ⟨broadcastContextReleaseCompleteAnswers.watch⟩]
  scenario := broadcastContextReleaseCommandCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def broadcastContextReleaseRequestCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 broadcastContextReleaseRequestExample.message]
def broadcastContextReleaseRequestSubject : Subject where
  title := "F1AP: BROADCAST CONTEXT RELEASE REQUEST"
  members := [⟨broadcastContextReleaseRequestPassage.watch⟩, ⟨broadcastContextReleaseRequestComposition.watch⟩]
  scenario := broadcastContextReleaseRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def broadcastContextModificationRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
    knows 3 3 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "these endpoints are updated", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 broadcastContextModificationRequestExample.message,
    does 5 5 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "lets the IE replace all the MBS Service Area information that it received before", ie := ["MBS Service Area"] },
    knows 6 6 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "the broadcast context is modified" },
    knows 7 7 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    knows 8 8 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    knows 9 9 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "these endpoints are updated", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    sends 10 10 "gNB-DU1" "gNB-CU1" 1 broadcastContextModificationResponseExample.message,
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 broadcastContextModificationRequestExample.message,
    knows 12 12 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION FAILURE" { what := "the modification of the broadcast context has failed" },
    sends 13 13 "gNB-DU1" "gNB-CU1" 1 broadcastContextModificationFailureExample.message]
def broadcastContextModificationRequestSubject : Subject where
  title := "F1AP: BROADCAST CONTEXT MODIFICATION REQUEST, BROADCAST CONTEXT MODIFICATION RESPONSE, BROADCAST CONTEXT MODIFICATION FAILURE"
  members := [⟨broadcastContextModificationRequestPassage.watch⟩, ⟨broadcastContextModificationRequestComposition.watch⟩, ⟨broadcastContextModificationRequestSaysWhatIsSo.watch⟩, ⟨broadcastContextModificationRequestUse.watch⟩, ⟨broadcastContextModificationResponsePassage.watch⟩, ⟨broadcastContextModificationResponseComposition.watch⟩, ⟨broadcastContextModificationResponseSaysWhatIsSo.watch⟩, ⟨broadcastContextModificationResponseAnswers.watch⟩, ⟨broadcastContextModificationFailurePassage.watch⟩, ⟨broadcastContextModificationFailureComposition.watch⟩, ⟨broadcastContextModificationFailureSaysWhatIsSo.watch⟩, ⟨broadcastContextModificationFailureAnswers.watch⟩]
  scenario := broadcastContextModificationRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def broadcastTransportResourceRequestCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "BROADCAST TRANSPORT RESOURCE REQUEST" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Transport Request List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 broadcastTransportResourceRequestExample.message]
def broadcastTransportResourceRequestSubject : Subject where
  title := "F1AP: BROADCAST TRANSPORT RESOURCE REQUEST"
  members := [⟨broadcastTransportResourceRequestPassage.watch⟩, ⟨broadcastTransportResourceRequestComposition.watch⟩, ⟨broadcastTransportResourceRequestSaysWhatIsSo.watch⟩]
  scenario := broadcastTransportResourceRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
