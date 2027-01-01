import FiveG.F1ap.Distribution

/-! F1AP, the multicast distribution and its notifications: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def multicastDistributionSetupRequestCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "it is the endpoint of the gNB-DU for the F1-U transport bearer", ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], place := [1] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 multicastDistributionSetupRequestExample.message,
    knows 3 3 "gNB-CU1" 1 "MULTICAST DISTRIBUTION SETUP RESPONSE" { what := "the Multicast F1-U Context is set up" },
    knows 4 4 "gNB-CU1" 1 "MULTICAST DISTRIBUTION SETUP RESPONSE" { what := "it is the endpoint of the gNB-CU for the F1-U transport bearer", ie := ["Multicast F1-U Context Setup List", "MRB F1-U TNL Info at CU"], place := [1] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 multicastDistributionSetupResponseExample.message,
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 multicastDistributionSetupRequestExample.message,
    knows 7 7 "gNB-CU1" 1 "MULTICAST DISTRIBUTION SETUP FAILURE" { what := "the setup of the Multicast F1-U Context was unsuccessful" },
    sends 8 8 "gNB-CU1" "gNB-DU1" 1 multicastDistributionSetupFailureExample.message]
def multicastDistributionSetupRequestSubject : Subject where
  title := "F1AP: MULTICAST DISTRIBUTION SETUP REQUEST, MULTICAST DISTRIBUTION SETUP RESPONSE, MULTICAST DISTRIBUTION SETUP FAILURE"
  members := [⟨multicastDistributionSetupRequestPassage.watch⟩, ⟨multicastDistributionSetupRequestComposition.watch⟩, ⟨multicastDistributionSetupRequestIesInTheirCase.watch⟩, ⟨multicastDistributionSetupRequestSaysWhatIsSo.watch⟩, ⟨multicastDistributionSetupResponsePassage.watch⟩, ⟨multicastDistributionSetupResponseComposition.watch⟩, ⟨multicastDistributionSetupResponseSaysWhatIsSo.watch⟩, ⟨multicastDistributionSetupResponseAnswers.watch⟩, ⟨multicastDistributionSetupFailurePassage.watch⟩, ⟨multicastDistributionSetupFailureComposition.watch⟩, ⟨multicastDistributionSetupFailureSaysWhatIsSo.watch⟩, ⟨multicastDistributionSetupFailureAnswers.watch⟩]
  scenario := multicastDistributionSetupRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def multicastDistributionReleaseCommandCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 multicastDistributionReleaseCommandExample.message,
    knows 2 2 "gNB-CU1" 1 "MULTICAST DISTRIBUTION RELEASE COMPLETE" { what := "the Multicast F1-U Context is released" },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 multicastDistributionReleaseCompleteExample.message]
def multicastDistributionReleaseCommandSubject : Subject where
  title := "F1AP: MULTICAST DISTRIBUTION RELEASE COMMAND, MULTICAST DISTRIBUTION RELEASE COMPLETE"
  members := [⟨multicastDistributionReleaseCommandPassage.watch⟩, ⟨multicastDistributionReleaseCommandComposition.watch⟩, ⟨multicastDistributionReleaseCompletePassage.watch⟩, ⟨multicastDistributionReleaseCompleteComposition.watch⟩, ⟨multicastDistributionReleaseCompleteSaysWhatIsSo.watch⟩, ⟨multicastDistributionReleaseCompleteAnswers.watch⟩]
  scenario := multicastDistributionReleaseCommandCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def multicastContextNotificationIndicationCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "MULTICAST CONTEXT NOTIFICATION INDICATION" { what := "the multicast context has changed" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 multicastContextNotificationIndicationExample.message,
    knows 3 3 "gNB-CU1" 1 "MULTICAST CONTEXT NOTIFICATION CONFIRM" { what := "the functions asked for are executed" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 multicastContextNotificationConfirmExample.message,
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 multicastContextNotificationIndicationExample.message,
    knows 6 6 "gNB-CU1" 1 "MULTICAST CONTEXT NOTIFICATION REFUSE" { what := "the execution of the functions asked for was not successful" },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 multicastContextNotificationRefuseExample.message]
def multicastContextNotificationIndicationSubject : Subject where
  title := "F1AP: MULTICAST CONTEXT NOTIFICATION INDICATION, MULTICAST CONTEXT NOTIFICATION CONFIRM, MULTICAST CONTEXT NOTIFICATION REFUSE"
  members := [⟨multicastContextNotificationIndicationPassage.watch⟩, ⟨multicastContextNotificationIndicationComposition.watch⟩, ⟨multicastContextNotificationIndicationSaysWhatIsSo.watch⟩, ⟨multicastContextNotificationConfirmPassage.watch⟩, ⟨multicastContextNotificationConfirmComposition.watch⟩, ⟨multicastContextNotificationConfirmSaysWhatIsSo.watch⟩, ⟨multicastContextNotificationConfirmAnswers.watch⟩, ⟨multicastContextNotificationRefusePassage.watch⟩, ⟨multicastContextNotificationRefuseComposition.watch⟩, ⟨multicastContextNotificationRefuseSaysWhatIsSo.watch⟩, ⟨multicastContextNotificationRefuseAnswers.watch⟩]
  scenario := multicastContextNotificationIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def multicastCommonConfigurationRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 multicastCommonConfigurationRequestExample.message,
    knows 2 2 "gNB-DU1" 1 "MULTICAST COMMON CONFIGURATION RESPONSE" { what := "the functions asked for are executed" },
    sends 3 3 "gNB-DU1" "gNB-CU1" 1 multicastCommonConfigurationResponseExample.message,
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 multicastCommonConfigurationRequestExample.message,
    knows 5 5 "gNB-DU1" 1 "MULTICAST COMMON CONFIGURATION REFUSE" { what := "the execution of the functions asked for was not successful" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 multicastCommonConfigurationRefuseExample.message]
def multicastCommonConfigurationRequestSubject : Subject where
  title := "F1AP: MULTICAST COMMON CONFIGURATION REQUEST, MULTICAST COMMON CONFIGURATION RESPONSE, MULTICAST COMMON CONFIGURATION REFUSE"
  members := [⟨multicastCommonConfigurationRequestPassage.watch⟩, ⟨multicastCommonConfigurationRequestComposition.watch⟩, ⟨multicastCommonConfigurationResponsePassage.watch⟩, ⟨multicastCommonConfigurationResponseComposition.watch⟩, ⟨multicastCommonConfigurationResponseSaysWhatIsSo.watch⟩, ⟨multicastCommonConfigurationResponseAnswers.watch⟩, ⟨multicastCommonConfigurationRefusePassage.watch⟩, ⟨multicastCommonConfigurationRefuseComposition.watch⟩, ⟨multicastCommonConfigurationRefuseSaysWhatIsSo.watch⟩, ⟨multicastCommonConfigurationRefuseAnswers.watch⟩]
  scenario := multicastCommonConfigurationRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
