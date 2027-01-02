import FiveG.SmPolicy.Notification

/-! The subjects of `FiveG/SmPolicy/Notification.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def notificationRequestsSubject : Subject where
  title := "5G session policies: notification: requests"
  members := [⟨notificationServesItsProcedures.watch⟩, ⟨pcfMayUpdateWithoutARequest.watch⟩, ⟨updateIsNotifiedToTheSmf.watch⟩, ⟨pcfMayAskForTheEnd.watch⟩, ⟨endIsAskedForAtTheSmf.watch⟩,
    ⟨temporalInvalidityIsEvaluated.watch⟩, ⟨temporalInvalidityMayChangePolicies.watch⟩]
  scenario := courseOfPolicyDeed 1 notificationServesItsProcedures.respected ++ courseOfPolicyDeed 2 pcfMayUpdateWithoutARequest.respected ++
    courseOfPolicyMessage 3 updateIsNotifiedToTheSmf.respected ++ courseOfPolicyDeed 4 pcfMayAskForTheEnd.respected ++ courseOfPolicyMessage 5 endIsAskedForAtTheSmf.respected ++
    courseOfPolicyDeed 6 temporalInvalidityIsEvaluated.respected ++ courseOfPolicyDeed 7 temporalInvalidityMayChangePolicies.respected
  together := Or.inr (by decide +kernel)

def notificationAnswersSubject : Subject where
  title := "5G session policies: notification: answers"
  members := [⟨successfulUpdateIsAnswered.watch⟩, ⟨acceptedEndIsAnswered.watch⟩, ⟨acceptedEndIsCarriedOut.watch⟩, ⟨errorsOfNotificationsAreAnswered.watch⟩, ⟨notificationsAreRedirected.watch⟩,
    ⟨collidingUpdateIsRefused.watch⟩]
  scenario := courseOfPolicyMessage 1 successfulUpdateIsAnswered.respected ++ courseOfPolicyMessage 2 acceptedEndIsAnswered.respected ++ courseOfPolicyDeed 3 acceptedEndIsCarriedOut.respected ++
    courseOfPolicyDeed 4 errorsOfNotificationsAreAnswered.respected ++ courseOfPolicyMessage 5 notificationsAreRedirected.respected ++
    courseOfPolicyMessage 6 collidingUpdateIsRefused.respected
  together := Or.inr (by decide +kernel)

def notificationRulesThatFailSubject : Subject where
  title := "5G session policies: notification: rules that fail"
  members := [⟨updateIsRefusedWhenEveryRuleFails.watch⟩, ⟨partialSuccessIsReported.watch⟩, ⟨campingReportMayComeWithAPartialSuccess.watch⟩, ⟨oneReportHasTheCampingReport.watch⟩,
    ⟨reportNamesTheFailedRules.watch⟩, ⟨existingRuleSurvivesAFailedChange.watch⟩, ⟨removalNeverFails.watch⟩, ⟨removalIsMadeUpForLater.watch⟩, ⟨pcfMayReactToAFailure.watch⟩,
    ⟨failedVersionsAreReported.watch⟩]
  scenario := courseOfPolicyMessage 1 updateIsRefusedWhenEveryRuleFails.respected ++ courseOfPolicyMessage 2 partialSuccessIsReported.respected ++
    courseOfPolicyValue 3 campingReportMayComeWithAPartialSuccess.respected ++ courseOfPolicyMessage 4 oneReportHasTheCampingReport.respected ++
    courseOfPolicyValue 5 reportNamesTheFailedRules.respected ++ courseOfPolicyDeed 6 existingRuleSurvivesAFailedChange.respected ++ courseOfPolicyDeed 7 removalNeverFails.respected ++
    courseOfPolicyDeed 8 removalIsMadeUpForLater.respected ++ courseOfPolicyDeed 9 pcfMayReactToAFailure.respected ++ courseOfPolicyValue 10 failedVersionsAreReported.respected
  together := Or.inr (by decide +kernel)

def notificationDecisionsThatFailSubject : Subject where
  title := "5G session policies: notification: decisions that fail"
  members := [⟨failedDecisionsRefuseTheRequest.watch⟩, ⟨failedDecisionsAreReportedAlone.watch⟩, ⟨failedDecisionsComeWithAPartialSuccess.watch⟩, ⟨failedDecisionsAloneHaveTheirError.watch⟩,
    ⟨invalidParametersMayBeDetailed.watch⟩, ⟨pcfDrawsTheConsequences.watch⟩]
  scenario := courseOfPolicyMessage 1 failedDecisionsRefuseTheRequest.respected ++ courseOfPolicyMessage 2 failedDecisionsAreReportedAlone.respected ++
    courseOfPolicyMessage 3 failedDecisionsComeWithAPartialSuccess.respected ++ courseOfPolicyMessage 4 failedDecisionsAloneHaveTheirError.respected ++
    courseOfPolicyValue 5 invalidParametersMayBeDetailed.respected ++ courseOfPolicyDeed 6 pcfDrawsTheConsequences.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
