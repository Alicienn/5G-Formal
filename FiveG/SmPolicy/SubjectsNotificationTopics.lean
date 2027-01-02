import FiveG.SmPolicy.NotificationTopics

/-! The subjects of `FiveG/SmPolicy/NotificationTopics.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def notificationTopicsRevalidationSubject : Subject where
  title := "5G session policies: topics of the notification: revalidation"
  members := [⟨revalidationMayBeAskedForLater.watch⟩, ⟨revalidationTimeMayChange.watch⟩, ⟨revalidationMayBeDisabled.watch⟩, ⟨smfKeepsTheRevalidationTimer.watch⟩]
  scenario := courseOfPolicyValue 1 revalidationMayBeAskedForLater.respected ++ courseOfPolicyValue 2 revalidationTimeMayChange.respected ++ courseOfPolicyDeed 3 revalidationMayBeDisabled.respected ++
    courseOfPolicyDeed 4 smfKeepsTheRevalidationTimer.respected
  together := Or.inr (by decide +kernel)

def notificationTopicsAmbrAndDefaultQosSubject : Subject where
  title := "5G session policies: topics of the notification: AMBR and default QoS"
  members := [⟨pcfMayModifyAmbrAndQos.watch⟩, ⟨modifiedAmbrAndQosFitTheVplmn.watch⟩, ⟨splitSessionsEnforceTheAmbr.watch⟩]
  scenario := courseOfPolicyDeed 1 pcfMayModifyAmbrAndQos.respected ++ courseOfPolicyDeed 2 modifiedAmbrAndQosFitTheVplmn.respected ++ courseOfPolicyDeed 3 splitSessionsEnforceTheAmbr.respected
  together := Or.inr (by decide +kernel)

def notificationTopicsApplicationDetectionSubject : Subject where
  title := "5G session policies: topics of the notification: application detection"
  members := [⟨detectionRulesMayComeLater.watch⟩, ⟨detectionRulesWaitForTheirReason.watch⟩, ⟨mutingOfAnApplicationStays.watch⟩, ⟨smfActsOnDetectionRules.watch⟩]
  scenario := courseOfPolicyDeed 1 detectionRulesMayComeLater.respected ++ courseOfPolicyDeed 2 detectionRulesWaitForTheirReason.respected ++
    courseOfPolicyDeed 3 mutingOfAnApplicationStays.respected ++ courseOfPolicyDeed 4 smfActsOnDetectionRules.respected
  together := Or.inr (by decide +kernel)

def notificationTopics3gppPsDataOffSubject : Subject where
  title := "5G session policies: topics of the notification: 3GPP PS Data Off"
  members := [⟨serviceIsCheckedDuringDataOff.watch⟩, ⟨serviceIsSettledDuringDataOff.watch⟩, ⟨otherServicesWaitDuringDataOff.watch⟩, ⟨servicesComeBackAfterDataOff.watch⟩]
  scenario := courseOfPolicyDeed 1 serviceIsCheckedDuringDataOff.respected ++ courseOfPolicyDeed 2 serviceIsSettledDuringDataOff.respected ++
    courseOfPolicyDeed 3 otherServicesWaitDuringDataOff.respected ++ courseOfPolicyDeed 4 servicesComeBackAfterDataOff.respected
  together := Or.inr (by decide +kernel)

def notificationTopicsEmergencySessionsSubject : Subject where
  title := "5G session policies: topics of the notification: emergency sessions"
  members := [⟨emergencyServiceGetsItsRules.watch⟩, ⟨ueReservationIsRefusedInAnEmergency.watch⟩, ⟨smfServesTheEmergencyFlow.watch⟩, ⟨emergencyRulesAreRemoved.watch⟩,
    ⟨smfFollowsRemovedEmergencyRules.watch⟩]
  scenario := courseOfPolicyDeed 1 emergencyServiceGetsItsRules.respected ++ courseOfPolicyMessage 2 ueReservationIsRefusedInAnEmergency.respected ++
    courseOfPolicyDeed 3 smfServesTheEmergencyFlow.respected ++ courseOfPolicyDeed 4 emergencyRulesAreRemoved.respected ++ courseOfPolicyDeed 5 smfFollowsRemovedEmergencyRules.respected
  together := Or.inr (by decide +kernel)

def notificationTopicsOptionalRequestsSubject : Subject where
  title := "5G session policies: topics of the notification: optional requests"
  members := [⟨pcfMayAskForMore.watch⟩, ⟨requestsWaitForTheirFeature.watch⟩, ⟨removedRulesAreKeptForTheirResult.watch⟩, ⟨multihomedSessionHasItsRules.watch⟩, ⟨multihomedPoliciesAreSpread.watch⟩]
  scenario := courseOfPolicyDeed 1 pcfMayAskForMore.respected ++ courseOfPolicyDeed 2 requestsWaitForTheirFeature.respected ++ courseOfPolicyDeed 3 removedRulesAreKeptForTheirResult.respected ++
    courseOfPolicyDeed 4 multihomedSessionHasItsRules.respected ++ courseOfPolicyDeed 5 multihomedPoliciesAreSpread.respected
  together := Or.inr (by decide +kernel)

def notificationTopicsImsRestorationSubject : Subject where
  title := "5G session policies: topics of the notification: IMS restoration"
  members := [⟨signallingFlowsHaveRules.watch⟩, ⟨signallingRuleHasFlowsAndProtocol.watch⟩, ⟨signallingRulesAreAcknowledged.watch⟩, ⟨smfServesTheSignallingFlows.watch⟩,
    ⟨pcscfRestorationIsNotified.watch⟩, ⟨pcscfRestorationHasItsIndication.watch⟩, ⟨pcscfRestorationIsCarriedOut.watch⟩]
  scenario := courseOfPolicyDeed 1 signallingFlowsHaveRules.respected ++ courseOfPolicyValue 2 signallingRuleHasFlowsAndProtocol.respected ++
    courseOfPolicyMessage 3 signallingRulesAreAcknowledged.respected ++ courseOfPolicyDeed 4 smfServesTheSignallingFlows.respected ++
    courseOfPolicyDeed 5 pcscfRestorationIsNotified.respected ++ courseOfPolicyValue 6 pcscfRestorationHasItsIndication.respected ++
    courseOfPolicyDeed 7 pcscfRestorationIsCarriedOut.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
