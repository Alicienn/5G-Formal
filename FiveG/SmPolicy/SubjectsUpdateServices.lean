import FiveG.SmPolicy.UpdateServices

/-! The subjects of `FiveG/SmPolicy/UpdateServices.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def updateServicesRequestsOfTheUePart1Subject : Subject where
  title := "5G session policies: services of the update: requests of the UE, part 1"
  members := [⟨ueRequestIsPassedOn.watch⟩, ⟨unchangedFiltersHaveOneElement.watch⟩, ⟨filtersAreDescribedAsTheUeDid.watch⟩, ⟨requestedGbrIsCalculated.watch⟩, ⟨another5qiMayBeAskedFor.watch⟩,
    ⟨ueRequestIsChecked.watch⟩, ⟨unknownServicesAreRefused.watch⟩]
  scenario := courseOfPolicyValue 1 ueRequestIsPassedOn.respected ++ courseOfPolicyValue 2 unchangedFiltersHaveOneElement.respected ++ courseOfPolicyValue 3 filtersAreDescribedAsTheUeDid.respected ++
    courseOfPolicyDeed 4 requestedGbrIsCalculated.respected ++ courseOfPolicyDeed 5 another5qiMayBeAskedFor.respected ++ courseOfPolicyDeed 6 ueRequestIsChecked.respected ++
    courseOfPolicyMessage 7 unknownServicesAreRefused.respected
  together := Or.inr (by decide +kernel)

def updateServicesRequestsOfTheUePart2Subject : Subject where
  title := "5G session policies: services of the update: requests of the UE, part 2"
  members := [⟨authorizedRequestBecomesRules.watch⟩, ⟨addedFiltersHaveTheirIdentity.watch⟩, ⟨smfDerivesTheQosRule.watch⟩, ⟨conflictingModificationIsIgnored.watch⟩, ⟨imsSignallingFlowIsAccepted.watch⟩,
    ⟨imsSignallingHasIts5qi.watch⟩]
  scenario := courseOfPolicyDeed 1 authorizedRequestBecomesRules.respected ++ courseOfPolicyValue 2 addedFiltersHaveTheirIdentity.respected ++ courseOfPolicyDeed 3 smfDerivesTheQosRule.respected ++
    courseOfPolicyDeed 4 conflictingModificationIsIgnored.respected ++ courseOfPolicyValue 5 imsSignallingFlowIsAccepted.respected ++ courseOfPolicyDeed 6 imsSignallingHasIts5qi.respected
  together := Or.inr (by decide +kernel)

def updateServicesEndInTheAnswerSubject : Subject where
  title := "5G session policies: services of the update: end in the answer"
  members := [⟨answerMayAskForTheEnd.watch⟩, ⟨endInTheAnswerHasItsCause.watch⟩, ⟨endInTheAnswerIsCarriedOut.watch⟩]
  scenario := courseOfPolicyValue 1 answerMayAskForTheEnd.respected ++ courseOfPolicyValue 2 endInTheAnswerHasItsCause.respected ++ courseOfPolicyDeed 3 endInTheAnswerIsCarriedOut.respected
  together := Or.inr (by decide +kernel)

def updateServicesTscUserPlaneNodeSubject : Subject where
  title := "5G session policies: services of the update: TSC user plane node"
  members := [⟨tscNodeIsReported.watch⟩, ⟨tscReportHasItsContent.watch⟩, ⟨tscContainersArePassedOnUnchanged.watch⟩, ⟨sessionOfTheNodeIsIdentified.watch⟩]
  scenario := courseOfPolicyDeed 1 tscNodeIsReported.respected ++ courseOfPolicyValue 2 tscReportHasItsContent.respected ++ courseOfPolicyValue 3 tscContainersArePassedOnUnchanged.respected ++
    courseOfPolicyDeed 4 sessionOfTheNodeIsIdentified.respected
  together := Or.inr (by decide +kernel)

def updateServicesAccessesSubject : Subject where
  title := "5G session policies: services of the update: accesses"
  members := [⟨accessesAreReported.watch⟩, ⟨accessReportHasItsContent.watch⟩]
  scenario := courseOfPolicyDeed 1 accessesAreReported.respected ++ courseOfPolicyValue 2 accessReportHasItsContent.respected
  together := Or.inr (by decide +kernel)

def updateServicesDownlinkDataNotificationSubject : Subject where
  title := "5G session policies: services of the update: downlink data notification"
  members := [⟨ddnSubscriptionsAreReported.watch⟩, ⟨ddnReportHasItsContent.watch⟩, ⟨ddnSubscriptionFindsItsRule.watch⟩, ⟨ddnRuleSaysWhatToDetect.watch⟩, ⟨ddnRuleHasTheReportedTraffic.watch⟩,
    ⟨cancelledSubscriptionChangesItsRule.watch⟩, ⟨cancelledDetectionIsTakenOut.watch⟩, ⟨cancelledEventIsNotDetected.watch⟩, ⟨smfDetectsTheEvents.watch⟩]
  scenario := courseOfPolicyDeed 1 ddnSubscriptionsAreReported.respected ++ courseOfPolicyValue 2 ddnReportHasItsContent.respected ++ courseOfPolicyDeed 3 ddnSubscriptionFindsItsRule.respected ++
    courseOfPolicyValue 4 ddnRuleSaysWhatToDetect.respected ++ courseOfPolicyValue 5 ddnRuleHasTheReportedTraffic.respected ++
    courseOfPolicyDeed 6 cancelledSubscriptionChangesItsRule.respected ++ courseOfPolicyValue 7 cancelledDetectionIsTakenOut.respected ++
    courseOfPolicyValue 8 cancelledEventIsNotDetected.respected ++ courseOfPolicyDeed 9 smfDetectsTheEvents.respected
  together := Or.inr (by decide +kernel)

def updateServicesOffsetOffloadingDevicesSubject : Subject where
  title := "5G session policies: services of the update: offset, offloading, devices"
  members := [⟨batOffsetIsReported.watch⟩, ⟨batOffsetHasItsContent.watch⟩, ⟨adjustedPeriodicityMayBeGiven.watch⟩, ⟨offloadingIsReviewed.watch⟩, ⟨newOffloadingMayBeGiven.watch⟩,
    ⟨devicePoliciesMayBeGiven.watch⟩, ⟨unknownDeviceIsRefused.watch⟩, ⟨missingDevicesLoseTheirRules.watch⟩, ⟨missingDevicesNeedNoUdr.watch⟩]
  scenario := courseOfPolicyDeed 1 batOffsetIsReported.respected ++ courseOfPolicyValue 2 batOffsetHasItsContent.respected ++ courseOfPolicyValue 3 adjustedPeriodicityMayBeGiven.respected ++
    courseOfPolicyDeed 4 offloadingIsReviewed.respected ++ courseOfPolicyDeed 5 newOffloadingMayBeGiven.respected ++ courseOfPolicyDeed 6 devicePoliciesMayBeGiven.respected ++
    courseOfPolicyMessage 7 unknownDeviceIsRefused.respected ++ courseOfPolicyDeed 8 missingDevicesLoseTheirRules.respected ++ courseOfPolicyDeed 9 missingDevicesNeedNoUdr.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
