import FiveG.SmPolicy.CreationTopics

/-! The subjects of `FiveG/SmPolicy/CreationTopics.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def creationTopicsChargingPart1Subject : Subject where
  title := "5G session policies: topics of the creation: charging, part 1"
  members := [⟨chargingInformationMayBeProvided.watch⟩, ⟨chargingInformationHasItsSources.watch⟩, ⟨chfAddressesAreComplete.watch⟩, ⟨secondaryChfMayCompleteTheSet.watch⟩,
    ⟨smfUsesTheChargingInformationOfThePcf.watch⟩, ⟨chfGroupMayServeTheDiscovery.watch⟩, ⟨chargingInformationOfTheSmfHasAnOrder.watch⟩, ⟨laterSourcesOfChargingWait.watch⟩,
    ⟨chargingWithoutRulesIsNoError.watch⟩]
  scenario := courseOfPolicyValue 1 chargingInformationMayBeProvided.respected ++ courseOfPolicyDeed 2 chargingInformationHasItsSources.respected ++
    courseOfPolicyValue 3 chfAddressesAreComplete.respected ++ courseOfPolicyValue 4 secondaryChfMayCompleteTheSet.respected ++
    courseOfPolicyDeed 5 smfUsesTheChargingInformationOfThePcf.respected ++ courseOfPolicyDeed 6 chfGroupMayServeTheDiscovery.respected ++
    courseOfPolicyDeed 7 chargingInformationOfTheSmfHasAnOrder.respected ++ courseOfPolicyDeed 8 laterSourcesOfChargingWait.respected ++
    courseOfPolicyDeed 9 chargingWithoutRulesIsNoError.respected
  together := Or.inr (by decide +kernel)

def creationTopicsChargingPart2Subject : Subject where
  title := "5G session policies: topics of the creation: charging, part 2"
  members := [⟨chargingIsNotModifiedLater.watch⟩, ⟨defaultChargingMethodServesTheOtherRules.watch⟩, ⟨smfMayHaveADefaultChargingMethod.watch⟩, ⟨configuredChargingMethodIsGiven.watch⟩,
    ⟨defaultChargingMethodMayBeProvided.watch⟩, ⟨providedChargingMethodIsTrue.watch⟩, ⟨smfTakesTheChargingMethodOfThePcf.watch⟩, ⟨offlineOnlyMayBeIndicated.watch⟩,
    ⟨offlineOnlyExcludesOnline.watch⟩]
  scenario := courseOfPolicyDeed 1 chargingIsNotModifiedLater.respected ++ courseOfPolicyDeed 2 defaultChargingMethodServesTheOtherRules.respected ++
    courseOfPolicyDeed 3 smfMayHaveADefaultChargingMethod.respected ++ courseOfPolicyValue 4 configuredChargingMethodIsGiven.respected ++
    courseOfPolicyValue 5 defaultChargingMethodMayBeProvided.respected ++ courseOfPolicyValue 6 providedChargingMethodIsTrue.respected ++
    courseOfPolicyDeed 7 smfTakesTheChargingMethodOfThePcf.respected ++ courseOfPolicyValue 8 offlineOnlyMayBeIndicated.respected ++ courseOfPolicyValue 9 offlineOnlyExcludesOnline.respected
  together := Or.inr (by decide +kernel)

def creationTopicsRevalidationSubject : Subject where
  title := "5G session policies: topics of the creation: revalidation"
  members := [⟨revalidationMayBeAskedFor.watch⟩, ⟨revalidationTimeComesWithItsTrigger.watch⟩, ⟨smfAsksBeforeTheRevalidationTime.watch⟩]
  scenario := courseOfPolicyValue 1 revalidationMayBeAskedFor.respected ++ courseOfPolicyValue 2 revalidationTimeComesWithItsTrigger.respected ++
    courseOfPolicyDeed 3 smfAsksBeforeTheRevalidationTime.respected
  together := Or.inr (by decide +kernel)

def creationTopicsAmbrAndDefaultQosSubject : Subject where
  title := "5G session policies: topics of the creation: AMBR and default QoS"
  members := [⟨subscribedQosIsGiven.watch⟩, ⟨limitsOfTheVplmnAreGiven.watch⟩, ⟨pcfAuthorizesAmbrAndQos.watch⟩, ⟨smfEnforcesAmbrAndQos.watch⟩]
  scenario := courseOfPolicyValue 1 subscribedQosIsGiven.respected ++ courseOfPolicyValue 2 limitsOfTheVplmnAreGiven.respected ++ courseOfPolicyDeed 3 pcfAuthorizesAmbrAndQos.respected ++
    courseOfPolicyDeed 4 smfEnforcesAmbrAndQos.respected
  together := Or.inr (by decide +kernel)

def creationTopicsOptionalPoliciesSubject : Subject where
  title := "5G session policies: topics of the creation: optional policies"
  members := [⟨pcfMayAddPolicies.watch⟩, ⟨policiesWaitForTheirFeature.watch⟩, ⟨detectionRuleReachesTheUpf.watch⟩]
  scenario := courseOfPolicyDeed 1 pcfMayAddPolicies.respected ++ courseOfPolicyDeed 2 policiesWaitForTheirFeature.respected ++ courseOfPolicyDeed 3 detectionRuleReachesTheUpf.respected
  together := Or.inr (by decide +kernel)

def creationTopics3gppPsDataOffSubject : Subject where
  title := "5G session policies: topics of the creation: 3GPP PS Data Off"
  members := [⟨activeDataOffIsReported.watch⟩, ⟨dataOffBlocksOtherServices.watch⟩, ⟨dataOffLeavesAChoice.watch⟩]
  scenario := courseOfPolicyValue 1 activeDataOffIsReported.respected ++ courseOfPolicyDeed 2 dataOffBlocksOtherServices.respected ++ courseOfPolicyDeed 3 dataOffLeavesAChoice.respected
  together := Or.inr (by decide +kernel)

def creationTopicsEmergencySessionsSubject : Subject where
  title := "5G session policies: topics of the creation: emergency sessions"
  members := [⟨emergencySessionNamesItsDnn.watch⟩, ⟨emergencyWithoutSupiGivesThePei.watch⟩, ⟨emergencySessionMayGiveMore.watch⟩, ⟨pcfDetectsEmergencySessions.watch⟩,
    ⟨emergencyNeedsNoSubscription.watch⟩, ⟨emergencyQosMayBeProvisioned.watch⟩, ⟨failedRulesAreHandledAsErrors.watch⟩]
  scenario := courseOfPolicyValue 1 emergencySessionNamesItsDnn.respected ++ courseOfPolicyValue 2 emergencyWithoutSupiGivesThePei.respected ++
    courseOfPolicyValue 3 emergencySessionMayGiveMore.respected ++ courseOfPolicyDeed 4 pcfDetectsEmergencySessions.respected ++
    courseOfPolicyDeed 5 emergencyNeedsNoSubscription.respected ++ courseOfPolicyDeed 6 emergencyQosMayBeProvisioned.respected ++ courseOfPolicyDeed 7 failedRulesAreHandledAsErrors.respected
  together := Or.inr (by decide +kernel)

def creationTopicsChargingIdentifierSubject : Subject where
  title := "5G session policies: topics of the creation: charging identifier"
  members := [⟨chargingIdentifierMayBeGiven.watch⟩, ⟨chargingIdentifierHasItsAttribute.watch⟩, ⟨longChargingIdentifierNeedsSupport.watch⟩]
  scenario := courseOfPolicyValue 1 chargingIdentifierMayBeGiven.respected ++ courseOfPolicyValue 2 chargingIdentifierHasItsAttribute.respected ++
    courseOfPolicyValue 3 longChargingIdentifierNeedsSupport.respected
  together := Or.inr (by decide +kernel)

def creationTopicsIpIndexImsSignallingCleanupSubject : Subject where
  title := "5G session policies: topics of the creation: IP index, IMS signalling, cleanup"
  members := [⟨ipIndexMayBeProvided.watch⟩, ⟨ipIndexStaysInItsCase.watch⟩, ⟨smfMayUseTheIpIndex.watch⟩, ⟨usageOfTheQosFlowIsAnswered.watch⟩, ⟨imsSignallingHasItsQosFlow.watch⟩,
    ⟨otherFlowsKeepOffTheImsQos.watch⟩, ⟨smfMayIdentifyItself.watch⟩, ⟨pcfMayCleanUp.watch⟩]
  scenario := courseOfPolicyValue 1 ipIndexMayBeProvided.respected ++ courseOfPolicyValue 2 ipIndexStaysInItsCase.respected ++ courseOfPolicyDeed 3 smfMayUseTheIpIndex.respected ++
    courseOfPolicyValue 4 usageOfTheQosFlowIsAnswered.respected ++ courseOfPolicyDeed 5 imsSignallingHasItsQosFlow.respected ++ courseOfPolicyDeed 6 otherFlowsKeepOffTheImsQos.respected ++
    courseOfPolicyValue 7 smfMayIdentifyItself.respected ++ courseOfPolicyDeed 8 pcfMayCleanUp.respected
  together := Or.inr (by decide +kernel)

def creationTopicsAtsssSubject : Subject where
  title := "5G session policies: topics of the creation: ATSSS"
  members := [⟨atsssCapabilityComesWithTheIndication.watch⟩, ⟨atsssCapabilityIsThatOfTheSession.watch⟩, ⟨maPduIndicationFollowsTheUe.watch⟩]
  scenario := courseOfPolicyValue 1 atsssCapabilityComesWithTheIndication.respected ++ courseOfPolicyValue 2 atsssCapabilityIsThatOfTheSession.respected ++
    courseOfPolicyValue 3 maPduIndicationFollowsTheUe.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
