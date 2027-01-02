import FiveG.SmPolicy.NotificationQos

/-! The subjects of `FiveG/SmPolicy/NotificationQos.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def notificationQosRequiredQosSubject : Subject where
  title := "5G session policies: QoS of the notification: required QoS"
  members := [⟨requiredQosIsDerived.watch⟩, ⟨alternativeQosIsDerived.watch⟩, ⟨alternativeQosHasItsPlaces.watch⟩, ⟨alternativeQosIsInOrder.watch⟩, ⟨ueStaysUninformedWhenDecided.watch⟩,
    ⟨pduSetQosMayBeGiven.watch⟩, ⟨smfDerivesTheQosProfiles.watch⟩]
  scenario := courseOfPolicyDeed 1 requiredQosIsDerived.respected ++ courseOfPolicyDeed 2 alternativeQosIsDerived.respected ++ courseOfPolicyValue 3 alternativeQosHasItsPlaces.respected ++
    courseOfPolicyValue 4 alternativeQosIsInOrder.respected ++ courseOfPolicyValue 5 ueStaysUninformedWhenDecided.respected ++ courseOfPolicyValue 6 pduSetQosMayBeGiven.respected ++
    courseOfPolicyDeed 7 smfDerivesTheQosProfiles.respected
  together := Or.inr (by decide +kernel)

def notificationQosTscManagementInformationSubject : Subject where
  title := "5G session policies: QoS of the notification: TSC management information"
  members := [⟨managementInformationIsForwarded.watch⟩, ⟨managementInformationHasItsAttribute.watch⟩, ⟨directTscNotificationHasItsTarget.watch⟩, ⟨smfForwardsTheManagementInformation.watch⟩]
  scenario := courseOfPolicyDeed 1 managementInformationIsForwarded.respected ++ courseOfPolicyValue 2 managementInformationHasItsAttribute.respected ++
    courseOfPolicyValue 3 directTscNotificationHasItsTarget.respected ++ courseOfPolicyDeed 4 smfForwardsTheManagementInformation.respected
  together := Or.inr (by decide +kernel)

def notificationQosTscRulesOfThePcfSubject : Subject where
  title := "5G session policies: QoS of the notification: TSC rules of the PCF"
  members := [⟨tscRuleHasItsInformation.watch⟩, ⟨tscaiInputIsPassedOn.watch⟩, ⟨tscQosIsDerived.watch⟩, ⟨otherNetworksMayGiveTheGbr.watch⟩, ⟨batOffsetIsAskedFor.watch⟩]
  scenario := courseOfPolicyValue 1 tscRuleHasItsInformation.respected ++ courseOfPolicyValue 2 tscaiInputIsPassedOn.respected ++ courseOfPolicyDeed 3 tscQosIsDerived.respected ++
    courseOfPolicyDeed 4 otherNetworksMayGiveTheGbr.respected ++ courseOfPolicyValue 5 batOffsetIsAskedFor.respected
  together := Or.inr (by decide +kernel)

def notificationQosTscaiOfTheSmfSubject : Subject where
  title := "5G session policies: QoS of the notification: TSCAI of the SMF"
  members := [⟨tscaiIsConvertedToThe5gClock.watch⟩, ⟨uncorrectedTscaiStaysAsItIs.watch⟩, ⟨batAdaptationReachesTheNetwork.watch⟩, ⟨clockDriftMayBeWatched.watch⟩, ⟨clockDriftUsesN4.watch⟩,
    ⟨tscaiOfAnotherClockStays.watch⟩]
  scenario := courseOfPolicyDeed 1 tscaiIsConvertedToThe5gClock.respected ++ courseOfPolicyDeed 2 uncorrectedTscaiStaysAsItIs.respected ++
    courseOfPolicyDeed 3 batAdaptationReachesTheNetwork.respected ++ courseOfPolicyDeed 4 clockDriftMayBeWatched.respected ++ courseOfPolicyDeed 5 clockDriftUsesN4.respected ++
    courseOfPolicyDeed 6 tscaiOfAnotherClockStays.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
