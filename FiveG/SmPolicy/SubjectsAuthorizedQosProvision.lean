import FiveG.SmPolicy.AuthorizedQosProvision

/-! The subjects of `FiveG/SmPolicy/AuthorizedQosProvision.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def authorizedQosProvisionSubject1 : Subject where
  title := "5G session policies: authorized QoS and data rates: the authorized QoS in general"
  members := [⟨authorizedQosIsProvisioned.watch⟩, ⟨qosMayBeSharedOrRefused.watch⟩, ⟨qosIsEnforcedEverywhere.watch⟩]
  scenario := courseOfPolicyDeed 1 authorizedQosIsProvisioned.respected ++ courseOfPolicyDeed 2 qosMayBeSharedOrRefused.respected ++ courseOfPolicyDeed 3 qosIsEnforcedEverywhere.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject2 : Subject where
  title := "5G session policies: authorized QoS and data rates: the QoS data of a service data flow, part 1"
  members := [⟨qosOfAFlowHasItsParts.watch⟩, ⟨flowsReferToTheirQos.watch⟩, ⟨qosOfAFlowMayHaveMore.watch⟩, ⟨otherThanStandardIsSaid.watch⟩, ⟨voiceHasItsPacketLoss.watch⟩, ⟨dataRatesShapeTheQos.watch⟩,
    ⟨pduSetQosIsUsable.watch⟩]
  scenario := courseOfPolicyValue 1 qosOfAFlowHasItsParts.respected ++ courseOfPolicyValue 2 flowsReferToTheirQos.respected ++ courseOfPolicyValue 3 qosOfAFlowMayHaveMore.respected ++
    courseOfPolicyValue 4 otherThanStandardIsSaid.respected ++ courseOfPolicyValue 5 voiceHasItsPacketLoss.respected ++ courseOfPolicyDeed 6 dataRatesShapeTheQos.respected ++
    courseOfPolicyValue 7 pduSetQosIsUsable.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject3 : Subject where
  title := "5G session policies: authorized QoS and data rates: the QoS data of a service data flow, part 2"
  members := [⟨alternativesFollowThePduSetQos.watch⟩, ⟨alternativesMayHaveMore.watch⟩]
  scenario := courseOfPolicyValue 1 alternativesFollowThePduSetQos.respected ++ courseOfPolicyValue 2 alternativesMayHaveMore.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject4 : Subject where
  title := "5G session policies: authorized QoS and data rates: how the SMF enforces the QoS of a flow"
  members := [⟨qosOfAFlowIsEnforced.watch⟩, ⟨commonChangesMoveTheFlow.watch⟩, ⟨flowRatesAreTheSums.watch⟩, ⟨lowestPacketLossCounts.watch⟩, ⟨pinDelayMayCount.watch⟩]
  scenario := courseOfPolicyDeed 1 qosOfAFlowIsEnforced.respected ++ courseOfPolicyDeed 2 commonChangesMoveTheFlow.respected ++ courseOfPolicyDeed 3 flowRatesAreTheSums.respected ++
    courseOfPolicyDeed 4 lowestPacketLossCounts.respected ++ courseOfPolicyDeed 5 pinDelayMayCount.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject5 : Subject where
  title := "5G session policies: authorized QoS and data rates: signalled QoS characteristics"
  members := [⟨ownCharacteristicsMayBeSignalled.watch⟩, ⟨ownCharacteristicsAreComplete.watch⟩, ⟨ownCharacteristicsStay.watch⟩, ⟨ownCharacteristicsReachTheAccess.watch⟩]
  scenario := courseOfPolicyDeed 1 ownCharacteristicsMayBeSignalled.respected ++ courseOfPolicyValue 2 ownCharacteristicsAreComplete.respected ++
    courseOfPolicyValue 3 ownCharacteristicsStay.respected ++ courseOfPolicyDeed 4 ownCharacteristicsReachTheAccess.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject6 : Subject where
  title := "5G session policies: authorized QoS and data rates: which data rates are controlled"
  members := [⟨sliceRatesAreControlled.watch⟩, ⟨groupRatesDoWithoutTheNwdaf.watch⟩, ⟨rateLimitsMayBeKept.watch⟩]
  scenario := courseOfPolicyDeed 1 sliceRatesAreControlled.respected ++ courseOfPolicyDeed 2 groupRatesDoWithoutTheNwdaf.respected ++ courseOfPolicyDeed 3 rateLimitsMayBeKept.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject7 : Subject where
  title := "5G session policies: authorized QoS and data rates: how a data rate is calculated"
  members := [⟨utilizedRateIsTheSumOfChanges.watch⟩, ⟨remainingRateFollowsTheChanges.watch⟩, ⟨ratesAreCheckedAndUpdated.watch⟩, ⟨ratesMayBringStricterPolicies.watch⟩,
    ⟨rateRefusalsNameTheirLimit.watch⟩]
  scenario := courseOfPolicyDeed 1 utilizedRateIsTheSumOfChanges.respected ++ courseOfPolicyDeed 2 remainingRateFollowsTheChanges.respected ++
    courseOfPolicyDeed 3 ratesAreCheckedAndUpdated.respected ++ courseOfPolicyDeed 4 ratesMayBringStricterPolicies.respected ++ courseOfPolicyMessage 5 rateRefusalsNameTheirLimit.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject8 : Subject where
  title := "5G session policies: authorized QoS and data rates: the data rate of a UE in a slice"
  members := [⟨rateOfAUeIsFollowed.watch⟩, ⟨samePcfServesTheSlice.watch⟩, ⟨rateOfAUeMayRestrictIt.watch⟩]
  scenario := courseOfPolicyDeed 1 rateOfAUeIsFollowed.respected ++ courseOfPolicyDeed 2 samePcfServesTheSlice.respected ++ courseOfPolicyDeed 3 rateOfAUeMayRestrictIt.respected
  together := Or.inr (by decide +kernel)

def authorizedQosProvisionSubject9 : Subject where
  title := "5G session policies: authorized QoS and data rates: the NWDAF and the groups"
  members := [⟨nwdafHelpsWithTheSlice.watch⟩, ⟨nwdafMayRestrictTheSlice.watch⟩, ⟨sliceRemainderIsInTheUdr.watch⟩, ⟨groupRatesHaveTheirSource.watch⟩, ⟨groupRatesMayComeInTwoWays.watch⟩]
  scenario := courseOfPolicyDeed 1 nwdafHelpsWithTheSlice.respected ++ courseOfPolicyDeed 2 nwdafMayRestrictTheSlice.respected ++ courseOfPolicyDeed 3 sliceRemainderIsInTheUdr.respected ++
    courseOfPolicyDeed 4 groupRatesHaveTheirSource.respected ++ courseOfPolicyDeed 5 groupRatesMayComeInTwoWays.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
