import FiveG.SmPolicy.PriorityServices

/-! The subjects of `FiveG/SmPolicy/PriorityServices.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def priorityServicesSubject1 : Subject where
  title := "5G session policies: priority services and further uses of PCC rules: multimedia priority and mission critical services, part 1"
  members := [⟨prioritizedRulesHaveTheirQos.watch⟩, ⟨prioritizedRulesMayUseAny5qi.watch⟩, ⟨prioritySubscriptionIsFollowed.watch⟩, ⟨imsPriorityIsForItsDnn.watch⟩,
    ⟨defaultFlowIsNoWorseThanPriorityRules.watch⟩, ⟨priorityConnectivityIsInvoked.watch⟩, ⟨priorityConnectivityIsRevoked.watch⟩]
  scenario := courseOfPolicyDeed 1 prioritizedRulesHaveTheirQos.respected ++ courseOfPolicyDeed 2 prioritizedRulesMayUseAny5qi.respected ++
    courseOfPolicyDeed 3 prioritySubscriptionIsFollowed.respected ++ courseOfPolicyDeed 4 imsPriorityIsForItsDnn.respected ++ courseOfPolicyDeed 5 defaultFlowIsNoWorseThanPriorityRules.respected ++
    courseOfPolicyDeed 6 priorityConnectivityIsInvoked.respected ++ courseOfPolicyDeed 7 priorityConnectivityIsRevoked.respected
  together := Or.inr (by decide +kernel)

def priorityServicesSubject2 : Subject where
  title := "5G session policies: priority services and further uses of PCC rules: multimedia priority and mission critical services, part 2"
  members := [⟨imsPriorityIsFollowed.watch⟩, ⟨transportPriorityIsFollowed.watch⟩, ⟨transportPriorityFailureIsReported.watch⟩]
  scenario := courseOfPolicyDeed 1 imsPriorityIsFollowed.respected ++ courseOfPolicyDeed 2 transportPriorityIsFollowed.respected ++ courseOfPolicyDeed 3 transportPriorityFailureIsReported.respected
  together := Or.inr (by decide +kernel)

def priorityServicesSubject3 : Subject where
  title := "5G session policies: priority services and further uses of PCC rules: sponsored data"
  members := [⟨dataMayBeSponsored.watch⟩, ⟨sponsoringNeedsTheAf.watch⟩, ⟨sponsoredDataNamesItsSponsor.watch⟩, ⟨sponsoredUsageIsMonitored.watch⟩, ⟨endedSponsoringMayChangeTheCharging.watch⟩,
    ⟨endedSponsoringNamesNoSponsor.watch⟩]
  scenario := courseOfPolicyDeed 1 dataMayBeSponsored.respected ++ courseOfPolicyDeed 2 sponsoringNeedsTheAf.respected ++ courseOfPolicyValue 3 sponsoredDataNamesItsSponsor.respected ++
    courseOfPolicyDeed 4 sponsoredUsageIsMonitored.respected ++ courseOfPolicyValue 5 endedSponsoringMayChangeTheCharging.respected ++ courseOfPolicyValue 6 endedSponsoringNamesNoSponsor.respected
  together := Or.inr (by decide +kernel)

def priorityServicesSubject4 : Subject where
  title := "5G session policies: priority services and further uses of PCC rules: versions of PCC rules"
  members := [⟨rulesHaveTheirVersion.watch⟩, ⟨modifiedVersionIsWholeAndNew.watch⟩, ⟨rulesComeWithTheirModifiedData.watch⟩, ⟨reportedVersionsStandAlone.watch⟩, ⟨severalVersionsMayBeReported.watch⟩,
    ⟨severalVersionsHaveOneFinalStatus.watch⟩]
  scenario := courseOfPolicyValue 1 rulesHaveTheirVersion.respected ++ courseOfPolicyValue 2 modifiedVersionIsWholeAndNew.respected ++ courseOfPolicyValue 3 rulesComeWithTheirModifiedData.respected ++
    courseOfPolicyValue 4 reportedVersionsStandAlone.respected ++ courseOfPolicyValue 5 severalVersionsMayBeReported.respected ++ courseOfPolicyValue 6 severalVersionsHaveOneFinalStatus.respected
  together := Or.inr (by decide +kernel)

def priorityServicesSubject5 : Subject where
  title := "5G session policies: priority services and further uses of PCC rules: background data transfer"
  members := [⟨transferPolicyIsFetched.watch⟩, ⟨transferPolicyMayEndTheSession.watch⟩, ⟨transferRefusalsNameTheirCause.watch⟩, ⟨transferEndNamesItsCause.watch⟩, ⟨refusedTransferStopsTheSession.watch⟩]
  scenario := courseOfPolicyDeed 1 transferPolicyIsFetched.respected ++ courseOfPolicyDeed 2 transferPolicyMayEndTheSession.respected ++
    courseOfPolicyMessage 3 transferRefusalsNameTheirCause.respected ++ courseOfPolicyValue 4 transferEndNamesItsCause.respected ++ courseOfPolicyDeed 5 refusedTransferStopsTheSession.respected
  together := Or.inr (by decide +kernel)

def priorityServicesSubject6 : Subject where
  title := "5G session policies: priority services and further uses of PCC rules: the number of packet filters"
  members := [⟨packetFiltersAreNotTooMany.watch⟩, ⟨filterShortageMayUsePrecedence.watch⟩]
  scenario := courseOfPolicyValue 1 packetFiltersAreNotTooMany.respected ++ courseOfPolicyDeed 2 filterShortageMayUsePrecedence.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
