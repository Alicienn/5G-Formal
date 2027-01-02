import FiveG.SmPolicy.MediaHandling

/-! The subjects of `FiveG/SmPolicy/MediaHandling.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def mediaHandlingSubject1 : Subject where
  title := "5G session policies: multi-modal and interactive media: multi-modal services and PDU Sets"
  members := [⟨mediaRulesAreProvisionedAsUsual.watch⟩, ⟨multiModalFlowsHaveQosAndMonitoring.watch⟩, ⟨multiModalIdentityMayHelp.watch⟩, ⟨multiModalIdentityMayBeInTheRule.watch⟩,
    ⟨pduSetQosMayComeWithRules.watch⟩, ⟨mediaProtocolMayBeDescribed.watch⟩, ⟨pduSetsReachTheirHandlers.watch⟩]
  scenario := courseOfPolicyDeed 1 mediaRulesAreProvisionedAsUsual.respected ++ courseOfPolicyDeed 2 multiModalFlowsHaveQosAndMonitoring.respected ++
    courseOfPolicyDeed 3 multiModalIdentityMayHelp.respected ++ courseOfPolicyValue 4 multiModalIdentityMayBeInTheRule.respected ++ courseOfPolicyDeed 5 pduSetQosMayComeWithRules.respected ++
    courseOfPolicyValue 6 mediaProtocolMayBeDescribed.respected ++ courseOfPolicyDeed 7 pduSetsReachTheirHandlers.respected
  together := Or.inr (by decide +kernel)

def mediaHandlingSubject2 : Subject where
  title := "5G session policies: multi-modal and interactive media: help for the scheduling of the access network"
  members := [⟨mediaPoliciesMayBeMade.watch⟩, ⟨trafficHelpsHaveTheirPlace.watch⟩, ⟨helpedRulesDescribeTheirProtocol.watch⟩, ⟨helpsMayBeDecided.watch⟩, ⟨upfHelpsWithTheBursts.watch⟩]
  scenario := courseOfPolicyDeed 1 mediaPoliciesMayBeMade.respected ++ courseOfPolicyValue 2 trafficHelpsHaveTheirPlace.respected ++ courseOfPolicyValue 3 helpedRulesDescribeTheirProtocol.respected ++
    courseOfPolicyDeed 4 helpsMayBeDecided.respected ++ courseOfPolicyDeed 5 upfHelpsWithTheBursts.respected
  together := Or.inr (by decide +kernel)

def mediaHandlingSubject3 : Subject where
  title := "5G session policies: multi-modal and interactive media: multiplexed media, expedited transfer and uplink rates, part 1"
  members := [⟨multiplexedMediaMayBeIdentified.watch⟩, ⟨multiplexedMediaHaveTheirPlace.watch⟩, ⟨expeditedTransferMayBeEnabled.watch⟩, ⟨expeditedTransferHasItsParts.watch⟩,
    ⟨endedExpeditedTransferIsSettled.watch⟩, ⟨endedExpeditedTransferIsSaid.watch⟩, ⟨uplinkRatesMayBeRecommended.watch⟩]
  scenario := courseOfPolicyDeed 1 multiplexedMediaMayBeIdentified.respected ++ courseOfPolicyValue 2 multiplexedMediaHaveTheirPlace.respected ++
    courseOfPolicyDeed 3 expeditedTransferMayBeEnabled.respected ++ courseOfPolicyValue 4 expeditedTransferHasItsParts.respected ++ courseOfPolicyDeed 5 endedExpeditedTransferIsSettled.respected ++
    courseOfPolicyValue 6 endedExpeditedTransferIsSaid.respected ++ courseOfPolicyDeed 7 uplinkRatesMayBeRecommended.respected
  together := Or.inr (by decide +kernel)

def mediaHandlingSubject4 : Subject where
  title := "5G session policies: multi-modal and interactive media: multiplexed media, expedited transfer and uplink rates, part 2"
  members := [⟨recommendedRatesAreMarked.watch⟩]
  scenario := courseOfPolicyValue 1 recommendedRatesAreMarked.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
