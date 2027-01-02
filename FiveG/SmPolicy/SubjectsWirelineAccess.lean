import FiveG.SmPolicy.WirelineAccess

/-! The subjects of `FiveG/SmPolicy/WirelineAccess.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def wirelineAccessSubject1 : Subject where
  title := "5G session policies: residential gateways and wireline access: triggers over wireline access"
  members := [⟨wirelineHasFewerTriggers.watch⟩, ⟨dataOffMayComeOverWireline.watch⟩]
  scenario := courseOfPolicyValue 1 wirelineHasFewerTriggers.respected ++ courseOfPolicyValue 2 dataOffMayComeOverWireline.respected
  together := Or.inr (by decide +kernel)

def wirelineAccessSubject2 : Subject where
  title := "5G session policies: residential gateways and wireline access: what does not apply over wireline access"
  members := [⟨wirelineHasNoLossRateNorNotification.watch⟩, ⟨wirelineHasNoPriorityServices.watch⟩, ⟨wirelineRequestsLeaveThisOut.watch⟩, ⟨gatewaysAreNotOnboarded.watch⟩,
    ⟨gatewaysSteerOnlyInHybridAccess.watch⟩]
  scenario := courseOfPolicyValue 1 wirelineHasNoLossRateNorNotification.respected ++ courseOfPolicyDeed 2 wirelineHasNoPriorityServices.respected ++
    courseOfPolicyValue 3 wirelineRequestsLeaveThisOut.respected ++ courseOfPolicyValue 4 gatewaysAreNotOnboarded.respected ++ courseOfPolicyDeed 5 gatewaysSteerOnlyInHybridAccess.respected
  together := Or.inr (by decide +kernel)

def wirelineAccessSubject3 : Subject where
  title := "5G session policies: residential gateways and wireline access: addresses and identities of a gateway, part 1"
  members := [⟨gatewayPrefixesAreGiven.watch⟩, ⟨gatewayMayHaveAnotherPrefix.watch⟩, ⟨manyPrefixesAreGivenTogether.watch⟩, ⟨manyPrefixesAreAllGiven.watch⟩, ⟨gatewaysMayHaveManyAddresses.watch⟩,
    ⟨gatewayLocationHasItsPlace.watch⟩, ⟨gatewayLocationMayHaveMore.watch⟩]
  scenario := courseOfPolicyValue 1 gatewayPrefixesAreGiven.respected ++ courseOfPolicyValue 2 gatewayMayHaveAnotherPrefix.respected ++ courseOfPolicyValue 3 manyPrefixesAreGivenTogether.respected ++
    courseOfPolicyValue 4 manyPrefixesAreAllGiven.respected ++ courseOfPolicyDeed 5 gatewaysMayHaveManyAddresses.respected ++ courseOfPolicyValue 6 gatewayLocationHasItsPlace.respected ++
    courseOfPolicyValue 7 gatewayLocationMayHaveMore.respected
  together := Or.inr (by decide +kernel)

def wirelineAccessSubject4 : Subject where
  title := "5G session policies: residential gateways and wireline access: addresses and identities of a gateway, part 2"
  members := [⟨gatewayPeiFitsItsAccesses.watch⟩, ⟨wirelineTechnologyMayBeGiven.watch⟩]
  scenario := courseOfPolicyValue 1 gatewayPeiFitsItsAccesses.respected ++ courseOfPolicyValue 2 wirelineTechnologyMayBeGiven.respected
  together := Or.inr (by decide +kernel)

def wirelineAccessSubject5 : Subject where
  title := "5G session policies: residential gateways and wireline access: IPTV"
  members := [⟨multicastControlBecomesPccRules.watch⟩, ⟨multicastRulesHaveTheirParts.watch⟩, ⟨multicastAddressesAreInTheRule.watch⟩, ⟨multicastIsNotGatedByTheFlowStatus.watch⟩,
    ⟨multicastGateIsInTheControlData.watch⟩, ⟨multicastJoinsAreReported.watch⟩, ⟨multicastJoinsHaveTheirAddresses.watch⟩]
  scenario := courseOfPolicyDeed 1 multicastControlBecomesPccRules.respected ++ courseOfPolicyValue 2 multicastRulesHaveTheirParts.respected ++
    courseOfPolicyValue 3 multicastAddressesAreInTheRule.respected ++ courseOfPolicyValue 4 multicastIsNotGatedByTheFlowStatus.respected ++
    courseOfPolicyValue 5 multicastGateIsInTheControlData.respected ++ courseOfPolicyDeed 6 multicastJoinsAreReported.respected ++ courseOfPolicyValue 7 multicastJoinsHaveTheirAddresses.respected
  together := Or.inr (by decide +kernel)

def wirelineAccessSubject6 : Subject where
  title := "5G session policies: residential gateways and wireline access: hybrid access and trusted access points, part 1"
  members := [⟨mainPartHoldsForGateways.watch⟩, ⟨singleSessionFollowsItsOtherAccess.watch⟩, ⟨singleSessionUsesOneAccess.watch⟩, ⟨singleSessionMayMove.watch⟩, ⟨gatewaySessionsAreSteered.watch⟩,
    ⟨gatewayGetsItsSteeringRules.watch⟩, ⟨gatewaySessionMayMoveTo5gc.watch⟩]
  scenario := courseOfPolicyDeed 1 mainPartHoldsForGateways.respected ++ courseOfPolicyDeed 2 singleSessionFollowsItsOtherAccess.respected ++
    courseOfPolicyDeed 3 singleSessionUsesOneAccess.respected ++ courseOfPolicyDeed 4 singleSessionMayMove.respected ++ courseOfPolicyDeed 5 gatewaySessionsAreSteered.respected ++
    courseOfPolicyDeed 6 gatewayGetsItsSteeringRules.respected ++ courseOfPolicyDeed 7 gatewaySessionMayMoveTo5gc.respected
  together := Or.inr (by decide +kernel)

def wirelineAccessSubject7 : Subject where
  title := "5G session policies: residential gateways and wireline access: hybrid access and trusted access points, part 2"
  members := [⟨gatewayHasNoEthernetWithEpc.watch⟩, ⟨policiesMayDependOnTheAccessPoint.watch⟩, ⟨bothListsAreWeighed.watch⟩]
  scenario := courseOfPolicyDeed 1 gatewayHasNoEthernetWithEpc.respected ++ courseOfPolicyDeed 2 policiesMayDependOnTheAccessPoint.respected ++ courseOfPolicyDeed 3 bothListsAreWeighed.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
