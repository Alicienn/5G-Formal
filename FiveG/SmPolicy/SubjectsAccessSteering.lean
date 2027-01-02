import FiveG.SmPolicy.AccessSteering

/-! The subjects of `FiveG/SmPolicy/AccessSteering.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def accessSteeringSubject1 : Subject where
  title := "5G session policies: steering between accesses: what the PCF provides, part 1"
  members := [⟨accessesMayBeControlled.watch⟩, ⟨controlOfAccessesNeedsItsFeature.watch⟩, ⟨nonThreeGppTrafficMayBeApart.watch⟩, ⟨nonThreeGppReferencesAreSingle.watch⟩, ⟨steeringHasItsParts.watch⟩,
    ⟨transportModeStaysWithMpquic.watch⟩, ⟨steeringFitsTheCapability.watch⟩]
  scenario := courseOfPolicyDeed 1 accessesMayBeControlled.respected ++ courseOfPolicyDeed 2 controlOfAccessesNeedsItsFeature.respected ++
    courseOfPolicyValue 3 nonThreeGppTrafficMayBeApart.respected ++ courseOfPolicyValue 4 nonThreeGppReferencesAreSingle.respected ++ courseOfPolicyValue 5 steeringHasItsParts.respected ++
    courseOfPolicyValue 6 transportModeStaysWithMpquic.respected ++ courseOfPolicyValue 7 steeringFitsTheCapability.respected
  together := Or.inr (by decide +kernel)

def accessSteeringSubject2 : Subject where
  title := "5G session policies: steering between accesses: what the PCF provides, part 2"
  members := [⟨newerFunctionsNeedTheirFeature.watch⟩]
  scenario := courseOfPolicyValue 1 newerFunctionsNeedTheirFeature.respected
  together := Or.inr (by decide +kernel)

def accessSteeringSubject3 : Subject where
  title := "5G session policies: steering between accesses: steering modes"
  members := [⟨modesHaveTheirAttributes.watch⟩, ⟨loadIsAPercentage.watch⟩, ⟨redundancyMayNameItsPrimary.watch⟩, ⟨modesMayHaveMore.watch⟩, ⟨modesHaveNoMoreThanTheyMay.watch⟩,
    ⟨guaranteedFlowsHaveNoThresholdRedundancy.watch⟩]
  scenario := courseOfPolicyValue 1 modesHaveTheirAttributes.respected ++ courseOfPolicyValue 2 loadIsAPercentage.respected ++ courseOfPolicyValue 3 redundancyMayNameItsPrimary.respected ++
    courseOfPolicyValue 4 modesMayHaveMore.respected ++ courseOfPolicyValue 5 modesHaveNoMoreThanTheyMay.respected ++ courseOfPolicyValue 6 guaranteedFlowsHaveNoThresholdRedundancy.respected
  together := Or.inr (by decide +kernel)

def accessSteeringSubject4 : Subject where
  title := "5G session policies: steering between accesses: traffic without MPTCP and MPQUIC"
  members := [⟨otherTrafficHasARule.watch⟩, ⟨otherTrafficUsesLowLayer.watch⟩, ⟨otherTrafficMayUseLowLayer.watch⟩]
  scenario := courseOfPolicyDeed 1 otherTrafficHasARule.respected ++ courseOfPolicyValue 2 otherTrafficUsesLowLayer.respected ++ courseOfPolicyValue 3 otherTrafficMayUseLowLayer.respected
  together := Or.inr (by decide +kernel)

def accessSteeringSubject5 : Subject where
  title := "5G session policies: steering between accesses: what the SMF does"
  members := [⟨controlOfAccessesIsEnforced.watch⟩, ⟨profilesGoToTheirAccess.watch⟩, ⟨guaranteedFlowsAreNotSplit.watch⟩, ⟨guaranteedFlowsMove.watch⟩, ⟨guaranteedFlowsMayBeMovedByModification.watch⟩,
    ⟨halfRedundancyMayBeKept.watch⟩, ⟨halfRedundancyIsReported.watch⟩]
  scenario := courseOfPolicyDeed 1 controlOfAccessesIsEnforced.respected ++ courseOfPolicyDeed 2 profilesGoToTheirAccess.respected ++ courseOfPolicyDeed 3 guaranteedFlowsAreNotSplit.respected ++
    courseOfPolicyDeed 4 guaranteedFlowsMove.respected ++ courseOfPolicyDeed 5 guaranteedFlowsMayBeMovedByModification.respected ++ courseOfPolicyDeed 6 halfRedundancyMayBeKept.respected ++
    courseOfPolicyValue 7 halfRedundancyIsReported.respected
  together := Or.inr (by decide +kernel)

def accessSteeringSubject6 : Subject where
  title := "5G session policies: steering between accesses: what the UE and the UPF do with the traffic"
  members := [⟨modesSteerTheTraffic.watch⟩, ⟨modesLeaveTheOtherAccessAlone.watch⟩, ⟨modesLeaveSomeChoice.watch⟩, ⟨loadedAccessIsRelieved.watch⟩]
  scenario := courseOfPolicyDeed 1 modesSteerTheTraffic.respected ++ courseOfPolicyDeed 2 modesLeaveTheOtherAccessAlone.respected ++ courseOfPolicyDeed 3 modesLeaveSomeChoice.respected ++
    courseOfPolicyDeed 4 loadedAccessIsRelieved.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
