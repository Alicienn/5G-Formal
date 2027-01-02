import FiveG.SmPolicy.DecisionProvision

/-! The subjects of `FiveG/SmPolicy/DecisionProvision.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def decisionProvisionSubject1 : Subject where
  title := "5G session policies: the content of decisions: the parts of a decision"
  members := [⟨decisionsHaveTheirStructure.watch⟩, ⟨decisionMayHaveTheseParts.watch⟩, ⟨firstDecisionIsWhole.watch⟩]
  scenario := courseOfPolicyMessage 1 decisionsHaveTheirStructure.respected ++ courseOfPolicyValue 2 decisionMayHaveTheseParts.respected ++ courseOfPolicyValue 3 firstDecisionIsWhole.respected
  together := Or.inr (by decide +kernel)

def decisionProvisionSubject2 : Subject where
  title := "5G session policies: the content of decisions: how a later decision describes changes"
  members := [⟨newDecisionsAreGivenWhole.watch⟩, ⟨changesAreDescribed.watch⟩, ⟨deletedDecisionsAreNull.watch⟩, ⟨unchangedDecisionsMayBeLeftOut.watch⟩, ⟨someDecisionsAreNeverUpdated.watch⟩]
  scenario := courseOfPolicyValue 1 newDecisionsAreGivenWhole.respected ++ courseOfPolicyValue 2 changesAreDescribed.respected ++ courseOfPolicyValue 3 deletedDecisionsAreNull.respected ++
    courseOfPolicyValue 4 unchangedDecisionsMayBeLeftOut.respected ++ courseOfPolicyValue 5 someDecisionsAreNeverUpdated.respected
  together := Or.inr (by decide +kernel)

def decisionProvisionSubject3 : Subject where
  title := "5G session policies: the content of decisions: how long decision and condition data last"
  members := [⟨referredDataIsNotRemoved.watch⟩, ⟨unusedDataIsRemoved.watch⟩, ⟨dataForFutureRulesMayStay.watch⟩, ⟨dataOfFailedRulesMayStay.watch⟩, ⟨leftDataIsRemovedAtOnce.watch⟩]
  scenario := courseOfPolicyDeed 1 referredDataIsNotRemoved.respected ++ courseOfPolicyDeed 2 unusedDataIsRemoved.respected ++ courseOfPolicyDeed 3 dataForFutureRulesMayStay.respected ++
    courseOfPolicyDeed 4 dataOfFailedRulesMayStay.respected ++ courseOfPolicyDeed 5 leftDataIsRemovedAtOnce.respected
  together := Or.inr (by decide +kernel)

def decisionProvisionSubject4 : Subject where
  title := "5G session policies: the content of decisions: operations on PCC rules, part 1"
  members := [⟨severalRulesMayBeHandledTogether.watch⟩, ⟨handledRulesAreInTheirMap.watch⟩, ⟨predefinedRulesAreOnlyNamed.watch⟩, ⟨referredDataIsProvided.watch⟩, ⟨newRuleHasItsParts.watch⟩,
    ⟨newRuleIdentifiesItsTrafficInOneWay.watch⟩, ⟨rulesHaveFewReferences.watch⟩]
  scenario := courseOfPolicyDeed 1 severalRulesMayBeHandledTogether.respected ++ courseOfPolicyValue 2 handledRulesAreInTheirMap.respected ++
    courseOfPolicyValue 3 predefinedRulesAreOnlyNamed.respected ++ courseOfPolicyValue 4 referredDataIsProvided.respected ++ courseOfPolicyValue 5 newRuleHasItsParts.respected ++
    courseOfPolicyValue 6 newRuleIdentifiesItsTrafficInOneWay.respected ++ courseOfPolicyValue 7 rulesHaveFewReferences.respected
  together := Or.inr (by decide +kernel)

def decisionProvisionSubject5 : Subject where
  title := "5G session policies: the content of decisions: operations on PCC rules, part 2"
  members := [⟨newRuleMayHaveMore.watch⟩, ⟨signalledRulesDifferInPrecedence.watch⟩, ⟨attributesLeftOutStayValid.watch⟩, ⟨decisionDataMayBeReplacedWhole.watch⟩]
  scenario := courseOfPolicyValue 1 newRuleMayHaveMore.respected ++ courseOfPolicyValue 2 signalledRulesDifferInPrecedence.respected ++ courseOfPolicyDeed 3 attributesLeftOutStayValid.respected ++
    courseOfPolicyDeed 4 decisionDataMayBeReplacedWhole.respected
  together := Or.inr (by decide +kernel)

def decisionProvisionSubject6 : Subject where
  title := "5G session policies: the content of decisions: the default QoS flow and the packet filters"
  members := [⟨defaultFlowHasARule.watch⟩, ⟨guaranteedDefaultFlowHasOneRule.watch⟩, ⟨guaranteedDefaultFlowTakesNoOtherRule.watch⟩, ⟨packetFiltersFollowTheBinding.watch⟩,
    ⟨redundantFiltersMayBeSignalled.watch⟩, ⟨defaultRuleHasItsPacketFilters.watch⟩]
  scenario := courseOfPolicyDeed 1 defaultFlowHasARule.respected ++ courseOfPolicyDeed 2 guaranteedDefaultFlowHasOneRule.respected ++
    courseOfPolicyDeed 3 guaranteedDefaultFlowTakesNoOtherRule.respected ++ courseOfPolicyDeed 4 packetFiltersFollowTheBinding.respected ++
    courseOfPolicyDeed 5 redundantFiltersMayBeSignalled.respected ++ courseOfPolicyDeed 6 defaultRuleHasItsPacketFilters.respected
  together := Or.inr (by decide +kernel)

def decisionProvisionSubject7 : Subject where
  title := "5G session policies: the content of decisions: gates, authorized QoS and usage monitoring of a PCC rule, part 1"
  members := [⟨flowStatusDescribesTheGates.watch⟩, ⟨gatesRuleThePackets.watch⟩, ⟨qosOfARuleReachesEachSide.watch⟩, ⟨qosMayBeGivenPerRule.watch⟩, ⟨qosOfARuleIsInQosData.watch⟩,
    ⟨usageMayBeMonitoredPerRule.watch⟩, ⟨monitoredRuleRefersToItsInstance.watch⟩]
  scenario := courseOfPolicyValue 1 flowStatusDescribesTheGates.respected ++ courseOfPolicyDeed 2 gatesRuleThePackets.respected ++ courseOfPolicyDeed 3 qosOfARuleReachesEachSide.respected ++
    courseOfPolicyDeed 4 qosMayBeGivenPerRule.respected ++ courseOfPolicyValue 5 qosOfARuleIsInQosData.respected ++ courseOfPolicyDeed 6 usageMayBeMonitoredPerRule.respected ++
    courseOfPolicyValue 7 monitoredRuleRefersToItsInstance.respected
  together := Or.inr (by decide +kernel)

def decisionProvisionSubject8 : Subject where
  title := "5G session policies: the content of decisions: gates, authorized QoS and usage monitoring of a PCC rule, part 2"
  members := [⟨usageIsMonitoredWhileRulesAreActive.watch⟩]
  scenario := courseOfPolicyDeed 1 usageIsMonitoredWhileRulesAreActive.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
