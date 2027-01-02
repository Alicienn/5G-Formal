import FiveG.SmPolicy.SessionRuleProvision

/-! The subjects of `FiveG/SmPolicy/SessionRuleProvision.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def sessionRuleProvisionSubject1 : Subject where
  title := "5G session policies: session rules and triggers: operations on session rules, part 1"
  members := [⟨handledSessionRulesAreInTheirMap.watch⟩, ⟨newSessionRuleHasItsLimits.watch⟩, ⟨newSessionRuleMayHaveMore.watch⟩, ⟨sessionRuleReferencesAreSingle.watch⟩,
    ⟨changedSessionRulesAreDescribed.watch⟩, ⟨sessionAttributesLeftOutStayValid.watch⟩, ⟨sessionRulesMayBeHandledTogether.watch⟩]
  scenario := courseOfPolicyValue 1 handledSessionRulesAreInTheirMap.respected ++ courseOfPolicyValue 2 newSessionRuleHasItsLimits.respected ++
    courseOfPolicyValue 3 newSessionRuleMayHaveMore.respected ++ courseOfPolicyValue 4 sessionRuleReferencesAreSingle.respected ++ courseOfPolicyValue 5 changedSessionRulesAreDescribed.respected ++
    courseOfPolicyDeed 6 sessionAttributesLeftOutStayValid.respected ++ courseOfPolicyDeed 7 sessionRulesMayBeHandledTogether.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject2 : Subject where
  title := "5G session policies: session rules and triggers: operations on session rules, part 2"
  members := [⟨oneSessionRuleIsEnforced.watch⟩]
  scenario := courseOfPolicyDeed 1 oneSessionRuleIsEnforced.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject3 : Subject where
  title := "5G session policies: session rules and triggers: conditions of session rules, part 1"
  members := [⟨sessionRulesMayBeConditioned.watch⟩, ⟨sharedSessionConditionIsNotDeleted.watch⟩, ⟨conditionedSessionRuleHasItsReference.watch⟩, ⟨sessionRulesHaveNoDeactivation.watch⟩,
    ⟨accessMayBeACondition.watch⟩, ⟨accessConditionsNeedTheirFeature.watch⟩, ⟨sessionRulesShareTheirMonitoring.watch⟩]
  scenario := courseOfPolicyDeed 1 sessionRulesMayBeConditioned.respected ++ courseOfPolicyDeed 2 sharedSessionConditionIsNotDeleted.respected ++
    courseOfPolicyValue 3 conditionedSessionRuleHasItsReference.respected ++ courseOfPolicyValue 4 sessionRulesHaveNoDeactivation.respected ++ courseOfPolicyValue 5 accessMayBeACondition.respected ++
    courseOfPolicyValue 6 accessConditionsNeedTheirFeature.respected ++ courseOfPolicyValue 7 sessionRulesShareTheirMonitoring.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject4 : Subject where
  title := "5G session policies: session rules and triggers: conditions of session rules, part 2"
  members := [⟨timedSessionRulesDifferOnlyInTheirLimits.watch⟩, ⟨accessSessionRulesDifferOnlyInTheirAmbr.watch⟩, ⟨conditionedSessionRulesAreAtMostFour.watch⟩]
  scenario := courseOfPolicyValue 1 timedSessionRulesDifferOnlyInTheirLimits.respected ++ courseOfPolicyValue 2 accessSessionRulesDifferOnlyInTheirAmbr.respected ++
    courseOfPolicyValue 3 conditionedSessionRulesAreAtMostFour.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject5 : Subject where
  title := "5G session policies: session rules and triggers: which session rule is enforced"
  members := [⟨metConditionsAreEnforced.watch⟩, ⟨latestTimedSessionRuleIsEnforced.watch⟩, ⟨matchingSessionRuleIsEnforced.watch⟩, ⟨ratTypeBreaksTheTie.watch⟩,
    ⟨multiAccessSessionsHaveNoAccessConditions.watch⟩]
  scenario := courseOfPolicyDeed 1 metConditionsAreEnforced.respected ++ courseOfPolicyDeed 2 latestTimedSessionRuleIsEnforced.respected ++
    courseOfPolicyDeed 3 matchingSessionRuleIsEnforced.respected ++ courseOfPolicyDeed 4 ratTypeBreaksTheTie.respected ++ courseOfPolicyDeed 5 multiAccessSessionsHaveNoAccessConditions.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject6 : Subject where
  title := "5G session policies: session rules and triggers: limits of conditioned session rules"
  members := [⟨everyInstanceHasItsLimit.watch⟩, ⟨ambrStaysWithinTheVplmn.watch⟩, ⟨defaultQosStaysWithinTheVplmn.watch⟩, ⟨timedChangesReachEverySide.watch⟩]
  scenario := courseOfPolicyValue 1 everyInstanceHasItsLimit.respected ++ courseOfPolicyValue 2 ambrStaysWithinTheVplmn.respected ++ courseOfPolicyDeed 3 defaultQosStaysWithinTheVplmn.respected ++
    courseOfPolicyDeed 4 timedChangesReachEverySide.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject7 : Subject where
  title := "5G session policies: session rules and triggers: the authorized default QoS"
  members := [⟨guaranteedDefaultQosHasItsRates.watch⟩, ⟨defaultQosMayOverride.watch⟩, ⟨defaultQosMayBeAuthorized.watch⟩, ⟨signalledDefaultQosFollowsItsClause.watch⟩]
  scenario := courseOfPolicyValue 1 guaranteedDefaultQosHasItsRates.respected ++ courseOfPolicyValue 2 defaultQosMayOverride.respected ++ courseOfPolicyDeed 3 defaultQosMayBeAuthorized.respected ++
    courseOfPolicyDeed 4 signalledDefaultQosFollowsItsClause.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject8 : Subject where
  title := "5G session policies: session rules and triggers: usage monitoring of the session"
  members := [⟨sessionUsageMayBeMonitored.watch⟩, ⟨nonThreeGppUsageHasItsReference.watch⟩, ⟨oneReferenceCountsForBothAccesses.watch⟩, ⟨excludedFlowsAreNamed.watch⟩]
  scenario := courseOfPolicyDeed 1 sessionUsageMayBeMonitored.respected ++ courseOfPolicyValue 2 nonThreeGppUsageHasItsReference.respected ++
    courseOfPolicyDeed 3 oneReferenceCountsForBothAccesses.respected ++ courseOfPolicyValue 4 excludedFlowsAreNamed.respected
  together := Or.inr (by decide +kernel)

def sessionRuleProvisionSubject9 : Subject where
  title := "5G session policies: session rules and triggers: policy control request triggers"
  members := [⟨triggersMayBeProvided.watch⟩, ⟨triggersAreListedWhole.watch⟩, ⟨triggersAreRemovedWithNull.watch⟩, ⟨removedTriggersAreSilent.watch⟩, ⟨currentValuesAreSent.watch⟩,
    ⟨currentValuesAreInACampingReport.watch⟩]
  scenario := courseOfPolicyDeed 1 triggersMayBeProvided.respected ++ courseOfPolicyValue 2 triggersAreListedWhole.respected ++ courseOfPolicyValue 3 triggersAreRemovedWithNull.respected ++
    courseOfPolicyDeed 4 removedTriggersAreSilent.respected ++ courseOfPolicyDeed 5 currentValuesAreSent.respected ++ courseOfPolicyMessage 6 currentValuesAreInACampingReport.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
