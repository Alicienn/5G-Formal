import FiveG.SmPolicy.RulesUnderConditions

/-! The subjects of `FiveG/SmPolicy/RulesUnderConditions.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def rulesUnderConditionsSubject1 : Subject where
  title := "5G session policies: conditioned and shared PCC rules: conditioned PCC rules"
  members := [⟨rulesMayBeDeferred.watch⟩, ⟨deferredRuleHasItsCondition.watch⟩, ⟨deferredRuleHasItsState.watch⟩, ⟨deferredTimesAreDeletedWithTheirReference.watch⟩,
    ⟨deferredTimesMayBeChangedInTwoWays.watch⟩, ⟨sharedConditionIsNotDeleted.watch⟩, ⟨deferredRulesAreOnTheDefaultFlow.watch⟩]
  scenario := courseOfPolicyDeed 1 rulesMayBeDeferred.respected ++ courseOfPolicyValue 2 deferredRuleHasItsCondition.respected ++ courseOfPolicyDeed 3 deferredRuleHasItsState.respected ++
    courseOfPolicyValue 4 deferredTimesAreDeletedWithTheirReference.respected ++ courseOfPolicyDeed 5 deferredTimesMayBeChangedInTwoWays.respected ++
    courseOfPolicyDeed 6 sharedConditionIsNotDeleted.respected ++ courseOfPolicyDeed 7 deferredRulesAreOnTheDefaultFlow.respected
  together := Or.inr (by decide +kernel)

def rulesUnderConditionsSubject2 : Subject where
  title := "5G session policies: conditioned and shared PCC rules: sharing of resources"
  members := [⟨sharingMayBeAskedFor.watch⟩, ⟨sharingNeedsItsFeature.watch⟩, ⟨sharingHasItsKey.watch⟩, ⟨equalKeysShareResources.watch⟩, ⟨sharedRateIsTheHighest.watch⟩]
  scenario := courseOfPolicyDeed 1 sharingMayBeAskedFor.respected ++ courseOfPolicyDeed 2 sharingNeedsItsFeature.respected ++ courseOfPolicyValue 3 sharingHasItsKey.respected ++
    courseOfPolicyDeed 4 equalKeysShareResources.respected ++ courseOfPolicyDeed 5 sharedRateIsTheHighest.respected
  together := Or.inr (by decide +kernel)

def rulesUnderConditionsSubject3 : Subject where
  title := "5G session policies: conditioned and shared PCC rules: sharing of priority"
  members := [⟨suggestedPreemptionMayCount.watch⟩, ⟨sharedPriorityIsDerived.watch⟩, ⟨failedReservationsAreChecked.watch⟩, ⟨preemptionTakesTheRightRule.watch⟩,
    ⟨failureWithoutPreemptionGoesToTheAf.watch⟩, ⟨failedRuleIsTriedAgain.watch⟩]
  scenario := courseOfPolicyDeed 1 suggestedPreemptionMayCount.respected ++ courseOfPolicyDeed 2 sharedPriorityIsDerived.respected ++ courseOfPolicyDeed 3 failedReservationsAreChecked.respected ++
    courseOfPolicyDeed 4 preemptionTakesTheRightRule.respected ++ courseOfPolicyDeed 5 failureWithoutPreemptionGoesToTheAf.respected ++ courseOfPolicyDeed 6 failedRuleIsTriedAgain.respected
  together := Or.inr (by decide +kernel)

def rulesUnderConditionsSubject4 : Subject where
  title := "5G session policies: conditioned and shared PCC rules: PCC rules bound to the default QoS flow"
  members := [⟨bindingToTheDefaultMayBeAskedFor.watch⟩, ⟨bindingToTheDefaultIsSaid.watch⟩, ⟨defaultBindingIsFollowed.watch⟩, ⟨defaultBindingIgnoresTheRest.watch⟩]
  scenario := courseOfPolicyDeed 1 bindingToTheDefaultMayBeAskedFor.respected ++ courseOfPolicyValue 2 bindingToTheDefaultIsSaid.respected ++ courseOfPolicyDeed 3 defaultBindingIsFollowed.respected ++
    courseOfPolicyDeed 4 defaultBindingIgnoresTheRest.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
