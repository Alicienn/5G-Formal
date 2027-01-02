import FiveG.SmPolicy.Triggers
import FiveG.SmPolicy.Description

/-! The subjects on the policy control request triggers and on the framework of session management policy. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy
open FiveG.Sbi

def policyTriggersSubject : Subject where
  title := "5G session policies: policy control request triggers"
  members := [⟨metTriggersAreReported.watch⟩, ⟨triggersFollowTheirClause.watch⟩, ⟨pcfMayProvisionTriggers.watch⟩, ⟨triggersComeWithTheirAttributes.watch⟩, ⟨unreachableTimeMayComeWithTheStatus.watch⟩,
    ⟨dynamicBackhaulMayBeReported.watch⟩, ⟨resumedUeGetsItsRules.watch⟩, ⟨initialPresenceIsReported.watch⟩, ⟨pcfWaitsForTheUe.watch⟩, ⟨areasComeWithTheirTrigger.watch⟩]
  scenario := courseOfPolicyDeed 1 metTriggersAreReported.respected ++ courseOfPolicyDeed 2 triggersFollowTheirClause.respected ++ courseOfPolicyDeed 3 pcfMayProvisionTriggers.respected ++
    courseOfPolicyValue 4 triggersComeWithTheirAttributes.respected ++ courseOfPolicyValue 5 unreachableTimeMayComeWithTheStatus.respected ++
    courseOfPolicyValue 6 dynamicBackhaulMayBeReported.respected ++ courseOfPolicyDeed 7 resumedUeGetsItsRules.respected ++ courseOfPolicyDeed 8 initialPresenceIsReported.respected ++
    courseOfPolicyDeed 9 pcfWaitsForTheUe.respected ++ courseOfPolicyDeed 10 areasComeWithTheirTrigger.respected
  together := Or.inr (by decide +kernel)

def policyFrameworkSubject : Subject where
  title := "5G session policies: roles of the PCF and the SMF"
  members := [⟨sessionPoliciesAreBetweenSmfAndPcf.watch⟩, ⟨policyPartnersFitTheRoaming.watch⟩, ⟨pcfProvidesSessionPolicies.watch⟩, ⟨serviceMayServeTheseUses.watch⟩, ⟨policiesMayConcernTheseAreas.watch⟩,
    ⟨decisionsMayRestOnTheseSources.watch⟩, ⟨smfEnforcesSessionPolicies.watch⟩, ⟨smfSupportsPolicyFunctions.watch⟩, ⟨smfForwardsUePolicyInformation.watch⟩]
  scenario := courseOfPolicyMessage 1 sessionPoliciesAreBetweenSmfAndPcf.respected ++ courseOfPolicyDeed 2 policyPartnersFitTheRoaming.respected ++ courseOfPolicyDeed 3 pcfProvidesSessionPolicies.respected ++
    courseOfPolicyDeed 4 serviceMayServeTheseUses.respected ++ courseOfPolicyDeed 5 policiesMayConcernTheseAreas.respected ++ courseOfPolicyDeed 6 decisionsMayRestOnTheseSources.respected ++
    courseOfPolicyDeed 7 smfEnforcesSessionPolicies.respected ++ courseOfPolicyDeed 8 smfSupportsPolicyFunctions.respected ++ courseOfPolicyDeed 9 smfForwardsUePolicyInformation.respected
  together := Or.inr (by decide +kernel)

def policyRulesFrameworkSubject : Subject where
  title := "5G session policies: rules and policy decisions"
  members := [⟨rulesIncludeWhatTheyReferTo.watch⟩, ⟨rulesHaveTheirOperations.watch⟩, ⟨rulesHaveNoOtherOperation.watch⟩, ⟨sessionRulesAreDynamic.watch⟩, ⟨ruleBaseIsNamedByTheRuleId.watch⟩,
    ⟨pcfMayPrepareRules.watch⟩, ⟨smfMayGroupRules.watch⟩, ⟨pccRulesHaveMandatoryElements.watch⟩, ⟨pccRulesMayHaveOptionalElements.watch⟩, ⟨elementsStayInTheirCase.watch⟩,
    ⟨pcfExpressesTheseElements.watch⟩, ⟨smfUsesTheElements.watch⟩, ⟨transportModeIsApplied.watch⟩, ⟨policyObjectsHaveTheirParts.watch⟩, ⟨policyObjectsMayHaveTheseParts.watch⟩,
    ⟨transportModeNeedsMpquic.watch⟩, ⟨oneDecisionOfEachType.watch⟩, ⟨decisionsMayServeSeveralRules.watch⟩]
  scenario := courseOfPolicyDeed 1 rulesIncludeWhatTheyReferTo.respected ++ courseOfPolicyDeed 2 rulesHaveTheirOperations.respected ++ courseOfPolicyDeed 3 rulesHaveNoOtherOperation.respected ++
    courseOfPolicyDeed 4 sessionRulesAreDynamic.respected ++ courseOfPolicyDeed 5 ruleBaseIsNamedByTheRuleId.respected ++ courseOfPolicyDeed 6 pcfMayPrepareRules.respected ++
    courseOfPolicyDeed 7 smfMayGroupRules.respected ++ courseOfPolicyDeed 8 pccRulesHaveMandatoryElements.respected ++ courseOfPolicyDeed 9 pccRulesMayHaveOptionalElements.respected ++
    courseOfPolicyDeed 10 elementsStayInTheirCase.respected ++ courseOfPolicyDeed 11 pcfExpressesTheseElements.respected ++ courseOfPolicyDeed 12 smfUsesTheElements.respected ++
    courseOfPolicyDeed 13 transportModeIsApplied.respected ++ courseOfPolicyValue 14 policyObjectsHaveTheirParts.respected ++ courseOfPolicyValue 15 policyObjectsMayHaveTheseParts.respected ++
    courseOfPolicyValue 16 transportModeNeedsMpquic.respected ++ courseOfPolicyValue 17 oneDecisionOfEachType.respected ++ courseOfPolicyDeed 18 decisionsMayServeSeveralRules.respected
  together := Or.inr (by decide +kernel)

def requestedDataSubject : Subject where
  title := "5G session policies: requested data"
  members := [⟨onlyTheLastRequestIsRecorded.watch⟩, ⟨lastRequestIsRecorded.watch⟩, ⟨ruleDataRequestsNameTheirKinds.watch⟩, ⟨missingTriggersComeWithTheRequest.watch⟩, ⟨requestedDataAreReported.watch⟩,
    ⟨answeredUsageRequestIsOver.watch⟩]
  scenario := courseOfPolicyDeed 1 onlyTheLastRequestIsRecorded.respected ++ courseOfPolicyDeed 2 lastRequestIsRecorded.respected ++ courseOfPolicyValue 3 ruleDataRequestsNameTheirKinds.respected ++
    courseOfPolicyValue 4 missingTriggersComeWithTheRequest.respected ++ courseOfPolicyDeed 5 requestedDataAreReported.respected ++ courseOfPolicyDeed 6 answeredUsageRequestIsOver.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
