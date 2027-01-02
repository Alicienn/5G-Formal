import FiveG.SmPolicy.RuleFailures

/-! The subjects of `FiveG/SmPolicy/RuleFailures.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def ruleFailuresSubject1 : Subject where
  title := "5G session policies: rules that the SMF cannot enforce: errors of rules and their codes"
  members := [⟨ruleErrorsAreReported.watch⟩, ⟨ruleErrorsHaveTheirCode.watch⟩]
  scenario := courseOfPolicyDeed 1 ruleErrorsAreReported.respected ++ courseOfPolicyValue 2 ruleErrorsHaveTheirCode.respected
  together := Or.inr (by decide +kernel)

def ruleFailuresSubject2 : Subject where
  title := "5G session policies: rules that the SMF cannot enforce: A suspended UE, part 1"
  members := [⟨restorationTriggersAreProvisioned.watch⟩, ⟨decisionsAreRejectedDuringAnOutage.watch⟩, ⟨outageReportsNameTheRules.watch⟩, ⟨outageReportsHaveTheirCode.watch⟩,
    ⟨nothingIsModifiedDuringAnOutage.watch⟩, ⟨outageEndIsReported.watch⟩, ⟨outageEndHasItsTrigger.watch⟩]
  scenario := courseOfPolicyValue 1 restorationTriggersAreProvisioned.respected ++ courseOfPolicyMessage 2 decisionsAreRejectedDuringAnOutage.respected ++
    courseOfPolicyValue 3 outageReportsNameTheRules.respected ++ courseOfPolicyValue 4 outageReportsHaveTheirCode.respected ++ courseOfPolicyDeed 5 nothingIsModifiedDuringAnOutage.respected ++
    courseOfPolicyDeed 6 outageEndIsReported.respected ++ courseOfPolicyValue 7 outageEndHasItsTrigger.respected
  together := Or.inr (by decide +kernel)

def ruleFailuresSubject3 : Subject where
  title := "5G session policies: rules that the SMF cannot enforce: A suspended UE, part 2"
  members := [⟨rulesFollowTheResumption.watch⟩, ⟨recoveredGatewayMayGetRules.watch⟩]
  scenario := courseOfPolicyDeed 1 rulesFollowTheResumption.respected ++ courseOfPolicyDeed 2 recoveredGatewayMayGetRules.respected
  together := Or.inr (by decide +kernel)

def ruleFailuresSubject4 : Subject where
  title := "5G session policies: rules that the SMF cannot enforce: A failure of the S-GW"
  members := [⟨restorationByTheSmfIsUsual.watch⟩, ⟨lateFailuresHaveTheirCode.watch⟩, ⟨otherRequestsTellTheFailure.watch⟩, ⟨connectionsWaitForTheirGateway.watch⟩, ⟨guaranteedBearersWaitToo.watch⟩]
  scenario := courseOfPolicyDeed 1 restorationByTheSmfIsUsual.respected ++ courseOfPolicyValue 2 lateFailuresHaveTheirCode.respected ++ courseOfPolicyValue 3 otherRequestsTellTheFailure.respected ++
    courseOfPolicyDeed 4 connectionsWaitForTheirGateway.respected ++ courseOfPolicyDeed 5 guaranteedBearersWaitToo.respected
  together := Or.inr (by decide +kernel)

def ruleFailuresSubject5 : Subject where
  title := "5G session policies: rules that the SMF cannot enforce: packet filters and flows lost on the way to EPS"
  members := [⟨rulesWithoutFiltersAreDeleted.watch⟩, ⟨deletedRulesAreReported.watch⟩, ⟨releasedFlowsMayHaveACode.watch⟩]
  scenario := courseOfPolicyDeed 1 rulesWithoutFiltersAreDeleted.respected ++ courseOfPolicyValue 2 deletedRulesAreReported.respected ++ courseOfPolicyValue 3 releasedFlowsMayHaveACode.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
