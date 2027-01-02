import FiveG.SmPolicy.RequestedPolicies

/-! The subjects of `FiveG/SmPolicy/RequestedPolicies.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def requestedPoliciesSubject1 : Subject where
  title := "5G session policies: policies asked for by an AF: preliminary service information"
  members := [⟨graceMayBeGiven.watch⟩, ⟨graceIsForUsersWithAfServices.watch⟩, ⟨preliminaryInformationIsUsed.watch⟩, ⟨preliminaryRulesAreWide.watch⟩, ⟨expiredGraceFollowsTheUnknown.watch⟩]
  scenario := courseOfPolicyDeed 1 graceMayBeGiven.respected ++ courseOfPolicyDeed 2 graceIsForUsersWithAfServices.respected ++ courseOfPolicyDeed 3 preliminaryInformationIsUsed.respected ++
    courseOfPolicyValue 4 preliminaryRulesAreWide.respected ++ courseOfPolicyDeed 5 expiredGraceFollowsTheUnknown.respected
  together := Or.inr (by decide +kernel)

def requestedPoliciesSubject2 : Subject where
  title := "5G session policies: policies asked for by an AF: ECN marking for L4S"
  members := [⟨markingMayBeAskedFor.watch⟩, ⟨markingNeedsItsSupport.watch⟩, ⟨markingComesWithPccRules.watch⟩, ⟨markingSaysItsDirection.watch⟩, ⟨congestionExposureIsKept.watch⟩,
    ⟨markingReportsHaveTheirParts.watch⟩, ⟨markingReportsAreTrue.watch⟩]
  scenario := courseOfPolicyDeed 1 markingMayBeAskedFor.respected ++ courseOfPolicyDeed 2 markingNeedsItsSupport.respected ++ courseOfPolicyDeed 3 markingComesWithPccRules.respected ++
    courseOfPolicyValue 4 markingSaysItsDirection.respected ++ courseOfPolicyDeed 5 congestionExposureIsKept.respected ++ courseOfPolicyValue 6 markingReportsHaveTheirParts.respected ++
    courseOfPolicyValue 7 markingReportsAreTrue.respected
  together := Or.inr (by decide +kernel)

def requestedPoliciesSubject3 : Subject where
  title := "5G session policies: policies asked for by an AF: round-trip latency"
  members := [⟨latencyMayBeSplit.watch⟩, ⟨splitLatencyStaysInTheRequirement.watch⟩, ⟨splitLatencyIsTracked.watch⟩]
  scenario := courseOfPolicyDeed 1 latencyMayBeSplit.respected ++ courseOfPolicyDeed 2 splitLatencyStaysInTheRequirement.respected ++ courseOfPolicyDeed 3 splitLatencyIsTracked.respected
  together := Or.inr (by decide +kernel)

def requestedPoliciesSubject4 : Subject where
  title := "5G session policies: policies asked for by an AF: qoS for UEs that are not identified by an address"
  members := [⟨requestedQosIsConsidered.watch⟩, ⟨requestedQosMayBringTriggers.watch⟩, ⟨eventsGoBackWhereTheyCameFrom.watch⟩]
  scenario := courseOfPolicyDeed 1 requestedQosIsConsidered.respected ++ courseOfPolicyDeed 2 requestedQosMayBringTriggers.respected ++ courseOfPolicyDeed 3 eventsGoBackWhereTheyCameFrom.respected
  together := Or.inr (by decide +kernel)

def requestedPoliciesSubject5 : Subject where
  title := "5G session policies: policies asked for by an AF: payload headers, part 1"
  members := [⟨headerRequestsFindTheirSession.watch⟩, ⟨headerHandlingHasItsConditions.watch⟩, ⟨headerRulesHaveTheirParts.watch⟩, ⟨headerHandlingIsThatOfTheAf.watch⟩, ⟨headerValidityIsEvaluated.watch⟩,
    ⟨headerAreaMayBeSmaller.watch⟩, ⟨headerAreaIsReported.watch⟩]
  scenario := courseOfPolicyDeed 1 headerRequestsFindTheirSession.respected ++ courseOfPolicyDeed 2 headerHandlingHasItsConditions.respected ++
    courseOfPolicyValue 3 headerRulesHaveTheirParts.respected ++ courseOfPolicyValue 4 headerHandlingIsThatOfTheAf.respected ++ courseOfPolicyDeed 5 headerValidityIsEvaluated.respected ++
    courseOfPolicyDeed 6 headerAreaMayBeSmaller.respected ++ courseOfPolicyDeed 7 headerAreaIsReported.respected
  together := Or.inr (by decide +kernel)

def requestedPoliciesSubject6 : Subject where
  title := "5G session policies: policies asked for by an AF: payload headers, part 2"
  members := [⟨headersMayBeHandledWithSteering.watch⟩, ⟨headersAndSteeringNeedTheirFeature.watch⟩]
  scenario := courseOfPolicyDeed 1 headersMayBeHandledWithSteering.respected ++ courseOfPolicyDeed 2 headersAndSteeringNeedTheirFeature.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
