import FiveG.Amf.ProceduresReach

/-! The subjects of the rules of `FiveG/Amf/ProceduresReach.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def ueReachabilitySubject : Subject where
  title := "5G AMF procedures: reachability of a UE"
  members := [⟨reachabilityHasItsOccasions.watch⟩, ⟨domainSelectionAndGroupsHaveTheirOperations.watch⟩, ⟨reachabilityRequestsHaveTheirMethodAndUri.watch⟩, ⟨reachabilityRequestsHaveTheirContent.watch⟩,
    ⟨domainSelectionAsksForItsClass.watch⟩, ⟨otherRequestsDescribeNoFlows.watch⟩, ⟨resumeMayDescribeItsFlows.watch⟩, ⟨urgentDataAreAskedForAgain.watch⟩, ⟨otherDataMayBeAskedForAgain.watch⟩,
    ⟨flowsAreKeptForPaging.watch⟩, ⟨flowsMayBeGivenToTheRan.watch⟩, ⟨ueIsMadeReachable.watch⟩, ⟨restrictedUeIsNotPaged.watch⟩, ⟨reachabilitySuccessHasItsCode.watch⟩,
    ⟨reachabilityAnswerHasItsContent.watch⟩, ⟨unreachableUeIsRefused.watch⟩, ⟨priorityServiceIsNotRefusedForItsArea.watch⟩, ⟨unreachableUeHasItsWaitingTime.watch⟩,
    ⟨refusedUeIsReachedLater.watch⟩]
  scenario := courseOfAmfDeed 1 reachabilityHasItsOccasions.respected ++ courseOfAmfDeed 2 domainSelectionAndGroupsHaveTheirOperations.respected ++
    courseOfAmfMessage 3 reachabilityRequestsHaveTheirMethodAndUri.respected ++ courseOfAmfMessage 4 reachabilityRequestsHaveTheirContent.respected ++
    courseOfAmfMessage 5 domainSelectionAsksForItsClass.respected ++ courseOfAmfMessage 6 otherRequestsDescribeNoFlows.respected ++ courseOfAmfMessage 7 resumeMayDescribeItsFlows.respected ++
    courseOfAmfDeed 8 urgentDataAreAskedForAgain.respected ++ courseOfAmfDeed 9 otherDataMayBeAskedForAgain.respected ++ courseOfAmfDeed 10 flowsAreKeptForPaging.respected ++
    courseOfAmfDeed 11 flowsMayBeGivenToTheRan.respected ++ courseOfAmfDeed 12 ueIsMadeReachable.respected ++ courseOfAmfDeed 13 restrictedUeIsNotPaged.respected ++
    courseOfAmfMessage 14 reachabilitySuccessHasItsCode.respected ++ courseOfAmfMessage 15 reachabilityAnswerHasItsContent.respected ++ courseOfAmfMessage 16 unreachableUeIsRefused.respected ++
    courseOfAmfMessage 17 priorityServiceIsNotRefusedForItsArea.respected ++ courseOfAmfMessage 18 unreachableUeHasItsWaitingTime.respected ++ courseOfAmfDeed 19 refusedUeIsReachedLater.respected
  together := Or.inr (by decide +kernel)

def domainAndGroupSubject : Subject where
  title := "5G AMF procedures: domain of a voice call and reachability of a group"
  members := [⟨domainSelectionAnswerHasItsInformation.watch⟩, ⟨domainSelectionIsRefused.watch⟩, ⟨domainSelectionShouldBeAskedAgain.watch⟩, ⟨connectedUesAreListed.watch⟩,
    ⟨idleUesOfTheGroupArePaged.watch⟩, ⟨groupReachabilityIsNotified.watch⟩, ⟨groupReachabilityNoticeHasItsUes.watch⟩, ⟨failedReachabilityRequestHasAListedCode.watch⟩,
    ⟨failedReachabilityRequestIsExplained.watch⟩]
  scenario := courseOfAmfMessage 1 domainSelectionAnswerHasItsInformation.respected ++ courseOfAmfMessage 2 domainSelectionIsRefused.respected ++
    courseOfAmfDeed 3 domainSelectionShouldBeAskedAgain.respected ++ courseOfAmfMessage 4 connectedUesAreListed.respected ++ courseOfAmfDeed 5 idleUesOfTheGroupArePaged.respected ++
    courseOfAmfDeed 6 groupReachabilityIsNotified.respected ++ courseOfAmfMessage 7 groupReachabilityNoticeHasItsUes.respected ++
    courseOfAmfMessage 8 failedReachabilityRequestHasAListedCode.respected ++ courseOfAmfMessage 9 failedReachabilityRequestIsExplained.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
