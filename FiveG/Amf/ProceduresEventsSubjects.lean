import FiveG.Amf.ProceduresEvents

/-! The subjects of the rules of `FiveG/Amf/ProceduresEvents.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def eventTypesSubject : Subject where
  title := "5G AMF procedures: the events and their reports"
  members := [⟨eventsAreAskedForTheirTargets.watch⟩, ⟨eventsAreReportedInTheirWays.watch⟩, ⟨eventsHaveTheirInput.watch⟩, ⟨eventsMayHaveTheirFilters.watch⟩, ⟨reportsHaveWhatTheEventTells.watch⟩,
    ⟨reachableForDataNamesItsAccess.watch⟩, ⟨changesAreReported.watch⟩, ⟨otherEventsAreReportedWhenTheyHappen.watch⟩, ⟨locationIsTheOneAskedFor.watch⟩, ⟨countIsTheOneAskedFor.watch⟩,
    ⟨keyUsersAreCounted.watch⟩, ⟨transactionsAreCounted.watch⟩]
  scenario := courseOfAmfMessage 1 eventsAreAskedForTheirTargets.respected ++ courseOfAmfMessage 2 eventsAreReportedInTheirWays.respected ++ courseOfAmfMessage 3 eventsHaveTheirInput.respected ++
    courseOfAmfMessage 4 eventsMayHaveTheirFilters.respected ++ courseOfAmfMessage 5 reportsHaveWhatTheEventTells.respected ++ courseOfAmfMessage 6 reachableForDataNamesItsAccess.respected ++
    courseOfAmfDeed 7 changesAreReported.respected ++ courseOfAmfDeed 8 otherEventsAreReportedWhenTheyHappen.respected ++ courseOfAmfDeed 9 locationIsTheOneAskedFor.respected ++
    courseOfAmfDeed 10 countIsTheOneAskedFor.respected ++ courseOfAmfDeed 11 keyUsersAreCounted.respected ++ courseOfAmfDeed 12 transactionsAreCounted.respected
  together := Or.inr (by decide +kernel)

def presenceSubject : Subject where
  title := "5G AMF procedures: presence in an area of interest"
  members := [⟨presenceIsReportedAsItsAreaAsks.watch⟩, ⟨firstPresenceReportHasItsUes.watch⟩, ⟨presenceReportsLeaveOthersOut.watch⟩, ⟨emptyAreaIsReportedForAnyUe.watch⟩,
    ⟨positioningCapabilitiesAreReported.watch⟩, ⟨presenceIsOnlyReportedForListedUes.watch⟩, ⟨listsOfUesAreForAnyUe.watch⟩, ⟨continuousReportsShouldBeAskedFor.watch⟩]
  scenario := courseOfAmfDeed 1 presenceIsReportedAsItsAreaAsks.respected ++ courseOfAmfDeed 2 firstPresenceReportHasItsUes.respected ++ courseOfAmfDeed 3 presenceReportsLeaveOthersOut.respected ++
    courseOfAmfMessage 4 emptyAreaIsReportedForAnyUe.respected ++ courseOfAmfDeed 5 positioningCapabilitiesAreReported.respected ++ courseOfAmfDeed 6 presenceIsOnlyReportedForListedUes.respected ++
    courseOfAmfMessage 7 listsOfUesAreForAnyUe.respected ++ courseOfAmfMessage 8 continuousReportsShouldBeAskedFor.respected
  together := Or.inr (by decide +kernel)

def reachabilityEventSubject : Subject where
  title := "5G AMF procedures: reachability and loss of connectivity"
  members := [⟨indirectReachabilityIsReportedOnce.watch⟩, ⟨directReachabilityMayBeContinuous.watch⟩, ⟨reachabilityChangesAreReported.watch⟩, ⟨reachabilityForDataIsReported.watch⟩,
    ⟨lossOfConnectivityIsReported.watch⟩, ⟨unavailabilityIsNotReportedEarly.watch⟩, ⟨remainingUnavailabilityIsReported.watch⟩]
  scenario := courseOfAmfMessage 1 indirectReachabilityIsReportedOnce.respected ++ courseOfAmfMessage 2 directReachabilityMayBeContinuous.respected ++
    courseOfAmfDeed 3 reachabilityChangesAreReported.respected ++ courseOfAmfDeed 4 reachabilityForDataIsReported.respected ++ courseOfAmfDeed 5 lossOfConnectivityIsReported.respected ++
    courseOfAmfDeed 6 unavailabilityIsNotReportedEarly.respected ++ courseOfAmfMessage 7 remainingUnavailabilityIsReported.respected
  together := Or.inr (by decide +kernel)

def subscriptionOwnerSubject : Subject where
  title := "5G AMF procedures: who owns a subscription to events"
  members := [⟨ueSubscriptionHasItsAmf.watch⟩, ⟨bulkSubscriptionIsMadeAtEachAmf.watch⟩, ⟨bulkSubscriptionHasItsReach.watch⟩, ⟨setSubscriptionIsCreatedOnce.watch⟩, ⟨setSubscriptionMayBeAskedFor.watch⟩,
    ⟨setSubscriptionNeedsItsFeature.watch⟩, ⟨setSubscriptionIsUnderstood.watch⟩, ⟨eachAmfOfTheSetReports.watch⟩, ⟨setReportsNameTheirAmf.watch⟩, ⟨groupSubscriptionGoesToAnotherSet.watch⟩,
    ⟨groupSubscriptionIsNotCreatedTwice.watch⟩]
  scenario := courseOfAmfDeed 1 ueSubscriptionHasItsAmf.respected ++ courseOfAmfDeed 2 bulkSubscriptionIsMadeAtEachAmf.respected ++ courseOfAmfDeed 3 bulkSubscriptionHasItsReach.respected ++
    courseOfAmfDeed 4 setSubscriptionIsCreatedOnce.respected ++ courseOfAmfDeed 5 setSubscriptionMayBeAskedFor.respected ++ courseOfAmfDeed 6 setSubscriptionNeedsItsFeature.respected ++
    courseOfAmfDeed 7 setSubscriptionIsUnderstood.respected ++ courseOfAmfDeed 8 eachAmfOfTheSetReports.respected ++ courseOfAmfMessage 9 setReportsNameTheirAmf.respected ++
    courseOfAmfDeed 10 groupSubscriptionGoesToAnotherSet.respected ++ courseOfAmfDeed 11 groupSubscriptionIsNotCreatedTwice.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
