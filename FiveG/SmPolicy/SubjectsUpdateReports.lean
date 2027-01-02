import FiveG.SmPolicy.UpdateReports

/-! The subjects of `FiveG/SmPolicy/UpdateReports.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def updateReportsAccessNetworkInformationSubject : Subject where
  title := "5G session policies: reports of the update: access network information"
  members := [⟨accessInformationIsSought.watch⟩, ⟨requestedAccessInformationIsGiven.watch⟩, ⟨accessInformationIsReportedOnce.watch⟩]
  scenario := courseOfPolicyDeed 1 accessInformationIsSought.respected ++ courseOfPolicyValue 2 requestedAccessInformationIsGiven.respected ++
    courseOfPolicyDeed 3 accessInformationIsReportedOnce.respected
  together := Or.inr (by decide +kernel)

def updateReportsAccumulatedUsageSubject : Subject where
  title := "5G session policies: reports of the update: accumulated usage"
  members := [⟨usageIsReportedToThePcf.watch⟩, ⟨usageReportHasItsContent.watch⟩, ⟨goingOnMonitoringHasNewThresholds.watch⟩, ⟨stoppedLevelHasNoThreshold.watch⟩, ⟨pcfAnswersTheUsage.watch⟩,
    ⟨pcfMayDecideOnTheUsage.watch⟩, ⟨lastRuleOfAKeyEndsInAReport.watch⟩, ⟨inactiveLastRuleComesWithTheUsage.watch⟩]
  scenario := courseOfPolicyDeed 1 usageIsReportedToThePcf.respected ++ courseOfPolicyValue 2 usageReportHasItsContent.respected ++ courseOfPolicyValue 3 goingOnMonitoringHasNewThresholds.respected ++
    courseOfPolicyValue 4 stoppedLevelHasNoThreshold.respected ++ courseOfPolicyDeed 5 pcfAnswersTheUsage.respected ++ courseOfPolicyDeed 6 pcfMayDecideOnTheUsage.respected ++
    courseOfPolicyDeed 7 lastRuleOfAKeyEndsInAReport.respected ++ courseOfPolicyValue 8 inactiveLastRuleComesWithTheUsage.respected
  together := Or.inr (by decide +kernel)

def updateReportsPrefixesSubject : Subject where
  title := "5G session policies: reports of the update: prefixes"
  members := [⟨prefixesOfAnchorsAreReported.watch⟩, ⟨anchorsMayBeAdded.watch⟩, ⟨prefixReportHasItsContent.watch⟩, ⟨morePrefixesMayBeReported.watch⟩, ⟨pcfFollowsThePrefixes.watch⟩]
  scenario := courseOfPolicyDeed 1 prefixesOfAnchorsAreReported.respected ++ courseOfPolicyDeed 2 anchorsMayBeAdded.respected ++ courseOfPolicyValue 3 prefixReportHasItsContent.respected ++
    courseOfPolicyValue 4 morePrefixesMayBeReported.respected ++ courseOfPolicyDeed 5 pcfFollowsThePrefixes.respected
  together := Or.inr (by decide +kernel)

def updateReportsResultsForPccRulesSubject : Subject where
  title := "5G session policies: reports of the update: results for PCC rules"
  members := [⟨releaseIsReported.watch⟩, ⟨releaseReportHasItsContent.watch⟩, ⟨releasedRulesAreInOneReport.watch⟩, ⟨chargingIdentifierIsReported.watch⟩, ⟨chargingIdentifierHasItsPlace.watch⟩,
    ⟨oneChargingIdentifierIsGiven.watch⟩, ⟨chargingIdentifierMayBeAskedFor.watch⟩, ⟨allocationIsReported.watch⟩, ⟨allocationReportHasItsContent.watch⟩]
  scenario := courseOfPolicyDeed 1 releaseIsReported.respected ++ courseOfPolicyValue 2 releaseReportHasItsContent.respected ++ courseOfPolicyValue 3 releasedRulesAreInOneReport.respected ++
    courseOfPolicyDeed 4 chargingIdentifierIsReported.respected ++ courseOfPolicyValue 5 chargingIdentifierHasItsPlace.respected ++
    courseOfPolicyValue 6 oneChargingIdentifierIsGiven.respected ++ courseOfPolicyDeed 7 chargingIdentifierMayBeAskedFor.respected ++ courseOfPolicyDeed 8 allocationIsReported.respected ++
    courseOfPolicyValue 9 allocationReportHasItsContent.respected
  together := Or.inr (by decide +kernel)

def updateReportsErrorsInAnUpdateSubject : Subject where
  title := "5G session policies: reports of the update: errors in an update"
  members := [⟨failedRulesAreInTheUpdate.watch⟩, ⟨lostRulesAreInactive.watch⟩, ⟨lostSessionRuleMayEndTheSession.watch⟩, ⟨pcfWaitsForAnUnreachableUe.watch⟩, ⟨failedDecisionsAreInTheUpdate.watch⟩,
    ⟨failedDecisionsMayBeDetailed.watch⟩]
  scenario := courseOfPolicyValue 1 failedRulesAreInTheUpdate.respected ++ courseOfPolicyValue 2 lostRulesAreInactive.respected ++ courseOfPolicyDeed 3 lostSessionRuleMayEndTheSession.respected ++
    courseOfPolicyDeed 4 pcfWaitsForAnUnreachableUe.respected ++ courseOfPolicyValue 5 failedDecisionsAreInTheUpdate.respected ++ courseOfPolicyValue 6 failedDecisionsMayBeDetailed.respected
  together := Or.inr (by decide +kernel)

def updateReportsPresenceSubject : Subject where
  title := "5G session policies: reports of the update: presence"
  members := [⟨presenceIsCheckedForThePcf.watch⟩, ⟨presenceReportHasItsContent.watch⟩, ⟨individualAreaIsReported.watch⟩, ⟨setOfAreasIsNotReported.watch⟩]
  scenario := courseOfPolicyDeed 1 presenceIsCheckedForThePcf.respected ++ courseOfPolicyValue 2 presenceReportHasItsContent.respected ++ courseOfPolicyValue 3 individualAreaIsReported.respected ++
    courseOfPolicyValue 4 setOfAreasIsNotReported.respected
  together := Or.inr (by decide +kernel)

def updateReportsQosTargetsSubject : Subject where
  title := "5G session policies: reports of the update: qoS targets"
  members := [⟨missedTargetsAreReported.watch⟩, ⟨handoverMayRestoreTheTargets.watch⟩, ⟨targetReportHasItsContent.watch⟩, ⟨lowestProfileLeavesNoSet.watch⟩, ⟨unsupportedProfilesMayBeReported.watch⟩,
    ⟨supportedProfilesAreNotDenied.watch⟩, ⟨ueHearsOfTheProfile.watch⟩, ⟨pcfPassesTheTargetsOn.watch⟩]
  scenario := courseOfPolicyDeed 1 missedTargetsAreReported.respected ++ courseOfPolicyDeed 2 handoverMayRestoreTheTargets.respected ++ courseOfPolicyValue 3 targetReportHasItsContent.respected ++
    courseOfPolicyValue 4 lowestProfileLeavesNoSet.respected ++ courseOfPolicyValue 5 unsupportedProfilesMayBeReported.respected ++
    courseOfPolicyValue 6 supportedProfilesAreNotDenied.respected ++ courseOfPolicyDeed 7 ueHearsOfTheProfile.respected ++ courseOfPolicyDeed 8 pcfPassesTheTargetsOn.respected
  together := Or.inr (by decide +kernel)

def updateReportsReportsOfQosMonitoringSubject : Subject where
  title := "5G session policies: reports of the update: reports of QoS monitoring"
  members := [⟨measurementsAreReported.watch⟩, ⟨measurementsHaveTheirPlace.watch⟩, ⟨monitoringCapabilityIsReported.watch⟩, ⟨monitoringCapabilityHasItsContent.watch⟩, ⟨capabilityMayReachTheAf.watch⟩]
  scenario := courseOfPolicyDeed 1 measurementsAreReported.respected ++ courseOfPolicyValue 2 measurementsHaveTheirPlace.respected ++ courseOfPolicyDeed 3 monitoringCapabilityIsReported.respected ++
    courseOfPolicyValue 4 monitoringCapabilityHasItsContent.respected ++ courseOfPolicyDeed 5 capabilityMayReachTheAf.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
