import FiveG.UserPlane.OffloadRules

/-! The rules of `OffloadRules.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def offloadRulesCourse1 : List Event := [
  annexSays 1 "i-smf" .establishesWithNewUpfs [.selectsNewUpfs] true,
  annexSays 2 "i-smf" .ulClUplinkRules [.ulClEstablished] true,
  annexSays 3 "i-smf" .ulClDownlinkRules [.ulClEstablished] true,
  annexSays 4 "i-smf" .psa2UplinkRules [.psa2Established] true,
  annexSays 5 "i-smf" .psa2DownlinkRules [.psa2Established] true,
  annexSays 6 "smf" .asksForBothUpfs [.insertionIndicated] true,
  annexSays 7 "smf" .givesUplinkEndpoint [.requestForUlCl] true,
  annexSays 8 "smf" .givesUplinkEndpoint [.requestForPsa2] true,
  annexSays 9 "smf" .givesUplinkPdr [.requestForUlCl] true,
  annexSays 10 "smf" .givesUplinkPdr [.requestForPsa2] true,
  annexSays 11 "smf" .givesUplinkFar [.requestForUlCl] true,
  annexSays 12 "smf" .givesUplinkFar [.requestForPsa2] true,
  annexSays 13 "smf" .givesDownlinkEndpoint [.requestForUlCl] true,
  annexSays 14 "smf" .givesDownlinkEndpoint [.requestForPsa2] true,
  annexSays 15 "smf" .givesDownlinkPdr [.requestForUlCl] true,
  annexSays 16 "smf" .givesDownlinkPdr [.requestForPsa2] true,
  annexSays 17 "smf" .givesDownlinkFar [.requestForUlCl] true,
  annexSays 18 "smf" .givesDownlinkFar [.requestForPsa2] true,
  annexSays 19 "smf" .givesQersAndUrrs [.requestForUlCl, .rulesApply] true,
  annexSays 20 "smf" .givesQersAndUrrs [.requestForPsa2, .rulesApply] true,
  annexSays 21 "smf" .namesAnchorInFar [.requestForUlCl, .severalAnchors] true,
  annexSays 22 "smf" .namesAnchorInFar [.requestForUlCl, .oneAnchor] true,
  annexSays 23 "smf" .givesTunnelInUplinkEndpoint [.requestForUlCl] false,
  annexSays 24 "smf" .givesTunnelInUplinkEndpoint [.requestForPsa2] false,
  annexSays 25 "smf" .givesTunnelInDownlinkEndpoint [.requestForUlCl] false,
  annexSays 26 "smf" .givesHeaderRemoval [.requestForUlCl] false,
  annexSays 27 "smf" .givesHeaderRemoval [.requestForPsa2] false,
  annexSays 28 "smf" .givesHeaderCreation [.requestForUlCl] false,
  annexSays 29 "smf" .givesHeaderCreation [.requestForPsa2] false,
  annexSays 30 "i-smf" .mapsEndpoints [.instructionsReceived] true,
  annexSays 31 "i-smf" .updatesAnchorEndpoint [.instructionsReceived, .endpointNeedsUpdate] true,
  annexSays 32 "i-smf" .addsHeaderRemoval [.instructionsReceived] true,
  annexSays 33 "i-smf" .addsHeaderCreation [.instructionsReceived] true,
  annexSays 34 "i-smf" .addsNetworkInstance [.instructionsReceived, .networkInstanceNeeded] true,
  annexSays 35 "i-smf" .addsN9Information [.instructionsReceived, .separateUpfs] true,
  annexSays 36 "i-smf" .findsAnchorByDnai [.instructionsReceived, .severalAnchors] true,
  annexSays 37 "i-smf" .overwritesApplyAction [.instructionsReceived] true,
  annexSays 38 "i-smf" .answersForBothUpfs [.instructionsReceived] true,
  annexSays 39 "i-smf" .answersDeletions [.deletionsReceived] true,
  annexSays 40 "i-smf" .answersEachChange [.changeRequestsReceived] true,
  annexSays 41 "i-smf" .reportsUsage [.usageAsked] true,
  annexSays 42 "i-smf" .answersModification [.modificationReceived] true,
  annexSays 43 "i-smf" .passesNodeIdAndSeid [.instructionsReceived] true,
  annexSays 44 "i-smf" .givesCreatedItems [.instructionsReceived] false,
  annexSays 45 "smf" .deletesForBothUpfs [.removalIndicated] true,
  annexSays 46 "smf" .establishesForNewDnai [.offloadChangeIndicated] true,
  annexSays 47 "smf" .deletesForOldDnai [.offloadChangeIndicated] true,
  annexSays 48 "smf" .modifiesUlCl [.offloadChangeIndicated, .ulClChangeNeeded] true,
  annexSays 49 "smf" .asksForUsage [.sessionOffloaded] true,
  annexSays 50 "smf" .sendsUpdatedRules [.sessionOffloaded] true,
  annexSays 51 "i-smf" .deletesInUpfsFirst [.sessionOffloaded, .releaseByRequest] true,
  annexSays 52 "i-smf" .reportsInRelease [.sessionOffloaded, .releaseByRequest, .usageToReport] true,
  annexSays 53 "i-smf" .updatesBeforeRelease [.sessionOffloaded, .releaseByRequest, .moreUsageToReport] true,
  annexSays 54 "i-smf" .answersDeletionInUpdate [.sessionOffloaded, .releaseUpdateReceived] true,
  annexSays 55 "i-smf" .sendsMoreReports [.sessionOffloaded, .moreReportsAnnounced] true,
  annexSays 56 "i-smf" .reportsInUpdate [.sessionOffloaded, .releaseByUpdate, .usageToReport] true,
  annexSays 57 "i-smf" .announcesMoreReports [.sessionOffloaded, .releaseUpdateReceived] true
]

def offloadRulesSubject1 : Subject where
  title := "29.244 D: UL CL and local anchor of the I-SMF"
  members := [⟨iSmfEstablishesTheUpfs.watch⟩, ⟨smfInstructsBothUpfs.watch⟩, ⟨anchorMayBeNamed.watch⟩, ⟨smfLeavesTheTunnelsOut.watch⟩, ⟨iSmfCompletesTheRules.watch⟩, ⟨iSmfAnswersForTheUpfs.watch⟩, ⟨upfIdentityMayBePassedOn.watch⟩, ⟨createdItemsAreNotGiven.watch⟩, ⟨smfFollowsTheChanges.watch⟩, ⟨smfMayAskAndUpdate.watch⟩, ⟨releaseGivesTheLastUsage.watch⟩, ⟨iSmfMayReportInUpdates.watch⟩]
  scenario := offloadRulesCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def offloadRulesCourse2 : List Event := [
  annexSays 1 "smf" .answersInRelease [.sessionOffloaded, .releaseRequestReceived, .reportsInTheRequest] true,
  annexSays 2 "smf" .takesSessionsAsDeleted [.sessionOffloaded, .releaseRequestReceived] true,
  annexSays 3 "smf" .answersInUpdate [.sessionOffloaded, .updateRequestReceived, .reportsInTheRequest] true,
  annexSays 4 "smf" .deletesInUpdate [.sessionOffloaded, .releaseTriggeredBySmf] true,
  annexSays 5 "smf" .answersMoreReports [.sessionOffloaded, .moreReportsReceived] true,
  annexSays 6 "smf" .tellsReleaseAtTheEnd [.sessionOffloaded, .lastReportReceived] true
]

def offloadRulesSubject2 : Subject where
  title := "29.244 D: UL CL and local anchor of the I-SMF (2)"
  members := [⟨smfCompletesTheRelease.watch⟩]
  scenario := offloadRulesCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
