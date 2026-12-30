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
  annexSays 23 "i-smf" .mapsEndpoints [.instructionsReceived] true,
  annexSays 24 "i-smf" .updatesAnchorEndpoint [.instructionsReceived, .endpointNeedsUpdate] true,
  annexSays 25 "i-smf" .addsHeaderRemoval [.instructionsReceived] true,
  annexSays 26 "i-smf" .addsHeaderCreation [.instructionsReceived] true,
  annexSays 27 "i-smf" .addsNetworkInstance [.instructionsReceived, .networkInstanceNeeded] true,
  annexSays 28 "i-smf" .addsN9Information [.instructionsReceived, .separateUpfs] true,
  annexSays 29 "i-smf" .findsAnchorByDnai [.instructionsReceived, .severalAnchors] true,
  annexSays 30 "i-smf" .overwritesApplyAction [.instructionsReceived] true,
  annexSays 31 "i-smf" .answersForBothUpfs [.instructionsReceived] true,
  annexSays 32 "i-smf" .answersDeletions [.deletionsReceived] true,
  annexSays 33 "i-smf" .answersEachChange [.changeRequestsReceived] true,
  annexSays 34 "i-smf" .reportsUsage [.usageAsked] true,
  annexSays 35 "i-smf" .answersModification [.modificationReceived] true,
  annexSays 36 "i-smf" .passesNodeIdAndSeid [.instructionsReceived] true,
  annexSays 37 "smf" .deletesForBothUpfs [.removalIndicated] true,
  annexSays 38 "smf" .establishesForNewDnai [.offloadChangeIndicated] true,
  annexSays 39 "smf" .deletesForOldDnai [.offloadChangeIndicated] true,
  annexSays 40 "smf" .modifiesUlCl [.offloadChangeIndicated, .ulClChangeNeeded] true,
  annexSays 41 "smf" .asksForUsage [.sessionOffloaded] true,
  annexSays 42 "smf" .sendsUpdatedRules [.sessionOffloaded] true,
  annexSays 43 "i-smf" .deletesInUpfsFirst [.sessionOffloaded, .releaseByRequest] true,
  annexSays 44 "i-smf" .reportsInRelease [.sessionOffloaded, .releaseByRequest, .usageToReport] true,
  annexSays 45 "i-smf" .updatesBeforeRelease [.sessionOffloaded, .releaseByRequest, .moreUsageToReport] true,
  annexSays 46 "i-smf" .answersDeletionInUpdate [.sessionOffloaded, .releaseUpdateReceived] true,
  annexSays 47 "i-smf" .sendsMoreReports [.sessionOffloaded, .moreReportsAnnounced] true,
  annexSays 48 "i-smf" .reportsInUpdate [.sessionOffloaded, .releaseByUpdate, .usageToReport] true,
  annexSays 49 "i-smf" .announcesMoreReports [.sessionOffloaded, .releaseUpdateReceived] true,
  annexSays 50 "smf" .answersInRelease [.sessionOffloaded, .releaseRequestReceived, .reportsInTheRequest] true,
  annexSays 51 "smf" .takesSessionsAsDeleted [.sessionOffloaded, .releaseRequestReceived] true,
  annexSays 52 "smf" .answersInUpdate [.sessionOffloaded, .updateRequestReceived, .reportsInTheRequest] true,
  annexSays 53 "smf" .deletesInUpdate [.sessionOffloaded, .releaseTriggeredBySmf] true,
  annexSays 54 "smf" .answersMoreReports [.sessionOffloaded, .moreReportsReceived] true,
  annexSays 55 "smf" .tellsReleaseAtTheEnd [.sessionOffloaded, .lastReportReceived] true,
  annexSays 56 "i-smf" .indicatesInsertion [.newUpfsReady] true
]

def offloadRulesSubject1 : Subject where
  title := "29.244 D: UL CL and local anchor of the I-SMF"
  members := [⟨iSmfEstablishesTheUpfs.watch⟩, ⟨smfInstructsBothUpfs.watch⟩, ⟨anchorMayBeNamed.watch⟩, ⟨iSmfCompletesTheRules.watch⟩, ⟨iSmfAnswersForTheUpfs.watch⟩, ⟨upfIdentityMayBePassedOn.watch⟩, ⟨smfFollowsTheChanges.watch⟩, ⟨smfMayAskAndUpdate.watch⟩, ⟨releaseGivesTheLastUsage.watch⟩, ⟨iSmfMayReportInUpdates.watch⟩, ⟨smfCompletesTheRelease.watch⟩, ⟨insertionIsIndicated.watch⟩]
  scenario := offloadRulesCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def offloadRulesCourse2 : List Event := [
  annexWrites 1 "smf" .uplinkPdr [.requestForUlCl] [(.uplinkEndpointId, [21])] [(.sourceInterface, [0]), (.endpointId, [21])] true,
  annexWrites 2 "smf" .downlinkPdr [.requestForUlCl] [(.downlinkEndpointId, [21])] [(.sourceInterface, [1]), (.endpointId, [21])] true,
  annexWrites 3 "smf" .uplinkFar [.requestForUlCl] [] [(.destinationInterface, [1]), (.applyAction, [2])] true,
  annexWrites 4 "smf" .downlinkFar [.requestForUlCl] [] [(.destinationInterface, [0]), (.applyAction, [2])] true,
  annexWrites 5 "smf" .uplinkPdr [.requestForPsa2] [(.uplinkEndpointId, [21])] [(.sourceInterface, [0]), (.endpointId, [21])] true,
  annexWrites 6 "smf" .downlinkPdr [.requestForPsa2] [(.downlinkEndpointId, [21])] [(.sourceInterface, [1]), (.endpointId, [21])] true,
  annexWrites 7 "smf" .uplinkFar [.requestForPsa2] [] [(.destinationInterface, [1]), (.applyAction, [2])] true,
  annexWrites 8 "smf" .downlinkFar [.requestForPsa2] [] [(.destinationInterface, [0]), (.applyAction, [2])] true,
  annexWrites 9 "smf" .uplinkFar [.requestForUlCl, .severalAnchors] [(.anchorDnai, [19])] [(.destinationInterface, [1]), (.applyAction, [2]), (.dnaiIe, [19])] true,
  annexWrites 10 "smf" .uplinkEndpoint [.requestForUlCl] [] [(.endpointId, [21])] true,
  annexWrites 11 "smf" .uplinkEndpoint [.requestForPsa2] [] [(.endpointId, [21])] true,
  annexWrites 12 "smf" .downlinkEndpoint [.requestForUlCl] [] [(.endpointId, [21])] true,
  annexWrites 13 "smf" .downlinkEndpoint [.requestForPsa2] [] [(.endpointId, [21])] true,
  annexWrites 14 "smf" .uplinkPdr [.requestForUlCl] [(.uplinkEndpointId, [21])] [(.sourceInterface, [0]), (.endpointId, [21])] true,
  annexWrites 15 "smf" .downlinkFar [.requestForUlCl] [] [(.destinationInterface, [0]), (.applyAction, [2])] true,
  annexWrites 16 "smf" .uplinkPdr [.requestForPsa2] [(.uplinkEndpointId, [21])] [(.sourceInterface, [0]), (.endpointId, [21])] true,
  annexWrites 17 "smf" .downlinkFar [.requestForPsa2] [] [(.destinationInterface, [0]), (.applyAction, [2])] true,
  annexWrites 18 "i-smf" .ulClDownlink [.instructionsReceived] [(.anFteid, [39])] [(.headerCreation, [39])] true,
  annexWrites 19 "i-smf" .anchorChoice [.instructionsReceived, .severalAnchors] [(.dnaiReceived, [41])] [(.anchorDnai, [41])] true,
  annexWrites 20 "i-smf" .responseForUpf [.instructionsReceived] [] [] true,
  annexWrites 21 "smf" .newAnchorRequest [.offloadChangeIndicated] [(.newDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 22 "smf" .newAnchorRequest [.changeOfBothIndicated] [(.newDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 23 "smf" .newAnchorRequest [.insertionOfNewIndicated] [(.newDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 24 "smf" .newAnchorRequest [.targetInsertionIndicated] [(.newDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 25 "smf" .oldAnchorDeletion [.offloadChangeIndicated] [(.oldDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 26 "smf" .oldAnchorDeletion [.changeOfBothIndicated] [(.oldDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 27 "smf" .oldAnchorDeletion [.insertionOfNewIndicated] [(.oldDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 28 "smf" .oldAnchorDeletion [.removalOfOldIndicated] [(.oldDnai, [19])] [(.dnaiIe, [19])] true,
  annexWrites 29 "smf" .oldAnchorDeletion [.removalBySourceIndicated] [(.oldDnai, [19])] [(.dnaiIe, [19])] true
]

def offloadRulesSubject2 : Subject where
  title := "29.244 D: UL CL and local anchor of the I-SMF (2)"
  members := [⟨offloadRulesHaveTheirInterfaces.watch⟩, ⟨smfLeavesTheTunnelsOut.watch⟩, ⟨ulClSendsToTheAn.watch⟩, ⟨createdItemsAreNotGiven.watch⟩, ⟨anchorRequestsNameTheDnai.watch⟩]
  scenario := offloadRulesCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
