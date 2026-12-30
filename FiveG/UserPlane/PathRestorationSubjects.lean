import FiveG.UserPlane.PathRestoration

/-! The rules of `PathRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathRestorationCourse1 : List Event := [
  restoringSays 1 "gtp-u-entity" .probesPathByEcho [.userPlaneTunnels] true,
  restoringSays 2 "gtp-u-entity" .probesPathByEcho [.unicastOverN3mb] true,
  restoringSays 3 "upf" .findsSessionOfError [.errorIndicationReceived] true,
  restoringSays 4 "upf" .sendsErrorReport [.errorIndicationReceived] true,
  restoringSays 5 "smf" .asksToBufferDownlink [.errorOf5gAn] true,
  restoringSays 6 "smf" .asksAnToRelease [.errorOf5gAn, .connectionSeenActive, .sessionNotSplit] true,
  restoringSays 7 "smf" .asksAnToReleaseOrModify [.errorOf5gAn, .connectionSeenActive, .splitSession] true,
  restoringSays 8 "smf" .saysWhichTunnelFailed [.modifyForFailedTunnel] true,
  restoringSays 9 "smf" .releasesFlowsInSmf [.anReleasedTheTunnel] true,
  restoringSays 10 "smf" .buffersOnlyTheFailedLeg [.errorOf5gAn, .splitSession] true,
  restoringSays 11 "smf" .asksAnToModify [.errorOf5gAn, .connectionSeenActive, .splitSession] true,
  restoringSays 12 "smf" .asksAnToModify [.errorOf5gAn, .sessionNotSplit] false,
  restoringSays 13 "smf" .asksAnToRelease [.errorOf5gAn, .connectionSeenInactive] false,
  restoringSays 14 "amf" .forwardsTheRelease [.releaseCommandToTransfer, .ueConnected] true,
  restoringSays 15 "amf" .rejectsForIdleUe [.releaseCommandToTransfer, .ueIdle] true,
  restoringSays 16 "amf" .sendsModifyToAn [.modifyRequestToTransfer] true,
  restoringSays 17 "amf" .forwardsTheRelease [.releaseCommandToTransfer, .ueIdle] false,
  restoringSays 18 "amf" .rejectsForIdleUe [.releaseCommandToTransfer, .ueConnected] false,
  restoringSays 19 "5g-an" .allocatesNewDownlinkTunnel [.modifyWithFailureReceived] true,
  restoringSays 20 "5g-an" .movesFlowsToOtherTunnel [.modifyWithFailureReceived] true,
  restoringSays 21 "5g-an" .releasesTunnelAndFlows [.modifyWithFailureReceived] true,
  restoringSays 22 "5g-an" .notifiesResourceRelease [.errorAtAnFromUpf] true,
  restoringSays 23 "5g-an" .releasesResourcesAtOnce [.errorAtAnFromUpf] true,
  restoringSays 24 "5g-an" .saysReleaseIsForTheError [.errorAtAnFromUpf] true,
  restoringSays 25 "5g-an" .ignoresErrorIndication [.errorAtAnDirectForwarding] true,
  restoringSays 26 "5g-an" .ignoresErrorIndication [.errorAtAnIndirectForwarding] true,
  restoringSays 27 "5g-an" .deletesForwardingContext [.errorAtAnDirectForwarding] true,
  restoringSays 28 "5g-an" .deletesForwardingContext [.errorAtAnIndirectForwarding] true,
  restoringSays 29 "5g-an" .deletesSessionForForwardingTunnel [.errorAtAnDirectForwarding] false,
  restoringSays 30 "5g-an" .deletesSessionForForwardingTunnel [.errorAtAnIndirectForwarding] false
]

def pathRestorationSubject1 : Subject where
  title := "23.527: user plane restoration"
  members := [⟨pathFailureMayBeProbed.watch⟩, ⟨errorIndicationsAreReported.watch⟩, ⟨smfHandlesErrorOfAn.watch⟩, ⟨splitSessionLeavesAChoice.watch⟩, ⟨choiceIsForSplitSessions.watch⟩, ⟨amfActsOnTheTransfer.watch⟩, ⟨amfAnswerFitsTheUeState.watch⟩, ⟨anChoosesTheRepair.watch⟩, ⟨anReleasesAfterUpfError.watch⟩, ⟨anShouldSayWhy.watch⟩, ⟨forwardingErrorsMayBeIgnored.watch⟩, ⟨forwardingErrorsKeepTheSession.watch⟩]
  scenario := pathRestorationCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathRestorationCourse2 : List Event := [
  restoringSays 1 "smf" .restoresPfcpSessionAfterAnError [.anToldOfTheError, .relatedUpfIsPsa] true,
  restoringSays 2 "smf" .restoresPfcpSessionAfterAnError [.anToldOfTheError, .relatedUpfIsOwnIntermediate] true,
  restoringSays 3 "smf" .restoresPfcpSessionAfterAnError [.anToldOfTheError, .relatedUpfIsForeign] false,
  restoringSays 4 "smf" .findsPduSessionByFteid [.errorReportOfUpf] true,
  restoringSays 5 "smf" .deletesBothSessions [.errorReportOfUpf, .sourceUpfOfAnotherSmf] true,
  restoringSays 6 "smf" .deletesBothSessions [.errorReportOfUpf, .connectivityCannotBeRestored] true,
  restoringSays 7 "upf" .tellsOam [.pathFailed] true,
  restoringSays 8 "upf" .tellsOam [.pathRecovered] true,
  restoringSays 9 "smf" .deletesContextsOfThePath [.pathFailureReported] true,
  restoringSays 10 "smf" .keepsContextsForAWhile [.pathFailureReported] true,
  restoringSays 11 "smf" .keepsContextsTowardsAn [.pathFailureReported, .pathTowardsAn] true,
  restoringSays 12 "smf" .reestablishesAnResourcesEarly [.keptTowardsAn] true,
  restoringSays 13 "smf" .tellsMasterOfThePath [.keptTowardsAn, .splitSession] true,
  restoringSays 14 "smf" .deletesContextsOfThePath [.keptForAWhile, .durationIsOver, .pathStillDown] true,
  restoringSays 15 "smf" .switchesToBufferAndNotify [.keptTowardsAn] true,
  restoringSays 16 "smf" .saysPathAndTunnel [.tellingTheMaster] true,
  restoringSays 17 "smf" .modifiesOrDeletesPfcpSessions [.decidedToDeleteContexts] true,
  restoringSays 18 "smf" .keepsContextsTowardsAn [.pathFailureReported, .pathNotTowardsAn] false,
  restoringSays 19 "upf" .supportsRestartReporting [] true,
  restoringSays 20 "upf" .detectsRestartOfPeer [] true,
  restoringSays 21 "upf" .behavesAsForErrorReports [.restartReportReceived] true,
  restoringSays 22 "upf" .reportsRestartOfPeer [.restartOfPeerSeen, .cpSupportsRestartReporting] true,
  restoringSays 23 "upf" .saysSessionsAreModified [.restartOfPeerSeen, .cpSupportsRestartReporting, .peerIs5gAn] true,
  restoringSays 24 "upf" .dropsTunnelsOfPeer [.restartOfPeerSeen, .cpSupportsRestartReporting, .peerIs5gAn] true,
  restoringSays 25 "upf" .acknowledgesRestartReport [.restartReportReceived] true,
  restoringSays 26 "upf" .reportsRestartOfPeer [.restartOfPeerSeen, .cpWithoutRestartReporting] false,
  restoringSays 27 "smf" .startsServiceRequest [.anReleasedTheSession] true,
  restoringSays 28 "smf" .sendsModifyIndication [.modifyWithFailureReceived, .anMovedTheFlows] true,
  restoringSays 29 "smf" .notifiesTunnelRelease [.modifyWithFailureReceived, .anReleasedTheTunnel] true,
  restoringSays 30 "smf" .passesAnMessageOn [.anMessageAtAmf] true,
  restoringSays 31 "smf" .confirmsModification [.modifyIndicationSent] true,
  restoringSays 32 "smf" .reestablishesAnResources [.keptTowardsAn, .downlinkDataNotified] true,
  restoringSays 33 "smf" .reestablishesAnResources [.keptTowardsAn, .ueRequestsService] true
]

def pathRestorationSubject2 : Subject where
  title := "23.527: user plane restoration (2)"
  members := [⟨smfMayRestoreAfterAnRelease.watch⟩, ⟨smfRestoresOnlyItsUpfs.watch⟩, ⟨smfHandlesErrorOfUpf.watch⟩, ⟨pathChangesShouldReachOam.watch⟩, ⟨smfChoosesForAFailedPath.watch⟩, ⟨smfEndsAFailedPath.watch⟩, ⟨unlimitedKeepingIsForAnPaths.watch⟩, ⟨restartReportingIsOptional.watch⟩, ⟨restartOfAPeerIsReported.watch⟩, ⟨restartReportNeedsSupport.watch⟩, ⟨tunnelRepairIsCompleted.watch⟩, ⟨keptSessionsAreReactivated.watch⟩]
  scenario := pathRestorationCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def pathRestorationCourse3 : List Event := [
  restoringWrites 1 "smf" .anModifyRequest [.modifyForFailedTunnel] [(.tunnelOfTheReport, [59])] [(.failedTunnel, [59]), (.errorIndicationMark, [1])] true,
  restoringWrites 2 "smf" .anModifyRequest [.tellingTheMaster] [(.tunnelOfThePath, [59])] [(.failedTunnel, [59]), (.pathFailureMark, [1])] true,
  restoringWrites 3 "5g-an" .anModifyResponse [.modifyWithFailureReceived, .anAllocatedATunnel] [(.tunnelAllocated, [65])] [(.dlTunnel, [65]), (.newTunnelMark, [1])] true,
  restoringWrites 4 "5g-an" .anModifyResponse [.modifyWithFailureReceived, .anMovedTheFlows] [] [(.flowsMovedMark, [1])] true,
  restoringWrites 5 "5g-an" .anModifyResponse [.modifyWithFailureReceived, .anReleasedTheTunnel] [] [(.tunnelReleasedMark, [1])] true,
  restoringWrites 6 "smf" .farAfterRepair [.newAnTunnelReported] [(.newAnTunnel, [75])] [(.applyAction, [2]), (.tunnelOfTheFar, [75])] true,
  restoringWrites 7 "smf" .farAfterRepair [.flowsMovedReported] [(.farOfTheOtherTunnel, [81])] [(.farOfTheFlows, [81])] true,
  restoringWrites 8 "smf" .farOfKeptSession [.keptTowardsAn] [] [(.applyAction, [3, 4])] true,
  restoringWrites 9 "upf" .restartReport [.restartOfPeerSeen, .cpSupportsRestartReporting] [(.restartedPeer, [85])] [(.remotePeer, [85])] true,
  restoringWrites 10 "upf" .farOfRestartedPeer [.restartOfPeerSeen, .cpSupportsRestartReporting, .peerIs5gAn] [] [(.applyAction, [3, 4])] true
]

def pathRestorationSubject3 : Subject where
  title := "23.527: user plane restoration (3)"
  members := [⟨anLearnsWhichTunnelFailed.watch⟩, ⟨anReportsItsChoice.watch⟩, ⟨upfFollowsTheRepair.watch⟩, ⟨keptSessionsBufferAndNotify.watch⟩, ⟨restartReportNamesThePeer.watch⟩]
  scenario := pathRestorationCourse3
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
