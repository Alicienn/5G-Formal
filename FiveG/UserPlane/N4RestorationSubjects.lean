import FiveG.UserPlane.N4Restoration

/-! The rules of `N4Restoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4RestorationCourse1 : List Event := [
  restoringSays 1 "smf" .probesByHeartbeat [.peerOverPfcp] true,
  restoringSays 2 "upf" .forgetsAffectedContexts [.ownFailure] true,
  restoringSays 3 "upf" .reassignsOldFteid [.justRestarted, .fteidsAllocatedByUpf] false,
  restoringSays 4 "upf" .reassignsOldUeAddress [.justRestarted, .ueAddressesAllocatedByUpf] false,
  restoringSays 5 "smf" .reassignsOldFteid [.justRestarted, .fteidsAllocatedBySmf] false,
  restoringSays 6 "upf" .sendsErrorIndicationForNoPdr [.pduMatchesNoPdr, .silentPeriodAfterRestart] false,
  restoringSays 7 "upf" .discardsPduWithoutPdr [.pduMatchesNoPdr] true,
  restoringSays 8 "upf" .sendsErrorIndicationForNoPdr [.pduMatchesNoPdr] true,
  restoringSays 9 "upf" .givesStartTimeInHeartbeats [.justRestarted] true,
  restoringSays 10 "smf" .changesItsStartTime [.smfOfSetRestarted, .setProceduresUsed] false,
  restoringSays 11 "smf" .startsRestoringSessions [.associationIsBack] true,
  restoringSays 12 "smf" .restoresProactively [.associationIsBack, .intermediateUpfRestarted, .proactiveSupported] true,
  restoringSays 13 "smf" .ordersSessionsByPolicy [.restoringPfcpSessions] true,
  restoringSays 14 "smf" .limitsRestorationLoad [.restoringPfcpSessions] true,
  restoringSays 15 "smf" .indicatesRestoration [.reestablishingASession, .fteidsAllocatedByUpf] true,
  restoringSays 16 "smf" .indicatesRestoration [.reestablishingASession, .ueAddressesAllocatedByUpf] true,
  restoringSays 17 "upf" .acceptsTheOldResource [.restorationAsked, .oldResourceAvailable] true,
  restoringSays 18 "upf" .refusesWithRestorationCause [.restorationAsked, .oldResourceGone] true
]

def n4RestorationSubject1 : Subject where
  title := "23.527: restoration over N4"
  members := [⟨heartbeatsDetectFailures.watch⟩, ⟨failedNodeMayLoseContexts.watch⟩, ⟨oldAddressesAreNotReusedAtOnce.watch⟩, ⟨smfShouldNotReuseFteidsAtOnce.watch⟩, ⟨noErrorIndicationSoonAfterRestart.watch⟩, ⟨unmatchedPduIsDiscarded.watch⟩, ⟨restartIsToldInHeartbeats.watch⟩, ⟨smfOfASetKeepsItsStartTime.watch⟩, ⟨sessionRestorationMayStart.watch⟩, ⟨restorationShouldBeOrdered.watch⟩, ⟨restorationIsIndicated.watch⟩, ⟨oldResourceIsGivenBack.watch⟩]
  scenario := n4RestorationCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4RestorationCourse2 : List Event := [
  restoringSays 1 "upf" .refusesWithRestorationCause [.restorationAsked, .oldResourceAvailable] false,
  restoringSays 2 "smf" .reestablishesAssociation [.intermediateUpfRestarted] true,
  restoringSays 3 "smf" .provisionsWildcardPdr [.intermediateUpfRestarted, .reactiveSupported] true,
  restoringSays 4 "smf" .looksForItsSession [.gpduOfWildcardTunnel] true,
  restoringSays 5 "smf" .reestablishesTheSessionFound [.gpduOfWildcardTunnel, .activeSessionFound] true,
  restoringSays 6 "smf" .answersForMissingSession [.gpduOfWildcardTunnel, .noActiveSession] true,
  restoringSays 7 "smf" .deletesTheGpdu [.gpduOfWildcardTunnel, .sessionCheckDone] true,
  restoringSays 8 "smf" .reestablishesTheSessionFound [.gpduOfWildcardTunnel, .noActiveSession] false,
  restoringSays 9 "smf" .answersForMissingSession [.gpduOfWildcardTunnel, .activeSessionFound] false,
  restoringSays 10 "upf" .forwardsErrorIndicationUnchanged [.errorIndicationFromTheSmf] true,
  restoringSays 11 "upf" .deletesSessionsOfRestartedSmf [.smfEntityRestarted] true,
  restoringSays 12 "upf" .deletesSessionsOfLostSmf [.smfSilentForTheTime, .setProceduresNotUsed] true,
  restoringSays 13 "upf" .deletesSessionsOfTheSet [.noSmfOfTheSetResponds, .setProceduresUsed] true,
  restoringSays 14 "upf" .deletesTheExcludedSession [.smfSilentForTheTime, .setProceduresUsed, .sessionIsExcluded] true,
  restoringSays 15 "smf" .asksToRetainSessions [.smfOfSetRestarted, .setProceduresUsed, .reestablishingAssociation, .associationExistedForNodeId] true,
  restoringSays 16 "upf" .retainsTheSession [.retentionAsked, .associationExistedForNodeId] true,
  restoringSays 17 "upf" .movesTheSession [.setProceduresUsed, .smfSilentForTheTime, .sessionTakesPart] true,
  restoringSays 18 "upf" .movesTheSession [.setProceduresUsed, .toldToMoveSessions, .sessionTakesPart] true,
  restoringSays 19 "upf" .movesTheSession [.setProceduresUsed, .sessionIsExcluded] false,
  restoringSays 20 "smf" .givesAlternativeSmfAddresses [.belongsToSmfSet, .setProceduresUsed] true,
  restoringSays 21 "smf" .identifiesTheSessionGroup [.establishingPfcpSession, .belongsToSmfSet] true,
  restoringSays 22 "smf" .excludesFromRestoration [.establishingPfcpSession, .belongsToSmfSet] true,
  restoringSays 23 "smf" .asksToMoveGroups [.smfOfTheSetFailed, .setProceduresUsed] true,
  restoringSays 24 "smf" .redirectsTheReport [.reportRequestReceived, .setProceduresUsed] true,
  restoringSays 25 "upf" .reportsOnlyToMove [.movingSessionToAlternative, .nothingToReport] true,
  restoringSays 26 "upf" .reportsWhenItHasAReport [.movingSessionToAlternative] true,
  restoringSays 27 "upf" .reportsForPendingPayload [.movingSessionToAlternative, .payloadForTheOldSmf] true,
  restoringSays 28 "upf" .givesReasonOfTheMove [.movingSessionToAlternative, .nothingToReport] true,
  restoringSays 29 "upf" .givesReasonOfTheMove [.movingSessionToAlternative, .payloadForTheOldSmf] true
]

def n4RestorationSubject2 : Subject where
  title := "23.527: restoration over N4 (2)"
  members := [⟨restorationCauseOnlyWithoutResource.watch⟩, ⟨associationIsSetUpAgain.watch⟩, ⟨reactiveRestorationFollowsTraffic.watch⟩, ⟨reactiveAnswerFitsTheCheck.watch⟩, ⟨smfErrorIndicationPassesThrough.watch⟩, ⟨sessionsOfALostSmfAreDeleted.watch⟩, ⟨retentionIsAsked.watch⟩, ⟨askedSessionsAreRetained.watch⟩, ⟨sessionsMoveWithinTheSet.watch⟩, ⟨excludedSessionsDoNotMove.watch⟩, ⟨smfSetMayPrepareAndSteer.watch⟩, ⟨upfMayChooseWhenToMove.watch⟩]
  scenario := n4RestorationCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4RestorationCourse3 : List Event := [
  restoringSays 1 "upf" .setsUisr [.movingSessionToAlternative, .nothingToReport] true,
  restoringSays 2 "upf" .setsUisr [.movingSessionToAlternative, .payloadForTheOldSmf] true,
  restoringSays 3 "upf" .saysPayloadIsPending [.movingSessionToAlternative, .payloadForTheOldSmf] true,
  restoringSays 4 "upf" .usesTheNewN4uTunnel [.n4uTunnelReceived] true,
  restoringSays 5 "smf" .treatsAsUpfFailure [.pathToUpfDown] true,
  restoringSays 6 "smf" .treatsAsSmfFailure [.pathToSmfDown] true,
  restoringSays 7 "smf" .supportsPartialFailure [] true,
  restoringSays 8 "smf" .assignsFqCsid [.partialFailureSupported, .establishingPfcpSession] true,
  restoringSays 9 "smf" .updatesFqCsid [.partialFailureSupported, .modifyingPfcpSession] true,
  restoringSays 10 "smf" .supportsMovingSessionSets [] true,
  restoringSays 11 "smf" .namesSessionsByCsid [.partialFailureSupported, .givingFqCsid] true,
  restoringSays 12 "smf" .mapsCsidToResources [.partialFailureSupported] true,
  restoringSays 13 "smf" .signalsFailedCsids [.partialFailureSupported, .resourcesFailed] true,
  restoringSays 14 "smf" .storesPeerFqCsid [.partialFailureSupported, .fqCsidReceived] true,
  restoringSays 15 "smf" .assignsSeveralFqCsids [.partialFailureSupported] false,
  restoringSays 16 "smf" .givesOtherThanOneCsid [.partialFailureSupported, .givingFqCsid] false,
  restoringSays 17 "smf" .sendsSetDeletion [.partialFailureFound, .peerKnownToSupport] true,
  restoringSays 18 "smf" .findsSessionsOfCsids [.setDeletionReceived] true,
  restoringSays 19 "smf" .restoresAsAfterFailure [.setDeletionReceived] true,
  restoringSays 20 "smf" .sendsSetDeletion [.partialFailureFound, .peerNotKnownToSupport] false,
  restoringSays 21 "smf" .allocatesGroupId [.belongsToSmfSet, .establishingPfcpSession] true,
  restoringSays 22 "smf" .updatesGroupId [.belongsToSmfSet, .modifyingPfcpSession] true,
  restoringSays 23 "smf" .assignsFqCsid [.belongsToSmfSet, .partialFailureSupported, .establishingPfcpSession] true,
  restoringSays 24 "smf" .startsRestorationOfTheGroup [.belongsToSmfSet, .groupFailure] true,
  restoringSays 25 "smf" .indicatesRestoration [.establishingPfcpSession, .newPfcpSession] false,
  restoringWrites 26 "smf" .smfErrorIndication [.gpduOfWildcardTunnel, .noActiveSession] [(.sourceOfGpdu, [13]), (.intermediateUpf, [11])] [(.targetAddress, [13]), (.recipient, [11])] true,
  restoringWrites 27 "upf" .passedErrorIndication [.errorIndicationFromTheSmf] [(.messageReceived, [19])] [(.wholeMessage, [19])] true,
  restoringWrites 28 "smf" .wildcardRule [.intermediateUpfRestarted, .reactiveSupported] [(.endpointsInUse, [5025])] [(.ownEndpoint, [23])] true
]

def n4RestorationSubject3 : Subject where
  title := "23.527: restoration over N4 (3)"
  members := [⟨moveRequestSaysWhatItIs.watch⟩, ⟨n4PathFailureIsANodeFailure.watch⟩, ⟨partialFailureHandlingIsOptional.watch⟩, ⟨csidsAreManaged.watch⟩, ⟨oneFqCsidWithOneCsid.watch⟩, ⟨partialFailureIsReported.watch⟩, ⟨setDeletionNeedsASupportingPeer.watch⟩, ⟨groupsMayBeFormed.watch⟩, ⟨newSessionsAreNotRestorations.watch⟩, ⟨smfErrorIndicationGoesToTheSource.watch⟩, ⟨intermediateUpfChangesNothing.watch⟩, ⟨wildcardTunnelHasItsOwnEndpoint.watch⟩]
  scenario := n4RestorationCourse3
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4RestorationCourse4 : List Event := [
  restoringWrites 1 "upf" .restorationAnswer [.restorationAsked, .oldResourceAvailable] [(.resourceAsked, [27])] [(.resourceGiven, [27])] true,
  restoringWrites 2 "upf" .restorationAnswer [.restorationAsked, .oldResourceGone] [] [(.cause, [86])] true,
  restoringWrites 3 "smf" .takeoverAnswer [.reportRequestReceived, .takesTheSessionOver] [(.ownAddress, [33])] [(.fseidAddress, [33])] true,
  restoringWrites 4 "upf" .heartbeat [.justRestarted] [(.ownStartTime, [37])] [(.startTime, [37])] true,
  restoringWrites 5 "smf" .heartbeat [.smfOfSetRestarted, .setProceduresUsed] [(.startTimeBefore, [37])] [(.startTime, [37])] true,
  restoringWrites 6 "smf" .setDeletion [.partialFailureFound, .peerKnownToSupport] [(.failedCsids, [43, 1043])] [(.csids, [43, 1043])] true,
  restoringWrites 7 "smf" .fqCsid [.partialFailureSupported, .givingFqCsid] [(.otherNodeIdentifiers, [5049])] [(.nodeIdentifier, [47])] true,
  restoringWrites 8 "smf" .groupId [.belongsToSmfSet, .allocatingGroupId] [(.otherGroupIds, [5053])] [(.groupIdValue, [51])] true
]

def n4RestorationSubject4 : Subject where
  title := "23.527: restoration over N4 (4)"
  members := [⟨restorationAnswerHasTheOldAddress.watch⟩, ⟨newSmfGivesItsAddress.watch⟩, ⟨heartbeatHasTheOwnStartTime.watch⟩, ⟨heartbeatOfASetKeepsItsTime.watch⟩, ⟨setDeletionNamesEveryCsid.watch⟩, ⟨csidNodeIdentifierIsUnique.watch⟩, ⟨allocatedGroupIdIsUnique.watch⟩]
  scenario := n4RestorationCourse4
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
