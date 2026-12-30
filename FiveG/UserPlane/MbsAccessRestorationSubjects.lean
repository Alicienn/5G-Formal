import FiveG.UserPlane.MbsAccessRestoration

/-! The rules of `MbsAccessRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def mbsAccessRestorationCourse1 : List Event := [
  restoringSays 1 "ng-ran" .givesSharedTunnel [.sharedUserPlane, .unicastOverN3mb] true,
  restoringSays 2 "mb-smf" .switchesDistribution [.sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans] false,
  restoringSays 3 "amf" .tellsRanEventToMbSmf [.broadcastInFailedRan, .ranRestarted] true,
  restoringSays 4 "amf" .tellsRanEventToMbSmf [.broadcastInFailedRan, .ranFailedForGood] true,
  restoringSays 5 "amf" .tellsRanEventToMbSmf [.ranJoinsService] true,
  restoringSays 6 "mb-smf" .removesRanTunnel [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb] true,
  restoringSays 7 "mb-smf" .restartsBroadcastInRan [.mbSmfRestoresBroadcast, .ranEventNotified] true,
  restoringSays 8 "mb-smf" .provisionsNewRanTunnel [.mbSmfRestoresBroadcast, .newRanTunnelReceived] true,
  restoringSays 9 "mb-smf" .namesSeveralRans [.mbSmfRestoresBroadcast, .toldByMbUpf, .mbSmfHandlesSharedTunnels, .sharedUserPlane] true,
  restoringSays 10 "amf" .anotherAmfTakesOver [.amfOfBroadcastFailed] true,
  restoringSays 11 "amf" .mbSmfReselectsAmf [.amfOfBroadcastFailed, .noAmfCameForward] true,
  restoringSays 12 "amf" .skipsNgapSignalling [.noNgapAsked] true,
  restoringSays 13 "mb-smf" .mbSmfReselectsAmf [.amfOfBroadcastFailed, .anAmfCameForward] false,
  restoringSays 14 "mb-smf" .skipsTunnelRemoval [.ranFailedForGood, .toldByAmf, .sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans] true,
  restoringSays 15 "upf" .reportsRanFailureToSmf [.ranFailureSeenByEcho] true,
  restoringSays 16 "upf" .reportsRanFailureToSmf [.ranErrorIndicationReceived] true,
  restoringSays 17 "upf" .reportsRanFailureToMbSmf [.ranFailureSeenByEcho, .unicastOverN3mb] true,
  restoringSays 18 "upf" .reportsRanFailureToMbSmf [.ranErrorIndicationReceived, .unicastOverN3mb] true,
  restoringSays 19 "smf" .waitsForServiceRequests [.activeInFailedRan] true,
  restoringSays 20 "smf" .findsAffectedUes [.activeInFailedRan] true,
  restoringSays 21 "mb-smf" .replacesRanTunnel [.newDistributionSetup, .oldTunnelStillThere] true,
  restoringSays 22 "mb-smf" .sendsRequestWithRanList [.sessionToActivateOrUpdate] true,
  restoringSays 23 "mb-smf" .addsRansOfFailedAmf [.sessionToActivateOrUpdate, .amfOfSetFailed] true
]

def mbsAccessRestorationSubject1 : Subject where
  title := "23.527: MBS after a failure of the NG-RAN or the AMF"
  members := [⟨sharedTunnelMayBeGiven.watch⟩, ⟨sharedTunnelIsNotSwitched.watch⟩, ⟨amfReportsRanEvents.watch⟩, ⟨mbSmfRestartsBroadcast.watch⟩, ⟨severalRansMayBeNamed.watch⟩, ⟨broadcastMayGetAnotherAmf.watch⟩, ⟨mbSmfWaitsForTheSet.watch⟩, ⟨sharedTunnelMayStay.watch⟩, ⟨upfReportsRanFailure.watch⟩, ⟨smfMayRestoreMulticast.watch⟩, ⟨newTunnelReplacesTheOld.watch⟩, ⟨requestsMayNameTheRans.watch⟩]
  scenario := mbsAccessRestorationCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def mbsAccessRestorationCourse2 : List Event := [
  restoringSays 1 "mb-smf" .forgetsFailedRan [.ranFoundFailed, .unicastOverN3mb] true,
  restoringSays 2 "mb-smf" .givesNotificationUri [.sendingMbsTransfer] true,
  restoringSays 3 "amf" .notifiesDeliveryFailure [.ranReturnedFailure] true,
  restoringSays 4 "amf" .notifiesDeliveryFailure [.ranNotReachableByAmf] true,
  restoringSays 5 "mb-smf" .modifiesBroadcastForPath [.pathRestorationSupported, .n3mbPathFailureReported, .unicastOverN3mb, .broadcastSession] true,
  restoringSays 6 "mb-smf" .updatesMulticastForPath [.pathRestorationSupported, .n3mbPathFailureReported, .unicastOverN3mb, .multicastSession] true,
  restoringSays 7 "mb-smf" .takesDataOfOther5gc [.pathFailureIndicated, .broadcastSession, .mocnSharing] true,
  restoringSays 8 "mb-smf" .givesNewRanTunnel [.pathFailureIndicated] true,
  restoringSays 9 "mb-smf" .answersAmfNotice [.amfNoticeReceived] true,
  restoringSays 10 "mb-smf" .answersMbSmfRequest [.mbSmfRequestAtAmf] true,
  restoringSays 11 "mb-smf" .answersMbsRequest [.broadcastSetupAsked] true,
  restoringSays 12 "mb-smf" .answersMbsRequest [.pathFailureIndicated] true,
  restoringSays 13 "mb-smf" .answersDistributionMessage [.distributionMessageReceived] true,
  restoringSays 14 "mb-smf" .passesDistributionAnswer [.distributionAnswerAtAmf] true,
  restoringSays 15 "ng-ran" .joinsBroadcastDelivery [.broadcastSetupAsked, .multicastOverN3mb] true,
  restoringSays 16 "smf" .continuesActivation [.affectedUesDerived] true,
  restoringSays 17 "ng-ran" .startsDistributionRelease [.pathFailureIndicated, .multicastSession, .ranUserPlaneFailed, .noTunnelToGive] true,
  restoringWrites 18 "amf" .amfBroadcastRecord [.broadcastContainerReceived] [(.containerReceived, [243])] [(.container, [243])] true,
  restoringWrites 19 "amf" .amfBroadcastRecord [.noNgapAsked] [(.containerReceived, [243])] [(.container, [243])] true,
  restoringWrites 20 "mb-smf" .ranTunnelRecord [.ranTunnelReceived, .unicastOverN3mb] [(.ranConcerned, [257]), (.tunnelReceived, [65])] [(.ranId, [257]), (.dlTunnel, [65])] true,
  restoringWrites 21 "amf" .contextCreated [.broadcastCreated] [(.ranConcerned, [257])] [(.ranId, [257])] true,
  restoringWrites 22 "amf" .n2ToRan [.amfRestoresBroadcast, .ranRestarted] [(.containerStored, [243]), (.ranThatRestarted, [249])] [(.container, [243]), (.ransAddressed, [249])] true,
  restoringWrites 23 "amf" .n2ToRan [.mbSmfRestoresBroadcast, .requestForRans] [(.containerReceived, [243]), (.ransOfTheRequest, [249])] [(.container, [243]), (.ransAddressed, [249])] true,
  restoringWrites 24 "amf" .n2ToRan [.repairsPath, .requestForRans] [(.containerReceived, [243]), (.ransOfTheRequest, [249])] [(.container, [243]), (.ransAddressed, [249])] true,
  restoringWrites 25 "amf" .n2ToRan [.multicastRequestAtAmf, .ransNamed] [(.ransOfTheRequest, [249])] [(.ransAddressed, [249])] true,
  restoringWrites 26 "amf" .n2ToRan [.multicastRequestAtAmf, .noRansNamed] [(.ransStored, [249])] [(.ransAddressed, [249])] true,
  restoringWrites 27 "ng-ran" .ranSetupAnswer [.broadcastSetupAsked, .unicastOverN3mb] [(.tunnelAllocated, [65])] [(.dlTunnel, [65])] true
]

def mbsAccessRestorationSubject2 : Subject where
  title := "23.527: MBS after a failure of the NG-RAN or the AMF (2)"
  members := [⟨failedRansAreForgotten.watch⟩, ⟨deliveryFailuresAreNotified.watch⟩, ⟨n3mbPathMayBeRepaired.watch⟩, ⟨mbsMessagesAreAnswered.watch⟩, ⟨ranJoinsTheBroadcast.watch⟩, ⟨affectedUesGetTheSessionBack.watch⟩, ⟨lostTunnelEndsTheDistribution.watch⟩, ⟨amfKeepsTheLastContainer.watch⟩, ⟨mbSmfKeepsTheTunnels.watch⟩, ⟨createdContextNamesTheRan.watch⟩, ⟨amfSendsItToTheRans.watch⟩, ⟨ranGivesItsTunnel.watch⟩]
  scenario := mbsAccessRestorationCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def mbsAccessRestorationCourse3 : List Event := [
  restoringWrites 1 "amf" .containerToMbSmf [.amfRestoresBroadcast, .containerFromRan] [(.containerReceived, [243]), (.ranConcerned, [257])] [(.container, [243]), (.ranId, [257])] true,
  restoringWrites 2 "amf" .containerToMbSmf [.mbSmfRestoresBroadcast, .containerFromRan] [(.containerReceived, [243])] [(.container, [243])] true,
  restoringWrites 3 "amf" .containerToMbSmf [.repairsPath, .containerFromRan] [(.containerReceived, [243])] [(.container, [243])] true,
  restoringWrites 4 "mb-smf" .tunnelSwitch [.amfRestoresBroadcast, .newRanTunnelReceived] [(.tunnelReceived, [261]), (.earlierTunnel, [265])] [(.tunnelAdded, [261]), (.tunnelTakenAway, [265])] true,
  restoringWrites 5 "mb-smf" .tunnelSwitch [.amfRestoresBroadcast, .newRanTunnelReceived, .tunnelOfOtherRans] [(.tunnelReceived, [261]), (.earlierTunnel, [265])] [(.tunnelAdded, [261]), (.tunnelTakenAway, [265])] true,
  restoringWrites 6 "mb-smf" .tunnelSwitch [.newDistributionSetup, .oldTunnelStillThere] [(.tunnelReceived, [261]), (.earlierTunnel, [265])] [(.tunnelAdded, [261]), (.tunnelTakenAway, [265])] true,
  restoringWrites 7 "mb-smf" .tunnelSwitch [.repairsPath, .newRanTunnelReceived] [(.tunnelReceived, [261]), (.earlierTunnel, [265])] [(.tunnelAdded, [261]), (.tunnelTakenAway, [265])] true,
  restoringWrites 8 "mb-smf" .tunnelProvision [.mbSmfRestoresBroadcast, .newRanTunnelReceived] [(.tunnelReceived, [261])] [(.tunnelAdded, [261])] true,
  restoringWrites 9 "mb-smf" .tunnelRemoval [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb] [(.earlierTunnel, [265])] [(.tunnelTakenAway, [265])] true,
  restoringWrites 10 "mb-smf" .tunnelRemoval [.broadcastInFailedRan, .ranFailedForGood, .unicastOverN3mb, .toldByMbUpf] [(.earlierTunnel, [265])] [(.tunnelTakenAway, [265])] true,
  restoringWrites 11 "mb-smf" .tunnelRemoval [.broadcastInFailedRan, .ranFailedForGood, .unicastOverN3mb, .toldByAmf] [(.earlierTunnel, [265])] [(.tunnelTakenAway, [265])] true,
  restoringWrites 12 "mb-smf" .tunnelRemoval [.broadcastInFailedRan, .ranFailedForGood, .unicastOverN3mb, .toldByAmf] [(.earlierTunnel, [265])] [(.tunnelTakenAway, [265])] true,
  restoringWrites 13 "mb-smf" .tunnelRemoval [.activeInFailedRan, .ranFailureReported, .unicastOverN3mb] [(.earlierTunnel, [265])] [(.tunnelTakenAway, [265])] true,
  restoringWrites 14 "mb-smf" .tunnelRemoval [.releaseOfDistribution] [(.earlierTunnel, [265])] [(.tunnelTakenAway, [265])] true,
  restoringWrites 15 "smf" .individualRemoval [.activeInFailedRan, .ranFailureReported] [(.earlierTunnel, [265])] [(.tunnelTakenAway, [265]), (.bufferingMark, [1])] true,
  restoringWrites 16 "amf" .ranEventNotice [.broadcastInFailedRan, .ranRestarted] [(.mbsSession, [271]), (.ranConcerned, [257])] [(.mbsSessionId, [271]), (.ranId, [257]), (.restartMark, [1])] true,
  restoringWrites 17 "amf" .ranEventNotice [.broadcastInFailedRan, .ranFailedForGood] [(.mbsSession, [271]), (.ranConcerned, [257])] [(.mbsSessionId, [271]), (.ranId, [257]), (.noRestartMark, [1])] true,
  restoringWrites 18 "amf" .ranEventNotice [.ranJoinsService] [(.mbsSession, [271]), (.ranConcerned, [257])] [(.mbsSessionId, [271]), (.ranId, [257]), (.newRanMark, [1])] true,
  restoringWrites 19 "mb-smf" .mbSmfRequest [.mbSmfRestoresBroadcast, .ranEventNotified] [(.ranConcerned, [257, 1257])] [(.ranId, [257, 1257]), (.container, [243])] true,
  restoringWrites 20 "mb-smf" .mbSmfRequest [.alternativeAmfChosen] [(.mbsSession, [271]), (.areaOfTheSession, [277])] [(.mbsSessionId, [271]), (.serviceArea, [277]), (.container, [243]), (.noNgapMark, [1])] true,
  restoringWrites 21 "mb-smf" .mbSmfRequest [.repairsPath] [(.mbsSession, [271]), (.ranConcerned, [257])] [(.mbsSessionId, [271]), (.ranId, [257]), (.pathFailureMark, [1])] true,
  restoringWrites 22 "mb-smf" .mbSmfRequest [.repairsPath, .multicastSession, .locationDependent] [(.mbsSession, [271]), (.ranConcerned, [257]), (.areaSession, [283])] [(.mbsSessionId, [271]), (.ranId, [257]), (.areaSessionId, [283]), (.pathFailureMark, [1])] true,
  restoringWrites 23 "amf" .alternativeAmf [.amfOfBroadcastFailed] [(.formerAmfSet, [287])] [(.amfSet, [287])] true,
  restoringWrites 24 "mb-smf" .laterSignalling [.servingAmfChanged] [(.servingAmf, [11])] [(.recipient, [11])] true,
  restoringWrites 25 "mb-smf" .deliveryRecord [.sharedDeliverySetUp] [(.ransOfThatAmf, [293, 1293])] [(.ranList, [293, 1293])] true,
  restoringWrites 26 "mb-smf" .multicastRequest [.listIsGiven] [(.ransOfThatAmf, [293, 1293])] [(.ranList, [293, 1293])] true,
  restoringWrites 27 "mb-smf" .multicastRequest [.requestMetFailedAmf] [(.ransOfThatAmf, [293, 1293]), (.formerAmfSet, [287])] [(.ranList, [293, 1293]), (.amfSet, [287])] true
]

def mbsAccessRestorationSubject3 : Subject where
  title := "23.527: MBS after a failure of the NG-RAN or the AMF (3)"
  members := [⟨mbSmfGetsTheContainer.watch⟩, ⟨distributionFollowsTheTunnel.watch⟩, ⟨restartedRanTunnelIsProvisioned.watch⟩, ⟨failedRanTunnelIsRemoved.watch⟩, ⟨smfStopsAndBuffers.watch⟩, ⟨ranEventIsDescribed.watch⟩, ⟨mbSmfRequestsAreComplete.watch⟩, ⟨alternativeAmfIsOfTheSet.watch⟩, ⟨newAmfGetsTheSignalling.watch⟩, ⟨mbSmfKeepsTheRansOfEachAmf.watch⟩, ⟨ranListIsThatOfTheAmf.watch⟩, ⟨anotherAmfOfTheSetIsAsked.watch⟩]
  scenario := mbsAccessRestorationCourse3
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def mbsAccessRestorationCourse4 : List Event := [
  restoringWrites 1 "amf" .failureNotice [.ranReturnedFailure] [(.notificationUriReceived, [11])] [(.recipient, [11])] true,
  restoringWrites 2 "amf" .failureNotice [.ranNotReachableByAmf] [(.notificationUriReceived, [11])] [(.recipient, [11])] true,
  restoringWrites 3 "ng-ran" .distributionSetup [.pathFailureIndicated, .multicastSession, .ranAllocatedTunnel] [(.tunnelAllocated, [65])] [(.dlTunnel, [65])] true
]

def mbsAccessRestorationSubject4 : Subject where
  title := "23.527: MBS after a failure of the NG-RAN or the AMF (4)"
  members := [⟨failureNoticeGoesToTheUri.watch⟩, ⟨newTunnelIsSetUp.watch⟩]
  scenario := mbsAccessRestorationCourse4
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
