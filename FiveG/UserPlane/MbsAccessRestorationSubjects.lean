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
  restoringSays 16 "upf" .reportsRanFailureToMbSmf [.ranFailureSeenByEcho, .unicastOverN3mb] true,
  restoringSays 17 "smf" .waitsForServiceRequests [.activeInFailedRan] true,
  restoringSays 18 "smf" .findsAffectedUes [.activeInFailedRan] true,
  restoringSays 19 "mb-smf" .replacesRanTunnel [.newDistributionSetup, .oldTunnelStillThere] true,
  restoringSays 20 "mb-smf" .sendsRequestWithRanList [.sessionToActivateOrUpdate] true,
  restoringSays 21 "mb-smf" .addsRansOfFailedAmf [.sessionToActivateOrUpdate, .amfOfSetFailed] true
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
  restoringSays 8 "mb-smf" .givesNewRanTunnel [.pathFailureIndicated] true
]

def mbsAccessRestorationSubject2 : Subject where
  title := "23.527: MBS after a failure of the NG-RAN or the AMF (2)"
  members := [⟨failedRansAreForgotten.watch⟩, ⟨deliveryFailuresAreNotified.watch⟩, ⟨n3mbPathMayBeRepaired.watch⟩]
  scenario := mbsAccessRestorationCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
