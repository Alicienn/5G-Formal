import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 8.3 to 8.6: the restoration of MBS sessions after a failure of the NG-RAN, the AMF or the N3mb path. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sharedTunnelMayBeGiven.table : List (Line RestoringDeed RestoringCase) := [(.givesSharedTunnel, [.sharedUserPlane, .unicastOverN3mb], [])]
/-- When several NG-RAN nodes share a user plane entity and N3mb uses unicast transport, the response of the NG-RAN may have a DL F-TEID that others signalled. -/
abbrev sharedTunnelMayBeGiven : Rule (Conduct RestoringDeed RestoringCase [.givesSharedTunnel]) where
  sources := [⟨"23.527", "8.3.2.2"⟩]
  strength := .may
  actors := ["NG-RAN"]
  applies x := x.called sharedTunnelMayBeGiven.table = true
  demands x := x.done = true
  respected := ⟨.givesSharedTunnel, [.sharedUserPlane, .unicastOverN3mb], true⟩
  broken := ⟨.givesSharedTunnel, [.sharedUserPlane, .unicastOverN3mb], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedTunnelMayBeGiven.watch : Watch sharedTunnelMayBeGiven where read := restoringConducts [.givesSharedTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sharedTunnelIsNotSwitched.table : List (Line RestoringDeed RestoringCase) := [(.switchesDistribution, [.sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans], [.tunnelOfThisRanOnly])]
/-- In this case, an MB-SMF that supports shared terminations and finds that the DL F-TEID belongs to other NG-RAN nodes leaves out the change of the PFCP session. -/
abbrev sharedTunnelIsNotSwitched : Rule (Conduct RestoringDeed RestoringCase [.switchesDistribution]) where
  sources := [⟨"23.527", "8.3.2.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called sharedTunnelIsNotSwitched.table = true
  demands x := x.done = false
  respected := ⟨.switchesDistribution, [.sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans], false⟩
  broken := ⟨.switchesDistribution, [.sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedTunnelIsNotSwitched.watch : Watch sharedTunnelIsNotSwitched where read := restoringConducts [.switchesDistribution]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfReportsRanEvents.table : List (Line RestoringDeed RestoringCase) := [(.tellsRanEventToMbSmf, [.broadcastInFailedRan, .ranRestarted], []), (.tellsRanEventToMbSmf, [.broadcastInFailedRan, .ranFailedForGood], []), (.tellsRanEventToMbSmf, [.ranJoinsService], [])]
/-- The AMF tells the MB-SMF, for each broadcast MBS session affected, that an NG-RAN restarted, failed without restart, or is new for a TAI of the service area. -/
abbrev amfReportsRanEvents : Rule (Conduct RestoringDeed RestoringCase [.tellsRanEventToMbSmf]) where
  sources := [⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called amfReportsRanEvents.table = true
  demands x := x.done = true
  respected := ⟨.tellsRanEventToMbSmf, [.broadcastInFailedRan, .ranRestarted], true⟩
  broken := ⟨.tellsRanEventToMbSmf, [.broadcastInFailedRan, .ranRestarted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReportsRanEvents.watch : Watch amfReportsRanEvents where read := restoringConducts [.tellsRanEventToMbSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbSmfRestartsBroadcast.table : List (Line RestoringDeed RestoringCase) := [(.removesRanTunnel, [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb], []), (.restartsBroadcastInRan, [.mbSmfRestoresBroadcast, .ranEventNotified], []), (.provisionsNewRanTunnel, [.mbSmfRestoresBroadcast, .newRanTunnelReceived], [])]
/-- The MB-SMF then runs the restoration for each broadcast MBS session: with unicast transport over N3mb it removes the DL F-TEID that the NG-RAN had; it starts the session again in the NG-RAN by the AMF; and it provisions the new DL F-TEID if it receives one. -/
abbrev mbSmfRestartsBroadcast : Rule (Conduct RestoringDeed RestoringCase [.removesRanTunnel, .restartsBroadcastInRan, .provisionsNewRanTunnel]) where
  sources := [⟨"23.527", "8.3.2.3"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called mbSmfRestartsBroadcast.table = true
  demands x := x.done = true
  respected := ⟨.removesRanTunnel, [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb], true⟩
  broken := ⟨.removesRanTunnel, [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfRestartsBroadcast.watch : Watch mbSmfRestartsBroadcast where read := restoringConducts [.removesRanTunnel, .restartsBroadcastInRan, .provisionsNewRanTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def severalRansMayBeNamed.table : List (Line RestoringDeed RestoringCase) := [(.namesSeveralRans, [.mbSmfRestoresBroadcast, .toldByMbUpf, .mbSmfHandlesSharedTunnels, .sharedUserPlane], [])]
/-- If it learned this from the MB-UPF, supports shared terminations and finds that several NG-RAN nodes share the user plane entity that restarted, the MB-SMF may name them all in its request. -/
abbrev severalRansMayBeNamed : Rule (Conduct RestoringDeed RestoringCase [.namesSeveralRans]) where
  sources := [⟨"23.527", "8.3.2.3"⟩]
  strength := .may
  actors := ["MB-SMF"]
  applies x := x.called severalRansMayBeNamed.table = true
  demands x := x.done = true
  respected := ⟨.namesSeveralRans, [.mbSmfRestoresBroadcast, .toldByMbUpf, .mbSmfHandlesSharedTunnels, .sharedUserPlane], true⟩
  broken := ⟨.namesSeveralRans, [.mbSmfRestoresBroadcast, .toldByMbUpf, .mbSmfHandlesSharedTunnels, .sharedUserPlane], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalRansMayBeNamed.watch : Watch severalRansMayBeNamed where read := restoringConducts [.namesSeveralRans]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def broadcastMayGetAnotherAmf.table : List (Line RestoringDeed RestoringCase) := [(.anotherAmfTakesOver, [.amfOfBroadcastFailed], []), (.mbSmfReselectsAmf, [.amfOfBroadcastFailed, .noAmfCameForward], []), (.skipsNgapSignalling, [.noNgapAsked], [])]
/-- When the AMF of a broadcast MBS session failed without restart, another AMF of the set may take the session over and tell the MB-SMF; if none does, the MB-SMF may select one. This AMF may send no NGAP message to the NG-RANs. -/
abbrev broadcastMayGetAnotherAmf : Rule (Conduct RestoringDeed RestoringCase [.anotherAmfTakesOver, .mbSmfReselectsAmf, .skipsNgapSignalling]) where
  sources := [⟨"23.527", "8.3.2.4"⟩]
  strength := .may
  actors := ["AMF", "MB-SMF"]
  applies x := x.called broadcastMayGetAnotherAmf.table = true
  demands x := x.done = true
  respected := ⟨.anotherAmfTakesOver, [.amfOfBroadcastFailed], true⟩
  broken := ⟨.anotherAmfTakesOver, [.amfOfBroadcastFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastMayGetAnotherAmf.watch : Watch broadcastMayGetAnotherAmf where read := restoringConducts [.anotherAmfTakesOver, .mbSmfReselectsAmf, .skipsNgapSignalling]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbSmfWaitsForTheSet.table : List (Line RestoringDeed RestoringCase) := [(.mbSmfReselectsAmf, [.amfOfBroadcastFailed, .anAmfCameForward], [.noAmfCameForward])]
/-- The MB-SMF does not select another AMF when one of the set has told that it took the session over. -/
abbrev mbSmfWaitsForTheSet : Rule (Conduct RestoringDeed RestoringCase [.mbSmfReselectsAmf]) where
  sources := [⟨"23.527", "8.3.2.4"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called mbSmfWaitsForTheSet.table = true
  demands x := x.done = false
  respected := ⟨.mbSmfReselectsAmf, [.amfOfBroadcastFailed, .anAmfCameForward], false⟩
  broken := ⟨.mbSmfReselectsAmf, [.amfOfBroadcastFailed, .anAmfCameForward], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfWaitsForTheSet.watch : Watch mbSmfWaitsForTheSet where read := restoringConducts [.mbSmfReselectsAmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sharedTunnelMayStay.table : List (Line RestoringDeed RestoringCase) := [(.skipsTunnelRemoval, [.ranFailedForGood, .toldByAmf, .sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans], [])]
/-- After the AMF told that an NG-RAN failed without restart, an MB-SMF that supports shared terminations may leave the DL F-TEID in place when N3mb uses unicast transport and other NG-RAN nodes share it. -/
abbrev sharedTunnelMayStay : Rule (Conduct RestoringDeed RestoringCase [.skipsTunnelRemoval]) where
  sources := [⟨"23.527", "8.3.3"⟩]
  strength := .may
  actors := ["MB-SMF"]
  applies x := x.called sharedTunnelMayStay.table = true
  demands x := x.done = true
  respected := ⟨.skipsTunnelRemoval, [.ranFailedForGood, .toldByAmf, .sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans], true⟩
  broken := ⟨.skipsTunnelRemoval, [.ranFailedForGood, .toldByAmf, .sharedUserPlane, .unicastOverN3mb, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedTunnelMayStay.watch : Watch sharedTunnelMayStay where read := restoringConducts [.skipsTunnelRemoval]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfReportsRanFailure.table : List (Line RestoringDeed RestoringCase) := [(.reportsRanFailureToSmf, [.ranFailureSeenByEcho], []), (.reportsRanFailureToMbSmf, [.ranFailureSeenByEcho, .unicastOverN3mb], [])]
/-- The UPF reports to the SMF the failure of an NG-RAN that Echo messages or an Error Indication show; the MB-UPF reports it to the MB-SMF when N3mb uses unicast transport. -/
abbrev upfReportsRanFailure : Rule (Conduct RestoringDeed RestoringCase [.reportsRanFailureToSmf, .reportsRanFailureToMbSmf]) where
  sources := [⟨"23.527", "8.3.4"⟩]
  strength := .must
  actors := ["UPF", "MB-UPF"]
  applies x := x.called upfReportsRanFailure.table = true
  demands x := x.done = true
  respected := ⟨.reportsRanFailureToSmf, [.ranFailureSeenByEcho], true⟩
  broken := ⟨.reportsRanFailureToSmf, [.ranFailureSeenByEcho], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfReportsRanFailure.watch : Watch upfReportsRanFailure where read := restoringConducts [.reportsRanFailureToSmf, .reportsRanFailureToMbSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayRestoreMulticast.table : List (Line RestoringDeed RestoringCase) := [(.waitsForServiceRequests, [.activeInFailedRan], []), (.findsAffectedUes, [.activeInFailedRan], [])]
/-- For a multicast MBS session that was active in the NG-RAN, the SMF may wait for the service requests of the UEs that joined it, or work out which these are and restore the service for them. -/
abbrev smfMayRestoreMulticast : Rule (Conduct RestoringDeed RestoringCase [.waitsForServiceRequests, .findsAffectedUes]) where
  sources := [⟨"23.527", "8.3.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayRestoreMulticast.table = true
  demands x := x.done = true
  respected := ⟨.waitsForServiceRequests, [.activeInFailedRan], true⟩
  broken := ⟨.waitsForServiceRequests, [.activeInFailedRan], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayRestoreMulticast.watch : Watch smfMayRestoreMulticast where read := restoringConducts [.waitsForServiceRequests, .findsAffectedUes]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newTunnelReplacesTheOld.table : List (Line RestoringDeed RestoringCase) := [(.replacesRanTunnel, [.newDistributionSetup, .oldTunnelStillThere], [])]
/-- When an NG-RAN that restarted sends a Distribution Setup Request before its earlier DL F-TEID is removed, the MB-SMF replaces this one in the MB-UPF by the new one. -/
abbrev newTunnelReplacesTheOld : Rule (Conduct RestoringDeed RestoringCase [.replacesRanTunnel]) where
  sources := [⟨"23.527", "8.3.4"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called newTunnelReplacesTheOld.table = true
  demands x := x.done = true
  respected := ⟨.replacesRanTunnel, [.newDistributionSetup, .oldTunnelStillThere], true⟩
  broken := ⟨.replacesRanTunnel, [.newDistributionSetup, .oldTunnelStillThere], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTunnelReplacesTheOld.watch : Watch newTunnelReplacesTheOld where read := restoringConducts [.replacesRanTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def requestsMayNameTheRans.table : List (Line RestoringDeed RestoringCase) := [(.sendsRequestWithRanList, [.sessionToActivateOrUpdate], []), (.addsRansOfFailedAmf, [.sessionToActivateOrUpdate, .amfOfSetFailed], [])]
/-- The MB-SMF may send its requests to activate, deactivate or update a multicast MBS session with the list of the NG-RAN nodes that established shared delivery, and at once with those of an AMF that it knows to have failed. -/
abbrev requestsMayNameTheRans : Rule (Conduct RestoringDeed RestoringCase [.sendsRequestWithRanList, .addsRansOfFailedAmf]) where
  sources := [⟨"23.527", "8.4.1.2"⟩]
  strength := .may
  actors := ["MB-SMF"]
  applies x := x.called requestsMayNameTheRans.table = true
  demands x := x.done = true
  respected := ⟨.sendsRequestWithRanList, [.sessionToActivateOrUpdate], true⟩
  broken := ⟨.sendsRequestWithRanList, [.sessionToActivateOrUpdate], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsMayNameTheRans.watch : Watch requestsMayNameTheRans where read := restoringConducts [.sendsRequestWithRanList, .addsRansOfFailedAmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def failedRansAreForgotten.table : List (Line RestoringDeed RestoringCase) := [(.forgetsFailedRan, [.ranFoundFailed, .unicastOverN3mb], []), (.givesNotificationUri, [.sendingMbsTransfer], [])]
/-- The MB-SMF removes an NG-RAN node that it found failed or restarted from its MBS session context, when N3mb uses unicast transport, and gives a notification URI in each Namf_MBSCommunication_N2MessageTransfer Request. -/
abbrev failedRansAreForgotten : Rule (Conduct RestoringDeed RestoringCase [.forgetsFailedRan, .givesNotificationUri]) where
  sources := [⟨"23.527", "8.4.1.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called failedRansAreForgotten.table = true
  demands x := x.done = true
  respected := ⟨.forgetsFailedRan, [.ranFoundFailed, .unicastOverN3mb], true⟩
  broken := ⟨.forgetsFailedRan, [.ranFoundFailed, .unicastOverN3mb], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRansAreForgotten.watch : Watch failedRansAreForgotten where read := restoringConducts [.forgetsFailedRan, .givesNotificationUri]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def deliveryFailuresAreNotified.table : List (Line RestoringDeed RestoringCase) := [(.notifiesDeliveryFailure, [.ranReturnedFailure], []), (.notifiesDeliveryFailure, [.ranNotReachableByAmf], [])]
/-- The AMF notifies the MB-SMF, at the URI received, of a failure that an NG-RAN node returned and of an NG-RAN node to which it cannot send. -/
abbrev deliveryFailuresAreNotified : Rule (Conduct RestoringDeed RestoringCase [.notifiesDeliveryFailure]) where
  sources := [⟨"23.527", "8.4.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called deliveryFailuresAreNotified.table = true
  demands x := x.done = true
  respected := ⟨.notifiesDeliveryFailure, [.ranReturnedFailure], true⟩
  broken := ⟨.notifiesDeliveryFailure, [.ranReturnedFailure], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliveryFailuresAreNotified.watch : Watch deliveryFailuresAreNotified where read := restoringConducts [.notifiesDeliveryFailure]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def n3mbPathMayBeRepaired.table : List (Line RestoringDeed RestoringCase) := [(.modifiesBroadcastForPath, [.pathRestorationSupported, .n3mbPathFailureReported, .unicastOverN3mb, .broadcastSession], []), (.updatesMulticastForPath, [.pathRestorationSupported, .n3mbPathFailureReported, .unicastOverN3mb, .multicastSession], []), (.takesDataOfOther5gc, [.pathFailureIndicated, .broadcastSession, .mocnSharing], []), (.givesNewRanTunnel, [.pathFailureIndicated], [])]
/-- When the restoration is supported and the MB-UPF reported the failure of an N3mb path with unicast transport, the MB-SMF may start the modification of a broadcast session, or the update of a multicast session, towards the NG-RAN affected. The NG-RAN may then give a new DL F-TEID or, for a broadcast session with MOCN sharing, take the data of another 5GC, or both. -/
abbrev n3mbPathMayBeRepaired : Rule (Conduct RestoringDeed RestoringCase [.modifiesBroadcastForPath, .updatesMulticastForPath, .takesDataOfOther5gc, .givesNewRanTunnel]) where
  sources := [⟨"23.527", "8.5"⟩, ⟨"23.527", "8.6"⟩]
  strength := .may
  actors := ["MB-SMF", "NG-RAN"]
  applies x := x.called n3mbPathMayBeRepaired.table = true
  demands x := x.done = true
  respected := ⟨.modifiesBroadcastForPath, [.pathRestorationSupported, .n3mbPathFailureReported, .unicastOverN3mb, .broadcastSession], true⟩
  broken := ⟨.modifiesBroadcastForPath, [.pathRestorationSupported, .n3mbPathFailureReported, .unicastOverN3mb, .broadcastSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3mbPathMayBeRepaired.watch : Watch n3mbPathMayBeRepaired where read := restoringConducts [.modifiesBroadcastForPath, .updatesMulticastForPath, .takesDataOfOther5gc, .givesNewRanTunnel]

end FiveG.UserPlane
