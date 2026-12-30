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
def upfReportsRanFailure.table : List (Line RestoringDeed RestoringCase) := [(.reportsRanFailureToSmf, [.ranFailureSeenByEcho], []), (.reportsRanFailureToSmf, [.ranErrorIndicationReceived], []), (.reportsRanFailureToMbSmf, [.ranFailureSeenByEcho, .unicastOverN3mb], []), (.reportsRanFailureToMbSmf, [.ranErrorIndicationReceived, .unicastOverN3mb], [])]
/-- The UPF reports to the SMF the failure of an NG-RAN that Echo messages show, and also when it receives an Error Indication from it; the MB-UPF reports it to the MB-SMF when N3mb uses unicast transport. -/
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

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbsMessagesAreAnswered.table : List (Line RestoringDeed RestoringCase) := [(.answersAmfNotice, [.amfNoticeReceived], []), (.answersMbSmfRequest, [.mbSmfRequestAtAmf], []), (.answersMbsRequest, [.broadcastSetupAsked], []), (.answersMbsRequest, [.pathFailureIndicated], []), (.answersDistributionMessage, [.distributionMessageReceived], []), (.passesDistributionAnswer, [.distributionAnswerAtAmf], [])]
/-- The MB-SMF answers the notifications of the AMF and the distribution messages of the NG-RAN, the AMF answers the requests of the MB-SMF and passes its answer on to the NG-RAN, and the NG-RAN answers the setup of a broadcast MBS session and the modification or update after the failure of the N3mb path. -/
abbrev mbsMessagesAreAnswered : Rule (Conduct RestoringDeed RestoringCase [.answersAmfNotice, .answersMbSmfRequest, .answersMbsRequest, .answersDistributionMessage, .passesDistributionAnswer]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.3.2.4"⟩, ⟨"23.527", "8.3.3"⟩, ⟨"23.527", "8.5"⟩, ⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["MB-SMF", "AMF", "NG-RAN"]
  applies x := x.called mbsMessagesAreAnswered.table = true
  demands x := x.done = true
  respected := ⟨.answersAmfNotice, [.amfNoticeReceived], true⟩
  broken := ⟨.answersAmfNotice, [.amfNoticeReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMessagesAreAnswered.watch : Watch mbsMessagesAreAnswered where read := restoringConducts [.answersAmfNotice, .answersMbSmfRequest, .answersMbsRequest, .answersDistributionMessage, .passesDistributionAnswer]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ranJoinsTheBroadcast.table : List (Line RestoringDeed RestoringCase) := [(.joinsBroadcastDelivery, [.broadcastSetupAsked, .multicastOverN3mb], [])]
/-- With multicast transport over N3mb, the NG-RAN where a broadcast MBS session is set up again joins its delivery. -/
abbrev ranJoinsTheBroadcast : Rule (Conduct RestoringDeed RestoringCase [.joinsBroadcastDelivery]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.2.3"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.called ranJoinsTheBroadcast.table = true
  demands x := x.done = true
  respected := ⟨.joinsBroadcastDelivery, [.broadcastSetupAsked, .multicastOverN3mb], true⟩
  broken := ⟨.joinsBroadcastDelivery, [.broadcastSetupAsked, .multicastOverN3mb], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranJoinsTheBroadcast.watch : Watch ranJoinsTheBroadcast where read := restoringConducts [.joinsBroadcastDelivery]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def affectedUesGetTheSessionBack.table : List (Line RestoringDeed RestoringCase) := [(.continuesActivation, [.affectedUesDerived], [])]
/-- An SMF that worked out which UEs are affected goes on with the activation of the MBS session for them. -/
abbrev affectedUesGetTheSessionBack : Rule (Conduct RestoringDeed RestoringCase [.continuesActivation]) where
  sources := [⟨"23.527", "8.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called affectedUesGetTheSessionBack.table = true
  demands x := x.done = true
  respected := ⟨.continuesActivation, [.affectedUesDerived], true⟩
  broken := ⟨.continuesActivation, [.affectedUesDerived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def affectedUesGetTheSessionBack.watch : Watch affectedUesGetTheSessionBack where read := restoringConducts [.continuesActivation]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def lostTunnelEndsTheDistribution.table : List (Line RestoringDeed RestoringCase) := [(.startsDistributionRelease, [.pathFailureIndicated, .multicastSession, .ranUserPlaneFailed, .noTunnelToGive], [])]
/-- An NG-RAN whose user plane failed, and that cannot allocate a new DL F-TEID for the multicast MBS session, starts a Distribution Release Request. -/
abbrev lostTunnelEndsTheDistribution : Rule (Conduct RestoringDeed RestoringCase [.startsDistributionRelease]) where
  sources := [⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.called lostTunnelEndsTheDistribution.table = true
  demands x := x.done = true
  respected := ⟨.startsDistributionRelease, [.pathFailureIndicated, .multicastSession, .ranUserPlaneFailed, .noTunnelToGive], true⟩
  broken := ⟨.startsDistributionRelease, [.pathFailureIndicated, .multicastSession, .ranUserPlaneFailed, .noTunnelToGive], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostTunnelEndsTheDistribution.watch : Watch lostTunnelEndsTheDistribution where read := restoringConducts [.startsDistributionRelease]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def amfKeepsTheLastContainer.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.amfBroadcastRecord, [.broadcastContainerReceived], [], [.copies .container .containerReceived]), (.amfBroadcastRecord, [.noNgapAsked], [], [.copies .container .containerReceived])]
/-- The AMF stores the last N2 MBS SM container that the MB-SMF sent for the broadcast MBS session, also when it is told that no NGAP message is needed. -/
abbrev amfKeepsTheLastContainer : Rule (Writing RestoringMessage RestoringItem RestoringCase [.amfBroadcastRecord]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called amfKeepsTheLastContainer.table = true
  demands x := x.sent = true ∧ x.fits amfKeepsTheLastContainer.table = true
  respected := ⟨.amfBroadcastRecord, [.broadcastContainerReceived], [(.containerReceived, [243])], [(.container, [243])], true⟩
  broken := ⟨.amfBroadcastRecord, [.broadcastContainerReceived], [(.containerReceived, [243])], [(.container, [244])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfKeepsTheLastContainer.watch : Watch amfKeepsTheLastContainer where read := restoringWritings [.amfBroadcastRecord]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def mbSmfKeepsTheTunnels.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.ranTunnelRecord, [.ranTunnelReceived, .unicastOverN3mb], [], [.copies .ranId .ranConcerned, .copies .dlTunnel .tunnelReceived])]
/-- With unicast transport over N3mb, the MB-SMF stores the ID of each NG-RAN together with the DL F-TEID received from it. -/
abbrev mbSmfKeepsTheTunnels : Rule (Writing RestoringMessage RestoringItem RestoringCase [.ranTunnelRecord]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.3"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called mbSmfKeepsTheTunnels.table = true
  demands x := x.sent = true ∧ x.fits mbSmfKeepsTheTunnels.table = true
  respected := ⟨.ranTunnelRecord, [.ranTunnelReceived, .unicastOverN3mb], [(.ranConcerned, [257]), (.tunnelReceived, [65])], [(.ranId, [257]), (.dlTunnel, [65])], true⟩
  broken := ⟨.ranTunnelRecord, [.ranTunnelReceived, .unicastOverN3mb], [(.ranConcerned, [257]), (.tunnelReceived, [65])], [(.ranId, [258]), (.dlTunnel, [65])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfKeepsTheTunnels.watch : Watch mbSmfKeepsTheTunnels where read := restoringWritings [.ranTunnelRecord]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def createdContextNamesTheRan.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.contextCreated, [.broadcastCreated], [], [.copies .ranId .ranConcerned])]
/-- The response of the AMF to the creation of the broadcast MBS session has the ID of the NG-RAN where it was created. -/
abbrev createdContextNamesTheRan : Rule (Writing RestoringMessage RestoringItem RestoringCase [.contextCreated]) where
  sources := [⟨"23.527", "8.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called createdContextNamesTheRan.table = true ∧ x.sent = true
  demands x := x.fits createdContextNamesTheRan.table = true
  respected := ⟨.contextCreated, [.broadcastCreated], [(.ranConcerned, [257])], [(.ranId, [257])], true⟩
  broken := ⟨.contextCreated, [.broadcastCreated], [(.ranConcerned, [257])], [(.ranId, [258])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdContextNamesTheRan.watch : Watch createdContextNamesTheRan where read := restoringWritings [.contextCreated]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def amfSendsItToTheRans.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.n2ToRan, [.amfRestoresBroadcast, .ranRestarted], [.requestForRans, .multicastRequestAtAmf], [.copies .container .containerStored, .copies .ransAddressed .ranThatRestarted]), (.n2ToRan, [.mbSmfRestoresBroadcast, .requestForRans], [.amfRestoresBroadcast, .multicastRequestAtAmf], [.copies .container .containerReceived, .copies .ransAddressed .ransOfTheRequest]), (.n2ToRan, [.repairsPath, .requestForRans], [.amfRestoresBroadcast, .multicastRequestAtAmf], [.copies .container .containerReceived, .copies .ransAddressed .ransOfTheRequest]), (.n2ToRan, [.multicastRequestAtAmf, .ransNamed], [.noRansNamed, .amfRestoresBroadcast], [.copies .ransAddressed .ransOfTheRequest]), (.n2ToRan, [.multicastRequestAtAmf, .noRansNamed], [.ransNamed, .amfRestoresBroadcast], [.copies .ransAddressed .ransStored])]
/-- An AMF that restores a broadcast MBS session sends the NG-RAN that restarted the last container stored. It sends a container of the MB-SMF to the NG-RAN nodes that the request names. A request for a multicast MBS session goes to those listed in it, and to those that the AMF stored if there is no list. -/
abbrev amfSendsItToTheRans : Rule (Writing RestoringMessage RestoringItem RestoringCase [.n2ToRan]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.4.1.2"⟩, ⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called amfSendsItToTheRans.table = true
  demands x := x.sent = true ∧ x.fits amfSendsItToTheRans.table = true
  respected := ⟨.n2ToRan, [.amfRestoresBroadcast, .ranRestarted], [(.containerStored, [243]), (.ranThatRestarted, [249])], [(.container, [243]), (.ransAddressed, [249])], true⟩
  broken := ⟨.n2ToRan, [.amfRestoresBroadcast, .ranRestarted], [(.containerStored, [243]), (.ranThatRestarted, [249])], [(.container, [244]), (.ransAddressed, [249])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSendsItToTheRans.watch : Watch amfSendsItToTheRans where read := restoringWritings [.n2ToRan]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ranGivesItsTunnel.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.ranSetupAnswer, [.broadcastSetupAsked, .unicastOverN3mb], [], [.copies .dlTunnel .tunnelAllocated])]
/-- With unicast transport over N3mb, the response of the NG-RAN to the setup has the DL F-TEID at which it receives the data. -/
abbrev ranGivesItsTunnel : Rule (Writing RestoringMessage RestoringItem RestoringCase [.ranSetupAnswer]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.2.3"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.called ranGivesItsTunnel.table = true
  demands x := x.sent = true ∧ x.fits ranGivesItsTunnel.table = true
  respected := ⟨.ranSetupAnswer, [.broadcastSetupAsked, .unicastOverN3mb], [(.tunnelAllocated, [65])], [(.dlTunnel, [65])], true⟩
  broken := ⟨.ranSetupAnswer, [.broadcastSetupAsked, .unicastOverN3mb], [(.tunnelAllocated, [65])], [(.dlTunnel, [66])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranGivesItsTunnel.watch : Watch ranGivesItsTunnel where read := restoringWritings [.ranSetupAnswer]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def mbSmfGetsTheContainer.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.containerToMbSmf, [.amfRestoresBroadcast, .containerFromRan], [], [.copies .container .containerReceived, .copies .ranId .ranConcerned]), (.containerToMbSmf, [.mbSmfRestoresBroadcast, .containerFromRan], [], [.copies .container .containerReceived]), (.containerToMbSmf, [.repairsPath, .containerFromRan], [], [.copies .container .containerReceived])]
/-- The AMF passes the N2 container of an NG-RAN to the MB-SMF; when it restores the broadcast MBS session itself, together with the ID of this NG-RAN. -/
abbrev mbSmfGetsTheContainer : Rule (Writing RestoringMessage RestoringItem RestoringCase [.containerToMbSmf]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called mbSmfGetsTheContainer.table = true
  demands x := x.sent = true ∧ x.fits mbSmfGetsTheContainer.table = true
  respected := ⟨.containerToMbSmf, [.amfRestoresBroadcast, .containerFromRan], [(.containerReceived, [243]), (.ranConcerned, [257])], [(.container, [243]), (.ranId, [257])], true⟩
  broken := ⟨.containerToMbSmf, [.amfRestoresBroadcast, .containerFromRan], [(.containerReceived, [243]), (.ranConcerned, [257])], [(.container, [244]), (.ranId, [257])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfGetsTheContainer.watch : Watch mbSmfGetsTheContainer where read := restoringWritings [.containerToMbSmf]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def distributionFollowsTheTunnel.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.tunnelSwitch, [.amfRestoresBroadcast, .newRanTunnelReceived], [.tunnelOfOtherRans], [.copies .tunnelAdded .tunnelReceived, .copies .tunnelTakenAway .earlierTunnel]), (.tunnelSwitch, [.amfRestoresBroadcast, .newRanTunnelReceived, .tunnelOfOtherRans], [.mbSmfHandlesSharedTunnels], [.copies .tunnelAdded .tunnelReceived, .copies .tunnelTakenAway .earlierTunnel]), (.tunnelSwitch, [.newDistributionSetup, .oldTunnelStillThere], [], [.copies .tunnelAdded .tunnelReceived, .copies .tunnelTakenAway .earlierTunnel]), (.tunnelSwitch, [.repairsPath, .newRanTunnelReceived], [], [.copies .tunnelAdded .tunnelReceived, .copies .tunnelTakenAway .earlierTunnel])]
/-- When an NG-RAN gives a new DL F-TEID, after its restart or the failure of the N3mb path, the MB-SMF has the MB-UPF send to this one and no longer to the earlier one. After a restore by the AMF, this is left out when the MB-SMF handles shared terminations and the F-TEID belongs to other NG-RAN nodes. -/
abbrev distributionFollowsTheTunnel : Rule (Writing RestoringMessage RestoringItem RestoringCase [.tunnelSwitch]) where
  sources := [⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.4"⟩, ⟨"23.527", "8.5"⟩, ⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called distributionFollowsTheTunnel.table = true
  demands x := x.sent = true ∧ x.fits distributionFollowsTheTunnel.table = true
  respected := ⟨.tunnelSwitch, [.amfRestoresBroadcast, .newRanTunnelReceived], [(.tunnelReceived, [261]), (.earlierTunnel, [265])], [(.tunnelAdded, [261]), (.tunnelTakenAway, [265])], true⟩
  broken := ⟨.tunnelSwitch, [.amfRestoresBroadcast, .newRanTunnelReceived], [(.tunnelReceived, [261]), (.earlierTunnel, [265])], [(.tunnelAdded, [262]), (.tunnelTakenAway, [265])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def distributionFollowsTheTunnel.watch : Watch distributionFollowsTheTunnel where read := restoringWritings [.tunnelSwitch]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def restartedRanTunnelIsProvisioned.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.tunnelProvision, [.mbSmfRestoresBroadcast, .newRanTunnelReceived], [], [.copies .tunnelAdded .tunnelReceived])]
/-- In a restoration by the MB-SMF, it is the DL F-TEID received that this one provisions in the MB-UPF. -/
abbrev restartedRanTunnelIsProvisioned : Rule (Writing RestoringMessage RestoringItem RestoringCase [.tunnelProvision]) where
  sources := [⟨"23.527", "8.3.2.3"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called restartedRanTunnelIsProvisioned.table = true
  demands x := x.sent = true ∧ x.fits restartedRanTunnelIsProvisioned.table = true
  respected := ⟨.tunnelProvision, [.mbSmfRestoresBroadcast, .newRanTunnelReceived], [(.tunnelReceived, [261])], [(.tunnelAdded, [261])], true⟩
  broken := ⟨.tunnelProvision, [.mbSmfRestoresBroadcast, .newRanTunnelReceived], [(.tunnelReceived, [261])], [(.tunnelAdded, [262])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartedRanTunnelIsProvisioned.watch : Watch restartedRanTunnelIsProvisioned where read := restoringWritings [.tunnelProvision]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def failedRanTunnelIsRemoved.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.tunnelRemoval, [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb], [], [.copies .tunnelTakenAway .earlierTunnel]), (.tunnelRemoval, [.broadcastInFailedRan, .ranFailedForGood, .unicastOverN3mb, .toldByMbUpf], [], [.copies .tunnelTakenAway .earlierTunnel]), (.tunnelRemoval, [.broadcastInFailedRan, .ranFailedForGood, .unicastOverN3mb, .toldByAmf], [.tunnelOfOtherRans], [.copies .tunnelTakenAway .earlierTunnel]), (.tunnelRemoval, [.broadcastInFailedRan, .ranFailedForGood, .unicastOverN3mb, .toldByAmf], [.mbSmfHandlesSharedTunnels], [.copies .tunnelTakenAway .earlierTunnel]), (.tunnelRemoval, [.activeInFailedRan, .ranFailureReported, .unicastOverN3mb], [.tunnelAlreadyRemoved], [.copies .tunnelTakenAway .earlierTunnel]), (.tunnelRemoval, [.releaseOfDistribution], [], [.copies .tunnelTakenAway .earlierTunnel])]
/-- With unicast transport over N3mb, the MB-SMF has the MB-UPF remove the DL F-TEID of an NG-RAN that failed: in its restoration of a broadcast MBS session; after a failure without restart, except that it may leave out this step when the AMF told of it and other NG-RAN nodes share the F-TEID; for a multicast MBS session, unless the MB-UPF has done it by itself. After a Distribution Release Request, the MB-UPF stops to send there. -/
abbrev failedRanTunnelIsRemoved : Rule (Writing RestoringMessage RestoringItem RestoringCase [.tunnelRemoval]) where
  sources := [⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.3.3"⟩, ⟨"23.527", "8.3.4"⟩, ⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called failedRanTunnelIsRemoved.table = true
  demands x := x.sent = true ∧ x.fits failedRanTunnelIsRemoved.table = true
  respected := ⟨.tunnelRemoval, [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb], [(.earlierTunnel, [265])], [(.tunnelTakenAway, [265])], true⟩
  broken := ⟨.tunnelRemoval, [.mbSmfRestoresBroadcast, .ranEventNotified, .unicastOverN3mb], [(.earlierTunnel, [265])], [(.tunnelTakenAway, [266])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRanTunnelIsRemoved.watch : Watch failedRanTunnelIsRemoved where read := restoringWritings [.tunnelRemoval]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def smfStopsAndBuffers.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.individualRemoval, [.activeInFailedRan, .ranFailureReported], [.tunnelAlreadyRemoved], [.copies .tunnelTakenAway .earlierTunnel, .has .bufferingMark])]
/-- For the individual delivery of a multicast MBS session, the SMF has the UPF remove the DL F-TEID of the NG-RAN that failed and buffer the data, unless the UPF has removed the F-TEID by itself after a restart. -/
abbrev smfStopsAndBuffers : Rule (Writing RestoringMessage RestoringItem RestoringCase [.individualRemoval]) where
  sources := [⟨"23.527", "8.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfStopsAndBuffers.table = true
  demands x := x.sent = true ∧ x.fits smfStopsAndBuffers.table = true
  respected := ⟨.individualRemoval, [.activeInFailedRan, .ranFailureReported], [(.earlierTunnel, [265])], [(.tunnelTakenAway, [265]), (.bufferingMark, [1])], true⟩
  broken := ⟨.individualRemoval, [.activeInFailedRan, .ranFailureReported], [(.earlierTunnel, [265])], [(.tunnelTakenAway, [266]), (.bufferingMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfStopsAndBuffers.watch : Watch smfStopsAndBuffers where read := restoringWritings [.individualRemoval]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ranEventIsDescribed.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.ranEventNotice, [.broadcastInFailedRan, .ranRestarted], [.ranFailedForGood, .ranJoinsService], [.copies .mbsSessionId .mbsSession, .copies .ranId .ranConcerned, .has .restartMark, .lacks .noRestartMark, .lacks .newRanMark]), (.ranEventNotice, [.broadcastInFailedRan, .ranFailedForGood], [.ranRestarted, .ranJoinsService], [.copies .mbsSessionId .mbsSession, .copies .ranId .ranConcerned, .has .noRestartMark, .lacks .restartMark, .lacks .newRanMark]), (.ranEventNotice, [.ranJoinsService], [.ranRestarted, .ranFailedForGood], [.copies .mbsSessionId .mbsSession, .copies .ranId .ranConcerned, .has .newRanMark, .lacks .restartMark, .lacks .noRestartMark])]
/-- The notification of the AMF has the MBS Session ID, the ID of the NG-RAN, and which event it is: a restart, a failure without restart, or a new NG-RAN. -/
abbrev ranEventIsDescribed : Rule (Writing RestoringMessage RestoringItem RestoringCase [.ranEventNotice]) where
  sources := [⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called ranEventIsDescribed.table = true
  demands x := x.sent = true ∧ x.fits ranEventIsDescribed.table = true
  respected := ⟨.ranEventNotice, [.broadcastInFailedRan, .ranRestarted], [(.mbsSession, [271]), (.ranConcerned, [257])], [(.mbsSessionId, [271]), (.ranId, [257]), (.restartMark, [1])], true⟩
  broken := ⟨.ranEventNotice, [.broadcastInFailedRan, .ranRestarted], [(.mbsSession, [271]), (.ranConcerned, [257])], [(.mbsSessionId, [272]), (.ranId, [257]), (.restartMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranEventIsDescribed.watch : Watch ranEventIsDescribed where read := restoringWritings [.ranEventNotice]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def mbSmfRequestsAreComplete.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.mbSmfRequest, [.mbSmfRestoresBroadcast, .ranEventNotified], [.alternativeAmfChosen, .repairsPath], [.covers .ranId .ranConcerned, .has .container]), (.mbSmfRequest, [.alternativeAmfChosen], [.repairsPath, .mbSmfRestoresBroadcast], [.copies .mbsSessionId .mbsSession, .copies .serviceArea .areaOfTheSession, .has .container, .has .noNgapMark]), (.mbSmfRequest, [.repairsPath], [.alternativeAmfChosen, .mbSmfRestoresBroadcast], [.copies .mbsSessionId .mbsSession, .copies .ranId .ranConcerned, .has .pathFailureMark]), (.mbSmfRequest, [.repairsPath, .multicastSession, .locationDependent], [.alternativeAmfChosen, .mbSmfRestoresBroadcast], [.copies .areaSessionId .areaSession])]
/-- The request of the MB-SMF to the AMF names the NG-RAN of the event with the container to start the session there. To another AMF that is to serve the session, it has the MBS Session ID, the service area, the container and noNgapSignallingInd. After the failure of an N3mb path, it has the MBS Session ID, the NG-RAN at the address that is not reached, the statement that this path failed and, for a multicast MBS session that depends on the location, the Area Session ID. -/
abbrev mbSmfRequestsAreComplete : Rule (Writing RestoringMessage RestoringItem RestoringCase [.mbSmfRequest]) where
  sources := [⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.3.2.4"⟩, ⟨"23.527", "8.5"⟩, ⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called mbSmfRequestsAreComplete.table = true ∧ x.sent = true
  demands x := x.fits mbSmfRequestsAreComplete.table = true
  respected := ⟨.mbSmfRequest, [.mbSmfRestoresBroadcast, .ranEventNotified], [(.ranConcerned, [257, 1257])], [(.ranId, [257, 1257]), (.container, [243])], true⟩
  broken := ⟨.mbSmfRequest, [.mbSmfRestoresBroadcast, .ranEventNotified], [(.ranConcerned, [257, 1257])], [(.ranId, [257, 1258]), (.container, [243])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfRequestsAreComplete.watch : Watch mbSmfRequestsAreComplete where read := restoringWritings [.mbSmfRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def alternativeAmfIsOfTheSet.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.alternativeAmf, [.amfOfBroadcastFailed], [], [.copies .amfSet .formerAmfSet])]
/-- The AMF that takes the place of the one that failed belongs to the same AMF set, whether the set or the MB-SMF chooses it; the MB-SMF knows the set by the Binding Indication or the NF profile of the former AMF. -/
abbrev alternativeAmfIsOfTheSet : Rule (Writing RestoringMessage RestoringItem RestoringCase [.alternativeAmf]) where
  sources := [⟨"23.527", "8.3.2.4"⟩]
  strength := .must
  actors := ["AMF", "MB-SMF"]
  applies x := x.called alternativeAmfIsOfTheSet.table = true ∧ x.sent = true
  demands x := x.fits alternativeAmfIsOfTheSet.table = true
  respected := ⟨.alternativeAmf, [.amfOfBroadcastFailed], [(.formerAmfSet, [287])], [(.amfSet, [287])], true⟩
  broken := ⟨.alternativeAmf, [.amfOfBroadcastFailed], [(.formerAmfSet, [287])], [(.amfSet, [288])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeAmfIsOfTheSet.watch : Watch alternativeAmfIsOfTheSet where read := restoringWritings [.alternativeAmf]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newAmfGetsTheSignalling.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.laterSignalling, [.servingAmfChanged], [], [.copies .recipient .servingAmf])]
/-- The later signalling of the MB-SMF for the broadcast MBS session goes by the AMF that now serves it. -/
abbrev newAmfGetsTheSignalling : Rule (Writing RestoringMessage RestoringItem RestoringCase [.laterSignalling]) where
  sources := [⟨"23.527", "8.3.2.4"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called newAmfGetsTheSignalling.table = true ∧ x.sent = true
  demands x := x.fits newAmfGetsTheSignalling.table = true
  respected := ⟨.laterSignalling, [.servingAmfChanged], [(.servingAmf, [11])], [(.recipient, [11])], true⟩
  broken := ⟨.laterSignalling, [.servingAmfChanged], [(.servingAmf, [11])], [(.recipient, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfGetsTheSignalling.watch : Watch newAmfGetsTheSignalling where read := restoringWritings [.laterSignalling]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def mbSmfKeepsTheRansOfEachAmf.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.deliveryRecord, [.sharedDeliverySetUp], [], [.covers .ranList .ransOfThatAmf])]
/-- The MB-SMF stores, for each AMF, all the NG-RAN nodes that established shared delivery by it. -/
abbrev mbSmfKeepsTheRansOfEachAmf : Rule (Writing RestoringMessage RestoringItem RestoringCase [.deliveryRecord]) where
  sources := [⟨"23.527", "8.4.1.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called mbSmfKeepsTheRansOfEachAmf.table = true
  demands x := x.sent = true ∧ x.fits mbSmfKeepsTheRansOfEachAmf.table = true
  respected := ⟨.deliveryRecord, [.sharedDeliverySetUp], [(.ransOfThatAmf, [293, 1293])], [(.ranList, [293, 1293])], true⟩
  broken := ⟨.deliveryRecord, [.sharedDeliverySetUp], [(.ransOfThatAmf, [293, 1293])], [(.ranList, [293, 1294])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfKeepsTheRansOfEachAmf.watch : Watch mbSmfKeepsTheRansOfEachAmf where read := restoringWritings [.deliveryRecord]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ranListIsThatOfTheAmf.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.multicastRequest, [.listIsGiven], [.requestMetFailedAmf], [.covers .ranList .ransOfThatAmf])]
/-- The list of NG-RAN nodes in a request has all those that established shared delivery by the AMF to which it goes. -/
abbrev ranListIsThatOfTheAmf : Rule (Writing RestoringMessage RestoringItem RestoringCase [.multicastRequest]) where
  sources := [⟨"23.527", "8.4.1.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called ranListIsThatOfTheAmf.table = true ∧ x.sent = true
  demands x := x.fits ranListIsThatOfTheAmf.table = true
  respected := ⟨.multicastRequest, [.listIsGiven], [(.ransOfThatAmf, [293, 1293])], [(.ranList, [293, 1293])], true⟩
  broken := ⟨.multicastRequest, [.listIsGiven], [(.ransOfThatAmf, [293, 1293])], [(.ranList, [293, 1294])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranListIsThatOfTheAmf.watch : Watch ranListIsThatOfTheAmf where read := restoringWritings [.multicastRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def anotherAmfOfTheSetIsAsked.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.multicastRequest, [.requestMetFailedAmf], [.listIsGiven], [.covers .ranList .ransOfThatAmf, .copies .amfSet .formerAmfSet])]
/-- When the AMF to which it sent the request is no longer available, the MB-SMF sends one to another AMF of the same set, with the list of the NG-RAN nodes that had established shared delivery by the AMF that failed. -/
abbrev anotherAmfOfTheSetIsAsked : Rule (Writing RestoringMessage RestoringItem RestoringCase [.multicastRequest]) where
  sources := [⟨"23.527", "8.4.1.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called anotherAmfOfTheSetIsAsked.table = true
  demands x := x.sent = true ∧ x.fits anotherAmfOfTheSetIsAsked.table = true
  respected := ⟨.multicastRequest, [.requestMetFailedAmf], [(.ransOfThatAmf, [293, 1293]), (.formerAmfSet, [287])], [(.ranList, [293, 1293]), (.amfSet, [287])], true⟩
  broken := ⟨.multicastRequest, [.requestMetFailedAmf], [(.ransOfThatAmf, [293, 1293]), (.formerAmfSet, [287])], [(.ranList, [293, 1294]), (.amfSet, [287])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anotherAmfOfTheSetIsAsked.watch : Watch anotherAmfOfTheSetIsAsked where read := restoringWritings [.multicastRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def failureNoticeGoesToTheUri.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.failureNotice, [.ranReturnedFailure], [], [.copies .recipient .notificationUriReceived]), (.failureNotice, [.ranNotReachableByAmf], [], [.copies .recipient .notificationUriReceived])]
/-- The notification of a failure goes to the notification URI received in the request. -/
abbrev failureNoticeGoesToTheUri : Rule (Writing RestoringMessage RestoringItem RestoringCase [.failureNotice]) where
  sources := [⟨"23.527", "8.4.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called failureNoticeGoesToTheUri.table = true
  demands x := x.sent = true ∧ x.fits failureNoticeGoesToTheUri.table = true
  respected := ⟨.failureNotice, [.ranReturnedFailure], [(.notificationUriReceived, [11])], [(.recipient, [11])], true⟩
  broken := ⟨.failureNotice, [.ranReturnedFailure], [(.notificationUriReceived, [11])], [(.recipient, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoticeGoesToTheUri.watch : Watch failureNoticeGoesToTheUri where read := restoringWritings [.failureNotice]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newTunnelIsSetUp.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.distributionSetup, [.pathFailureIndicated, .multicastSession, .ranAllocatedTunnel], [], [.copies .dlTunnel .tunnelAllocated])]
/-- An NG-RAN that allocated a new DL F-TEID for a multicast MBS session gives it in a Distribution Setup Request. -/
abbrev newTunnelIsSetUp : Rule (Writing RestoringMessage RestoringItem RestoringCase [.distributionSetup]) where
  sources := [⟨"23.527", "8.6"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.called newTunnelIsSetUp.table = true
  demands x := x.sent = true ∧ x.fits newTunnelIsSetUp.table = true
  respected := ⟨.distributionSetup, [.pathFailureIndicated, .multicastSession, .ranAllocatedTunnel], [(.tunnelAllocated, [65])], [(.dlTunnel, [65])], true⟩
  broken := ⟨.distributionSetup, [.pathFailureIndicated, .multicastSession, .ranAllocatedTunnel], [(.tunnelAllocated, [65])], [(.dlTunnel, [66])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTunnelIsSetUp.watch : Watch newTunnelIsSetUp where read := restoringWritings [.distributionSetup]

end FiveG.UserPlane
