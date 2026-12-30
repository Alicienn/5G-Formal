import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 4: restoration over N4 after a failure or restart of a UPF or an SMF, SMF sets, path failure and partial failure. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def heartbeatsDetectFailures.table : List (Line RestoringDeed RestoringCase) := [(.probesByHeartbeat, [.peerOverPfcp], [])]
/-- The SMF and the UPF, and the MB-SMF and the MB-UPF, detect the failure or restart of the PFCP entity of the other with Heartbeat messages, as TS 23.007 says. -/
abbrev heartbeatsDetectFailures : Rule (Conduct RestoringDeed RestoringCase [.probesByHeartbeat]) where
  sources := [⟨"23.527", "4.2"⟩, ⟨"23.527", "8.1A"⟩]
  strength := .must
  actors := ["SMF", "UPF", "MB-SMF", "MB-UPF"]
  applies x := x.called heartbeatsDetectFailures.table = true
  demands x := x.done = true
  respected := ⟨.probesByHeartbeat, [.peerOverPfcp], true⟩
  broken := ⟨.probesByHeartbeat, [.peerOverPfcp], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartbeatsDetectFailures.watch : Watch heartbeatsDetectFailures where read := restoringConducts [.probesByHeartbeat]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def failedNodeMayLoseContexts.table : List (Line RestoringDeed RestoringCase) := [(.forgetsAffectedContexts, [.ownFailure], [])]
/-- When a UPF or an SMF fails, the associations and session contexts affected may be deleted. -/
abbrev failedNodeMayLoseContexts : Rule (Conduct RestoringDeed RestoringCase [.forgetsAffectedContexts]) where
  sources := [⟨"23.527", "4.3.1"⟩, ⟨"23.527", "4.4.1"⟩]
  strength := .may
  actors := ["UPF", "SMF"]
  applies x := x.called failedNodeMayLoseContexts.table = true
  demands x := x.done = true
  respected := ⟨.forgetsAffectedContexts, [.ownFailure], true⟩
  broken := ⟨.forgetsAffectedContexts, [.ownFailure], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNodeMayLoseContexts.watch : Watch failedNodeMayLoseContexts where read := restoringConducts [.forgetsAffectedContexts]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oldAddressesAreNotReusedAtOnce.table : List (Line RestoringDeed RestoringCase) := [(.reassignsOldFteid, [.justRestarted, .fteidsAllocatedByUpf], []), (.reassignsOldUeAddress, [.justRestarted, .ueAddressesAllocatedByUpf], [])]
/-- After its restart, a UPF that allocates F-TEIDs or UE IP addresses does not use those of before again at once. -/
abbrev oldAddressesAreNotReusedAtOnce : Rule (Conduct RestoringDeed RestoringCase [.reassignsOldFteid, .reassignsOldUeAddress]) where
  sources := [⟨"23.527", "4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called oldAddressesAreNotReusedAtOnce.table = true
  demands x := x.done = false
  respected := ⟨.reassignsOldFteid, [.justRestarted, .fteidsAllocatedByUpf], false⟩
  broken := ⟨.reassignsOldFteid, [.justRestarted, .fteidsAllocatedByUpf], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAddressesAreNotReusedAtOnce.watch : Watch oldAddressesAreNotReusedAtOnce where read := restoringConducts [.reassignsOldFteid, .reassignsOldUeAddress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfShouldNotReuseFteidsAtOnce.table : List (Line RestoringDeed RestoringCase) := [(.reassignsOldFteid, [.justRestarted, .fteidsAllocatedBySmf], [])]
/-- After its restart, an SMF that allocates F-TEIDs does not use those of before again at once, as far as it can. -/
abbrev smfShouldNotReuseFteidsAtOnce : Rule (Conduct RestoringDeed RestoringCase [.reassignsOldFteid]) where
  sources := [⟨"23.527", "4.4.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.called smfShouldNotReuseFteidsAtOnce.table = true
  demands x := x.done = false
  respected := ⟨.reassignsOldFteid, [.justRestarted, .fteidsAllocatedBySmf], false⟩
  broken := ⟨.reassignsOldFteid, [.justRestarted, .fteidsAllocatedBySmf], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfShouldNotReuseFteidsAtOnce.watch : Watch smfShouldNotReuseFteidsAtOnce where read := restoringConducts [.reassignsOldFteid]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def noErrorIndicationSoonAfterRestart.table : List (Line RestoringDeed RestoringCase) := [(.sendsErrorIndicationForNoPdr, [.pduMatchesNoPdr, .silentPeriodAfterRestart], [])]
/-- For a configurable period after its restart, a PSA or Intermediate UPF sends no Error Indication for a G-PDU that matches no PDR. -/
abbrev noErrorIndicationSoonAfterRestart : Rule (Conduct RestoringDeed RestoringCase [.sendsErrorIndicationForNoPdr]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called noErrorIndicationSoonAfterRestart.table = true
  demands x := x.done = false
  respected := ⟨.sendsErrorIndicationForNoPdr, [.pduMatchesNoPdr, .silentPeriodAfterRestart], false⟩
  broken := ⟨.sendsErrorIndicationForNoPdr, [.pduMatchesNoPdr, .silentPeriodAfterRestart], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noErrorIndicationSoonAfterRestart.watch : Watch noErrorIndicationSoonAfterRestart where read := restoringConducts [.sendsErrorIndicationForNoPdr]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def unmatchedPduIsDiscarded.table : List (Line RestoringDeed RestoringCase) := [(.discardsPduWithoutPdr, [.pduMatchesNoPdr], []), (.sendsErrorIndicationForNoPdr, [.pduMatchesNoPdr], [.silentPeriodAfterRestart])]
/-- The UPF discards a GTP-U packet that matches no PDR and returns an Error Indication to the node that sent it; the Error Indication not in the period after its own restart in which 4.3.2 and 4.3.4 forbid it. -/
abbrev unmatchedPduIsDiscarded : Rule (Conduct RestoringDeed RestoringCase [.discardsPduWithoutPdr, .sendsErrorIndicationForNoPdr]) where
  sources := [⟨"23.527", "4.4.2.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called unmatchedPduIsDiscarded.table = true
  demands x := x.done = true
  respected := ⟨.discardsPduWithoutPdr, [.pduMatchesNoPdr], true⟩
  broken := ⟨.discardsPduWithoutPdr, [.pduMatchesNoPdr], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unmatchedPduIsDiscarded.watch : Watch unmatchedPduIsDiscarded where read := restoringConducts [.discardsPduWithoutPdr, .sendsErrorIndicationForNoPdr]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restartIsToldInHeartbeats.table : List (Line RestoringDeed RestoringCase) := [(.givesStartTimeInHeartbeats, [.justRestarted], [])]
/-- During or right after its restart, the UPF, the SMF or the MB-UPF gives its own Recovery Time Stamp in all its Heartbeat Requests and Responses. -/
abbrev restartIsToldInHeartbeats : Rule (Conduct RestoringDeed RestoringCase [.givesStartTimeInHeartbeats]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.4.2.1"⟩, ⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["UPF", "SMF", "MB-UPF"]
  applies x := x.called restartIsToldInHeartbeats.table = true
  demands x := x.done = true
  respected := ⟨.givesStartTimeInHeartbeats, [.justRestarted], true⟩
  broken := ⟨.givesStartTimeInHeartbeats, [.justRestarted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartIsToldInHeartbeats.watch : Watch restartIsToldInHeartbeats where read := restoringConducts [.givesStartTimeInHeartbeats]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfOfASetKeepsItsStartTime.table : List (Line RestoringDeed RestoringCase) := [(.changesItsStartTime, [.smfOfSetRestarted, .setProceduresUsed], [])]
/-- An SMF of a set that restarts, with the MPAS or SSET procedure, does not change the Recovery Time Stamp of its Heartbeat messages. -/
abbrev smfOfASetKeepsItsStartTime : Rule (Conduct RestoringDeed RestoringCase [.changesItsStartTime]) where
  sources := [⟨"23.527", "4.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfOfASetKeepsItsStartTime.table = true
  demands x := x.done = false
  respected := ⟨.changesItsStartTime, [.smfOfSetRestarted, .setProceduresUsed], false⟩
  broken := ⟨.changesItsStartTime, [.smfOfSetRestarted, .setProceduresUsed], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfOfASetKeepsItsStartTime.watch : Watch smfOfASetKeepsItsStartTime where read := restoringConducts [.changesItsStartTime]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sessionRestorationMayStart.table : List (Line RestoringDeed RestoringCase) := [(.startsRestoringSessions, [.associationIsBack], []), (.restoresProactively, [.associationIsBack, .intermediateUpfRestarted, .proactiveSupported], [])]
/-- Right after the association with a UPF that restarted is back, the SMF may start to restore PFCP sessions; with an Intermediate UPF, an SMF that supports the proactive way may establish them again without waiting for traffic. -/
abbrev sessionRestorationMayStart : Rule (Conduct RestoringDeed RestoringCase [.startsRestoringSessions, .restoresProactively]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called sessionRestorationMayStart.table = true
  demands x := x.done = true
  respected := ⟨.startsRestoringSessions, [.associationIsBack], true⟩
  broken := ⟨.startsRestoringSessions, [.associationIsBack], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRestorationMayStart.watch : Watch sessionRestorationMayStart where read := restoringConducts [.startsRestoringSessions, .restoresProactively]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restorationShouldBeOrdered.table : List (Line RestoringDeed RestoringCase) := [(.ordersSessionsByPolicy, [.restoringPfcpSessions], []), (.limitsRestorationLoad, [.restoringPfcpSessions], [])]
/-- The SMF restores the PFCP sessions by the priorities of the operator's policy, and controls the load that this puts on the UPF. -/
abbrev restorationShouldBeOrdered : Rule (Conduct RestoringDeed RestoringCase [.ordersSessionsByPolicy, .limitsRestorationLoad]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.called restorationShouldBeOrdered.table = true
  demands x := x.done = true
  respected := ⟨.ordersSessionsByPolicy, [.restoringPfcpSessions], true⟩
  broken := ⟨.ordersSessionsByPolicy, [.restoringPfcpSessions], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationShouldBeOrdered.watch : Watch restorationShouldBeOrdered where read := restoringConducts [.ordersSessionsByPolicy, .limitsRestorationLoad]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restorationIsIndicated.table : List (Line RestoringDeed RestoringCase) := [(.indicatesRestoration, [.reestablishingASession, .fteidsAllocatedByUpf], []), (.indicatesRestoration, [.reestablishingASession, .ueAddressesAllocatedByUpf], [])]
/-- When the UPF allocates the F-TEIDs or, for a PSA UPF, the UE IP addresses, the SMF that establishes a PFCP session again says in the request that it is a restoration. -/
abbrev restorationIsIndicated : Rule (Conduct RestoringDeed RestoringCase [.indicatesRestoration]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called restorationIsIndicated.table = true
  demands x := x.done = true
  respected := ⟨.indicatesRestoration, [.reestablishingASession, .fteidsAllocatedByUpf], true⟩
  broken := ⟨.indicatesRestoration, [.reestablishingASession, .fteidsAllocatedByUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationIsIndicated.watch : Watch restorationIsIndicated where read := restoringConducts [.indicatesRestoration]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oldResourceIsGivenBack.table : List (Line RestoringDeed RestoringCase) := [(.acceptsTheOldResource, [.restorationAsked, .oldResourceAvailable], []), (.refusesWithRestorationCause, [.restorationAsked, .oldResourceGone], [])]
/-- In a restoration, the UPF accepts the F-TEID or UE IP address, and the MB-UPF the N3mb, N19mb, N6mb or Nmb9 address, that the request asks for, if it can; if this address is no longer available, it rejects the request with the cause for this case. -/
abbrev oldResourceIsGivenBack : Rule (Conduct RestoringDeed RestoringCase [.acceptsTheOldResource, .refusesWithRestorationCause]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩, ⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["UPF", "MB-UPF"]
  applies x := x.called oldResourceIsGivenBack.table = true
  demands x := x.done = true
  respected := ⟨.acceptsTheOldResource, [.restorationAsked, .oldResourceAvailable], true⟩
  broken := ⟨.acceptsTheOldResource, [.restorationAsked, .oldResourceAvailable], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldResourceIsGivenBack.watch : Watch oldResourceIsGivenBack where read := restoringConducts [.acceptsTheOldResource, .refusesWithRestorationCause]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restorationCauseOnlyWithoutResource.table : List (Line RestoringDeed RestoringCase) := [(.refusesWithRestorationCause, [.restorationAsked, .oldResourceAvailable], [.oldResourceGone])]
/-- The node does not reject a restoration with this cause while the address asked for is available. -/
abbrev restorationCauseOnlyWithoutResource : Rule (Conduct RestoringDeed RestoringCase [.refusesWithRestorationCause]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩, ⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["UPF", "MB-UPF"]
  applies x := x.called restorationCauseOnlyWithoutResource.table = true
  demands x := x.done = false
  respected := ⟨.refusesWithRestorationCause, [.restorationAsked, .oldResourceAvailable], false⟩
  broken := ⟨.refusesWithRestorationCause, [.restorationAsked, .oldResourceAvailable], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationCauseOnlyWithoutResource.watch : Watch restorationCauseOnlyWithoutResource where read := restoringConducts [.refusesWithRestorationCause]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def associationIsSetUpAgain.table : List (Line RestoringDeed RestoringCase) := [(.reestablishesAssociation, [.intermediateUpfRestarted], [])]
/-- After the restart of an Intermediate UPF, its PFCP association with the SMF is set up again. -/
abbrev associationIsSetUpAgain : Rule (Conduct RestoringDeed RestoringCase [.reestablishesAssociation]) where
  sources := [⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called associationIsSetUpAgain.table = true
  demands x := x.done = true
  respected := ⟨.reestablishesAssociation, [.intermediateUpfRestarted], true⟩
  broken := ⟨.reestablishesAssociation, [.intermediateUpfRestarted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associationIsSetUpAgain.watch : Watch associationIsSetUpAgain where read := restoringConducts [.reestablishesAssociation]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def reactiveRestorationFollowsTraffic.table : List (Line RestoringDeed RestoringCase) := [(.provisionsWildcardPdr, [.intermediateUpfRestarted, .reactiveSupported], []), (.looksForItsSession, [.gpduOfWildcardTunnel], []), (.reestablishesTheSessionFound, [.gpduOfWildcardTunnel, .activeSessionFound], []), (.answersForMissingSession, [.gpduOfWildcardTunnel, .noActiveSession], []), (.deletesTheGpdu, [.gpduOfWildcardTunnel, .sessionCheckDone], [])]
/-- For the reactive restoration, the SMF gives the Intermediate UPF a wildcarded PDR that brings it the G-PDUs without another PDR. For each, it looks for an active session: if there is one, it establishes the PFCP sessions again; if not, it sends a GTP-U Error Indication for the source through the Intermediate UPF. It deletes the G-PDU after the check. -/
abbrev reactiveRestorationFollowsTraffic : Rule (Conduct RestoringDeed RestoringCase [.provisionsWildcardPdr, .looksForItsSession, .reestablishesTheSessionFound, .answersForMissingSession, .deletesTheGpdu]) where
  sources := [⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called reactiveRestorationFollowsTraffic.table = true
  demands x := x.done = true
  respected := ⟨.provisionsWildcardPdr, [.intermediateUpfRestarted, .reactiveSupported], true⟩
  broken := ⟨.provisionsWildcardPdr, [.intermediateUpfRestarted, .reactiveSupported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactiveRestorationFollowsTraffic.watch : Watch reactiveRestorationFollowsTraffic where read := restoringConducts [.provisionsWildcardPdr, .looksForItsSession, .reestablishesTheSessionFound, .answersForMissingSession, .deletesTheGpdu]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def reactiveAnswerFitsTheCheck.table : List (Line RestoringDeed RestoringCase) := [(.reestablishesTheSessionFound, [.gpduOfWildcardTunnel, .noActiveSession], [.activeSessionFound]), (.answersForMissingSession, [.gpduOfWildcardTunnel, .activeSessionFound], [.noActiveSession])]
/-- The SMF establishes nothing again for a G-PDU without an active session, and makes no Error Indication for one that has a session. -/
abbrev reactiveAnswerFitsTheCheck : Rule (Conduct RestoringDeed RestoringCase [.reestablishesTheSessionFound, .answersForMissingSession]) where
  sources := [⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called reactiveAnswerFitsTheCheck.table = true
  demands x := x.done = false
  respected := ⟨.reestablishesTheSessionFound, [.gpduOfWildcardTunnel, .noActiveSession], false⟩
  broken := ⟨.reestablishesTheSessionFound, [.gpduOfWildcardTunnel, .noActiveSession], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactiveAnswerFitsTheCheck.watch : Watch reactiveAnswerFitsTheCheck where read := restoringConducts [.reestablishesTheSessionFound, .answersForMissingSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfErrorIndicationPassesThrough.table : List (Line RestoringDeed RestoringCase) := [(.forwardsErrorIndicationUnchanged, [.errorIndicationFromTheSmf], [])]
/-- The Intermediate UPF forwards transparently the Error Indication that the SMF made for a G-PDU without a session. -/
abbrev smfErrorIndicationPassesThrough : Rule (Conduct RestoringDeed RestoringCase [.forwardsErrorIndicationUnchanged]) where
  sources := [⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called smfErrorIndicationPassesThrough.table = true
  demands x := x.done = true
  respected := ⟨.forwardsErrorIndicationUnchanged, [.errorIndicationFromTheSmf], true⟩
  broken := ⟨.forwardsErrorIndicationUnchanged, [.errorIndicationFromTheSmf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfErrorIndicationPassesThrough.watch : Watch smfErrorIndicationPassesThrough where read := restoringConducts [.forwardsErrorIndicationUnchanged]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sessionsOfALostSmfAreDeleted.table : List (Line RestoringDeed RestoringCase) := [(.deletesSessionsOfRestartedSmf, [.smfEntityRestarted], []), (.deletesSessionsOfLostSmf, [.smfSilentForTheTime, .setProceduresNotUsed], [.setProceduresUsed]), (.deletesSessionsOfTheSet, [.noSmfOfTheSetResponds, .setProceduresUsed], []), (.deletesTheExcludedSession, [.smfSilentForTheTime, .setProceduresUsed, .sessionIsExcluded], [])]
/-- The UPF deletes the session contexts affected when it detects that the PFCP entity of the SMF restarted; when this entity is not reachable for the time configured and MPAS and SSET are not used; all those of the set when no SMF of the set responds for this time; and, in a restoration within the set, a PFCP session that was excluded from it. -/
abbrev sessionsOfALostSmfAreDeleted : Rule (Conduct RestoringDeed RestoringCase [.deletesSessionsOfRestartedSmf, .deletesSessionsOfLostSmf, .deletesSessionsOfTheSet, .deletesTheExcludedSession]) where
  sources := [⟨"23.527", "4.4.2.1"⟩, ⟨"23.527", "4.4.3.1"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called sessionsOfALostSmfAreDeleted.table = true
  demands x := x.done = true
  respected := ⟨.deletesSessionsOfRestartedSmf, [.smfEntityRestarted], true⟩
  broken := ⟨.deletesSessionsOfRestartedSmf, [.smfEntityRestarted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsOfALostSmfAreDeleted.watch : Watch sessionsOfALostSmfAreDeleted where read := restoringConducts [.deletesSessionsOfRestartedSmf, .deletesSessionsOfLostSmf, .deletesSessionsOfTheSet, .deletesTheExcludedSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def retentionIsAsked.table : List (Line RestoringDeed RestoringCase) := [(.asksToRetainSessions, [.smfOfSetRestarted, .setProceduresUsed, .reestablishingAssociation, .associationExistedForNodeId], [])]
/-- An SMF of a set that restarted with MPAS or SSET asks the UPF to retain all its PFCP sessions when it sets up again an association that existed for the same Node ID. -/
abbrev retentionIsAsked : Rule (Conduct RestoringDeed RestoringCase [.asksToRetainSessions]) where
  sources := [⟨"23.527", "4.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called retentionIsAsked.table = true
  demands x := x.done = true
  respected := ⟨.asksToRetainSessions, [.smfOfSetRestarted, .setProceduresUsed, .reestablishingAssociation, .associationExistedForNodeId], true⟩
  broken := ⟨.asksToRetainSessions, [.smfOfSetRestarted, .setProceduresUsed, .reestablishingAssociation, .associationExistedForNodeId], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retentionIsAsked.watch : Watch retentionIsAsked where read := restoringConducts [.asksToRetainSessions]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def askedSessionsAreRetained.table : List (Line RestoringDeed RestoringCase) := [(.retainsTheSession, [.retentionAsked, .associationExistedForNodeId], [.sessionMovedElsewhere])]
/-- The UPF then keeps the PFCP sessions of the existing association that were not moved to other SMFs of the set. -/
abbrev askedSessionsAreRetained : Rule (Conduct RestoringDeed RestoringCase [.retainsTheSession]) where
  sources := [⟨"23.527", "4.4.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called askedSessionsAreRetained.table = true
  demands x := x.done = true
  respected := ⟨.retainsTheSession, [.retentionAsked, .associationExistedForNodeId], true⟩
  broken := ⟨.retainsTheSession, [.retentionAsked, .associationExistedForNodeId], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def askedSessionsAreRetained.watch : Watch askedSessionsAreRetained where read := restoringConducts [.retainsTheSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sessionsMoveWithinTheSet.table : List (Line RestoringDeed RestoringCase) := [(.movesTheSession, [.setProceduresUsed, .smfSilentForTheTime, .sessionTakesPart], [.sessionIsExcluded, .noSmfOfTheSetResponds]), (.movesTheSession, [.setProceduresUsed, .toldToMoveSessions, .sessionTakesPart], [.sessionIsExcluded, .noSmfOfTheSetResponds])]
/-- With MPAS or SSET, the UPF moves the PFCP sessions of a PFCP entity that does not respond for the time configured, or that an SMF of the set tells it to move, to another PFCP entity of this SMF or of another one, except those excluded from the restoration. -/
abbrev sessionsMoveWithinTheSet : Rule (Conduct RestoringDeed RestoringCase [.movesTheSession]) where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called sessionsMoveWithinTheSet.table = true
  demands x := x.done = true
  respected := ⟨.movesTheSession, [.setProceduresUsed, .smfSilentForTheTime, .sessionTakesPart], true⟩
  broken := ⟨.movesTheSession, [.setProceduresUsed, .smfSilentForTheTime, .sessionTakesPart], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsMoveWithinTheSet.watch : Watch sessionsMoveWithinTheSet where read := restoringConducts [.movesTheSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def excludedSessionsDoNotMove.table : List (Line RestoringDeed RestoringCase) := [(.movesTheSession, [.setProceduresUsed, .sessionIsExcluded], [.sessionTakesPart])]
/-- The UPF does not move a PFCP session that was excluded from the restoration. -/
abbrev excludedSessionsDoNotMove : Rule (Conduct RestoringDeed RestoringCase [.movesTheSession]) where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called excludedSessionsDoNotMove.table = true
  demands x := x.done = false
  respected := ⟨.movesTheSession, [.setProceduresUsed, .sessionIsExcluded], false⟩
  broken := ⟨.movesTheSession, [.setProceduresUsed, .sessionIsExcluded], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedSessionsDoNotMove.watch : Watch excludedSessionsDoNotMove where read := restoringConducts [.movesTheSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfSetMayPrepareAndSteer.table : List (Line RestoringDeed RestoringCase) := [(.givesAlternativeSmfAddresses, [.belongsToSmfSet, .setProceduresUsed], []), (.identifiesTheSessionGroup, [.establishingPfcpSession, .belongsToSmfSet], []), (.excludesFromRestoration, [.establishingPfcpSession, .belongsToSmfSet], []), (.asksToMoveGroups, [.smfOfTheSetFailed, .setProceduresUsed], []), (.redirectsTheReport, [.reportRequestReceived, .setProceduresUsed], [])]
/-- An SMF of a set may give the addresses of alternative PFCP entities with the association, give a PFCP session an FQ-CSID or a Group Id, and exclude it from the restoration. After a failure, SMFs of the set may ask the UPF to move groups of sessions, and one that receives a report may turn the UPF to another one. -/
abbrev smfSetMayPrepareAndSteer : Rule (Conduct RestoringDeed RestoringCase [.givesAlternativeSmfAddresses, .identifiesTheSessionGroup, .excludesFromRestoration, .asksToMoveGroups, .redirectsTheReport]) where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfSetMayPrepareAndSteer.table = true
  demands x := x.done = true
  respected := ⟨.givesAlternativeSmfAddresses, [.belongsToSmfSet, .setProceduresUsed], true⟩
  broken := ⟨.givesAlternativeSmfAddresses, [.belongsToSmfSet, .setProceduresUsed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfSetMayPrepareAndSteer.watch : Watch smfSetMayPrepareAndSteer where read := restoringConducts [.givesAlternativeSmfAddresses, .identifiesTheSessionGroup, .excludesFromRestoration, .asksToMoveGroups, .redirectsTheReport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfMayChooseWhenToMove.table : List (Line RestoringDeed RestoringCase) := [(.reportsOnlyToMove, [.movingSessionToAlternative, .nothingToReport], []), (.reportsWhenItHasAReport, [.movingSessionToAlternative], []), (.reportsForPendingPayload, [.movingSessionToAlternative, .payloadForTheOldSmf], []), (.givesReasonOfTheMove, [.movingSessionToAlternative, .nothingToReport], []), (.givesReasonOfTheMove, [.movingSessionToAlternative, .payloadForTheOldSmf], [])]
/-- The UPF may turn to an alternative SMF at once with a PFCP Session Report Request that reports nothing, or only when it has a report; also when payload came for the old SMF. It may give the reason, when the request has no report or is for such payload. -/
abbrev upfMayChooseWhenToMove : Rule (Conduct RestoringDeed RestoringCase [.reportsOnlyToMove, .reportsWhenItHasAReport, .reportsForPendingPayload, .givesReasonOfTheMove]) where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .may
  actors := ["UPF"]
  applies x := x.called upfMayChooseWhenToMove.table = true
  demands x := x.done = true
  respected := ⟨.reportsOnlyToMove, [.movingSessionToAlternative, .nothingToReport], true⟩
  broken := ⟨.reportsOnlyToMove, [.movingSessionToAlternative, .nothingToReport], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMayChooseWhenToMove.watch : Watch upfMayChooseWhenToMove where read := restoringConducts [.reportsOnlyToMove, .reportsWhenItHasAReport, .reportsForPendingPayload, .givesReasonOfTheMove]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def moveRequestSaysWhatItIs.table : List (Line RestoringDeed RestoringCase) := [(.setsUisr, [.movingSessionToAlternative, .nothingToReport], []), (.setsUisr, [.movingSessionToAlternative, .payloadForTheOldSmf], []), (.saysPayloadIsPending, [.movingSessionToAlternative, .payloadForTheOldSmf], []), (.usesTheNewN4uTunnel, [.n4uTunnelReceived], [])]
/-- A PFCP Session Report Request to an alternative SMF without a report, or because of payload for the old SMF, has the Report Type UISR, and in the second case says that payload is pending. The UPF sends data for the new PFCP entity to the N4-u F-TEID that this gives. -/
abbrev moveRequestSaysWhatItIs : Rule (Conduct RestoringDeed RestoringCase [.setsUisr, .saysPayloadIsPending, .usesTheNewN4uTunnel]) where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called moveRequestSaysWhatItIs.table = true
  demands x := x.done = true
  respected := ⟨.setsUisr, [.movingSessionToAlternative, .nothingToReport], true⟩
  broken := ⟨.setsUisr, [.movingSessionToAlternative, .nothingToReport], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveRequestSaysWhatItIs.watch : Watch moveRequestSaysWhatItIs where read := restoringConducts [.setsUisr, .saysPayloadIsPending, .usesTheNewN4uTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def n4PathFailureIsANodeFailure.table : List (Line RestoringDeed RestoringCase) := [(.treatsAsUpfFailure, [.pathToUpfDown], []), (.treatsAsSmfFailure, [.pathToSmfDown], [])]
/-- When the N4 path is down, the SMF behaves as if the UPF had failed without restart, and the UPF as if the SMF had. -/
abbrev n4PathFailureIsANodeFailure : Rule (Conduct RestoringDeed RestoringCase [.treatsAsUpfFailure, .treatsAsSmfFailure]) where
  sources := [⟨"23.527", "4.5"⟩]
  strength := .should
  actors := ["SMF", "UPF"]
  applies x := x.called n4PathFailureIsANodeFailure.table = true
  demands x := x.done = true
  respected := ⟨.treatsAsUpfFailure, [.pathToUpfDown], true⟩
  broken := ⟨.treatsAsUpfFailure, [.pathToUpfDown], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n4PathFailureIsANodeFailure.watch : Watch n4PathFailureIsANodeFailure where read := restoringConducts [.treatsAsUpfFailure, .treatsAsSmfFailure]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def partialFailureHandlingIsOptional.table : List (Line RestoringDeed RestoringCase) := [(.supportsPartialFailure, [], []), (.assignsFqCsid, [.partialFailureSupported, .establishingPfcpSession], []), (.updatesFqCsid, [.partialFailureSupported, .modifyingPfcpSession], []), (.supportsMovingSessionSets, [], [])]
/-- The SMF and the UPF may support the handling of partial failures; then each may assign an FQ-CSID to a PFCP session when it is established, and update it in a modification. An SMF of a set and the UPF may support moving sets of sessions together. -/
abbrev partialFailureHandlingIsOptional : Rule (Conduct RestoringDeed RestoringCase [.supportsPartialFailure, .assignsFqCsid, .updatesFqCsid, .supportsMovingSessionSets]) where
  sources := [⟨"23.527", "4.6.1"⟩, ⟨"23.527", "4.6.2"⟩, ⟨"23.527", "4.7.1"⟩]
  strength := .may
  actors := ["SMF", "UPF"]
  applies x := x.called partialFailureHandlingIsOptional.table = true
  demands x := x.done = true
  respected := ⟨.supportsPartialFailure, [], true⟩
  broken := ⟨.supportsPartialFailure, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialFailureHandlingIsOptional.watch : Watch partialFailureHandlingIsOptional where read := restoringConducts [.supportsPartialFailure, .assignsFqCsid, .updatesFqCsid, .supportsMovingSessionSets]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def csidsAreManaged.table : List (Line RestoringDeed RestoringCase) := [(.namesSessionsByCsid, [.partialFailureSupported, .givingFqCsid], []), (.mapsCsidToResources, [.partialFailureSupported], []), (.signalsFailedCsids, [.partialFailureSupported, .resourcesFailed], []), (.storesPeerFqCsid, [.partialFailureSupported, .fqCsidReceived], [])]
/-- A node that supports partial failures uses a CSID for a set of its PFCP sessions, maps each CSID to its resources, tells its peers the FQ-CSIDs of resources that fail, and stores the FQ-CSID received for a session. -/
abbrev csidsAreManaged : Rule (Conduct RestoringDeed RestoringCase [.namesSessionsByCsid, .mapsCsidToResources, .signalsFailedCsids, .storesPeerFqCsid]) where
  sources := [⟨"23.527", "4.6.1"⟩, ⟨"23.527", "4.6.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called csidsAreManaged.table = true
  demands x := x.done = true
  respected := ⟨.namesSessionsByCsid, [.partialFailureSupported, .givingFqCsid], true⟩
  broken := ⟨.namesSessionsByCsid, [.partialFailureSupported, .givingFqCsid], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csidsAreManaged.watch : Watch csidsAreManaged where read := restoringConducts [.namesSessionsByCsid, .mapsCsidToResources, .signalsFailedCsids, .storesPeerFqCsid]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oneFqCsidWithOneCsid.table : List (Line RestoringDeed RestoringCase) := [(.assignsSeveralFqCsids, [.partialFailureSupported], []), (.givesOtherThanOneCsid, [.partialFailureSupported, .givingFqCsid], [])]
/-- A node assigns at most one FQ-CSID to a PFCP session, and an FQ-CSID has exactly one CSID. -/
abbrev oneFqCsidWithOneCsid : Rule (Conduct RestoringDeed RestoringCase [.assignsSeveralFqCsids, .givesOtherThanOneCsid]) where
  sources := [⟨"23.527", "4.6.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called oneFqCsidWithOneCsid.table = true
  demands x := x.done = false
  respected := ⟨.assignsSeveralFqCsids, [.partialFailureSupported], false⟩
  broken := ⟨.assignsSeveralFqCsids, [.partialFailureSupported], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneFqCsidWithOneCsid.watch : Watch oneFqCsidWithOneCsid where read := restoringConducts [.assignsSeveralFqCsids, .givesOtherThanOneCsid]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def partialFailureIsReported.table : List (Line RestoringDeed RestoringCase) := [(.sendsSetDeletion, [.partialFailureFound, .peerKnownToSupport], []), (.findsSessionsOfCsids, [.setDeletionReceived], []), (.restoresAsAfterFailure, [.setDeletionReceived], [])]
/-- A node that finds a partial failure in itself sends a PFCP Session Set Deletion Request with all the CSIDs of what failed to each peer known to support this. The peer finds the PFCP sessions concerned and goes on as after a failure of the node. -/
abbrev partialFailureIsReported : Rule (Conduct RestoringDeed RestoringCase [.sendsSetDeletion, .findsSessionsOfCsids, .restoresAsAfterFailure]) where
  sources := [⟨"23.527", "4.6.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called partialFailureIsReported.table = true
  demands x := x.done = true
  respected := ⟨.sendsSetDeletion, [.partialFailureFound, .peerKnownToSupport], true⟩
  broken := ⟨.sendsSetDeletion, [.partialFailureFound, .peerKnownToSupport], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialFailureIsReported.watch : Watch partialFailureIsReported where read := restoringConducts [.sendsSetDeletion, .findsSessionsOfCsids, .restoresAsAfterFailure]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def setDeletionNeedsASupportingPeer.table : List (Line RestoringDeed RestoringCase) := [(.sendsSetDeletion, [.partialFailureFound, .peerNotKnownToSupport], [.peerKnownToSupport])]
/-- It does not send this request to a peer that it does not know to support partial failures. -/
abbrev setDeletionNeedsASupportingPeer : Rule (Conduct RestoringDeed RestoringCase [.sendsSetDeletion]) where
  sources := [⟨"23.527", "4.6.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called setDeletionNeedsASupportingPeer.table = true
  demands x := x.done = false
  respected := ⟨.sendsSetDeletion, [.partialFailureFound, .peerNotKnownToSupport], false⟩
  broken := ⟨.sendsSetDeletion, [.partialFailureFound, .peerNotKnownToSupport], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setDeletionNeedsASupportingPeer.watch : Watch setDeletionNeedsASupportingPeer where read := restoringConducts [.sendsSetDeletion]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def groupsMayBeFormed.table : List (Line RestoringDeed RestoringCase) := [(.allocatesGroupId, [.belongsToSmfSet, .establishingPfcpSession], []), (.updatesGroupId, [.belongsToSmfSet, .modifyingPfcpSession], []), (.assignsFqCsid, [.belongsToSmfSet, .partialFailureSupported, .establishingPfcpSession], []), (.startsRestorationOfTheGroup, [.belongsToSmfSet, .groupFailure], [])]
/-- An SMF of a set may allocate a Group Id to a PFCP session when it establishes it and update it later, or assign it an FQ-CSID if partial failures are supported; and may start the restoration of all the sessions of such a group after a failure. -/
abbrev groupsMayBeFormed : Rule (Conduct RestoringDeed RestoringCase [.allocatesGroupId, .updatesGroupId, .assignsFqCsid, .startsRestorationOfTheGroup]) where
  sources := [⟨"23.527", "4.7.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called groupsMayBeFormed.table = true
  demands x := x.done = true
  respected := ⟨.allocatesGroupId, [.belongsToSmfSet, .establishingPfcpSession], true⟩
  broken := ⟨.allocatesGroupId, [.belongsToSmfSet, .establishingPfcpSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupsMayBeFormed.watch : Watch groupsMayBeFormed where read := restoringConducts [.allocatesGroupId, .updatesGroupId, .assignsFqCsid, .startsRestorationOfTheGroup]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newSessionsAreNotRestorations.table : List (Line RestoringDeed RestoringCase) := [(.indicatesRestoration, [.establishingPfcpSession, .newPfcpSession], [.reestablishingASession])]
/-- The SMF gives no restoration indication for a PFCP session that did not exist before: the indication says that an existing one is restored. -/
abbrev newSessionsAreNotRestorations : Rule (Conduct RestoringDeed RestoringCase [.indicatesRestoration]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called newSessionsAreNotRestorations.table = true
  demands x := x.done = false
  respected := ⟨.indicatesRestoration, [.establishingPfcpSession, .newPfcpSession], false⟩
  broken := ⟨.indicatesRestoration, [.establishingPfcpSession, .newPfcpSession], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSessionsAreNotRestorations.watch : Watch newSessionsAreNotRestorations where read := restoringConducts [.indicatesRestoration]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def smfErrorIndicationGoesToTheSource.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.smfErrorIndication, [.gpduOfWildcardTunnel, .noActiveSession], [.activeSessionFound], [.copies .targetAddress .sourceOfGpdu, .copies .recipient .intermediateUpf])]
/-- The Error Indication for a G-PDU without an active session has the source IP address of this G-PDU as destination address, and the SMF sends it to the Intermediate UPF. -/
abbrev smfErrorIndicationGoesToTheSource : Rule (Writing RestoringMessage RestoringItem RestoringCase [.smfErrorIndication]) where
  sources := [⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfErrorIndicationGoesToTheSource.table = true
  demands x := x.sent = true ∧ x.fits smfErrorIndicationGoesToTheSource.table = true
  respected := ⟨.smfErrorIndication, [.gpduOfWildcardTunnel, .noActiveSession], [(.sourceOfGpdu, [13]), (.intermediateUpf, [11])], [(.targetAddress, [13]), (.recipient, [11])], true⟩
  broken := ⟨.smfErrorIndication, [.gpduOfWildcardTunnel, .noActiveSession], [(.sourceOfGpdu, [13]), (.intermediateUpf, [11])], [(.targetAddress, [14]), (.recipient, [11])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfErrorIndicationGoesToTheSource.watch : Watch smfErrorIndicationGoesToTheSource where read := restoringWritings [.smfErrorIndication]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def intermediateUpfChangesNothing.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.passedErrorIndication, [.errorIndicationFromTheSmf], [], [.copies .wholeMessage .messageReceived])]
/-- The Error Indication that the Intermediate UPF forwards is the one that the SMF made. -/
abbrev intermediateUpfChangesNothing : Rule (Writing RestoringMessage RestoringItem RestoringCase [.passedErrorIndication]) where
  sources := [⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called intermediateUpfChangesNothing.table = true
  demands x := x.sent = true ∧ x.fits intermediateUpfChangesNothing.table = true
  respected := ⟨.passedErrorIndication, [.errorIndicationFromTheSmf], [(.messageReceived, [19])], [(.wholeMessage, [19])], true⟩
  broken := ⟨.passedErrorIndication, [.errorIndicationFromTheSmf], [(.messageReceived, [19])], [(.wholeMessage, [20])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateUpfChangesNothing.watch : Watch intermediateUpfChangesNothing where read := restoringWritings [.passedErrorIndication]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def wildcardTunnelHasItsOwnEndpoint.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.wildcardRule, [.intermediateUpfRestarted, .reactiveSupported], [], [.avoids .ownEndpoint .endpointsInUse])]
/-- The wildcarded PDR of the reactive restoration sends the G-PDUs to an F-TEID that the SMF uses for nothing else. -/
abbrev wildcardTunnelHasItsOwnEndpoint : Rule (Writing RestoringMessage RestoringItem RestoringCase [.wildcardRule]) where
  sources := [⟨"23.527", "4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called wildcardTunnelHasItsOwnEndpoint.table = true
  demands x := x.sent = true ∧ x.fits wildcardTunnelHasItsOwnEndpoint.table = true
  respected := ⟨.wildcardRule, [.intermediateUpfRestarted, .reactiveSupported], [(.endpointsInUse, [5025])], [(.ownEndpoint, [23])], true⟩
  broken := ⟨.wildcardRule, [.intermediateUpfRestarted, .reactiveSupported], [(.endpointsInUse, [5025])], [(.ownEndpoint, [5025])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wildcardTunnelHasItsOwnEndpoint.watch : Watch wildcardTunnelHasItsOwnEndpoint where read := restoringWritings [.wildcardRule]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def restorationAnswerHasTheOldAddress.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.restorationAnswer, [.restorationAsked, .oldResourceAvailable], [.oldResourceGone], [.copies .resourceGiven .resourceAsked]), (.restorationAnswer, [.restorationAsked, .oldResourceGone], [.oldResourceAvailable], [.equals .cause [86], .lacks .resourceGiven])]
/-- The session restored gets the very F-TEID or address that the request asks for, if the node still has it; if not, the response has the cause 86, for a restoration whose resource is not available. -/
abbrev restorationAnswerHasTheOldAddress : Rule (Writing RestoringMessage RestoringItem RestoringCase [.restorationAnswer]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.3.4"⟩, ⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["UPF", "MB-UPF"]
  applies x := x.called restorationAnswerHasTheOldAddress.table = true
  demands x := x.sent = true ∧ x.fits restorationAnswerHasTheOldAddress.table = true
  respected := ⟨.restorationAnswer, [.restorationAsked, .oldResourceAvailable], [(.resourceAsked, [27])], [(.resourceGiven, [27])], true⟩
  broken := ⟨.restorationAnswer, [.restorationAsked, .oldResourceAvailable], [(.resourceAsked, [27])], [(.resourceGiven, [28])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationAnswerHasTheOldAddress.watch : Watch restorationAnswerHasTheOldAddress where read := restoringWritings [.restorationAnswer]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newSmfGivesItsAddress.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.takeoverAnswer, [.reportRequestReceived, .takesTheSessionOver], [], [.copies .fseidAddress .ownAddress])]
/-- The SMF that takes a PFCP session over gives the UPF, in its PFCP Session Report Response, a CP F-SEID with the address of its own PFCP entity. -/
abbrev newSmfGivesItsAddress : Rule (Writing RestoringMessage RestoringItem RestoringCase [.takeoverAnswer]) where
  sources := [⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called newSmfGivesItsAddress.table = true
  demands x := x.sent = true ∧ x.fits newSmfGivesItsAddress.table = true
  respected := ⟨.takeoverAnswer, [.reportRequestReceived, .takesTheSessionOver], [(.ownAddress, [33])], [(.fseidAddress, [33])], true⟩
  broken := ⟨.takeoverAnswer, [.reportRequestReceived, .takesTheSessionOver], [(.ownAddress, [33])], [(.fseidAddress, [34])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSmfGivesItsAddress.watch : Watch newSmfGivesItsAddress where read := restoringWritings [.takeoverAnswer]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def heartbeatHasTheOwnStartTime.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.heartbeat, [.justRestarted], [], [.copies .startTime .ownStartTime])]
/-- The Recovery Time Stamp in the Heartbeat messages of a node that restarted is its own. -/
abbrev heartbeatHasTheOwnStartTime : Rule (Writing RestoringMessage RestoringItem RestoringCase [.heartbeat]) where
  sources := [⟨"23.527", "4.3.2"⟩, ⟨"23.527", "4.4.2.1"⟩, ⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["UPF", "SMF", "MB-UPF"]
  applies x := x.called heartbeatHasTheOwnStartTime.table = true ∧ x.sent = true
  demands x := x.fits heartbeatHasTheOwnStartTime.table = true
  respected := ⟨.heartbeat, [.justRestarted], [(.ownStartTime, [37])], [(.startTime, [37])], true⟩
  broken := ⟨.heartbeat, [.justRestarted], [(.ownStartTime, [37])], [(.startTime, [38])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartbeatHasTheOwnStartTime.watch : Watch heartbeatHasTheOwnStartTime where read := restoringWritings [.heartbeat]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def heartbeatOfASetKeepsItsTime.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.heartbeat, [.smfOfSetRestarted, .setProceduresUsed], [], [.copies .startTime .startTimeBefore])]
/-- For an SMF of a set that restarts with MPAS or SSET, it is the one of before. -/
abbrev heartbeatOfASetKeepsItsTime : Rule (Writing RestoringMessage RestoringItem RestoringCase [.heartbeat]) where
  sources := [⟨"23.527", "4.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called heartbeatOfASetKeepsItsTime.table = true ∧ x.sent = true
  demands x := x.fits heartbeatOfASetKeepsItsTime.table = true
  respected := ⟨.heartbeat, [.smfOfSetRestarted, .setProceduresUsed], [(.startTimeBefore, [37])], [(.startTime, [37])], true⟩
  broken := ⟨.heartbeat, [.smfOfSetRestarted, .setProceduresUsed], [(.startTimeBefore, [37])], [(.startTime, [38])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartbeatOfASetKeepsItsTime.watch : Watch heartbeatOfASetKeepsItsTime where read := restoringWritings [.heartbeat]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def setDeletionNamesEveryCsid.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.setDeletion, [.partialFailureFound, .peerKnownToSupport], [], [.covers .csids .failedCsids])]
/-- The PFCP Session Set Deletion Request after a partial failure has all the CSIDs of the node that correspond to what failed. -/
abbrev setDeletionNamesEveryCsid : Rule (Writing RestoringMessage RestoringItem RestoringCase [.setDeletion]) where
  sources := [⟨"23.527", "4.6.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called setDeletionNamesEveryCsid.table = true
  demands x := x.sent = true ∧ x.fits setDeletionNamesEveryCsid.table = true
  respected := ⟨.setDeletion, [.partialFailureFound, .peerKnownToSupport], [(.failedCsids, [43, 1043])], [(.csids, [43, 1043])], true⟩
  broken := ⟨.setDeletion, [.partialFailureFound, .peerKnownToSupport], [(.failedCsids, [43, 1043])], [(.csids, [43, 1044])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setDeletionNamesEveryCsid.watch : Watch setDeletionNamesEveryCsid where read := restoringWritings [.setDeletion]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def csidNodeIdentifierIsUnique.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.fqCsid, [.partialFailureSupported, .givingFqCsid], [], [.avoids .nodeIdentifier .otherNodeIdentifiers])]
/-- The node identifier in an FQ-CSID is that of no other node in any EPS or 5GS network. -/
abbrev csidNodeIdentifierIsUnique : Rule (Writing RestoringMessage RestoringItem RestoringCase [.fqCsid]) where
  sources := [⟨"23.527", "4.6.1"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called csidNodeIdentifierIsUnique.table = true ∧ x.sent = true
  demands x := x.fits csidNodeIdentifierIsUnique.table = true
  respected := ⟨.fqCsid, [.partialFailureSupported, .givingFqCsid], [(.otherNodeIdentifiers, [5049])], [(.nodeIdentifier, [47])], true⟩
  broken := ⟨.fqCsid, [.partialFailureSupported, .givingFqCsid], [(.otherNodeIdentifiers, [5049])], [(.nodeIdentifier, [5049])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csidNodeIdentifierIsUnique.watch : Watch csidNodeIdentifierIsUnique where read := restoringWritings [.fqCsid]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def allocatedGroupIdIsUnique.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.groupId, [.belongsToSmfSet, .allocatingGroupId], [], [.avoids .groupIdValue .otherGroupIds])]
/-- A Group Id that an SMF of a set allocates is globally unique: no other group has it. -/
abbrev allocatedGroupIdIsUnique : Rule (Writing RestoringMessage RestoringItem RestoringCase [.groupId]) where
  sources := [⟨"23.527", "4.7.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called allocatedGroupIdIsUnique.table = true ∧ x.sent = true
  demands x := x.fits allocatedGroupIdIsUnique.table = true
  respected := ⟨.groupId, [.belongsToSmfSet, .allocatingGroupId], [(.otherGroupIds, [5053])], [(.groupIdValue, [51])], true⟩
  broken := ⟨.groupId, [.belongsToSmfSet, .allocatingGroupId], [(.otherGroupIds, [5053])], [(.groupIdValue, [5053])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatedGroupIdIsUnique.watch : Watch allocatedGroupIdIsUnique where read := restoringWritings [.groupId]

end FiveG.UserPlane
