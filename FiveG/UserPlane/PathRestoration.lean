import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 5: Error Indications, failed user plane paths and the restart of a peer GTP-U entity. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pathFailureMayBeProbed.table : List (Line RestoringDeed RestoringCase) := [(.probesPathByEcho, [.userPlaneTunnels], [.noUnicastOverN3mb]), (.probesPathByEcho, [.unicastOverN3mb], [.noUnicastOverN3mb])]
/-- A GTP-U entity may detect the failure of a user plane path with Echo Requests and Responses; so may the MB-UPF for N3mb with unicast transport. -/
abbrev pathFailureMayBeProbed : Rule (Conduct RestoringDeed RestoringCase [.probesPathByEcho]) where
  sources := [⟨"23.527", "5.2.2"⟩, ⟨"23.527", "8.1B"⟩]
  strength := .may
  actors := ["GTP-U entity", "UPF", "MB-UPF"]
  applies x := x.called pathFailureMayBeProbed.table = true
  demands x := x.done = true
  respected := ⟨.probesPathByEcho, [.userPlaneTunnels], true⟩
  broken := ⟨.probesPathByEcho, [.userPlaneTunnels], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathFailureMayBeProbed.watch : Watch pathFailureMayBeProbed where read := restoringConducts [.probesPathByEcho]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def errorIndicationsAreReported.table : List (Line RestoringDeed RestoringCase) := [(.findsSessionOfError, [.errorIndicationReceived], []), (.sendsErrorReport, [.errorIndicationReceived], [])]
/-- A UPF that receives a GTP-U Error Indication, from a 5G-AN or another UPF, identifies the PFCP session and sends the SMF an Error Indication Report. -/
abbrev errorIndicationsAreReported : Rule (Conduct RestoringDeed RestoringCase [.findsSessionOfError, .sendsErrorReport]) where
  sources := [⟨"23.527", "5.3.2.1"⟩, ⟨"23.527", "5.3.3.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called errorIndicationsAreReported.table = true
  demands x := x.done = true
  respected := ⟨.findsSessionOfError, [.errorIndicationReceived], true⟩
  broken := ⟨.findsSessionOfError, [.errorIndicationReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationsAreReported.watch : Watch errorIndicationsAreReported where read := restoringConducts [.findsSessionOfError, .sendsErrorReport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfHandlesErrorOfAn.table : List (Line RestoringDeed RestoringCase) := [(.asksToBufferDownlink, [.errorOf5gAn], []), (.asksAnToRelease, [.errorOf5gAn, .connectionSeenActive, .sessionNotSplit], [.splitSession, .connectionSeenInactive]), (.asksAnToReleaseOrModify, [.errorOf5gAn, .connectionSeenActive, .splitSession], [.connectionSeenInactive]), (.saysWhichTunnelFailed, [.modifyForFailedTunnel], []), (.releasesFlowsInSmf, [.anReleasedTheTunnel], [])]
/-- After an Error Indication from a 5G-AN, the SMF makes the UPF buffer the downlink packets. If it sees the user plane connection as activated, it asks the 5G-AN to release the resources of the PDU session or, only for a split PDU session, sends it instead a modify request that names the tunnel that failed. It releases the QoS flows of a tunnel that the 5G-AN released. -/
abbrev smfHandlesErrorOfAn : Rule (Conduct RestoringDeed RestoringCase [.asksToBufferDownlink, .asksAnToRelease, .asksAnToReleaseOrModify, .saysWhichTunnelFailed, .releasesFlowsInSmf]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfHandlesErrorOfAn.table = true
  demands x := x.done = true
  respected := ⟨.asksToBufferDownlink, [.errorOf5gAn], true⟩
  broken := ⟨.asksToBufferDownlink, [.errorOf5gAn], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfHandlesErrorOfAn.watch : Watch smfHandlesErrorOfAn where read := restoringConducts [.asksToBufferDownlink, .asksAnToRelease, .asksAnToReleaseOrModify, .saysWhichTunnelFailed, .releasesFlowsInSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def splitSessionLeavesAChoice.table : List (Line RestoringDeed RestoringCase) := [(.buffersOnlyTheFailedLeg, [.errorOf5gAn, .splitSession], []), (.asksAnToModify, [.errorOf5gAn, .connectionSeenActive, .splitSession], [])]
/-- For a split PDU session, the SMF may ask for the buffering only in the FAR with the F-TEID concerned, and may send the modify request instead of the release. -/
abbrev splitSessionLeavesAChoice : Rule (Conduct RestoringDeed RestoringCase [.buffersOnlyTheFailedLeg, .asksAnToModify]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called splitSessionLeavesAChoice.table = true
  demands x := x.done = true
  respected := ⟨.buffersOnlyTheFailedLeg, [.errorOf5gAn, .splitSession], true⟩
  broken := ⟨.buffersOnlyTheFailedLeg, [.errorOf5gAn, .splitSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitSessionLeavesAChoice.watch : Watch splitSessionLeavesAChoice where read := restoringConducts [.buffersOnlyTheFailedLeg, .asksAnToModify]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def choiceIsForSplitSessions.table : List (Line RestoringDeed RestoringCase) := [(.asksAnToModify, [.errorOf5gAn, .sessionNotSplit], [.splitSession]), (.asksAnToRelease, [.errorOf5gAn, .connectionSeenInactive], [.connectionSeenActive])]
/-- The SMF does not send the modify request instead of the release for a PDU session that is not split, and does not ask for the release when it does not see the connection as activated. -/
abbrev choiceIsForSplitSessions : Rule (Conduct RestoringDeed RestoringCase [.asksAnToModify, .asksAnToRelease]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called choiceIsForSplitSessions.table = true
  demands x := x.done = false
  respected := ⟨.asksAnToModify, [.errorOf5gAn, .sessionNotSplit], false⟩
  broken := ⟨.asksAnToModify, [.errorOf5gAn, .sessionNotSplit], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def choiceIsForSplitSessions.watch : Watch choiceIsForSplitSessions where read := restoringConducts [.asksAnToModify, .asksAnToRelease]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfActsOnTheTransfer.table : List (Line RestoringDeed RestoringCase) := [(.forwardsTheRelease, [.releaseCommandToTransfer, .ueConnected], []), (.rejectsForIdleUe, [.releaseCommandToTransfer, .ueIdle], []), (.sendsModifyToAn, [.modifyRequestToTransfer], [])]
/-- The AMF goes on with the transfer of a release command if the UE is in CM-CONNECTED for the access of the PDU session, and otherwise rejects it with an error that says that the UE is idle there. It sends the 5G-AN a modify request when it received the transfer for one. -/
abbrev amfActsOnTheTransfer : Rule (Conduct RestoringDeed RestoringCase [.forwardsTheRelease, .rejectsForIdleUe, .sendsModifyToAn]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called amfActsOnTheTransfer.table = true
  demands x := x.done = true
  respected := ⟨.forwardsTheRelease, [.releaseCommandToTransfer, .ueConnected], true⟩
  broken := ⟨.forwardsTheRelease, [.releaseCommandToTransfer, .ueConnected], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfActsOnTheTransfer.watch : Watch amfActsOnTheTransfer where read := restoringConducts [.forwardsTheRelease, .rejectsForIdleUe, .sendsModifyToAn]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfAnswerFitsTheUeState.table : List (Line RestoringDeed RestoringCase) := [(.forwardsTheRelease, [.releaseCommandToTransfer, .ueIdle], [.ueConnected]), (.rejectsForIdleUe, [.releaseCommandToTransfer, .ueConnected], [.ueIdle])]
/-- The AMF does not go on with the release for an idle UE, nor rejects it as idle for a connected one. -/
abbrev amfAnswerFitsTheUeState : Rule (Conduct RestoringDeed RestoringCase [.forwardsTheRelease, .rejectsForIdleUe]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called amfAnswerFitsTheUeState.table = true
  demands x := x.done = false
  respected := ⟨.forwardsTheRelease, [.releaseCommandToTransfer, .ueIdle], false⟩
  broken := ⟨.forwardsTheRelease, [.releaseCommandToTransfer, .ueIdle], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAnswerFitsTheUeState.watch : Watch amfAnswerFitsTheUeState where read := restoringConducts [.forwardsTheRelease, .rejectsForIdleUe]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def anChoosesTheRepair.table : List (Line RestoringDeed RestoringCase) := [(.allocatesNewDownlinkTunnel, [.modifyWithFailureReceived], []), (.movesFlowsToOtherTunnel, [.modifyWithFailureReceived], []), (.releasesTunnelAndFlows, [.modifyWithFailureReceived], [])]
/-- After such a modify request, the 5G-AN may allocate a new DL F-TEID, move the QoS flows to the other tunnel, or release the tunnel with its flows; it says which in the response. -/
abbrev anChoosesTheRepair : Rule (Conduct RestoringDeed RestoringCase [.allocatesNewDownlinkTunnel, .movesFlowsToOtherTunnel, .releasesTunnelAndFlows]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .may
  actors := ["5G-AN"]
  applies x := x.called anChoosesTheRepair.table = true
  demands x := x.done = true
  respected := ⟨.allocatesNewDownlinkTunnel, [.modifyWithFailureReceived], true⟩
  broken := ⟨.allocatesNewDownlinkTunnel, [.modifyWithFailureReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anChoosesTheRepair.watch : Watch anChoosesTheRepair where read := restoringConducts [.allocatesNewDownlinkTunnel, .movesFlowsToOtherTunnel, .releasesTunnelAndFlows]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def anReleasesAfterUpfError.table : List (Line RestoringDeed RestoringCase) := [(.notifiesResourceRelease, [.errorAtAnFromUpf], []), (.releasesResourcesAtOnce, [.errorAtAnFromUpf], [])]
/-- A 5G-AN that receives an Error Indication from a UPF over a NG-U tunnel, not one for indirect forwarding, starts a PDU Session Resource Notify procedure and releases the resources of the PDU session immediately. -/
abbrev anReleasesAfterUpfError : Rule (Conduct RestoringDeed RestoringCase [.notifiesResourceRelease, .releasesResourcesAtOnce]) where
  sources := [⟨"23.527", "5.3.3.1"⟩]
  strength := .must
  actors := ["5G-AN"]
  applies x := x.called anReleasesAfterUpfError.table = true
  demands x := x.done = true
  respected := ⟨.notifiesResourceRelease, [.errorAtAnFromUpf], true⟩
  broken := ⟨.notifiesResourceRelease, [.errorAtAnFromUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anReleasesAfterUpfError.watch : Watch anReleasesAfterUpfError where read := restoringConducts [.notifiesResourceRelease, .releasesResourcesAtOnce]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def anShouldSayWhy.table : List (Line RestoringDeed RestoringCase) := [(.saysReleaseIsForTheError, [.errorAtAnFromUpf], [])]
/-- The 5G-AN tells the SMF that this release is due to the Error Indication. -/
abbrev anShouldSayWhy : Rule (Conduct RestoringDeed RestoringCase [.saysReleaseIsForTheError]) where
  sources := [⟨"23.527", "5.3.3.1"⟩]
  strength := .should
  actors := ["5G-AN"]
  applies x := x.called anShouldSayWhy.table = true
  demands x := x.done = true
  respected := ⟨.saysReleaseIsForTheError, [.errorAtAnFromUpf], true⟩
  broken := ⟨.saysReleaseIsForTheError, [.errorAtAnFromUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anShouldSayWhy.watch : Watch anShouldSayWhy where read := restoringConducts [.saysReleaseIsForTheError]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def forwardingErrorsMayBeIgnored.table : List (Line RestoringDeed RestoringCase) := [(.ignoresErrorIndication, [.errorAtAnDirectForwarding], []), (.ignoresErrorIndication, [.errorAtAnIndirectForwarding], []), (.deletesForwardingContext, [.errorAtAnDirectForwarding], []), (.deletesForwardingContext, [.errorAtAnIndirectForwarding], [])]
/-- An Error Indication for a direct or indirect forwarding tunnel may be ignored by the 5G-AN, or make it delete the context of this tunnel locally. -/
abbrev forwardingErrorsMayBeIgnored : Rule (Conduct RestoringDeed RestoringCase [.ignoresErrorIndication, .deletesForwardingContext]) where
  sources := [⟨"23.527", "5.3.3.1"⟩]
  strength := .may
  actors := ["5G-AN"]
  applies x := x.called forwardingErrorsMayBeIgnored.table = true
  demands x := x.done = true
  respected := ⟨.ignoresErrorIndication, [.errorAtAnDirectForwarding], true⟩
  broken := ⟨.ignoresErrorIndication, [.errorAtAnDirectForwarding], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingErrorsMayBeIgnored.watch : Watch forwardingErrorsMayBeIgnored where read := restoringConducts [.ignoresErrorIndication, .deletesForwardingContext]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def forwardingErrorsKeepTheSession.table : List (Line RestoringDeed RestoringCase) := [(.deletesSessionForForwardingTunnel, [.errorAtAnDirectForwarding], []), (.deletesSessionForForwardingTunnel, [.errorAtAnIndirectForwarding], [])]
/-- An Error Indication for a forwarding tunnel does not make the 5G-AN delete the PDU session and its bearers. -/
abbrev forwardingErrorsKeepTheSession : Rule (Conduct RestoringDeed RestoringCase [.deletesSessionForForwardingTunnel]) where
  sources := [⟨"23.527", "5.3.3.1"⟩]
  strength := .must
  actors := ["5G-AN"]
  applies x := x.called forwardingErrorsKeepTheSession.table = true
  demands x := x.done = false
  respected := ⟨.deletesSessionForForwardingTunnel, [.errorAtAnDirectForwarding], false⟩
  broken := ⟨.deletesSessionForForwardingTunnel, [.errorAtAnDirectForwarding], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingErrorsKeepTheSession.watch : Watch forwardingErrorsKeepTheSession where read := restoringConducts [.deletesSessionForForwardingTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayRestoreAfterAnRelease.table : List (Line RestoringDeed RestoringCase) := [(.restoresPfcpSessionAfterAnError, [.anToldOfTheError, .relatedUpfIsPsa], []), (.restoresPfcpSessionAfterAnError, [.anToldOfTheError, .relatedUpfIsOwnIntermediate], [])]
/-- When the 5G-AN says that it released the resources for this reason, the SMF may establish the PFCP session again, if the UPF is a PSA UPF or an I-UPF that it controls. -/
abbrev smfMayRestoreAfterAnRelease : Rule (Conduct RestoringDeed RestoringCase [.restoresPfcpSessionAfterAnError]) where
  sources := [⟨"23.527", "5.3.3.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayRestoreAfterAnRelease.table = true
  demands x := x.done = true
  respected := ⟨.restoresPfcpSessionAfterAnError, [.anToldOfTheError, .relatedUpfIsPsa], true⟩
  broken := ⟨.restoresPfcpSessionAfterAnError, [.anToldOfTheError, .relatedUpfIsPsa], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayRestoreAfterAnRelease.watch : Watch smfMayRestoreAfterAnRelease where read := restoringConducts [.restoresPfcpSessionAfterAnError]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfRestoresOnlyItsUpfs.table : List (Line RestoringDeed RestoringCase) := [(.restoresPfcpSessionAfterAnError, [.anToldOfTheError, .relatedUpfIsForeign], [.relatedUpfIsPsa, .relatedUpfIsOwnIntermediate])]
/-- The SMF does not do this for another UPF. -/
abbrev smfRestoresOnlyItsUpfs : Rule (Conduct RestoringDeed RestoringCase [.restoresPfcpSessionAfterAnError]) where
  sources := [⟨"23.527", "5.3.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfRestoresOnlyItsUpfs.table = true
  demands x := x.done = false
  respected := ⟨.restoresPfcpSessionAfterAnError, [.anToldOfTheError, .relatedUpfIsForeign], false⟩
  broken := ⟨.restoresPfcpSessionAfterAnError, [.anToldOfTheError, .relatedUpfIsForeign], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfRestoresOnlyItsUpfs.watch : Watch smfRestoresOnlyItsUpfs where read := restoringConducts [.restoresPfcpSessionAfterAnError]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfHandlesErrorOfUpf.table : List (Line RestoringDeed RestoringCase) := [(.findsPduSessionByFteid, [.errorReportOfUpf], []), (.deletesBothSessions, [.errorReportOfUpf, .sourceUpfOfAnotherSmf], []), (.deletesBothSessions, [.errorReportOfUpf, .connectivityCannotBeRestored], [])]
/-- After a report about an Error Indication from another UPF, the SMF finds the PDU session by the remote F-TEID, and deletes the PFCP session and the PDU session, unless it controls that UPF and can restore the connectivity. -/
abbrev smfHandlesErrorOfUpf : Rule (Conduct RestoringDeed RestoringCase [.findsPduSessionByFteid, .deletesBothSessions]) where
  sources := [⟨"23.527", "5.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfHandlesErrorOfUpf.table = true
  demands x := x.done = true
  respected := ⟨.findsPduSessionByFteid, [.errorReportOfUpf], true⟩
  broken := ⟨.findsPduSessionByFteid, [.errorReportOfUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfHandlesErrorOfUpf.watch : Watch smfHandlesErrorOfUpf where read := restoringConducts [.findsPduSessionByFteid, .deletesBothSessions]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pathChangesShouldReachOam.table : List (Line RestoringDeed RestoringCase) := [(.tellsOam, [.pathFailed], []), (.tellsOam, [.pathRecovered], [])]
/-- The UPF also notifies the O&M system of the failure and of the recovery of a user plane path. -/
abbrev pathChangesShouldReachOam : Rule (Conduct RestoringDeed RestoringCase [.tellsOam]) where
  sources := [⟨"23.527", "5.4"⟩]
  strength := .should
  actors := ["UPF"]
  applies x := x.called pathChangesShouldReachOam.table = true
  demands x := x.done = true
  respected := ⟨.tellsOam, [.pathFailed], true⟩
  broken := ⟨.tellsOam, [.pathFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathChangesShouldReachOam.watch : Watch pathChangesShouldReachOam where read := restoringConducts [.tellsOam]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfChoosesForAFailedPath.table : List (Line RestoringDeed RestoringCase) := [(.deletesContextsOfThePath, [.pathFailureReported], []), (.keepsContextsForAWhile, [.pathFailureReported], []), (.keepsContextsTowardsAn, [.pathFailureReported, .pathTowardsAn], []), (.reestablishesAnResourcesEarly, [.keptTowardsAn], []), (.tellsMasterOfThePath, [.keptTowardsAn, .splitSession], [])]
/-- After a User Plane Path Failure Report, the SMF may delete the PDU session contexts of the path, keep them for at most the duration configured, or keep them if the path leads to a 5G-AN. In this last case it may try to establish the resources in the NG-RAN again before any notification or service request, and may tell the master 5G-AN node of a split PDU session. -/
abbrev smfChoosesForAFailedPath : Rule (Conduct RestoringDeed RestoringCase [.deletesContextsOfThePath, .keepsContextsForAWhile, .keepsContextsTowardsAn, .reestablishesAnResourcesEarly, .tellsMasterOfThePath]) where
  sources := [⟨"23.527", "5.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfChoosesForAFailedPath.table = true
  demands x := x.done = true
  respected := ⟨.deletesContextsOfThePath, [.pathFailureReported], true⟩
  broken := ⟨.deletesContextsOfThePath, [.pathFailureReported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfChoosesForAFailedPath.watch : Watch smfChoosesForAFailedPath where read := restoringConducts [.deletesContextsOfThePath, .keepsContextsForAWhile, .keepsContextsTowardsAn, .reestablishesAnResourcesEarly, .tellsMasterOfThePath]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfEndsAFailedPath.table : List (Line RestoringDeed RestoringCase) := [(.deletesContextsOfThePath, [.keptForAWhile, .durationIsOver, .pathStillDown], []), (.switchesToBufferAndNotify, [.keptTowardsAn], []), (.saysPathAndTunnel, [.tellingTheMaster], []), (.modifiesOrDeletesPfcpSessions, [.decidedToDeleteContexts], [])]
/-- The SMF deletes the contexts that it kept for the duration configured if the path is still down at its end. When it keeps them because the path leads to a 5G-AN, it makes the UPF buffer and notify. When it tells the master 5G-AN node, it says that the path failed, and for which F-TEID. When it decides to delete the contexts, it modifies or deletes the PFCP sessions in the UPF. -/
abbrev smfEndsAFailedPath : Rule (Conduct RestoringDeed RestoringCase [.deletesContextsOfThePath, .switchesToBufferAndNotify, .saysPathAndTunnel, .modifiesOrDeletesPfcpSessions]) where
  sources := [⟨"23.527", "5.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfEndsAFailedPath.table = true
  demands x := x.done = true
  respected := ⟨.deletesContextsOfThePath, [.keptForAWhile, .durationIsOver, .pathStillDown], true⟩
  broken := ⟨.deletesContextsOfThePath, [.keptForAWhile, .durationIsOver, .pathStillDown], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfEndsAFailedPath.watch : Watch smfEndsAFailedPath where read := restoringConducts [.deletesContextsOfThePath, .switchesToBufferAndNotify, .saysPathAndTunnel, .modifiesOrDeletesPfcpSessions]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def unlimitedKeepingIsForAnPaths.table : List (Line RestoringDeed RestoringCase) := [(.keepsContextsTowardsAn, [.pathFailureReported, .pathNotTowardsAn], [.pathTowardsAn])]
/-- The SMF does not keep the contexts without the limit of time when the path does not lead to a 5G-AN. -/
abbrev unlimitedKeepingIsForAnPaths : Rule (Conduct RestoringDeed RestoringCase [.keepsContextsTowardsAn]) where
  sources := [⟨"23.527", "5.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called unlimitedKeepingIsForAnPaths.table = true
  demands x := x.done = false
  respected := ⟨.keepsContextsTowardsAn, [.pathFailureReported, .pathNotTowardsAn], false⟩
  broken := ⟨.keepsContextsTowardsAn, [.pathFailureReported, .pathNotTowardsAn], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unlimitedKeepingIsForAnPaths.watch : Watch unlimitedKeepingIsForAnPaths where read := restoringConducts [.keepsContextsTowardsAn]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restartReportingIsOptional.table : List (Line RestoringDeed RestoringCase) := [(.supportsRestartReporting, [], []), (.detectsRestartOfPeer, [], []), (.behavesAsForErrorReports, [.restartReportReceived], [])]
/-- The UPF and the SMF may support the report of the restart of a peer GTP-U entity, and a GTP-U entity may detect such a restart. The SMF that receives the report may behave as after an Error Indication Report for each PFCP session affected. -/
abbrev restartReportingIsOptional : Rule (Conduct RestoringDeed RestoringCase [.supportsRestartReporting, .detectsRestartOfPeer, .behavesAsForErrorReports]) where
  sources := [⟨"23.527", "5.5"⟩]
  strength := .may
  actors := ["UPF", "SMF", "GTP-U entity"]
  applies x := x.called restartReportingIsOptional.table = true
  demands x := x.done = true
  respected := ⟨.supportsRestartReporting, [], true⟩
  broken := ⟨.supportsRestartReporting, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartReportingIsOptional.watch : Watch restartReportingIsOptional where read := restoringConducts [.supportsRestartReporting, .detectsRestartOfPeer, .behavesAsForErrorReports]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restartOfAPeerIsReported.table : List (Line RestoringDeed RestoringCase) := [(.reportsRestartOfPeer, [.restartOfPeerSeen, .cpSupportsRestartReporting], []), (.saysSessionsAreModified, [.restartOfPeerSeen, .cpSupportsRestartReporting, .peerIs5gAn], []), (.dropsTunnelsOfPeer, [.restartOfPeerSeen, .cpSupportsRestartReporting, .peerIs5gAn], []), (.acknowledgesRestartReport, [.restartReportReceived], [])]
/-- When the UPF sees that a peer GTP-U entity restarted, and the CP function supports it, it reports this in a PFCP Node Report Request, together with the fact that it has modified the PFCP sessions of the peer: for a 5G-AN, it has taken its F-TEIDs out of the FARs and changed their action to BUFF and NOCP. The SMF acknowledges the report. -/
abbrev restartOfAPeerIsReported : Rule (Conduct RestoringDeed RestoringCase [.reportsRestartOfPeer, .saysSessionsAreModified, .dropsTunnelsOfPeer, .acknowledgesRestartReport]) where
  sources := [⟨"23.527", "5.5"⟩]
  strength := .must
  actors := ["UPF", "SMF"]
  applies x := x.called restartOfAPeerIsReported.table = true
  demands x := x.done = true
  respected := ⟨.reportsRestartOfPeer, [.restartOfPeerSeen, .cpSupportsRestartReporting], true⟩
  broken := ⟨.reportsRestartOfPeer, [.restartOfPeerSeen, .cpSupportsRestartReporting], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartOfAPeerIsReported.watch : Watch restartOfAPeerIsReported where read := restoringConducts [.reportsRestartOfPeer, .saysSessionsAreModified, .dropsTunnelsOfPeer, .acknowledgesRestartReport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restartReportNeedsSupport.table : List (Line RestoringDeed RestoringCase) := [(.reportsRestartOfPeer, [.restartOfPeerSeen, .cpWithoutRestartReporting], [.cpSupportsRestartReporting])]
/-- The UPF does not send this report to a CP function that does not support it. -/
abbrev restartReportNeedsSupport : Rule (Conduct RestoringDeed RestoringCase [.reportsRestartOfPeer]) where
  sources := [⟨"23.527", "5.5"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called restartReportNeedsSupport.table = true
  demands x := x.done = false
  respected := ⟨.reportsRestartOfPeer, [.restartOfPeerSeen, .cpWithoutRestartReporting], false⟩
  broken := ⟨.reportsRestartOfPeer, [.restartOfPeerSeen, .cpWithoutRestartReporting], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartReportNeedsSupport.watch : Watch restartReportNeedsSupport where read := restoringConducts [.reportsRestartOfPeer]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def tunnelRepairIsCompleted.table : List (Line RestoringDeed RestoringCase) := [(.startsServiceRequest, [.anReleasedTheSession], []), (.sendsModifyIndication, [.modifyWithFailureReceived, .anMovedTheFlows], []), (.notifiesTunnelRelease, [.modifyWithFailureReceived, .anReleasedTheTunnel], []), (.passesAnMessageOn, [.anMessageAtAmf], []), (.confirmsModification, [.modifyIndicationSent], [])]
/-- When the 5G-AN released the resources of the PDU session, the SMF starts a Network Triggered Service Request. A 5G-AN that moved the QoS flows sends a PDU Session Resource Modify Indication, and one that released the tunnel a PDU Session Resource Notify; the AMF forwards it to the SMF, and the SMF confirms a Modify Indication. -/
abbrev tunnelRepairIsCompleted : Rule (Conduct RestoringDeed RestoringCase [.startsServiceRequest, .sendsModifyIndication, .notifiesTunnelRelease, .passesAnMessageOn, .confirmsModification]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["SMF", "5G-AN", "AMF"]
  applies x := x.called tunnelRepairIsCompleted.table = true
  demands x := x.done = true
  respected := ⟨.startsServiceRequest, [.anReleasedTheSession], true⟩
  broken := ⟨.startsServiceRequest, [.anReleasedTheSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelRepairIsCompleted.watch : Watch tunnelRepairIsCompleted where read := restoringConducts [.startsServiceRequest, .sendsModifyIndication, .notifiesTunnelRelease, .passesAnMessageOn, .confirmsModification]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def keptSessionsAreReactivated.table : List (Line RestoringDeed RestoringCase) := [(.reestablishesAnResources, [.keptTowardsAn, .downlinkDataNotified], []), (.reestablishesAnResources, [.keptTowardsAn, .ueRequestsService], [])]
/-- For a PDU session kept although the path to the 5G-AN is down, the SMF tries to establish the resources in the NG-RAN again when the UPF notifies downlink data or the UE requests the service. -/
abbrev keptSessionsAreReactivated : Rule (Conduct RestoringDeed RestoringCase [.reestablishesAnResources]) where
  sources := [⟨"23.527", "5.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called keptSessionsAreReactivated.table = true
  demands x := x.done = true
  respected := ⟨.reestablishesAnResources, [.keptTowardsAn, .downlinkDataNotified], true⟩
  broken := ⟨.reestablishesAnResources, [.keptTowardsAn, .downlinkDataNotified], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptSessionsAreReactivated.watch : Watch keptSessionsAreReactivated where read := restoringConducts [.reestablishesAnResources]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def anLearnsWhichTunnelFailed.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.anModifyRequest, [.modifyForFailedTunnel], [.tellingTheMaster], [.copies .failedTunnel .tunnelOfTheReport, .has .errorIndicationMark]), (.anModifyRequest, [.tellingTheMaster], [.modifyForFailedTunnel], [.copies .failedTunnel .tunnelOfThePath, .has .pathFailureMark])]
/-- The User Plane Failure Indication for the 5G-AN has the N3 DL F-TEID of the tunnel that failed, and says whether the UPF received an Error Indication for it or found the path down. -/
abbrev anLearnsWhichTunnelFailed : Rule (Writing RestoringMessage RestoringItem RestoringCase [.anModifyRequest]) where
  sources := [⟨"23.527", "5.3.2.1"⟩, ⟨"23.527", "5.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called anLearnsWhichTunnelFailed.table = true ∧ x.sent = true
  demands x := x.fits anLearnsWhichTunnelFailed.table = true
  respected := ⟨.anModifyRequest, [.modifyForFailedTunnel], [(.tunnelOfTheReport, [59])], [(.failedTunnel, [59]), (.errorIndicationMark, [1])], true⟩
  broken := ⟨.anModifyRequest, [.modifyForFailedTunnel], [(.tunnelOfTheReport, [59])], [(.failedTunnel, [60]), (.errorIndicationMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anLearnsWhichTunnelFailed.watch : Watch anLearnsWhichTunnelFailed where read := restoringWritings [.anModifyRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def anReportsItsChoice.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.anModifyResponse, [.modifyWithFailureReceived, .anAllocatedATunnel], [.anMovedTheFlows, .anReleasedTheTunnel], [.copies .dlTunnel .tunnelAllocated, .has .newTunnelMark]), (.anModifyResponse, [.modifyWithFailureReceived, .anMovedTheFlows], [.anAllocatedATunnel, .anReleasedTheTunnel], [.has .flowsMovedMark]), (.anModifyResponse, [.modifyWithFailureReceived, .anReleasedTheTunnel], [.anAllocatedATunnel, .anMovedTheFlows], [.has .tunnelReleasedMark])]
/-- The 5G-AN says in the User Plane Failure Indication Report of its response what it chose: a new DL F-TEID, which it gives, the move of the QoS flows, or the release of the tunnel with them. -/
abbrev anReportsItsChoice : Rule (Writing RestoringMessage RestoringItem RestoringCase [.anModifyResponse]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["5G-AN"]
  applies x := x.called anReportsItsChoice.table = true
  demands x := x.sent = true ∧ x.fits anReportsItsChoice.table = true
  respected := ⟨.anModifyResponse, [.modifyWithFailureReceived, .anAllocatedATunnel], [(.tunnelAllocated, [65])], [(.dlTunnel, [65]), (.newTunnelMark, [1])], true⟩
  broken := ⟨.anModifyResponse, [.modifyWithFailureReceived, .anAllocatedATunnel], [(.tunnelAllocated, [65])], [(.dlTunnel, [66]), (.newTunnelMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anReportsItsChoice.watch : Watch anReportsItsChoice where read := restoringWritings [.anModifyResponse]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def upfFollowsTheRepair.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.farAfterRepair, [.newAnTunnelReported], [], [.copies .tunnelOfTheFar .newAnTunnel, .equals .applyAction [2]]), (.farAfterRepair, [.flowsMovedReported], [], [.copies .farOfTheFlows .farOfTheOtherTunnel])]
/-- After the answer of the 5G-AN, the SMF gives the UPF the new N3 DL F-TEID for the DL FAR, with the Apply Action FORW; or, when the QoS flows moved, associates them with the DL FAR of the other tunnel. -/
abbrev upfFollowsTheRepair : Rule (Writing RestoringMessage RestoringItem RestoringCase [.farAfterRepair]) where
  sources := [⟨"23.527", "5.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called upfFollowsTheRepair.table = true
  demands x := x.sent = true ∧ x.fits upfFollowsTheRepair.table = true
  respected := ⟨.farAfterRepair, [.newAnTunnelReported], [(.newAnTunnel, [75])], [(.applyAction, [2]), (.tunnelOfTheFar, [75])], true⟩
  broken := ⟨.farAfterRepair, [.newAnTunnelReported], [(.newAnTunnel, [75])], [(.applyAction, [2]), (.tunnelOfTheFar, [76])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfFollowsTheRepair.watch : Watch upfFollowsTheRepair where read := restoringWritings [.farAfterRepair]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def keptSessionsBufferAndNotify.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.farOfKeptSession, [.keptTowardsAn], [], [.equals .applyAction [3, 4]])]
/-- The FARs of the sessions that the SMF keeps although the path to the 5G-AN is down have the Apply Action BUFF and NOCP. -/
abbrev keptSessionsBufferAndNotify : Rule (Writing RestoringMessage RestoringItem RestoringCase [.farOfKeptSession]) where
  sources := [⟨"23.527", "5.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called keptSessionsBufferAndNotify.table = true
  demands x := x.sent = true ∧ x.fits keptSessionsBufferAndNotify.table = true
  respected := ⟨.farOfKeptSession, [.keptTowardsAn], [], [(.applyAction, [3, 4])], true⟩
  broken := ⟨.farOfKeptSession, [.keptTowardsAn], [], [(.applyAction, [3, 5])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptSessionsBufferAndNotify.watch : Watch keptSessionsBufferAndNotify where read := restoringWritings [.farOfKeptSession]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def restartReportNamesThePeer.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.restartReport, [.restartOfPeerSeen, .cpSupportsRestartReporting], [], [.copies .remotePeer .restartedPeer]), (.farOfRestartedPeer, [.restartOfPeerSeen, .cpSupportsRestartReporting, .peerIs5gAn], [], [.lacks .tunnelOfTheFar, .equals .applyAction [3, 4]])]
/-- The report of a restart names the GTP-U entity that restarted. If this is a 5G-AN, the FARs that sent to it have its F-TEID no more, and the Apply Action BUFF and NOCP. -/
abbrev restartReportNamesThePeer : Rule (Writing RestoringMessage RestoringItem RestoringCase [.restartReport, .farOfRestartedPeer]) where
  sources := [⟨"23.527", "5.5"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called restartReportNamesThePeer.table = true
  demands x := x.sent = true ∧ x.fits restartReportNamesThePeer.table = true
  respected := ⟨.restartReport, [.restartOfPeerSeen, .cpSupportsRestartReporting], [(.restartedPeer, [85])], [(.remotePeer, [85])], true⟩
  broken := ⟨.restartReport, [.restartOfPeerSeen, .cpSupportsRestartReporting], [(.restartedPeer, [85])], [(.remotePeer, [86])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartReportNamesThePeer.watch : Watch restartReportNamesThePeer where read := restoringWritings [.restartReport, .farOfRestartedPeer]

end FiveG.UserPlane
