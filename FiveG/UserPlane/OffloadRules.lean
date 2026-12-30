import FiveG.UserPlane.AnnexEvents

/-! The rules of 29.244 D.2.1 to D.2.6: a UL CL and a local anchor of the I-SMF are added, changed and removed, and the PDU session is released. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def iSmfEstablishesTheUpfs.table : List (Line AnnexDeed AnnexCase) := [(.establishesWithNewUpfs, [.selectsNewUpfs], []), (.ulClUplinkRules, [.ulClEstablished], []), (.ulClDownlinkRules, [.ulClEstablished], []), (.psa2UplinkRules, [.psa2Established], []), (.psa2DownlinkRules, [.psa2Established], [])]
/-- An I-SMF that selects a new local anchor or UL CL establishes PFCP sessions with them: in the UL CL with rules for the traffic between the AN and PSA1, in the local anchor with rules for the traffic between the UL CL and the DN. -/
abbrev iSmfEstablishesTheUpfs : Rule (Conduct AnnexDeed AnnexCase [.establishesWithNewUpfs, .ulClUplinkRules, .ulClDownlinkRules, .psa2UplinkRules, .psa2DownlinkRules]) where
  sources := [⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called iSmfEstablishesTheUpfs.table = true
  demands x := x.done = true
  respected := ⟨.establishesWithNewUpfs, [.selectsNewUpfs], true⟩
  broken := ⟨.establishesWithNewUpfs, [.selectsNewUpfs], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iSmfEstablishesTheUpfs.watch : Watch iSmfEstablishesTheUpfs where read := annexConducts [.establishesWithNewUpfs, .ulClUplinkRules, .ulClDownlinkRules, .psa2UplinkRules, .psa2DownlinkRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfInstructsBothUpfs.table : List (Line AnnexDeed AnnexCase) := [(.asksForBothUpfs, [.insertionIndicated], []), (.givesUplinkEndpoint, [.requestForUlCl], []), (.givesUplinkEndpoint, [.requestForPsa2], []), (.givesUplinkPdr, [.requestForUlCl], []), (.givesUplinkPdr, [.requestForPsa2], []), (.givesUplinkFar, [.requestForUlCl], []), (.givesUplinkFar, [.requestForPsa2], []), (.givesDownlinkEndpoint, [.requestForUlCl], []), (.givesDownlinkEndpoint, [.requestForPsa2], []), (.givesDownlinkPdr, [.requestForUlCl], []), (.givesDownlinkPdr, [.requestForPsa2], []), (.givesDownlinkFar, [.requestForUlCl], []), (.givesDownlinkFar, [.requestForPsa2], []), (.givesQersAndUrrs, [.requestForUlCl, .rulesApply], []), (.givesQersAndUrrs, [.requestForPsa2, .rulesApply], []), (.namesAnchorInFar, [.requestForUlCl, .severalAnchors], [])]
/-- When the I-SMF says that it inserted them, the SMF sends a PFCP Session Establishment Request for the UL CL and one for the local anchor. Each has a traffic endpoint, a PDR or more and a FAR for the uplink and for the downlink, and the QERs and URRs that apply. The UL FAR for the UL CL names the local anchor if there are several. -/
abbrev smfInstructsBothUpfs : Rule (Conduct AnnexDeed AnnexCase [.asksForBothUpfs, .givesUplinkEndpoint, .givesUplinkPdr, .givesUplinkFar, .givesDownlinkEndpoint, .givesDownlinkPdr, .givesDownlinkFar, .givesQersAndUrrs, .namesAnchorInFar]) where
  sources := [⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfInstructsBothUpfs.table = true
  demands x := x.done = true
  respected := ⟨.asksForBothUpfs, [.insertionIndicated], true⟩
  broken := ⟨.asksForBothUpfs, [.insertionIndicated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfInstructsBothUpfs.watch : Watch smfInstructsBothUpfs where read := annexConducts [.asksForBothUpfs, .givesUplinkEndpoint, .givesUplinkPdr, .givesUplinkFar, .givesDownlinkEndpoint, .givesDownlinkPdr, .givesDownlinkFar, .givesQersAndUrrs, .namesAnchorInFar]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def anchorMayBeNamed.table : List (Line AnnexDeed AnnexCase) := [(.namesAnchorInFar, [.requestForUlCl, .oneAnchor], [.severalAnchors])]
/-- With one local anchor, the UL FAR may name it. -/
abbrev anchorMayBeNamed : Rule (Conduct AnnexDeed AnnexCase [.namesAnchorInFar]) where
  sources := [⟨"29.244", "D.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called anchorMayBeNamed.table = true
  demands x := x.done = true
  respected := ⟨.namesAnchorInFar, [.requestForUlCl, .oneAnchor], true⟩
  broken := ⟨.namesAnchorInFar, [.requestForUlCl, .oneAnchor], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorMayBeNamed.watch : Watch anchorMayBeNamed where read := annexConducts [.namesAnchorInFar]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfLeavesTheTunnelsOut.table : List (Line AnnexDeed AnnexCase) := [(.givesTunnelInUplinkEndpoint, [.requestForUlCl], []), (.givesTunnelInUplinkEndpoint, [.requestForPsa2], []), (.givesTunnelInDownlinkEndpoint, [.requestForUlCl], []), (.givesHeaderRemoval, [.requestForUlCl], []), (.givesHeaderRemoval, [.requestForPsa2], []), (.givesHeaderCreation, [.requestForUlCl], []), (.givesHeaderCreation, [.requestForPsa2], [])]
/-- The traffic endpoints have no Network Instance and no Local F-TEID, except the downlink one of the local anchor, which is on N6. The UL PDRs have no Outer Header Removal, and the DL FARs no Outer Header Creation. -/
abbrev smfLeavesTheTunnelsOut : Rule (Conduct AnnexDeed AnnexCase [.givesTunnelInUplinkEndpoint, .givesTunnelInDownlinkEndpoint, .givesHeaderRemoval, .givesHeaderCreation]) where
  sources := [⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfLeavesTheTunnelsOut.table = true
  demands x := x.done = false
  respected := ⟨.givesTunnelInUplinkEndpoint, [.requestForUlCl], false⟩
  broken := ⟨.givesTunnelInUplinkEndpoint, [.requestForUlCl], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfLeavesTheTunnelsOut.watch : Watch smfLeavesTheTunnelsOut where read := annexConducts [.givesTunnelInUplinkEndpoint, .givesTunnelInDownlinkEndpoint, .givesHeaderRemoval, .givesHeaderCreation]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def iSmfCompletesTheRules.table : List (Line AnnexDeed AnnexCase) := [(.mapsEndpoints, [.instructionsReceived], []), (.updatesAnchorEndpoint, [.instructionsReceived, .endpointNeedsUpdate], []), (.addsHeaderRemoval, [.instructionsReceived], []), (.addsHeaderCreation, [.instructionsReceived], []), (.addsNetworkInstance, [.instructionsReceived, .networkInstanceNeeded], []), (.addsN9Information, [.instructionsReceived, .separateUpfs], []), (.findsAnchorByDnai, [.instructionsReceived, .severalAnchors], []), (.overwritesApplyAction, [.instructionsReceived], [])]
/-- The I-SMF maps the traffic endpoints to its own, and updates the downlink one of the local anchor if necessary. It adds the Outer Header Removal to the UL PDR of the UL CL, and the Outer Header Creation towards the 5G-AN to its downlink, with a Network Instance if needed; the N9 information if the two UPFs are different. With several anchors it finds the one meant by the DNAI. It overwrites the Apply Action of the DL FAR by the state of the user plane connection. -/
abbrev iSmfCompletesTheRules : Rule (Conduct AnnexDeed AnnexCase [.mapsEndpoints, .updatesAnchorEndpoint, .addsHeaderRemoval, .addsHeaderCreation, .addsNetworkInstance, .addsN9Information, .findsAnchorByDnai, .overwritesApplyAction]) where
  sources := [⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called iSmfCompletesTheRules.table = true
  demands x := x.done = true
  respected := ⟨.mapsEndpoints, [.instructionsReceived], true⟩
  broken := ⟨.mapsEndpoints, [.instructionsReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iSmfCompletesTheRules.watch : Watch iSmfCompletesTheRules where read := annexConducts [.mapsEndpoints, .updatesAnchorEndpoint, .addsHeaderRemoval, .addsHeaderCreation, .addsNetworkInstance, .addsN9Information, .findsAnchorByDnai, .overwritesApplyAction]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def iSmfAnswersForTheUpfs.table : List (Line AnnexDeed AnnexCase) := [(.answersForBothUpfs, [.instructionsReceived], []), (.answersDeletions, [.deletionsReceived], []), (.answersEachChange, [.changeRequestsReceived], []), (.reportsUsage, [.usageAsked], []), (.answersModification, [.modificationReceived], [])]
/-- The I-SMF returns to the SMF a PFCP response for each request: for the establishment and the deletion of both UPFs, for each request of a change of the offload, and for a modification. It reports the usage as 29.244 says elsewhere. -/
abbrev iSmfAnswersForTheUpfs : Rule (Conduct AnnexDeed AnnexCase [.answersForBothUpfs, .answersDeletions, .answersEachChange, .reportsUsage, .answersModification]) where
  sources := [⟨"29.244", "D.2.1"⟩, ⟨"29.244", "D.2.2"⟩, ⟨"29.244", "D.2.3"⟩, ⟨"29.244", "D.2.4"⟩, ⟨"29.244", "D.2.5"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called iSmfAnswersForTheUpfs.table = true
  demands x := x.done = true
  respected := ⟨.answersForBothUpfs, [.instructionsReceived], true⟩
  broken := ⟨.answersForBothUpfs, [.instructionsReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iSmfAnswersForTheUpfs.watch : Watch iSmfAnswersForTheUpfs where read := annexConducts [.answersForBothUpfs, .answersDeletions, .answersEachChange, .reportsUsage, .answersModification]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfIdentityMayBePassedOn.table : List (Line AnnexDeed AnnexCase) := [(.passesNodeIdAndSeid, [.instructionsReceived], [])]
/-- The Node ID and the UP F-SEID in the establishment responses may be those of the UL CL and the local anchor. -/
abbrev upfIdentityMayBePassedOn : Rule (Conduct AnnexDeed AnnexCase [.passesNodeIdAndSeid]) where
  sources := [⟨"29.244", "D.2.1"⟩]
  strength := .may
  actors := ["I-SMF"]
  applies x := x.called upfIdentityMayBePassedOn.table = true
  demands x := x.done = true
  respected := ⟨.passesNodeIdAndSeid, [.instructionsReceived], true⟩
  broken := ⟨.passesNodeIdAndSeid, [.instructionsReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfIdentityMayBePassedOn.watch : Watch upfIdentityMayBePassedOn where read := annexConducts [.passesNodeIdAndSeid]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def createdItemsAreNotGiven.table : List (Line AnnexDeed AnnexCase) := [(.givesCreatedItems, [.instructionsReceived], [])]
/-- These responses have no Created PDR and no Created Traffic Endpoint. -/
abbrev createdItemsAreNotGiven : Rule (Conduct AnnexDeed AnnexCase [.givesCreatedItems]) where
  sources := [⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called createdItemsAreNotGiven.table = true
  demands x := x.done = false
  respected := ⟨.givesCreatedItems, [.instructionsReceived], false⟩
  broken := ⟨.givesCreatedItems, [.instructionsReceived], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdItemsAreNotGiven.watch : Watch createdItemsAreNotGiven where read := annexConducts [.givesCreatedItems]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfFollowsTheChanges.table : List (Line AnnexDeed AnnexCase) := [(.deletesForBothUpfs, [.removalIndicated], []), (.establishesForNewDnai, [.offloadChangeIndicated], []), (.deletesForOldDnai, [.offloadChangeIndicated], []), (.modifiesUlCl, [.offloadChangeIndicated, .ulClChangeNeeded], [])]
/-- When the I-SMF says that it removes the UL CL and the local anchor, the SMF sends two PFCP Session Deletion Requests. For a change of the offload, it sends an establishment request for the new DNAI, a deletion request for the old one, and a modification request for the UL CL if needed. -/
abbrev smfFollowsTheChanges : Rule (Conduct AnnexDeed AnnexCase [.deletesForBothUpfs, .establishesForNewDnai, .deletesForOldDnai, .modifiesUlCl]) where
  sources := [⟨"29.244", "D.2.2"⟩, ⟨"29.244", "D.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfFollowsTheChanges.table = true
  demands x := x.done = true
  respected := ⟨.deletesForBothUpfs, [.removalIndicated], true⟩
  broken := ⟨.deletesForBothUpfs, [.removalIndicated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFollowsTheChanges.watch : Watch smfFollowsTheChanges where read := annexConducts [.deletesForBothUpfs, .establishesForNewDnai, .deletesForOldDnai, .modifiesUlCl]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayAskAndUpdate.table : List (Line AnnexDeed AnnexCase) := [(.asksForUsage, [.sessionOffloaded], []), (.sendsUpdatedRules, [.sessionOffloaded], [])]
/-- The SMF may ask the I-SMF for usage reports, and may send it updated rules for the UL CL or the local anchor. -/
abbrev smfMayAskAndUpdate : Rule (Conduct AnnexDeed AnnexCase [.asksForUsage, .sendsUpdatedRules]) where
  sources := [⟨"29.244", "D.2.4"⟩, ⟨"29.244", "D.2.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayAskAndUpdate.table = true
  demands x := x.done = true
  respected := ⟨.asksForUsage, [.sessionOffloaded], true⟩
  broken := ⟨.asksForUsage, [.sessionOffloaded], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayAskAndUpdate.watch : Watch smfMayAskAndUpdate where read := annexConducts [.asksForUsage, .sendsUpdatedRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def releaseGivesTheLastUsage.table : List (Line AnnexDeed AnnexCase) := [(.deletesInUpfsFirst, [.sessionOffloaded, .releaseByRequest], []), (.reportsInRelease, [.sessionOffloaded, .releaseByRequest, .usageToReport], []), (.updatesBeforeRelease, [.sessionOffloaded, .releaseByRequest, .moreUsageToReport], []), (.answersDeletionInUpdate, [.sessionOffloaded, .releaseUpdateReceived], []), (.sendsMoreReports, [.sessionOffloaded, .moreReportsAnnounced], [])]
/-- Before a Release Request, the I-SMF deletes the PFCP sessions in the UL CL and the local anchor to get their usage; it puts a PFCP Session Report Request for each in the Release Request if there is usage to report, and sends Update Requests before if there is more. When the SMF triggers the release, the I-SMF answers with the PFCP Session Deletion Responses, and sends more Update Requests if these said that more reports would come. -/
abbrev releaseGivesTheLastUsage : Rule (Conduct AnnexDeed AnnexCase [.deletesInUpfsFirst, .reportsInRelease, .updatesBeforeRelease, .answersDeletionInUpdate, .sendsMoreReports]) where
  sources := [⟨"29.244", "D.2.6"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called releaseGivesTheLastUsage.table = true
  demands x := x.done = true
  respected := ⟨.deletesInUpfsFirst, [.sessionOffloaded, .releaseByRequest], true⟩
  broken := ⟨.deletesInUpfsFirst, [.sessionOffloaded, .releaseByRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseGivesTheLastUsage.watch : Watch releaseGivesTheLastUsage where read := annexConducts [.deletesInUpfsFirst, .reportsInRelease, .updatesBeforeRelease, .answersDeletionInUpdate, .sendsMoreReports]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def iSmfMayReportInUpdates.table : List (Line AnnexDeed AnnexCase) := [(.reportsInUpdate, [.sessionOffloaded, .releaseByUpdate, .usageToReport], []), (.announcesMoreReports, [.sessionOffloaded, .releaseUpdateReceived], [])]
/-- An Update Request that asks for the release may have the PFCP Session Report Requests. A PFCP Session Deletion Response may say that more usage reports are to come. -/
abbrev iSmfMayReportInUpdates : Rule (Conduct AnnexDeed AnnexCase [.reportsInUpdate, .announcesMoreReports]) where
  sources := [⟨"29.244", "D.2.6"⟩]
  strength := .may
  actors := ["I-SMF"]
  applies x := x.called iSmfMayReportInUpdates.table = true
  demands x := x.done = true
  respected := ⟨.reportsInUpdate, [.sessionOffloaded, .releaseByUpdate, .usageToReport], true⟩
  broken := ⟨.reportsInUpdate, [.sessionOffloaded, .releaseByUpdate, .usageToReport], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iSmfMayReportInUpdates.watch : Watch iSmfMayReportInUpdates where read := annexConducts [.reportsInUpdate, .announcesMoreReports]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfCompletesTheRelease.table : List (Line AnnexDeed AnnexCase) := [(.answersInRelease, [.sessionOffloaded, .releaseRequestReceived, .reportsInTheRequest], []), (.takesSessionsAsDeleted, [.sessionOffloaded, .releaseRequestReceived], []), (.answersInUpdate, [.sessionOffloaded, .updateRequestReceived, .reportsInTheRequest], []), (.deletesInUpdate, [.sessionOffloaded, .releaseTriggeredBySmf], []), (.answersMoreReports, [.sessionOffloaded, .moreReportsReceived], []), (.tellsReleaseAtTheEnd, [.sessionOffloaded, .lastReportReceived], [])]
/-- The SMF answers the PFCP Session Report Requests in its Release Response or Update Response. After a Release Request it takes the PFCP sessions of the UL CL and the local anchor as deleted. When it triggers the release itself, its Update Request has the two PFCP Session Deletion Requests, and after the last usage report it tells the I-SMF that the PDU session is released. -/
abbrev smfCompletesTheRelease : Rule (Conduct AnnexDeed AnnexCase [.answersInRelease, .takesSessionsAsDeleted, .answersInUpdate, .deletesInUpdate, .answersMoreReports, .tellsReleaseAtTheEnd]) where
  sources := [⟨"29.244", "D.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfCompletesTheRelease.table = true
  demands x := x.done = true
  respected := ⟨.answersInRelease, [.sessionOffloaded, .releaseRequestReceived, .reportsInTheRequest], true⟩
  broken := ⟨.answersInRelease, [.sessionOffloaded, .releaseRequestReceived, .reportsInTheRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfCompletesTheRelease.watch : Watch smfCompletesTheRelease where read := annexConducts [.answersInRelease, .takesSessionsAsDeleted, .answersInUpdate, .deletesInUpdate, .answersMoreReports, .tellsReleaseAtTheEnd]

end FiveG.UserPlane
