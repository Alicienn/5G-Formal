import FiveG.UserPlane.AnnexEvents

/-! The rules of 29.244 D.2.7 and D.2.8: the UL CL and the local anchor change together, with one I-SMF or two. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMovesBothUpfs.table : List (Line AnnexDeed AnnexCase) := [(.asksForNewUpfs, [.oneISmf, .changeOfBothIndicated], []), (.asksForNewUpfs, [.oneISmf, .insertionOfNewIndicated], []), (.asksForNewUpfs, [.twoISmfs, .targetInsertionIndicated], []), (.deletesForOldUpfs, [.oneISmf, .changeOfBothIndicated], []), (.deletesForOldUpfs, [.oneISmf, .insertionOfNewIndicated, .continuityNotRequired], [.continuityRequired]), (.deletesForOldUpfs, [.oneISmf, .removalOfOldIndicated], []), (.deletesAtTheSource, [.twoISmfs, .removalBySourceIndicated], [])]
/-- For a new UL CL and local anchor in place of the old ones, the SMF sends establishment requests for the new ones. It sends the deletion requests for the old ones at the same time after a change, or after an insertion without data forwarding for the EAS session continuity; with this forwarding or with a new I-SMF, only when the I-SMF of the old ones says that it removes them. -/
abbrev smfMovesBothUpfs : Rule (Conduct AnnexDeed AnnexCase [.asksForNewUpfs, .deletesForOldUpfs, .deletesAtTheSource]) where
  sources := [⟨"29.244", "D.2.7"⟩, ⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfMovesBothUpfs.table = true
  demands x := x.done = true
  respected := ⟨.asksForNewUpfs, [.oneISmf, .changeOfBothIndicated], true⟩
  broken := ⟨.asksForNewUpfs, [.oneISmf, .changeOfBothIndicated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMovesBothUpfs.watch : Watch smfMovesBothUpfs where read := annexConducts [.asksForNewUpfs, .deletesForOldUpfs, .deletesAtTheSource]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oldUpfsStayForTheForwarding.table : List (Line AnnexDeed AnnexCase) := [(.deletesForOldUpfs, [.oneISmf, .insertionOfNewIndicated, .continuityRequired], [.continuityNotRequired, .changeOfBothIndicated, .removalOfOldIndicated])]
/-- After an insertion with this data forwarding, the SMF does not delete the sessions of the old ones before the I-SMF says that it removes them. -/
abbrev oldUpfsStayForTheForwarding : Rule (Conduct AnnexDeed AnnexCase [.deletesForOldUpfs]) where
  sources := [⟨"29.244", "D.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called oldUpfsStayForTheForwarding.table = true
  demands x := x.done = false
  respected := ⟨.deletesForOldUpfs, [.oneISmf, .insertionOfNewIndicated, .continuityRequired], false⟩
  broken := ⟨.deletesForOldUpfs, [.oneISmf, .insertionOfNewIndicated, .continuityRequired], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldUpfsStayForTheForwarding.watch : Watch oldUpfsStayForTheForwarding where read := annexConducts [.deletesForOldUpfs]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfAsksForTheForwarding.table : List (Line AnnexDeed AnnexCase) := [(.givesForwardingPdr, [.oneISmf, .bothSupportN9fsc, .continuityRequired], []), (.givesForwardingFar, [.oneISmf, .bothSupportN9fsc, .continuityRequired], []), (.givesForwardingInUpdate, [.oneISmf, .bothSupportN9fsc, .continuityRequired], [])]
/-- When both SMFs support N9FSC and the data forwarding is required, the SMF gives in the request for the new UL CL the UL PDRs and one UL FAR for the traffic to the old UL CL; and in the Update Request the indication, the Rule IDs and the timer. -/
abbrev smfAsksForTheForwarding : Rule (Conduct AnnexDeed AnnexCase [.givesForwardingPdr, .givesForwardingFar, .givesForwardingInUpdate]) where
  sources := [⟨"29.244", "D.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfAsksForTheForwarding.table = true
  demands x := x.done = true
  respected := ⟨.givesForwardingPdr, [.oneISmf, .bothSupportN9fsc, .continuityRequired], true⟩
  broken := ⟨.givesForwardingPdr, [.oneISmf, .bothSupportN9fsc, .continuityRequired], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAsksForTheForwarding.watch : Watch smfAsksForTheForwarding where read := annexConducts [.givesForwardingPdr, .givesForwardingFar, .givesForwardingInUpdate]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def iSmfSetsTheForwardingUp.table : List (Line AnnexDeed AnnexCase) := [(.addsRemovalToForwarding, [.oneISmf, .forwardingRulesReceived], []), (.pointsForwardingToOldTunnel, [.oneISmf, .forwardingRulesReceived, .oldTunnelReusable], []), (.receivesForwardedDownlink, [.oneISmf, .forwardingRulesReceived], []), (.assignsForwardingTunnel, [.oneISmf, .forwardingRulesReceived], []), (.turnsOldDownlink, [.oneISmf, .forwardingRulesReceived], []), (.watchesOldTunnel, [.oneISmf, .forwardingRulesReceived], []), (.updatesOldUplinkPdrs, [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel], []), (.pointsForwardingToNewTunnel, [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel], []), (.addsInstanceToForwarding, [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel, .networkInstanceNeeded], [])]
/-- The I-SMF completes these rules for the new UL CL, sends the uplink to the old N3 F-TEID if it can be used again, and lets the new UL CL receive the downlink from the old one on a new N9 F-TEID. In the old UL CL it sends the downlink to this F-TEID and asks for a report of the inactivity. If the old UL CL assigns a new F-TEID, the I-SMF updates its UL PDRs and sends the uplink of the new UL CL there. -/
abbrev iSmfSetsTheForwardingUp : Rule (Conduct AnnexDeed AnnexCase [.addsRemovalToForwarding, .pointsForwardingToOldTunnel, .receivesForwardedDownlink, .assignsForwardingTunnel, .turnsOldDownlink, .watchesOldTunnel, .updatesOldUplinkPdrs, .pointsForwardingToNewTunnel, .addsInstanceToForwarding]) where
  sources := [⟨"29.244", "D.2.7"⟩]
  strength := .must
  actors := ["I-SMF", "UPF"]
  applies x := x.called iSmfSetsTheForwardingUp.table = true
  demands x := x.done = true
  respected := ⟨.addsRemovalToForwarding, [.oneISmf, .forwardingRulesReceived], true⟩
  broken := ⟨.addsRemovalToForwarding, [.oneISmf, .forwardingRulesReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iSmfSetsTheForwardingUp.watch : Watch iSmfSetsTheForwardingUp where read := annexConducts [.addsRemovalToForwarding, .pointsForwardingToOldTunnel, .receivesForwardedDownlink, .assignsForwardingTunnel, .turnsOldDownlink, .watchesOldTunnel, .updatesOldUplinkPdrs, .pointsForwardingToNewTunnel, .addsInstanceToForwarding]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def iSmfEndsTheMove.table : List (Line AnnexDeed AnnexCase) := [(.answersForAllUpfs, [.oneISmf, .allFourRequestsReceived], []), (.removesForwardingAndOldUpfs, [.oneISmf, .oldRemovalReceived, .continuityRequired], []), (.removesOldSessions, [.twoISmfs, .oldRemovalReceived], [])]
/-- The I-SMF answers the two establishment and two deletion requests when it receives them together. After the forwarding, it removes the UL PDRs for it from the new UL CL, and the PFCP sessions in the old UPFs; a source I-SMF removes the latter. -/
abbrev iSmfEndsTheMove : Rule (Conduct AnnexDeed AnnexCase [.answersForAllUpfs, .removesForwardingAndOldUpfs, .removesOldSessions]) where
  sources := [⟨"29.244", "D.2.7"⟩, ⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called iSmfEndsTheMove.table = true
  demands x := x.done = true
  respected := ⟨.answersForAllUpfs, [.oneISmf, .allFourRequestsReceived], true⟩
  broken := ⟨.answersForAllUpfs, [.oneISmf, .allFourRequestsReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iSmfEndsTheMove.watch : Watch iSmfEndsTheMove where read := annexConducts [.answersForAllUpfs, .removesForwardingAndOldUpfs, .removesOldSessions]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def targetMayBeAskedToForward.table : List (Line AnnexDeed AnnexCase) := [(.asksTargetForContinuity, [.twoISmfs, .targetInsertionIndicated], [])]
/-- For the EAS session continuity, the SMF may give the target I-SMF the additional information for the N9 forwarding. -/
abbrev targetMayBeAskedToForward : Rule (Conduct AnnexDeed AnnexCase [.asksTargetForContinuity]) where
  sources := [⟨"29.244", "D.2.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called targetMayBeAskedToForward.table = true
  demands x := x.done = true
  respected := ⟨.asksTargetForContinuity, [.twoISmfs, .targetInsertionIndicated], true⟩
  broken := ⟨.asksTargetForContinuity, [.twoISmfs, .targetInsertionIndicated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetMayBeAskedToForward.watch : Watch targetMayBeAskedToForward where read := annexConducts [.asksTargetForContinuity]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def targetISmfForwards.table : List (Line AnnexDeed AnnexCase) := [(.mapsTheForwardingRules, [.twoISmfs, .forwardingRulesReceived], []), (.watchesNewTunnel, [.twoISmfs, .forwardingRulesReceived], []), (.asksSourceForTunnel, [.twoISmfs, .forwardingRulesReceived], []), (.updatesForwardingFar, [.twoISmfs, .sourceAnswered], []), (.releasesForwardingRules, [.twoISmfs, .inactivityOfNew], [])]
/-- The target I-SMF maps these rules as in D.2.7, has the new UL CL watch the inactivity of the traffic to and from the old one, and asks the source I-SMF for the N9 forwarding tunnel. It puts the F-TEID that it receives in the UL FAR for the forwarding, and releases the PDRs of the forwarding when the new UL CL reports the inactivity. -/
abbrev targetISmfForwards : Rule (Conduct AnnexDeed AnnexCase [.mapsTheForwardingRules, .watchesNewTunnel, .asksSourceForTunnel, .updatesForwardingFar, .releasesForwardingRules]) where
  sources := [⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called targetISmfForwards.table = true
  demands x := x.done = true
  respected := ⟨.mapsTheForwardingRules, [.twoISmfs, .forwardingRulesReceived], true⟩
  broken := ⟨.mapsTheForwardingRules, [.twoISmfs, .forwardingRulesReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetISmfForwards.watch : Watch targetISmfForwards where read := annexConducts [.mapsTheForwardingRules, .watchesNewTunnel, .asksSourceForTunnel, .updatesForwardingFar, .releasesForwardingRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sourceISmfForwards.table : List (Line AnnexDeed AnnexCase) := [(.turnsOldDownlink, [.twoISmfs, .continuityAskedOfSource], []), (.watchesOldTunnel, [.twoISmfs, .continuityAskedOfSource], []), (.answersWithTunnel, [.twoISmfs, .continuityAskedOfSource], [])]
/-- The source I-SMF sends the downlink of the old UL CL to the F-TEID of the new one, has the old one report the inactivity of the tunnel, and gives its information to the target I-SMF. -/
abbrev sourceISmfForwards : Rule (Conduct AnnexDeed AnnexCase [.turnsOldDownlink, .watchesOldTunnel, .answersWithTunnel]) where
  sources := [⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called sourceISmfForwards.table = true
  demands x := x.done = true
  respected := ⟨.turnsOldDownlink, [.twoISmfs, .continuityAskedOfSource], true⟩
  broken := ⟨.turnsOldDownlink, [.twoISmfs, .continuityAskedOfSource], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceISmfForwards.watch : Watch sourceISmfForwards where read := annexConducts [.turnsOldDownlink, .watchesOldTunnel, .answersWithTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sourceMayReuseItsTunnel.table : List (Line AnnexDeed AnnexCase) := [(.reusesOldUplinkTunnel, [.twoISmfs, .continuityAskedOfSource, .oldTunnelReusable], []), (.givesNewUplinkTunnel, [.twoISmfs, .continuityAskedOfSource], [])]
/-- The F-TEID may be the old N3 UL F-TEID if it can be used again, or a new one that the old UL CL assigned. -/
abbrev sourceMayReuseItsTunnel : Rule (Conduct AnnexDeed AnnexCase [.reusesOldUplinkTunnel, .givesNewUplinkTunnel]) where
  sources := [⟨"29.244", "D.2.8"⟩]
  strength := .may
  actors := ["I-SMF"]
  applies x := x.called sourceMayReuseItsTunnel.table = true
  demands x := x.done = true
  respected := ⟨.reusesOldUplinkTunnel, [.twoISmfs, .continuityAskedOfSource, .oldTunnelReusable], true⟩
  broken := ⟨.reusesOldUplinkTunnel, [.twoISmfs, .continuityAskedOfSource, .oldTunnelReusable], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceMayReuseItsTunnel.watch : Watch sourceMayReuseItsTunnel where read := annexConducts [.reusesOldUplinkTunnel, .givesNewUplinkTunnel]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def moveIsIndicated.table : List (Line AnnexDeed AnnexCase) := [(.indicatesInsertion, [.replacementReady, .bothSupportN9fsc], [.oneLacksN9fsc]), (.indicatesBothChanged, [.replacementReady, .oneLacksN9fsc], [.bothSupportN9fsc]), (.indicatesInsertion, [.targetReady], []), (.indicatesRemoval, [.inactivityOfOld], [])]
/-- For a new UL CL and local anchor in place of its old ones, the I-SMF tells the SMF of an insertion if both support N9FSC, and of a change otherwise. A target I-SMF tells of an insertion. The I-SMF of the old ones tells that it removes them when the old UL CL reports the forwarding tunnel inactive. -/
abbrev moveIsIndicated : Rule (Conduct AnnexDeed AnnexCase [.indicatesInsertion, .indicatesBothChanged, .indicatesRemoval]) where
  sources := [⟨"29.244", "D.2.7"⟩, ⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called moveIsIndicated.table = true
  demands x := x.done = true
  respected := ⟨.indicatesInsertion, [.replacementReady, .bothSupportN9fsc], true⟩
  broken := ⟨.indicatesInsertion, [.replacementReady, .bothSupportN9fsc], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveIsIndicated.watch : Watch moveIsIndicated where read := annexConducts [.indicatesInsertion, .indicatesBothChanged, .indicatesRemoval]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def forwardingRulesHaveTheirInterfaces.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.forwardingPdr, [.continuityRequired], [], [.equals .sourceInterface [0], .copies .endpointId .uplinkEndpointId, .lacks .headerRemoval]), (.forwardingPdr, [.continuityRequired, .sameDetection], [], [.has .precedence, .below .precedence .offloadPrecedence]), (.forwardingFar, [.continuityRequired], [], [.equals .destinationInterface [1], .equals .applyAction [2], .lacks .headerCreation])]
/-- The UL PDRs for the traffic to the old UL CL have the Source Interface Access and the uplink traffic endpoint, no Outer Header Removal, and a higher precedence, that is a smaller value, than the UL PDR for the offload if they detect the same. Their UL FAR forwards with the Destination Interface Core, and has no Outer Header Creation. -/
abbrev forwardingRulesHaveTheirInterfaces : Rule (Writing AnnexMessage AnnexItem AnnexCase [.forwardingPdr, .forwardingFar]) where
  sources := [⟨"29.244", "D.2.7"⟩, ⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called forwardingRulesHaveTheirInterfaces.table = true ∧ x.sent = true
  demands x := x.fits forwardingRulesHaveTheirInterfaces.table = true
  respected := ⟨.forwardingPdr, [.continuityRequired], [(.uplinkEndpointId, [21])], [(.sourceInterface, [0]), (.endpointId, [21])], true⟩
  broken := ⟨.forwardingPdr, [.continuityRequired], [(.uplinkEndpointId, [21])], [(.sourceInterface, [1]), (.endpointId, [21])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingRulesHaveTheirInterfaces.watch : Watch forwardingRulesHaveTheirInterfaces where read := annexWritings [.forwardingPdr, .forwardingFar]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def forwardingRequestIsComplete.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.forwardingRequest, [.oneISmf, .bothSupportN9fsc, .continuityRequired], [], [.has .forwardingMark, .copies .ruleIds .forwardingRuleIds, .has .timer]), (.remoteAnchorTunnel, [.oneISmf, .changeOfBothIndicated], [], [.copies .tunnel .newUlClDownlinkTunnel]), (.remoteAnchorTunnel, [.oneISmf, .insertionOfNewIndicated], [], [.copies .tunnel .newUlClDownlinkTunnel])]
/-- The Update Request says that the forwarding tunnel is required, and has the Rule IDs of these UL PDRs and the timer. The SMF gives PSA1 the tunnel information of the new UL CL for the downlink. -/
abbrev forwardingRequestIsComplete : Rule (Writing AnnexMessage AnnexItem AnnexCase [.forwardingRequest, .remoteAnchorTunnel]) where
  sources := [⟨"29.244", "D.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called forwardingRequestIsComplete.table = true
  demands x := x.sent = true ∧ x.fits forwardingRequestIsComplete.table = true
  respected := ⟨.forwardingRequest, [.oneISmf, .bothSupportN9fsc, .continuityRequired], [(.forwardingRuleIds, [11])], [(.ruleIds, [11]), (.forwardingMark, [1]), (.timer, [61])], true⟩
  broken := ⟨.forwardingRequest, [.oneISmf, .bothSupportN9fsc, .continuityRequired], [(.forwardingRuleIds, [11])], [(.ruleIds, [11]), (.timer, [61])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingRequestIsComplete.watch : Watch forwardingRequestIsComplete where read := annexWritings [.forwardingRequest, .remoteAnchorTunnel]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def forwardingGoesThroughTheTunnel.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.newUlClForwarding, [.oneISmf, .forwardingRulesReceived, .oldTunnelReusable], [.oldUlClAssignsTunnel, .twoISmfs], [.copies .headerCreation .oldUplinkFteid]), (.newUlClForwarding, [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel], [.twoISmfs], [.copies .headerCreation .newUplinkFteid]), (.newUlClForwarding, [.twoISmfs, .sourceAnswered], [.oneISmf], [.copies .headerCreation .fteidOfTheSource]), (.oldUlClForwarding, [.oneISmf, .forwardingRulesReceived], [], [.copies .headerCreation .forwardingFteid]), (.oldUlClForwarding, [.twoISmfs, .continuityAskedOfSource], [], [.copies .headerCreation .forwardingFteid]), (.oldUlClTimer, [.oneISmf, .forwardingRulesReceived], [], [.copies .timer .timerReceived]), (.oldUlClTimer, [.twoISmfs, .continuityAskedOfSource], [], [.copies .timer .timerReceived]), (.newUlClTimer, [.twoISmfs, .forwardingRulesReceived], [], [.copies .timer .timerReceived])]
/-- The uplink of the new UL CL for the old one goes to the old N3 F-TEID if it is used again, to the new F-TEID that the old UL CL assigned, or to the F-TEID received from a source I-SMF. The downlink of the old UL CL goes to the F-TEID that the new one assigned. The inactivity timer of each is the one received. -/
abbrev forwardingGoesThroughTheTunnel : Rule (Writing AnnexMessage AnnexItem AnnexCase [.newUlClForwarding, .oldUlClForwarding, .oldUlClTimer, .newUlClTimer]) where
  sources := [⟨"29.244", "D.2.7"⟩, ⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called forwardingGoesThroughTheTunnel.table = true
  demands x := x.sent = true ∧ x.fits forwardingGoesThroughTheTunnel.table = true
  respected := ⟨.newUlClForwarding, [.oneISmf, .forwardingRulesReceived, .oldTunnelReusable], [(.oldUplinkFteid, [39])], [(.headerCreation, [39])], true⟩
  broken := ⟨.newUlClForwarding, [.oneISmf, .forwardingRulesReceived, .oldTunnelReusable], [(.oldUplinkFteid, [39])], [(.headerCreation, [40])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingGoesThroughTheTunnel.watch : Watch forwardingGoesThroughTheTunnel where read := annexWritings [.newUlClForwarding, .oldUlClForwarding, .oldUlClTimer, .newUlClTimer]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def sourceIsToldOfTheTunnel.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.requestToSource, [.twoISmfs, .forwardingRulesReceived], [], [.has .forwardingMark, .copies .tunnel .forwardingFteid, .copies .timer .timerReceived])]
/-- The request of the target I-SMF to the source I-SMF says that the forwarding tunnel is required, and has the F-TEID of the new UL CL for it and the timer received. -/
abbrev sourceIsToldOfTheTunnel : Rule (Writing AnnexMessage AnnexItem AnnexCase [.requestToSource]) where
  sources := [⟨"29.244", "D.2.8"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called sourceIsToldOfTheTunnel.table = true ∧ x.sent = true
  demands x := x.fits sourceIsToldOfTheTunnel.table = true
  respected := ⟨.requestToSource, [.twoISmfs, .forwardingRulesReceived], [(.forwardingFteid, [65]), (.timerReceived, [61])], [(.tunnel, [65]), (.timer, [61]), (.forwardingMark, [1])], true⟩
  broken := ⟨.requestToSource, [.twoISmfs, .forwardingRulesReceived], [(.forwardingFteid, [65]), (.timerReceived, [61])], [(.tunnel, [65]), (.timer, [61])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceIsToldOfTheTunnel.watch : Watch sourceIsToldOfTheTunnel where read := annexWritings [.requestToSource]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def forwardingRulesAreRemoved.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.forwardingRemoval, [.oneISmf, .oldRemovalReceived, .continuityRequired], [], [.copies .ruleIds .forwardingRuleIds])]
/-- The UL PDRs that the I-SMF removes from the new UL CL after the forwarding are those of the Rule IDs received. -/
abbrev forwardingRulesAreRemoved : Rule (Writing AnnexMessage AnnexItem AnnexCase [.forwardingRemoval]) where
  sources := [⟨"29.244", "D.2.7"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called forwardingRulesAreRemoved.table = true
  demands x := x.sent = true ∧ x.fits forwardingRulesAreRemoved.table = true
  respected := ⟨.forwardingRemoval, [.oneISmf, .oldRemovalReceived, .continuityRequired], [(.forwardingRuleIds, [11])], [(.ruleIds, [11])], true⟩
  broken := ⟨.forwardingRemoval, [.oneISmf, .oldRemovalReceived, .continuityRequired], [(.forwardingRuleIds, [11])], [(.ruleIds, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingRulesAreRemoved.watch : Watch forwardingRulesAreRemoved where read := annexWritings [.forwardingRemoval]

end FiveG.UserPlane
