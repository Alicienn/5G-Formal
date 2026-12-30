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
def smfAsksForTheForwarding.table : List (Line AnnexDeed AnnexCase) := [(.givesForwardingPdr, [.oneISmf, .bothSupportN9fsc, .continuityRequired], []), (.givesForwardingFar, [.oneISmf, .bothSupportN9fsc, .continuityRequired], []), (.ranksForwardingFirst, [.oneISmf, .bothSupportN9fsc, .continuityRequired, .sameDetection], []), (.givesForwardingInUpdate, [.oneISmf, .bothSupportN9fsc, .continuityRequired], [])]
/-- When both SMFs support N9FSC and the data forwarding is required, the SMF gives in the request for the new UL CL the UL PDRs, of higher precedence than those for the offload when they detect the same, and one UL FAR for the traffic to the old UL CL; and in the Update Request the indication, the Rule IDs and the timer. -/
abbrev smfAsksForTheForwarding : Rule (Conduct AnnexDeed AnnexCase [.givesForwardingPdr, .givesForwardingFar, .ranksForwardingFirst, .givesForwardingInUpdate]) where
  sources := [⟨"29.244", "D.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfAsksForTheForwarding.table = true
  demands x := x.done = true
  respected := ⟨.givesForwardingPdr, [.oneISmf, .bothSupportN9fsc, .continuityRequired], true⟩
  broken := ⟨.givesForwardingPdr, [.oneISmf, .bothSupportN9fsc, .continuityRequired], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAsksForTheForwarding.watch : Watch smfAsksForTheForwarding where read := annexConducts [.givesForwardingPdr, .givesForwardingFar, .ranksForwardingFirst, .givesForwardingInUpdate]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfLeavesForwardingTunnelsOut.table : List (Line AnnexDeed AnnexCase) := [(.removesHeaderInForwarding, [.continuityRequired], []), (.createsHeaderInForwarding, [.continuityRequired], [])]
/-- These UL PDRs have no Outer Header Removal, and this UL FAR no Outer Header Creation. -/
abbrev smfLeavesForwardingTunnelsOut : Rule (Conduct AnnexDeed AnnexCase [.removesHeaderInForwarding, .createsHeaderInForwarding]) where
  sources := [⟨"29.244", "D.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfLeavesForwardingTunnelsOut.table = true
  demands x := x.done = false
  respected := ⟨.removesHeaderInForwarding, [.continuityRequired], false⟩
  broken := ⟨.removesHeaderInForwarding, [.continuityRequired], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfLeavesForwardingTunnelsOut.watch : Watch smfLeavesForwardingTunnelsOut where read := annexConducts [.removesHeaderInForwarding, .createsHeaderInForwarding]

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

end FiveG.UserPlane
