import FiveG.UserPlane.OffloadRelocation

/-! The rules of `OffloadRelocation.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def offloadRelocationCourse1 : List Event := [
  annexSays 1 "smf" .asksForNewUpfs [.oneISmf, .changeOfBothIndicated] true,
  annexSays 2 "smf" .asksForNewUpfs [.oneISmf, .insertionOfNewIndicated] true,
  annexSays 3 "smf" .asksForNewUpfs [.twoISmfs, .targetInsertionIndicated] true,
  annexSays 4 "smf" .deletesForOldUpfs [.oneISmf, .changeOfBothIndicated] true,
  annexSays 5 "smf" .deletesForOldUpfs [.oneISmf, .insertionOfNewIndicated, .continuityNotRequired] true,
  annexSays 6 "smf" .deletesForOldUpfs [.oneISmf, .removalOfOldIndicated] true,
  annexSays 7 "smf" .deletesAtTheSource [.twoISmfs, .removalBySourceIndicated] true,
  annexSays 8 "smf" .deletesForOldUpfs [.oneISmf, .insertionOfNewIndicated, .continuityRequired] false,
  annexSays 9 "smf" .givesForwardingPdr [.oneISmf, .bothSupportN9fsc, .continuityRequired] true,
  annexSays 10 "smf" .givesForwardingFar [.oneISmf, .bothSupportN9fsc, .continuityRequired] true,
  annexSays 11 "smf" .givesForwardingInUpdate [.oneISmf, .bothSupportN9fsc, .continuityRequired] true,
  annexSays 12 "i-smf" .addsRemovalToForwarding [.oneISmf, .forwardingRulesReceived] true,
  annexSays 13 "i-smf" .pointsForwardingToOldTunnel [.oneISmf, .forwardingRulesReceived, .oldTunnelReusable] true,
  annexSays 14 "i-smf" .receivesForwardedDownlink [.oneISmf, .forwardingRulesReceived] true,
  annexSays 15 "i-smf" .assignsForwardingTunnel [.oneISmf, .forwardingRulesReceived] true,
  annexSays 16 "i-smf" .turnsOldDownlink [.oneISmf, .forwardingRulesReceived] true,
  annexSays 17 "i-smf" .watchesOldTunnel [.oneISmf, .forwardingRulesReceived] true,
  annexSays 18 "i-smf" .updatesOldUplinkPdrs [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel] true,
  annexSays 19 "i-smf" .pointsForwardingToNewTunnel [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel] true,
  annexSays 20 "i-smf" .addsInstanceToForwarding [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel, .networkInstanceNeeded] true,
  annexSays 21 "i-smf" .answersForAllUpfs [.oneISmf, .allFourRequestsReceived] true,
  annexSays 22 "i-smf" .removesForwardingAndOldUpfs [.oneISmf, .oldRemovalReceived, .continuityRequired] true,
  annexSays 23 "i-smf" .removesOldSessions [.twoISmfs, .oldRemovalReceived] true,
  annexSays 24 "smf" .asksTargetForContinuity [.twoISmfs, .targetInsertionIndicated] true,
  annexSays 25 "i-smf" .mapsTheForwardingRules [.twoISmfs, .forwardingRulesReceived] true,
  annexSays 26 "i-smf" .watchesNewTunnel [.twoISmfs, .forwardingRulesReceived] true,
  annexSays 27 "i-smf" .asksSourceForTunnel [.twoISmfs, .forwardingRulesReceived] true,
  annexSays 28 "i-smf" .updatesForwardingFar [.twoISmfs, .sourceAnswered] true,
  annexSays 29 "i-smf" .releasesForwardingRules [.twoISmfs, .inactivityOfNew] true,
  annexSays 30 "i-smf" .turnsOldDownlink [.twoISmfs, .continuityAskedOfSource] true,
  annexSays 31 "i-smf" .watchesOldTunnel [.twoISmfs, .continuityAskedOfSource] true,
  annexSays 32 "i-smf" .answersWithTunnel [.twoISmfs, .continuityAskedOfSource] true,
  annexSays 33 "i-smf" .reusesOldUplinkTunnel [.twoISmfs, .continuityAskedOfSource, .oldTunnelReusable] true,
  annexSays 34 "i-smf" .givesNewUplinkTunnel [.twoISmfs, .continuityAskedOfSource] true,
  annexSays 35 "i-smf" .indicatesInsertion [.replacementReady, .bothSupportN9fsc] true,
  annexSays 36 "i-smf" .indicatesBothChanged [.replacementReady, .oneLacksN9fsc] true,
  annexSays 37 "i-smf" .indicatesInsertion [.targetReady] true,
  annexSays 38 "i-smf" .indicatesRemoval [.inactivityOfOld] true,
  annexWrites 39 "smf" .forwardingPdr [.continuityRequired] [(.uplinkEndpointId, [21])] [(.sourceInterface, [0]), (.endpointId, [21])] true,
  annexWrites 40 "smf" .forwardingPdr [.continuityRequired, .sameDetection] [(.offloadPrecedence, [1015]), (.uplinkEndpointId, [21])] [(.sourceInterface, [0]), (.precedence, [15]), (.endpointId, [21])] true,
  annexWrites 41 "smf" .forwardingFar [.continuityRequired] [] [(.destinationInterface, [1]), (.applyAction, [2])] true,
  annexWrites 42 "smf" .forwardingRequest [.oneISmf, .bothSupportN9fsc, .continuityRequired] [(.forwardingRuleIds, [11])] [(.ruleIds, [11]), (.forwardingMark, [1]), (.timer, [61])] true,
  annexWrites 43 "smf" .remoteAnchorTunnel [.oneISmf, .changeOfBothIndicated] [(.newUlClDownlinkTunnel, [65])] [(.tunnel, [65])] true,
  annexWrites 44 "smf" .remoteAnchorTunnel [.oneISmf, .insertionOfNewIndicated] [(.newUlClDownlinkTunnel, [65])] [(.tunnel, [65])] true
]

def offloadRelocationSubject1 : Subject where
  title := "29.244 D: change of the UL CL and the local anchor"
  members := [⟨smfMovesBothUpfs.watch⟩, ⟨oldUpfsStayForTheForwarding.watch⟩, ⟨smfAsksForTheForwarding.watch⟩, ⟨iSmfSetsTheForwardingUp.watch⟩, ⟨iSmfEndsTheMove.watch⟩, ⟨targetMayBeAskedToForward.watch⟩, ⟨targetISmfForwards.watch⟩, ⟨sourceISmfForwards.watch⟩, ⟨sourceMayReuseItsTunnel.watch⟩, ⟨moveIsIndicated.watch⟩, ⟨forwardingRulesHaveTheirInterfaces.watch⟩, ⟨forwardingRequestIsComplete.watch⟩]
  scenario := offloadRelocationCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def offloadRelocationCourse2 : List Event := [
  annexWrites 1 "i-smf" .newUlClForwarding [.oneISmf, .forwardingRulesReceived, .oldTunnelReusable] [(.oldUplinkFteid, [39])] [(.headerCreation, [39])] true,
  annexWrites 2 "i-smf" .newUlClForwarding [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel] [(.newUplinkFteid, [39])] [(.headerCreation, [39])] true,
  annexWrites 3 "i-smf" .newUlClForwarding [.twoISmfs, .sourceAnswered] [(.fteidOfTheSource, [39])] [(.headerCreation, [39])] true,
  annexWrites 4 "i-smf" .oldUlClForwarding [.oneISmf, .forwardingRulesReceived] [(.forwardingFteid, [39])] [(.headerCreation, [39])] true,
  annexWrites 5 "i-smf" .oldUlClForwarding [.twoISmfs, .continuityAskedOfSource] [(.forwardingFteid, [39])] [(.headerCreation, [39])] true,
  annexWrites 6 "i-smf" .oldUlClTimer [.oneISmf, .forwardingRulesReceived] [(.timerReceived, [61])] [(.timer, [61])] true,
  annexWrites 7 "i-smf" .oldUlClTimer [.twoISmfs, .continuityAskedOfSource] [(.timerReceived, [61])] [(.timer, [61])] true,
  annexWrites 8 "i-smf" .newUlClTimer [.twoISmfs, .forwardingRulesReceived] [(.timerReceived, [61])] [(.timer, [61])] true,
  annexWrites 9 "i-smf" .requestToSource [.twoISmfs, .forwardingRulesReceived] [(.forwardingFteid, [65]), (.timerReceived, [61])] [(.tunnel, [65]), (.timer, [61]), (.forwardingMark, [1])] true,
  annexWrites 10 "i-smf" .forwardingRemoval [.oneISmf, .oldRemovalReceived, .continuityRequired] [(.forwardingRuleIds, [11])] [(.ruleIds, [11])] true
]

def offloadRelocationSubject2 : Subject where
  title := "29.244 D: change of the UL CL and the local anchor (2)"
  members := [⟨forwardingGoesThroughTheTunnel.watch⟩, ⟨sourceIsToldOfTheTunnel.watch⟩, ⟨forwardingRulesAreRemoved.watch⟩]
  scenario := offloadRelocationCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
