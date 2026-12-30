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
  annexSays 11 "smf" .ranksForwardingFirst [.oneISmf, .bothSupportN9fsc, .continuityRequired, .sameDetection] true,
  annexSays 12 "smf" .givesForwardingInUpdate [.oneISmf, .bothSupportN9fsc, .continuityRequired] true,
  annexSays 13 "smf" .removesHeaderInForwarding [.continuityRequired] false,
  annexSays 14 "smf" .createsHeaderInForwarding [.continuityRequired] false,
  annexSays 15 "i-smf" .addsRemovalToForwarding [.oneISmf, .forwardingRulesReceived] true,
  annexSays 16 "i-smf" .pointsForwardingToOldTunnel [.oneISmf, .forwardingRulesReceived, .oldTunnelReusable] true,
  annexSays 17 "i-smf" .receivesForwardedDownlink [.oneISmf, .forwardingRulesReceived] true,
  annexSays 18 "i-smf" .assignsForwardingTunnel [.oneISmf, .forwardingRulesReceived] true,
  annexSays 19 "i-smf" .turnsOldDownlink [.oneISmf, .forwardingRulesReceived] true,
  annexSays 20 "i-smf" .watchesOldTunnel [.oneISmf, .forwardingRulesReceived] true,
  annexSays 21 "i-smf" .updatesOldUplinkPdrs [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel] true,
  annexSays 22 "i-smf" .pointsForwardingToNewTunnel [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel] true,
  annexSays 23 "i-smf" .addsInstanceToForwarding [.oneISmf, .forwardingRulesReceived, .oldUlClAssignsTunnel, .networkInstanceNeeded] true,
  annexSays 24 "i-smf" .answersForAllUpfs [.oneISmf, .allFourRequestsReceived] true,
  annexSays 25 "i-smf" .removesForwardingAndOldUpfs [.oneISmf, .oldRemovalReceived, .continuityRequired] true,
  annexSays 26 "i-smf" .removesOldSessions [.twoISmfs, .oldRemovalReceived] true,
  annexSays 27 "smf" .asksTargetForContinuity [.twoISmfs, .targetInsertionIndicated] true,
  annexSays 28 "i-smf" .mapsTheForwardingRules [.twoISmfs, .forwardingRulesReceived] true,
  annexSays 29 "i-smf" .watchesNewTunnel [.twoISmfs, .forwardingRulesReceived] true,
  annexSays 30 "i-smf" .asksSourceForTunnel [.twoISmfs, .forwardingRulesReceived] true,
  annexSays 31 "i-smf" .updatesForwardingFar [.twoISmfs, .sourceAnswered] true,
  annexSays 32 "i-smf" .releasesForwardingRules [.twoISmfs, .inactivityOfNew] true,
  annexSays 33 "i-smf" .turnsOldDownlink [.twoISmfs, .continuityAskedOfSource] true,
  annexSays 34 "i-smf" .watchesOldTunnel [.twoISmfs, .continuityAskedOfSource] true,
  annexSays 35 "i-smf" .answersWithTunnel [.twoISmfs, .continuityAskedOfSource] true,
  annexSays 36 "i-smf" .reusesOldUplinkTunnel [.twoISmfs, .continuityAskedOfSource, .oldTunnelReusable] true,
  annexSays 37 "i-smf" .givesNewUplinkTunnel [.twoISmfs, .continuityAskedOfSource] true
]

def offloadRelocationSubject1 : Subject where
  title := "29.244 D: change of the UL CL and the local anchor"
  members := [⟨smfMovesBothUpfs.watch⟩, ⟨oldUpfsStayForTheForwarding.watch⟩, ⟨smfAsksForTheForwarding.watch⟩, ⟨smfLeavesForwardingTunnelsOut.watch⟩, ⟨iSmfSetsTheForwardingUp.watch⟩, ⟨iSmfEndsTheMove.watch⟩, ⟨targetMayBeAskedToForward.watch⟩, ⟨targetISmfForwards.watch⟩, ⟨sourceISmfForwards.watch⟩, ⟨sourceMayReuseItsTunnel.watch⟩]
  scenario := offloadRelocationCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
