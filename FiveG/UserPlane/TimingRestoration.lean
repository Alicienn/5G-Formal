import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 9: the monitoring of time synchronization after a failure of the AMF, the NG-RAN or the TSCTSF. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def timingPartnersMayBeWatched.table : List (Line RestoringDeed RestoringCase) := [(.detectsPartnerFailure, [], []), (.supportsTsctsfRestoration, [], []), (.logsRanFailure, [.toldRanFailedForGood], [])]
/-- The TSCTSF may detect the failure of an AMF instance, and the AMF that of a TSCTSF instance; the AMF may support the restoration after it. The TSCTSF may log the failure of an NG-RAN without restart. -/
abbrev timingPartnersMayBeWatched : Rule (Conduct RestoringDeed RestoringCase [.detectsPartnerFailure, .supportsTsctsfRestoration, .logsRanFailure]) where
  sources := [⟨"23.527", "9.2"⟩, ⟨"23.527", "9.3"⟩, ⟨"23.527", "9.4"⟩]
  strength := .may
  actors := ["TSCTSF", "AMF"]
  applies x := x.called timingPartnersMayBeWatched.table = true
  demands x := x.done = true
  respected := ⟨.detectsPartnerFailure, [], true⟩
  broken := ⟨.detectsPartnerFailure, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingPartnersMayBeWatched.watch : Watch timingPartnersMayBeWatched where read := restoringConducts [.detectsPartnerFailure, .supportsTsctsfRestoration, .logsRanFailure]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ranForgetsTssSubscriptions.table : List (Line RestoringDeed RestoringCase) := [(.deletesTssSubscriptions, [.ngSetupToRestartedAmf], [])]
/-- When it sends an NG SETUP REQUEST to an AMF that restarted, the NG-RAN deletes the TSS subscriptions that this AMF had created before. -/
abbrev ranForgetsTssSubscriptions : Rule (Conduct RestoringDeed RestoringCase [.deletesTssSubscriptions]) where
  sources := [⟨"23.527", "9.2"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.called ranForgetsTssSubscriptions.table = true
  demands x := x.done = true
  respected := ⟨.deletesTssSubscriptions, [.ngSetupToRestartedAmf], true⟩
  broken := ⟨.deletesTssSubscriptions, [.ngSetupToRestartedAmf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranForgetsTssSubscriptions.watch : Watch ranForgetsTssSubscriptions where read := restoringConducts [.deletesTssSubscriptions]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def tsctsfShouldSubscribeAgain.table : List (Line RestoringDeed RestoringCase) := [(.subscribesThroughAnAmf, [.amfOfTssFailed], []), (.subscribesAtTheRan, [.toldRanRestarted], []), (.expectsNoMoreTss, [.toldRanFailedForGood], [])]
/-- After the failure of the AMF by which it had subscribed, the TSCTSF subscribes to the TSS reporting again by this AMF or another one that serves the area. After the restart of an NG-RAN, it subscribes again there. After a failure of the NG-RAN without restart, it expects no more TSS information from it. -/
abbrev tsctsfShouldSubscribeAgain : Rule (Conduct RestoringDeed RestoringCase [.subscribesThroughAnAmf, .subscribesAtTheRan, .expectsNoMoreTss]) where
  sources := [⟨"23.527", "9.2"⟩, ⟨"23.527", "9.3"⟩]
  strength := .should
  actors := ["TSCTSF"]
  applies x := x.called tsctsfShouldSubscribeAgain.table = true
  demands x := x.done = true
  respected := ⟨.subscribesThroughAnAmf, [.amfOfTssFailed], true⟩
  broken := ⟨.subscribesThroughAnAmf, [.amfOfTssFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tsctsfShouldSubscribeAgain.watch : Watch tsctsfShouldSubscribeAgain where read := restoringConducts [.subscribesThroughAnAmf, .subscribesAtTheRan, .expectsNoMoreTss]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfSubscriptionStillExists.table : List (Line RestoringDeed RestoringCase) := [(.subscribesAtTheAmf, [.toldRanRestarted], [.amfOfTssFailed])]
/-- After the restart of an NG-RAN, the TSCTSF does not subscribe at the AMF again. -/
abbrev amfSubscriptionStillExists : Rule (Conduct RestoringDeed RestoringCase [.subscribesAtTheAmf]) where
  sources := [⟨"23.527", "9.3"⟩]
  strength := .should
  actors := ["TSCTSF"]
  applies x := x.called amfSubscriptionStillExists.table = true
  demands x := x.done = false
  respected := ⟨.subscribesAtTheAmf, [.toldRanRestarted], false⟩
  broken := ⟨.subscribesAtTheAmf, [.toldRanRestarted], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSubscriptionStillExists.watch : Watch amfSubscriptionStillExists where read := restoringConducts [.subscribesAtTheAmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ranFailureReachesTheTsctsf.table : List (Line RestoringDeed RestoringCase) := [(.tellsRanFailureToTsctsf, [.ranOfTssFailed], [])]
/-- An AMF that detects that an NG-RAN node failed tells it to the TSCTSFs that subscribed to the TSS reporting, with the node ID and whether it restarted. -/
abbrev ranFailureReachesTheTsctsf : Rule (Conduct RestoringDeed RestoringCase [.tellsRanFailureToTsctsf]) where
  sources := [⟨"23.527", "9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called ranFailureReachesTheTsctsf.table = true
  demands x := x.done = true
  respected := ⟨.tellsRanFailureToTsctsf, [.ranOfTssFailed], true⟩
  broken := ⟨.tellsRanFailureToTsctsf, [.ranOfTssFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranFailureReachesTheTsctsf.watch : Watch ranFailureReachesTheTsctsf where read := restoringConducts [.tellsRanFailureToTsctsf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfMayStopTssReporting.table : List (Line RestoringDeed RestoringCase) := [(.dropsTsctsfSubscription, [.tsctsfFailed, .noOtherTsctsf], []), (.dropsTsctsfSubscription, [.tsctsfDoesNotAnswer], []), (.stopsTssReporting, [.tsctsfFailed, .noOtherTsctsf], []), (.stopsTssReporting, [.tsctsfDoesNotAnswer], [])]
/-- When a TSCTSF instance that had subscribed failed and no other can be selected, or when it does not answer the reports or answers that it does not know them, the AMF may delete its subscription locally and have the NG-RANs stop the reporting. -/
abbrev amfMayStopTssReporting : Rule (Conduct RestoringDeed RestoringCase [.dropsTsctsfSubscription, .stopsTssReporting]) where
  sources := [⟨"23.527", "9.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.called amfMayStopTssReporting.table = true
  demands x := x.done = true
  respected := ⟨.dropsTsctsfSubscription, [.tsctsfFailed, .noOtherTsctsf], true⟩
  broken := ⟨.dropsTsctsfSubscription, [.tsctsfFailed, .noOtherTsctsf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayStopTssReporting.watch : Watch amfMayStopTssReporting where read := restoringConducts [.dropsTsctsfSubscription, .stopsTssReporting]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def otherTsctsfKeepsTheReporting.table : List (Line RestoringDeed RestoringCase) := [(.dropsTsctsfSubscription, [.tsctsfFailed, .otherTsctsf], [.noOtherTsctsf, .tsctsfDoesNotAnswer]), (.stopsTssReporting, [.tsctsfFailed, .otherTsctsf], [.noOtherTsctsf, .tsctsfDoesNotAnswer])]
/-- The AMF does not do so because of the failure when another TSCTSF instance can be selected. -/
abbrev otherTsctsfKeepsTheReporting : Rule (Conduct RestoringDeed RestoringCase [.dropsTsctsfSubscription, .stopsTssReporting]) where
  sources := [⟨"23.527", "9.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called otherTsctsfKeepsTheReporting.table = true
  demands x := x.done = false
  respected := ⟨.dropsTsctsfSubscription, [.tsctsfFailed, .otherTsctsf], false⟩
  broken := ⟨.dropsTsctsfSubscription, [.tsctsfFailed, .otherTsctsf], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTsctsfKeepsTheReporting.watch : Watch otherTsctsfKeepsTheReporting where read := restoringConducts [.dropsTsctsfSubscription, .stopsTssReporting]

end FiveG.UserPlane
