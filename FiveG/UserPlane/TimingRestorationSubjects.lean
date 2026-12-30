import FiveG.UserPlane.TimingRestoration

/-! The rules of `TimingRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def timingRestorationCourse1 : List Event := [
  restoringSays 1 "tsctsf" .detectsPartnerFailure [] true,
  restoringSays 2 "tsctsf" .supportsTsctsfRestoration [] true,
  restoringSays 3 "tsctsf" .logsRanFailure [.toldRanFailedForGood] true,
  restoringSays 4 "ng-ran" .deletesTssSubscriptions [.ngSetupToRestartedAmf] true,
  restoringSays 5 "tsctsf" .subscribesThroughAnAmf [.amfOfTssFailed] true,
  restoringSays 6 "tsctsf" .subscribesAtTheRan [.toldRanRestarted] true,
  restoringSays 7 "tsctsf" .expectsNoMoreTss [.toldRanFailedForGood] true,
  restoringSays 8 "tsctsf" .subscribesAtTheAmf [.toldRanRestarted] false,
  restoringSays 9 "amf" .tellsRanFailureToTsctsf [.ranOfTssFailed] true,
  restoringSays 10 "amf" .dropsTsctsfSubscription [.tsctsfFailed, .noOtherTsctsf] true,
  restoringSays 11 "amf" .dropsTsctsfSubscription [.tsctsfDoesNotAnswer] true,
  restoringSays 12 "amf" .stopsTssReporting [.tsctsfFailed, .noOtherTsctsf] true,
  restoringSays 13 "amf" .stopsTssReporting [.tsctsfDoesNotAnswer] true,
  restoringSays 14 "amf" .dropsTsctsfSubscription [.tsctsfFailed, .otherTsctsf] false,
  restoringSays 15 "amf" .stopsTssReporting [.tsctsfFailed, .otherTsctsf] false
]

def timingRestorationSubject1 : Subject where
  title := "23.527: monitoring of time synchronization"
  members := [⟨timingPartnersMayBeWatched.watch⟩, ⟨ranForgetsTssSubscriptions.watch⟩, ⟨tsctsfShouldSubscribeAgain.watch⟩, ⟨amfSubscriptionStillExists.watch⟩, ⟨ranFailureReachesTheTsctsf.watch⟩, ⟨amfMayStopTssReporting.watch⟩, ⟨otherTsctsfKeepsTheReporting.watch⟩]
  scenario := timingRestorationCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
