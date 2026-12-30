import FiveG.UserPlane.WarningRestoration

/-! The rules of `WarningRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def warningRestorationCourse1 : List Event := [
  restoringSays 1 "ng-ran" .sendsPwsFailure [.pwsOperationFailed] true,
  restoringSays 2 "ng-ran" .deletesWarnings [.ranRestarted] true,
  restoringSays 3 "ng-ran" .sendsPwsRestart [.ranRestarted, .warningServiceOperational] true,
  restoringSays 4 "ng-ran" .sendsPwsRestart [.ranMustReload] true,
  restoringSays 5 "ng-ran" .sendsRestartByTwoAmfs [.ranRestarted, .warningServiceOperational, .twoAmfsReachable] true,
  restoringSays 6 "ng-ran" .sendsRestartByTwoAmfs [.ranMustReload, .twoAmfsReachable] true,
  restoringSays 7 "amf" .forwardsToAllCbcs [.restartIndicationToForward, .severalCbcs] true,
  restoringSays 8 "cbc" .takesServiceAsRestarted [.restartIndicationAtCbc, .firstIndication] true,
  restoringSays 9 "cbc" .resendsWarnings [.restartIndicationAtCbc, .firstIndication, .warningsForTheCells] true,
  restoringSays 10 "cbc" .namesRanInWarning [.resendingWarnings] true,
  restoringSays 11 "cbc" .actsOnRestartIndication [.restartIndicationAtCbc, .duplicateIndication] false,
  restoringSays 12 "cbc" .limitsAreaToReload [.resendingWarnings] true,
  restoringSays 13 "cbc" .changesNumberOfBroadcasts [.resendingWarnings, .updateNeeded] true
]

def warningRestorationSubject1 : Subject where
  title := "23.527: warning system"
  members := [⟨ranReportsPwsTrouble.watch⟩, ⟨pwsRestartShouldGoTwice.watch⟩, ⟨pwsRestartReachesEveryCbc.watch⟩, ⟨cbcReloadsWarnings.watch⟩, ⟨cbcIgnoresDuplicates.watch⟩, ⟨reloadShouldNameTheCells.watch⟩, ⟨reloadMayChangeTheNumber.watch⟩]
  scenario := warningRestorationCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
