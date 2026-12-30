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
  restoringSays 13 "cbc" .changesNumberOfBroadcasts [.resendingWarnings, .updateNeeded] true,
  restoringWrites 14 "ng-ran" .pwsRestart [.ranRestarted, .warningServiceOperational] [(.restartedCells, [177, 1177]), (.taisOfTheCells, [181, 1181]), (.emergencyAreasOfTheCells, [185, 1185]), (.ownRanIdentity, [173])] [(.cells, [177, 1177]), (.tais, [181, 1181]), (.emergencyAreas, [185, 1185]), (.ranIdentity, [173])] true,
  restoringWrites 15 "ng-ran" .pwsRestart [.ranMustReload] [(.restartedCells, [177, 1177]), (.taisOfTheCells, [181, 1181]), (.emergencyAreasOfTheCells, [185, 1185]), (.ownRanIdentity, [173])] [(.cells, [177, 1177]), (.tais, [181, 1181]), (.emergencyAreas, [185, 1185]), (.ranIdentity, [173])] true,
  restoringWrites 16 "cbc" .reloadedWarning [.resendingWarnings] [(.firstMessageIdentifier, [189]), (.firstSerialNumber, [193]), (.ranIdentityReceived, [173]), (.relevantCells, [199])] [(.messageIdentifier, [189]), (.serialNumber, [193]), (.ranIdentity, [173]), (.warningArea, [199])] true,
  restoringWrites 17 "cbc" .reloadedWarning [.resendingWarnings] [(.firstMessageIdentifier, [189]), (.firstSerialNumber, [193]), (.ranIdentityReceived, [173]), (.relevantCells, [199])] [(.messageIdentifier, [189]), (.serialNumber, [193]), (.ranIdentity, [173]), (.warningArea, [199])] true
]

def warningRestorationSubject1 : Subject where
  title := "23.527: warning system"
  members := [⟨ranReportsPwsTrouble.watch⟩, ⟨pwsRestartShouldGoTwice.watch⟩, ⟨pwsRestartReachesEveryCbc.watch⟩, ⟨cbcReloadsWarnings.watch⟩, ⟨cbcIgnoresDuplicates.watch⟩, ⟨reloadShouldNameTheCells.watch⟩, ⟨reloadMayChangeTheNumber.watch⟩, ⟨pwsRestartDescribesTheCells.watch⟩, ⟨reloadedWarningIsTheSame.watch⟩, ⟨warningAreaIsTheReloadedCells.watch⟩]
  scenario := warningRestorationCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
