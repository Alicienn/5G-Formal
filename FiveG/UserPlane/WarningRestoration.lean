import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 7: the warning system after a failure or a restart in the NG-RAN. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ranReportsPwsTrouble.table : List (Line RestoringDeed RestoringCase) := [(.sendsPwsFailure, [.pwsOperationFailed], []), (.deletesWarnings, [.ranRestarted], []), (.sendsPwsRestart, [.ranRestarted, .warningServiceOperational], []), (.sendsPwsRestart, [.ranMustReload], [])]
/-- The NG-RAN reports with a PWS Failure Indication that an ongoing PWS operation failed in some cells. After its restart it deletes its warning message data. If the warning service is operational in some cells, or when it needs to reload its data for another reason, it sends a PWS Restart Indication. -/
abbrev ranReportsPwsTrouble : Rule (Conduct RestoringDeed RestoringCase [.sendsPwsFailure, .deletesWarnings, .sendsPwsRestart]) where
  sources := [⟨"23.527", "7.2"⟩, ⟨"23.527", "7.3"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.called ranReportsPwsTrouble.table = true
  demands x := x.done = true
  respected := ⟨.sendsPwsFailure, [.pwsOperationFailed], true⟩
  broken := ⟨.sendsPwsFailure, [.pwsOperationFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranReportsPwsTrouble.watch : Watch ranReportsPwsTrouble where read := restoringConducts [.sendsPwsFailure, .deletesWarnings, .sendsPwsRestart]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pwsRestartShouldGoTwice.table : List (Line RestoringDeed RestoringCase) := [(.sendsRestartByTwoAmfs, [.ranRestarted, .warningServiceOperational, .twoAmfsReachable], []), (.sendsRestartByTwoAmfs, [.ranMustReload, .twoAmfsReachable], [])]
/-- The NG-RAN sends the PWS Restart Indication by two AMFs of the AMF Region, if possible. -/
abbrev pwsRestartShouldGoTwice : Rule (Conduct RestoringDeed RestoringCase [.sendsRestartByTwoAmfs]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .should
  actors := ["NG-RAN"]
  applies x := x.called pwsRestartShouldGoTwice.table = true
  demands x := x.done = true
  respected := ⟨.sendsRestartByTwoAmfs, [.ranRestarted, .warningServiceOperational, .twoAmfsReachable], true⟩
  broken := ⟨.sendsRestartByTwoAmfs, [.ranRestarted, .warningServiceOperational, .twoAmfsReachable], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartShouldGoTwice.watch : Watch pwsRestartShouldGoTwice where read := restoringConducts [.sendsRestartByTwoAmfs]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pwsRestartReachesEveryCbc.table : List (Line RestoringDeed RestoringCase) := [(.forwardsToAllCbcs, [.restartIndicationToForward, .severalCbcs], [])]
/-- An AMF that has several CBCs forwards the PWS Restart Indication to all. -/
abbrev pwsRestartReachesEveryCbc : Rule (Conduct RestoringDeed RestoringCase [.forwardsToAllCbcs]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called pwsRestartReachesEveryCbc.table = true
  demands x := x.done = true
  respected := ⟨.forwardsToAllCbcs, [.restartIndicationToForward, .severalCbcs], true⟩
  broken := ⟨.forwardsToAllCbcs, [.restartIndicationToForward, .severalCbcs], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartReachesEveryCbc.watch : Watch pwsRestartReachesEveryCbc where read := restoringConducts [.forwardsToAllCbcs]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def cbcReloadsWarnings.table : List (Line RestoringDeed RestoringCase) := [(.takesServiceAsRestarted, [.restartIndicationAtCbc, .firstIndication], [.duplicateIndication]), (.resendsWarnings, [.restartIndicationAtCbc, .firstIndication, .warningsForTheCells], [.duplicateIndication]), (.namesRanInWarning, [.resendingWarnings], [])]
/-- The CBC considers that the warning service restarted in the cells reported, and sends their warning message data again with the same message identifier and serial number, giving the identity of the NG-RAN received. -/
abbrev cbcReloadsWarnings : Rule (Conduct RestoringDeed RestoringCase [.takesServiceAsRestarted, .resendsWarnings, .namesRanInWarning]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .must
  actors := ["CBC"]
  applies x := x.called cbcReloadsWarnings.table = true
  demands x := x.done = true
  respected := ⟨.takesServiceAsRestarted, [.restartIndicationAtCbc, .firstIndication], true⟩
  broken := ⟨.takesServiceAsRestarted, [.restartIndicationAtCbc, .firstIndication], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cbcReloadsWarnings.watch : Watch cbcReloadsWarnings where read := restoringConducts [.takesServiceAsRestarted, .resendsWarnings, .namesRanInWarning]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def cbcIgnoresDuplicates.table : List (Line RestoringDeed RestoringCase) := [(.actsOnRestartIndication, [.restartIndicationAtCbc, .duplicateIndication], [.firstIndication])]
/-- The CBC ignores a PWS Restart Indication received shortly after another one for the same cell. -/
abbrev cbcIgnoresDuplicates : Rule (Conduct RestoringDeed RestoringCase [.actsOnRestartIndication]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .must
  actors := ["CBC"]
  applies x := x.called cbcIgnoresDuplicates.table = true
  demands x := x.done = false
  respected := ⟨.actsOnRestartIndication, [.restartIndicationAtCbc, .duplicateIndication], false⟩
  broken := ⟨.actsOnRestartIndication, [.restartIndicationAtCbc, .duplicateIndication], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cbcIgnoresDuplicates.watch : Watch cbcIgnoresDuplicates where read := restoringConducts [.actsOnRestartIndication]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def reloadShouldNameTheCells.table : List (Line RestoringDeed RestoringCase) := [(.limitsAreaToReload, [.resendingWarnings], [])]
/-- The CBC sets the warning area list to the cells to reload that matter for the message. -/
abbrev reloadShouldNameTheCells : Rule (Conduct RestoringDeed RestoringCase [.limitsAreaToReload]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .should
  actors := ["CBC"]
  applies x := x.called reloadShouldNameTheCells.table = true
  demands x := x.done = true
  respected := ⟨.limitsAreaToReload, [.resendingWarnings], true⟩
  broken := ⟨.limitsAreaToReload, [.resendingWarnings], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reloadShouldNameTheCells.watch : Watch reloadShouldNameTheCells where read := restoringConducts [.limitsAreaToReload]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def reloadMayChangeTheNumber.table : List (Line RestoringDeed RestoringCase) := [(.changesNumberOfBroadcasts, [.resendingWarnings, .updateNeeded], [])]
/-- The CBC may update the number of broadcasts requested, if necessary. -/
abbrev reloadMayChangeTheNumber : Rule (Conduct RestoringDeed RestoringCase [.changesNumberOfBroadcasts]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .may
  actors := ["CBC"]
  applies x := x.called reloadMayChangeTheNumber.table = true
  demands x := x.done = true
  respected := ⟨.changesNumberOfBroadcasts, [.resendingWarnings, .updateNeeded], true⟩
  broken := ⟨.changesNumberOfBroadcasts, [.resendingWarnings, .updateNeeded], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reloadMayChangeTheNumber.watch : Watch reloadMayChangeTheNumber where read := restoringConducts [.changesNumberOfBroadcasts]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def pwsRestartDescribesTheCells.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.pwsRestart, [.ranRestarted, .warningServiceOperational], [], [.copies .ranIdentity .ownRanIdentity, .covers .cells .restartedCells, .covers .tais .taisOfTheCells, .covers .emergencyAreas .emergencyAreasOfTheCells]), (.pwsRestart, [.ranMustReload], [], [.copies .ranIdentity .ownRanIdentity, .covers .cells .restartedCells, .covers .tais .taisOfTheCells, .covers .emergencyAreas .emergencyAreasOfTheCells])]
/-- The PWS Restart Indication has the identity of the NG-RAN, those of all the cells that restarted, and all the TAIs and Emergency Area IDs with which these are configured, after a restart of the NG-RAN and when it reloads for another reason. -/
abbrev pwsRestartDescribesTheCells : Rule (Writing RestoringMessage RestoringItem RestoringCase [.pwsRestart]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.called pwsRestartDescribesTheCells.table = true
  demands x := x.sent = true ∧ x.fits pwsRestartDescribesTheCells.table = true
  respected := ⟨.pwsRestart, [.ranRestarted, .warningServiceOperational], [(.restartedCells, [177, 1177]), (.taisOfTheCells, [181, 1181]), (.emergencyAreasOfTheCells, [185, 1185]), (.ownRanIdentity, [173])], [(.cells, [177, 1177]), (.tais, [181, 1181]), (.emergencyAreas, [185, 1185]), (.ranIdentity, [173])], true⟩
  broken := ⟨.pwsRestart, [.ranRestarted, .warningServiceOperational], [(.restartedCells, [177, 1177]), (.taisOfTheCells, [181, 1181]), (.emergencyAreasOfTheCells, [185, 1185]), (.ownRanIdentity, [173])], [(.cells, [177, 1177]), (.tais, [181, 1181]), (.emergencyAreas, [185, 1185]), (.ranIdentity, [174])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsRestartDescribesTheCells.watch : Watch pwsRestartDescribesTheCells where read := restoringWritings [.pwsRestart]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def reloadedWarningIsTheSame.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.reloadedWarning, [.resendingWarnings], [], [.copies .messageIdentifier .firstMessageIdentifier, .copies .serialNumber .firstSerialNumber, .copies .ranIdentity .ranIdentityReceived])]
/-- A warning that the CBC sends again has the message identifier and the serial number that it had, and names the NG-RAN by the identity received in the PWS Restart Indication. -/
abbrev reloadedWarningIsTheSame : Rule (Writing RestoringMessage RestoringItem RestoringCase [.reloadedWarning]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .must
  actors := ["CBC"]
  applies x := x.called reloadedWarningIsTheSame.table = true ∧ x.sent = true
  demands x := x.fits reloadedWarningIsTheSame.table = true
  respected := ⟨.reloadedWarning, [.resendingWarnings], [(.firstMessageIdentifier, [189]), (.firstSerialNumber, [193]), (.ranIdentityReceived, [173]), (.relevantCells, [199])], [(.messageIdentifier, [189]), (.serialNumber, [193]), (.ranIdentity, [173]), (.warningArea, [199])], true⟩
  broken := ⟨.reloadedWarning, [.resendingWarnings], [(.firstMessageIdentifier, [189]), (.firstSerialNumber, [193]), (.ranIdentityReceived, [173]), (.relevantCells, [199])], [(.messageIdentifier, [190]), (.serialNumber, [193]), (.ranIdentity, [173]), (.warningArea, [199])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reloadedWarningIsTheSame.watch : Watch reloadedWarningIsTheSame where read := restoringWritings [.reloadedWarning]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def warningAreaIsTheReloadedCells.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.reloadedWarning, [.resendingWarnings], [], [.copies .warningArea .relevantCells])]
/-- Its warning area list has the cells to reload that matter for it, and no others. -/
abbrev warningAreaIsTheReloadedCells : Rule (Writing RestoringMessage RestoringItem RestoringCase [.reloadedWarning]) where
  sources := [⟨"23.527", "7.3"⟩]
  strength := .should
  actors := ["CBC"]
  applies x := x.called warningAreaIsTheReloadedCells.table = true ∧ x.sent = true
  demands x := x.fits warningAreaIsTheReloadedCells.table = true
  respected := ⟨.reloadedWarning, [.resendingWarnings], [(.firstMessageIdentifier, [189]), (.firstSerialNumber, [193]), (.ranIdentityReceived, [173]), (.relevantCells, [199])], [(.messageIdentifier, [189]), (.serialNumber, [193]), (.ranIdentity, [173]), (.warningArea, [199])], true⟩
  broken := ⟨.reloadedWarning, [.resendingWarnings], [(.firstMessageIdentifier, [189]), (.firstSerialNumber, [193]), (.ranIdentityReceived, [173]), (.relevantCells, [199])], [(.messageIdentifier, [189]), (.serialNumber, [193]), (.ranIdentity, [173]), (.warningArea, [200])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningAreaIsTheReloadedCells.watch : Watch warningAreaIsTheReloadedCells where read := restoringWritings [.reloadedWarning]

end FiveG.UserPlane
