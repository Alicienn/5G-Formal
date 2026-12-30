import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 6.7: the restoration of the profiles related to the UDR, and the migration of subscribers. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dataRestorationIsOptional.table : List (Line RestoringDeed RestoringCase) := [(.supportsDataRestoration, [], []), (.usesRestorationForMigration, [.migratingSubscribers], [])]
/-- The UDR, its consumers and those of the UDM may support the restoration of profiles, which may also serve to migrate the data of subscribers to another UDR. -/
abbrev dataRestorationIsOptional : Rule (Conduct RestoringDeed RestoringCase [.supportsDataRestoration, .usesRestorationForMigration]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.3"⟩]
  strength := .may
  actors := ["UDR", "UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called dataRestorationIsOptional.table = true
  demands x := x.done = true
  respected := ⟨.supportsDataRestoration, [], true⟩
  broken := ⟨.supportsDataRestoration, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataRestorationIsOptional.watch : Watch dataRestorationIsOptional where read := restoringConducts [.supportsDataRestoration, .usesRestorationForMigration]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restartShouldBeNotified.table : List (Line RestoringDeed RestoringCase) := [(.notifiesAfterRestart, [.udrRestarted, .notificationPolicy], [])]
/-- The UDR notifies its consumers when it restarts, as the deployment policy says. -/
abbrev restartShouldBeNotified : Rule (Conduct RestoringDeed RestoringCase [.notifiesAfterRestart]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .should
  actors := ["UDR"]
  applies x := x.called restartShouldBeNotified.table = true
  demands x := x.done = true
  respected := ⟨.notifiesAfterRestart, [.udrRestarted, .notificationPolicy], true⟩
  broken := ⟨.notifiesAfterRestart, [.udrRestarted, .notificationPolicy], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartShouldBeNotified.watch : Watch restartShouldBeNotified where read := restoringConducts [.notifiesAfterRestart]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def notificationMayDescribeTheLoss.table : List (Line RestoringDeed RestoringCase) := [(.namesAffectedData, [.sendingNotification], []), (.givesReplicationTime, [.sendingNotification], []), (.givesRecoveryTime, [.sendingNotification], []), (.givesTimeLimit, [.sendingNotification], []), (.givesMigrationIndications, [.sendingNotification, .migratingSubscribers], [])]
/-- The notification may identify the data to restore, and may give the time of the last replication, the time of recovery and a time limit; for a migration, also the indications for it. -/
abbrev notificationMayDescribeTheLoss : Rule (Conduct RestoringDeed RestoringCase [.namesAffectedData, .givesReplicationTime, .givesRecoveryTime, .givesTimeLimit, .givesMigrationIndications]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩, ⟨"23.527", "6.7.3"⟩]
  strength := .may
  actors := ["UDR", "UDM"]
  applies x := x.called notificationMayDescribeTheLoss.table = true
  demands x := x.done = true
  respected := ⟨.namesAffectedData, [.sendingNotification], true⟩
  broken := ⟨.namesAffectedData, [.sendingNotification], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationMayDescribeTheLoss.watch : Watch notificationMayDescribeTheLoss where read := restoringConducts [.namesAffectedData, .givesReplicationTime, .givesRecoveryTime, .givesTimeLimit, .givesMigrationIndications]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def notificationShouldBeNarrow.table : List (Line RestoringDeed RestoringCase) := [(.narrowsTheNotification, [.sendingNotification], [])]
/-- It is recommended that the notification has some identifier that narrows the profiles affected. -/
abbrev notificationShouldBeNarrow : Rule (Conduct RestoringDeed RestoringCase [.narrowsTheNotification]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .should
  actors := ["UDR", "UDM"]
  applies x := x.called notificationShouldBeNarrow.table = true
  demands x := x.done = true
  respected := ⟨.narrowsTheNotification, [.sendingNotification], true⟩
  broken := ⟨.narrowsTheNotification, [.sendingNotification], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationShouldBeNarrow.watch : Watch notificationShouldBeNarrow where read := restoringConducts [.narrowsTheNotification]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def otherPlmnsNeedAnIdentifier.table : List (Line RestoringDeed RestoringCase) := [(.givesSomeIdentifier, [.sendingNotification, .toAnotherPlmn], [])]
/-- A notification to UDM consumers of another PLMN has at least one of the identifiers. -/
abbrev otherPlmnsNeedAnIdentifier : Rule (Conduct RestoringDeed RestoringCase [.givesSomeIdentifier]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called otherPlmnsNeedAnIdentifier.table = true
  demands x := x.done = true
  respected := ⟨.givesSomeIdentifier, [.sendingNotification, .toAnotherPlmn], true⟩
  broken := ⟨.givesSomeIdentifier, [.sendingNotification, .toAnotherPlmn], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPlmnsNeedAnIdentifier.watch : Watch otherPlmnsNeedAnIdentifier where read := restoringConducts [.givesSomeIdentifier]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def identifiersAreUnderstood.table : List (Line RestoringDeed RestoringCase) := [(.supportsEveryIdentifier, [.restorationNotified], []), (.intersectsIdentifiers, [.restorationNotified, .severalIdentifiers], [])]
/-- The receivers support all the identifiers, and take several of them together: a profile is affected if it fits them all. -/
abbrev identifiersAreUnderstood : Rule (Conduct RestoringDeed RestoringCase [.supportsEveryIdentifier, .intersectsIdentifiers]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called identifiersAreUnderstood.table = true
  demands x := x.done = true
  respected := ⟨.supportsEveryIdentifier, [.restorationNotified], true⟩
  broken := ⟨.supportsEveryIdentifier, [.restorationNotified], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiersAreUnderstood.watch : Watch identifiersAreUnderstood where read := restoringConducts [.supportsEveryIdentifier, .intersectsIdentifiers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restorationTimesAreUtc.table : List (Line RestoringDeed RestoringCase) := [(.givesTimesInUtc, [.timeInNotification], [])]
/-- The times of the last replication, of the recovery and of the last synchronization are in UTC. -/
abbrev restorationTimesAreUtc : Rule (Conduct RestoringDeed RestoringCase [.givesTimesInUtc]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["UDR", "UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called restorationTimesAreUtc.table = true
  demands x := x.done = true
  respected := ⟨.givesTimesInUtc, [.timeInNotification], true⟩
  broken := ⟨.givesTimesInUtc, [.timeInNotification], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationTimesAreUtc.watch : Watch restorationTimesAreUtc where read := restoringConducts [.givesTimesInUtc]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def timeLimitIsKept.table : List (Line RestoringDeed RestoringCase) := [(.finishesInTime, [.resynchronizing, .timeLimitGiven], []), (.spreadsTheRestoration, [.resynchronizing, .timeLimitGiven], [])]
/-- With a time-based indication, the restoration is done before the time given, without a high load. -/
abbrev timeLimitIsKept : Rule (Conduct RestoringDeed RestoringCase [.finishesInTime, .spreadsTheRestoration]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called timeLimitIsKept.table = true
  demands x := x.done = true
  respected := ⟨.finishesInTime, [.resynchronizing, .timeLimitGiven], true⟩
  broken := ⟨.finishesInTime, [.resynchronizing, .timeLimitGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeLimitIsKept.watch : Watch timeLimitIsKept where read := restoringConducts [.finishesInTime, .spreadsTheRestoration]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumersMayAnnounceThemselves.table : List (Line RestoringDeed RestoringCase) := [(.tellsItsIdentityToUdr, [.storingTemporaryData], []), (.givesCallbackToUdm, [.registeringInUdm], []), (.givesResetId, [.storingTemporaryData], [])]
/-- A UDR consumer may tell the UDR its identity, and a UDM consumer may give the UDM its callback URI when it registers. The UDR may give a consumer the Reset-ID of the data. -/
abbrev consumersMayAnnounceThemselves : Rule (Conduct RestoringDeed RestoringCase [.tellsItsIdentityToUdr, .givesCallbackToUdm, .givesResetId]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩]
  strength := .may
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "UDR"]
  applies x := x.called consumersMayAnnounceThemselves.table = true
  demands x := x.done = true
  respected := ⟨.tellsItsIdentityToUdr, [.storingTemporaryData], true⟩
  broken := ⟨.tellsItsIdentityToUdr, [.storingTemporaryData], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumersMayAnnounceThemselves.watch : Watch consumersMayAnnounceThemselves where read := restoringConducts [.tellsItsIdentityToUdr, .givesCallbackToUdm, .givesResetId]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def callbackIsThatOfTheProfile.table : List (Line RestoringDeed RestoringCase) := [(.givesProfileCallbackUri, [.registeringInUdm, .callbackGiven], [])]
/-- The callback URI that a UDM consumer gives when it registers is the one of its NF profile. -/
abbrev callbackIsThatOfTheProfile : Rule (Conduct RestoringDeed RestoringCase [.givesProfileCallbackUri]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF"]
  applies x := x.called callbackIsThatOfTheProfile.table = true
  demands x := x.done = true
  respected := ⟨.givesProfileCallbackUri, [.registeringInUdm, .callbackGiven], true⟩
  broken := ⟨.givesProfileCallbackUri, [.registeringInUdm, .callbackGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackIsThatOfTheProfile.watch : Watch callbackIsThatOfTheProfile where read := restoringConducts [.givesProfileCallbackUri]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oneCallbackForTheInstance.table : List (Line RestoringDeed RestoringCase) := [(.givesCallbackPerUe, [.registeringInUdm, .callbackGiven], [])]
/-- It is the same for the whole NF instance: the consumer gives no other one for another UE. -/
abbrev oneCallbackForTheInstance : Rule (Conduct RestoringDeed RestoringCase [.givesCallbackPerUe]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF"]
  applies x := x.called oneCallbackForTheInstance.table = true
  demands x := x.done = false
  respected := ⟨.givesCallbackPerUe, [.registeringInUdm, .callbackGiven], false⟩
  broken := ⟨.givesCallbackPerUe, [.registeringInUdm, .callbackGiven], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneCallbackForTheInstance.watch : Watch oneCallbackForTheInstance where read := restoringConducts [.givesCallbackPerUe]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def udmMayPassTheNotificationOn.table : List (Line RestoringDeed RestoringCase) := [(.notifiesConsumersOfPlmn, [.restorationNotified], []), (.notifiesRegisteredCallbacks, [.restorationNotified, .callbackRegistered], []), (.restoresInSteps, [.restorationNotified, .amfAndExposureDataAffected], [])]
/-- The UDM may notify the UDM consumers of its PLMN at the callback URI of their NF profile, and others at the one that they gave when they registered. It may restore the AMF data of a UE before its Event Exposure data. -/
abbrev udmMayPassTheNotificationOn : Rule (Conduct RestoringDeed RestoringCase [.notifiesConsumersOfPlmn, .notifiesRegisteredCallbacks, .restoresInSteps]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.called udmMayPassTheNotificationOn.table = true
  demands x := x.done = true
  respected := ⟨.notifiesConsumersOfPlmn, [.restorationNotified], true⟩
  broken := ⟨.notifiesConsumersOfPlmn, [.restorationNotified], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayPassTheNotificationOn.watch : Watch udmMayPassTheNotificationOn where read := restoringConducts [.notifiesConsumersOfPlmn, .notifiesRegisteredCallbacks, .restoresInSteps]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumersMayRestore.table : List (Line RestoringDeed RestoringCase) := [(.restoresTemporaryData, [.restorationNotified, .synchronizedInTheWindow], [])]
/-- A consumer may restore the data concerned when their last synchronization was between the last replication and the recovery. -/
abbrev consumersMayRestore : Rule (Conduct RestoringDeed RestoringCase [.restoresTemporaryData]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .may
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called consumersMayRestore.table = true
  demands x := x.done = true
  respected := ⟨.restoresTemporaryData, [.restorationNotified, .synchronizedInTheWindow], true⟩
  broken := ⟨.restoresTemporaryData, [.restorationNotified, .synchronizedInTheWindow], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumersMayRestore.watch : Watch consumersMayRestore where read := restoringConducts [.restoresTemporaryData]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def otherDataAreNotRestored.table : List (Line RestoringDeed RestoringCase) := [(.restoresTemporaryData, [.restorationNotified, .synchronizedOutsideTheWindow], [.synchronizedInTheWindow])]
/-- It does not restore data that were last synchronized outside this period. -/
abbrev otherDataAreNotRestored : Rule (Conduct RestoringDeed RestoringCase [.restoresTemporaryData]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called otherDataAreNotRestored.table = true
  demands x := x.done = false
  respected := ⟨.restoresTemporaryData, [.restorationNotified, .synchronizedOutsideTheWindow], false⟩
  broken := ⟨.restoresTemporaryData, [.restorationNotified, .synchronizedOutsideTheWindow], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherDataAreNotRestored.watch : Watch otherDataAreNotRestored where read := restoringConducts [.restoresTemporaryData]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def resynchronizationIsFlagged.table : List (Line RestoringDeed RestoringCase) := [(.flagsResynchronization, [.resynchronizing], [])]
/-- The requests of a UDM consumer for the resynchronization have udrRestartInd. -/
abbrev resynchronizationIsFlagged : Rule (Conduct RestoringDeed RestoringCase [.flagsResynchronization]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "AUSF", "NEF"]
  applies x := x.called resynchronizationIsFlagged.table = true
  demands x := x.done = true
  respected := ⟨.flagsResynchronization, [.resynchronizing], true⟩
  broken := ⟨.flagsResynchronization, [.resynchronizing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resynchronizationIsFlagged.watch : Watch resynchronizationIsFlagged where read := restoringConducts [.flagsResynchronization]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def synchronizationTimeMayBeGiven.table : List (Line RestoringDeed RestoringCase) := [(.givesSynchronizationTime, [.resynchronizing, .registeringInUdm, .ownDataNotSurelyNewest], [.ownDataSurelyNewest]), (.comparesSynchronizationTime, [.synchronizationTimeReceived], []), (.givesOldSubscriptionId, [.resynchronizing, .restoringExposure], []), (.usesAnotherUdm, [.resynchronizing], [])]
/-- A UDM consumer that registers again may give its last synchronization time, and the UDM may compare it with the data in the UDR. The NEF may give the ID of its stored subscription. A UDM consumer may use another UDM instance than the one that notified it. -/
abbrev synchronizationTimeMayBeGiven : Rule (Conduct RestoringDeed RestoringCase [.givesSynchronizationTime, .comparesSynchronizationTime, .givesOldSubscriptionId, .usesAnotherUdm]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF"]
  applies x := x.called synchronizationTimeMayBeGiven.table = true
  demands x := x.done = true
  respected := ⟨.givesSynchronizationTime, [.resynchronizing, .registeringInUdm, .ownDataNotSurelyNewest], true⟩
  broken := ⟨.givesSynchronizationTime, [.resynchronizing, .registeringInUdm, .ownDataNotSurelyNewest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationTimeMayBeGiven.watch : Watch synchronizationTimeMayBeGiven where read := restoringConducts [.givesSynchronizationTime, .comparesSynchronizationTime, .givesOldSubscriptionId, .usesAnotherUdm]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newestDataHaveNoTime.table : List (Line RestoringDeed RestoringCase) := [(.givesSynchronizationTime, [.resynchronizing, .ownDataSurelyNewest], [.ownDataNotSurelyNewest])]
/-- A UDM consumer that ensures that its resynchronization is the most recent and correct does not give this time. -/
abbrev newestDataHaveNoTime : Rule (Conduct RestoringDeed RestoringCase [.givesSynchronizationTime]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF"]
  applies x := x.called newestDataHaveNoTime.table = true
  demands x := x.done = false
  respected := ⟨.givesSynchronizationTime, [.resynchronizing, .ownDataSurelyNewest], false⟩
  broken := ⟨.givesSynchronizationTime, [.resynchronizing, .ownDataSurelyNewest], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newestDataHaveNoTime.watch : Watch newestDataHaveNoTime where read := restoringConducts [.givesSynchronizationTime]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def olderRegistrationDoesNotWin.table : List (Line RestoringDeed RestoringCase) := [(.overwritesNewerRegistration, [.synchronizationTimeReceived, .receivedTimeIsOlder], [])]
/-- The UDM does not overwrite the profile when the time received is older than the registration time stored before. -/
abbrev olderRegistrationDoesNotWin : Rule (Conduct RestoringDeed RestoringCase [.overwritesNewerRegistration]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called olderRegistrationDoesNotWin.table = true
  demands x := x.done = false
  respected := ⟨.overwritesNewerRegistration, [.synchronizationTimeReceived, .receivedTimeIsOlder], false⟩
  broken := ⟨.overwritesNewerRegistration, [.synchronizationTimeReceived, .receivedTimeIsOlder], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def olderRegistrationDoesNotWin.watch : Watch olderRegistrationDoesNotWin where read := restoringConducts [.overwritesNewerRegistration]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oneUeShouldBeRestoredAtOnce.table : List (Line RestoringDeed RestoringCase) := [(.restoresOneUeAtOnce, [.restorationNotified, .restorationForOneUe], [])]
/-- When the data of an individual UE are asked for, the consumer starts the procedure immediately. -/
abbrev oneUeShouldBeRestoredAtOnce : Rule (Conduct RestoringDeed RestoringCase [.restoresOneUeAtOnce]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .should
  actors := ["PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called oneUeShouldBeRestoredAtOnce.table = true
  demands x := x.done = true
  respected := ⟨.restoresOneUeAtOnce, [.restorationNotified, .restorationForOneUe], true⟩
  broken := ⟨.restoresOneUeAtOnce, [.restorationNotified, .restorationForOneUe], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneUeShouldBeRestoredAtOnce.watch : Watch oneUeShouldBeRestoredAtOnce where read := restoringConducts [.restoresOneUeAtOnce]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def migratedTrafficIsSwitched.table : List (Line RestoringDeed RestoringCase) := [(.routesToTheTargetUdr, [.migratingSubscribers], []), (.switchesTraffic, [.newGroupForSubscribers], []), (.switchesBeforeResynchronizing, [.switchAndResynchronization], []), (.findsGroupByUser, [.rediscoveryIndicated], []), (.forgetsOldGroup, [.rediscoveryIndicated], [])]
/-- The traffic of migrated subscribers goes to the target UDR and UDM: the consumers switch it to instances of the new group, before the resynchronization when both are required. After a rediscovery indication, they select the instances by the identity of the user, and forget the group that they had. -/
abbrev migratedTrafficIsSwitched : Rule (Conduct RestoringDeed RestoringCase [.routesToTheTargetUdr, .switchesTraffic, .switchesBeforeResynchronizing, .findsGroupByUser, .forgetsOldGroup]) where
  sources := [⟨"23.527", "6.7.3"⟩]
  strength := .must
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called migratedTrafficIsSwitched.table = true
  demands x := x.done = true
  respected := ⟨.routesToTheTargetUdr, [.migratingSubscribers], true⟩
  broken := ⟨.routesToTheTargetUdr, [.migratingSubscribers], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def migratedTrafficIsSwitched.watch : Watch migratedTrafficIsSwitched where read := restoringConducts [.routesToTheTargetUdr, .switchesTraffic, .switchesBeforeResynchronizing, .findsGroupByUser, .forgetsOldGroup]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def switchAloneIsRequested.table : List (Line RestoringDeed RestoringCase) := [(.asksForSwitchAlone, [.newGroupForSubscribers, .dataAlreadyRecovered], [])]
/-- When the subscribers have a new group but their temporary data were recovered from the original UDR, the consumers are asked for the switch without a resynchronization. -/
abbrev switchAloneIsRequested : Rule (Conduct RestoringDeed RestoringCase [.asksForSwitchAlone]) where
  sources := [⟨"23.527", "6.7.3"⟩]
  strength := .must
  actors := ["UDR", "UDM"]
  applies x := x.called switchAloneIsRequested.table = true
  demands x := x.done = true
  respected := ⟨.asksForSwitchAlone, [.newGroupForSubscribers, .dataAlreadyRecovered], true⟩
  broken := ⟨.asksForSwitchAlone, [.newGroupForSubscribers, .dataAlreadyRecovered], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchAloneIsRequested.watch : Watch switchAloneIsRequested where read := restoringConducts [.asksForSwitchAlone]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfMayPassTheGroupOn.table : List (Line RestoringDeed RestoringCase) := [(.tellsGroupToOthers, [.rediscoveryIndicated, .udmGroupChanged], [])]
/-- The AMF may update the UDM Group ID in other NFs when it changed in the UE context. -/
abbrev amfMayPassTheGroupOn : Rule (Conduct RestoringDeed RestoringCase [.tellsGroupToOthers]) where
  sources := [⟨"23.527", "6.7.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.called amfMayPassTheGroupOn.table = true
  demands x := x.done = true
  respected := ⟨.tellsGroupToOthers, [.rediscoveryIndicated, .udmGroupChanged], true⟩
  broken := ⟨.tellsGroupToOthers, [.rediscoveryIndicated, .udmGroupChanged], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayPassTheGroupOn.watch : Watch amfMayPassTheGroupOn where read := restoringConducts [.tellsGroupToOthers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfLearnsTheNewAusf.table : List (Line RestoringDeed RestoringCase) := [(.tellsAmfOfNewAusf, [.ausfReallocated], [])]
/-- When a UE is moved to another AUSF, the AMF is told that a primary authentication has to go to the new one. -/
abbrev amfLearnsTheNewAusf : Rule (Conduct RestoringDeed RestoringCase [.tellsAmfOfNewAusf]) where
  sources := [⟨"23.527", "6.7.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called amfLearnsTheNewAusf.table = true
  demands x := x.done = true
  respected := ⟨.tellsAmfOfNewAusf, [.ausfReallocated], true⟩
  broken := ⟨.tellsAmfOfNewAusf, [.ausfReallocated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfLearnsTheNewAusf.watch : Watch amfLearnsTheNewAusf where read := restoringConducts [.tellsAmfOfNewAusf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfFindsTheNewAusf.table : List (Line RestoringDeed RestoringCase) := [(.discoversNewAusf, [.ausfRediscoveryIndicated, .primaryAuthenticationNeeded], [])]
/-- The AMF then discovers the new AUSF of the UE first, whenever a primary authentication is required. -/
abbrev amfFindsTheNewAusf : Rule (Conduct RestoringDeed RestoringCase [.discoversNewAusf]) where
  sources := [⟨"23.527", "6.7.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called amfFindsTheNewAusf.table = true
  demands x := x.done = true
  respected := ⟨.discoversNewAusf, [.ausfRediscoveryIndicated, .primaryAuthenticationNeeded], true⟩
  broken := ⟨.discoversNewAusf, [.ausfRediscoveryIndicated, .primaryAuthenticationNeeded], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfFindsTheNewAusf.watch : Watch amfFindsTheNewAusf where read := restoringConducts [.discoversNewAusf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ausfMayBeToldPerUe.table : List (Line RestoringDeed RestoringCase) := [(.tellsAmfPerUe, [.ausfReallocated, .fewUesMoved], [])]
/-- For one or a few UEs, the UDM may tell the AMF with the procedure for a primary authentication that the home network triggers. -/
abbrev ausfMayBeToldPerUe : Rule (Conduct RestoringDeed RestoringCase [.tellsAmfPerUe]) where
  sources := [⟨"23.527", "6.7.3.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.called ausfMayBeToldPerUe.table = true
  demands x := x.done = true
  respected := ⟨.tellsAmfPerUe, [.ausfReallocated, .fewUesMoved], true⟩
  broken := ⟨.tellsAmfPerUe, [.ausfReallocated, .fewUesMoved], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMayBeToldPerUe.watch : Watch ausfMayBeToldPerUe where read := restoringConducts [.tellsAmfPerUe]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfMayTellTheSmf.table : List (Line RestoringDeed RestoringCase) := [(.tellsSmfOfResynchronization, [.amfResynchronizesUe], [])]
/-- An AMF that has started the resynchronization for a UE may tell it to the SMFs that have PDU sessions of the UE. -/
abbrev amfMayTellTheSmf : Rule (Conduct RestoringDeed RestoringCase [.tellsSmfOfResynchronization]) where
  sources := [⟨"23.527", "6.7.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.called amfMayTellTheSmf.table = true
  demands x := x.done = true
  respected := ⟨.tellsSmfOfResynchronization, [.amfResynchronizesUe], true⟩
  broken := ⟨.tellsSmfOfResynchronization, [.amfResynchronizesUe], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayTellTheSmf.watch : Watch amfMayTellTheSmf where read := restoringConducts [.tellsSmfOfResynchronization]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfResynchronizesThen.table : List (Line RestoringDeed RestoringCase) := [(.resynchronizesTheUe, [.amfSaidItResynchronizes, .resynchronizationExpected], [])]
/-- The SMF then resynchronizes the UE at that moment, if a notification of the UDM had asked for it. -/
abbrev smfResynchronizesThen : Rule (Conduct RestoringDeed RestoringCase [.resynchronizesTheUe]) where
  sources := [⟨"23.527", "6.7.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfResynchronizesThen.table = true
  demands x := x.done = true
  respected := ⟨.resynchronizesTheUe, [.amfSaidItResynchronizes, .resynchronizationExpected], true⟩
  broken := ⟨.resynchronizesTheUe, [.amfSaidItResynchronizes, .resynchronizationExpected], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfResynchronizesThen.watch : Watch smfResynchronizesThen where read := restoringConducts [.resynchronizesTheUe]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def inconsistencyIsNotified.table : List (Line RestoringDeed RestoringCase) := [(.notifiesOfInconsistency, [.inconsistencyFound], []), (.discoversSuitableConsumer, [.inconsistencyFound, .noAffectedConsumerKnown], []), (.forwardsNoticeToConsumers, [.restorationNotified], []), (.subscribesConsumerToNotices, [.identityGivenToUdr], []), (.subscribesConsumerToNotices, [.registeringInUdm, .callbackGiven], [])]
/-- The UDR notifies its consumers when temporary data may be inconsistent, and one suitable consumer if none affected gave its identity. The UDM forwards the notification to its own consumers. Each keeps the consumers that gave their identity or callback URI as subscribed. -/
abbrev inconsistencyIsNotified : Rule (Conduct RestoringDeed RestoringCase [.notifiesOfInconsistency, .discoversSuitableConsumer, .forwardsNoticeToConsumers, .subscribesConsumerToNotices]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDR", "UDM"]
  applies x := x.called inconsistencyIsNotified.table = true
  demands x := x.done = true
  respected := ⟨.notifiesOfInconsistency, [.inconsistencyFound], true⟩
  broken := ⟨.notifiesOfInconsistency, [.inconsistencyFound], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inconsistencyIsNotified.watch : Watch inconsistencyIsNotified where read := restoringConducts [.notifiesOfInconsistency, .discoversSuitableConsumer, .forwardsNoticeToConsumers, .subscribesConsumerToNotices]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oneNotificationForEachConsumer.table : List (Line RestoringDeed RestoringCase) := [(.splitsTheNotification, [.sendingNotification], [])]
/-- Each consumer gets one single notification for all the data that it has to synchronize again, never several for its parts. -/
abbrev oneNotificationForEachConsumer : Rule (Conduct RestoringDeed RestoringCase [.splitsTheNotification]) where
  sources := [⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["UDR", "UDM"]
  applies x := x.called oneNotificationForEachConsumer.table = true
  demands x := x.done = false
  respected := ⟨.splitsTheNotification, [.sendingNotification], false⟩
  broken := ⟨.splitsTheNotification, [.sendingNotification], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneNotificationForEachConsumer.watch : Watch oneNotificationForEachConsumer where read := restoringConducts [.splitsTheNotification]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumersResynchronize.table : List (Line RestoringDeed RestoringCase) := [(.registersAgainInUdm, [.resynchronizing, .affectedProfileFound, .registersInUdmType], []), (.subscribesAgainToData, [.resynchronizing, .affectedProfileFound, .subscribesDataType], []), (.confirmsAuthenticationAgain, [.resynchronizing, .affectedProfileFound, .isAusf], []), (.subscribesAgainToEvents, [.resynchronizing, .affectedProfileFound, .exposureSubscriber], []), (.writesAgainInUdr, [.resynchronizing, .affectedProfileFound, .usesUdrDirectly], [])]
/-- For what is affected, a consumer that registers in the UDM registers again, one that had subscribed to subscription data subscribes again, the AUSF confirms the authentication again, and the NEF subscribes to the exposure events again. A consumer of the UDR itself writes its resources there again. -/
abbrev consumersResynchronize : Rule (Conduct RestoringDeed RestoringCase [.registersAgainInUdm, .subscribesAgainToData, .confirmsAuthenticationAgain, .subscribesAgainToEvents, .writesAgainInUdr]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called consumersResynchronize.table = true
  demands x := x.done = true
  respected := ⟨.registersAgainInUdm, [.resynchronizing, .affectedProfileFound, .registersInUdmType], true⟩
  broken := ⟨.registersAgainInUdm, [.resynchronizing, .affectedProfileFound, .registersInUdmType], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumersResynchronize.watch : Watch consumersResynchronize where read := restoringConducts [.registersAgainInUdm, .subscribesAgainToData, .confirmsAuthenticationAgain, .subscribesAgainToEvents, .writesAgainInUdr]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def udmWritesWhatIsRestored.table : List (Line RestoringDeed RestoringCase) := [(.writesProfileInUdr, [.flaggedRegistration, .timeNotReceived], [.synchronizationTimeReceived]), (.writesProfileInUdr, [.flaggedRegistration, .synchronizationTimeReceived, .receivedTimeIsNotOlder], [.receivedTimeIsOlder]), (.passesResynchronizationToUdr, [.flaggedOtherRequest], []), (.overwritesOrCreatesProfile, [.flaggedRequestAtUdr], []), (.restoresAmfSmfExposure, [.exposureToRestore, .eventsForAmfOrSmf, .exposureInfoMissing], []), (.restoresAmfSmfExposure, [.exposureRestored, .eventsForAmfOrSmf], [])]
/-- The UDM writes a registration with udrRestartInd over the profile in the UDR, or creates it, unless the time received is older than the one stored. For the other requests with this flag, it sends the UDR the corresponding one, and the UDR overwrites or creates the profile. The UDM also restores what the UDR had of the Event Exposure of the AMF and SMF. -/
abbrev udmWritesWhatIsRestored : Rule (Conduct RestoringDeed RestoringCase [.writesProfileInUdr, .passesResynchronizationToUdr, .overwritesOrCreatesProfile, .restoresAmfSmfExposure]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM", "UDR"]
  applies x := x.called udmWritesWhatIsRestored.table = true
  demands x := x.done = true
  respected := ⟨.writesProfileInUdr, [.flaggedRegistration, .timeNotReceived], true⟩
  broken := ⟨.writesProfileInUdr, [.flaggedRegistration, .timeNotReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmWritesWhatIsRestored.watch : Watch udmWritesWhatIsRestored where read := restoringConducts [.writesProfileInUdr, .passesResynchronizationToUdr, .overwritesOrCreatesProfile, .restoresAmfSmfExposure]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def noticeGoesToTheCallback.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.restorationNotice, [.sendingNotification], [], [.copies .recipient .callbackOfConsumer])]
/-- The notification goes to the dataRestorationCallbackUri of the consumer. -/
abbrev noticeGoesToTheCallback : Rule (Writing RestoringMessage RestoringItem RestoringCase [.restorationNotice]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDR", "UDM"]
  applies x := x.called noticeGoesToTheCallback.table = true ∧ x.sent = true
  demands x := x.fits noticeGoesToTheCallback.table = true
  respected := ⟨.restorationNotice, [.sendingNotification], [(.callbackOfConsumer, [11])], [(.recipient, [11])], true⟩
  broken := ⟨.restorationNotice, [.sendingNotification], [(.callbackOfConsumer, [11])], [(.recipient, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeGoesToTheCallback.watch : Watch noticeGoesToTheCallback where read := restoringWritings [.restorationNotice]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def consumersRegisterTheirCallback.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.nrfProfile, [.restorationSupported], [], [.has .callbackUri])]
/-- A UDR or UDM consumer that supports the restoration has a dataRestorationCallbackUri in its NF profile. -/
abbrev consumersRegisterTheirCallback : Rule (Writing RestoringMessage RestoringItem RestoringCase [.nrfProfile]) where
  sources := [⟨"23.527", "6.7.1"⟩, ⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM", "PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called consumersRegisterTheirCallback.table = true ∧ x.sent = true
  demands x := x.fits consumersRegisterTheirCallback.table = true
  respected := ⟨.nrfProfile, [.restorationSupported], [], [(.callbackUri, [135])], true⟩
  broken := ⟨.nrfProfile, [.restorationSupported], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumersRegisterTheirCallback.watch : Watch consumersRegisterTheirCallback where read := restoringWritings [.nrfProfile]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def consumersAreRemembered.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.consumerRecord, [.identityGivenToUdr], [], [.copies .consumerIdentity .identityReceived]), (.consumerRecord, [.registeringInUdm, .callbackGiven], [], [.copies .callbackUri .callbackReceived])]
/-- The UDR stores the identity that a consumer gave, and the UDM the callback URI that a consumer gave. -/
abbrev consumersAreRemembered : Rule (Writing RestoringMessage RestoringItem RestoringCase [.consumerRecord]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDR", "UDM"]
  applies x := x.called consumersAreRemembered.table = true
  demands x := x.sent = true ∧ x.fits consumersAreRemembered.table = true
  respected := ⟨.consumerRecord, [.identityGivenToUdr], [(.identityReceived, [139])], [(.consumerIdentity, [139])], true⟩
  broken := ⟨.consumerRecord, [.identityGivenToUdr], [(.identityReceived, [139])], [(.consumerIdentity, [140])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumersAreRemembered.watch : Watch consumersAreRemembered where read := restoringWritings [.consumerRecord]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def resetIdIsPassedOn.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.answerWithResetId, [.resetIdFromUdr], [], [.copies .resetId .resetIdReceived])]
/-- The UDM gives its consumer the Reset-ID that it received from the UDR. -/
abbrev resetIdIsPassedOn : Rule (Writing RestoringMessage RestoringItem RestoringCase [.answerWithResetId]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called resetIdIsPassedOn.table = true
  demands x := x.sent = true ∧ x.fits resetIdIsPassedOn.table = true
  respected := ⟨.answerWithResetId, [.resetIdFromUdr], [(.resetIdReceived, [143])], [(.resetId, [143])], true⟩
  broken := ⟨.answerWithResetId, [.resetIdFromUdr], [(.resetIdReceived, [143])], [(.resetId, [144])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetIdIsPassedOn.watch : Watch resetIdIsPassedOn where read := restoringWritings [.answerWithResetId]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def synchronizationIsRecorded.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.synchronizedProfile, [.writesDataInUdr], [], [.copies .synchronizationTime .timeOfWriting]), (.synchronizedProfile, [.resetIdAtConsumer], [], [.copies .resetId .resetIdReceived])]
/-- An NF other than the UDM records in the profile the time when it created or updated data in the UDR, and the Reset-ID if it received one. -/
abbrev synchronizationIsRecorded : Rule (Writing RestoringMessage RestoringItem RestoringCase [.synchronizedProfile]) where
  sources := [⟨"23.527", "6.7.2"⟩, ⟨"23.527", "6.7.1"⟩]
  strength := .must
  actors := ["PCF", "NEF", "AMF", "SMF", "SMSF", "AUSF"]
  applies x := x.called synchronizationIsRecorded.table = true
  demands x := x.sent = true ∧ x.fits synchronizationIsRecorded.table = true
  respected := ⟨.synchronizedProfile, [.writesDataInUdr], [(.timeOfWriting, [147])], [(.synchronizationTime, [147])], true⟩
  broken := ⟨.synchronizedProfile, [.writesDataInUdr], [(.timeOfWriting, [147])], [(.synchronizationTime, [148])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationIsRecorded.watch : Watch synchronizationIsRecorded where read := restoringWritings [.synchronizedProfile]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ausfGivesItsTime.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.ausfConfirmation, [.resynchronizing, .isAusf], [], [.copies .synchronizationTime .storedSynchronizationTime])]
/-- The confirmation of the AUSF has the time of the last synchronization of the authentication that it stored. -/
abbrev ausfGivesItsTime : Rule (Writing RestoringMessage RestoringItem RestoringCase [.ausfConfirmation]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.called ausfGivesItsTime.table = true ∧ x.sent = true
  demands x := x.fits ausfGivesItsTime.table = true
  respected := ⟨.ausfConfirmation, [.resynchronizing, .isAusf], [(.storedSynchronizationTime, [147])], [(.synchronizationTime, [147])], true⟩
  broken := ⟨.ausfConfirmation, [.resynchronizing, .isAusf], [(.storedSynchronizationTime, [147])], [(.synchronizationTime, [148])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfGivesItsTime.watch : Watch ausfGivesItsTime where read := restoringWritings [.ausfConfirmation]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def nefKeepsTheNewSubscription.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.nefSubscription, [.newSubscriptionIdReceived], [], [.copies .subscriptionId .subscriptionIdReceived])]
/-- The NEF replaces the subscription ID that it stored by the one received in the answer. -/
abbrev nefKeepsTheNewSubscription : Rule (Writing RestoringMessage RestoringItem RestoringCase [.nefSubscription]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.called nefKeepsTheNewSubscription.table = true
  demands x := x.sent = true ∧ x.fits nefKeepsTheNewSubscription.table = true
  respected := ⟨.nefSubscription, [.newSubscriptionIdReceived], [(.subscriptionIdReceived, [153])], [(.subscriptionId, [153])], true⟩
  broken := ⟨.nefSubscription, [.newSubscriptionIdReceived], [(.subscriptionIdReceived, [153])], [(.subscriptionId, [154])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefKeepsTheNewSubscription.watch : Watch nefKeepsTheNewSubscription where read := restoringWritings [.nefSubscription]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def udmSubscribesAgainAtAmfOrSmf.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.exposureRequest, [.exposureToRestore, .eventsForAmfOrSmf, .exposureInfoMissing], [], [.has .udrRestartMark]), (.exposureRequest, [.exposureRestored, .eventsForAmfOrSmf], [], [.has .udrRestartMark])]
/-- When the exposure events to restore, or restored, are for the AMF or the SMF, the UDM sends these an Event Exposure subscription request with udrRestartInd; in the first case if the UDR has nothing stored about them. -/
abbrev udmSubscribesAgainAtAmfOrSmf : Rule (Writing RestoringMessage RestoringItem RestoringCase [.exposureRequest]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called udmSubscribesAgainAtAmfOrSmf.table = true
  demands x := x.sent = true ∧ x.fits udmSubscribesAgainAtAmfOrSmf.table = true
  respected := ⟨.exposureRequest, [.exposureToRestore, .eventsForAmfOrSmf, .exposureInfoMissing], [], [(.udrRestartMark, [1])], true⟩
  broken := ⟨.exposureRequest, [.exposureToRestore, .eventsForAmfOrSmf, .exposureInfoMissing], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmSubscribesAgainAtAmfOrSmf.watch : Watch udmSubscribesAgainAtAmfOrSmf where read := restoringWritings [.exposureRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def restoredRegistrationIsDatedNow.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.registrationRecord, [.synchronizationTimeReceived, .registrationWritten], [], [.copies .registrationTime .currentTime])]
/-- The registration that the UDM writes for a request with a lastSynchronizationTime has the current time as registration time. -/
abbrev restoredRegistrationIsDatedNow : Rule (Writing RestoringMessage RestoringItem RestoringCase [.registrationRecord]) where
  sources := [⟨"23.527", "6.7.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called restoredRegistrationIsDatedNow.table = true ∧ x.sent = true
  demands x := x.fits restoredRegistrationIsDatedNow.table = true
  respected := ⟨.registrationRecord, [.synchronizationTimeReceived, .registrationWritten], [(.currentTime, [159])], [(.registrationTime, [159])], true⟩
  broken := ⟨.registrationRecord, [.synchronizationTimeReceived, .registrationWritten], [(.currentTime, [159])], [(.registrationTime, [160])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoredRegistrationIsDatedNow.watch : Watch restoredRegistrationIsDatedNow where read := restoringWritings [.registrationRecord]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ausfChangeIsDescribed.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.ausfNotice, [.ausfReallocated, .sendingNotification], [], [.copies .userRanges .movedUsers, .copies .plmnOfNotice .plmnOfAusf, .has .ausfRediscoveryMark])]
/-- The notification to the AMF for UEs moved to another AUSF has their SUPI or GPSI ranges, the PLMN ID of the AUSF and the AUSF rediscovery indication. -/
abbrev ausfChangeIsDescribed : Rule (Writing RestoringMessage RestoringItem RestoringCase [.ausfNotice]) where
  sources := [⟨"23.527", "6.7.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.called ausfChangeIsDescribed.table = true ∧ x.sent = true
  demands x := x.fits ausfChangeIsDescribed.table = true
  respected := ⟨.ausfNotice, [.ausfReallocated, .sendingNotification], [(.movedUsers, [163]), (.plmnOfAusf, [167])], [(.userRanges, [163]), (.plmnOfNotice, [167]), (.ausfRediscoveryMark, [1])], true⟩
  broken := ⟨.ausfNotice, [.ausfReallocated, .sendingNotification], [(.movedUsers, [163]), (.plmnOfAusf, [167])], [(.userRanges, [164]), (.plmnOfNotice, [167]), (.ausfRediscoveryMark, [1])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfChangeIsDescribed.watch : Watch ausfChangeIsDescribed where read := restoringWritings [.ausfNotice]

end FiveG.UserPlane
