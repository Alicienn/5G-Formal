import FiveG.UserPlane.ProfileRestoration

/-! The rules of `ProfileRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def profileRestorationCourse1 : List Event := [
  restoringSays 1 "udr" .supportsDataRestoration [] true,
  restoringSays 2 "udr" .usesRestorationForMigration [.migratingSubscribers] true,
  restoringSays 3 "udr" .notifiesAfterRestart [.udrRestarted, .notificationPolicy] true,
  restoringSays 4 "udr" .namesAffectedData [.sendingNotification] true,
  restoringSays 5 "udr" .givesReplicationTime [.sendingNotification] true,
  restoringSays 6 "udr" .givesRecoveryTime [.sendingNotification] true,
  restoringSays 7 "udr" .givesTimeLimit [.sendingNotification] true,
  restoringSays 8 "udr" .givesMigrationIndications [.sendingNotification, .migratingSubscribers] true,
  restoringSays 9 "udr" .narrowsTheNotification [.sendingNotification] true,
  restoringSays 10 "udm" .givesSomeIdentifier [.sendingNotification, .toAnotherPlmn] true,
  restoringSays 11 "udm" .supportsEveryIdentifier [.restorationNotified] true,
  restoringSays 12 "udm" .intersectsIdentifiers [.restorationNotified, .severalIdentifiers] true,
  restoringSays 13 "udr" .givesTimesInUtc [.timeInNotification] true,
  restoringSays 14 "udm" .finishesInTime [.resynchronizing, .timeLimitGiven] true,
  restoringSays 15 "udm" .spreadsTheRestoration [.resynchronizing, .timeLimitGiven] true,
  restoringSays 16 "udm" .tellsItsIdentityToUdr [.storingTemporaryData] true,
  restoringSays 17 "udm" .givesCallbackToUdm [.registeringInUdm] true,
  restoringSays 18 "udm" .givesResetId [.storingTemporaryData] true,
  restoringSays 19 "amf" .givesProfileCallbackUri [.registeringInUdm, .callbackGiven] true,
  restoringSays 20 "amf" .givesCallbackPerUe [.registeringInUdm, .callbackGiven] false,
  restoringSays 21 "udm" .notifiesConsumersOfPlmn [.restorationNotified] true,
  restoringSays 22 "udm" .notifiesRegisteredCallbacks [.restorationNotified, .callbackRegistered] true,
  restoringSays 23 "udm" .restoresInSteps [.restorationNotified, .amfAndExposureDataAffected] true
]

def profileRestorationSubject1 : Subject where
  title := "23.527: restoration of UDR data"
  members := [⟨dataRestorationIsOptional.watch⟩, ⟨restartShouldBeNotified.watch⟩, ⟨notificationMayDescribeTheLoss.watch⟩, ⟨notificationShouldBeNarrow.watch⟩, ⟨otherPlmnsNeedAnIdentifier.watch⟩, ⟨identifiersAreUnderstood.watch⟩, ⟨restorationTimesAreUtc.watch⟩, ⟨timeLimitIsKept.watch⟩, ⟨consumersMayAnnounceThemselves.watch⟩, ⟨callbackIsThatOfTheProfile.watch⟩, ⟨oneCallbackForTheInstance.watch⟩, ⟨udmMayPassTheNotificationOn.watch⟩]
  scenario := profileRestorationCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def profileRestorationCourse2 : List Event := [
  restoringSays 1 "udm" .restoresTemporaryData [.restorationNotified, .synchronizedInTheWindow] true,
  restoringSays 2 "udm" .restoresTemporaryData [.restorationNotified, .synchronizedOutsideTheWindow] false,
  restoringSays 3 "amf" .flagsResynchronization [.resynchronizing] true,
  restoringSays 4 "amf" .givesSynchronizationTime [.resynchronizing, .registeringInUdm, .ownDataNotSurelyNewest] true,
  restoringSays 5 "amf" .comparesSynchronizationTime [.synchronizationTimeReceived] true,
  restoringSays 6 "amf" .givesOldSubscriptionId [.resynchronizing, .restoringExposure] true,
  restoringSays 7 "amf" .usesAnotherUdm [.resynchronizing] true,
  restoringSays 8 "amf" .givesSynchronizationTime [.resynchronizing, .ownDataSurelyNewest] false,
  restoringSays 9 "udm" .overwritesNewerRegistration [.synchronizationTimeReceived, .receivedTimeIsOlder] false,
  restoringSays 10 "pcf" .restoresOneUeAtOnce [.restorationNotified, .restorationForOneUe] true,
  restoringSays 11 "udm" .routesToTheTargetUdr [.migratingSubscribers] true,
  restoringSays 12 "udm" .switchesTraffic [.newGroupForSubscribers] true,
  restoringSays 13 "udm" .switchesBeforeResynchronizing [.switchAndResynchronization] true,
  restoringSays 14 "udm" .findsGroupByUser [.rediscoveryIndicated] true,
  restoringSays 15 "udm" .forgetsOldGroup [.rediscoveryIndicated] true,
  restoringSays 16 "udr" .asksForSwitchAlone [.newGroupForSubscribers, .dataAlreadyRecovered] true,
  restoringSays 17 "amf" .tellsGroupToOthers [.rediscoveryIndicated, .udmGroupChanged] true,
  restoringSays 18 "udm" .tellsAmfOfNewAusf [.ausfReallocated] true,
  restoringSays 19 "amf" .discoversNewAusf [.ausfRediscoveryIndicated, .primaryAuthenticationNeeded] true
]

def profileRestorationSubject2 : Subject where
  title := "23.527: restoration of UDR data (2)"
  members := [⟨consumersMayRestore.watch⟩, ⟨otherDataAreNotRestored.watch⟩, ⟨resynchronizationIsFlagged.watch⟩, ⟨synchronizationTimeMayBeGiven.watch⟩, ⟨newestDataHaveNoTime.watch⟩, ⟨olderRegistrationDoesNotWin.watch⟩, ⟨oneUeShouldBeRestoredAtOnce.watch⟩, ⟨migratedTrafficIsSwitched.watch⟩, ⟨switchAloneIsRequested.watch⟩, ⟨amfMayPassTheGroupOn.watch⟩, ⟨amfLearnsTheNewAusf.watch⟩, ⟨amfFindsTheNewAusf.watch⟩]
  scenario := profileRestorationCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def profileRestorationCourse3 : List Event := [
  restoringSays 1 "udm" .tellsAmfPerUe [.ausfReallocated, .fewUesMoved] true,
  restoringSays 2 "amf" .tellsSmfOfResynchronization [.amfResynchronizesUe] true,
  restoringSays 3 "smf" .resynchronizesTheUe [.amfSaidItResynchronizes, .resynchronizationExpected] true
]

def profileRestorationSubject3 : Subject where
  title := "23.527: restoration of UDR data (3)"
  members := [⟨ausfMayBeToldPerUe.watch⟩, ⟨amfMayTellTheSmf.watch⟩, ⟨smfResynchronizesThen.watch⟩]
  scenario := profileRestorationCourse3
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
