import FiveG.Smf.ProceduresContextStatus

/-! The subjects of the rules of `FiveG/Smf/ProceduresContextStatus.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresContextStatusSubject1 : Subject where
  title := "5G SMF procedures: release of an SM context (1)"
  members := [⟨contextReleaseHasItsOccasion.watch⟩, ⟨contextReleaseGoesToItsContext.watch⟩, ⟨contextReleaseIsSilent.watch⟩, ⟨localReleaseIsIndicated.watch⟩,
    ⟨wholeReleaseHasNoIndication.watch⟩, ⟨contextReleaseGivesItsCause.watch⟩, ⟨contextReleasePassesTheData.watch⟩, ⟨releasedContextHasItsCode.watch⟩,
    ⟨releasedContextIsDescribed.watch⟩, ⟨releaseWithoutContentIsEmpty.watch⟩]
  scenario := courseOfAmfDeed 1 contextReleaseHasItsOccasion.respected ++
    courseOfAmfMessage 2 contextReleaseGoesToItsContext.respected ++
    courseOfAmfDeed 3 contextReleaseIsSilent.respected ++
    courseOfAmfMessage 4 localReleaseIsIndicated.respected ++
    courseOfAmfMessage 5 wholeReleaseHasNoIndication.respected ++
    courseOfAmfMessage 6 contextReleaseGivesItsCause.respected ++
    courseOfAmfDeed 7 contextReleasePassesTheData.respected ++
    courseOfAmfMessage 8 releasedContextHasItsCode.respected ++
    courseOfAmfMessage 9 releasedContextIsDescribed.respected ++
    courseOfAmfMessage 10 releaseWithoutContentIsEmpty.respected
  together := Or.inr (by decide +kernel)

def proceduresContextStatusSubject2 : Subject where
  title := "5G SMF procedures: release of an SM context (2)"
  members := [⟨localReleaseStaysLocal.watch⟩, ⟨localReleaseIsNotToldToTheAnchor.watch⟩, ⟨contextReleaseFailureHasAListedCode.watch⟩, ⟨contextReleaseFailureIsExplained.watch⟩]
  scenario := courseOfAmfDeed 1 localReleaseStaysLocal.respected ++
    courseOfAmfDeed 2 localReleaseIsNotToldToTheAnchor.respected ++
    courseOfAmfMessage 3 contextReleaseFailureHasAListedCode.respected ++
    courseOfAmfMessage 4 contextReleaseFailureIsExplained.respected
  together := Or.inr (by decide +kernel)

def proceduresContextStatusSubject3 : Subject where
  title := "5G SMF procedures: notification of the status of an SM context"
  members := [⟨statusIsNotified.watch⟩, ⟨statusMayBeNotified.watch⟩, ⟨someStatusesNeedAFeature.watch⟩, ⟨statusGoesToTheGivenUri.watch⟩]
  scenario := courseOfAmfDeed 1 statusIsNotified.respected ++
    courseOfAmfDeed 2 statusMayBeNotified.respected ++
    courseOfAmfDeed 3 someStatusesNeedAFeature.respected ++
    courseOfAmfMessage 4 statusGoesToTheGivenUri.respected
  together := Or.inr (by decide +kernel)

def proceduresContextStatusSubject4 : Subject where
  title := "5G SMF procedures: notified status of an SM context"
  members := [⟨statusFitsItsOccasion.watch⟩, ⟨transferTellsItsCause.watch⟩, ⟨statusHasItsDetails.watch⟩, ⟨unusedDnaiHasNoTarget.watch⟩,
    ⟨oldSessionMayBeNamed.watch⟩, ⟨oldGuamiShouldBeNamed.watch⟩]
  scenario := courseOfAmfMessage 1 statusFitsItsOccasion.respected ++
    courseOfAmfMessage 2 transferTellsItsCause.respected ++
    courseOfAmfMessage 3 statusHasItsDetails.respected ++
    courseOfAmfMessage 4 unusedDnaiHasNoTarget.respected ++
    courseOfAmfMessage 5 oldSessionMayBeNamed.respected ++
    courseOfAmfMessage 6 oldGuamiShouldBeNamed.respected
  together := Or.inr (by decide +kernel)

def proceduresContextStatusSubject5 : Subject where
  title := "5G SMF procedures: answer to the notification of a status"
  members := [⟨notifiedStatusHasItsCode.watch⟩, ⟨notifiedStatusHasAnEmptyAnswer.watch⟩, ⟨amfFollowsTheStatus.watch⟩, ⟨handedOverSessionStaysInTheAmf.watch⟩,
    ⟨exhaustedSmfShouldWait.watch⟩, ⟨contextStatusFailureHasAListedCode.watch⟩, ⟨contextStatusFailureIsExplained.watch⟩, ⟨notificationMayBeRedirected.watch⟩,
    ⟨redirectedNotificationIsSentAgain.watch⟩]
  scenario := courseOfAmfMessage 1 notifiedStatusHasItsCode.respected ++
    courseOfAmfMessage 2 notifiedStatusHasAnEmptyAnswer.respected ++
    courseOfAmfDeed 3 amfFollowsTheStatus.respected ++
    courseOfAmfDeed 4 handedOverSessionStaysInTheAmf.respected ++
    courseOfAmfDeed 5 exhaustedSmfShouldWait.respected ++
    courseOfAmfMessage 6 contextStatusFailureHasAListedCode.respected ++
    courseOfAmfMessage 7 contextStatusFailureIsExplained.respected ++
    courseOfAmfMessage 8 notificationMayBeRedirected.respected ++
    courseOfAmfDeed 9 redirectedNotificationIsSentAgain.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
