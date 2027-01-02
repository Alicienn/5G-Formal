import FiveG.Amf.ProceduresNotices

/-! The subjects of the rules of `FiveG/Amf/ProceduresNotices.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def messageNoticesSubject : Subject where
  title := "5G AMF procedures: notification of N1 and N2 messages"
  members := [⟨messagesArePassedOnInTheirProcedures.watch⟩, ⟨messageNoticesAreSentToTheirUri.watch⟩, ⟨messageNoticesHaveTheirContent.watch⟩, ⟨messageNoticesAreAcknowledged.watch⟩,
    ⟨acknowledgedNoticeHasNoContent.watch⟩, ⟨refusedMessageNoticeHasAListedCode.watch⟩, ⟨refusedMessageNoticeIsExplained.watch⟩]
  scenario := courseOfAmfDeed 1 messagesArePassedOnInTheirProcedures.respected ++ courseOfAmfMessage 2 messageNoticesAreSentToTheirUri.respected ++
    courseOfAmfMessage 3 messageNoticesHaveTheirContent.respected ++ courseOfAmfMessage 4 messageNoticesAreAcknowledged.respected ++ courseOfAmfMessage 5 acknowledgedNoticeHasNoContent.respected ++
    courseOfAmfMessage 6 refusedMessageNoticeHasAListedCode.respected ++ courseOfAmfMessage 7 refusedMessageNoticeIsExplained.respected
  together := Or.inr (by decide +kernel)

def defaultNoticeUriSubject : Subject where
  title := "5G AMF procedures: where a message goes without a subscription"
  members := [⟨noticeUriComesFromTheNrf.watch⟩, ⟨consumerIsFoundForTheNotice.watch⟩]
  scenario := courseOfAmfDeed 1 noticeUriComesFromTheNrf.respected ++ courseOfAmfDeed 2 consumerIsFoundForTheNotice.respected
  together := Or.inr (by decide +kernel)

def n1NoticeContentSubject : Subject where
  title := "5G AMF procedures: N1 messages of each procedure"
  members := [⟨reroutedRegistrationHasItsContext.watch⟩, ⟨reroutedRegistrationNamesTheRan.watch⟩, ⟨reroutedRegistrationIsInTheClear.watch⟩, ⟨locationNoticesHaveTheirCorrelation.watch⟩,
    ⟨locationNoticeMayNameTheCell.watch⟩, ⟨uePolicyMessagesGoToThePcf.watch⟩, ⟨locationAndPolicyMessagesReachTheirFunction.watch⟩, ⟨pruNoticesHaveWhatIsKnown.watch⟩,
    ⟨pruNoticeNamesTheCell.watch⟩, ⟨userPlaneConnectionFollowsTheLmf.watch⟩]
  scenario := courseOfAmfMessage 1 reroutedRegistrationHasItsContext.respected ++ courseOfAmfMessage 2 reroutedRegistrationNamesTheRan.respected ++
    courseOfAmfDeed 3 reroutedRegistrationIsInTheClear.respected ++ courseOfAmfMessage 4 locationNoticesHaveTheirCorrelation.respected ++
    courseOfAmfMessage 5 locationNoticeMayNameTheCell.respected ++ courseOfAmfMessage 6 uePolicyMessagesGoToThePcf.respected ++
    courseOfAmfDeed 7 locationAndPolicyMessagesReachTheirFunction.respected ++ courseOfAmfMessage 8 pruNoticesHaveWhatIsKnown.respected ++ courseOfAmfMessage 9 pruNoticeNamesTheCell.respected ++
    courseOfAmfDeed 10 userPlaneConnectionFollowsTheLmf.respected
  together := Or.inr (by decide +kernel)

def n2NoticeContentSubject : Subject where
  title := "5G AMF procedures: N2 information of each procedure"
  members := [⟨completedHandoverIsNotified.watch⟩, ⟨handoverAsksForItsNotice.watch⟩, ⟨completedHandoverHasItsContent.watch⟩, ⟨completedHandoverHasNoContainer.watch⟩,
    ⟨completedHandoverNamesTheContext.watch⟩, ⟨sourceEndsItsPartOfTheHandover.watch⟩, ⟨handedOverContextMayStayAWhile.watch⟩, ⟨secondaryRatUsageIsReturned.watch⟩,
    ⟨positioningInformationHasItsCorrelation.watch⟩, ⟨positioningAndRemovalReachTheirFunction.watch⟩, ⟨forwardedSignallingHasItsContent.watch⟩, ⟨forwardedSignallingNamesTheRan.watch⟩]
  scenario := courseOfAmfDeed 1 completedHandoverIsNotified.respected ++ courseOfAmfMessage 2 handoverAsksForItsNotice.respected ++ courseOfAmfMessage 3 completedHandoverHasItsContent.respected ++
    courseOfAmfMessage 4 completedHandoverHasNoContainer.respected ++ courseOfAmfMessage 5 completedHandoverNamesTheContext.respected ++ courseOfAmfDeed 6 sourceEndsItsPartOfTheHandover.respected ++
    courseOfAmfDeed 7 handedOverContextMayStayAWhile.respected ++ courseOfAmfMessage 8 secondaryRatUsageIsReturned.respected ++
    courseOfAmfMessage 9 positioningInformationHasItsCorrelation.respected ++ courseOfAmfDeed 10 positioningAndRemovalReachTheirFunction.respected ++
    courseOfAmfMessage 11 forwardedSignallingHasItsContent.respected ++ courseOfAmfMessage 12 forwardedSignallingNamesTheRan.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
