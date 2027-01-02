import FiveG.Amf.ProceduresBroadcast

/-! The subjects of the rules of `FiveG/Amf/ProceduresBroadcast.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def broadcastSessionSubject : Subject where
  title := "5G AMF procedures: broadcast sessions"
  members := [⟨broadcastOperationsHaveTheirProcedures.watch⟩, ⟨broadcastSessionHasOneContext.watch⟩, ⟨broadcastRequestsHaveTheirMethodAndUri.watch⟩, ⟨broadcastStartHasItsContent.watch⟩,
    ⟨broadcastStartMayHaveMore.watch⟩, ⟨broadcastUpdateMayHaveItsContent.watch⟩, ⟨restorationHasItsOwnOptions.watch⟩, ⟨broadcastReleaseHasNoContent.watch⟩, ⟨broadcastSuccessHasItsCode.watch⟩,
    ⟨broadcastAnswerHasItsContent.watch⟩, ⟨broadcastAnswerIsNotCompleteEarly.watch⟩, ⟨broadcastAnswerMayHaveContainers.watch⟩, ⟨broadcastStartShouldBeAnsweredEarly.watch⟩,
    ⟨failedBroadcastRequestHasAListedCode.watch⟩, ⟨failedBroadcastMayBeExplained.watch⟩]
  scenario := courseOfAmfDeed 1 broadcastOperationsHaveTheirProcedures.respected ++ courseOfAmfDeed 2 broadcastSessionHasOneContext.respected ++
    courseOfAmfMessage 3 broadcastRequestsHaveTheirMethodAndUri.respected ++ courseOfAmfMessage 4 broadcastStartHasItsContent.respected ++ courseOfAmfMessage 5 broadcastStartMayHaveMore.respected ++
    courseOfAmfMessage 6 broadcastUpdateMayHaveItsContent.respected ++ courseOfAmfMessage 7 restorationHasItsOwnOptions.respected ++ courseOfAmfMessage 8 broadcastReleaseHasNoContent.respected ++
    courseOfAmfMessage 9 broadcastSuccessHasItsCode.respected ++ courseOfAmfMessage 10 broadcastAnswerHasItsContent.respected ++ courseOfAmfMessage 11 broadcastAnswerIsNotCompleteEarly.respected ++
    courseOfAmfMessage 12 broadcastAnswerMayHaveContainers.respected ++ courseOfAmfDeed 13 broadcastStartShouldBeAnsweredEarly.respected ++
    courseOfAmfMessage 14 failedBroadcastRequestHasAListedCode.respected ++ courseOfAmfMessage 15 failedBroadcastMayBeExplained.respected
  together := Or.inr (by decide +kernel)

def broadcastNoticeSubject : Subject where
  title := "5G AMF procedures: status of broadcast sessions"
  members := [⟨laterRanAnswersAreNotified.watch⟩, ⟨incompleteBroadcastShouldBeTold.watch⟩, ⟨incompletionIsNotToldEarly.watch⟩, ⟨ranFailuresMayBeTold.watch⟩, ⟨unaffectedNodesMayBeLeftAlone.watch⟩,
    ⟨affectedNodesAreContacted.watch⟩, ⟨broadcastNoticeHasItsContent.watch⟩, ⟨containersNameTheirNode.watch⟩, ⟨releaseRequiredByNodesMayBeHandled.watch⟩, ⟨requiredReleaseIsDescribed.watch⟩,
    ⟨sessionMayBeRestoredByTheConsumer.watch⟩, ⟨sessionReleasedByAllNodesEnds.watch⟩, ⟨releasedSessionIsMarked.watch⟩, ⟨keptSessionIsNotMarked.watch⟩, ⟨broadcastNoticeIsAcknowledged.watch⟩,
    ⟨transportRequestIsAnswered.watch⟩, ⟨refusedBroadcastNoticeHasAListedCode.watch⟩]
  scenario := courseOfAmfDeed 1 laterRanAnswersAreNotified.respected ++ courseOfAmfDeed 2 incompleteBroadcastShouldBeTold.respected ++ courseOfAmfDeed 3 incompletionIsNotToldEarly.respected ++
    courseOfAmfDeed 4 ranFailuresMayBeTold.respected ++ courseOfAmfDeed 5 unaffectedNodesMayBeLeftAlone.respected ++ courseOfAmfDeed 6 affectedNodesAreContacted.respected ++
    courseOfAmfMessage 7 broadcastNoticeHasItsContent.respected ++ courseOfAmfMessage 8 containersNameTheirNode.respected ++ courseOfAmfDeed 9 releaseRequiredByNodesMayBeHandled.respected ++
    courseOfAmfMessage 10 requiredReleaseIsDescribed.respected ++ courseOfAmfDeed 11 sessionMayBeRestoredByTheConsumer.respected ++ courseOfAmfDeed 12 sessionReleasedByAllNodesEnds.respected ++
    courseOfAmfMessage 13 releasedSessionIsMarked.respected ++ courseOfAmfMessage 14 keptSessionIsNotMarked.respected ++ courseOfAmfMessage 15 broadcastNoticeIsAcknowledged.respected ++
    courseOfAmfMessage 16 transportRequestIsAnswered.respected ++ courseOfAmfMessage 17 refusedBroadcastNoticeHasAListedCode.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
