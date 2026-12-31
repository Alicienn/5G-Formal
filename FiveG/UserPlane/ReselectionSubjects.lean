import FiveG.UserPlane.Reselection

/-! The rules of `Reselection.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def reselectionCourse1 : List Event := [
  restoringSays 1 "nf-service-producer" .exposesSeveralInstances [] true,
  restoringSays 2 "nf-service-producer" .consumerDiscoversInstances [] true,
  restoringSays 3 "nf-service-producer" .producerDiscoversConsumers [.consumerInASet] true,
  restoringSays 4 "scp" .scpDiscoversInstances [] true,
  restoringSays 5 "scp" .scpDiscoversConsumers [.consumerInASet] true,
  restoringSays 6 "scp" .targetScpReselects [.indirectBetweenPlmns, .reselectionDelegated, .reselectionNeeded] true,
  restoringSays 7 "scp" .givesTargetScpAddress [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown] true,
  restoringSays 8 "nf-service-consumer" .selectsByBinding [.bindingAvailable] true,
  restoringSays 9 "nf-service-consumer" .consumerTakesAnother [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion] true,
  restoringSays 10 "nf-service-consumer" .consumerTakesAnother [.noBindingAvailable, .instanceUnavailable, .inASet] true,
  restoringSays 11 "scp" .scpTakesAnother [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion] true,
  restoringSays 12 "scp" .scpTakesAnother [.noBindingAvailable, .instanceUnavailable, .inASet] true,
  restoringSays 14 "nf-service-consumer" .takesAnotherInTheNf [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .otherMajorVersion, .notInASet] false,
  restoringSays 15 "nf-service-producer" .givesTheSameResult [.tookOverTheRequest] true,
  restoringSays 16 "nf-service-consumer" .namesTheTarget [.noBindingAvailable, .indirectCommunication, .reselectionDelegated] true,
  restoringSays 17 "nf-service-consumer" .describesTheTarget [.noBindingAvailable, .indirectCommunication, .reselectionDelegated] true,
  restoringSays 18 "scp" .scpReselectsProducer [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .targetNotReachable, .anotherTargetExists] true
]

def reselectionSubject1 : Subject where
  title := "23.527: reselection of instances"
  members := [⟨instancesMayBeSelected.watch⟩, ⟨scpCanSelectInstances.watch⟩, ⟨targetPlmnShouldReselect.watch⟩, ⟨targetScpIsNamed.watch⟩, ⟨bindingSelectionIsSupported.watch⟩, ⟨consumerMayTakeAnotherInstance.watch⟩, ⟨scpCanTakeAnotherInstance.watch⟩, ⟨sameNfNeedsTheSameVersion.watch⟩, ⟨newInstanceAnswersAlike.watch⟩, ⟨scpReceivesTheTarget.watch⟩, ⟨scpShouldReceiveTheService.watch⟩, ⟨scpReselectsAUnreachableProducer.watch⟩]
  scenario := reselectionCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def reselectionCourse2 : List Event := [
  restoringSays 1 "nf-service-consumer" .takesAnyExposedInstance [.noBindingAvailable, .instanceUnavailable, .noSharedStorage, .notInASet] true,
  restoringSays 2 "nf-service-consumer" .assumesResourcesRemain [.noSharedStorage, .notInASet] false,
  restoringSays 3 "nf-service-producer" .producerTakesAnotherConsumer [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured] true,
  restoringSays 4 "nf-service-producer" .producerTakesAnotherConsumer [.noBindingAvailable, .consumerUnavailable, .consumerSetOrBackup] true,
  restoringSays 5 "scp" .scpTakesAnotherConsumer [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured] true,
  restoringSays 6 "scp" .scpTakesAnotherConsumer [.noBindingAvailable, .consumerUnavailable, .consumerSetOrBackup] true,
  restoringSays 7 "nf-service-producer" .removesOldCallbackPrefix [.noBindingAvailable, .sendingToNewConsumer, .oldPrefixInUri] true,
  restoringSays 8 "nf-service-producer" .addsNewCallbackPrefix [.noBindingAvailable, .sendingToNewConsumer, .newInstanceHasPrefix] true,
  restoringSays 9 "nf-service-producer" .givesConsumerType [.noBindingAvailable, .indirectCommunication, .reselectionDelegated] true,
  restoringSays 10 "nf-service-producer" .givesPrefixInRequestInfo [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .oldPrefixInUri] true,
  restoringSays 11 "nf-service-producer" .givesMoreConsumerFactors [.noBindingAvailable, .indirectCommunication, .reselectionDelegated] true,
  restoringWrites 12 "nf-service-consumer" .movedRequest [.noBindingAvailable, .anotherInstanceTaken] [(.newInstanceAddress, [11])] [(.recipient, [11])] true,
  restoringWrites 13 "nf-service-producer" .notificationUri [.noBindingAvailable, .sendingToNewConsumer, .newInstanceHasPrefix] [(.newPrefix, [125])] [(.uriPrefix, [125])] true,
  restoringWrites 14 "nf-service-producer" .notificationUri [.noBindingAvailable, .sendingToNewConsumer, .newInstanceLacksPrefix] [] [] true,
  restoringWrites 15 "scp" .betweenScps [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown] [(.knownTargetScp, [129])] [(.targetScp, [129])] true,
  restoringWrites 16 "nf-service-producer" .movedRequest [.noBindingAvailable, .sendingToNewConsumer] [(.newInstanceAddress, [11])] [(.recipient, [11])] true
]

def reselectionSubject2 : Subject where
  title := "23.527: reselection of instances (2)"
  members := [⟨anyInstanceMayBeTaken.watch⟩, ⟨itsResourcesMayBeGone.watch⟩, ⟨producerMayTakeAnotherConsumer.watch⟩, ⟨scpCanTakeAnotherConsumer.watch⟩, ⟨callbackPrefixFollowsTheConsumer.watch⟩, ⟨scpShouldKnowTheConsumer.watch⟩, ⟨scpMayKnowMoreOfTheConsumer.watch⟩, ⟨requestsReachTheNewInstance.watch⟩, ⟨callbacksReachTheNewConsumer.watch⟩, ⟨notificationUriHasTheNewPrefix.watch⟩, ⟨knownScpIsNamed.watch⟩]
  scenario := reselectionCourse2
  together := Or.inr (by decide +kernel)

theorem requestsReachTheNewInstance_callbacksReachTheNewConsumer : Apart requestsReachTheNewInstance callbacksReachTheNewConsumer := ⟨fun x ha hb => Writing.apart (a := requestsReachTheNewInstance.table) (b := callbacksReachTheNewConsumer.table) (by decide +kernel) x ha.1 hb.1⟩

end FiveG.UserPlane
