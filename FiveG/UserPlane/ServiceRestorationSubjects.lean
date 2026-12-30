import FiveG.UserPlane.ServiceRestoration

/-! The rules of `ServiceRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def serviceRestorationCourse1 : List Event := [
  restoringSays 1 "nf" .detectsPeerByNrf [] true,
  restoringSays 2 "nf" .detectsPeerByStamp [] true,
  restoringSays 3 "nf" .supportsNrfDetection [] true,
  restoringSays 4 "nf" .supportsProducerDetection [] true,
  restoringSays 5 "nf" .supportsConsumerDetection [] true,
  restoringSays 6 "nf" .ordersContextsByPolicy [.restoringContexts] true,
  restoringSays 7 "nf" .limitsLoadOnPeer [.restoringContexts] true,
  restoringSays 8 "nf-service-producer" .givesStampOfBinding [] true,
  restoringSays 9 "nf" .cleansUpAfterFailure [.peerReportedSuspended, .cannotReachPeer] true,
  restoringSays 10 "nf" .cleansUpAfterFailure [.peerReportedSuspended, .canReachPeer] false,
  restoringSays 11 "nf" .cleansUpAfterFailure [.peerServiceReportedSuspended, .canReachPeer] false,
  restoringSays 12 "nf" .registersRecoveryTime [.restartLosesContexts] true,
  restoringSays 13 "nf" .registersEntityRecoveryTime [.contextsBoundToEntity] true,
  restoringSays 14 "nf" .updatesEntityRecoveryTime [.entityRestarted, .entityTimeRegistered] true,
  restoringSays 15 "nf" .takesResourcesAsLost [.newerRecoveryTimeKnown] true,
  restoringSays 16 "nf-service-producer" .givesServiceInstanceId [.producerDetectionUsed, .creationAccepted] true,
  restoringSays 17 "nf-service-producer" .bindsToServiceInstance [.producerDetectionUsed, .creationAccepted, .noBindingReceived] true,
  restoringSays 18 "nf-service-producer" .bindsToEntityAndStamp [.producerDetectionUsed, .creationAccepted, .stampReceivedWithBinding] true,
  restoringSays 19 "nf-service-producer" .putsStampInBinding [.producerDetectionUsed, .creationAccepted] true,
  restoringSays 20 "nf-service-producer" .givesLastStamp [.contextsWereLost] true,
  restoringSays 21 "nf-service-producer" .startsCleanUpByStamp [.newerRecoveryTimeKnown] true,
  restoringSays 22 "nf-service-consumer" .givesConsumerIdAndStamp [.consumerDetectionUsed, .creatingAResource] true,
  restoringSays 23 "nf-service-consumer" .givesConsumerIdAndStamp [.consumerDetectionUsed, .consumerRestarted] true,
  restoringSays 24 "nf-service-consumer" .putsStampInCallbackBinding [.consumerDetectionUsed, .consumerRestarted, .callbackBindingGiven] true,
  restoringSays 25 "nf-service-consumer" .changesConsumerId [.consumerDetectionUsed] false
]

def serviceRestorationSubject1 : Subject where
  title := "23.527: restart of a producer or a consumer"
  members := [⟨peerFailureMayBeDetected.watch⟩, ⟨restorationShouldSpareThePeer.watch⟩, ⟨restartTimeMayBeSignalled.watch⟩, ⟨suspendedPeerMayBeCleanedUp.watch⟩, ⟨reachablePeerIsNotCleanedUp.watch⟩, ⟨recoveryTimeMayBeRegistered.watch⟩, ⟨entityRecoveryTimeIsUpdated.watch⟩, ⟨resourcesMayBeTakenAsLost.watch⟩, ⟨producerIsBound.watch⟩, ⟨producerMayGiveItsStamp.watch⟩, ⟨consumerIdentifiesItself.watch⟩, ⟨consumerIdDoesNotChange.watch⟩]
  scenario := serviceRestorationCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def serviceRestorationCourse2 : List Event := [
  restoringSays 1 "nf-service-consumer" .putsStampInCallbackBinding [.creatingAResource, .callbackBindingGiven] true,
  restoringSays 2 "nf-service-consumer" .updatesConsumerOfResource [.otherConsumerTookOver] true,
  restoringSays 3 "nf-service-producer" .storesConsumerIdAndStamp [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived] true,
  restoringSays 4 "nf-service-producer" .bindsCallbackToEntity [.consumerDetectionUsed, .callbackBindingReceived] true,
  restoringSays 5 "nf-service-producer" .takesConsumerAsChanged [.consumerDetectionUsed, .newConsumerSeen] true,
  restoringSays 6 "nf-service-producer" .comparesStamps [.storedStampOlder] true,
  restoringSays 7 "nf-service-producer" .takesConsumerContextsAsLost [.storedStampOlder] true,
  restoringSays 8 "nf-service-producer" .usesOtherServiceBinding [.otherServiceBindingReceived] true,
  restoringSays 9 "nf" .cleansUpAfterFailure [.peerServiceReportedSuspended, .cannotReachPeer] true,
  restoringSays 10 "nf" .startsRestorationForLoss [.takenAsLost] true,
  restoringWrites 11 "nf" .suspensionUpdate [.ownServiceFailed] [(.failedOne, [89])] [(.suspendedOne, [89])] true,
  restoringWrites 12 "nf" .recoveryUpdate [.restartLostContexts] [(.restartTime, [93])] [(.recoveryTime, [93])] true,
  restoringWrites 13 "nf" .recoveryUpdate [.entityRestarted, .entityTimeRegistered] [(.entityRestartTime, [97])] [(.entityRecoveryTime, [97])] true,
  restoringWrites 14 "nrf" .statusNotice [.subscribedPeerSuspended] [(.failedOne, [89])] [(.suspendedOne, [89])] true,
  restoringWrites 15 "nrf" .recoveryNotice [.subscribedTimeUpdated] [(.updatedTime, [93])] [(.recoveryTime, [93])] true,
  restoringWrites 16 "nf-service-producer" .creationAnswer [.producerDetectionUsed, .creationAccepted] [(.ownInstanceId, [103])] [(.serviceInstanceId, [103])] true,
  restoringWrites 17 "nf-service-consumer" .producerBinding [.producerDetectionUsed, .creationAccepted, .noBindingReceived] [(.instanceReceived, [107])] [(.boundTo, [107])] true,
  restoringWrites 18 "nf-service-consumer" .producerBinding [.producerDetectionUsed, .creationAccepted, .stampReceivedWithBinding] [(.bindingEntity, [107]), (.timeReceived, [93])] [(.boundTo, [107]), (.recoveryTime, [93])] true,
  restoringWrites 19 "nf-service-consumer" .creationRequest [.consumerDetectionUsed, .creatingAResource] [(.ownConsumerId, [115]), (.restartTime, [93]), (.otherConsumerIds, [5119])] [(.consumerId, [115]), (.recoveryTime, [93])] true,
  restoringWrites 20 "nf-service-consumer" .restartedRequest [.consumerDetectionUsed, .consumerRestarted] [(.ownConsumerId, [115]), (.restartTime, [93]), (.otherConsumerIds, [5119])] [(.consumerId, [115]), (.recoveryTime, [93])] true,
  restoringWrites 21 "nf-service-producer" .consumerBinding [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived] [(.consumerIdGiven, [115]), (.timeReceived, [93])] [(.consumerId, [115]), (.recoveryTime, [93])] true,
  restoringWrites 22 "nf-service-producer" .consumerBinding [.consumerDetectionUsed, .newConsumerSeen, .consumerIdReceived] [(.consumerIdGiven, [115]), (.timeReceived, [93])] [(.consumerId, [115]), (.recoveryTime, [93])] true
]

def serviceRestorationSubject2 : Subject where
  title := "23.527: restart of a producer or a consumer (2)"
  members := [⟨callbackStampMayBeGiven.watch⟩, ⟨consumerIsRemembered.watch⟩, ⟨consumerRestartMayBeSeen.watch⟩, ⟨suspendedServiceIsCleanedUp.watch⟩, ⟨lossLeadsToRestoration.watch⟩, ⟨failedServiceIsSetSuspended.watch⟩, ⟨recoveryTimeIsUpdated.watch⟩, ⟨subscribersLearnOfTheFailure.watch⟩, ⟨producerNamesItsInstance.watch⟩, ⟨consumerRecordsTheProducer.watch⟩, ⟨consumerGivesItsOwnId.watch⟩, ⟨producerRecordsTheConsumer.watch⟩]
  scenario := serviceRestorationCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
