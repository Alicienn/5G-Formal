import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 6.1 to 6.4: how network functions detect the restart of a producer or a consumer. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def peerFailureMayBeDetected.table : List (Line RestoringDeed RestoringCase) := [(.detectsPeerByNrf, [], []), (.detectsPeerByStamp, [], []), (.supportsNrfDetection, [], []), (.supportsProducerDetection, [], []), (.supportsConsumerDetection, [], []), (.ordersContextsByPolicy, [.restoringContexts], [])]
/-- An NF may support the detection of the failure or restart of a peer with the NRF, and in the signalling between NFs, for a producer and for a consumer; it may restore the contexts by the priorities of the operator. -/
abbrev peerFailureMayBeDetected : Rule (Conduct RestoringDeed RestoringCase [.detectsPeerByNrf, .detectsPeerByStamp, .supportsNrfDetection, .supportsProducerDetection, .supportsConsumerDetection, .ordersContextsByPolicy]) where
  sources := [⟨"23.527", "6.1"⟩, ⟨"23.527", "6.2.1"⟩, ⟨"23.527", "6.3.1"⟩, ⟨"23.527", "6.4.1"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.called peerFailureMayBeDetected.table = true
  demands x := x.done = true
  respected := ⟨.detectsPeerByNrf, [], true⟩
  broken := ⟨.detectsPeerByNrf, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peerFailureMayBeDetected.watch : Watch peerFailureMayBeDetected where read := restoringConducts [.detectsPeerByNrf, .detectsPeerByStamp, .supportsNrfDetection, .supportsProducerDetection, .supportsConsumerDetection, .ordersContextsByPolicy]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restorationShouldSpareThePeer.table : List (Line RestoringDeed RestoringCase) := [(.limitsLoadOnPeer, [.restoringContexts], [])]
/-- An NF controls the load that it puts on a peer when it restores contexts. -/
abbrev restorationShouldSpareThePeer : Rule (Conduct RestoringDeed RestoringCase [.limitsLoadOnPeer]) where
  sources := [⟨"23.527", "6.1"⟩]
  strength := .should
  actors := ["NF"]
  applies x := x.called restorationShouldSpareThePeer.table = true
  demands x := x.done = true
  respected := ⟨.limitsLoadOnPeer, [.restoringContexts], true⟩
  broken := ⟨.limitsLoadOnPeer, [.restoringContexts], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationShouldSpareThePeer.watch : Watch restorationShouldSpareThePeer where read := restoringConducts [.limitsLoadOnPeer]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def restartTimeMayBeSignalled.table : List (Line RestoringDeed RestoringCase) := [(.givesStampOfBinding, [], [])]
/-- A producer, or a consumer for its callback contexts, may give a recovery timestamp for the binding entity of the highest resiliency level that it supports, from the highest: NF set, NF instance, NF service set, NF service instance. -/
abbrev restartTimeMayBeSignalled : Rule (Conduct RestoringDeed RestoringCase [.givesStampOfBinding]) where
  sources := [⟨"23.527", "6.1"⟩, ⟨"23.527", "6.4.1"⟩]
  strength := .may
  actors := ["NF service producer", "NF service consumer"]
  applies x := x.called restartTimeMayBeSignalled.table = true
  demands x := x.done = true
  respected := ⟨.givesStampOfBinding, [], true⟩
  broken := ⟨.givesStampOfBinding, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartTimeMayBeSignalled.watch : Watch restartTimeMayBeSignalled where read := restoringConducts [.givesStampOfBinding]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def suspendedPeerMayBeCleanedUp.table : List (Line RestoringDeed RestoringCase) := [(.cleansUpAfterFailure, [.peerReportedSuspended, .cannotReachPeer], [])]
/-- An NF that the NRF told that a peer is suspended may start its restoration or clean-up if it cannot communicate with it. -/
abbrev suspendedPeerMayBeCleanedUp : Rule (Conduct RestoringDeed RestoringCase [.cleansUpAfterFailure]) where
  sources := [⟨"23.527", "6.2.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.called suspendedPeerMayBeCleanedUp.table = true
  demands x := x.done = true
  respected := ⟨.cleansUpAfterFailure, [.peerReportedSuspended, .cannotReachPeer], true⟩
  broken := ⟨.cleansUpAfterFailure, [.peerReportedSuspended, .cannotReachPeer], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedPeerMayBeCleanedUp.watch : Watch suspendedPeerMayBeCleanedUp where read := restoringConducts [.cleansUpAfterFailure]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def reachablePeerIsNotCleanedUp.table : List (Line RestoringDeed RestoringCase) := [(.cleansUpAfterFailure, [.peerReportedSuspended, .canReachPeer], [.cannotReachPeer]), (.cleansUpAfterFailure, [.peerServiceReportedSuspended, .canReachPeer], [.cannotReachPeer])]
/-- It does not for this reason while it can still communicate with the peer, or with the service that is suspended. -/
abbrev reachablePeerIsNotCleanedUp : Rule (Conduct RestoringDeed RestoringCase [.cleansUpAfterFailure]) where
  sources := [⟨"23.527", "6.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.called reachablePeerIsNotCleanedUp.table = true
  demands x := x.done = false
  respected := ⟨.cleansUpAfterFailure, [.peerReportedSuspended, .canReachPeer], false⟩
  broken := ⟨.cleansUpAfterFailure, [.peerReportedSuspended, .canReachPeer], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachablePeerIsNotCleanedUp.watch : Watch reachablePeerIsNotCleanedUp where read := restoringConducts [.cleansUpAfterFailure]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def recoveryTimeMayBeRegistered.table : List (Line RestoringDeed RestoringCase) := [(.registersRecoveryTime, [.restartLosesContexts], []), (.registersEntityRecoveryTime, [.contextsBoundToEntity], [])]
/-- An NF may register the recoveryTime of itself or of a service when a restart loses contexts, and that of the NF service set, NF instance or NF set to which its contexts are bound. -/
abbrev recoveryTimeMayBeRegistered : Rule (Conduct RestoringDeed RestoringCase [.registersRecoveryTime, .registersEntityRecoveryTime]) where
  sources := [⟨"23.527", "6.2.3"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.called recoveryTimeMayBeRegistered.table = true
  demands x := x.done = true
  respected := ⟨.registersRecoveryTime, [.restartLosesContexts], true⟩
  broken := ⟨.registersRecoveryTime, [.restartLosesContexts], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoveryTimeMayBeRegistered.watch : Watch recoveryTimeMayBeRegistered where read := restoringConducts [.registersRecoveryTime, .registersEntityRecoveryTime]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def entityRecoveryTimeIsUpdated.table : List (Line RestoringDeed RestoringCase) := [(.updatesEntityRecoveryTime, [.entityRestarted, .entityTimeRegistered], [])]
/-- When the whole NF set, NF instance or NF service set restarted, the recoveryTime registered for it is updated in the profile of the NF. -/
abbrev entityRecoveryTimeIsUpdated : Rule (Conduct RestoringDeed RestoringCase [.updatesEntityRecoveryTime]) where
  sources := [⟨"23.527", "6.2.3"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.called entityRecoveryTimeIsUpdated.table = true
  demands x := x.done = true
  respected := ⟨.updatesEntityRecoveryTime, [.entityRestarted, .entityTimeRegistered], true⟩
  broken := ⟨.updatesEntityRecoveryTime, [.entityRestarted, .entityTimeRegistered], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityRecoveryTimeIsUpdated.watch : Watch entityRecoveryTimeIsUpdated where read := restoringConducts [.updatesEntityRecoveryTime]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def resourcesMayBeTakenAsLost.table : List (Line RestoringDeed RestoringCase) := [(.takesResourcesAsLost, [.newerRecoveryTimeKnown], [])]
/-- After a later recovery time than before, an NF may consider as lost the resources created before it in the NF, the service instance, the set or the instance to which this time belongs. -/
abbrev resourcesMayBeTakenAsLost : Rule (Conduct RestoringDeed RestoringCase [.takesResourcesAsLost]) where
  sources := [⟨"23.527", "6.2.3"⟩, ⟨"23.527", "6.3.2"⟩]
  strength := .may
  actors := ["NF", "NF service consumer"]
  applies x := x.called resourcesMayBeTakenAsLost.table = true
  demands x := x.done = true
  respected := ⟨.takesResourcesAsLost, [.newerRecoveryTimeKnown], true⟩
  broken := ⟨.takesResourcesAsLost, [.newerRecoveryTimeKnown], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourcesMayBeTakenAsLost.watch : Watch resourcesMayBeTakenAsLost where read := restoringConducts [.takesResourcesAsLost]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def producerIsBound.table : List (Line RestoringDeed RestoringCase) := [(.givesServiceInstanceId, [.producerDetectionUsed, .creationAccepted], []), (.bindsToServiceInstance, [.producerDetectionUsed, .creationAccepted, .noBindingReceived], [.stampReceivedWithBinding]), (.bindsToEntityAndStamp, [.producerDetectionUsed, .creationAccepted, .stampReceivedWithBinding], [])]
/-- A producer that implements the detection gives the ID of its service instance when it accepts to create a resource. The consumer associates the resource with this instance if there is no Binding Indication, and otherwise with the binding entity and the recovery timestamp received. -/
abbrev producerIsBound : Rule (Conduct RestoringDeed RestoringCase [.givesServiceInstanceId, .bindsToServiceInstance, .bindsToEntityAndStamp]) where
  sources := [⟨"23.527", "6.3.2"⟩]
  strength := .must
  actors := ["NF service producer", "NF service consumer"]
  applies x := x.called producerIsBound.table = true
  demands x := x.done = true
  respected := ⟨.givesServiceInstanceId, [.producerDetectionUsed, .creationAccepted], true⟩
  broken := ⟨.givesServiceInstanceId, [.producerDetectionUsed, .creationAccepted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerIsBound.watch : Watch producerIsBound where read := restoringConducts [.givesServiceInstanceId, .bindsToServiceInstance, .bindsToEntityAndStamp]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def producerMayGiveItsStamp.table : List (Line RestoringDeed RestoringCase) := [(.putsStampInBinding, [.producerDetectionUsed, .creationAccepted], []), (.givesLastStamp, [.contextsWereLost], []), (.startsCleanUpByStamp, [.newerRecoveryTimeKnown], [])]
/-- A producer that supports the detection may put the recovery timestamp in its Binding Indication, and may give the last one in its responses if its restart lost contexts. The consumer may then start its restoration or clean-up. -/
abbrev producerMayGiveItsStamp : Rule (Conduct RestoringDeed RestoringCase [.putsStampInBinding, .givesLastStamp, .startsCleanUpByStamp]) where
  sources := [⟨"23.527", "6.3.2"⟩]
  strength := .may
  actors := ["NF service producer", "NF service consumer"]
  applies x := x.called producerMayGiveItsStamp.table = true
  demands x := x.done = true
  respected := ⟨.putsStampInBinding, [.producerDetectionUsed, .creationAccepted], true⟩
  broken := ⟨.putsStampInBinding, [.producerDetectionUsed, .creationAccepted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayGiveItsStamp.watch : Watch producerMayGiveItsStamp where read := restoringConducts [.putsStampInBinding, .givesLastStamp, .startsCleanUpByStamp]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerIdentifiesItself.table : List (Line RestoringDeed RestoringCase) := [(.givesConsumerIdAndStamp, [.consumerDetectionUsed, .creatingAResource], []), (.givesConsumerIdAndStamp, [.consumerDetectionUsed, .consumerRestarted], []), (.putsStampInCallbackBinding, [.consumerDetectionUsed, .consumerRestarted, .callbackBindingGiven], [])]
/-- A consumer that implements the detection gives a Consumer Id and its last recovery timestamp when it asks to create a resource, and in its requests after a restart. After a restart, its Binding Indication for callbacks has the new timestamp. -/
abbrev consumerIdentifiesItself : Rule (Conduct RestoringDeed RestoringCase [.givesConsumerIdAndStamp, .putsStampInCallbackBinding]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.called consumerIdentifiesItself.table = true
  demands x := x.done = true
  respected := ⟨.givesConsumerIdAndStamp, [.consumerDetectionUsed, .creatingAResource], true⟩
  broken := ⟨.givesConsumerIdAndStamp, [.consumerDetectionUsed, .creatingAResource], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIdentifiesItself.watch : Watch consumerIdentifiesItself where read := restoringConducts [.givesConsumerIdAndStamp, .putsStampInCallbackBinding]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerIdDoesNotChange.table : List (Line RestoringDeed RestoringCase) := [(.changesConsumerId, [.consumerDetectionUsed], [])]
/-- The Consumer Id is the same in all the requests of the consumer for the service, also after a restart. -/
abbrev consumerIdDoesNotChange : Rule (Conduct RestoringDeed RestoringCase [.changesConsumerId]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.called consumerIdDoesNotChange.table = true
  demands x := x.done = false
  respected := ⟨.changesConsumerId, [.consumerDetectionUsed], false⟩
  broken := ⟨.changesConsumerId, [.consumerDetectionUsed], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIdDoesNotChange.watch : Watch consumerIdDoesNotChange where read := restoringConducts [.changesConsumerId]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def callbackStampMayBeGiven.table : List (Line RestoringDeed RestoringCase) := [(.putsStampInCallbackBinding, [.creatingAResource, .callbackBindingGiven], [.consumerRestarted]), (.updatesConsumerOfResource, [.otherConsumerTookOver], [])]
/-- When it creates a resource with a Binding Indication for callbacks, the consumer may put the recovery timestamp in it. The Consumer Id or this Binding Indication may be updated when another consumer took over the resource. -/
abbrev callbackStampMayBeGiven : Rule (Conduct RestoringDeed RestoringCase [.putsStampInCallbackBinding, .updatesConsumerOfResource]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.called callbackStampMayBeGiven.table = true
  demands x := x.done = true
  respected := ⟨.putsStampInCallbackBinding, [.creatingAResource, .callbackBindingGiven], true⟩
  broken := ⟨.putsStampInCallbackBinding, [.creatingAResource, .callbackBindingGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackStampMayBeGiven.watch : Watch callbackStampMayBeGiven where read := restoringConducts [.putsStampInCallbackBinding, .updatesConsumerOfResource]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerIsRemembered.table : List (Line RestoringDeed RestoringCase) := [(.storesConsumerIdAndStamp, [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived], []), (.bindsCallbackToEntity, [.consumerDetectionUsed, .callbackBindingReceived], []), (.takesConsumerAsChanged, [.consumerDetectionUsed, .newConsumerSeen], [])]
/-- A producer that supports the detection stores the Consumer Id and the timestamp with the resource that it created, and associates the callback resource with the highest binding entity of the Binding Indication for callbacks. When it sees a new consumer for the resource, it associates the resource with it. -/
abbrev consumerIsRemembered : Rule (Conduct RestoringDeed RestoringCase [.storesConsumerIdAndStamp, .bindsCallbackToEntity, .takesConsumerAsChanged]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.called consumerIsRemembered.table = true
  demands x := x.done = true
  respected := ⟨.storesConsumerIdAndStamp, [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived], true⟩
  broken := ⟨.storesConsumerIdAndStamp, [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIsRemembered.watch : Watch consumerIsRemembered where read := restoringConducts [.storesConsumerIdAndStamp, .bindsCallbackToEntity, .takesConsumerAsChanged]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerRestartMayBeSeen.table : List (Line RestoringDeed RestoringCase) := [(.comparesStamps, [.storedStampOlder], []), (.takesConsumerContextsAsLost, [.storedStampOlder], []), (.usesOtherServiceBinding, [.otherServiceBindingReceived], [])]
/-- The producer may compare the timestamps to detect the restart of the consumer, may then consider its contexts lost, and may use the binding information for other services to find out which resources were lost in the consumer. -/
abbrev consumerRestartMayBeSeen : Rule (Conduct RestoringDeed RestoringCase [.comparesStamps, .takesConsumerContextsAsLost, .usesOtherServiceBinding]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.called consumerRestartMayBeSeen.table = true
  demands x := x.done = true
  respected := ⟨.comparesStamps, [.storedStampOlder], true⟩
  broken := ⟨.comparesStamps, [.storedStampOlder], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerRestartMayBeSeen.watch : Watch consumerRestartMayBeSeen where read := restoringConducts [.comparesStamps, .takesConsumerContextsAsLost, .usesOtherServiceBinding]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def suspendedServiceIsCleanedUp.table : List (Line RestoringDeed RestoringCase) := [(.cleansUpAfterFailure, [.peerServiceReportedSuspended, .cannotReachPeer], [])]
/-- An NF that cannot communicate with a service of a peer that is suspended starts its restoration or clean-up. -/
abbrev suspendedServiceIsCleanedUp : Rule (Conduct RestoringDeed RestoringCase [.cleansUpAfterFailure]) where
  sources := [⟨"23.527", "6.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.called suspendedServiceIsCleanedUp.table = true
  demands x := x.done = true
  respected := ⟨.cleansUpAfterFailure, [.peerServiceReportedSuspended, .cannotReachPeer], true⟩
  broken := ⟨.cleansUpAfterFailure, [.peerServiceReportedSuspended, .cannotReachPeer], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedServiceIsCleanedUp.watch : Watch suspendedServiceIsCleanedUp where read := restoringConducts [.cleansUpAfterFailure]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def lossLeadsToRestoration.table : List (Line RestoringDeed RestoringCase) := [(.startsRestorationForLoss, [.takenAsLost], [])]
/-- An NF that considers its contexts in a peer that restarted as lost then starts its restoration or clean-up. -/
abbrev lossLeadsToRestoration : Rule (Conduct RestoringDeed RestoringCase [.startsRestorationForLoss]) where
  sources := [⟨"23.527", "6.2.3"⟩, ⟨"23.527", "6.4.2"⟩]
  strength := .must
  actors := ["NF", "NF service producer"]
  applies x := x.called lossLeadsToRestoration.table = true
  demands x := x.done = true
  respected := ⟨.startsRestorationForLoss, [.takenAsLost], true⟩
  broken := ⟨.startsRestorationForLoss, [.takenAsLost], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossLeadsToRestoration.watch : Watch lossLeadsToRestoration where read := restoringConducts [.startsRestorationForLoss]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def failedServiceIsSetSuspended.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.suspensionUpdate, [.ownServiceFailed], [], [.copies .suspendedOne .failedOne])]
/-- When a service of an NF fails and the NF still works, the NF, or the OA&M for it, sets the status of this service to SUSPENDED in the NRF. -/
abbrev failedServiceIsSetSuspended : Rule (Writing RestoringMessage RestoringItem RestoringCase [.suspensionUpdate]) where
  sources := [⟨"23.527", "6.2.2"⟩]
  strength := .must
  actors := ["NF", "OA&M"]
  applies x := x.called failedServiceIsSetSuspended.table = true
  demands x := x.sent = true ∧ x.fits failedServiceIsSetSuspended.table = true
  respected := ⟨.suspensionUpdate, [.ownServiceFailed], [(.failedOne, [89])], [(.suspendedOne, [89])], true⟩
  broken := ⟨.suspensionUpdate, [.ownServiceFailed], [(.failedOne, [89])], [(.suspendedOne, [90])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedServiceIsSetSuspended.watch : Watch failedServiceIsSetSuspended where read := restoringWritings [.suspensionUpdate]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def recoveryTimeIsUpdated.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.recoveryUpdate, [.restartLostContexts], [], [.copies .recoveryTime .restartTime]), (.recoveryUpdate, [.entityRestarted, .entityTimeRegistered], [], [.copies .entityRecoveryTime .entityRestartTime])]
/-- When a restart lost contexts, the NF, or the OA&M for it, updates the recoveryTime of the NF or of the service in the NRF. When the whole set or instance restarted, it is the time registered for this one. -/
abbrev recoveryTimeIsUpdated : Rule (Writing RestoringMessage RestoringItem RestoringCase [.recoveryUpdate]) where
  sources := [⟨"23.527", "6.2.3"⟩]
  strength := .must
  actors := ["NF", "OA&M"]
  applies x := x.called recoveryTimeIsUpdated.table = true
  demands x := x.sent = true ∧ x.fits recoveryTimeIsUpdated.table = true
  respected := ⟨.recoveryUpdate, [.restartLostContexts], [(.restartTime, [93])], [(.recoveryTime, [93])], true⟩
  broken := ⟨.recoveryUpdate, [.restartLostContexts], [(.restartTime, [93])], [(.recoveryTime, [94])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoveryTimeIsUpdated.watch : Watch recoveryTimeIsUpdated where read := restoringWritings [.recoveryUpdate]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def subscribersLearnOfTheFailure.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.statusNotice, [.subscribedPeerSuspended], [], [.copies .suspendedOne .failedOne]), (.recoveryNotice, [.subscribedTimeUpdated], [], [.copies .recoveryTime .updatedTime])]
/-- The NRF tells the subscribers to the profile which NF or service is suspended, and the recoveryTime that was updated. -/
abbrev subscribersLearnOfTheFailure : Rule (Writing RestoringMessage RestoringItem RestoringCase [.statusNotice, .recoveryNotice]) where
  sources := [⟨"23.527", "6.2.2"⟩, ⟨"23.527", "6.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.called subscribersLearnOfTheFailure.table = true
  demands x := x.sent = true ∧ x.fits subscribersLearnOfTheFailure.table = true
  respected := ⟨.statusNotice, [.subscribedPeerSuspended], [(.failedOne, [89])], [(.suspendedOne, [89])], true⟩
  broken := ⟨.statusNotice, [.subscribedPeerSuspended], [(.failedOne, [89])], [(.suspendedOne, [90])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscribersLearnOfTheFailure.watch : Watch subscribersLearnOfTheFailure where read := restoringWritings [.statusNotice, .recoveryNotice]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def producerNamesItsInstance.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.creationAnswer, [.producerDetectionUsed, .creationAccepted], [], [.copies .serviceInstanceId .ownInstanceId])]
/-- The response to the creation of a resource has the ID of the service instance of the producer. -/
abbrev producerNamesItsInstance : Rule (Writing RestoringMessage RestoringItem RestoringCase [.creationAnswer]) where
  sources := [⟨"23.527", "6.3.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.called producerNamesItsInstance.table = true
  demands x := x.sent = true ∧ x.fits producerNamesItsInstance.table = true
  respected := ⟨.creationAnswer, [.producerDetectionUsed, .creationAccepted], [(.ownInstanceId, [103])], [(.serviceInstanceId, [103])], true⟩
  broken := ⟨.creationAnswer, [.producerDetectionUsed, .creationAccepted], [(.ownInstanceId, [103])], [(.serviceInstanceId, [104])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerNamesItsInstance.watch : Watch producerNamesItsInstance where read := restoringWritings [.creationAnswer]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def consumerRecordsTheProducer.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.producerBinding, [.producerDetectionUsed, .creationAccepted, .noBindingReceived], [.stampReceivedWithBinding], [.copies .boundTo .instanceReceived]), (.producerBinding, [.producerDetectionUsed, .creationAccepted, .stampReceivedWithBinding], [.noBindingReceived], [.copies .boundTo .bindingEntity, .copies .recoveryTime .timeReceived])]
/-- The consumer associates the resource with the service instance received if there is no Binding Indication, and with the binding entity and the recovery timestamp received otherwise. -/
abbrev consumerRecordsTheProducer : Rule (Writing RestoringMessage RestoringItem RestoringCase [.producerBinding]) where
  sources := [⟨"23.527", "6.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.called consumerRecordsTheProducer.table = true
  demands x := x.sent = true ∧ x.fits consumerRecordsTheProducer.table = true
  respected := ⟨.producerBinding, [.producerDetectionUsed, .creationAccepted, .noBindingReceived], [(.instanceReceived, [107])], [(.boundTo, [107])], true⟩
  broken := ⟨.producerBinding, [.producerDetectionUsed, .creationAccepted, .noBindingReceived], [(.instanceReceived, [107])], [(.boundTo, [108])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerRecordsTheProducer.watch : Watch consumerRecordsTheProducer where read := restoringWritings [.producerBinding]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def consumerGivesItsOwnId.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.creationRequest, [.consumerDetectionUsed, .creatingAResource], [], [.copies .consumerId .ownConsumerId, .avoids .consumerId .otherConsumerIds, .copies .recoveryTime .restartTime]), (.restartedRequest, [.consumerDetectionUsed, .consumerRestarted], [], [.copies .consumerId .ownConsumerId, .avoids .consumerId .otherConsumerIds, .copies .recoveryTime .restartTime])]
/-- The requests of the consumer have the Consumer Id that it uses for the service, before and after a restart, which no other consumer has, and the time of its last restart. -/
abbrev consumerGivesItsOwnId : Rule (Writing RestoringMessage RestoringItem RestoringCase [.creationRequest, .restartedRequest]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.called consumerGivesItsOwnId.table = true ∧ x.sent = true
  demands x := x.fits consumerGivesItsOwnId.table = true
  respected := ⟨.creationRequest, [.consumerDetectionUsed, .creatingAResource], [(.ownConsumerId, [115]), (.restartTime, [93]), (.otherConsumerIds, [5119])], [(.consumerId, [115]), (.recoveryTime, [93])], true⟩
  broken := ⟨.creationRequest, [.consumerDetectionUsed, .creatingAResource], [(.ownConsumerId, [115]), (.restartTime, [93]), (.otherConsumerIds, [5119])], [(.consumerId, [116]), (.recoveryTime, [93])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerGivesItsOwnId.watch : Watch consumerGivesItsOwnId where read := restoringWritings [.creationRequest, .restartedRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def producerRecordsTheConsumer.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.consumerBinding, [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived], [], [.copies .consumerId .consumerIdGiven, .copies .recoveryTime .timeReceived]), (.consumerBinding, [.consumerDetectionUsed, .newConsumerSeen, .consumerIdReceived], [], [.copies .consumerId .consumerIdGiven, .copies .recoveryTime .timeReceived])]
/-- The producer stores the very Consumer Id and recovery timestamp received, also when another consumer took the resource over. -/
abbrev producerRecordsTheConsumer : Rule (Writing RestoringMessage RestoringItem RestoringCase [.consumerBinding]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.called producerRecordsTheConsumer.table = true
  demands x := x.sent = true ∧ x.fits producerRecordsTheConsumer.table = true
  respected := ⟨.consumerBinding, [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived], [(.consumerIdGiven, [115]), (.timeReceived, [93])], [(.consumerId, [115]), (.recoveryTime, [93])], true⟩
  broken := ⟨.consumerBinding, [.consumerDetectionUsed, .creationAccepted, .consumerIdReceived], [(.consumerIdGiven, [115]), (.timeReceived, [93])], [(.consumerId, [116]), (.recoveryTime, [93])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerRecordsTheConsumer.watch : Watch producerRecordsTheConsumer where read := restoringWritings [.consumerBinding]

end FiveG.UserPlane
