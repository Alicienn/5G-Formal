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
def reachablePeerIsNotCleanedUp.table : List (Line RestoringDeed RestoringCase) := [(.cleansUpAfterFailure, [.peerReportedSuspended, .canReachPeer], [.cannotReachPeer])]
/-- It does not for this reason while it can still communicate with the peer. -/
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
def consumerIdentifiesItself.table : List (Line RestoringDeed RestoringCase) := [(.givesConsumerIdAndStamp, [.consumerDetectionUsed, .creatingAResource], []), (.givesConsumerIdAndStamp, [.consumerDetectionUsed, .consumerRestarted], []), (.hasUniqueConsumerId, [.consumerDetectionUsed], []), (.putsStampInCallbackBinding, [.consumerDetectionUsed, .consumerRestarted, .callbackBindingGiven], [])]
/-- A consumer that implements the detection gives a globally unique Consumer Id and its last recovery timestamp when it asks to create a resource, and in its requests after a restart. After a restart, its Binding Indication for callbacks has the new timestamp. -/
abbrev consumerIdentifiesItself : Rule (Conduct RestoringDeed RestoringCase [.givesConsumerIdAndStamp, .hasUniqueConsumerId, .putsStampInCallbackBinding]) where
  sources := [⟨"23.527", "6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.called consumerIdentifiesItself.table = true
  demands x := x.done = true
  respected := ⟨.givesConsumerIdAndStamp, [.consumerDetectionUsed, .creatingAResource], true⟩
  broken := ⟨.givesConsumerIdAndStamp, [.consumerDetectionUsed, .creatingAResource], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIdentifiesItself.watch : Watch consumerIdentifiesItself where read := restoringConducts [.givesConsumerIdAndStamp, .hasUniqueConsumerId, .putsStampInCallbackBinding]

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

end FiveG.UserPlane
