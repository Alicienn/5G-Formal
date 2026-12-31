import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 6.5 and 6.6: the reselection of a producer or a consumer instance. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def instancesMayBeSelected.table : List (Line RestoringDeed RestoringCase) := [(.exposesSeveralInstances, [], []), (.consumerDiscoversInstances, [], []), (.producerDiscoversConsumers, [.consumerInASet], [])]
/-- An NF instance may expose several instances of a service; the consumer may discover them with the NRF and select one. The producer may do so with the instances of the consumer set for notifications and callbacks. -/
abbrev instancesMayBeSelected : Rule (Conduct RestoringDeed RestoringCase [.exposesSeveralInstances, .consumerDiscoversInstances, .producerDiscoversConsumers]) where
  sources := [⟨"23.527", "6.5.1"⟩, ⟨"23.527", "6.6.1"⟩]
  strength := .may
  actors := ["NF service producer", "NF service consumer"]
  applies x := x.called instancesMayBeSelected.table = true
  demands x := x.done = true
  respected := ⟨.exposesSeveralInstances, [], true⟩
  broken := ⟨.exposesSeveralInstances, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instancesMayBeSelected.watch : Watch instancesMayBeSelected where read := restoringConducts [.exposesSeveralInstances, .consumerDiscoversInstances, .producerDiscoversConsumers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpCanSelectInstances.table : List (Line RestoringDeed RestoringCase) := [(.scpDiscoversInstances, [], []), (.scpDiscoversConsumers, [.consumerInASet], [])]
/-- The SCP is able to discover with the NRF and to select the instances of a service, and those of a consumer set for notifications and callbacks. -/
abbrev scpCanSelectInstances : Rule (Conduct RestoringDeed RestoringCase [.scpDiscoversInstances, .scpDiscoversConsumers]) where
  sources := [⟨"23.527", "6.5.1"⟩, ⟨"23.527", "6.6.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.called scpCanSelectInstances.table = true
  demands x := x.done = true
  respected := ⟨.scpDiscoversInstances, [], true⟩
  broken := ⟨.scpDiscoversInstances, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpCanSelectInstances.watch : Watch scpCanSelectInstances where read := restoringConducts [.scpDiscoversInstances, .scpDiscoversConsumers]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def targetPlmnShouldReselect.table : List (Line RestoringDeed RestoringCase) := [(.targetScpReselects, [.indirectBetweenPlmns, .reselectionDelegated, .reselectionNeeded], [])]
/-- When the reselection is left to the SCP in indirect communication between PLMNs, an SCP of the target PLMN does it when it is necessary. -/
abbrev targetPlmnShouldReselect : Rule (Conduct RestoringDeed RestoringCase [.targetScpReselects]) where
  sources := [⟨"23.527", "6.5.1"⟩, ⟨"23.527", "6.6.1"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.called targetPlmnShouldReselect.table = true
  demands x := x.done = true
  respected := ⟨.targetScpReselects, [.indirectBetweenPlmns, .reselectionDelegated, .reselectionNeeded], true⟩
  broken := ⟨.targetScpReselects, [.indirectBetweenPlmns, .reselectionDelegated, .reselectionNeeded], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetPlmnShouldReselect.watch : Watch targetPlmnShouldReselect where read := restoringConducts [.targetScpReselects]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def targetScpIsNamed.table : List (Line RestoringDeed RestoringCase) := [(.givesTargetScpAddress, [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown], [])]
/-- The SCP of the source PLMN gives the address of the SCP of the target PLMN, if it is known there, in the service or notification request that it forwards. -/
abbrev targetScpIsNamed : Rule (Conduct RestoringDeed RestoringCase [.givesTargetScpAddress]) where
  sources := [⟨"23.527", "6.5.1"⟩, ⟨"23.527", "6.6.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.called targetScpIsNamed.table = true
  demands x := x.done = true
  respected := ⟨.givesTargetScpAddress, [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown], true⟩
  broken := ⟨.givesTargetScpAddress, [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetScpIsNamed.watch : Watch targetScpIsNamed where read := restoringConducts [.givesTargetScpAddress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def bindingSelectionIsSupported.table : List (Line RestoringDeed RestoringCase) := [(.selectsByBinding, [.bindingAvailable], [])]
/-- When a Binding Indication or Routing Binding Indication is available, the instance of the producer, or of the consumer, is selected and reselected as 29.500 6.12 says. -/
abbrev bindingSelectionIsSupported : Rule (Conduct RestoringDeed RestoringCase [.selectsByBinding]) where
  sources := [⟨"23.527", "6.5.2"⟩, ⟨"23.527", "6.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.called bindingSelectionIsSupported.table = true
  demands x := x.done = true
  respected := ⟨.selectsByBinding, [.bindingAvailable], true⟩
  broken := ⟨.selectsByBinding, [.bindingAvailable], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingSelectionIsSupported.watch : Watch bindingSelectionIsSupported where read := restoringConducts [.selectsByBinding]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def consumerMayTakeAnotherInstance.table : List (Line RestoringDeed RestoringCase) := [(.consumerTakesAnother, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion], []), (.consumerTakesAnother, [.noBindingAvailable, .instanceUnavailable, .inASet], [])]
/-- Without a Binding Indication, the consumer may go on with another service instance when the one selected is not available: of the same NF instance, if the storage is shared there and the major version is the same, or of the same set. -/
abbrev consumerMayTakeAnotherInstance : Rule (Conduct RestoringDeed RestoringCase [.consumerTakesAnother]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.called consumerMayTakeAnotherInstance.table = true
  demands x := x.done = true
  respected := ⟨.consumerTakesAnother, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion], true⟩
  broken := ⟨.consumerTakesAnother, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerMayTakeAnotherInstance.watch : Watch consumerMayTakeAnotherInstance where read := restoringConducts [.consumerTakesAnother]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpCanTakeAnotherInstance.table : List (Line RestoringDeed RestoringCase) := [(.scpTakesAnother, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion], []), (.scpTakesAnother, [.noBindingAvailable, .instanceUnavailable, .inASet], [])]
/-- The SCP is able to do the same. -/
abbrev scpCanTakeAnotherInstance : Rule (Conduct RestoringDeed RestoringCase [.scpTakesAnother]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.called scpCanTakeAnotherInstance.table = true
  demands x := x.done = true
  respected := ⟨.scpTakesAnother, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion], true⟩
  broken := ⟨.scpTakesAnother, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .sameMajorVersion], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpCanTakeAnotherInstance.watch : Watch scpCanTakeAnotherInstance where read := restoringConducts [.scpTakesAnother]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sameNfNeedsTheSameVersion.table : List (Line RestoringDeed RestoringCase) := [(.takesAnotherInTheNf, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .otherMajorVersion, .notInASet], [.sameMajorVersion, .inASet])]
/-- When the NF instance shares the storage of its resources and is in no set, another service instance in it does not replace the former one if it offers another major version of the service. Without shared storage and without a set, any exposed instance may be taken: `anyInstanceMayBeTaken`. -/
abbrev sameNfNeedsTheSameVersion : Rule (Conduct RestoringDeed RestoringCase [.takesAnotherInTheNf]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.called sameNfNeedsTheSameVersion.table = true
  demands x := x.done = false
  respected := ⟨.takesAnotherInTheNf, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .otherMajorVersion, .notInASet], false⟩
  broken := ⟨.takesAnotherInTheNf, [.noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .otherMajorVersion, .notInASet], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameNfNeedsTheSameVersion.watch : Watch sameNfNeedsTheSameVersion where read := restoringConducts [.takesAnotherInTheNf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newInstanceAnswersAlike.table : List (Line RestoringDeed RestoringCase) := [(.givesTheSameResult, [.tookOverTheRequest], [])]
/-- The new service instance gives the same result as the former one would have. -/
abbrev newInstanceAnswersAlike : Rule (Conduct RestoringDeed RestoringCase [.givesTheSameResult]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.called newInstanceAnswersAlike.table = true
  demands x := x.done = true
  respected := ⟨.givesTheSameResult, [.tookOverTheRequest], true⟩
  broken := ⟨.givesTheSameResult, [.tookOverTheRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newInstanceAnswersAlike.watch : Watch newInstanceAnswersAlike where read := restoringConducts [.givesTheSameResult]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpReceivesTheTarget.table : List (Line RestoringDeed RestoringCase) := [(.namesTheTarget, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], [])]
/-- A consumer that leaves the reselection to the SCP names in discovery headers at least one of the target NF instance, NF set, NF service set, AMF region and AMF set. -/
abbrev scpReceivesTheTarget : Rule (Conduct RestoringDeed RestoringCase [.namesTheTarget]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.called scpReceivesTheTarget.table = true
  demands x := x.done = true
  respected := ⟨.namesTheTarget, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], true⟩
  broken := ⟨.namesTheTarget, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpReceivesTheTarget.watch : Watch scpReceivesTheTarget where read := restoringConducts [.namesTheTarget]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpShouldReceiveTheService.table : List (Line RestoringDeed RestoringCase) := [(.describesTheTarget, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], [])]
/-- It also gives the target NF type, the service name and the S-NSSAI. -/
abbrev scpShouldReceiveTheService : Rule (Conduct RestoringDeed RestoringCase [.describesTheTarget]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.called scpShouldReceiveTheService.table = true
  demands x := x.done = true
  respected := ⟨.describesTheTarget, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], true⟩
  broken := ⟨.describesTheTarget, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpShouldReceiveTheService.watch : Watch scpShouldReceiveTheService where read := restoringConducts [.describesTheTarget]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpReselectsAUnreachableProducer.table : List (Line RestoringDeed RestoringCase) := [(.scpReselectsProducer, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .targetNotReachable, .anotherTargetExists], [])]
/-- The SCP then discovers and reselects a producer instance with this information, if it can and if the target of the request is not reachable. -/
abbrev scpReselectsAUnreachableProducer : Rule (Conduct RestoringDeed RestoringCase [.scpReselectsProducer]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.called scpReselectsAUnreachableProducer.table = true
  demands x := x.done = true
  respected := ⟨.scpReselectsProducer, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .targetNotReachable, .anotherTargetExists], true⟩
  broken := ⟨.scpReselectsProducer, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .targetNotReachable, .anotherTargetExists], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpReselectsAUnreachableProducer.watch : Watch scpReselectsAUnreachableProducer where read := restoringConducts [.scpReselectsProducer]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def anyInstanceMayBeTaken.table : List (Line RestoringDeed RestoringCase) := [(.takesAnyExposedInstance, [.noBindingAvailable, .instanceUnavailable, .noSharedStorage, .notInASet], [])]
/-- Without shared storage and without a set, the consumer or the SCP may still take any service instance exposed. -/
abbrev anyInstanceMayBeTaken : Rule (Conduct RestoringDeed RestoringCase [.takesAnyExposedInstance]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.called anyInstanceMayBeTaken.table = true
  demands x := x.done = true
  respected := ⟨.takesAnyExposedInstance, [.noBindingAvailable, .instanceUnavailable, .noSharedStorage, .notInASet], true⟩
  broken := ⟨.takesAnyExposedInstance, [.noBindingAvailable, .instanceUnavailable, .noSharedStorage, .notInASet], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anyInstanceMayBeTaken.watch : Watch anyInstanceMayBeTaken where read := restoringConducts [.takesAnyExposedInstance]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def itsResourcesMayBeGone.table : List (Line RestoringDeed RestoringCase) := [(.assumesResourcesRemain, [.noSharedStorage, .notInASet], [.storageSharedInNf, .inASet])]
/-- But it does not assume that the resources of the former instance are still valid. -/
abbrev itsResourcesMayBeGone : Rule (Conduct RestoringDeed RestoringCase [.assumesResourcesRemain]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.called itsResourcesMayBeGone.table = true
  demands x := x.done = false
  respected := ⟨.assumesResourcesRemain, [.noSharedStorage, .notInASet], false⟩
  broken := ⟨.assumesResourcesRemain, [.noSharedStorage, .notInASet], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def itsResourcesMayBeGone.watch : Watch itsResourcesMayBeGone where read := restoringConducts [.assumesResourcesRemain]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def producerMayTakeAnotherConsumer.table : List (Line RestoringDeed RestoringCase) := [(.producerTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured], []), (.producerTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .consumerSetOrBackup], [])]
/-- Without a Binding Indication, the producer may send a notification or callback for a consumer that is not available to another endpoint configured in the same NF instance, to another instance of the same set or to the backup consumer. -/
abbrev producerMayTakeAnotherConsumer : Rule (Conduct RestoringDeed RestoringCase [.producerTakesAnotherConsumer]) where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.called producerMayTakeAnotherConsumer.table = true
  demands x := x.done = true
  respected := ⟨.producerTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured], true⟩
  broken := ⟨.producerTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayTakeAnotherConsumer.watch : Watch producerMayTakeAnotherConsumer where read := restoringConducts [.producerTakesAnotherConsumer]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpCanTakeAnotherConsumer.table : List (Line RestoringDeed RestoringCase) := [(.scpTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured], []), (.scpTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .consumerSetOrBackup], [])]
/-- The SCP is able to do the same. -/
abbrev scpCanTakeAnotherConsumer : Rule (Conduct RestoringDeed RestoringCase [.scpTakesAnotherConsumer]) where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.called scpCanTakeAnotherConsumer.table = true
  demands x := x.done = true
  respected := ⟨.scpTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured], true⟩
  broken := ⟨.scpTakesAnotherConsumer, [.noBindingAvailable, .consumerUnavailable, .otherEndpointConfigured], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpCanTakeAnotherConsumer.watch : Watch scpCanTakeAnotherConsumer where read := restoringConducts [.scpTakesAnotherConsumer]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def callbackPrefixFollowsTheConsumer.table : List (Line RestoringDeed RestoringCase) := [(.removesOldCallbackPrefix, [.noBindingAvailable, .sendingToNewConsumer, .oldPrefixInUri], []), (.addsNewCallbackPrefix, [.noBindingAvailable, .sendingToNewConsumer, .newInstanceHasPrefix], [])]
/-- For another consumer service instance, the prefix of the old callback URI is removed from the notification URI, and that of the new instance, if it has one, is added. -/
abbrev callbackPrefixFollowsTheConsumer : Rule (Conduct RestoringDeed RestoringCase [.removesOldCallbackPrefix, .addsNewCallbackPrefix]) where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.called callbackPrefixFollowsTheConsumer.table = true
  demands x := x.done = true
  respected := ⟨.removesOldCallbackPrefix, [.noBindingAvailable, .sendingToNewConsumer, .oldPrefixInUri], true⟩
  broken := ⟨.removesOldCallbackPrefix, [.noBindingAvailable, .sendingToNewConsumer, .oldPrefixInUri], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackPrefixFollowsTheConsumer.watch : Watch callbackPrefixFollowsTheConsumer where read := restoringConducts [.removesOldCallbackPrefix, .addsNewCallbackPrefix]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpShouldKnowTheConsumer.table : List (Line RestoringDeed RestoringCase) := [(.givesConsumerType, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], []), (.givesPrefixInRequestInfo, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated, .oldPrefixInUri], [])]
/-- A producer that leaves the reselection of the consumer to the SCP gives the NF type of the consumer, and the prefix of the callback URI if it has one. -/
abbrev scpShouldKnowTheConsumer : Rule (Conduct RestoringDeed RestoringCase [.givesConsumerType, .givesPrefixInRequestInfo]) where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.called scpShouldKnowTheConsumer.table = true
  demands x := x.done = true
  respected := ⟨.givesConsumerType, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], true⟩
  broken := ⟨.givesConsumerType, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpShouldKnowTheConsumer.watch : Watch scpShouldKnowTheConsumer where read := restoringConducts [.givesConsumerType, .givesPrefixInRequestInfo]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def scpMayKnowMoreOfTheConsumer.table : List (Line RestoringDeed RestoringCase) := [(.givesMoreConsumerFactors, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], [])]
/-- It may also give other discovery headers. -/
abbrev scpMayKnowMoreOfTheConsumer : Rule (Conduct RestoringDeed RestoringCase [.givesMoreConsumerFactors]) where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.called scpMayKnowMoreOfTheConsumer.table = true
  demands x := x.done = true
  respected := ⟨.givesMoreConsumerFactors, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], true⟩
  broken := ⟨.givesMoreConsumerFactors, [.noBindingAvailable, .indirectCommunication, .reselectionDelegated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayKnowMoreOfTheConsumer.watch : Watch scpMayKnowMoreOfTheConsumer where read := restoringConducts [.givesMoreConsumerFactors]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def requestsReachTheNewInstance.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.movedRequest, [.noBindingAvailable, .anotherInstanceTaken], [.sendingToNewConsumer], [.copies .recipient .newInstanceAddress])]
/-- After the selection of another instance of the service, the consumer or the SCP sends the service request to this one: its address replaces that of the former one. Notifications and callbacks are in `callbacksReachTheNewConsumer`. -/
abbrev requestsReachTheNewInstance : Rule (Writing RestoringMessage RestoringItem RestoringCase [.movedRequest]) where
  sources := [⟨"23.527", "6.5.3"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.called requestsReachTheNewInstance.table = true ∧ x.sent = true
  demands x := x.fits requestsReachTheNewInstance.table = true
  respected := ⟨.movedRequest, [.noBindingAvailable, .anotherInstanceTaken], [(.newInstanceAddress, [11])], [(.recipient, [11])], true⟩
  broken := ⟨.movedRequest, [.noBindingAvailable, .anotherInstanceTaken], [(.newInstanceAddress, [11])], [(.recipient, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsReachTheNewInstance.watch : Watch requestsReachTheNewInstance where read := restoringWritings [.movedRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def callbacksReachTheNewConsumer.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.movedRequest, [.noBindingAvailable, .sendingToNewConsumer], [], [.copies .recipient .newInstanceAddress])]
/-- After the selection of another consumer instance, the producer or the SCP sends the notification or callback to this one: its address replaces that of the former one. -/
abbrev callbacksReachTheNewConsumer : Rule (Writing RestoringMessage RestoringItem RestoringCase [.movedRequest]) where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.called callbacksReachTheNewConsumer.table = true ∧ x.sent = true
  demands x := x.fits callbacksReachTheNewConsumer.table = true
  respected := ⟨.movedRequest, [.noBindingAvailable, .sendingToNewConsumer], [(.newInstanceAddress, [11])], [(.recipient, [11])], true⟩
  broken := ⟨.movedRequest, [.noBindingAvailable, .sendingToNewConsumer], [(.newInstanceAddress, [11])], [(.recipient, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbacksReachTheNewConsumer.watch : Watch callbacksReachTheNewConsumer where read := restoringWritings [.movedRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def notificationUriHasTheNewPrefix.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.notificationUri, [.noBindingAvailable, .sendingToNewConsumer, .newInstanceHasPrefix], [.newInstanceLacksPrefix], [.copies .uriPrefix .newPrefix]), (.notificationUri, [.noBindingAvailable, .sendingToNewConsumer, .newInstanceLacksPrefix], [.newInstanceHasPrefix], [.lacks .uriPrefix])]
/-- The notification URI for another consumer service instance has the callback URI prefix of this one, and none if it has none. -/
abbrev notificationUriHasTheNewPrefix : Rule (Writing RestoringMessage RestoringItem RestoringCase [.notificationUri]) where
  sources := [⟨"23.527", "6.6.3"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.called notificationUriHasTheNewPrefix.table = true ∧ x.sent = true
  demands x := x.fits notificationUriHasTheNewPrefix.table = true
  respected := ⟨.notificationUri, [.noBindingAvailable, .sendingToNewConsumer, .newInstanceHasPrefix], [(.newPrefix, [125])], [(.uriPrefix, [125])], true⟩
  broken := ⟨.notificationUri, [.noBindingAvailable, .sendingToNewConsumer, .newInstanceHasPrefix], [(.newPrefix, [125])], [(.uriPrefix, [126])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationUriHasTheNewPrefix.watch : Watch notificationUriHasTheNewPrefix where read := restoringWritings [.notificationUri]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def knownScpIsNamed.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.betweenScps, [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown], [], [.copies .targetScp .knownTargetScp])]
/-- The address of the SCP of the target PLMN in the forwarded request is the one that the source PLMN has. -/
abbrev knownScpIsNamed : Rule (Writing RestoringMessage RestoringItem RestoringCase [.betweenScps]) where
  sources := [⟨"23.527", "6.5.1"⟩, ⟨"23.527", "6.6.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.called knownScpIsNamed.table = true ∧ x.sent = true
  demands x := x.fits knownScpIsNamed.table = true
  respected := ⟨.betweenScps, [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown], [(.knownTargetScp, [129])], [(.targetScp, [129])], true⟩
  broken := ⟨.betweenScps, [.indirectBetweenPlmns, .reselectionDelegated, .targetScpKnown], [(.knownTargetScp, [129])], [(.targetScp, [130])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownScpIsNamed.watch : Watch knownScpIsNamed where read := restoringWritings [.betweenScps]

end FiveG.UserPlane
