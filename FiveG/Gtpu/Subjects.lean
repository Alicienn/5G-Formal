import FiveG.Gtpu.Scenarios

/-! The subjects of GTP-U (29.281), of its use on NG (38.414) and of the protocols in its extension headers (38.415). Each has a course of events where all its rules are at work. -/
namespace FiveG.Gtpu

def pathSubject : Subject where
  title := "GTP-U: paths, Echo messages and reliable delivery"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨numberedMessages.watch⟩, ⟨lengthCountsTheRest.watch⟩,
    ⟨pathMessagesHaveNoTeid.watch⟩, ⟨flagsAnnounceFields.watch⟩, ⟨unusedFieldsAreZero.watch⟩, ⟨portIs2152.watch⟩, ⟨fieldsOnlyWithFlags.watch⟩, ⟨unusedFieldsNotEvaluated.watch⟩,
    ⟨usedFieldsInterpreted.watch⟩, ⟨spareNotEvaluated.watch⟩, ⟨restartCounterIgnored.watch⟩, ⟨udpIsThePath.watch⟩, ⟨balancesTheLoad.watch⟩, ⟨sourceIsOwnAddress.watch⟩,
    ⟨echoGoesToAPeer.watch⟩, ⟨echoIsAnswered.watch⟩, ⟨echoResponseOnlyThen.watch⟩, ⟨echoResponsePorts.watch⟩, ⟨echoResponseAddresses.watch⟩, ⟨responseCopiesSequence.watch⟩,
    ⟨echoEverySixtySeconds.watch⟩, ⟨mayProbePaths.watch⟩, ⟨noEchoForForwarding.watch⟩, ⟨requestNumberIsNew.watch⟩, ⟨requestNumberIsUnique.watch⟩, ⟨requestIsNumbered.watch⟩,
    ⟨requestIsHeld.watch⟩, ⟨t3StartsWithRequest.watch⟩, ⟨resendsUpToN3.watch⟩, ⟨failureIsTold.watch⟩, ⟨n3RecommendedValue.watch⟩, ⟨sameResponseEachTime.watch⟩,
    ⟨duplicateResponseDiscarded.watch⟩, ⟨strayResponseDiscarded.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨mandatoryElementsPresent.watch⟩, ⟨noOtherElements.watch⟩, ⟨elementsInOrder.watch⟩,
    ⟨elementsAreWhole.watch⟩, ⟨restartCounterIsZero.watch⟩, ⟨noExtraOctets.watch⟩, ⟨timeStampIsStartTime.watch⟩, ⟨mayTellStartTime.watch⟩, ⟨mayExtendPrivately.watch⟩,
    ⟨privateExtensionIsIdentified.watch⟩]
  scenario := pathScenario
  together := Or.inr (by decide +kernel)

def capabilitySubject : Subject where
  title := "GTP-U: what a node supports and follows"
  members := [⟨doesNotListenToGtpv0.watch⟩, ⟨discardsGtpv0.watch⟩, ⟨noFallback.watch⟩, ⟨supportsIpv4AndUdp.watch⟩, ⟨shouldSupportIpv6.watch⟩,
    ⟨ggsnTakesGivenNumbers.watch⟩, ⟨supportsSessionProtocol.watch⟩, ⟨supportsGtpuOnNg.watch⟩, ⟨supportsFragmentationOnNg.watch⟩, ⟨supportsMarkingOnNg.watch⟩, ⟨shouldRemoveFutureExtension.watch⟩,
    ⟨supportsAnIpVersion.watch⟩, ⟨ranTransportIsElsewhere.watch⟩, ⟨innerFragmentationInterworks.watch⟩, ⟨asIn29060.watch⟩, ⟨restorationIsElsewhere.watch⟩, ⟨securityIsElsewhere.watch⟩,
    ⟨joinsAsTheRfcs.watch⟩, ⟨joinsAsBothRfcs.watch⟩, ⟨newFunctionsAreCompatible.watch⟩, ⟨newHeadersNeedNoComprehension.watch⟩, ⟨newElementsAreOptional.watch⟩, ⟨bufferIsLargeEnough.watch⟩, ⟨mayLeaveTtl.watch⟩,
    ⟨coLocatedMayActOnInner.watch⟩, ⟨ngapAddressLength.watch⟩, ⟨timersCanBeConfigured.watch⟩, ⟨markingCanBeConfigured.watch⟩, ⟨n3RecommendedValue.watch⟩, ⟨oneEntityPerAddress.watch⟩,
    ⟨gatewaysUseSgi.watch⟩, ⟨instanceForOneSession.watch⟩]
  scenario := capabilityScenario
  together := Or.inr (by decide +kernel)

def tunnelSubject : Subject where
  title := "GTP-U: tunnels, T-PDUs and what cannot be treated"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨numberedMessages.watch⟩, ⟨lengthCountsTheRest.watch⟩,
    ⟨pathMessagesHaveNoTeid.watch⟩, ⟨flagsAnnounceFields.watch⟩, ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩,
    ⟨fieldsOnlyWithFlags.watch⟩, ⟨unusedFieldsNotEvaluated.watch⟩, ⟨usedFieldsInterpreted.watch⟩, ⟨notificationNumbersIgnored.watch⟩, ⟨readsPastUnknownHeaders.watch⟩, ⟨udpIsThePath.watch⟩,
    ⟨zeroChecksumOnlyIfSupported.watch⟩, ⟨fragmentsForFirstLink.watch⟩, ⟨fragmentsForSmallestLink.watch⟩, ⟨avoidsFragmentation.watch⟩, ⟨marksAsMapped.watch⟩, ⟨balancesTheLoad.watch⟩,
    ⟨reassemblesFragments.watch⟩, ⟨sourceIsOwnAddress.watch⟩, ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩, ⟨errorIsIndicated.watch⟩, ⟨errorIndicationOnlyThen.watch⟩,
    ⟨errorIndicationTarget.watch⟩, ⟨errorIndicationTeid.watch⟩, ⟨errorIndicationAddress.watch⟩, ⟨errorIndicationMayGivePort.watch⟩, ⟨udpPortIsTheTriggers.watch⟩, ⟨unknownHeaderIsNotified.watch⟩,
    ⟨notificationOnlyThen.watch⟩, ⟨notificationAddresses.watch⟩, ⟨notificationListsTheSupported.watch⟩, ⟨unknownHeaderIsDiscarded.watch⟩, ⟨unknownHeaderIsLogged.watch⟩, ⟨gpduWithoutContextDiscarded.watch⟩,
    ⟨markerWithoutContextIgnored.watch⟩, ⟨tunnelStatusIgnored.watch⟩, ⟨gpduAfterMarkerMayGo.watch⟩, ⟨notifierIsMarked.watch⟩, ⟨mayTryAgain.watch⟩, ⟨shouldNotInsist.watch⟩,
    ⟨n3RecommendedValue.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨zeroPeerTeidAccepted.watch⟩, ⟨teidChosenByTheRightEnd.watch⟩, ⟨teidIsSignalled.watch⟩, ⟨pgwTeidsUnpredictable.watch⟩,
    ⟨teidFindsTheContext.watch⟩, ⟨mayReceiveFromSeveral.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩, ⟨gpduHasATpdu.watch⟩, ⟨gpduMayBeEmpty.watch⟩, ⟨gpduMayHaveHeaders.watch⟩,
    ⟨noTunnelBetweenGateways.watch⟩, ⟨shouldNotNumber.watch⟩, ⟨noGpduAfterMarker.watch⟩, ⟨mandatoryElementsPresent.watch⟩, ⟨noOtherElements.watch⟩, ⟨elementsInOrder.watch⟩,
    ⟨elementsAreWhole.watch⟩, ⟨peerAddressLength.watch⟩, ⟨noExtraOctets.watch⟩, ⟨timeStampIsStartTime.watch⟩, ⟨mayTellStartTime.watch⟩, ⟨mayExtendPrivately.watch⟩,
    ⟨privateExtensionIsIdentified.watch⟩, ⟨fixedLengths.watch⟩, ⟨sessionContainerFirst.watch⟩, ⟨sessionContainerPresent.watch⟩, ⟨frameTypeIsDefined.watch⟩,
    ⟨frameTypeForDirection.watch⟩, ⟨announcedFieldsPresent.watch⟩, ⟨framePadding.watch⟩, ⟨frameSpareIsZero.watch⟩]
  scenario := tunnelScenario
  together := Or.inr (by decide +kernel)

def relaySubject : Subject where
  title := "GTP-U: intermediate nodes and Tunnel Status"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨unnumberedMessages.watch⟩, ⟨lengthCountsTheRest.watch⟩,
    ⟨flagsAnnounceFields.watch⟩, ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩, ⟨fieldsOnlyWithFlags.watch⟩,
    ⟨usedFieldsInterpreted.watch⟩, ⟨readsPastUnknownHeaders.watch⟩, ⟨udpIsThePath.watch⟩, ⟨sourceIsOwnAddress.watch⟩, ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩,
    ⟨markerAddressIsTheTunnels.watch⟩, ⟨markerPortIsTheTunnels.watch⟩, ⟨markerGoesToTheTunnelsPort.watch⟩, ⟨n3RecommendedValue.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩, ⟨gpduMayBeEmpty.watch⟩,
    ⟨gpduMayHaveHeaders.watch⟩, ⟨dummiesAreForwarded.watch⟩, ⟨unknownHeadersForwarded.watch⟩, ⟨unknownHeadersDropped.watch⟩, ⟨relaysTheNumber.watch⟩, ⟨shouldNotNumber.watch⟩,
    ⟨noGpduAfterMarker.watch⟩, ⟨maySendStatus.watch⟩, ⟨statusOnlyIfSupported.watch⟩, ⟨pauseStopsMeasurement.watch⟩, ⟨statusGoesUpstream.watch⟩, ⟨mandatoryElementsPresent.watch⟩, ⟨noOtherElements.watch⟩,
    ⟨elementsInOrder.watch⟩, ⟨elementsAreWhole.watch⟩, ⟨statusSpareIsZero.watch⟩, ⟨noExtraOctets.watch⟩, ⟨mayExtendPrivately.watch⟩, ⟨privateExtensionIsIdentified.watch⟩,
    ⟨sessionContainerFirst.watch⟩, ⟨sessionContainerPresent.watch⟩, ⟨frameTypeIsDefined.watch⟩, ⟨frameTypeForDirection.watch⟩, ⟨announcedFieldsPresent.watch⟩, ⟨framePadding.watch⟩,
    ⟨frameSpareIsZero.watch⟩]
  scenario := relayScenario
  together := Or.inr (by decide +kernel)

def multicastSubject : Subject where
  title := "GTP-U: IP multicast distribution"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨lengthCountsTheRest.watch⟩, ⟨flagsAnnounceFields.watch⟩,
    ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩, ⟨udpIsThePath.watch⟩, ⟨sourceIsOwnAddress.watch⟩,
    ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨teidChosenByTheRightEnd.watch⟩, ⟨teidIsSignalled.watch⟩, ⟨teidFindsTheContext.watch⟩,
    ⟨groupInRange.watch⟩, ⟨oneCteidPerSession.watch⟩, ⟨joinsGroup.watch⟩, ⟨multicastIsOneWay.watch⟩, ⟨noSignallingOnMulticast.watch⟩,
    ⟨mayUseMulticast.watch⟩, ⟨mayUseUnicastForMbs.watch⟩, ⟨individualDeliveryNotForBroadcast.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩, ⟨gpduMayHaveHeaders.watch⟩, ⟨noGpduAfterMarker.watch⟩,
    ⟨sessionContainerPresent.watch⟩, ⟨frameTypeIsDefined.watch⟩, ⟨frameTypeForDirection.watch⟩, ⟨announcedFieldsPresent.watch⟩, ⟨framePadding.watch⟩, ⟨frameSpareIsZero.watch⟩]
  scenario := multicastScenario
  together := Or.inr (by decide +kernel)

def orderSubject : Subject where
  title := "GTP-U: sequence numbers and delivery in sequence"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨lengthCountsTheRest.watch⟩, ⟨flagsAnnounceFields.watch⟩,
    ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩, ⟨fieldsOnlyWithFlags.watch⟩, ⟨udpIsThePath.watch⟩,
    ⟨sourceIsOwnAddress.watch⟩, ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨teidFindsTheContext.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩,
    ⟨gpduHasATpdu.watch⟩, ⟨gpduMayHaveHeaders.watch⟩, ⟨mayForwardBetween.watch⟩, ⟨relaysTheNumber.watch⟩, ⟨mayLeaveOutTheNumber.watch⟩, ⟨indirectForwardingKeepsFlag.watch⟩,
    ⟨shouldNotNumber.watch⟩, ⟨givesNumbersInOrder.watch⟩, ⟨sendsTheNumberGiven.watch⟩, ⟨ggsnMayGenerateNumbers.watch⟩, ⟨numbersIncrease.watch⟩, ⟨deliversInSequence.watch⟩,
    ⟨sgsnMayReorderForUtran.watch⟩, ⟨notifiesTheNumber.watch⟩, ⟨ggsnNeedNotNotify.watch⟩, ⟨noGpduAfterMarker.watch⟩, ⟨fixedLengths.watch⟩, ⟨pdcpNumberSpareBits.watch⟩]
  scenario := orderScenario
  together := Or.inr (by decide +kernel)

def markerSubject : Subject where
  title := "GTP-U: End Markers and forwarding between nodes"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨unnumberedMessages.watch⟩, ⟨lengthCountsTheRest.watch⟩,
    ⟨flagsAnnounceFields.watch⟩, ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩, ⟨fieldsOnlyWithFlags.watch⟩,
    ⟨udpIsThePath.watch⟩, ⟨sourceIsOwnAddress.watch⟩, ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩, ⟨markerAddressIsTheTunnels.watch⟩, ⟨markerPortIsTheTunnels.watch⟩, ⟨markerGoesToTheTunnelsPort.watch⟩,
    ⟨mmeDiscardsMarkers.watch⟩, ⟨mmeMayRelease.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩, ⟨gpduHasATpdu.watch⟩, ⟨gpduMayHaveHeaders.watch⟩,
    ⟨mayForwardBetween.watch⟩, ⟨sgwToSgwOnlyThen.watch⟩, ⟨forwardingNeedsSupport.watch⟩, ⟨sgwsNeedNoEcho.watch⟩, ⟨oldSgsnForwards.watch⟩, ⟨shouldNotNumber.watch⟩,
    ⟨endMarkerIsSent.watch⟩, ⟨endMarkerOnlyThen.watch⟩, ⟨noEndMarkerOnN19.watch⟩, ⟨forwardingMarkerHasQfi.watch⟩, ⟨transferMarkerHasNoQfi.watch⟩, ⟨noGpduAfterMarker.watch⟩,
    ⟨noOtherElements.watch⟩, ⟨elementsAreWhole.watch⟩, ⟨mayExtendPrivately.watch⟩, ⟨privateExtensionIsIdentified.watch⟩, ⟨fixedLengths.watch⟩, ⟨pdcpNumberSpareBits.watch⟩,
    ⟨longNumberSpareBits.watch⟩, ⟨longNumberForForwarding.watch⟩, ⟨longNumberType.watch⟩, ⟨sessionContainerFirst.watch⟩, ⟨sessionContainerPresent.watch⟩,
    ⟨frameTypeIsDefined.watch⟩, ⟨frameTypeForDirection.watch⟩, ⟨announcedFieldsPresent.watch⟩, ⟨framePadding.watch⟩, ⟨frameSpareIsZero.watch⟩]
  scenario := markerScenario
  together := Or.inr (by decide +kernel)

def serviceClassSubject : Subject where
  title := "GTP-U: Service Class Indicator"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨lengthCountsTheRest.watch⟩, ⟨flagsAnnounceFields.watch⟩,
    ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩, ⟨udpIsThePath.watch⟩, ⟨sourceIsOwnAddress.watch⟩,
    ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨teidFindsTheContext.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩, ⟨gpduHasATpdu.watch⟩,
    ⟨gpduMayHaveHeaders.watch⟩, ⟨noTunnelBetweenGateways.watch⟩, ⟨shouldNotNumber.watch⟩, ⟨noGpduAfterMarker.watch⟩, ⟨fixedLengths.watch⟩, ⟨mayHaveContainer.watch⟩,
    ⟨serviceClassSpareOctet.watch⟩, ⟨serviceClassValue.watch⟩, ⟨sameTreatmentSameClass.watch⟩, ⟨serviceClassIgnored.watch⟩, ⟨gpduStillHandled.watch⟩]
  scenario := serviceClassScenario
  together := Or.inr (by decide +kernel)

def sessionSubject : Subject where
  title := "GTP-U: PDU session information"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨lengthCountsTheRest.watch⟩, ⟨flagsAnnounceFields.watch⟩,
    ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩, ⟨udpIsThePath.watch⟩, ⟨sourceIsOwnAddress.watch⟩,
    ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨teidFindsTheContext.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩, ⟨gpduMayHaveHeaders.watch⟩,
    ⟨shouldNotNumber.watch⟩, ⟨noGpduAfterMarker.watch⟩, ⟨sessionContainerPresent.watch⟩, ⟨frameTypeIsDefined.watch⟩, ⟨frameTypeForDirection.watch⟩, ⟨announcedFieldsPresent.watch⟩,
    ⟨framePadding.watch⟩, ⟨frameLengthWithPadding.watch⟩, ⟨newFlagsOnlyIfNeeded.watch⟩, ⟨frameSpareIsZero.watch⟩, ⟨frameQfi.watch⟩, ⟨frameRqi.watch⟩, ⟨framePpi.watch⟩,
    ⟨ppiForIpOnly.watch⟩, ⟨frameSequenceNumbers.watch⟩, ⟨frameTimes.watch⟩, ⟨timeStampIsRepeated.watch⟩, ⟨frameDelays.watch⟩, ⟨d1IsIndicated.watch⟩,
    ⟨frameLoads.watch⟩, ⟨frameValuesInRange.watch⟩, ⟨frameBurst.watch⟩, ⟨mayHaveOptionalFields.watch⟩, ⟨reportsOnlyIfRequested.watch⟩, ⟨mayReportDelays.watch⟩, ⟨mayReportN3n9Delay.watch⟩, ⟨mayReportBitrate.watch⟩, ⟨delaysComeFromTheRan.watch⟩,
    ⟨shouldReportCongestion.watch⟩, ⟨n3n9DelayFromUpf.watch⟩, ⟨rqiUsedIfConfigured.watch⟩, ⟨ppiIsUsed.watch⟩, ⟨qmpUsedIfConfigured.watch⟩, ⟨sequenceUsedIfRedundant.watch⟩,
    ⟨upfUsesReports.watch⟩, ⟨d1IgnoredWithoutDelay.watch⟩, ⟨frameSpareNotChecked.watch⟩, ⟨qfiGivesTheFlow.watch⟩, ⟨duplicatesEliminated.watch⟩, ⟨usesMbsNumber.watch⟩,
    ⟨informationIsPropagated.watch⟩]
  scenario := sessionScenario
  together := Or.inr (by decide +kernel)

def setSubject : Subject where
  title := "GTP-U: PDU Set information"
  members := [⟨versionIsOne.watch⟩, ⟨protocolTypeIsOne.watch⟩, ⟨spareBitIsZero.watch⟩, ⟨typeIsOfGtpu.watch⟩, ⟨lengthCountsTheRest.watch⟩, ⟨flagsAnnounceFields.watch⟩,
    ⟨unusedFieldsAreZero.watch⟩, ⟨headersFollowEachOther.watch⟩, ⟨noControlPlaneHeaders.watch⟩, ⟨portIs2152.watch⟩, ⟨udpIsThePath.watch⟩, ⟨sourceIsOwnAddress.watch⟩,
    ⟨teidTellsTheTunnel.watch⟩, ⟨goesToTheTunnelEnd.watch⟩, ⟨ownTeidIsNotZero.watch⟩, ⟨teidFindsTheContext.watch⟩, ⟨gpduIsHeaderAndTpdu.watch⟩, ⟨gpduMayHaveHeaders.watch⟩,
    ⟨shouldNotNumber.watch⟩, ⟨noGpduAfterMarker.watch⟩, ⟨setContainerType.watch⟩, ⟨sessionContainerFirst.watch⟩, ⟨setContainerNext.watch⟩, ⟨sameQfiInBoth.watch⟩,
    ⟨sessionContainerPresent.watch⟩, ⟨mayHaveContainer.watch⟩, ⟨frameTypeIsDefined.watch⟩, ⟨frameTypeForDirection.watch⟩, ⟨announcedFieldsPresent.watch⟩, ⟨framePadding.watch⟩,
    ⟨frameSpareIsZero.watch⟩, ⟨frameQfi.watch⟩, ⟨frameSpareNotChecked.watch⟩, ⟨qfiGivesTheFlow.watch⟩, ⟨setFrameType.watch⟩, ⟨setFrameIsWhole.watch⟩,
    ⟨setFramePadding.watch⟩, ⟨setFrameSpareIsZero.watch⟩, ⟨setFrameQfi.watch⟩, ⟨lastPduIsMarked.watch⟩, ⟨endOfBurstIsMarked.watch⟩, ⟨setImportance.watch⟩,
    ⟨pduNumberInSet.watch⟩, ⟨setNumberIdentifiesSet.watch⟩, ⟨setSize.watch⟩, ⟨mayGiveSetSize.watch⟩]
  scenario := setScenario
  together := Or.inr (by decide +kernel)

end FiveG.Gtpu
