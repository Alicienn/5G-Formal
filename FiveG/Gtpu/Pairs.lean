import FiveG.Gtpu.Subjects

/-! Pairs of rules on GTP-U that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets)

/-- Every field at once, more than any real frame has. `type`: 0 for DL, 1 for UL. -/
def everyField (type : Nat) : SessionFrameSent :=
  { kind := .upf, peerKind := some .gnb, ipType := some true, frame := ⟨type, 14, 0xc5, some [(.ppiOctet, 0x63), (.dlSendingTimeStamp, 1000), (.dlQfiSequenceNumber, 9), (.burstSize, 7), (.dlSendingTimeStampRepeated, 1000), (.dlDelayResult, 11), (.ulDelayResult, 12), (.n3n9DelayResult, 13), (.newFlagsOctet, 31), (.d1Octet, 1), (.ulCongestion, 9574), (.ulBitrate, 5)], [], 58⟩,
    flow := some { flow := 5, monitoring := true, delayReporting := true, congestion := true, bitrate := true }, facts := { reflective := some true, pagingPolicy := some 3, sequence := some 9, sentAt := some 1000, dlDelayRan := some 5, dlDelayUu := some 6, n3n9Delay := some 13, pdcpDelayIncluded := some true, ulCongestion := some 9574, burstSize := some 7 }, repeats := some true }
/-- A G-PDU with both extension headers for the PDCP PDU Number: only a note says that there is one or the other. -/
def bothPdcpNumbers : HeadersSent := ⟨.gnb, 255, some .xn, .directForwarding, false, [⟨0xc0, 1, [0, 1]⟩, ⟨0x03, 2, [0, 0, 1, 0, 0, 0]⟩], none, none⟩
def everyElement (type : Nat) : ElementsSent := ⟨type, [⟨14, [0], true⟩, ⟨133, [10, 0, 0, 1], true⟩, ⟨230, [1], true⟩, ⟨231, [0xee, 0, 0, 1], true⟩], none, some 0xee000001⟩

def d1IsIndicated_with_frameBurst : Agree d1IsIndicated frameBurst := ⟨everyField 0, by decide +kernel⟩
def d1IsIndicated_with_framePpi : Agree d1IsIndicated framePpi := ⟨everyField 0, by decide +kernel⟩
def d1IsIndicated_with_frameRqi : Agree d1IsIndicated frameRqi := ⟨everyField 0, by decide +kernel⟩
def d1IsIndicated_with_n3n9DelayFromUpf : Agree d1IsIndicated n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def d1IsIndicated_with_ppiForIpOnly : Agree d1IsIndicated ppiForIpOnly := ⟨everyField 0, by decide +kernel⟩
def failureIsTold_with_resendsUpToN3 : Agree failureIsTold resendsUpToN3 := ⟨⟨5, 5, some false, some true⟩, by decide +kernel⟩
def flagsAnnounceFields_with_unnumberedMessages : Agree flagsAnnounceFields unnumberedMessages := ⟨sentAs (endMarkerMessage 7 [downlinkContainer 5]), by decide +kernel⟩
def frameBurst_with_frameDelays : Agree frameBurst frameDelays := ⟨everyField 0, by decide +kernel⟩
def frameBurst_with_frameLoads : Agree frameBurst frameLoads := ⟨everyField 0, by decide +kernel⟩
def frameBurst_with_frameValuesInRange : Agree frameBurst frameValuesInRange := ⟨everyField 0, by decide +kernel⟩
def frameBurst_with_n3n9DelayFromUpf : Agree frameBurst n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def frameBurst_with_newFlagsOnlyIfNeeded : Agree frameBurst newFlagsOnlyIfNeeded := ⟨everyField 0, by decide +kernel⟩
def frameBurst_with_reportsOnlyIfRequested : Agree frameBurst reportsOnlyIfRequested := ⟨everyField 1, by decide +kernel⟩
def frameBurst_with_shouldReportCongestion : Agree frameBurst shouldReportCongestion := ⟨everyField 1, by decide +kernel⟩
def frameBurst_with_timeStampIsRepeated : Agree frameBurst timeStampIsRepeated := ⟨everyField 0, by decide +kernel⟩
def frameDelays_with_framePpi : Agree frameDelays framePpi := ⟨everyField 0, by decide +kernel⟩
def frameDelays_with_frameRqi : Agree frameDelays frameRqi := ⟨everyField 0, by decide +kernel⟩
def frameDelays_with_ppiForIpOnly : Agree frameDelays ppiForIpOnly := ⟨everyField 0, by decide +kernel⟩
def frameLoads_with_framePpi : Agree frameLoads framePpi := ⟨everyField 0, by decide +kernel⟩
def frameLoads_with_frameRqi : Agree frameLoads frameRqi := ⟨everyField 0, by decide +kernel⟩
def frameLoads_with_n3n9DelayFromUpf : Agree frameLoads n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def frameLoads_with_ppiForIpOnly : Agree frameLoads ppiForIpOnly := ⟨everyField 0, by decide +kernel⟩
def framePpi_with_frameValuesInRange : Agree framePpi frameValuesInRange := ⟨everyField 0, by decide +kernel⟩
def framePpi_with_n3n9DelayFromUpf : Agree framePpi n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def framePpi_with_newFlagsOnlyIfNeeded : Agree framePpi newFlagsOnlyIfNeeded := ⟨everyField 0, by decide +kernel⟩
def framePpi_with_reportsOnlyIfRequested : Agree framePpi reportsOnlyIfRequested := ⟨everyField 1, by decide +kernel⟩
def framePpi_with_shouldReportCongestion : Agree framePpi shouldReportCongestion := ⟨everyField 1, by decide +kernel⟩
def framePpi_with_timeStampIsRepeated : Agree framePpi timeStampIsRepeated := ⟨everyField 0, by decide +kernel⟩
def frameRqi_with_frameValuesInRange : Agree frameRqi frameValuesInRange := ⟨everyField 0, by decide +kernel⟩
def frameRqi_with_n3n9DelayFromUpf : Agree frameRqi n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def frameRqi_with_newFlagsOnlyIfNeeded : Agree frameRqi newFlagsOnlyIfNeeded := ⟨everyField 0, by decide +kernel⟩
def frameRqi_with_timeStampIsRepeated : Agree frameRqi timeStampIsRepeated := ⟨everyField 0, by decide +kernel⟩
def frameSequenceNumbers_with_n3n9DelayFromUpf : Agree frameSequenceNumbers n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def frameTimes_with_n3n9DelayFromUpf : Agree frameTimes n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def frameTypeForDirection_with_n3n9DelayFromUpf : Agree frameTypeForDirection n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def frameValuesInRange_with_n3n9DelayFromUpf : Agree frameValuesInRange n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def frameValuesInRange_with_ppiForIpOnly : Agree frameValuesInRange ppiForIpOnly := ⟨everyField 0, by decide +kernel⟩
def givesNumbersInOrder_with_shouldNotNumber : Agree givesNumbersInOrder shouldNotNumber := ⟨{ kind := .upf, given := some 5, inOrder := true, previous := some 4 }, by decide +kernel⟩
def gpduAfterMarkerMayGo_with_gpduWithoutContextDiscarded : Agree gpduAfterMarkerMayGo gpduWithoutContextDiscarded := ⟨⟨.upf, 255, 7, some .n3, false, true, true, true, some true, some true⟩, by decide +kernel⟩
def gpduAfterMarkerMayGo_with_unknownHeaderIsDiscarded : Agree gpduAfterMarkerMayGo unknownHeaderIsDiscarded := ⟨⟨.upf, 255, 7, some .n3, false, true, true, true, some true, some true⟩, by decide +kernel⟩
def gpduAfterMarkerMayGo_with_unknownHeaderIsLogged : Agree gpduAfterMarkerMayGo unknownHeaderIsLogged := ⟨⟨.upf, 255, 7, some .n3, false, true, true, true, some true, some true⟩, by decide +kernel⟩
def gpduWithoutContextDiscarded_with_unknownHeaderIsLogged : Agree gpduWithoutContextDiscarded unknownHeaderIsLogged := ⟨⟨.upf, 255, 7, some .n3, false, true, true, true, some true, some true⟩, by decide +kernel⟩
def headersFollowEachOther_with_numberedMessages : Agree headersFollowEachOther numberedMessages := ⟨sentAs (gtpMessage 26 0 [16, 0, 0, 0, 7] (some 5) [udpPortHeader 40000]), by decide +kernel⟩
def headersFollowEachOther_with_pathMessagesHaveNoTeid : Agree headersFollowEachOther pathMessagesHaveNoTeid := ⟨sentAs (gtpMessage 26 0 [16, 0, 0, 0, 7] (some 5) [udpPortHeader 40000]), by decide +kernel⟩
def headersFollowEachOther_with_unnumberedMessages : Agree headersFollowEachOther unnumberedMessages := ⟨sentAs (endMarkerMessage 7 [downlinkContainer 5]), by decide +kernel⟩
def indirectForwardingKeepsFlag_with_numbersIncrease : Agree indirectForwardingKeepsFlag numbersIncrease := ⟨{ kind := .sgw, relayed := true, received := some 7, given := some 7, sent := some 7, use := .indirectForwarding, procedure := .interRatHandover, inOrder := true, previous := some 6 }, by decide +kernel⟩
def indirectForwardingKeepsFlag_with_sendsTheNumberGiven : Agree indirectForwardingKeepsFlag sendsTheNumberGiven := ⟨{ kind := .sgw, relayed := true, received := some 7, given := some 7, sent := some 7, use := .indirectForwarding, procedure := .interRatHandover, inOrder := true, previous := some 6 }, by decide +kernel⟩
def individualDeliveryNotForBroadcast_with_mayUseUnicastForMbs : Agree individualDeliveryNotForBroadcast mayUseUnicastForMbs := ⟨⟨.mbUpf, .upf, false, some ⟨true, false⟩⟩, by decide +kernel⟩
def longNumberForForwarding_with_serviceClassSpareOctet : Agree longNumberForForwarding serviceClassSpareOctet := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def longNumberForForwarding_with_serviceClassValue : Agree longNumberForForwarding serviceClassValue := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def longNumberSpareBits_with_serviceClassSpareOctet : Agree longNumberSpareBits serviceClassSpareOctet := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def longNumberSpareBits_with_serviceClassValue : Agree longNumberSpareBits serviceClassValue := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def longNumberType_with_serviceClassSpareOctet : Agree longNumberType serviceClassSpareOctet := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def longNumberType_with_serviceClassValue : Agree longNumberType serviceClassValue := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def markerWithoutContextIgnored_with_mmeDiscardsMarkers : Agree markerWithoutContextIgnored mmeDiscardsMarkers := ⟨⟨.mme, 254, 7, some .s11u, false, true, true, false, some true, some true⟩, by decide +kernel⟩
def markerWithoutContextIgnored_with_unknownHeaderIsDiscarded : Agree markerWithoutContextIgnored unknownHeaderIsDiscarded := ⟨⟨.mme, 254, 7, some .s11u, false, true, true, false, some true, some true⟩, by decide +kernel⟩
def markerWithoutContextIgnored_with_unknownHeaderIsLogged : Agree markerWithoutContextIgnored unknownHeaderIsLogged := ⟨⟨.mme, 254, 7, some .s11u, false, true, true, false, some true, some true⟩, by decide +kernel⟩
def mayHaveOptionalFields_with_n3n9DelayFromUpf : Agree mayHaveOptionalFields n3n9DelayFromUpf := ⟨everyField 0, by decide +kernel⟩
def mayLeaveOutTheNumber_with_numbersIncrease : Agree mayLeaveOutTheNumber numbersIncrease := ⟨{ kind := .enb, relayed := true, received := some 7, given := some 7, withPdcpNumbers := true, use := .directForwarding, procedure := .x2Handover, inOrder := true, previous := some 6 }, by decide +kernel⟩
def mayLeaveOutTheNumber_with_sendsTheNumberGiven : Agree mayLeaveOutTheNumber sendsTheNumberGiven := ⟨{ kind := .enb, relayed := true, received := some 7, given := some 7, withPdcpNumbers := true, use := .directForwarding, procedure := .x2Handover, inOrder := true, previous := some 6 }, by decide +kernel⟩
def mayTellStartTime_with_statusSpareIsZero : Agree mayTellStartTime statusSpareIsZero := ⟨everyElement 2, by decide +kernel⟩
def mmeDiscardsMarkers_with_unknownHeaderIsDiscarded : Agree mmeDiscardsMarkers unknownHeaderIsDiscarded := ⟨⟨.mme, 254, 7, some .s11u, false, true, true, false, some true, some true⟩, by decide +kernel⟩
def mmeDiscardsMarkers_with_unknownHeaderIsLogged : Agree mmeDiscardsMarkers unknownHeaderIsLogged := ⟨⟨.mme, 254, 7, some .s11u, false, true, true, false, some true, some true⟩, by decide +kernel⟩
def n3n9DelayFromUpf_with_newFlagsOnlyIfNeeded : Agree n3n9DelayFromUpf newFlagsOnlyIfNeeded := ⟨everyField 0, by decide +kernel⟩
def n3n9DelayFromUpf_with_ppiForIpOnly : Agree n3n9DelayFromUpf ppiForIpOnly := ⟨everyField 0, by decide +kernel⟩
def n3n9DelayFromUpf_with_shouldReportCongestion : Agree n3n9DelayFromUpf shouldReportCongestion := ⟨everyField 1, by decide +kernel⟩
def n3n9DelayFromUpf_with_timeStampIsRepeated : Agree n3n9DelayFromUpf timeStampIsRepeated := ⟨everyField 0, by decide +kernel⟩
def newFlagsOnlyIfNeeded_with_ppiForIpOnly : Agree newFlagsOnlyIfNeeded ppiForIpOnly := ⟨everyField 0, by decide +kernel⟩
def noControlPlaneHeaders_with_numberedMessages : Agree noControlPlaneHeaders numberedMessages := ⟨sentAs (gtpMessage 26 0 [16, 0, 0, 0, 7] (some 5) [udpPortHeader 40000]), by decide +kernel⟩
def noControlPlaneHeaders_with_pathMessagesHaveNoTeid : Agree noControlPlaneHeaders pathMessagesHaveNoTeid := ⟨sentAs (gtpMessage 26 0 [16, 0, 0, 0, 7] (some 5) [udpPortHeader 40000]), by decide +kernel⟩
def noControlPlaneHeaders_with_unnumberedMessages : Agree noControlPlaneHeaders unnumberedMessages := ⟨sentAs (endMarkerMessage 7 [downlinkContainer 5]), by decide +kernel⟩
def notificationNumbersIgnored_with_unusedFieldsNotEvaluated : Agree notificationNumbersIgnored unusedFieldsNotEvaluated := ⟨⟨.sequenceNumber, 26, false, false, false⟩, by decide +kernel⟩
def numbersIncrease_with_relaysTheNumber : Agree numbersIncrease relaysTheNumber := ⟨{ kind := .sgw, relayed := true, received := some 7, given := some 7, sent := some 7, use := .indirectForwarding, procedure := .interRatHandover, inOrder := true, previous := some 6 }, by decide +kernel⟩
def numbersIncrease_with_shouldNotNumber : Agree numbersIncrease shouldNotNumber := ⟨{ kind := .upf, given := some 5, inOrder := true, previous := some 4 }, by decide +kernel⟩
def pdcpNumberSpareBits_with_serviceClassSpareOctet : Agree pdcpNumberSpareBits serviceClassSpareOctet := ⟨{ forwardedHeaders with headers := forwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def pdcpNumberSpareBits_with_serviceClassValue : Agree pdcpNumberSpareBits serviceClassValue := ⟨{ forwardedHeaders with headers := forwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def peerAddressLength_with_restartCounterIsZero : Agree peerAddressLength restartCounterIsZero := ⟨everyElement 2, by decide +kernel⟩
def peerAddressLength_with_statusSpareIsZero : Agree peerAddressLength statusSpareIsZero := ⟨everyElement 2, by decide +kernel⟩
def ppiForIpOnly_with_reportsOnlyIfRequested : Agree ppiForIpOnly reportsOnlyIfRequested := ⟨everyField 1, by decide +kernel⟩
def ppiForIpOnly_with_shouldReportCongestion : Agree ppiForIpOnly shouldReportCongestion := ⟨everyField 1, by decide +kernel⟩
def ppiForIpOnly_with_timeStampIsRepeated : Agree ppiForIpOnly timeStampIsRepeated := ⟨everyField 0, by decide +kernel⟩
def relaysTheNumber_with_sendsTheNumberGiven : Agree relaysTheNumber sendsTheNumberGiven := ⟨{ kind := .sgw, relayed := true, received := some 7, given := some 7, sent := some 7, use := .indirectForwarding, procedure := .interRatHandover, inOrder := true, previous := some 6 }, by decide +kernel⟩
def requestIsHeld_with_t3StartsWithRequest : Agree requestIsHeld t3StartsWithRequest := ⟨⟨1, false, some true, some true⟩, by decide +kernel⟩
def restartCounterIsZero_with_statusSpareIsZero : Agree restartCounterIsZero statusSpareIsZero := ⟨everyElement 2, by decide +kernel⟩
def sameQfiInBoth_with_serviceClassSpareOctet : Agree sameQfiInBoth serviceClassSpareOctet := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def sameQfiInBoth_with_serviceClassValue : Agree sameQfiInBoth serviceClassValue := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def sendsTheNumberGiven_with_shouldNotNumber : Agree sendsTheNumberGiven shouldNotNumber := ⟨{ kind := .upf, given := some 5, inOrder := true, previous := some 4 }, by decide +kernel⟩
def serviceClassSpareOctet_with_sessionContainerFirst : Agree serviceClassSpareOctet sessionContainerFirst := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def serviceClassSpareOctet_with_sessionContainerPresent : Agree serviceClassSpareOctet sessionContainerPresent := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def serviceClassSpareOctet_with_setContainerNext : Agree serviceClassSpareOctet setContainerNext := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def serviceClassSpareOctet_with_setContainerType : Agree serviceClassSpareOctet setContainerType := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def serviceClassValue_with_sessionContainerFirst : Agree serviceClassValue sessionContainerFirst := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def serviceClassValue_with_sessionContainerPresent : Agree serviceClassValue sessionContainerPresent := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def serviceClassValue_with_setContainerNext : Agree serviceClassValue setContainerNext := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def serviceClassValue_with_setContainerType : Agree serviceClassValue setContainerType := ⟨{ longForwardedHeaders with headers := longForwardedHeaders.headers ++ [⟨0x20, 1, [3, 0]⟩] }, by decide +kernel⟩
def statusSpareIsZero_with_timeStampIsStartTime : Agree statusSpareIsZero timeStampIsStartTime := ⟨everyElement 2, by decide +kernel⟩
def tunnelStatusIgnored_with_unknownHeaderIsDiscarded : Agree tunnelStatusIgnored unknownHeaderIsDiscarded := ⟨⟨.upf, 253, 7, some .n9, false, true, true, false, some true, some true⟩, by decide +kernel⟩
def tunnelStatusIgnored_with_unknownHeaderIsLogged : Agree tunnelStatusIgnored unknownHeaderIsLogged := ⟨⟨.upf, 253, 7, some .n9, false, true, true, false, some true, some true⟩, by decide +kernel⟩
def unknownHeaderIsDiscarded_with_unknownHeaderIsLogged : Agree unknownHeaderIsDiscarded unknownHeaderIsLogged := ⟨⟨.upf, 255, 7, some .n3, false, true, true, true, some true, some true⟩, by decide +kernel⟩
def unnumberedMessages_with_unusedFieldsAreZero : Agree unnumberedMessages unusedFieldsAreZero := ⟨sentAs (endMarkerMessage 7 [downlinkContainer 5]), by decide +kernel⟩
theorem asIn29060_or_innerFragmentationInterworks : Apart asIn29060 innerFragmentationInterworks := ⟨fun x h k => by simp at h k; grind⟩
theorem asIn29060_or_joinsAsTheRfcs : Apart asIn29060 joinsAsTheRfcs := ⟨fun x h k => by simp_all⟩
theorem asIn29060_or_ranTransportIsElsewhere : Apart asIn29060 ranTransportIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem asIn29060_or_restorationIsElsewhere : Apart asIn29060 restorationIsElsewhere := ⟨fun x h k => by simp at h k; grind⟩
theorem asIn29060_or_securityIsElsewhere : Apart asIn29060 securityIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem avoidsFragmentation_or_fragmentsForFirstLink : Apart avoidsFragmentation fragmentsForFirstLink := ⟨fun x h k => by simp at h k; grind⟩
theorem avoidsFragmentation_or_fragmentsForSmallestLink : Apart avoidsFragmentation fragmentsForSmallestLink := ⟨fun x h k => by simp at h k; grind⟩
theorem coLocatedMayActOnInner_or_mayLeaveTtl : Apart coLocatedMayActOnInner mayLeaveTtl := ⟨fun x h k => by simp_all⟩
theorem d1IgnoredWithoutDelay_or_frameSpareNotChecked : Apart d1IgnoredWithoutDelay frameSpareNotChecked := ⟨fun x h k => by simp_all⟩
theorem d1IgnoredWithoutDelay_or_ppiIsUsed : Apart d1IgnoredWithoutDelay ppiIsUsed := ⟨fun x h k => by simp_all⟩
theorem d1IgnoredWithoutDelay_or_qmpUsedIfConfigured : Apart d1IgnoredWithoutDelay qmpUsedIfConfigured := ⟨fun x h k => by simp_all⟩
theorem d1IgnoredWithoutDelay_or_rqiUsedIfConfigured : Apart d1IgnoredWithoutDelay rqiUsedIfConfigured := ⟨fun x h k => by simp_all⟩
theorem d1IgnoredWithoutDelay_or_sequenceUsedIfRedundant : Apart d1IgnoredWithoutDelay sequenceUsedIfRedundant := ⟨fun x h k => by simp_all⟩
theorem d1IgnoredWithoutDelay_or_upfUsesReports : Apart d1IgnoredWithoutDelay upfUsesReports := ⟨fun x h k => by simp_all⟩
theorem deliversInSequence_or_sgsnMayReorderForUtran : Apart deliversInSequence sgsnMayReorderForUtran := ⟨fun x h k => by simp_all⟩
theorem duplicateResponseDiscarded_or_strayResponseDiscarded : Apart duplicateResponseDiscarded strayResponseDiscarded := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_errorIndicationAddress : Apart echoIsAnswered errorIndicationAddress := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_errorIndicationMayGivePort : Apart echoIsAnswered errorIndicationMayGivePort := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_errorIndicationOnlyThen : Apart echoIsAnswered errorIndicationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_errorIndicationTarget : Apart echoIsAnswered errorIndicationTarget := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_errorIndicationTeid : Apart echoIsAnswered errorIndicationTeid := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_errorIsIndicated : Apart echoIsAnswered errorIsIndicated := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_notificationAddresses : Apart echoIsAnswered notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_notificationListsTheSupported : Apart echoIsAnswered notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_notificationOnlyThen : Apart echoIsAnswered notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_udpPortIsTheTriggers : Apart echoIsAnswered udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem echoIsAnswered_or_unknownHeaderIsNotified : Apart echoIsAnswered unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_errorIndicationAddress : Apart echoResponseAddresses errorIndicationAddress := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_errorIndicationMayGivePort : Apart echoResponseAddresses errorIndicationMayGivePort := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_errorIndicationOnlyThen : Apart echoResponseAddresses errorIndicationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_errorIndicationTarget : Apart echoResponseAddresses errorIndicationTarget := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_errorIndicationTeid : Apart echoResponseAddresses errorIndicationTeid := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_errorIsIndicated : Apart echoResponseAddresses errorIsIndicated := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_notificationAddresses : Apart echoResponseAddresses notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_notificationListsTheSupported : Apart echoResponseAddresses notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_notificationOnlyThen : Apart echoResponseAddresses notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_udpPortIsTheTriggers : Apart echoResponseAddresses udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem echoResponseAddresses_or_unknownHeaderIsNotified : Apart echoResponseAddresses unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_errorIndicationAddress : Apart echoResponseOnlyThen errorIndicationAddress := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_errorIndicationMayGivePort : Apart echoResponseOnlyThen errorIndicationMayGivePort := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_errorIndicationOnlyThen : Apart echoResponseOnlyThen errorIndicationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_errorIndicationTarget : Apart echoResponseOnlyThen errorIndicationTarget := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_errorIndicationTeid : Apart echoResponseOnlyThen errorIndicationTeid := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_errorIsIndicated : Apart echoResponseOnlyThen errorIsIndicated := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_notificationAddresses : Apart echoResponseOnlyThen notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_notificationListsTheSupported : Apart echoResponseOnlyThen notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_notificationOnlyThen : Apart echoResponseOnlyThen notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_udpPortIsTheTriggers : Apart echoResponseOnlyThen udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem echoResponseOnlyThen_or_unknownHeaderIsNotified : Apart echoResponseOnlyThen unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_errorIndicationAddress : Apart echoResponsePorts errorIndicationAddress := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_errorIndicationMayGivePort : Apart echoResponsePorts errorIndicationMayGivePort := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_errorIndicationOnlyThen : Apart echoResponsePorts errorIndicationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_errorIndicationTarget : Apart echoResponsePorts errorIndicationTarget := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_errorIndicationTeid : Apart echoResponsePorts errorIndicationTeid := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_errorIsIndicated : Apart echoResponsePorts errorIsIndicated := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_notificationAddresses : Apart echoResponsePorts notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_notificationListsTheSupported : Apart echoResponsePorts notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_notificationOnlyThen : Apart echoResponsePorts notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_udpPortIsTheTriggers : Apart echoResponsePorts udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem echoResponsePorts_or_unknownHeaderIsNotified : Apart echoResponsePorts unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem errorIndicationAddress_or_notificationAddresses : Apart errorIndicationAddress notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem errorIndicationAddress_or_notificationListsTheSupported : Apart errorIndicationAddress notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem errorIndicationAddress_or_notificationOnlyThen : Apart errorIndicationAddress notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem errorIndicationAddress_or_responseCopiesSequence : Apart errorIndicationAddress responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem errorIndicationAddress_or_unknownHeaderIsNotified : Apart errorIndicationAddress unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem errorIndicationMayGivePort_or_notificationAddresses : Apart errorIndicationMayGivePort notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem errorIndicationMayGivePort_or_notificationListsTheSupported : Apart errorIndicationMayGivePort notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem errorIndicationMayGivePort_or_notificationOnlyThen : Apart errorIndicationMayGivePort notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem errorIndicationMayGivePort_or_responseCopiesSequence : Apart errorIndicationMayGivePort responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem errorIndicationMayGivePort_or_unknownHeaderIsNotified : Apart errorIndicationMayGivePort unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem errorIndicationOnlyThen_or_notificationAddresses : Apart errorIndicationOnlyThen notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem errorIndicationOnlyThen_or_notificationListsTheSupported : Apart errorIndicationOnlyThen notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem errorIndicationOnlyThen_or_notificationOnlyThen : Apart errorIndicationOnlyThen notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem errorIndicationOnlyThen_or_responseCopiesSequence : Apart errorIndicationOnlyThen responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem errorIndicationOnlyThen_or_unknownHeaderIsNotified : Apart errorIndicationOnlyThen unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTarget_or_notificationAddresses : Apart errorIndicationTarget notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTarget_or_notificationListsTheSupported : Apart errorIndicationTarget notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTarget_or_notificationOnlyThen : Apart errorIndicationTarget notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTarget_or_responseCopiesSequence : Apart errorIndicationTarget responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTarget_or_unknownHeaderIsNotified : Apart errorIndicationTarget unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTeid_or_notificationAddresses : Apart errorIndicationTeid notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTeid_or_notificationListsTheSupported : Apart errorIndicationTeid notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTeid_or_notificationOnlyThen : Apart errorIndicationTeid notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTeid_or_responseCopiesSequence : Apart errorIndicationTeid responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem errorIndicationTeid_or_unknownHeaderIsNotified : Apart errorIndicationTeid unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem errorIsIndicated_or_notificationAddresses : Apart errorIsIndicated notificationAddresses := ⟨fun x h k => by simp_all⟩
theorem errorIsIndicated_or_notificationListsTheSupported : Apart errorIsIndicated notificationListsTheSupported := ⟨fun x h k => by simp_all⟩
theorem errorIsIndicated_or_notificationOnlyThen : Apart errorIsIndicated notificationOnlyThen := ⟨fun x h k => by simp_all⟩
theorem errorIsIndicated_or_responseCopiesSequence : Apart errorIsIndicated responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem errorIsIndicated_or_unknownHeaderIsNotified : Apart errorIsIndicated unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem forwardingMarkerHasQfi_or_transferMarkerHasNoQfi : Apart forwardingMarkerHasQfi transferMarkerHasNoQfi := ⟨fun x h k => by simp_all⟩
theorem forwardingNeedsSupport_or_noTunnelBetweenGateways : Apart forwardingNeedsSupport noTunnelBetweenGateways := ⟨fun x h k => by simp at h k; grind⟩
theorem forwardingNeedsSupport_or_sgwToSgwOnlyThen : Apart forwardingNeedsSupport sgwToSgwOnlyThen := ⟨fun x h k => by simp_all⟩
theorem frameRqi_or_reportsOnlyIfRequested : Apart frameRqi reportsOnlyIfRequested := ⟨fun x h k => by simp_all [SessionFrame.uplink, SessionFrame.downlink]⟩
theorem frameRqi_or_shouldReportCongestion : Apart frameRqi shouldReportCongestion := ⟨fun x h k => by simp_all [SessionFrame.uplink, SessionFrame.downlink]⟩
theorem frameSpareNotChecked_or_ppiIsUsed : Apart frameSpareNotChecked ppiIsUsed := ⟨fun x h k => by simp_all⟩
theorem frameSpareNotChecked_or_qmpUsedIfConfigured : Apart frameSpareNotChecked qmpUsedIfConfigured := ⟨fun x h k => by simp_all⟩
theorem frameSpareNotChecked_or_rqiUsedIfConfigured : Apart frameSpareNotChecked rqiUsedIfConfigured := ⟨fun x h k => by simp_all⟩
theorem frameSpareNotChecked_or_sequenceUsedIfRedundant : Apart frameSpareNotChecked sequenceUsedIfRedundant := ⟨fun x h k => by simp_all⟩
theorem frameSpareNotChecked_or_upfUsesReports : Apart frameSpareNotChecked upfUsesReports := ⟨fun x h k => by simp at h k; grind⟩
theorem ggsnMayGenerateNumbers_or_givesNumbersInOrder : Apart ggsnMayGenerateNumbers givesNumbersInOrder := ⟨fun x h k => by simp_all⟩
theorem ggsnMayGenerateNumbers_or_indirectForwardingKeepsFlag : Apart ggsnMayGenerateNumbers indirectForwardingKeepsFlag := ⟨fun x h k => by simp [GpduNumbering.betweenRats] at h k; simp_all⟩
theorem ggsnMayGenerateNumbers_or_mayLeaveOutTheNumber : Apart ggsnMayGenerateNumbers mayLeaveOutTheNumber := ⟨fun x h k => by simp [GpduNumbering.betweenRats, GpduNumbering.withPdcpToTarget] at h k; simp_all⟩
theorem ggsnMayGenerateNumbers_or_relaysTheNumber : Apart ggsnMayGenerateNumbers relaysTheNumber := ⟨fun x h k => by simp_all⟩
theorem ggsnMayGenerateNumbers_or_sendsTheNumberGiven : Apart ggsnMayGenerateNumbers sendsTheNumberGiven := ⟨fun x h k => by simp_all⟩
theorem ggsnMayGenerateNumbers_or_shouldNotNumber : Apart ggsnMayGenerateNumbers shouldNotNumber := ⟨fun x h k => by simp [GtpNodeKind.numbersOptional] at h k; simp_all⟩
theorem ggsnNeedNotNotify_or_notifiesTheNumber : Apart ggsnNeedNotNotify notifiesTheNumber := ⟨fun x h k => by simp_all⟩
theorem ggsnNeedNotNotify_or_sgsnMayReorderForUtran : Apart ggsnNeedNotNotify sgsnMayReorderForUtran := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_noFallback : Apart ggsnTakesGivenNumbers noFallback := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_shouldRemoveFutureExtension : Apart ggsnTakesGivenNumbers shouldRemoveFutureExtension := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_shouldSupportIpv6 : Apart ggsnTakesGivenNumbers shouldSupportIpv6 := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_supportsFragmentationOnNg : Apart ggsnTakesGivenNumbers supportsFragmentationOnNg := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_supportsGtpuOnNg : Apart ggsnTakesGivenNumbers supportsGtpuOnNg := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_supportsIpv4AndUdp : Apart ggsnTakesGivenNumbers supportsIpv4AndUdp := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_supportsMarkingOnNg : Apart ggsnTakesGivenNumbers supportsMarkingOnNg := ⟨fun x h k => by simp_all⟩
theorem ggsnTakesGivenNumbers_or_supportsSessionProtocol : Apart ggsnTakesGivenNumbers supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem givesNumbersInOrder_or_indirectForwardingKeepsFlag : Apart givesNumbersInOrder indirectForwardingKeepsFlag := ⟨fun x h k => by simp [GpduNumbering.betweenRats] at h k; simp_all⟩
theorem givesNumbersInOrder_or_mayLeaveOutTheNumber : Apart givesNumbersInOrder mayLeaveOutTheNumber := ⟨fun x h k => by simp [GpduNumbering.betweenRats, GpduNumbering.withPdcpToTarget] at h k; simp_all⟩
theorem givesNumbersInOrder_or_relaysTheNumber : Apart givesNumbersInOrder relaysTheNumber := ⟨fun x h k => by simp_all⟩
theorem gpduAfterMarkerMayGo_or_markerWithoutContextIgnored : Apart gpduAfterMarkerMayGo markerWithoutContextIgnored := ⟨fun x h k => by simp_all⟩
theorem gpduAfterMarkerMayGo_or_mmeDiscardsMarkers : Apart gpduAfterMarkerMayGo mmeDiscardsMarkers := ⟨fun x h k => by simp_all⟩
theorem gpduAfterMarkerMayGo_or_tunnelStatusIgnored : Apart gpduAfterMarkerMayGo tunnelStatusIgnored := ⟨fun x h k => by simp_all⟩
theorem gpduHasATpdu_or_gpduMayBeEmpty : Apart gpduHasATpdu gpduMayBeEmpty := ⟨fun x h k => by simp at h k; grind⟩
theorem gpduWithoutContextDiscarded_or_markerWithoutContextIgnored : Apart gpduWithoutContextDiscarded markerWithoutContextIgnored := ⟨fun x h k => by simp_all⟩
theorem gpduWithoutContextDiscarded_or_mmeDiscardsMarkers : Apart gpduWithoutContextDiscarded mmeDiscardsMarkers := ⟨fun x h k => by simp_all⟩
theorem gpduWithoutContextDiscarded_or_tunnelStatusIgnored : Apart gpduWithoutContextDiscarded tunnelStatusIgnored := ⟨fun x h k => by simp_all⟩
theorem indirectForwardingKeepsFlag_or_mayLeaveOutTheNumber : Apart indirectForwardingKeepsFlag mayLeaveOutTheNumber := ⟨fun x h k => by have h1 := h.1; have k1 := k.1; simp [GpduNumbering.withPdcpToTarget, h1] at k1⟩
theorem indirectForwardingKeepsFlag_or_shouldNotNumber : Apart indirectForwardingKeepsFlag shouldNotNumber := ⟨fun x h k => by simp_all⟩
theorem innerFragmentationInterworks_or_joinsAsTheRfcs : Apart innerFragmentationInterworks joinsAsTheRfcs := ⟨fun x h k => by simp_all⟩
theorem innerFragmentationInterworks_or_ranTransportIsElsewhere : Apart innerFragmentationInterworks ranTransportIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem innerFragmentationInterworks_or_restorationIsElsewhere : Apart innerFragmentationInterworks restorationIsElsewhere := ⟨fun x h k => by simp at h k; grind⟩
theorem innerFragmentationInterworks_or_securityIsElsewhere : Apart innerFragmentationInterworks securityIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem joinsAsTheRfcs_or_ranTransportIsElsewhere : Apart joinsAsTheRfcs ranTransportIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem joinsAsTheRfcs_or_restorationIsElsewhere : Apart joinsAsTheRfcs restorationIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem joinsAsTheRfcs_or_securityIsElsewhere : Apart joinsAsTheRfcs securityIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem markerWithoutContextIgnored_or_tunnelStatusIgnored : Apart markerWithoutContextIgnored tunnelStatusIgnored := ⟨fun x h k => by simp_all⟩
theorem markingCanBeConfigured_or_timersCanBeConfigured : Apart markingCanBeConfigured timersCanBeConfigured := ⟨fun x h k => by simp_all⟩
theorem mayForwardBetween_or_noTunnelBetweenGateways : Apart mayForwardBetween noTunnelBetweenGateways := ⟨fun x h k => by have : ∀ d p, forwardingProcedures .pgw p d = [] ∧ forwardingProcedures .ggsn p d = [] := by { intro d p; cases d <;> cases p <;> decide }; simp at k; rcases k with k | k <;> simp_all⟩
theorem mayLeaveOutTheNumber_or_relaysTheNumber : Apart mayLeaveOutTheNumber relaysTheNumber := ⟨fun x h k => by simp_all⟩
theorem mayLeaveOutTheNumber_or_shouldNotNumber : Apart mayLeaveOutTheNumber shouldNotNumber := ⟨fun x h k => by simp_all⟩
theorem mayTryAgain_or_shouldNotInsist : Apart mayTryAgain shouldNotInsist := ⟨fun x h k => by simp_all⟩
theorem mayUseMulticast_or_mayUseUnicastForMbs : Apart mayUseMulticast mayUseUnicastForMbs := ⟨fun x h k => by simp_all⟩
theorem mmeDiscardsMarkers_or_tunnelStatusIgnored : Apart mmeDiscardsMarkers tunnelStatusIgnored := ⟨fun x h k => by simp_all⟩
theorem noFallback_or_shouldRemoveFutureExtension : Apart noFallback shouldRemoveFutureExtension := ⟨fun x h k => by simp_all⟩
theorem noFallback_or_shouldSupportIpv6 : Apart noFallback shouldSupportIpv6 := ⟨fun x h k => by simp_all⟩
theorem noFallback_or_supportsFragmentationOnNg : Apart noFallback supportsFragmentationOnNg := ⟨fun x h k => by simp_all⟩
theorem noFallback_or_supportsGtpuOnNg : Apart noFallback supportsGtpuOnNg := ⟨fun x h k => by simp_all⟩
theorem noFallback_or_supportsIpv4AndUdp : Apart noFallback supportsIpv4AndUdp := ⟨fun x h k => by simp_all⟩
theorem noFallback_or_supportsMarkingOnNg : Apart noFallback supportsMarkingOnNg := ⟨fun x h k => by simp_all⟩
theorem noFallback_or_supportsSessionProtocol : Apart noFallback supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem noTunnelBetweenGateways_or_sgwToSgwOnlyThen : Apart noTunnelBetweenGateways sgwToSgwOnlyThen := ⟨fun x h k => by simp_all⟩
theorem notificationAddresses_or_responseCopiesSequence : Apart notificationAddresses responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem notificationAddresses_or_udpPortIsTheTriggers : Apart notificationAddresses udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem notificationListsTheSupported_or_responseCopiesSequence : Apart notificationListsTheSupported responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem notificationListsTheSupported_or_udpPortIsTheTriggers : Apart notificationListsTheSupported udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem notificationNumbersIgnored_or_readsPastUnknownHeaders : Apart notificationNumbersIgnored readsPastUnknownHeaders := ⟨fun x h k => by simp_all⟩
theorem notificationNumbersIgnored_or_restartCounterIgnored : Apart notificationNumbersIgnored restartCounterIgnored := ⟨fun x h k => by simp_all⟩
theorem notificationNumbersIgnored_or_spareNotEvaluated : Apart notificationNumbersIgnored spareNotEvaluated := ⟨fun x h k => by simp_all⟩
theorem notificationNumbersIgnored_or_usedFieldsInterpreted : Apart notificationNumbersIgnored usedFieldsInterpreted := ⟨fun x h k => by simp_all⟩
theorem notificationOnlyThen_or_responseCopiesSequence : Apart notificationOnlyThen responseCopiesSequence := ⟨fun x h k => by simp_all⟩
theorem notificationOnlyThen_or_udpPortIsTheTriggers : Apart notificationOnlyThen udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem numberedMessages_or_unnumberedMessages : Apart numberedMessages unnumberedMessages := ⟨fun x h k => by simp at h k; omega⟩
theorem pathMessagesHaveNoTeid_or_unnumberedMessages : Apart pathMessagesHaveNoTeid unnumberedMessages := ⟨fun x h k => by simp at h k; omega⟩
theorem ppiIsUsed_or_qmpUsedIfConfigured : Apart ppiIsUsed qmpUsedIfConfigured := ⟨fun x h k => by simp_all⟩
theorem ppiIsUsed_or_rqiUsedIfConfigured : Apart ppiIsUsed rqiUsedIfConfigured := ⟨fun x h k => by simp_all⟩
theorem ppiIsUsed_or_sequenceUsedIfRedundant : Apart ppiIsUsed sequenceUsedIfRedundant := ⟨fun x h k => by simp_all⟩
theorem ppiIsUsed_or_upfUsesReports : Apart ppiIsUsed upfUsesReports := ⟨fun x h k => by simp_all⟩
theorem qmpUsedIfConfigured_or_rqiUsedIfConfigured : Apart qmpUsedIfConfigured rqiUsedIfConfigured := ⟨fun x h k => by simp_all⟩
theorem qmpUsedIfConfigured_or_sequenceUsedIfRedundant : Apart qmpUsedIfConfigured sequenceUsedIfRedundant := ⟨fun x h k => by simp_all⟩
theorem qmpUsedIfConfigured_or_upfUsesReports : Apart qmpUsedIfConfigured upfUsesReports := ⟨fun x h k => by simp_all⟩
theorem ranTransportIsElsewhere_or_restorationIsElsewhere : Apart ranTransportIsElsewhere restorationIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem ranTransportIsElsewhere_or_securityIsElsewhere : Apart ranTransportIsElsewhere securityIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem readsPastUnknownHeaders_or_restartCounterIgnored : Apart readsPastUnknownHeaders restartCounterIgnored := ⟨fun x h k => by simp_all⟩
theorem readsPastUnknownHeaders_or_spareNotEvaluated : Apart readsPastUnknownHeaders spareNotEvaluated := ⟨fun x h k => by simp_all⟩
theorem readsPastUnknownHeaders_or_unusedFieldsNotEvaluated : Apart readsPastUnknownHeaders unusedFieldsNotEvaluated := ⟨fun x h k => by simp_all⟩
theorem relaysTheNumber_or_shouldNotNumber : Apart relaysTheNumber shouldNotNumber := ⟨fun x h k => by simp_all⟩
theorem responseCopiesSequence_or_udpPortIsTheTriggers : Apart responseCopiesSequence udpPortIsTheTriggers := ⟨fun x h k => by simp_all⟩
theorem responseCopiesSequence_or_unknownHeaderIsNotified : Apart responseCopiesSequence unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem restartCounterIgnored_or_spareNotEvaluated : Apart restartCounterIgnored spareNotEvaluated := ⟨fun x h k => by simp_all⟩
theorem restartCounterIgnored_or_unusedFieldsNotEvaluated : Apart restartCounterIgnored unusedFieldsNotEvaluated := ⟨fun x h k => by simp_all⟩
theorem restartCounterIgnored_or_usedFieldsInterpreted : Apart restartCounterIgnored usedFieldsInterpreted := ⟨fun x h k => by simp_all⟩
theorem restorationIsElsewhere_or_securityIsElsewhere : Apart restorationIsElsewhere securityIsElsewhere := ⟨fun x h k => by simp_all⟩
theorem rqiUsedIfConfigured_or_sequenceUsedIfRedundant : Apart rqiUsedIfConfigured sequenceUsedIfRedundant := ⟨fun x h k => by simp_all⟩
theorem rqiUsedIfConfigured_or_upfUsesReports : Apart rqiUsedIfConfigured upfUsesReports := ⟨fun x h k => by simp_all⟩
theorem sequenceUsedIfRedundant_or_upfUsesReports : Apart sequenceUsedIfRedundant upfUsesReports := ⟨fun x h k => by simp_all⟩
theorem shouldRemoveFutureExtension_or_shouldSupportIpv6 : Apart shouldRemoveFutureExtension shouldSupportIpv6 := ⟨fun x h k => by simp_all⟩
theorem shouldRemoveFutureExtension_or_supportsFragmentationOnNg : Apart shouldRemoveFutureExtension supportsFragmentationOnNg := ⟨fun x h k => by simp_all⟩
theorem shouldRemoveFutureExtension_or_supportsGtpuOnNg : Apart shouldRemoveFutureExtension supportsGtpuOnNg := ⟨fun x h k => by simp_all⟩
theorem shouldRemoveFutureExtension_or_supportsIpv4AndUdp : Apart shouldRemoveFutureExtension supportsIpv4AndUdp := ⟨fun x h k => by simp_all⟩
theorem shouldRemoveFutureExtension_or_supportsMarkingOnNg : Apart shouldRemoveFutureExtension supportsMarkingOnNg := ⟨fun x h k => by simp_all⟩
theorem shouldRemoveFutureExtension_or_supportsSessionProtocol : Apart shouldRemoveFutureExtension supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem shouldSupportIpv6_or_supportsFragmentationOnNg : Apart shouldSupportIpv6 supportsFragmentationOnNg := ⟨fun x h k => by simp_all⟩
theorem shouldSupportIpv6_or_supportsGtpuOnNg : Apart shouldSupportIpv6 supportsGtpuOnNg := ⟨fun x h k => by simp_all⟩
theorem shouldSupportIpv6_or_supportsIpv4AndUdp : Apart shouldSupportIpv6 supportsIpv4AndUdp := ⟨fun x h k => by simp_all⟩
theorem shouldSupportIpv6_or_supportsMarkingOnNg : Apart shouldSupportIpv6 supportsMarkingOnNg := ⟨fun x h k => by simp_all⟩
theorem shouldSupportIpv6_or_supportsSessionProtocol : Apart shouldSupportIpv6 supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem spareNotEvaluated_or_unusedFieldsNotEvaluated : Apart spareNotEvaluated unusedFieldsNotEvaluated := ⟨fun x h k => by simp at h k; grind⟩
theorem spareNotEvaluated_or_usedFieldsInterpreted : Apart spareNotEvaluated usedFieldsInterpreted := ⟨fun x h k => by simp at h k; grind⟩
theorem supportsFragmentationOnNg_or_supportsGtpuOnNg : Apart supportsFragmentationOnNg supportsGtpuOnNg := ⟨fun x h k => by simp_all⟩
theorem supportsFragmentationOnNg_or_supportsIpv4AndUdp : Apart supportsFragmentationOnNg supportsIpv4AndUdp := ⟨fun x h k => by simp at h k; grind⟩
theorem supportsFragmentationOnNg_or_supportsMarkingOnNg : Apart supportsFragmentationOnNg supportsMarkingOnNg := ⟨fun x h k => by simp_all⟩
theorem supportsFragmentationOnNg_or_supportsSessionProtocol : Apart supportsFragmentationOnNg supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem supportsGtpuOnNg_or_supportsIpv4AndUdp : Apart supportsGtpuOnNg supportsIpv4AndUdp := ⟨fun x h k => by simp_all⟩
theorem supportsGtpuOnNg_or_supportsMarkingOnNg : Apart supportsGtpuOnNg supportsMarkingOnNg := ⟨fun x h k => by simp_all⟩
theorem supportsGtpuOnNg_or_supportsSessionProtocol : Apart supportsGtpuOnNg supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem supportsIpv4AndUdp_or_supportsMarkingOnNg : Apart supportsIpv4AndUdp supportsMarkingOnNg := ⟨fun x h k => by simp_all⟩
theorem supportsIpv4AndUdp_or_supportsSessionProtocol : Apart supportsIpv4AndUdp supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem supportsMarkingOnNg_or_supportsSessionProtocol : Apart supportsMarkingOnNg supportsSessionProtocol := ⟨fun x h k => by simp_all⟩
theorem udpPortIsTheTriggers_or_unknownHeaderIsNotified : Apart udpPortIsTheTriggers unknownHeaderIsNotified := ⟨fun x h k => by simp_all⟩
theorem unknownHeadersDropped_or_unknownHeadersForwarded : Apart unknownHeadersDropped unknownHeadersForwarded := ⟨fun x h k => by simp_all⟩
theorem unusedFieldsNotEvaluated_or_usedFieldsInterpreted : Apart unusedFieldsNotEvaluated usedFieldsInterpreted := ⟨fun x h k => by simp_all⟩
def d1IsIndicated_with_mayReportN3n9Delay : Agree d1IsIndicated mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def frameBurst_with_mayReportBitrate : Agree frameBurst mayReportBitrate := ⟨everyField 1, by decide +kernel⟩
def frameBurst_with_mayReportDelays : Agree frameBurst mayReportDelays := ⟨everyField 1, by decide +kernel⟩
def frameBurst_with_mayReportN3n9Delay : Agree frameBurst mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def frameLoads_with_mayReportN3n9Delay : Agree frameLoads mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def framePpi_with_mayReportBitrate : Agree framePpi mayReportBitrate := ⟨everyField 1, by decide +kernel⟩
def framePpi_with_mayReportDelays : Agree framePpi mayReportDelays := ⟨everyField 1, by decide +kernel⟩
def framePpi_with_mayReportN3n9Delay : Agree framePpi mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
theorem frameRqi_or_mayReportBitrate : Apart frameRqi mayReportBitrate := ⟨fun x h k => by simp_all [SessionFrame.uplink, SessionFrame.downlink]⟩
theorem frameRqi_or_mayReportDelays : Apart frameRqi mayReportDelays := ⟨fun x h k => by simp_all [SessionFrame.uplink, SessionFrame.downlink]⟩
theorem frameRqi_or_mayReportN3n9Delay : Apart frameRqi mayReportN3n9Delay := ⟨fun x h k => by simp_all [SessionFrame.uplink, SessionFrame.downlink]⟩
def frameSequenceNumbers_with_mayReportN3n9Delay : Agree frameSequenceNumbers mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def frameTimes_with_mayReportN3n9Delay : Agree frameTimes mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
theorem frameTypeForDirection_or_mayReportN3n9Delay : Apart frameTypeForDirection mayReportN3n9Delay := ⟨fun x h k => by obtain ⟨kind, peer, use, _, _, _, _, _⟩ := x; cases kind <;> cases peer <;> simp_all [frameTypeFor, GtpNodeKind.isNgRan, GtpNodeKind.isUpf] <;> grind⟩
def frameValuesInRange_with_mayReportN3n9Delay : Agree frameValuesInRange mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def longNumberForForwarding_with_pdcpNumberSpareBits : Agree longNumberForForwarding pdcpNumberSpareBits := ⟨bothPdcpNumbers, by decide +kernel⟩
def longNumberSpareBits_with_pdcpNumberSpareBits : Agree longNumberSpareBits pdcpNumberSpareBits := ⟨bothPdcpNumbers, by decide +kernel⟩
def longNumberType_with_pdcpNumberSpareBits : Agree longNumberType pdcpNumberSpareBits := ⟨bothPdcpNumbers, by decide +kernel⟩
def mayHaveOptionalFields_with_mayReportN3n9Delay : Agree mayHaveOptionalFields mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def mayReportBitrate_with_mayReportN3n9Delay : Agree mayReportBitrate mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def mayReportBitrate_with_n3n9DelayFromUpf : Agree mayReportBitrate n3n9DelayFromUpf := ⟨everyField 1, by decide +kernel⟩
def mayReportBitrate_with_ppiForIpOnly : Agree mayReportBitrate ppiForIpOnly := ⟨everyField 1, by decide +kernel⟩
def mayReportDelays_with_mayReportN3n9Delay : Agree mayReportDelays mayReportN3n9Delay := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def mayReportDelays_with_n3n9DelayFromUpf : Agree mayReportDelays n3n9DelayFromUpf := ⟨everyField 1, by decide +kernel⟩
def mayReportDelays_with_ppiForIpOnly : Agree mayReportDelays ppiForIpOnly := ⟨everyField 1, by decide +kernel⟩
def mayReportN3n9Delay_with_newFlagsOnlyIfNeeded : Agree mayReportN3n9Delay newFlagsOnlyIfNeeded := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def mayReportN3n9Delay_with_ppiForIpOnly : Agree mayReportN3n9Delay ppiForIpOnly := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def mayReportN3n9Delay_with_shouldReportCongestion : Agree mayReportN3n9Delay shouldReportCongestion := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩
def mayReportN3n9Delay_with_timeStampIsRepeated : Agree mayReportN3n9Delay timeStampIsRepeated := ⟨{ everyField 1 with peerKind := some .upf }, by decide +kernel⟩

end FiveG.Gtpu
