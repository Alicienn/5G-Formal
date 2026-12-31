import FiveG.NrRlc.Handling
import FiveG.NrRlc.Transparent
import FiveG.NrRlc.Unacknowledged
import FiveG.NrRlc.AcknowledgedSending
import FiveG.NrRlc.AcknowledgedReceiving
import FiveG.NrRlc.Reporting
import FiveG.NrRlc.Establishment
import FiveG.NrRlc.Limits
import FiveG.NrRlc.Exclusions

/-! The subjects of NR RLC (38.322), each with a course of events where all its rules are at work. -/
namespace FiveG.NrRlc

/-- Two RLC SDUs go through CCCH in transparent mode. -/
def tmTransferScenario : List Event :=
  course 1 "gNB CCCH" [.configured { kind := .tmTransmitting, channel := .ccch }, .sduFromAbove 1 [1, 2, 3], .throughRlcChannel 1, .constructs 1 [1, 2, 3], .sduFromAbove 2 [4, 5], .throughRlcChannel 1,
    .constructs 2 [4, 5], .opportunity 3, .submits [1, 2, 3], .opportunity 2, .submits [4, 5]]
  ++ course 21 "UE CCCH" [.configured { kind := .tmReceiving, channel := .ccch }, .receives [1, 2, 3], .delivers [1, 2, 3], .receives [4, 5], .delivers [4, 5]]

def tmTransfer : Subject where
  title := "NR RLC: transfer in transparent mode"
  members := [⟨tmNotSegmented.watch⟩, ⟨tmWithoutHeader.watch⟩, ⟨tmUnmodified.watch⟩, ⟨tmOneSdu.watch⟩, ⟨tmDeliversPdu.watch⟩, ⟨tmDeliversUnmodified.watch⟩, ⟨deliversOnlyWhole.watch⟩,
    ⟨tmChannels.watch⟩, ⟨dataFieldSize.watch⟩, ⟨dataInArrivalOrder.watch⟩, ⟨submitsOnlyWhenNotified.watch⟩, ⟨constructsWithoutWaiting.watch⟩, ⟨oneRlcChannel.watch⟩]
  scenario := tmTransferScenario
  together := Or.inr (by decide +kernel)

/-- One RLC SDU is sent whole, one in three segments, one is discarded before. -/
def umSendingScenario : List Event :=
  course 1 "UE DRB1" [.configured { kind := .umTransmitting, channel := .dtch, sendBits := 6 }, .maintains [.txNext], .initially .txNext 0,
    .sduFromAbove 1 [1, 2, 3], .throughRlcChannel 1, .constructs 1 [0, 1, 2, 3], .sduFromAbove 2 [4, 5, 6, 7, 8, 9], .throughRlcChannel 1, .sduFromAbove 3 [10], .keepsSdu 1 true, .discardAsked 3, .keepsSdu 3 false,
    .opportunity 9, .submits (umdPdu 6 .whole 0 0 [1, 2, 3]), .throughLogicalChannel 4, .submits (umdPdu 6 .firstSegment 0 0 [4, 5]), .throughLogicalChannel 4, .has .txNext 0,
    .opportunity 5, .submits (umdPdu 6 .middleSegment 0 2 [6]), .has .txNext 0, .opportunity 20, .submits (umdPdu 6 .lastSegment 0 3 [7, 8, 9]), .throughLogicalChannel 4, .has .txNext 1]

def umSending : Subject where
  title := "NR RLC: sending in unacknowledged mode"
  members := [⟨umdCompleteHeader.watch⟩, ⟨umdFirstSegmentHeader.watch⟩, ⟨umdLaterSegmentHeader.watch⟩, ⟨siTellsSegment.watch⟩, ⟨soTellsPosition.watch⟩,
    ⟨dataReservedZero.watch⟩, ⟨dataIsOneSduOrSegment.watch⟩, ⟨dataFieldSize.watch⟩, ⟨dataInArrivalOrder.watch⟩, ⟨umdSnIsNext.watch⟩, ⟨umIncrementsNext.watch⟩,
    ⟨umFitsOpportunity.watch⟩, ⟨maySegment.watch⟩, ⟨segmentsOnlyIfNeeded.watch⟩, ⟨discardsUnsubmitted.watch⟩, ⟨umSnLength.watch⟩, ⟨umChannels.watch⟩, ⟨umVariableRange.watch⟩,
    ⟨maintainsVariables.watch⟩, ⟨functionsNotInTm.watch⟩, ⟨submitsOnlyWhenNotified.watch⟩, ⟨constructsWithoutWaiting.watch⟩, ⟨oneRlcChannel.watch⟩,
    ⟨oneLogicalChannel.watch⟩, ⟨variablesKept.watch⟩, ⟨keepsSdusToSend.watch⟩]
  scenario := umSendingScenario
  together := Or.inr (by decide +kernel)

/-- With SNs of 6 bits: SDUs reassembled out of order, a duplicate, an expiry of t-Reassembly, and a jump that moves the reassembly window. -/
def umReceivingSideScenario : List Event :=
  course 1 "UE DRB1" [.configured { kind := .umReceiving, channel := .dtch, receiveBits := 6 }, .maintains [.rxNextReassembly, .rxTimerTrigger, .rxNextHighest], .usesWindowSize .reassembly 32,
    .receives (umdPdu 6 .whole 0 0 [1, 2]), .delivers [1, 2],
    .receives (umdPdu 6 .firstSegment 0 0 [4, 5]), .places, .has .rxNextHighest 1, .takesAsInside .reassembly 0 true, .takesAsInside .reassembly 1 false,
    .receives (umdPdu 6 .lastSegment 2 1 [9]), .places, .has .rxNextHighest 3, .starts .reassembly, .has .rxTimerTrigger 3,
    .receives (umdPdu 6 .lastSegment 0 2 [6]), .places, .delivers [4, 5, 6], .has .rxNextReassembly 1, .runs .reassembly true,
    .receives (umdPdu 6 .firstSegment 1 0 [7]), .places, .has .rxNextHighest 3, .receives (umdPdu 6 .lastSegment 1 1 [8]), .delivers [7, 8], .has .rxNextReassembly 2,
    .receives (umdPdu 6 .firstSegment 2 0 [3]), .delivers [3, 9], .has .rxNextReassembly 3, .stops .reassembly,
    .receives (umdPdu 6 .lastSegment 1 1 [8]), .discards,
    .receives (umdPdu 6 .lastSegment 5 1 [1]), .places, .has .rxNextHighest 6, .starts .reassembly, .has .rxTimerTrigger 6,
    .receives (umdPdu 6 .lastSegment 7 1 [1]), .places, .has .rxNextHighest 8,
    .expires .reassembly, .has .rxNextReassembly 6, .detectsLoss [3, 4, 5], .keepsSegments 5 false, .keepsSegments 7 true, .starts .reassembly, .has .rxTimerTrigger 8,
    .receives (umdPdu 6 .firstSegment 39 0 [2]), .places, .has .rxNextHighest 40, .keepsSegments 7 false, .has .rxNextReassembly 8, .stops .reassembly, .starts .reassembly, .has .rxTimerTrigger 40]

def umReceivingSide : Subject where
  title := "NR RLC: receiving in unacknowledged mode"
  members := [⟨umOneFate.watch⟩, ⟨umDeliversWithoutSn.watch⟩, ⟨umDiscardsOld.watch⟩, ⟨umPlacesOther.watch⟩, ⟨umDelivers.watch⟩, ⟨umUpdatesNextReassembly.watch⟩,
    ⟨umUpdatesNextHighest.watch⟩, ⟨umDiscardsOutside.watch⟩, ⟨umPullsNextReassembly.watch⟩, ⟨umStopsReassembly.watch⟩, ⟨umStartsReassembly.watch⟩,
    ⟨umSetsTrigger.watch⟩, ⟨umExpiryUpdates.watch⟩, ⟨umExpiryDiscards.watch⟩, ⟨umExpiryStarts.watch⟩, ⟨umExpirySetsTrigger.watch⟩, ⟨umDetectsLoss.watch⟩,
    ⟨umDiscardsUnassemblable.watch⟩, ⟨rxNextReassemblyEarliest.watch⟩, ⟨umNextHighestFollowsHighest.watch⟩, ⟨reassemblyWindow.watch⟩, ⟨umWindow.watch⟩,
    ⟨reassemblyNotStartedTwice.watch⟩, ⟨timersOfEntities.watch⟩, ⟨umSnLength.watch⟩, ⟨umChannels.watch⟩, ⟨umVariableRange.watch⟩, ⟨maintainsVariables.watch⟩,
    ⟨deliversOnlyWhole.watch⟩, ⟨timersStartOnOccasion.watch⟩, ⟨timersStopOnOccasion.watch⟩, ⟨variablesKept.watch⟩, ⟨keepsPartlyReceived.watch⟩, ⟨reassemblyNotInTm.watch⟩]
  scenario := umReceivingSideScenario
  together := Or.inr (by decide +kernel)

/-- Three RLC SDUs, one of them in segments cut again and again until max retransmission is reached; one sent again because its time is short; two discarded, before and after their transmission; a STATUS PDU to send in between. -/
def amSendingScenario : List Event :=
  course 1 "UE DRB1" [.configured { kind := .am, channel := .dtch, maxRetxThreshold := 2, stopReTxDiscardedSdu := true }, .usesWindowSize .transmitting 2048,
    .sduFromAbove 1 [1, 2, 3], .throughRlcChannel 1, .constructs 1 (amdPdu 12 false .whole 0 0 [1, 2, 3]), .has .txNext 1, .sduFromAbove 2 [4, 5, 6, 7], .throughRlcChannel 1, .has .txNext 2,
    .sduFromAbove 3 [8, 9], .has .txNext 3,
    .opportunity 10, .submits (amdPdu 12 false .whole 0 0 [1, 2, 3]), .throughLogicalChannel 4, .takesAsInside .transmitting 2047 true, .takesAsInside .transmitting 2048 false,
    .submits (amdPdu 12 false .firstSegment 1 0 [4, 5, 6]), .throughLogicalChannel 4,
    .opportunity 20, .submits (amdPdu 12 false .lastSegment 1 3 [7]), .submits (amdPdu 12 true .whole 2 0 [8, 9]),
    .receives (statusPdu 12 3 [{ sn := 1, so := some (0, 2) }]), .indicatesDelivery 1, .indicatesDelivery 3, .has .txNextAck 1, .considers 2 0 3, .retxCount 2 0,
    .opportunity 4, .submits (amdPdu 12 false .firstSegment 1 0 [4, 5]), .performs .resegmentation, .has .txNextAck 1, .retxCount 2 0, .keepsSdu 2 true, .opportunity 5, .submits (amdPdu 12 true .middleSegment 1 2 [6]),
    .receives (statusPdu 12 3 [{ sn := 1, so := some (0, 1) }]), .considers 2 0 2, .retxCount 2 1,
    .opportunity 3, .submits (amdPdu 12 false .firstSegment 1 0 [4]), .opportunity 5, .submits (amdPdu 12 true .middleSegment 1 1 [5]),
    .receives (statusPdu 12 3 [{ sn := 1 }]), .considers 2 0 4, .retxCount 2 2, .indicatesMaxRetransmission, .retxCountResetAsked 2, .retxCount 2 0,
    .receives (amdPdu 12 true .whole 0 0 [50]), .delivers [50], .triggersReport true, .sduFromAbove 4 [20], .has .txNext 4,
    .opportunity 40, .submits (statusPdu 12 1 []), .throughLogicalChannel 4, .submits (amdPdu 12 false .whole 1 0 [4, 5, 6, 7]), .throughLogicalChannel 4, .submits (amdPdu 12 true .whole 3 0 [20]),
    .retransmissionTimeMet 2, .considers 2 0 4, .retxCount 2 1, .opportunity 6, .submits (amdPdu 12 true .whole 1 0 [4, 5, 6, 7]),
    .discardAsked 4, .sduFromAbove 5 [30], .has .txNext 5, .sduFromAbove 6 [31], .has .txNext 6, .discardAsked 5, .keepsSdu 5 false, .opportunity 40, .submits (amdPdu 12 true .whole 4 0 [31])]
def amSending : Subject where
  title := "NR RLC: sending in acknowledged mode"
  members := [⟨amdHeaderWithoutSo.watch⟩, ⟨amdHeaderWithSo.watch⟩, ⟨siTellsSegment.watch⟩, ⟨soTellsPosition.watch⟩, ⟨amdSnIsSduSn.watch⟩, ⟨amdIsData.watch⟩,
    ⟨dataReservedZero.watch⟩, ⟨dataIsOneSduOrSegment.watch⟩, ⟨dataFieldSize.watch⟩, ⟨dataInArrivalOrder.watch⟩, ⟨amConstructsWithNext.watch⟩,
    ⟨amIncrementsNext.watch⟩, ⟨amInsideWindow.watch⟩, ⟨amFitsOpportunity.watch⟩, ⟨controlBeforeData.watch⟩, ⟨repeatedBeforeNew.watch⟩, ⟨maySegment.watch⟩,
    ⟨maySegmentAgain.watch⟩, ⟨resegmentationUnlimited.watch⟩, ⟨segmentsOnlyIfNeeded.watch⟩, ⟨segmentsAgainOnlyIfNeeded.watch⟩, ⟨indicatesDelivered.watch⟩, ⟨indicatesOnlyDelivered.watch⟩, ⟨movesNextAck.watch⟩,
    ⟨considersNacked.watch⟩, ⟨considersWhenTimeMet.watch⟩, ⟨countStartsAtZero.watch⟩, ⟨countIncrements.watch⟩, ⟨indicatesMaxRetx.watch⟩, ⟨resetsCount.watch⟩,
    ⟨discardsUnsubmitted.watch⟩, ⟨stopsRetransmission.watch⟩, ⟨noSnGap.watch⟩, ⟨transmittingWindow.watch⟩, ⟨amWindow.watch⟩, ⟨amVariableRange.watch⟩,
    ⟨arqOnlyInAm.watch⟩, ⟨functionsNotInTm.watch⟩, ⟨functionsOnlyInAm.watch⟩, ⟨submitsOnlyWhenNotified.watch⟩, ⟨constructsWithoutWaiting.watch⟩,
    ⟨oneRlcChannel.watch⟩, ⟨oneLogicalChannel.watch⟩, ⟨controlWithData.watch⟩, ⟨amSnLength.watch⟩, ⟨amChannels.watch⟩,
    ⟨indicatesMaxRetxOnlyThen.watch⟩, ⟨countKept.watch⟩, ⟨variablesKept.watch⟩, ⟨keepsSdusToSend.watch⟩]
  scenario := amSendingScenario
  together := Or.inr (by decide +kernel)

/-- Polls for each reason that 38.322 gives: the counters, empty buffers, a stalled window, a short time left, an expiry of t-PollRetransmit. The second entity is seen from when it has sent 2047 RLC SDUs, none of them acknowledged; of the third, only the PDUs are seen. -/
def amPollingScenario : List Event :=
  course 1 "UE DRB1" [.configured { kind := .am, channel := .dtch, pollPdu := some 3, pollByte := some 6 }, .sduFromAbove 1 [1, 2, 3], .sduFromAbove 2 [4], .sduFromAbove 3 [5, 6], .sduFromAbove 4 [7],
    .opportunity 40, .submits (amdPdu 12 false .whole 0 0 [1, 2, 3]), .requestsReport false, .has .pduWithoutPoll 1, .has .byteWithoutPoll 3, .has .pollSn 0,
    .submits (amdPdu 12 false .whole 1 0 [4]), .has .pduWithoutPoll 2, .has .byteWithoutPoll 4,
    .submits (amdPdu 12 true .whole 2 0 [5, 6]), .requestsReport true, .has .pduWithoutPoll 0, .has .byteWithoutPoll 0, .has .pollSn 2, .starts .pollRetransmit,
    .submits (amdPdu 12 true .whole 3 0 [7]), .has .pollSn 3, .starts .pollRetransmit,
    .expires .pollRetransmit, .considers 4 0 1, .opportunity 3, .submits (amdPdu 12 true .whole 3 0 [7]), .has .pollSn 3, .starts .pollRetransmit,
    .receives (statusPdu 12 4 []), .indicatesDelivery 1, .indicatesDelivery 2, .indicatesDelivery 3, .indicatesDelivery 4, .stops .pollRetransmit,
    .sduFromAbove 5 [8], .sduFromAbove 6 [9], .pollingTimeMet 5, .opportunity 3, .submits (amdPdu 12 true .whole 4 0 [8]), .has .pollSn 4, .runs .pollRetransmit true]
  ++ course 101 "UE DRB2" [.configured { kind := .am, channel := .dtch }, .has .txNext 2047, .sduFromAbove 1 [1], .sduFromAbove 2 [2], .opportunity 40, .submits (amdPdu 12 true .whole 2047 0 [1])]
  ++ course 121 "UE DRB3" [.configured { kind := .am, channel := .dtch }, .upperLayersUnseen, .opportunity 40, .submits (amdPdu 12 false .whole 0 0 [1]), .submits (amdPdu 12 true .whole 1 0 [2]), .has .pollSn 1,
    .receives (statusPdu 12 2 []), .has .txNextAck 2, .stops .pollRetransmit, .opportunity 40, .submits (amdPdu 12 true .whole 2 0 [3]), .has .pollSn 2, .starts .pollRetransmit]
  ++ course 141 "UE DRB4" [.configured { kind := .am, channel := .dtch }, .sduFromAbove 1 [1, 2], .sduFromAbove 2 [3], .opportunity 4, .submits (amdPdu 12 false .whole 0 0 [1, 2]), .has .pduWithoutPoll 1, .has .byteWithoutPoll 2,
    .receives (statusPdu 12 1 [{ sn := 0 }]), .opportunity 4, .submits (amdPdu 12 false .whole 0 0 [1, 2]), .has .pduWithoutPoll 1, .has .byteWithoutPoll 2]
def amPolling : Subject where
  title := "NR RLC: polling in acknowledged mode"
  members := [⟨mayPoll.watch⟩, ⟨countsPdus.watch⟩, ⟨countsBytes.watch⟩, ⟨pollsAtPollPdu.watch⟩, ⟨pollsAtPollByte.watch⟩, ⟨pollsWhenEmpty.watch⟩,
    ⟨pollsWhenStalled.watch⟩, ⟨pollsWhenTimeMet.watch⟩, ⟨pollFieldRequests.watch⟩, ⟨pollResetsPdus.watch⟩, ⟨pollResetsBytes.watch⟩, ⟨pollRecordsSn.watch⟩, ⟨pollSnOnlyWithPoll.watch⟩, ⟨repeatKeepsPduCount.watch⟩, ⟨repeatKeepsByteCount.watch⟩,
    ⟨pollStartsTimer.watch⟩, ⟨pollRestartsTimer.watch⟩, ⟨stopsPollRetransmit.watch⟩, ⟨pollExpiryConsiders.watch⟩, ⟨pollExpiryLeavesStopped.watch⟩, ⟨pollExpiryPolls.watch⟩, ⟨timersOfEntities.watch⟩,
    ⟨timersStartOnOccasion.watch⟩, ⟨timersStopOnOccasion.watch⟩]
  scenario := amPollingScenario
  together := Or.inr (by decide +kernel)

/-- A negative acknowledgement for an RLC SDU not submitted yet, a short remaining time for another, an expiry of t-PollRetransmit while new data can go: nothing is considered for retransmission. Then an indication to discard an RLC SDU already submitted. -/
def leftAloneScenario : List Event :=
  course 1 "UE DRB1" [.configured { kind := .am, channel := .dtch }, .sduFromAbove 1 [1, 2, 3], .sduFromAbove 2 [4, 5], .sduFromAbove 3 [6], .opportunity 5, .submits (amdPdu 12 true .whole 0 0 [1, 2, 3]), .starts .pollRetransmit,
    .receives (statusPdu 12 0 [{ sn := 1 }]), .considersNot 2, .retransmissionTimeMet 3, .considersNot 3, .expires .pollRetransmit, .considersNot 1,
    .opportunity 4, .submits (amdPdu 12 true .whole 1 0 [4, 5]), .starts .pollRetransmit, .discardAsked 2, .keepsSdu 2 true]

def leftAlone : Subject where
  title := "NR RLC: what is neither sent again nor discarded in acknowledged mode"
  members := [⟨nackOutsideIgnored.watch⟩, ⟨timeMetElseIgnored.watch⟩, ⟨pollExpiryElseConsidersNone.watch⟩, ⟨pollExpiryPolls.watch⟩, ⟨pollExpiryLeavesStopped.watch⟩, ⟨submittedNotDiscarded.watch⟩, ⟨segmentsOnlyIfNeeded.watch⟩]
  scenario := leftAloneScenario
  together := Or.inr (by decide +kernel)

/-- With t-RxDiscard: bytes received twice, SDUs out of order, an SDU outside of the receiving window, a duplicate, and an expiry of each timer. -/
def amReceivingSideScenario : List Event :=
  course 1 "gNB DRB1" [.configured { kind := .am, channel := .dtch, tRxDiscard := true }, .usesWindowSize .receiving 2048,
    .maintains [.txNextAck, .txNext, .pollSn, .pduWithoutPoll, .byteWithoutPoll, .rxNext, .rxNextStatusTrigger, .rxHighestStatus, .rxNextHighest, .rxNextDiscardTrigger],
    .receives (amdPdu 12 false .firstSegment 0 0 [1, 2]), .places, .has .rxNextHighest 1, .takesAsInside .receiving 2047 true, .takesAsInside .receiving 2048 false,
    .receives (amdPdu 12 false .lastSegment 2 1 [9]), .places, .has .rxNextHighest 3, .starts .reassembly, .has .rxNextStatusTrigger 3, .starts .rxDiscard, .has .rxNextDiscardTrigger 3,
    .receives (amdPdu 12 false .lastSegment 0 1 [2, 3]), .places, .dropsOctets 1 1, .delivers [1, 2, 3], .has .rxHighestStatus 1, .has .rxNext 1, .runs .reassembly true, .runs .rxDiscard true,
    .receives (amdPdu 12 false .whole 1 0 [7]), .delivers [7], .has .rxHighestStatus 2, .has .rxNext 2,
    .receives (amdPdu 12 false .firstSegment 2 0 [8]), .delivers [8, 9], .has .rxHighestStatus 3, .has .rxNext 3, .stops .reassembly, .stops .rxDiscard,
    .receives (amdPdu 12 false .whole 1 0 [7]), .discards, .has .rxNext 3,
    .receives (amdPdu 12 false .whole 4 0 [5]), .delivers [5], .has .rxNextHighest 5, .starts .reassembly, .has .rxNextStatusTrigger 5, .starts .rxDiscard, .has .rxNextDiscardTrigger 5,
    .receives (amdPdu 12 false .whole 4 0 [5]), .discards,
    .receives (amdPdu 12 false .lastSegment 6 1 [6]), .places, .has .rxNextHighest 7,
    .expires .rxDiscard, .keepsSegments 4 false, .keepsSegments 6 true, .has .rxNext 5, .has .rxHighestStatus 5, .starts .rxDiscard, .has .rxNextDiscardTrigger 7,
    .expires .reassembly, .has .rxHighestStatus 5, .starts .reassembly, .has .rxNextStatusTrigger 7]

def amReceivingSide : Subject where
  title := "NR RLC: receiving in acknowledged mode"
  members := [⟨amOneFate.watch⟩, ⟨amDiscardsOutside.watch⟩, ⟨amDiscardsDuplicate.watch⟩, ⟨amPlacesOther.watch⟩, ⟨amDropsDuplicateBytes.watch⟩,
    ⟨amUpdatesNextHighest.watch⟩, ⟨amDelivers.watch⟩, ⟨amUpdatesHighestStatus.watch⟩, ⟨amUpdatesNext.watch⟩, ⟨amStopsReassembly.watch⟩, ⟨amStartsReassembly.watch⟩,
    ⟨amSetsStatusTrigger.watch⟩, ⟨amStopsRxDiscard.watch⟩, ⟨amStartsRxDiscard.watch⟩, ⟨amSetsDiscardTrigger.watch⟩, ⟨amExpiryUpdatesHighestStatus.watch⟩,
    ⟨amExpiryStartsReassembly.watch⟩, ⟨amExpirySetsStatusTrigger.watch⟩, ⟨rxDiscardDiscards.watch⟩, ⟨rxDiscardUpdatesNext.watch⟩,
    ⟨rxDiscardUpdatesHighestStatus.watch⟩, ⟨rxDiscardStartsAgain.watch⟩, ⟨rxDiscardSetsTrigger.watch⟩, ⟨rxNextNotReceived.watch⟩, ⟨rxNextHighestFollowsHighest.watch⟩,
    ⟨receivingWindow.watch⟩, ⟨amWindow.watch⟩, ⟨reassemblyNotStartedTwice.watch⟩, ⟨rxDiscardNotStartedTwice.watch⟩, ⟨timersOfEntities.watch⟩,
    ⟨functionsOnlyInAm.watch⟩, ⟨amVariableRange.watch⟩, ⟨maintainsVariables.watch⟩,
    ⟨deliversOnlyWhole.watch⟩, ⟨timersStartOnOccasion.watch⟩, ⟨timersStopOnOccasion.watch⟩, ⟨variablesKept.watch⟩, ⟨keepsPartlyReceived.watch⟩, ⟨reassemblyNotInTm.watch⟩]
  scenario := amReceivingSideScenario
  together := Or.inr (by decide +kernel)

/-- A poll answered at once, one of a duplicate, and one whose report waits for the reordering; reports held back by t-StatusProhibit; then reports with all kinds of losses, the last cut to the size of the opportunity. -/
def amReportingScenario : List Event :=
  course 1 "gNB DRB1" [.configured { kind := .am, channel := .dtch, tRxDiscard := true },
    .receives (amdPdu 12 true .whole 0 0 [1]), .delivers [1], .triggersReport true, .receives (amdPdu 12 true .whole 0 0 [1]), .discards, .triggersReport true,
    .opportunity 40, .submits (statusPdu 12 1 []), .starts .statusProhibit,
    .receives (amdPdu 12 false .firstSegment 1 0 [1, 2]), .receives (amdPdu 12 false .lastSegment 1 4 [5]), .receives (amdPdu 12 false .whole 2 0 [6]), .delivers [6],
    .receives (amdPdu 12 false .whole 5 0 [7]), .delivers [7], .receives (amdPdu 12 false .firstSegment 6 0 [9, 9]), .receives (amdPdu 12 true .whole 8 0 [8]), .delivers [8], .triggersReport false,
    .opportunity 40, .expires .reassembly, .has .rxHighestStatus 3, .triggersReport true, .opportunity 40, .expires .statusProhibit,
    .opportunity 40, .submits (statusPdu 12 3 [{ sn := 1, so := some (2, 3) }]), .starts .statusProhibit,
    .expires .reassembly, .has .rxHighestStatus 9, .triggersReport true, .expires .statusProhibit,
    .opportunity 40, .submits (statusPdu 12 9 [{ sn := 1, so := some (2, 3) }, { sn := 3, range := some 2 }, { sn := 6, range := some 2, so := some (2, 65535) }]), .starts .statusProhibit,
    .expires .statusProhibit, .expires .rxDiscard, .has .rxNext 3, .triggersReport true, .opportunity 8, .submits (statusPdu 12 6 [{ sn := 3, range := some 2 }]), .starts .statusProhibit]

def amReporting : Subject where
  title := "NR RLC: STATUS reporting"
  members := [⟨pollOfDiscardedReports.watch⟩, ⟨pollReportsAtOnce.watch⟩, ⟨pollReportDelayed.watch⟩, ⟨delayedReportTriggered.watch⟩, ⟨reassemblyExpiryReports.watch⟩,
    ⟨rxDiscardExpiryReports.watch⟩, ⟨reportsAtFirstOpportunity.watch⟩, ⟨reportsWaitForProhibit.watch⟩, ⟨reportsOnceAfterProhibit.watch⟩, ⟨reportsUnreceived.watch⟩,
    ⟨reportsPartlyReceived.watch⟩, ⟨reportsRunsByRange.watch⟩, ⟨reportsInOrder.watch⟩, ⟨reportsFromNext.watch⟩, ⟨reportsAllThatFits.watch⟩,
    ⟨ackIsNextNotReceived.watch⟩, ⟨ackAtMostHighestStatus.watch⟩, ⟨nackIsLost.watch⟩, ⟨soStartIsFirstLost.watch⟩, ⟨soEndIsLastLost.watch⟩, ⟨rangeCountsLost.watch⟩,
    ⟨acknowledgedIsReceived.watch⟩, ⟨requestsRetransmission.watch⟩, ⟨startsStatusProhibit.watch⟩, ⟨statusIsControl.watch⟩, ⟨statusType.watch⟩,
    ⟨statusFieldsAnnounced.watch⟩, ⟨statusReservedZero.watch⟩, ⟨arqOnlyInAm.watch⟩, ⟨timersOfEntities.watch⟩, ⟨statusOnlyIfTriggered.watch⟩]
  scenario := amReportingScenario
  together := Or.inr (by decide +kernel)

/-- A control PDU of a reserved type, an AMD PDU cut short, and one with its R bits at 1, which is good. -/
def invalidPdusScenario : List Event :=
  course 1 "gNB DRB1" [.configured { kind := .am, channel := .dtch, sendBits := 18, receiveBits := 18 }, .receives [0x70, 0, 0], .discards, .performs .protocolErrorDetection, .receives [0x80, 0], .discards,
    .receives [0x8c, 0, 0, 7], .places, .delivers [7]]

def invalidPdus : Subject where
  title := "NR RLC: PDUs with reserved or invalid values"
  members := [⟨discardsReservedType.watch⟩, ⟨discardsInvalid.watch⟩, ⟨ignoresReservedBits.watch⟩, ⟨functionsOnlyInAm.watch⟩]
  scenario := invalidPdusScenario
  together := Or.inr (by decide +kernel)

/-- An AM entity is established, used, re-established and released. -/
def entityHandlingScenario : List Event :=
  course 1 "UE SRB1" [.configured { kind := .am, channel := .dcch }, .maintains [.txNextAck, .txNext, .pollSn, .pduWithoutPoll, .byteWithoutPoll, .rxNext, .rxNextStatusTrigger, .rxHighestStatus, .rxNextHighest],
    .establishmentAsked, .exists_ true, .initially .txNext 0, .initially .rxNextHighest 0, .sduFromAbove 1 [1, 2], .has .txNext 1,
    .opportunity 10, .submits (amdPdu 12 true .whole 0 0 [1, 2]), .receives (amdPdu 12 false .whole 0 0 [3]), .delivers [3], .receives (statusPdu 12 1 []), .indicatesDelivery 1,
    .reestablishmentAsked, .keepsInAll 0, .runs .reassembly false, .runs .pollRetransmit false, .initially .txNext 0, .initially .rxNext 0, .releaseAsked, .exists_ false, .keepsInAll 0]

def entityHandling : Subject where
  title := "NR RLC: establishment, re-establishment and release of an entity"
  members := [⟨establishedOnRequest.watch⟩, ⟨transfersOnceEstablished.watch⟩, ⟨initialOnRequest.watch⟩, ⟨reestablishmentDiscards.watch⟩, ⟨reestablishmentStopsTimers.watch⟩,
    ⟨reestablishmentResets.watch⟩, ⟨releaseDiscards.watch⟩, ⟨releasedOnRequest.watch⟩, ⟨amSnLength.watch⟩, ⟨amChannels.watch⟩, ⟨maintainsVariables.watch⟩,
    ⟨discardTriggerOnlyIfConfigured.watch⟩, ⟨amVariableRange.watch⟩]
  scenario := entityHandlingScenario
  together := Or.inr (by decide +kernel)

/-- The first UMD PDU of a sidelink pair of Layer 2 IDs establishes an entity; one of MTCH gives its variables their first values. -/
def firstPdusScenario : List Event :=
  course 1 "UE SL-SRB4" [.configured { kind := .umReceiving, channel := .stch, cast := .slSrb4, sendBits := 6, receiveBits := 6 }, .receives (umdPdu 6 .firstSegment 9 0 [1]), .exists_ true, .places,
    .initially .rxNextReassembly 9, .initially .rxNextHighest 9]
  ++ course 21 "UE MTCH" [.configured { kind := .umReceiving, channel := .mtch, receiveBits := 6 }, .receives (umdPdu 6 .firstSegment 9 0 [1]), .initially .rxNextReassembly 7, .initially .rxNextHighest 9]

def firstPdus : Subject where
  title := "NR RLC: a receiving UM entity that starts with the first PDU received"
  members := [⟨establishedOnSidelinkPdu.watch⟩, ⟨transfersFromSidelinkPdu.watch⟩, ⟨sidelinkInitial.watch⟩, ⟨broadcastInitialHighest.watch⟩, ⟨broadcastInitialReassembly.watch⟩,
    ⟨sidelinkSnLength.watch⟩, ⟨umSnLength.watch⟩, ⟨umChannels.watch⟩]
  scenario := firstPdusScenario
  together := Or.inr (by decide +kernel)

/-- An SDU to send again, a delay-critical one and another to send, a STATUS PDU due. -/
def rlcDataVolumeScenario : List Event :=
  course 1 "UE DRB1" [.configured { kind := .am, channel := .dtch }, .sduFromAbove 1 [1, 2], .opportunity 4, .submits (amdPdu 12 true .whole 0 0 [1, 2]), .receives (statusPdu 12 1 [{ sn := 0 }]), .considers 1 0 2,
    .sduFromAbove 2 [3, 4], .becomesCritical 2, .reportingThresholdMet 2 1, .sduFromAbove 3 [5, 6], .reportingThresholdMet 3 2, .receives (amdPdu 12 true .whole 0 0 [9]), .delivers [9], .triggersReport true,
    .counts .bufferStatus [2, 3] [1] 3, .counts .delayStatus [2] [1] 3, .counts (.delayStatusThreshold 1) [2] [1] 3, .counts (.delayStatusThreshold 2) [3] [] 0,
    .counts (.delayStatusThreshold 1) [2] [1] 3, .counts (.delayStatusThreshold 2) [3] [] 0]

def rlcDataVolume : Subject where
  title := "NR RLC: data volume for buffer and delay status reporting"
  members := [⟨volumeForBufferStatus.watch⟩, ⟨volumeForDelayStatus.watch⟩, ⟨volumeForThreshold.watch⟩, ⟨thresholdsAscending.watch⟩, ⟨volumeCountsStatus.watch⟩, ⟨volumeCountsStatusOnlyThen.watch⟩]
  scenario := rlcDataVolumeScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRlc
