import FiveG.NrRlc.Subjects

/-! Pairs of NR RLC rules that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.NrRlc

theorem amDiscardsDuplicate_or_amDiscardsOutside : Apart amDiscardsDuplicate amDiscardsOutside := ⟨fun x h k => by simp_all⟩
theorem amDiscardsDuplicate_or_amDropsDuplicateBytes : Apart amDiscardsDuplicate amDropsDuplicateBytes := ⟨fun x h k => by grind⟩
theorem amDiscardsDuplicate_or_amPlacesOther : Apart amDiscardsDuplicate amPlacesOther := ⟨fun x h k => by grind⟩
theorem amDiscardsOutside_or_amDropsDuplicateBytes : Apart amDiscardsOutside amDropsDuplicateBytes := ⟨fun x h k => by simp_all⟩
theorem amDiscardsOutside_or_amPlacesOther : Apart amDiscardsOutside amPlacesOther := ⟨fun x h k => by simp_all⟩
def amSetsDiscardTrigger_with_amUpdatesNextHighest : Agree amSetsDiscardTrigger amUpdatesNextHighest := ⟨{ snBits := 12, sn := 6, before := ⟨4, 5, 4, 4, 4⟩, after_ := ⟨4, 7, 4, 7, 7⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨false, false, true⟩, discard := ⟨false, false, true⟩ }, by decide +kernel⟩
def amSetsStatusTrigger_with_amUpdatesNextHighest : Agree amSetsStatusTrigger amUpdatesNextHighest := ⟨{ snBits := 12, sn := 6, before := ⟨4, 5, 4, 4, 4⟩, after_ := ⟨4, 7, 4, 7, 7⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨false, false, true⟩, discard := ⟨false, false, true⟩ }, by decide +kernel⟩
theorem amSnLength_or_sidelinkSnLength : Apart amSnLength sidelinkSnLength := ⟨fun x h k => by simp_all⟩
theorem amSnLength_or_umSnLength : Apart amSnLength umSnLength := ⟨fun x h k => by simp_all⟩
def amStartsReassembly_with_amUpdatesNextHighest : Agree amStartsReassembly amUpdatesNextHighest := ⟨{ snBits := 12, sn := 6, before := ⟨4, 5, 4, 4, 4⟩, after_ := ⟨4, 7, 4, 7, 7⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨false, false, true⟩, discard := ⟨false, false, true⟩ }, by decide +kernel⟩
def amStartsRxDiscard_with_amUpdatesNextHighest : Agree amStartsRxDiscard amUpdatesNextHighest := ⟨{ snBits := 12, sn := 6, before := ⟨4, 5, 4, 4, 4⟩, after_ := ⟨4, 7, 4, 7, 7⟩, buffer := [⟨4, 0, [1], false⟩, ⟨6, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨false, false, true⟩, discard := ⟨false, false, true⟩ }, by decide +kernel⟩
def amStopsReassembly_with_amUpdatesNextHighest : Agree amStopsReassembly amUpdatesNextHighest := ⟨{ snBits := 12, sn := 4, before := ⟨4, 4, 4, 5, 5⟩, after_ := ⟨5, 5, 5, 5, 5⟩, buffer := [⟨4, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨true, true, false⟩, discard := ⟨true, true, false⟩ }, by decide +kernel⟩
def amStopsRxDiscard_with_amUpdatesNextHighest : Agree amStopsRxDiscard amUpdatesNextHighest := ⟨{ snBits := 12, sn := 4, before := ⟨4, 4, 4, 5, 5⟩, after_ := ⟨5, 5, 5, 5, 5⟩, buffer := [⟨4, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨true, true, false⟩, discard := ⟨true, true, false⟩ }, by decide +kernel⟩
def amUpdatesHighestStatus_with_amUpdatesNextHighest : Agree amUpdatesHighestStatus amUpdatesNextHighest := ⟨{ snBits := 12, sn := 4, before := ⟨4, 4, 4, 5, 5⟩, after_ := ⟨5, 5, 5, 5, 5⟩, buffer := [⟨4, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨true, true, false⟩, discard := ⟨true, true, false⟩ }, by decide +kernel⟩
def amUpdatesNext_with_amUpdatesNextHighest : Agree amUpdatesNext amUpdatesNextHighest := ⟨{ snBits := 12, sn := 4, before := ⟨4, 4, 4, 5, 5⟩, after_ := ⟨5, 5, 5, 5, 5⟩, buffer := [⟨4, 0, [1], true⟩], hasRxDiscard := true, delivered := [[1]], reassembly := ⟨true, true, false⟩, discard := ⟨true, true, false⟩ }, by decide +kernel⟩
theorem amdHeaderWithSo_or_amdHeaderWithoutSo : Apart amdHeaderWithSo amdHeaderWithoutSo := ⟨fun x h k => by grind⟩
theorem amdHeaderWithoutSo_or_soTellsPosition : Apart amdHeaderWithoutSo soTellsPosition := ⟨fun x h k => by grind⟩
theorem arqOnlyInAm_or_functionsNotInTm : Apart arqOnlyInAm functionsNotInTm := ⟨fun x h k => by simp_all⟩
theorem arqOnlyInAm_or_functionsOnlyInAm : Apart arqOnlyInAm functionsOnlyInAm := ⟨fun x h k => by simp_all⟩
theorem broadcastInitialHighest_or_sidelinkInitial : Apart broadcastInitialHighest sidelinkInitial := ⟨fun x h k => by rcases k with k | k <;> simp_all⟩
theorem broadcastInitialReassembly_or_sidelinkInitial : Apart broadcastInitialReassembly sidelinkInitial := ⟨fun x h k => by rcases k with k | k <;> simp_all⟩
theorem controlWithData_or_oneLogicalChannel : Apart controlWithData oneLogicalChannel := ⟨fun x h k => by simp_all⟩
theorem controlWithData_or_oneRlcChannel : Apart controlWithData oneRlcChannel := ⟨fun x h k => by simp_all⟩
theorem countIncrements_or_countStartsAtZero : Apart countIncrements countStartsAtZero := ⟨fun x h k => by simp_all⟩
def countStartsAtZero_with_indicatesMaxRetx : Agree countStartsAtZero indicatesMaxRetx := ⟨⟨0, none, false, 0, true⟩, by decide +kernel⟩
def delayedReportTriggered_with_pollOfDiscardedReports : Agree delayedReportTriggered pollOfDiscardedReports := ⟨{ vars := ⟨5, 7, 6, 7, 0⟩, polled := some 4, discarded := true, expired := none, delayed := [5], triggered := true }, by decide +kernel⟩
theorem delayedReportTriggered_or_pollReportDelayed : Apart delayedReportTriggered pollReportDelayed := ⟨fun x h k => by grind⟩
theorem discardsInvalid_or_discardsReservedType : Apart discardsInvalid discardsReservedType := ⟨fun x h k => by simp only [reservedType, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k; obtain ⟨⟨a, b⟩, c⟩ := k; simp [invalidValues, a, b, c] at h⟩
def discardsInvalid_with_ignoresReservedBits : Agree discardsInvalid ignoresReservedBits := ⟨{ config := { kind := .am, channel := .dtch, receiveBits := 18 }, pdu := [0x8c, 0], discarded := true, discardedIfZero := true }, by decide +kernel⟩
theorem discardsReservedType_or_ignoresReservedBits : Apart discardsReservedType ignoresReservedBits := ⟨fun x h k => by simp only [reservedType, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; obtain ⟨⟨a, b⟩, c⟩ := h; simp [withoutReserved, a, b, c] at k⟩
theorem discardsUnsubmitted_or_stopsRetransmission : Apart discardsUnsubmitted stopsRetransmission := ⟨fun x h k => by simp_all⟩
theorem establishedOnRequest_or_establishedOnSidelinkPdu : Apart establishedOnRequest establishedOnSidelinkPdu := ⟨fun x h k => by simp_all⟩
theorem establishedOnRequest_or_reestablishmentDiscards : Apart establishedOnRequest reestablishmentDiscards := ⟨fun x h k => by simp_all⟩
theorem establishedOnRequest_or_reestablishmentResets : Apart establishedOnRequest reestablishmentResets := ⟨fun x h k => by simp_all⟩
theorem establishedOnRequest_or_reestablishmentStopsTimers : Apart establishedOnRequest reestablishmentStopsTimers := ⟨fun x h k => by simp_all⟩
theorem establishedOnRequest_or_releaseDiscards : Apart establishedOnRequest releaseDiscards := ⟨fun x h k => by simp_all⟩
theorem establishedOnRequest_or_releasedOnRequest : Apart establishedOnRequest releasedOnRequest := ⟨fun x h k => by simp_all⟩
theorem establishedOnSidelinkPdu_or_initialOnRequest : Apart establishedOnSidelinkPdu initialOnRequest := ⟨fun x h k => by simp_all⟩
theorem establishedOnSidelinkPdu_or_reestablishmentDiscards : Apart establishedOnSidelinkPdu reestablishmentDiscards := ⟨fun x h k => by simp_all⟩
theorem establishedOnSidelinkPdu_or_reestablishmentResets : Apart establishedOnSidelinkPdu reestablishmentResets := ⟨fun x h k => by simp_all⟩
theorem establishedOnSidelinkPdu_or_reestablishmentStopsTimers : Apart establishedOnSidelinkPdu reestablishmentStopsTimers := ⟨fun x h k => by simp_all⟩
theorem establishedOnSidelinkPdu_or_releaseDiscards : Apart establishedOnSidelinkPdu releaseDiscards := ⟨fun x h k => by simp_all⟩
theorem establishedOnSidelinkPdu_or_releasedOnRequest : Apart establishedOnSidelinkPdu releasedOnRequest := ⟨fun x h k => by simp_all⟩
theorem functionsNotInTm_or_functionsOnlyInAm : Apart functionsNotInTm functionsOnlyInAm := ⟨fun x h k => by grind⟩
theorem initialOnRequest_or_reestablishmentDiscards : Apart initialOnRequest reestablishmentDiscards := ⟨fun x h k => by simp_all⟩
theorem initialOnRequest_or_reestablishmentResets : Apart initialOnRequest reestablishmentResets := ⟨fun x h k => by simp_all⟩
theorem initialOnRequest_or_reestablishmentStopsTimers : Apart initialOnRequest reestablishmentStopsTimers := ⟨fun x h k => by simp_all⟩
theorem initialOnRequest_or_releaseDiscards : Apart initialOnRequest releaseDiscards := ⟨fun x h k => by simp_all⟩
theorem initialOnRequest_or_releasedOnRequest : Apart initialOnRequest releasedOnRequest := ⟨fun x h k => by simp_all⟩
theorem maySegment_or_maySegmentAgain : Apart maySegment maySegmentAgain := ⟨fun x h k => by simp_all⟩
theorem maySegment_or_resegmentationUnlimited : Apart maySegment resegmentationUnlimited := ⟨fun x h k => by simp_all⟩
theorem oneLogicalChannel_or_oneRlcChannel : Apart oneLogicalChannel oneRlcChannel := ⟨fun x h k => by simp_all⟩
theorem pollOfDiscardedReports_or_pollReportDelayed : Apart pollOfDiscardedReports pollReportDelayed := ⟨fun x h k => by simp_all⟩
theorem pollOfDiscardedReports_or_pollReportsAtOnce : Apart pollOfDiscardedReports pollReportsAtOnce := ⟨fun x h k => by simp_all⟩
def pollOfDiscardedReports_with_reassemblyExpiryReports : Agree pollOfDiscardedReports reassemblyExpiryReports := ⟨{ vars := ⟨5, 7, 6, 7, 0⟩, polled := some 4, discarded := true, expired := some .reassembly, delayed := [5], triggered := true }, by decide +kernel⟩
def pollOfDiscardedReports_with_rxDiscardExpiryReports : Agree pollOfDiscardedReports rxDiscardExpiryReports := ⟨{ vars := ⟨5, 7, 6, 7, 0⟩, polled := some 4, discarded := true, expired := some .rxDiscard, delayed := [5], triggered := true }, by decide +kernel⟩
theorem pollReportDelayed_or_pollReportsAtOnce : Apart pollReportDelayed pollReportsAtOnce := ⟨fun x h k => by rcases k with k | k <;> simp_all⟩
theorem pollReportDelayed_or_reassemblyExpiryReports : Apart pollReportDelayed reassemblyExpiryReports := ⟨fun x h k => by simp_all⟩
theorem pollReportDelayed_or_rxDiscardExpiryReports : Apart pollReportDelayed rxDiscardExpiryReports := ⟨fun x h k => by simp_all⟩
def pollReportsAtOnce_with_reassemblyExpiryReports : Agree pollReportsAtOnce reassemblyExpiryReports := ⟨{ vars := ⟨5, 7, 6, 7, 0⟩, polled := some 4, discarded := false, expired := some .reassembly, delayed := [5], triggered := true }, by decide +kernel⟩
def pollReportsAtOnce_with_rxDiscardExpiryReports : Agree pollReportsAtOnce rxDiscardExpiryReports := ⟨{ vars := ⟨5, 7, 6, 7, 0⟩, polled := some 4, discarded := false, expired := some .rxDiscard, delayed := [5], triggered := true }, by decide +kernel⟩
theorem pollRestartsTimer_or_pollStartsTimer : Apart pollRestartsTimer pollStartsTimer := ⟨fun x h k => by simp_all⟩
def pollRestartsTimer_with_pollsAtPollByte : Agree pollRestartsTimer pollsAtPollByte := ⟨{ sn := 5, poll := true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, highest := 5, pollSn := 5, timer := ⟨true, false, true⟩ }, by decide +kernel⟩
def pollRestartsTimer_with_pollsAtPollPdu : Agree pollRestartsTimer pollsAtPollPdu := ⟨{ sn := 5, poll := true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, highest := 5, pollSn := 5, timer := ⟨true, false, true⟩ }, by decide +kernel⟩
def pollRestartsTimer_with_pollsWhenEmpty : Agree pollRestartsTimer pollsWhenEmpty := ⟨{ sn := 5, poll := true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, highest := 5, pollSn := 5, timer := ⟨true, false, true⟩ }, by decide +kernel⟩
def pollsAtPollByte_with_pollsWhenStalled : Agree pollsAtPollByte pollsWhenStalled := ⟨{ sn := 2047, poll := true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, waiting := [2048], highest := 2047, pollSn := 2047 }, by decide +kernel⟩
def pollsAtPollPdu_with_pollsWhenStalled : Agree pollsAtPollPdu pollsWhenStalled := ⟨{ sn := 2047, poll := true, new := 3, pduCount := 3, byteCount := 97, pollPdu := some 4, pollByte := some 100, waiting := [2048], highest := 2047, pollSn := 2047 }, by decide +kernel⟩
theorem pollsWhenEmpty_or_pollsWhenStalled : Apart pollsWhenEmpty pollsWhenStalled := ⟨fun x h k => by simp [SubmittedAmd.stalled, h.1] at k⟩
def rangeCountsLost_with_reportsAllThatFits : Agree rangeCountsLost reportsAllThatFits := ⟨{ room := 14, length := 12, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩], ack := 9, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }] }, by decide +kernel⟩
theorem reassemblyExpiryReports_or_rxDiscardExpiryReports : Apart reassemblyExpiryReports rxDiscardExpiryReports := ⟨fun x h k => by simp_all⟩
theorem reassemblyNotStartedTwice_or_rxDiscardNotStartedTwice : Apart reassemblyNotStartedTwice rxDiscardNotStartedTwice := ⟨fun x h k => by simp_all⟩
theorem reestablishmentDiscards_or_releaseDiscards : Apart reestablishmentDiscards releaseDiscards := ⟨fun x h k => by simp_all⟩
theorem reestablishmentDiscards_or_releasedOnRequest : Apart reestablishmentDiscards releasedOnRequest := ⟨fun x h k => by simp_all⟩
theorem reestablishmentResets_or_releaseDiscards : Apart reestablishmentResets releaseDiscards := ⟨fun x h k => by simp_all⟩
theorem reestablishmentResets_or_releasedOnRequest : Apart reestablishmentResets releasedOnRequest := ⟨fun x h k => by simp_all⟩
theorem reestablishmentStopsTimers_or_releaseDiscards : Apart reestablishmentStopsTimers releaseDiscards := ⟨fun x h k => by simp_all⟩
theorem reestablishmentStopsTimers_or_releasedOnRequest : Apart reestablishmentStopsTimers releasedOnRequest := ⟨fun x h k => by simp_all⟩
def reportsAllThatFits_with_reportsInOrder : Agree reportsAllThatFits reportsInOrder := ⟨{ room := 14, length := 12, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩], ack := 9, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }] }, by decide +kernel⟩
def reportsAllThatFits_with_reportsRunsByRange : Agree reportsAllThatFits reportsRunsByRange := ⟨{ room := 14, length := 12, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩], ack := 9, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }] }, by decide +kernel⟩
def reportsAllThatFits_with_reportsUnreceived : Agree reportsAllThatFits reportsUnreceived := ⟨{ room := 14, length := 12, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩], ack := 9, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }] }, by decide +kernel⟩
theorem reportsAtFirstOpportunity_or_reportsOnceAfterProhibit : Apart reportsAtFirstOpportunity reportsOnceAfterProhibit := ⟨fun x h k => by simp_all⟩
theorem reportsAtFirstOpportunity_or_reportsWaitForProhibit : Apart reportsAtFirstOpportunity reportsWaitForProhibit := ⟨fun x h k => by simp_all⟩
theorem reportsOnceAfterProhibit_or_reportsWaitForProhibit : Apart reportsOnceAfterProhibit reportsWaitForProhibit := ⟨fun x h k => by simp_all⟩
theorem soTellsPosition_or_umdCompleteHeader : Apart soTellsPosition umdCompleteHeader := ⟨fun x h k => by simp_all⟩
theorem soTellsPosition_or_umdFirstSegmentHeader : Apart soTellsPosition umdFirstSegmentHeader := ⟨fun x h k => by simp_all⟩
def thresholdsAscending_with_volumeCountsStatus : Agree thresholdsAscending volumeCountsStatus := ⟨{ purpose := .delayStatusThreshold 1, sdus := [⟨2, true, false, true, [1]⟩], reportDue := true, fresh := [2], again := [], status := 3, evaluated := [0] }, by decide +kernel⟩
theorem thresholdsAscending_or_volumeForBufferStatus : Apart thresholdsAscending volumeForBufferStatus := ⟨fun x h k => by simp_all⟩
theorem thresholdsAscending_or_volumeForDelayStatus : Apart thresholdsAscending volumeForDelayStatus := ⟨fun x h k => by simp_all⟩
theorem umDelivers_or_umDiscardsOutside : Apart umDelivers umDiscardsOutside := ⟨fun x h k => by simp_all⟩
theorem umDelivers_or_umPullsNextReassembly : Apart umDelivers umPullsNextReassembly := ⟨fun x h k => by simp_all⟩
theorem umDelivers_or_umUpdatesNextHighest : Apart umDelivers umUpdatesNextHighest := ⟨fun x h k => by simp_all⟩
theorem umDeliversWithoutSn_or_umDiscardsOld : Apart umDeliversWithoutSn umDiscardsOld := ⟨fun x h k => by simp_all⟩
theorem umDeliversWithoutSn_or_umPlacesOther : Apart umDeliversWithoutSn umPlacesOther := ⟨fun x h k => by simp_all⟩
theorem umDiscardsOld_or_umPlacesOther : Apart umDiscardsOld umPlacesOther := ⟨fun x ⟨a, ha, h⟩ ⟨b, hb, k⟩ => k (by have e : a = b := Option.some.inj ((Option.mem_def.mp ha).symm.trans (Option.mem_def.mp hb)); rw [← e]; exact h)⟩
def umDiscardsOutside_with_umStopsReassembly : Agree umDiscardsOutside umStopsReassembly := ⟨{ snBits := 6, sn := 39, before := ⟨6, 8, 8⟩, after_ := ⟨8, 40, 40⟩, buffer := [⟨7, 1, [1], true⟩, ⟨39, 0, [2], false⟩], reassembledSns := [], keeps := [⟨39, 0, [2], false⟩], timer := ⟨true, true, true⟩ }, by decide +kernel⟩
theorem umDiscardsOutside_or_umUpdatesNextReassembly : Apart umDiscardsOutside umUpdatesNextReassembly := ⟨fun x h k => by simp_all⟩
def umPullsNextReassembly_with_umStopsReassembly : Agree umPullsNextReassembly umStopsReassembly := ⟨{ snBits := 6, sn := 39, before := ⟨6, 8, 8⟩, after_ := ⟨8, 40, 40⟩, buffer := [⟨7, 1, [1], true⟩, ⟨39, 0, [2], false⟩], reassembledSns := [], keeps := [⟨39, 0, [2], false⟩], timer := ⟨true, true, true⟩ }, by decide +kernel⟩
theorem umPullsNextReassembly_or_umUpdatesNextReassembly : Apart umPullsNextReassembly umUpdatesNextReassembly := ⟨fun x h k => by simp_all⟩
def umStopsReassembly_with_umUpdatesNextHighest : Agree umStopsReassembly umUpdatesNextHighest := ⟨{ snBits := 6, sn := 39, before := ⟨6, 8, 8⟩, after_ := ⟨8, 40, 40⟩, buffer := [⟨7, 1, [1], true⟩, ⟨39, 0, [2], false⟩], reassembledSns := [], keeps := [⟨39, 0, [2], false⟩], timer := ⟨true, true, true⟩ }, by decide +kernel⟩
theorem umUpdatesNextHighest_or_umUpdatesNextReassembly : Apart umUpdatesNextHighest umUpdatesNextReassembly := ⟨fun x h k => by simp_all⟩
theorem umdCompleteHeader_or_umdFirstSegmentHeader : Apart umdCompleteHeader umdFirstSegmentHeader := ⟨fun x h k => by simp_all⟩
theorem umdCompleteHeader_or_umdLaterSegmentHeader : Apart umdCompleteHeader umdLaterSegmentHeader := ⟨fun x h k => by simp_all⟩
theorem umdFirstSegmentHeader_or_umdLaterSegmentHeader : Apart umdFirstSegmentHeader umdLaterSegmentHeader := ⟨fun x h k => by simp_all⟩
theorem volumeForBufferStatus_or_volumeForDelayStatus : Apart volumeForBufferStatus volumeForDelayStatus := ⟨fun x h k => by simp_all⟩
theorem volumeForBufferStatus_or_volumeForThreshold : Apart volumeForBufferStatus volumeForThreshold := ⟨fun x h k => by simp_all⟩
theorem volumeForDelayStatus_or_volumeForThreshold : Apart volumeForDelayStatus volumeForThreshold := ⟨fun x h k => by simp_all⟩
theorem transfersOnceEstablished_or_transfersFromSidelinkPdu : Apart transfersOnceEstablished transfersFromSidelinkPdu := ⟨fun x h k => by simp_all⟩
def timersStartOnOccasion_with_timersStopOnOccasion : Agree timersStartOnOccasion timersStopOnOccasion := ⟨⟨.reassembly, true, true, [.pduPlaced]⟩, by decide, by decide⟩
theorem volumeCountsStatus_or_volumeCountsStatusOnlyThen : Apart volumeCountsStatus volumeCountsStatusOnlyThen := ⟨fun x h k => by simp_all⟩
def volumeCountsStatusOnlyThen_with_volumeForDelayStatus : Agree volumeCountsStatusOnlyThen volumeForDelayStatus := ⟨{ purpose := .delayStatus, sdus := [⟨1, true, false, true, []⟩], reportDue := false, fresh := [1], again := [], status := 0 }, by decide, by decide⟩
/-- An SN far ahead moves the window while t-Reassembly does not run: it is started. -/
def jumpWhileStopped : PlacedUmd := { snBits := 6, sn := 37, before := ⟨4, 7, 7⟩, after_ := ⟨6, 38, 38⟩, buffer := [⟨4, 0, [1, 2], false⟩, ⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], reassembledSns := [5], keeps := [⟨6, 1, [8], true⟩, ⟨37, 0, [9], false⟩], timer := ⟨false, false, true⟩ }
def umDiscardsOutside_with_umSetsTrigger : Agree umDiscardsOutside umSetsTrigger := ⟨jumpWhileStopped, by decide, by decide⟩
def umDiscardsOutside_with_umStartsReassembly : Agree umDiscardsOutside umStartsReassembly := ⟨jumpWhileStopped, by decide, by decide⟩
def umPullsNextReassembly_with_umSetsTrigger : Agree umPullsNextReassembly umSetsTrigger := ⟨jumpWhileStopped, by decide, by decide⟩
def umPullsNextReassembly_with_umStartsReassembly : Agree umPullsNextReassembly umStartsReassembly := ⟨jumpWhileStopped, by decide, by decide⟩
def umSetsTrigger_with_umUpdatesNextHighest : Agree umSetsTrigger umUpdatesNextHighest := ⟨jumpWhileStopped, by decide, by decide⟩
def umStartsReassembly_with_umUpdatesNextHighest : Agree umStartsReassembly umUpdatesNextHighest := ⟨jumpWhileStopped, by decide, by decide⟩
theorem segmentsAgainOnlyIfNeeded_or_segmentsOnlyIfNeeded : Apart segmentsAgainOnlyIfNeeded segmentsOnlyIfNeeded := ⟨fun x h k => by simp_all⟩
theorem considersNacked_or_nackOutsideIgnored : Apart considersNacked nackOutsideIgnored := ⟨fun _ ⟨⟨h, hh, a⟩, _⟩ k => absurd (k h hh) (Nat.not_lt.mpr a)⟩
theorem considersWhenTimeMet_or_timeMetElseIgnored : Apart considersWhenTimeMet timeMetElseIgnored := ⟨fun x h k => by rcases k with k | k <;> simp_all⟩
theorem pollExpiryConsiders_or_pollExpiryElseConsidersNone : Apart pollExpiryConsiders pollExpiryElseConsidersNone := ⟨fun x h k => by rcases h.1 with a | a <;> simp_all⟩

end FiveG.NrRlc
