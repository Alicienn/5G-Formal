import FiveG.Mac.Subjects

/-! Pairs of MAC rules that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Mac

theorem absoluteTaCommand_apart_candidateTaCommand : Apart absoluteTaCommand candidateTaCommand := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_cgSdtTimerExpiry : Apart absoluteTaCommand cgSdtTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_cltmRelease : Apart absoluteTaCommand cltmRelease := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_cltmSwitchTa : Apart absoluteTaCommand cltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_ltmSwitchTa : Apart absoluteTaCommand ltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_posSrsTimerExpiry : Apart absoluteTaCommand posSrsTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_ptagTimerExpiry : Apart absoluteTaCommand ptagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_rachLessHandover : Apart absoluteTaCommand rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_sCellTimerExpiry : Apart absoluteTaCommand sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_taAfterContention : Apart absoluteTaCommand taAfterContention := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_taCommandCe : Apart absoluteTaCommand taCommandCe := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_taInResponseOneTag : Apart absoluteTaCommand taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_taInResponseTwoTags : Apart absoluteTaCommand taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_timingDifferenceStop : Apart absoluteTaCommand timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_twoTagTimerExpiry : Apart absoluteTaCommand twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_uplinkSyncLost : Apart absoluteTaCommand uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_uplinkSyncRegained : Apart absoluteTaCommand uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem absoluteTaCommand_apart_upperLayerTimers : Apart absoluteTaCommand upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem backoffBeforeRetry_apart_lbtFailureHandling : Apart backoffBeforeRetry lbtFailureHandling := ⟨fun x h k => by simp_all⟩
def backoffBeforeRetry_with_switchToFourStep : Agree backoffBeforeRetry switchToFourStep := ⟨{ goodFailure with kind := .msgBWindow, two := true, next4 := some false, next2 := some true }, by decide +kernel⟩
theorem backoffFromResponse_apart_msgBByCRnti : Apart backoffFromResponse msgBByCRnti := ⟨fun x h k => by cases hk : x.kind <;> simp_all⟩
theorem backoffFromResponse_apart_recoveryResponse : Apart backoffFromResponse recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_cgSdtTimerExpiry : Apart candidateTaCommand cgSdtTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_cltmRelease : Apart candidateTaCommand cltmRelease := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_cltmSwitchTa : Apart candidateTaCommand cltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_ltmSwitchTa : Apart candidateTaCommand ltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_posSrsTimerExpiry : Apart candidateTaCommand posSrsTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_ptagTimerExpiry : Apart candidateTaCommand ptagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_rachLessHandover : Apart candidateTaCommand rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_sCellTimerExpiry : Apart candidateTaCommand sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_taAfterContention : Apart candidateTaCommand taAfterContention := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_taCommandCe : Apart candidateTaCommand taCommandCe := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_taInResponseOneTag : Apart candidateTaCommand taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_taInResponseTwoTags : Apart candidateTaCommand taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_timingDifferenceStop : Apart candidateTaCommand timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_twoTagTimerExpiry : Apart candidateTaCommand twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_uplinkSyncLost : Apart candidateTaCommand uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_uplinkSyncRegained : Apart candidateTaCommand uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem candidateTaCommand_apart_upperLayerTimers : Apart candidateTaCommand upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_cltmRelease : Apart cgSdtTimerExpiry cltmRelease := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_cltmSwitchTa : Apart cgSdtTimerExpiry cltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_ltmSwitchTa : Apart cgSdtTimerExpiry ltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_posSrsTimerExpiry : Apart cgSdtTimerExpiry posSrsTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_ptagTimerExpiry : Apart cgSdtTimerExpiry ptagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_rachLessHandover : Apart cgSdtTimerExpiry rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_sCellTimerExpiry : Apart cgSdtTimerExpiry sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_taAfterContention : Apart cgSdtTimerExpiry taAfterContention := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_taCommandCe : Apart cgSdtTimerExpiry taCommandCe := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_taInResponseOneTag : Apart cgSdtTimerExpiry taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_taInResponseTwoTags : Apart cgSdtTimerExpiry taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_timingDifferenceStop : Apart cgSdtTimerExpiry timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_twoTagTimerExpiry : Apart cgSdtTimerExpiry twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_uplinkSyncLost : Apart cgSdtTimerExpiry uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_uplinkSyncRegained : Apart cgSdtTimerExpiry uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem cgSdtTimerExpiry_apart_upperLayerTimers : Apart cgSdtTimerExpiry upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_cltmSwitchTa : Apart cltmRelease cltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_ltmSwitchTa : Apart cltmRelease ltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_posSrsTimerExpiry : Apart cltmRelease posSrsTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_ptagTimerExpiry : Apart cltmRelease ptagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_rachLessHandover : Apart cltmRelease rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_sCellTimerExpiry : Apart cltmRelease sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_taAfterContention : Apart cltmRelease taAfterContention := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_taCommandCe : Apart cltmRelease taCommandCe := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_taInResponseOneTag : Apart cltmRelease taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_taInResponseTwoTags : Apart cltmRelease taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_timingDifferenceStop : Apart cltmRelease timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_twoTagTimerExpiry : Apart cltmRelease twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_uplinkSyncLost : Apart cltmRelease uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_uplinkSyncRegained : Apart cltmRelease uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem cltmRelease_apart_upperLayerTimers : Apart cltmRelease upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_ltmSwitchTa : Apart cltmSwitchTa ltmSwitchTa := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_posSrsTimerExpiry : Apart cltmSwitchTa posSrsTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_ptagTimerExpiry : Apart cltmSwitchTa ptagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_rachLessHandover : Apart cltmSwitchTa rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_sCellTimerExpiry : Apart cltmSwitchTa sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_taAfterContention : Apart cltmSwitchTa taAfterContention := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_taCommandCe : Apart cltmSwitchTa taCommandCe := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_taInResponseOneTag : Apart cltmSwitchTa taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_taInResponseTwoTags : Apart cltmSwitchTa taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_timingDifferenceStop : Apart cltmSwitchTa timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_twoTagTimerExpiry : Apart cltmSwitchTa twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_uplinkSyncLost : Apart cltmSwitchTa uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_uplinkSyncRegained : Apart cltmSwitchTa uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem cltmSwitchTa_apart_upperLayerTimers : Apart cltmSwitchTa upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem contentionTimerExpiry_apart_resolvedByCRnti : Apart contentionTimerExpiry resolvedByCRnti := ⟨fun x h k => by simp_all⟩
theorem contentionTimerExpiry_apart_resolvedByIdentity : Apart contentionTimerExpiry resolvedByIdentity := ⟨fun x h k => by simp_all⟩
theorem contentionTimerExpiry_apart_tooWidePdsch : Apart contentionTimerExpiry tooWidePdsch := ⟨fun x h k => by simp_all⟩
def failureCounts_with_lbtFailureHandling : Agree failureCounts lbtFailureHandling := ⟨{ goodFailure with kind := .lbtMsgA, two := true, cancelled := some true, next4 := some false, next2 := some true }, by decide +kernel⟩
theorem failureMarks_apart_lbtFailureHandling : Apart failureMarks lbtFailureHandling := ⟨fun x h k => by cases hk : x.kind <;> simp_all [Failure.isLbt]⟩
def failureMarks_with_switchToFourStep : Agree failureMarks switchToFourStep := ⟨{ goodFailure with kind := .contention, two := true, flushedMsg3 := some true, next4 := some false, next2 := some true }, by decide +kernel⟩
theorem fallbackRar_apart_firstRarContent : Apart fallbackRar firstRarContent := ⟨fun x h k => by simp_all⟩
def fallbackRar_with_mayStopWindow : Agree fallbackRar mayStopWindow := ⟨{ fallbackRar.respected with stopped := some true }, by decide +kernel⟩
theorem fallbackRar_apart_msgBByCRnti : Apart fallbackRar msgBByCRnti := ⟨fun x h k => by simp_all⟩
theorem fallbackRar_apart_noHarqForRar : Apart fallbackRar noHarqForRar := ⟨fun x h k => by simp_all⟩
theorem fallbackRar_apart_rapidOnlyResponse : Apart fallbackRar rapidOnlyResponse := ⟨fun x h k => by simp_all⟩
theorem fallbackRar_apart_rarActions : Apart fallbackRar rarActions := ⟨fun x h k => by simp_all⟩
theorem fallbackRar_apart_rarMatches : Apart fallbackRar rarMatches := ⟨fun x h k => by simp_all⟩
theorem fallbackRar_apart_rarOutcome : Apart fallbackRar rarOutcome := ⟨fun x h k => by simp_all⟩
theorem fallbackRar_apart_recoveryResponse : Apart fallbackRar recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem fallbackRar_apart_successRar : Apart fallbackRar successRar := ⟨fun x h k => by simp_all⟩
def featureSetSelection_with_msg1RepetitionApplicable : Agree featureSetSelection msg1RepetitionApplicable := ⟨{ msg1RepetitionApplicable.respected with context := { msg1RepetitionApplicable.respected.context with msg1 := some (true, [4]) }, chosen := some "rep4" }, by decide +kernel⟩
theorem featureSetSelection_apart_setSelection : Apart featureSetSelection setSelection := ⟨fun x h k => by simp_all [SetContext.expectedSet]⟩
theorem firstMsgAContent_apart_ltmOrderCompletes : Apart firstMsgAContent ltmOrderCompletes := ⟨fun x h k => by simp_all⟩
def firstMsgAContent_with_physicalInstruction : Agree firstMsgAContent physicalInstruction := ⟨({ two := true, firstMsgA := true, cRntiCe := some true, stored := some true, instructed := some [1, 2, 3, 4, 5, 6, 7] } : Transmission), by decide +kernel⟩
def firstMsgAContent_with_targetPowerFormula : Agree firstMsgAContent targetPowerFormula := ⟨({ two := true, firstMsgA := true, cRntiCe := some true, stored := some true, msgATarget := some (-10200), delta := some 0, ramp := some 2, step := some 200, target := some (-10000) } : Transmission), by decide +kernel⟩
theorem firstRarContent_apart_msgBByCRnti : Apart firstRarContent msgBByCRnti := ⟨fun x h k => by simp_all⟩
theorem firstRarContent_apart_rapidOnlyResponse : Apart firstRarContent rapidOnlyResponse := ⟨fun x h k => by simp_all⟩
theorem firstRarContent_apart_recoveryResponse : Apart firstRarContent recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem firstRarContent_apart_successRar : Apart firstRarContent successRar := ⟨fun x h k => by simp_all⟩
theorem lbtFailureHandling_apart_msg1StepUp : Apart lbtFailureHandling msg1StepUp := ⟨fun x h k => by cases hk : x.kind <;> simp_all [Failure.isLbt, Failure.stepsUp]⟩
def lbtFailureHandling_with_nextAttempt : Agree lbtFailureHandling nextAttempt := ⟨{ goodFailure with kind := .lbtMsgA, two := true, cancelled := some true, next4 := some false, next2 := some true }, by decide +kernel⟩
def lbtFailureHandling_with_problemAtMaximum : Agree lbtFailureHandling problemAtMaximum := ⟨{ goodFailure with kind := .lbtMsgA, two := true, cancelled := some true, next4 := some false, next2 := some true }, by decide +kernel⟩
theorem lbtFailureHandling_apart_roTypeChange : Apart lbtFailureHandling roTypeChange := ⟨fun x h k => by cases hk : x.kind <;> simp_all [Failure.isLbt]⟩
def lbtFailureHandling_with_switchToFourStep : Agree lbtFailureHandling switchToFourStep := ⟨{ goodFailure with kind := .lbtMsgA, two := true, cancelled := some true, next4 := some false, next2 := some true }, by decide +kernel⟩
def lbtFailureHandling_with_unsuccessfulAtMaximum : Agree lbtFailureHandling unsuccessfulAtMaximum := ⟨{ goodFailure with kind := .lbtMsgA, two := true, cancelled := some true, next4 := some false, next2 := some true }, by decide +kernel⟩
theorem ltmSwitchTa_apart_posSrsTimerExpiry : Apart ltmSwitchTa posSrsTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_ptagTimerExpiry : Apart ltmSwitchTa ptagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_rachLessHandover : Apart ltmSwitchTa rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_sCellTimerExpiry : Apart ltmSwitchTa sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_taAfterContention : Apart ltmSwitchTa taAfterContention := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_taCommandCe : Apart ltmSwitchTa taCommandCe := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_taInResponseOneTag : Apart ltmSwitchTa taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_taInResponseTwoTags : Apart ltmSwitchTa taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_timingDifferenceStop : Apart ltmSwitchTa timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_twoTagTimerExpiry : Apart ltmSwitchTa twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_uplinkSyncLost : Apart ltmSwitchTa uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_uplinkSyncRegained : Apart ltmSwitchTa uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem ltmSwitchTa_apart_upperLayerTimers : Apart ltmSwitchTa upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem mayStopWindow_apart_msgBByCRnti : Apart mayStopWindow msgBByCRnti := ⟨fun x h k => by cases hk : x.kind <;> simp_all⟩
def mayStopWindow_with_rapidOnlyResponse : Agree mayStopWindow rapidOnlyResponse := ⟨{ rapidOnlyResponse.respected with stopped := some true }, by decide +kernel⟩
theorem mayStopWindow_apart_recoveryResponse : Apart mayStopWindow recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem mayStopWindow_apart_successRar : Apart mayStopWindow successRar := ⟨fun x h k => by simp_all⟩
def msg1StepUp_with_roTypeChange : Agree msg1StepUp roTypeChange := ⟨msg1StepUp.respected, by decide +kernel⟩
theorem msg1StepUp_apart_switchToFourStep : Apart msg1StepUp switchToFourStep := ⟨fun x h k => by cases hk : x.kind <;> simp_all [Failure.isLbt, Failure.stepsUp]⟩
theorem msgBByCRnti_apart_noHarqForRar : Apart msgBByCRnti noHarqForRar := ⟨fun x h k => by simp_all⟩
theorem msgBByCRnti_apart_rapidOnlyResponse : Apart msgBByCRnti rapidOnlyResponse := ⟨fun x h k => by simp_all⟩
theorem msgBByCRnti_apart_rarActions : Apart msgBByCRnti rarActions := ⟨fun x h k => by simp_all⟩
theorem msgBByCRnti_apart_rarMatches : Apart msgBByCRnti rarMatches := ⟨fun x h k => by simp_all⟩
theorem msgBByCRnti_apart_rarOutcome : Apart msgBByCRnti rarOutcome := ⟨fun x h k => by simp_all⟩
theorem msgBByCRnti_apart_recoveryResponse : Apart msgBByCRnti recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem msgBByCRnti_apart_successRar : Apart msgBByCRnti successRar := ⟨fun x h k => by simp_all⟩
theorem noHarqForRar_apart_recoveryResponse : Apart noHarqForRar recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem noHarqForRar_apart_successRar : Apart noHarqForRar successRar := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_ptagTimerExpiry : Apart posSrsTimerExpiry ptagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_rachLessHandover : Apart posSrsTimerExpiry rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_sCellTimerExpiry : Apart posSrsTimerExpiry sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_taAfterContention : Apart posSrsTimerExpiry taAfterContention := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_taCommandCe : Apart posSrsTimerExpiry taCommandCe := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_taInResponseOneTag : Apart posSrsTimerExpiry taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_taInResponseTwoTags : Apart posSrsTimerExpiry taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_timingDifferenceStop : Apart posSrsTimerExpiry timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_twoTagTimerExpiry : Apart posSrsTimerExpiry twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_uplinkSyncLost : Apart posSrsTimerExpiry uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_uplinkSyncRegained : Apart posSrsTimerExpiry uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem posSrsTimerExpiry_apart_upperLayerTimers : Apart posSrsTimerExpiry upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_rachLessHandover : Apart ptagTimerExpiry rachLessHandover := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_sCellTimerExpiry : Apart ptagTimerExpiry sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_taAfterContention : Apart ptagTimerExpiry taAfterContention := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_taCommandCe : Apart ptagTimerExpiry taCommandCe := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_taInResponseOneTag : Apart ptagTimerExpiry taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_taInResponseTwoTags : Apart ptagTimerExpiry taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_timingDifferenceStop : Apart ptagTimerExpiry timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_twoTagTimerExpiry : Apart ptagTimerExpiry twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_uplinkSyncLost : Apart ptagTimerExpiry uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_uplinkSyncRegained : Apart ptagTimerExpiry uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem ptagTimerExpiry_apart_upperLayerTimers : Apart ptagTimerExpiry upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_sCellTimerExpiry : Apart rachLessHandover sCellTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_taAfterContention : Apart rachLessHandover taAfterContention := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_taCommandCe : Apart rachLessHandover taCommandCe := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_taInResponseOneTag : Apart rachLessHandover taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_taInResponseTwoTags : Apart rachLessHandover taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_timingDifferenceStop : Apart rachLessHandover timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_twoTagTimerExpiry : Apart rachLessHandover twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_uplinkSyncLost : Apart rachLessHandover uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_uplinkSyncRegained : Apart rachLessHandover uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem rachLessHandover_apart_upperLayerTimers : Apart rachLessHandover upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem rapidOnlyResponse_apart_rarActions : Apart rapidOnlyResponse rarActions := ⟨fun x h k => by simp_all⟩
theorem rapidOnlyResponse_apart_rarOutcome : Apart rapidOnlyResponse rarOutcome := ⟨fun x h k => by simp_all⟩
theorem rapidOnlyResponse_apart_recoveryResponse : Apart rapidOnlyResponse recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem rapidOnlyResponse_apart_successRar : Apart rapidOnlyResponse successRar := ⟨fun x h k => by simp_all⟩
theorem rarActions_apart_recoveryResponse : Apart rarActions recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem rarActions_apart_successRar : Apart rarActions successRar := ⟨fun x h k => by simp_all⟩
theorem rarMatches_apart_recoveryResponse : Apart rarMatches recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem rarMatches_apart_successRar : Apart rarMatches successRar := ⟨fun x h k => by simp_all⟩
theorem rarOutcome_apart_recoveryResponse : Apart rarOutcome recoveryResponse := ⟨fun x h k => by simp_all⟩
theorem rarOutcome_apart_successRar : Apart rarOutcome successRar := ⟨fun x h k => by simp_all⟩
theorem recoveryResponse_apart_successRar : Apart recoveryResponse successRar := ⟨fun x h k => by simp_all⟩
theorem resolvedByCRnti_apart_resolvedByIdentity : Apart resolvedByCRnti resolvedByIdentity := ⟨fun x h k => by simp_all⟩
theorem resolvedByCRnti_apart_tooWidePdsch : Apart resolvedByCRnti tooWidePdsch := ⟨fun x h k => by simp_all⟩
theorem resolvedByIdentity_apart_tooWidePdsch : Apart resolvedByIdentity tooWidePdsch := ⟨fun x h k => by simp_all⟩
theorem roTypeChange_apart_switchToFourStep : Apart roTypeChange switchToFourStep := ⟨fun x h k => by cases hk : x.kind <;> simp_all [Failure.isLbt]⟩
theorem sCellTimerExpiry_apart_taAfterContention : Apart sCellTimerExpiry taAfterContention := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_taCommandCe : Apart sCellTimerExpiry taCommandCe := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_taInResponseOneTag : Apart sCellTimerExpiry taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_taInResponseTwoTags : Apart sCellTimerExpiry taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_timingDifferenceStop : Apart sCellTimerExpiry timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_twoTagTimerExpiry : Apart sCellTimerExpiry twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_uplinkSyncLost : Apart sCellTimerExpiry uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_uplinkSyncRegained : Apart sCellTimerExpiry uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem sCellTimerExpiry_apart_upperLayerTimers : Apart sCellTimerExpiry upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_taCommandCe : Apart taAfterContention taCommandCe := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_taInResponseOneTag : Apart taAfterContention taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_taInResponseTwoTags : Apart taAfterContention taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_timingDifferenceStop : Apart taAfterContention timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_twoTagTimerExpiry : Apart taAfterContention twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_uplinkSyncLost : Apart taAfterContention uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_uplinkSyncRegained : Apart taAfterContention uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem taAfterContention_apart_upperLayerTimers : Apart taAfterContention upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem taCommandCe_apart_taInResponseOneTag : Apart taCommandCe taInResponseOneTag := ⟨fun x h k => by simp_all⟩
theorem taCommandCe_apart_taInResponseTwoTags : Apart taCommandCe taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem taCommandCe_apart_timingDifferenceStop : Apart taCommandCe timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem taCommandCe_apart_twoTagTimerExpiry : Apart taCommandCe twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem taCommandCe_apart_uplinkSyncLost : Apart taCommandCe uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem taCommandCe_apart_uplinkSyncRegained : Apart taCommandCe uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem taCommandCe_apart_upperLayerTimers : Apart taCommandCe upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem taInResponseOneTag_apart_taInResponseTwoTags : Apart taInResponseOneTag taInResponseTwoTags := ⟨fun x h k => by simp_all⟩
theorem taInResponseOneTag_apart_timingDifferenceStop : Apart taInResponseOneTag timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem taInResponseOneTag_apart_twoTagTimerExpiry : Apart taInResponseOneTag twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem taInResponseOneTag_apart_uplinkSyncLost : Apart taInResponseOneTag uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem taInResponseOneTag_apart_uplinkSyncRegained : Apart taInResponseOneTag uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem taInResponseOneTag_apart_upperLayerTimers : Apart taInResponseOneTag upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem taInResponseTwoTags_apart_timingDifferenceStop : Apart taInResponseTwoTags timingDifferenceStop := ⟨fun x h k => by simp_all⟩
theorem taInResponseTwoTags_apart_twoTagTimerExpiry : Apart taInResponseTwoTags twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem taInResponseTwoTags_apart_uplinkSyncLost : Apart taInResponseTwoTags uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem taInResponseTwoTags_apart_uplinkSyncRegained : Apart taInResponseTwoTags uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem taInResponseTwoTags_apart_upperLayerTimers : Apart taInResponseTwoTags upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem timingDifferenceStop_apart_twoTagTimerExpiry : Apart timingDifferenceStop twoTagTimerExpiry := ⟨fun x h k => by simp_all⟩
theorem timingDifferenceStop_apart_uplinkSyncLost : Apart timingDifferenceStop uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem timingDifferenceStop_apart_uplinkSyncRegained : Apart timingDifferenceStop uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem timingDifferenceStop_apart_upperLayerTimers : Apart timingDifferenceStop upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem twoTagTimerExpiry_apart_uplinkSyncLost : Apart twoTagTimerExpiry uplinkSyncLost := ⟨fun x h k => by simp_all⟩
theorem twoTagTimerExpiry_apart_uplinkSyncRegained : Apart twoTagTimerExpiry uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem twoTagTimerExpiry_apart_upperLayerTimers : Apart twoTagTimerExpiry upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem typeBfrParameters_apart_typeMsgAStep : Apart typeBfrParameters typeMsgAStep := ⟨fun x h k => by simp_all⟩
theorem typeBfrParameters_apart_typeMsgATransMax : Apart typeBfrParameters typeMsgATransMax := ⟨fun x h k => by simp_all⟩
theorem typeMsgAStep_apart_typeOffsetAfterSwitch : Apart typeMsgAStep typeOffsetAfterSwitch := ⟨fun x h k => by simp_all⟩
theorem typeMsgATransMax_apart_typeOffsetAfterSwitch : Apart typeMsgATransMax typeOffsetAfterSwitch := ⟨fun x h k => by simp_all⟩
theorem uplinkSyncLost_apart_uplinkSyncRegained : Apart uplinkSyncLost uplinkSyncRegained := ⟨fun x h k => by simp_all⟩
theorem uplinkSyncLost_apart_upperLayerTimers : Apart uplinkSyncLost upperLayerTimers := ⟨fun x h k => by simp_all⟩
theorem uplinkSyncRegained_apart_upperLayerTimers : Apart uplinkSyncRegained upperLayerTimers := ⟨fun x h k => by simp_all⟩
def deltaPreambleSelected_with_firstMsgAContent : Agree deltaPreambleSelected firstMsgAContent := ⟨{ firstMsgAContent.respected with instructed := some [1, 2, 3, 4, 5, 6, 7] }, by decide +kernel⟩

end FiveG.Mac
