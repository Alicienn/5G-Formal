import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem mayLeaveOutUnchangedStatus_or_noPortTransferBitWithoutSupport : Apart mayLeaveOutUnchangedStatus noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_noRenegotiationWithoutOffer : Apart mayLeaveOutUnchangedStatus noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_noRtpmmiiWithoutSupport : Apart mayLeaveOutUnchangedStatus noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_onlyOwnFilters : Apart mayLeaveOutUnchangedStatus onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_portContainerInModification : Apart mayLeaveOutUnchangedStatus portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_qfiOfRequest : Apart mayLeaveOutUnchangedStatus qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_qriOfRequest : Apart mayLeaveOutUnchangedStatus qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_rediscoveryAfterS1 : Apart mayLeaveOutUnchangedStatus rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_requestsQosHandling : Apart mayLeaveOutUnchangedStatus requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_rqosBitAfterS1 : Apart mayLeaveOutUnchangedStatus rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_rqosBitAtRevocation : Apart mayLeaveOutUnchangedStatus rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_urspReportsInModification : Apart mayLeaveOutUnchangedStatus urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayMarkL4s_or_releaseCollisionAtUe : Apart mayMarkL4s releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayMarkL4s_or_releaseCommandWinsOverModification : Apart mayMarkL4s releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_mayReleaseAt31 : Apart mayModifyAfterZeroBackOff mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_mbsOutcomeAtReject : Apart mayModifyAfterZeroBackOff mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_noBackOffWhenIgnored : Apart mayModifyAfterZeroBackOff noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_passesErrorCauseUp : Apart mayModifyAfterZeroBackOff passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_retryTimerFor32And33 : Apart mayModifyAfterZeroBackOff retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_stopsTimerAt31 : Apart mayModifyAfterZeroBackOff stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_takesCongestionBackOff : Apart mayModifyAfterZeroBackOff takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyAfterZeroBackOff_or_takesRejectBackOff : Apart mayModifyAfterZeroBackOff takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayModifyInNewNetwork_or_mayNotRetryInEquivalent : Apart mayModifyInNewNetwork mayNotRetryInEquivalent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def mayModifyInNewNetwork_with_s1BackOffNoBarrier : Agree mayModifyInNewNetwork s1BackOffNoBarrier := ⟨{ facts := [(backOffOfLeftNetwork, true), (holdsTimer s1BackOff, true), (s1BackOffAllowsN1, true), (backOffForNewNetwork, false)], deed := initiates ueModificationProc, done := true }, by decide +kernel⟩
theorem mayNotRetryInEquivalent_or_s1BackOffNoBarrier : Apart mayNotRetryInEquivalent s1BackOffNoBarrier := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseAt31_or_mbsOutcomeAtReject : Apart mayReleaseAt31 mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseAt31_or_noBackOffWhenIgnored : Apart mayReleaseAt31 noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseAt31_or_passesErrorCauseUp : Apart mayReleaseAt31 passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseAt31_or_retryTimerFor32And33 : Apart mayReleaseAt31 retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseAt31_or_stopsTimerAt31 : Apart mayReleaseAt31 stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseAt31_or_takesCongestionBackOff : Apart mayReleaseAt31 takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseAt31_or_takesRejectBackOff : Apart mayReleaseAt31 takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseDespiteBackOff_or_noAuthRetryWhileHeld : Apart mayReleaseDespiteBackOff noAuthRetryWhileHeld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseDespiteBackOff_or_noCiotWhileCongested : Apart mayReleaseDespiteBackOff noCiotWhileCongested := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseDespiteBackOff_or_noModificationAfterS1Refusal : Apart mayReleaseDespiteBackOff noModificationAfterS1Refusal := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseDespiteBackOff_or_noModificationForEmergency : Apart mayReleaseDespiteBackOff noModificationForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseDespiteBackOff_or_smContextFirst : Apart mayReleaseDespiteBackOff smContextFirst := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReleaseDespiteBackOff_or_smOnlyWithMmContext : Apart mayReleaseDespiteBackOff smOnlyWithMmContext := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_mbsContainerInRequest : Apart mayRequestRds mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_mh6BitAfterS1 : Apart mayRequestRds mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_neverRqosAgain : Apart mayRequestRds neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_noDelayBudgetOtherwise : Apart mayRequestRds noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_noPortTransferBitWithoutSupport : Apart mayRequestRds noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_noRenegotiationWithoutOffer : Apart mayRequestRds noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_noRtpmmiiWithoutSupport : Apart mayRequestRds noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_onlyOwnFilters : Apart mayRequestRds onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_portContainerInModification : Apart mayRequestRds portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_qfiOfRequest : Apart mayRequestRds qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_qriOfRequest : Apart mayRequestRds qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_rediscoveryAfterS1 : Apart mayRequestRds rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
