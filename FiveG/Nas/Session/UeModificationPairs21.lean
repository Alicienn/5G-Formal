import FiveG.Nas.Session.Addresses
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

theorem keepsModificationBackOff_or_mayNotRetryInEquivalent : Apart keepsModificationBackOff mayNotRetryInEquivalent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsModificationBackOff_or_s1BackOffNoBarrier : Apart keepsModificationBackOff s1BackOffNoBarrier := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem leavesMbsAfterRestrictedRelease_or_registersAfterLocalReleaseAt31 : Apart leavesMbsAfterRestrictedRelease registersAfterLocalReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem leavesMbsAtRelease_or_releaseCollisionAtUe : Apart leavesMbsAtRelease releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem leavesMbsAtRelease_or_releaseCommandWinsOverModification : Apart leavesMbsAtRelease releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem localReleaseAt43_or_mayAskAgainAfterCongestion : Apart localReleaseAt43 mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem localReleaseAt43_or_mayModifyAfterZeroBackOff : Apart localReleaseAt43 mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def localReleaseAt43_with_mayReleaseAt31 : Agree localReleaseAt43 mayReleaseAt31 := ⟨{ facts := [(smMessageIs modificationRejectName, true), (smCauseIs 43, true), (smCauseIs 31, true), (askedRuleDeletion, true), (smMessageIs releaseRejectName, false)], deed := releasesLocally, done := true }, by decide +kernel⟩
theorem localReleaseAt43_or_mbsOutcomeAtReject : Apart localReleaseAt43 mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem localReleaseAt43_or_noBackOffWhenIgnored : Apart localReleaseAt43 noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem localReleaseAt43_or_passesErrorCauseUp : Apart localReleaseAt43 passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem localReleaseAt43_or_retryTimerFor32And33 : Apart localReleaseAt43 retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def localReleaseAt43_with_stopsTimerAt31 : Agree localReleaseAt43 stopsTimerAt31 := ⟨{ facts := [(smMessageIs modificationRejectName, true), (smCauseIs 43, true), (smCauseIs 31, true), (askedRuleDeletion, true), (smMessageIs releaseRejectName, false)], deed := stops t3581, done := true }, by decide +kernel⟩
theorem localReleaseAt43_or_takesCongestionBackOff : Apart localReleaseAt43 takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem localReleaseAt43_or_takesRejectBackOff : Apart localReleaseAt43 takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_mayModifyAfterZeroBackOff : Apart mayAskAgainAfterCongestion mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_mayReleaseAt31 : Apart mayAskAgainAfterCongestion mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_mbsOutcomeAtReject : Apart mayAskAgainAfterCongestion mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_noBackOffWhenIgnored : Apart mayAskAgainAfterCongestion noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_passesErrorCauseUp : Apart mayAskAgainAfterCongestion passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_retryTimerFor32And33 : Apart mayAskAgainAfterCongestion retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_stopsTimerAt31 : Apart mayAskAgainAfterCongestion stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_takesCongestionBackOff : Apart mayAskAgainAfterCongestion takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterCongestion_or_takesRejectBackOff : Apart mayAskAgainAfterCongestion takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterRelease_or_releaseCollisionAtUe : Apart mayAskAgainAfterRelease releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterRelease_or_releaseCommandWinsOverModification : Apart mayAskAgainAfterRelease releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskAgainAfterUnforwarded_or_takesUnforwardedBackOff : Apart mayAskAgainAfterUnforwarded takesUnforwardedBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mayAskRedundancy : Apart mayAskMaUpgrade mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mayGiveDelayBudget : Apart mayAskMaUpgrade mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mayIndicatePortTransfer : Apart mayAskMaUpgrade mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mayIndicateRtpmmii : Apart mayAskMaUpgrade mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mayLeaveOutUnchangedStatus : Apart mayAskMaUpgrade mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mayRequestRds : Apart mayAskMaUpgrade mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mbsContainerInRequest : Apart mayAskMaUpgrade mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_mh6BitAfterS1 : Apart mayAskMaUpgrade mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_neverRqosAgain : Apart mayAskMaUpgrade neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_noDelayBudgetOtherwise : Apart mayAskMaUpgrade noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_noPortTransferBitWithoutSupport : Apart mayAskMaUpgrade noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_noRdsRequestWithoutSupport : Apart mayAskMaUpgrade noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_noRenegotiationWithoutOffer : Apart mayAskMaUpgrade noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_noRtpmmiiWithoutSupport : Apart mayAskMaUpgrade noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_onlyOwnFilters : Apart mayAskMaUpgrade onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_portContainerInModification : Apart mayAskMaUpgrade portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_qfiOfRequest : Apart mayAskMaUpgrade qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_qriOfRequest : Apart mayAskMaUpgrade qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_rediscoveryAfterS1 : Apart mayAskMaUpgrade rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_requestsQosHandling : Apart mayAskMaUpgrade requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_rqosBitAfterS1 : Apart mayAskMaUpgrade rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_rqosBitAtRevocation : Apart mayAskMaUpgrade rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskMaUpgrade_or_sessionTypeFromStack : Apart mayAskMaUpgrade sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
