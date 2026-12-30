import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Qos
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem mayRequestRds_or_requestsQosHandling : Apart mayRequestRds requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_rqosBitAfterS1 : Apart mayRequestRds rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_rqosBitAtRevocation : Apart mayRequestRds rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRequestRds_or_urspReportsInModification : Apart mayRequestRds urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayResendModificationAfterCut_or_mayResendReleaseAfterCut : Apart mayResendModificationAfterCut mayResendReleaseAfterCut := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayResendModificationAfterCut_or_noImmediateResendOtherwise : Apart mayResendModificationAfterCut noImmediateResendOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayResendReleaseAfterCut_or_noImmediateResendOtherwise : Apart mayResendReleaseAfterCut noImmediateResendOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRetryAfterHandover_or_rejectsAfterUnforwardedCommand : Apart mayRetryAfterHandover rejectsAfterUnforwardedCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRevokeReflectiveQos_or_noRevokingModificationWhileHeld : Apart mayRevokeReflectiveQos noRevokingModificationWhileHeld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRevokeReflectiveQos_or_releasesInsteadOfRevoking : Apart mayRevokeReflectiveQos releasesInsteadOfRevoking := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayUseDescriptionsOfCommand_or_releaseCollisionAtUe : Apart mayUseDescriptionsOfCommand releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayUseDescriptionsOfCommand_or_releaseCommandWinsOverModification : Apart mayUseDescriptionsOfCommand releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_mh6BitAfterS1 : Apart mbsContainerInRequest mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_neverRqosAgain : Apart mbsContainerInRequest neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_noDelayBudgetOtherwise : Apart mbsContainerInRequest noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_noPortTransferBitWithoutSupport : Apart mbsContainerInRequest noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_noRdsRequestWithoutSupport : Apart mbsContainerInRequest noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_noRenegotiationWithoutOffer : Apart mbsContainerInRequest noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_noRtpmmiiWithoutSupport : Apart mbsContainerInRequest noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_onlyOwnFilters : Apart mbsContainerInRequest onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_portContainerInModification : Apart mbsContainerInRequest portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_qfiOfRequest : Apart mbsContainerInRequest qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_qriOfRequest : Apart mbsContainerInRequest qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_rediscoveryAfterS1 : Apart mbsContainerInRequest rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_requestsQosHandling : Apart mbsContainerInRequest requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_rqosBitAfterS1 : Apart mbsContainerInRequest rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_rqosBitAtRevocation : Apart mbsContainerInRequest rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_sessionTypeFromStack : Apart mbsContainerInRequest sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsContainerInRequest_or_urspReportsInModification : Apart mbsContainerInRequest urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsOutcomeAtReject_or_noBackOffWhenIgnored : Apart mbsOutcomeAtReject noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsOutcomeAtReject_or_passesErrorCauseUp : Apart mbsOutcomeAtReject passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsOutcomeAtReject_or_retryTimerFor32And33 : Apart mbsOutcomeAtReject retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsOutcomeAtReject_or_stopsTimerAt31 : Apart mbsOutcomeAtReject stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsOutcomeAtReject_or_takesCongestionBackOff : Apart mbsOutcomeAtReject takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mbsOutcomeAtReject_or_takesRejectBackOff : Apart mbsOutcomeAtReject takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_neverRqosAgain : Apart mh6BitAfterS1 neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_noDelayBudgetOtherwise : Apart mh6BitAfterS1 noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_noPortTransferBitWithoutSupport : Apart mh6BitAfterS1 noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_noRdsRequestWithoutSupport : Apart mh6BitAfterS1 noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_noRenegotiationWithoutOffer : Apart mh6BitAfterS1 noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_noRtpmmiiWithoutSupport : Apart mh6BitAfterS1 noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_onlyOwnFilters : Apart mh6BitAfterS1 onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_portContainerInModification : Apart mh6BitAfterS1 portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_qfiOfRequest : Apart mh6BitAfterS1 qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_qriOfRequest : Apart mh6BitAfterS1 qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_rediscoveryAfterS1 : Apart mh6BitAfterS1 rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_requestsQosHandling : Apart mh6BitAfterS1 requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_rqosBitAfterS1 : Apart mh6BitAfterS1 rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_rqosBitAtRevocation : Apart mh6BitAfterS1 rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mh6BitAfterS1_or_sessionTypeFromStack : Apart mh6BitAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
