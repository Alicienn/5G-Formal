import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem mayGiveRejectBackOff_or_specificRejectCauses : Apart mayGiveRejectBackOff specificRejectCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReleaseRequestCause_or_pendingAfterReleaseRequest : Apart mayGiveReleaseRequestCause pendingAfterReleaseRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReleaseRequestCause_or_releaseCauseForErrors : Apart mayGiveReleaseRequestCause releaseCauseForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_mayIndicateRtpmmii : Apart mayIndicatePortTransfer mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_mayLeaveOutUnchangedStatus : Apart mayIndicatePortTransfer mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_mayRequestRds : Apart mayIndicatePortTransfer mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_mbsContainerInRequest : Apart mayIndicatePortTransfer mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_mh6BitAfterS1 : Apart mayIndicatePortTransfer mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_neverRqosAgain : Apart mayIndicatePortTransfer neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_noDelayBudgetOtherwise : Apart mayIndicatePortTransfer noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_noPortTransferBitWithoutSupport : Apart mayIndicatePortTransfer noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_noRdsRequestWithoutSupport : Apart mayIndicatePortTransfer noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_noRenegotiationWithoutOffer : Apart mayIndicatePortTransfer noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_noRtpmmiiWithoutSupport : Apart mayIndicatePortTransfer noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_onlyOwnFilters : Apart mayIndicatePortTransfer onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_portContainerInModification : Apart mayIndicatePortTransfer portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_qfiOfRequest : Apart mayIndicatePortTransfer qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_qriOfRequest : Apart mayIndicatePortTransfer qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_rediscoveryAfterS1 : Apart mayIndicatePortTransfer rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_requestsQosHandling : Apart mayIndicatePortTransfer requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_rqosBitAfterS1 : Apart mayIndicatePortTransfer rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_rqosBitAtRevocation : Apart mayIndicatePortTransfer rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_sessionTypeFromStack : Apart mayIndicatePortTransfer sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicatePortTransfer_or_urspReportsInModification : Apart mayIndicatePortTransfer urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_mayLeaveOutUnchangedStatus : Apart mayIndicateRtpmmii mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_mayRequestRds : Apart mayIndicateRtpmmii mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_mbsContainerInRequest : Apart mayIndicateRtpmmii mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_mh6BitAfterS1 : Apart mayIndicateRtpmmii mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_neverRqosAgain : Apart mayIndicateRtpmmii neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_noDelayBudgetOtherwise : Apart mayIndicateRtpmmii noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_noPortTransferBitWithoutSupport : Apart mayIndicateRtpmmii noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_noRdsRequestWithoutSupport : Apart mayIndicateRtpmmii noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_noRenegotiationWithoutOffer : Apart mayIndicateRtpmmii noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_noRtpmmiiWithoutSupport : Apart mayIndicateRtpmmii noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_onlyOwnFilters : Apart mayIndicateRtpmmii onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_portContainerInModification : Apart mayIndicateRtpmmii portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_qfiOfRequest : Apart mayIndicateRtpmmii qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_qriOfRequest : Apart mayIndicateRtpmmii qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_rediscoveryAfterS1 : Apart mayIndicateRtpmmii rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_requestsQosHandling : Apart mayIndicateRtpmmii requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_rqosBitAfterS1 : Apart mayIndicateRtpmmii rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_rqosBitAtRevocation : Apart mayIndicateRtpmmii rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_sessionTypeFromStack : Apart mayIndicateRtpmmii sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateRtpmmii_or_urspReportsInModification : Apart mayIndicateRtpmmii urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayJoinAfterZeroTimer_or_releaseCollisionAtUe : Apart mayJoinAfterZeroTimer releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayJoinAfterZeroTimer_or_releaseCommandWinsOverModification : Apart mayJoinAfterZeroTimer releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_mbsContainerInRequest : Apart mayLeaveOutUnchangedStatus mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_mh6BitAfterS1 : Apart mayLeaveOutUnchangedStatus mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_neverRqosAgain : Apart mayLeaveOutUnchangedStatus neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayLeaveOutUnchangedStatus_or_noDelayBudgetOtherwise : Apart mayLeaveOutUnchangedStatus noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
