import FiveG.Nas.Session.Addresses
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

theorem mayAskMaUpgrade_or_urspReportsInModification : Apart mayAskMaUpgrade urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskOneDeletion_or_releaseCollisionAtUe : Apart mayAskOneDeletion releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskOneDeletion_or_releaseCommandWinsOverModification : Apart mayAskOneDeletion releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_mayGiveDelayBudget : Apart mayAskRedundancy mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_mayIndicatePortTransfer : Apart mayAskRedundancy mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_mayIndicateRtpmmii : Apart mayAskRedundancy mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_mbsContainerInRequest : Apart mayAskRedundancy mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_mh6BitAfterS1 : Apart mayAskRedundancy mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_neverRqosAgain : Apart mayAskRedundancy neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_noDelayBudgetOtherwise : Apart mayAskRedundancy noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_noPortTransferBitWithoutSupport : Apart mayAskRedundancy noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_noRenegotiationWithoutOffer : Apart mayAskRedundancy noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_noRtpmmiiWithoutSupport : Apart mayAskRedundancy noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_onlyOwnFilters : Apart mayAskRedundancy onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_portContainerInModification : Apart mayAskRedundancy portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_qfiOfRequest : Apart mayAskRedundancy qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_qriOfRequest : Apart mayAskRedundancy qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_rediscoveryAfterS1 : Apart mayAskRedundancy rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_requestsQosHandling : Apart mayAskRedundancy requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_rqosBitAfterS1 : Apart mayAskRedundancy rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_rqosBitAtRevocation : Apart mayAskRedundancy rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskRedundancy_or_urspReportsInModification : Apart mayAskRedundancy urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_mayIndicatePortTransfer : Apart mayGiveDelayBudget mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_mayIndicateRtpmmii : Apart mayGiveDelayBudget mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_mayLeaveOutUnchangedStatus : Apart mayGiveDelayBudget mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_mayRequestRds : Apart mayGiveDelayBudget mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_mbsContainerInRequest : Apart mayGiveDelayBudget mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_mh6BitAfterS1 : Apart mayGiveDelayBudget mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_neverRqosAgain : Apart mayGiveDelayBudget neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_noDelayBudgetOtherwise : Apart mayGiveDelayBudget noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_noPortTransferBitWithoutSupport : Apart mayGiveDelayBudget noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_noRdsRequestWithoutSupport : Apart mayGiveDelayBudget noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_noRenegotiationWithoutOffer : Apart mayGiveDelayBudget noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_noRtpmmiiWithoutSupport : Apart mayGiveDelayBudget noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_onlyOwnFilters : Apart mayGiveDelayBudget onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_portContainerInModification : Apart mayGiveDelayBudget portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_qfiOfRequest : Apart mayGiveDelayBudget qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_qriOfRequest : Apart mayGiveDelayBudget qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_rediscoveryAfterS1 : Apart mayGiveDelayBudget rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_requestsQosHandling : Apart mayGiveDelayBudget requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_rqosBitAfterS1 : Apart mayGiveDelayBudget rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_rqosBitAtRevocation : Apart mayGiveDelayBudget rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_sessionTypeFromStack : Apart mayGiveDelayBudget sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDelayBudget_or_urspReportsInModification : Apart mayGiveDelayBudget urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveLifetimeUp_or_releaseCollisionAtUe : Apart mayGiveLifetimeUp releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveLifetimeUp_or_releaseCommandWinsOverModification : Apart mayGiveLifetimeUp releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveMbsStartUp_or_releaseCollisionAtUe : Apart mayGiveMbsStartUp releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveMbsStartUp_or_releaseCommandWinsOverModification : Apart mayGiveMbsStartUp releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRejectBackOff_or_noCongestionCauseForDataOff : Apart mayGiveRejectBackOff noCongestionCauseForDataOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRejectBackOff_or_noRejectBackOffForPriority : Apart mayGiveRejectBackOff noRejectBackOffForPriority := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
