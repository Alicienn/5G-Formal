import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem causeInDeletionRequest_or_ignoresCommandDuringRelease : Apart causeInDeletionRequest ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeInDeletionRequest_or_releaseCollisionAtUe : Apart causeInDeletionRequest releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeInDeletionRequest_or_releaseCommandWinsOverModification : Apart causeInDeletionRequest releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_compressionRenegotiation : Apart causeWhenDeletingForErrors compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_dataOffStatusInModification : Apart causeWhenDeletingForErrors dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_deviceInfoAlone : Apart causeWhenDeletingForErrors deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_deviceInfoInModification : Apart causeWhenDeletingForErrors deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_dnsRequestAfterS1 : Apart causeWhenDeletingForErrors dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_edcAfterS1 : Apart causeWhenDeletingForErrors edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_filterNumberAfterS1 : Apart causeWhenDeletingForErrors filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_givesDataOffStatusInRequests : Apart causeWhenDeletingForErrors givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_indicatesEdgeSupport : Apart causeWhenDeletingForErrors indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_indicatesMultiHoming : Apart causeWhenDeletingForErrors indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_integrityRateAfterS1 : Apart causeWhenDeletingForErrors integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mayAskMaUpgrade : Apart causeWhenDeletingForErrors mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mayAskRedundancy : Apart causeWhenDeletingForErrors mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mayGiveDelayBudget : Apart causeWhenDeletingForErrors mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mayIndicatePortTransfer : Apart causeWhenDeletingForErrors mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mayIndicateRtpmmii : Apart causeWhenDeletingForErrors mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mayLeaveOutUnchangedStatus : Apart causeWhenDeletingForErrors mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mayRequestRds : Apart causeWhenDeletingForErrors mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mbsContainerInRequest : Apart causeWhenDeletingForErrors mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_mh6BitAfterS1 : Apart causeWhenDeletingForErrors mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_neverRqosAgain : Apart causeWhenDeletingForErrors neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_noDelayBudgetOtherwise : Apart causeWhenDeletingForErrors noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_noPortTransferBitWithoutSupport : Apart causeWhenDeletingForErrors noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_noRdsRequestWithoutSupport : Apart causeWhenDeletingForErrors noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_noRenegotiationWithoutOffer : Apart causeWhenDeletingForErrors noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_noRtpmmiiWithoutSupport : Apart causeWhenDeletingForErrors noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_onlyOwnFilters : Apart causeWhenDeletingForErrors onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_portContainerInModification : Apart causeWhenDeletingForErrors portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_qfiOfRequest : Apart causeWhenDeletingForErrors qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_qriOfRequest : Apart causeWhenDeletingForErrors qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_rediscoveryAfterS1 : Apart causeWhenDeletingForErrors rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_requestsQosHandling : Apart causeWhenDeletingForErrors requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_rqosBitAfterS1 : Apart causeWhenDeletingForErrors rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_rqosBitAtRevocation : Apart causeWhenDeletingForErrors rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_sessionTypeFromStack : Apart causeWhenDeletingForErrors sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem causeWhenDeletingForErrors_or_urspReportsInModification : Apart causeWhenDeletingForErrors urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksMappedContexts_or_ignoresCommandDuringRelease : Apart checksMappedContexts ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksMappedContexts_or_releaseCollisionAtUe : Apart checksMappedContexts releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksMappedContexts_or_releaseCommandWinsOverModification : Apart checksMappedContexts releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftFilters_or_ignoresCommandDuringRelease : Apart checksTftFilters ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftFilters_or_releaseCollisionAtUe : Apart checksTftFilters releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftFilters_or_releaseCommandWinsOverModification : Apart checksTftFilters releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftOperations_or_ignoresCommandDuringRelease : Apart checksTftOperations ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftOperations_or_releaseCollisionAtUe : Apart checksTftOperations releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftOperations_or_releaseCommandWinsOverModification : Apart checksTftOperations releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftSyntax_or_ignoresCommandDuringRelease : Apart checksTftSyntax ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem checksTftSyntax_or_releaseCollisionAtUe : Apart checksTftSyntax releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
