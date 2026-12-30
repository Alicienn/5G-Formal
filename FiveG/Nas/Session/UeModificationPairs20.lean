import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem indicatesMultiHoming_or_neverRqosAgain : Apart indicatesMultiHoming neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_noDelayBudgetOtherwise : Apart indicatesMultiHoming noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_noPortTransferBitWithoutSupport : Apart indicatesMultiHoming noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_noRenegotiationWithoutOffer : Apart indicatesMultiHoming noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_noRtpmmiiWithoutSupport : Apart indicatesMultiHoming noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_onlyOwnFilters : Apart indicatesMultiHoming onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_portContainerInModification : Apart indicatesMultiHoming portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_qfiOfRequest : Apart indicatesMultiHoming qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_qriOfRequest : Apart indicatesMultiHoming qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_rediscoveryAfterS1 : Apart indicatesMultiHoming rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_requestsQosHandling : Apart indicatesMultiHoming requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_rqosBitAfterS1 : Apart indicatesMultiHoming rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_rqosBitAtRevocation : Apart indicatesMultiHoming rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_urspReportsInModification : Apart indicatesMultiHoming urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem insufficientResourcesCause_or_releaseCollisionAtUe : Apart insufficientResourcesCause releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem insufficientResourcesCause_or_releaseCommandWinsOverModification : Apart insufficientResourcesCause releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mayAskMaUpgrade : Apart integrityRateAfterS1 mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mayAskRedundancy : Apart integrityRateAfterS1 mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mayGiveDelayBudget : Apart integrityRateAfterS1 mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mayIndicatePortTransfer : Apart integrityRateAfterS1 mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mayIndicateRtpmmii : Apart integrityRateAfterS1 mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mayLeaveOutUnchangedStatus : Apart integrityRateAfterS1 mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mayRequestRds : Apart integrityRateAfterS1 mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mbsContainerInRequest : Apart integrityRateAfterS1 mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_mh6BitAfterS1 : Apart integrityRateAfterS1 mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_neverRqosAgain : Apart integrityRateAfterS1 neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_noDelayBudgetOtherwise : Apart integrityRateAfterS1 noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_noPortTransferBitWithoutSupport : Apart integrityRateAfterS1 noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_noRdsRequestWithoutSupport : Apart integrityRateAfterS1 noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_noRenegotiationWithoutOffer : Apart integrityRateAfterS1 noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_noRtpmmiiWithoutSupport : Apart integrityRateAfterS1 noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_onlyOwnFilters : Apart integrityRateAfterS1 onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_portContainerInModification : Apart integrityRateAfterS1 portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_qfiOfRequest : Apart integrityRateAfterS1 qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_qriOfRequest : Apart integrityRateAfterS1 qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_rediscoveryAfterS1 : Apart integrityRateAfterS1 rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_requestsQosHandling : Apart integrityRateAfterS1 requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_rqosBitAfterS1 : Apart integrityRateAfterS1 rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_rqosBitAtRevocation : Apart integrityRateAfterS1 rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_sessionTypeFromStack : Apart integrityRateAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem integrityRateAfterS1_or_urspReportsInModification : Apart integrityRateAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsAssociationWithoutEbi_or_releaseCollisionAtUe : Apart keepsAssociationWithoutEbi releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsAssociationWithoutEbi_or_releaseCommandWinsOverModification : Apart keepsAssociationWithoutEbi releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsBackOffAcrossChanges_or_keepsModificationBackOff : Apart keepsBackOffAcrossChanges keepsModificationBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsBackOffAcrossChanges_or_mayModifyInNewNetwork : Apart keepsBackOffAcrossChanges mayModifyInNewNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsBackOffAcrossChanges_or_mayNotRetryInEquivalent : Apart keepsBackOffAcrossChanges mayNotRetryInEquivalent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsBackOffAcrossChanges_or_s1BackOffNoBarrier : Apart keepsBackOffAcrossChanges s1BackOffNoBarrier := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyTimers_or_releaseCollisionAtUe : Apart keepsEmergencyTimers releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyTimers_or_releaseCommandWinsOverModification : Apart keepsEmergencyTimers releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsModificationBackOff_or_mayModifyInNewNetwork : Apart keepsModificationBackOff mayModifyInNewNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
