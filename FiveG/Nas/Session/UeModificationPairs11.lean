import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem deviceInfoAlone_or_neverRqosAgain : Apart deviceInfoAlone neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_noDelayBudgetOtherwise : Apart deviceInfoAlone noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_noPortTransferBitWithoutSupport : Apart deviceInfoAlone noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_noRdsRequestWithoutSupport : Apart deviceInfoAlone noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_noRenegotiationWithoutOffer : Apart deviceInfoAlone noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_noRtpmmiiWithoutSupport : Apart deviceInfoAlone noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_onlyOwnFilters : Apart deviceInfoAlone onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_portContainerInModification : Apart deviceInfoAlone portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_qfiOfRequest : Apart deviceInfoAlone qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_qriOfRequest : Apart deviceInfoAlone qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_rediscoveryAfterS1 : Apart deviceInfoAlone rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_requestsQosHandling : Apart deviceInfoAlone requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_rqosBitAfterS1 : Apart deviceInfoAlone rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_rqosBitAtRevocation : Apart deviceInfoAlone rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_sessionTypeFromStack : Apart deviceInfoAlone sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_urspReportsInModification : Apart deviceInfoAlone urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_dnsRequestAfterS1 : Apart deviceInfoInModification dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_edcAfterS1 : Apart deviceInfoInModification edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_filterNumberAfterS1 : Apart deviceInfoInModification filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_givesDataOffStatusInRequests : Apart deviceInfoInModification givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_indicatesEdgeSupport : Apart deviceInfoInModification indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_indicatesMultiHoming : Apart deviceInfoInModification indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_integrityRateAfterS1 : Apart deviceInfoInModification integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mayAskMaUpgrade : Apart deviceInfoInModification mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mayAskRedundancy : Apart deviceInfoInModification mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mayGiveDelayBudget : Apart deviceInfoInModification mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mayIndicatePortTransfer : Apart deviceInfoInModification mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mayIndicateRtpmmii : Apart deviceInfoInModification mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mayLeaveOutUnchangedStatus : Apart deviceInfoInModification mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mayRequestRds : Apart deviceInfoInModification mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mbsContainerInRequest : Apart deviceInfoInModification mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_mh6BitAfterS1 : Apart deviceInfoInModification mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_neverRqosAgain : Apart deviceInfoInModification neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_noDelayBudgetOtherwise : Apart deviceInfoInModification noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_noPortTransferBitWithoutSupport : Apart deviceInfoInModification noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_noRdsRequestWithoutSupport : Apart deviceInfoInModification noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_noRenegotiationWithoutOffer : Apart deviceInfoInModification noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_noRtpmmiiWithoutSupport : Apart deviceInfoInModification noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_onlyOwnFilters : Apart deviceInfoInModification onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_portContainerInModification : Apart deviceInfoInModification portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_qfiOfRequest : Apart deviceInfoInModification qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_qriOfRequest : Apart deviceInfoInModification qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_rediscoveryAfterS1 : Apart deviceInfoInModification rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_requestsQosHandling : Apart deviceInfoInModification requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_rqosBitAfterS1 : Apart deviceInfoInModification rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_rqosBitAtRevocation : Apart deviceInfoInModification rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_sessionTypeFromStack : Apart deviceInfoInModification sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoInModification_or_urspReportsInModification : Apart deviceInfoInModification urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem discardsOtherIesAtRejection_or_ignoresCommandDuringRelease : Apart discardsOtherIesAtRejection ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem discardsOtherIesAtRejection_or_releaseCollisionAtUe : Apart discardsOtherIesAtRejection releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
