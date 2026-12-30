import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem asksSegregation_or_givesDataOffStatusInRequests : Apart asksSegregation givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_indicatesEdgeSupport : Apart asksSegregation indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_indicatesMultiHoming : Apart asksSegregation indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_integrityRateAfterS1 : Apart asksSegregation integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mayAskMaUpgrade : Apart asksSegregation mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mayAskRedundancy : Apart asksSegregation mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mayGiveDelayBudget : Apart asksSegregation mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mayIndicatePortTransfer : Apart asksSegregation mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mayIndicateRtpmmii : Apart asksSegregation mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mayLeaveOutUnchangedStatus : Apart asksSegregation mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mayRequestRds : Apart asksSegregation mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mbsContainerInRequest : Apart asksSegregation mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_mh6BitAfterS1 : Apart asksSegregation mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_neverRqosAgain : Apart asksSegregation neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_noDelayBudgetOtherwise : Apart asksSegregation noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_noPortTransferBitWithoutSupport : Apart asksSegregation noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_noRdsRequestWithoutSupport : Apart asksSegregation noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_noRenegotiationWithoutOffer : Apart asksSegregation noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_noRtpmmiiWithoutSupport : Apart asksSegregation noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_onlyOwnFilters : Apart asksSegregation onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_portContainerInModification : Apart asksSegregation portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_qfiOfRequest : Apart asksSegregation qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_qriOfRequest : Apart asksSegregation qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_rediscoveryAfterS1 : Apart asksSegregation rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_requestsQosHandling : Apart asksSegregation requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_rqosBitAfterS1 : Apart asksSegregation rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_rqosBitAtRevocation : Apart asksSegregation rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_sessionTypeFromStack : Apart asksSegregation sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_urspReportsInModification : Apart asksSegregation urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_c2ContainerInModification : Apart atsssBitsForMa c2ContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_causeWhenDeletingForErrors : Apart atsssBitsForMa causeWhenDeletingForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_compressionRenegotiation : Apart atsssBitsForMa compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_dataOffStatusInModification : Apart atsssBitsForMa dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_deviceInfoAlone : Apart atsssBitsForMa deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_deviceInfoInModification : Apart atsssBitsForMa deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_dnsRequestAfterS1 : Apart atsssBitsForMa dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_edcAfterS1 : Apart atsssBitsForMa edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_filterNumberAfterS1 : Apart atsssBitsForMa filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_givesDataOffStatusInRequests : Apart atsssBitsForMa givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_indicatesEdgeSupport : Apart atsssBitsForMa indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_indicatesMultiHoming : Apart atsssBitsForMa indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_integrityRateAfterS1 : Apart atsssBitsForMa integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mayAskMaUpgrade : Apart atsssBitsForMa mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mayAskRedundancy : Apart atsssBitsForMa mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mayGiveDelayBudget : Apart atsssBitsForMa mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mayIndicatePortTransfer : Apart atsssBitsForMa mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mayIndicateRtpmmii : Apart atsssBitsForMa mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mayLeaveOutUnchangedStatus : Apart atsssBitsForMa mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mayRequestRds : Apart atsssBitsForMa mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem atsssBitsForMa_or_mbsContainerInRequest : Apart atsssBitsForMa mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
