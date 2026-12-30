import FiveG.Nas.Session.Addresses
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

theorem apmqfBit_or_asksDhcpv4InEpco : Apart apmqfBit asksDhcpv4InEpco := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_asksSegregation : Apart apmqfBit asksSegregation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_atsssBitsForMa : Apart apmqfBit atsssBitsForMa := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_c2ContainerInModification : Apart apmqfBit c2ContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_causeWhenDeletingForErrors : Apart apmqfBit causeWhenDeletingForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_compressionRenegotiation : Apart apmqfBit compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_dataOffStatusInModification : Apart apmqfBit dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_deviceInfoAlone : Apart apmqfBit deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_deviceInfoInModification : Apart apmqfBit deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_dnsRequestAfterS1 : Apart apmqfBit dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_edcAfterS1 : Apart apmqfBit edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_filterNumberAfterS1 : Apart apmqfBit filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_givesDataOffStatusInRequests : Apart apmqfBit givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_indicatesEdgeSupport : Apart apmqfBit indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_indicatesMultiHoming : Apart apmqfBit indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_integrityRateAfterS1 : Apart apmqfBit integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mayAskMaUpgrade : Apart apmqfBit mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mayAskRedundancy : Apart apmqfBit mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mayGiveDelayBudget : Apart apmqfBit mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mayIndicatePortTransfer : Apart apmqfBit mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mayIndicateRtpmmii : Apart apmqfBit mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mayLeaveOutUnchangedStatus : Apart apmqfBit mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mayRequestRds : Apart apmqfBit mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mbsContainerInRequest : Apart apmqfBit mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_mh6BitAfterS1 : Apart apmqfBit mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_neverRqosAgain : Apart apmqfBit neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_noDelayBudgetOtherwise : Apart apmqfBit noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_noPortTransferBitWithoutSupport : Apart apmqfBit noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_noRdsRequestWithoutSupport : Apart apmqfBit noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_noRenegotiationWithoutOffer : Apart apmqfBit noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_noRtpmmiiWithoutSupport : Apart apmqfBit noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_onlyOwnFilters : Apart apmqfBit onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_portContainerInModification : Apart apmqfBit portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_qfiOfRequest : Apart apmqfBit qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_qriOfRequest : Apart apmqfBit qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_rediscoveryAfterS1 : Apart apmqfBit rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_requestsQosHandling : Apart apmqfBit requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_rqosBitAfterS1 : Apart apmqfBit rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_rqosBitAtRevocation : Apart apmqfBit rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_sessionTypeFromStack : Apart apmqfBit sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem apmqfBit_or_urspReportsInModification : Apart apmqfBit urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_endsAtModificationReject : Apart appliesRetryAtRatChange endsAtModificationReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_endsAtReleaseReject : Apart appliesRetryAtRatChange endsAtReleaseReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_equivalentBackOff : Apart appliesRetryAtRatChange equivalentBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_ignoresBackOffForSomeCauses : Apart appliesRetryAtRatChange ignoresBackOffForSomeCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_ignoresReattemptAtCongestion : Apart appliesRetryAtRatChange ignoresReattemptAtCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_ignoresReattemptWithoutBackOff : Apart appliesRetryAtRatChange ignoresReattemptWithoutBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_localReleaseAt43 : Apart appliesRetryAtRatChange localReleaseAt43 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_mayAskAgainAfterCongestion : Apart appliesRetryAtRatChange mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_mayModifyAfterZeroBackOff : Apart appliesRetryAtRatChange mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
