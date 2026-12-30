import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Authorization
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem dataOffStatusInModification_or_filterNumberAfterS1 : Apart dataOffStatusInModification filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def dataOffStatusInModification_with_givesDataOffStatusInRequests : Agree dataOffStatusInModification givesDataOffStatusInRequests := ⟨{ facts := [(dataOffChange, true), (supportsDataOff, true), (buildsEstablishment, false)], deed := givesDataOffStatus, done := true }, by decide +kernel⟩
theorem dataOffStatusInModification_or_indicatesEdgeSupport : Apart dataOffStatusInModification indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_indicatesMultiHoming : Apart dataOffStatusInModification indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_integrityRateAfterS1 : Apart dataOffStatusInModification integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mayAskMaUpgrade : Apart dataOffStatusInModification mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mayAskRedundancy : Apart dataOffStatusInModification mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mayGiveDelayBudget : Apart dataOffStatusInModification mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mayIndicatePortTransfer : Apart dataOffStatusInModification mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mayIndicateRtpmmii : Apart dataOffStatusInModification mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mayLeaveOutUnchangedStatus : Apart dataOffStatusInModification mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mayRequestRds : Apart dataOffStatusInModification mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mbsContainerInRequest : Apart dataOffStatusInModification mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_mh6BitAfterS1 : Apart dataOffStatusInModification mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_neverRqosAgain : Apart dataOffStatusInModification neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_noDelayBudgetOtherwise : Apart dataOffStatusInModification noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_noPortTransferBitWithoutSupport : Apart dataOffStatusInModification noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_noRdsRequestWithoutSupport : Apart dataOffStatusInModification noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_noRenegotiationWithoutOffer : Apart dataOffStatusInModification noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_noRtpmmiiWithoutSupport : Apart dataOffStatusInModification noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_onlyOwnFilters : Apart dataOffStatusInModification onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_portContainerInModification : Apart dataOffStatusInModification portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_qfiOfRequest : Apart dataOffStatusInModification qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_qriOfRequest : Apart dataOffStatusInModification qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_rediscoveryAfterS1 : Apart dataOffStatusInModification rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_requestsQosHandling : Apart dataOffStatusInModification requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_rqosBitAfterS1 : Apart dataOffStatusInModification rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_rqosBitAtRevocation : Apart dataOffStatusInModification rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_sessionTypeFromStack : Apart dataOffStatusInModification sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_urspReportsInModification : Apart dataOffStatusInModification urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem defaultCredentialsForOnboarding_or_ignoresCommandDuringRelease : Apart defaultCredentialsForOnboarding ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem defaultCredentialsForOnboarding_or_releaseCollisionAtUe : Apart defaultCredentialsForOnboarding releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem defaultCredentialsForOnboarding_or_releaseCommandWinsOverModification : Apart defaultCredentialsForOnboarding releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_deviceInfoInModification : Apart deviceInfoAlone deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_dnsRequestAfterS1 : Apart deviceInfoAlone dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_edcAfterS1 : Apart deviceInfoAlone edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_filterNumberAfterS1 : Apart deviceInfoAlone filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_givesDataOffStatusInRequests : Apart deviceInfoAlone givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_indicatesEdgeSupport : Apart deviceInfoAlone indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_indicatesMultiHoming : Apart deviceInfoAlone indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_integrityRateAfterS1 : Apart deviceInfoAlone integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mayAskMaUpgrade : Apart deviceInfoAlone mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mayAskRedundancy : Apart deviceInfoAlone mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mayGiveDelayBudget : Apart deviceInfoAlone mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mayIndicatePortTransfer : Apart deviceInfoAlone mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mayIndicateRtpmmii : Apart deviceInfoAlone mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mayLeaveOutUnchangedStatus : Apart deviceInfoAlone mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mayRequestRds : Apart deviceInfoAlone mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mbsContainerInRequest : Apart deviceInfoAlone mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem deviceInfoAlone_or_mh6BitAfterS1 : Apart deviceInfoAlone mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
