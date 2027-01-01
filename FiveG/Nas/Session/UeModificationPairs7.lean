import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Congestion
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

def blockedByT3585Everywhere_with_noCiotWhileCongested : Agree blockedByT3585Everywhere noCiotWhileCongested := ⟨{ facts := [(emergencyRequest, false), (allPlmnsTimer t3585, true), (inHomePlmn, true), (timerMatchesProvided, true), (blockedBy t3585, true), (snpnMode, false), (mappedProvided, false), (highPriority, false), (dataOffChange, false)], deed := initiates ciotTransportProc, done := false }, by decide +kernel⟩
def blockedByT3585Everywhere_with_noModificationAfterS1Refusal : Agree blockedByT3585Everywhere noModificationAfterS1Refusal := ⟨{ facts := [(emergencyRequest, false), (allPlmnsTimer t3585, true), (inHomePlmn, true), (timerMatchesProvided, true), (blockedBy s1BackOff, true), (s1BackOffForbidsN1, true), (snpnMode, false), (mappedProvided, false), (highPriority, false), (dataOffChange, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
def blockedByT3585Everywhere_with_noModificationForEmergency : Agree blockedByT3585Everywhere noModificationForEmergency := ⟨{ facts := [(emergencyRequest, false), (allPlmnsTimer t3585, true), (inHomePlmn, true), (timerMatchesProvided, true), (emergencySession, true), (snpnMode, false), (mappedProvided, false), (highPriority, false), (dataOffChange, false), (forCapabilityIndication, false), (forErrorCase, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
theorem blockedByT3585InEquivalentSnpns_or_emergencyDespiteCongestion : Apart blockedByT3585InEquivalentSnpns emergencyDespiteCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def blockedByT3585InEquivalentSnpns_with_heldBackByModificationBackOff : Agree blockedByT3585InEquivalentSnpns heldBackByModificationBackOff := ⟨{ facts := [(emergencyRequest, false), (snpnMode, true), (supportsEquivalentSnpns, true), (allPlmnsTimer t3585, true), (inSubscribedSnpn, true), (timerMatchesProvided, true), (blockedBy rejectionBackOff, true), (highPriority, false), (dataOffChange, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
theorem blockedByT3585InEquivalentSnpns_or_mayReleaseDespiteBackOff : Apart blockedByT3585InEquivalentSnpns mayReleaseDespiteBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem blockedByT3585InEquivalentSnpns_or_noCiotWhileCongested : Apart blockedByT3585InEquivalentSnpns noCiotWhileCongested := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def blockedByT3585InEquivalentSnpns_with_noModificationAfterS1Refusal : Agree blockedByT3585InEquivalentSnpns noModificationAfterS1Refusal := ⟨{ facts := [(emergencyRequest, false), (snpnMode, true), (supportsEquivalentSnpns, true), (allPlmnsTimer t3585, true), (inSubscribedSnpn, true), (timerMatchesProvided, true), (blockedBy s1BackOff, true), (s1BackOffForbidsN1, true), (highPriority, false), (dataOffChange, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
def blockedByT3585InEquivalentSnpns_with_noModificationForEmergency : Agree blockedByT3585InEquivalentSnpns noModificationForEmergency := ⟨{ facts := [(emergencyRequest, false), (snpnMode, true), (supportsEquivalentSnpns, true), (allPlmnsTimer t3585, true), (inSubscribedSnpn, true), (timerMatchesProvided, true), (emergencySession, true), (highPriority, false), (dataOffChange, false), (forCapabilityIndication, false), (forErrorCase, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
theorem bothSlicesAfterRelease_or_ignoresCommandDuringRelease : Apart bothSlicesAfterRelease ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem bothSlicesAfterRelease_or_releaseCollisionAtUe : Apart bothSlicesAfterRelease releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem bothSlicesAfterRelease_or_releaseCommandWinsOverModification : Apart bothSlicesAfterRelease releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_causeWhenDeletingForErrors : Apart c2ContainerInModification causeWhenDeletingForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_compressionRenegotiation : Apart c2ContainerInModification compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_dataOffStatusInModification : Apart c2ContainerInModification dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_deviceInfoAlone : Apart c2ContainerInModification deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_deviceInfoInModification : Apart c2ContainerInModification deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_dnsRequestAfterS1 : Apart c2ContainerInModification dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_edcAfterS1 : Apart c2ContainerInModification edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_filterNumberAfterS1 : Apart c2ContainerInModification filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_givesDataOffStatusInRequests : Apart c2ContainerInModification givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_indicatesEdgeSupport : Apart c2ContainerInModification indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_indicatesMultiHoming : Apart c2ContainerInModification indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_integrityRateAfterS1 : Apart c2ContainerInModification integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mayAskMaUpgrade : Apart c2ContainerInModification mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mayAskRedundancy : Apart c2ContainerInModification mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mayGiveDelayBudget : Apart c2ContainerInModification mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mayIndicatePortTransfer : Apart c2ContainerInModification mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mayIndicateRtpmmii : Apart c2ContainerInModification mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mayLeaveOutUnchangedStatus : Apart c2ContainerInModification mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mayRequestRds : Apart c2ContainerInModification mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mbsContainerInRequest : Apart c2ContainerInModification mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_mh6BitAfterS1 : Apart c2ContainerInModification mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_neverRqosAgain : Apart c2ContainerInModification neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_noDelayBudgetOtherwise : Apart c2ContainerInModification noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_noPortTransferBitWithoutSupport : Apart c2ContainerInModification noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_noRdsRequestWithoutSupport : Apart c2ContainerInModification noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_noRenegotiationWithoutOffer : Apart c2ContainerInModification noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_noRtpmmiiWithoutSupport : Apart c2ContainerInModification noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_onlyOwnFilters : Apart c2ContainerInModification onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_portContainerInModification : Apart c2ContainerInModification portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_qfiOfRequest : Apart c2ContainerInModification qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_qriOfRequest : Apart c2ContainerInModification qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_rediscoveryAfterS1 : Apart c2ContainerInModification rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_requestsQosHandling : Apart c2ContainerInModification requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_rqosBitAfterS1 : Apart c2ContainerInModification rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_rqosBitAtRevocation : Apart c2ContainerInModification rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_sessionTypeFromStack : Apart c2ContainerInModification sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem c2ContainerInModification_or_urspReportsInModification : Apart c2ContainerInModification urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def capabilitiesAfterBackOff_with_retriesAfterCongestion : Agree capabilitiesAfterBackOff retriesAfterCongestion := ⟨{ facts := [(expiredTimer t3396, true), (establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (needsCapabilityIndication, true), (sentModificationAfterS1, true), (modificationDone, false)], deed := initiates ueModificationProc, done := true }, by decide +kernel⟩

end FiveG.Nas
