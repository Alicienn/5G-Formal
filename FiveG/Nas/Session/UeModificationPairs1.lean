import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Authorization
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.StatusAndReport
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem alwaysOnAfterS1_or_asksDhcpv4InEpco : Apart alwaysOnAfterS1 asksDhcpv4InEpco := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_asksSegregation : Apart alwaysOnAfterS1 asksSegregation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_atsssBitsForMa : Apart alwaysOnAfterS1 atsssBitsForMa := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_c2ContainerInModification : Apart alwaysOnAfterS1 c2ContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_causeWhenDeletingForErrors : Apart alwaysOnAfterS1 causeWhenDeletingForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_compressionRenegotiation : Apart alwaysOnAfterS1 compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_dataOffStatusInModification : Apart alwaysOnAfterS1 dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_deviceInfoAlone : Apart alwaysOnAfterS1 deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_deviceInfoInModification : Apart alwaysOnAfterS1 deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_dnsRequestAfterS1 : Apart alwaysOnAfterS1 dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_edcAfterS1 : Apart alwaysOnAfterS1 edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_filterNumberAfterS1 : Apart alwaysOnAfterS1 filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_givesDataOffStatusInRequests : Apart alwaysOnAfterS1 givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_indicatesEdgeSupport : Apart alwaysOnAfterS1 indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_indicatesMultiHoming : Apart alwaysOnAfterS1 indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_integrityRateAfterS1 : Apart alwaysOnAfterS1 integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mayAskMaUpgrade : Apart alwaysOnAfterS1 mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mayAskRedundancy : Apart alwaysOnAfterS1 mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mayGiveDelayBudget : Apart alwaysOnAfterS1 mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mayIndicatePortTransfer : Apart alwaysOnAfterS1 mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mayIndicateRtpmmii : Apart alwaysOnAfterS1 mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mayLeaveOutUnchangedStatus : Apart alwaysOnAfterS1 mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mayRequestRds : Apart alwaysOnAfterS1 mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mbsContainerInRequest : Apart alwaysOnAfterS1 mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_mh6BitAfterS1 : Apart alwaysOnAfterS1 mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_neverRqosAgain : Apart alwaysOnAfterS1 neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_noDelayBudgetOtherwise : Apart alwaysOnAfterS1 noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_noPortTransferBitWithoutSupport : Apart alwaysOnAfterS1 noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_noRdsRequestWithoutSupport : Apart alwaysOnAfterS1 noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_noRenegotiationWithoutOffer : Apart alwaysOnAfterS1 noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_noRtpmmiiWithoutSupport : Apart alwaysOnAfterS1 noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_onlyOwnFilters : Apart alwaysOnAfterS1 onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_portContainerInModification : Apart alwaysOnAfterS1 portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_qfiOfRequest : Apart alwaysOnAfterS1 qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_qriOfRequest : Apart alwaysOnAfterS1 qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_rediscoveryAfterS1 : Apart alwaysOnAfterS1 rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_requestsQosHandling : Apart alwaysOnAfterS1 requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_rqosBitAfterS1 : Apart alwaysOnAfterS1 rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_rqosBitAtRevocation : Apart alwaysOnAfterS1 rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_sessionTypeFromStack : Apart alwaysOnAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_urspReportsInModification : Apart alwaysOnAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersFilterErrors_or_ignoresCommandDuringRelease : Apart answersFilterErrors ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersFilterErrors_or_releaseCollisionAtUe : Apart answersFilterErrors releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersFilterErrors_or_releaseCommandWinsOverModification : Apart answersFilterErrors releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_answersInactiveRelease : Apart answersInactiveModification answersInactiveRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_answersRemoteReport : Apart answersInactiveModification answersRemoteReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_endsAtCommandReject : Apart answersInactiveModification endsAtCommandReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_endsAuthRound : Apart answersInactiveModification endsAuthRound := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_endsModificationAtSmf : Apart answersInactiveModification endsModificationAtSmf := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_endsReleaseAtSmf : Apart answersInactiveModification endsReleaseAtSmf := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
