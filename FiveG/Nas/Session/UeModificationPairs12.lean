import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem discardsOtherIesAtRejection_or_releaseCommandWinsOverModification : Apart discardsOtherIesAtRejection releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_edcAfterS1 : Apart dnsRequestAfterS1 edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_filterNumberAfterS1 : Apart dnsRequestAfterS1 filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_givesDataOffStatusInRequests : Apart dnsRequestAfterS1 givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_indicatesEdgeSupport : Apart dnsRequestAfterS1 indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_indicatesMultiHoming : Apart dnsRequestAfterS1 indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_integrityRateAfterS1 : Apart dnsRequestAfterS1 integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mayAskMaUpgrade : Apart dnsRequestAfterS1 mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mayAskRedundancy : Apart dnsRequestAfterS1 mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mayGiveDelayBudget : Apart dnsRequestAfterS1 mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mayIndicatePortTransfer : Apart dnsRequestAfterS1 mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mayIndicateRtpmmii : Apart dnsRequestAfterS1 mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mayLeaveOutUnchangedStatus : Apart dnsRequestAfterS1 mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mayRequestRds : Apart dnsRequestAfterS1 mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mbsContainerInRequest : Apart dnsRequestAfterS1 mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_mh6BitAfterS1 : Apart dnsRequestAfterS1 mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_neverRqosAgain : Apart dnsRequestAfterS1 neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_noDelayBudgetOtherwise : Apart dnsRequestAfterS1 noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_noPortTransferBitWithoutSupport : Apart dnsRequestAfterS1 noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_noRdsRequestWithoutSupport : Apart dnsRequestAfterS1 noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_noRenegotiationWithoutOffer : Apart dnsRequestAfterS1 noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_noRtpmmiiWithoutSupport : Apart dnsRequestAfterS1 noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_onlyOwnFilters : Apart dnsRequestAfterS1 onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_portContainerInModification : Apart dnsRequestAfterS1 portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_qfiOfRequest : Apart dnsRequestAfterS1 qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_qriOfRequest : Apart dnsRequestAfterS1 qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_rediscoveryAfterS1 : Apart dnsRequestAfterS1 rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_requestsQosHandling : Apart dnsRequestAfterS1 requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_rqosBitAfterS1 : Apart dnsRequestAfterS1 rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_rqosBitAtRevocation : Apart dnsRequestAfterS1 rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_sessionTypeFromStack : Apart dnsRequestAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dnsRequestAfterS1_or_urspReportsInModification : Apart dnsRequestAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnusableEbis_or_ignoresCommandDuringRelease : Apart dropsUnusableEbis ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnusableEbis_or_releaseCollisionAtUe : Apart dropsUnusableEbis releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnusableEbis_or_releaseCommandWinsOverModification : Apart dropsUnusableEbis releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsWhatGoesWithDeletedRules_or_ignoresCommandDuringRelease : Apart dropsWhatGoesWithDeletedRules ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsWhatGoesWithDeletedRules_or_releaseCollisionAtUe : Apart dropsWhatGoesWithDeletedRules releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsWhatGoesWithDeletedRules_or_releaseCommandWinsOverModification : Apart dropsWhatGoesWithDeletedRules releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_filterNumberAfterS1 : Apart edcAfterS1 filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_givesDataOffStatusInRequests : Apart edcAfterS1 givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_indicatesEdgeSupport : Apart edcAfterS1 indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_indicatesMultiHoming : Apart edcAfterS1 indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_integrityRateAfterS1 : Apart edcAfterS1 integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mayAskMaUpgrade : Apart edcAfterS1 mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mayAskRedundancy : Apart edcAfterS1 mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mayGiveDelayBudget : Apart edcAfterS1 mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mayIndicatePortTransfer : Apart edcAfterS1 mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mayIndicateRtpmmii : Apart edcAfterS1 mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mayLeaveOutUnchangedStatus : Apart edcAfterS1 mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mayRequestRds : Apart edcAfterS1 mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
