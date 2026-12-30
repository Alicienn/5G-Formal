import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem filterNumberAfterS1_or_mbsContainerInRequest : Apart filterNumberAfterS1 mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mh6BitAfterS1 : Apart filterNumberAfterS1 mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_neverRqosAgain : Apart filterNumberAfterS1 neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_noDelayBudgetOtherwise : Apart filterNumberAfterS1 noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_noPortTransferBitWithoutSupport : Apart filterNumberAfterS1 noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_noRdsRequestWithoutSupport : Apart filterNumberAfterS1 noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_noRenegotiationWithoutOffer : Apart filterNumberAfterS1 noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_noRtpmmiiWithoutSupport : Apart filterNumberAfterS1 noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_onlyOwnFilters : Apart filterNumberAfterS1 onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_portContainerInModification : Apart filterNumberAfterS1 portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_qfiOfRequest : Apart filterNumberAfterS1 qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_qriOfRequest : Apart filterNumberAfterS1 qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_rediscoveryAfterS1 : Apart filterNumberAfterS1 rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_requestsQosHandling : Apart filterNumberAfterS1 requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_rqosBitAfterS1 : Apart filterNumberAfterS1 rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_rqosBitAtRevocation : Apart filterNumberAfterS1 rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_sessionTypeFromStack : Apart filterNumberAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_urspReportsInModification : Apart filterNumberAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fixesMappedAfterComplete_or_ignoresCommandDuringRelease : Apart fixesMappedAfterComplete ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fixesMappedAfterComplete_or_releaseCollisionAtUe : Apart fixesMappedAfterComplete releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fixesMappedAfterComplete_or_releaseCommandWinsOverModification : Apart fixesMappedAfterComplete releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_integrityRateAfterS1 : Apart givesDataOffStatusInRequests integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_mayAskMaUpgrade : Apart givesDataOffStatusInRequests mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_mayGiveDelayBudget : Apart givesDataOffStatusInRequests mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_mayIndicatePortTransfer : Apart givesDataOffStatusInRequests mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_mayIndicateRtpmmii : Apart givesDataOffStatusInRequests mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_mbsContainerInRequest : Apart givesDataOffStatusInRequests mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_mh6BitAfterS1 : Apart givesDataOffStatusInRequests mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_neverRqosAgain : Apart givesDataOffStatusInRequests neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_noDelayBudgetOtherwise : Apart givesDataOffStatusInRequests noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_noPortTransferBitWithoutSupport : Apart givesDataOffStatusInRequests noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_noRenegotiationWithoutOffer : Apart givesDataOffStatusInRequests noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_noRtpmmiiWithoutSupport : Apart givesDataOffStatusInRequests noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_onlyOwnFilters : Apart givesDataOffStatusInRequests onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_portContainerInModification : Apart givesDataOffStatusInRequests portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_qfiOfRequest : Apart givesDataOffStatusInRequests qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_qriOfRequest : Apart givesDataOffStatusInRequests qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_rediscoveryAfterS1 : Apart givesDataOffStatusInRequests rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_requestsQosHandling : Apart givesDataOffStatusInRequests requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_rqosBitAfterS1 : Apart givesDataOffStatusInRequests rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_rqosBitAtRevocation : Apart givesDataOffStatusInRequests rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDataOffStatusInRequests_or_urspReportsInModification : Apart givesDataOffStatusInRequests urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPortContainerBack_or_ignoresCommandDuringRelease : Apart givesPortContainerBack ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPortContainerBack_or_releaseCollisionAtUe : Apart givesPortContainerBack releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPortContainerBack_or_releaseCommandWinsOverModification : Apart givesPortContainerBack releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesRejectCause_or_mayGiveRejectBackOff : Apart givesRejectCause mayGiveRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesRejectCause_or_noCongestionCauseForDataOff : Apart givesRejectCause noCongestionCauseForDataOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesRejectCause_or_noRejectBackOffForPriority : Apart givesRejectCause noRejectBackOffForPriority := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesRejectCause_or_specificRejectCauses : Apart givesRejectCause specificRejectCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_ignoresModificationRequest : Apart handlesPortContainer ignoresModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
