import FiveG.Nas.Session.Qos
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

theorem ignoresReattemptAtCongestion_or_retryTimerFor32And33 : Apart ignoresReattemptAtCongestion retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_stopsTimerAt31 : Apart ignoresReattemptAtCongestion stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_takesCongestionBackOff : Apart ignoresReattemptAtCongestion takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_takesRejectBackOff : Apart ignoresReattemptAtCongestion takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWith26_or_releaseCollisionAtUe : Apart ignoresReattemptWith26 releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWith26_or_releaseCommandWinsOverModification : Apart ignoresReattemptWith26 releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_localReleaseAt43 : Apart ignoresReattemptWithoutBackOff localReleaseAt43 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_mayAskAgainAfterCongestion : Apart ignoresReattemptWithoutBackOff mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_mayModifyAfterZeroBackOff : Apart ignoresReattemptWithoutBackOff mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_mayReleaseAt31 : Apart ignoresReattemptWithoutBackOff mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_mbsOutcomeAtReject : Apart ignoresReattemptWithoutBackOff mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_noBackOffWhenIgnored : Apart ignoresReattemptWithoutBackOff noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_passesErrorCauseUp : Apart ignoresReattemptWithoutBackOff passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_retryTimerFor32And33 : Apart ignoresReattemptWithoutBackOff retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_stopsTimerAt31 : Apart ignoresReattemptWithoutBackOff stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_takesCongestionBackOff : Apart ignoresReattemptWithoutBackOff takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptWithoutBackOff_or_takesRejectBackOff : Apart ignoresReattemptWithoutBackOff takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def ignoresRqiAfterRevocation_with_ignoresRqiWithoutFilter : Agree ignoresRqiAfterRevocation ignoresRqiWithoutFilter := ⟨{ facts := [(ipOrEthernet, true), (rqosRevoked, true), (supportsRqos, true), (filterDerivable, false)], deed := ignoresRqi, done := true }, by decide +kernel⟩
theorem ignoresRqiAfterRevocation_or_noReflectiveQosHere : Apart ignoresRqiAfterRevocation noReflectiveQosHere := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresRqiAfterRevocation_or_oneDerivedRulePerFilter : Apart ignoresRqiAfterRevocation oneDerivedRulePerFilter := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresRqiAfterRevocation_or_replacesDerivedQfi : Apart ignoresRqiAfterRevocation replacesDerivedQfi := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresRqiAfterRevocation_or_startsRuleTimer : Apart ignoresRqiAfterRevocation startsRuleTimer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_integrityRateAfterS1 : Apart indicatesEdgeSupport integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_mayAskMaUpgrade : Apart indicatesEdgeSupport mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_mayGiveDelayBudget : Apart indicatesEdgeSupport mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_mayIndicatePortTransfer : Apart indicatesEdgeSupport mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_mayIndicateRtpmmii : Apart indicatesEdgeSupport mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_mbsContainerInRequest : Apart indicatesEdgeSupport mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_mh6BitAfterS1 : Apart indicatesEdgeSupport mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_neverRqosAgain : Apart indicatesEdgeSupport neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_noDelayBudgetOtherwise : Apart indicatesEdgeSupport noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_noPortTransferBitWithoutSupport : Apart indicatesEdgeSupport noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_noRenegotiationWithoutOffer : Apart indicatesEdgeSupport noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_noRtpmmiiWithoutSupport : Apart indicatesEdgeSupport noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_onlyOwnFilters : Apart indicatesEdgeSupport onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_portContainerInModification : Apart indicatesEdgeSupport portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_qfiOfRequest : Apart indicatesEdgeSupport qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_qriOfRequest : Apart indicatesEdgeSupport qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_rediscoveryAfterS1 : Apart indicatesEdgeSupport rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_requestsQosHandling : Apart indicatesEdgeSupport requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_rqosBitAfterS1 : Apart indicatesEdgeSupport rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_rqosBitAtRevocation : Apart indicatesEdgeSupport rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesEdgeSupport_or_urspReportsInModification : Apart indicatesEdgeSupport urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_integrityRateAfterS1 : Apart indicatesMultiHoming integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_mayAskMaUpgrade : Apart indicatesMultiHoming mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_mayGiveDelayBudget : Apart indicatesMultiHoming mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_mayIndicatePortTransfer : Apart indicatesMultiHoming mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_mayIndicateRtpmmii : Apart indicatesMultiHoming mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_mbsContainerInRequest : Apart indicatesMultiHoming mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem indicatesMultiHoming_or_mh6BitAfterS1 : Apart indicatesMultiHoming mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
