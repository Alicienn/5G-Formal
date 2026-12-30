import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.Congestion
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem edcAfterS1_or_mbsContainerInRequest : Apart edcAfterS1 mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_mh6BitAfterS1 : Apart edcAfterS1 mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_neverRqosAgain : Apart edcAfterS1 neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_noDelayBudgetOtherwise : Apart edcAfterS1 noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_noPortTransferBitWithoutSupport : Apart edcAfterS1 noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_noRdsRequestWithoutSupport : Apart edcAfterS1 noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_noRenegotiationWithoutOffer : Apart edcAfterS1 noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_noRtpmmiiWithoutSupport : Apart edcAfterS1 noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_onlyOwnFilters : Apart edcAfterS1 onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_portContainerInModification : Apart edcAfterS1 portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_qfiOfRequest : Apart edcAfterS1 qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_qriOfRequest : Apart edcAfterS1 qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_rediscoveryAfterS1 : Apart edcAfterS1 rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_requestsQosHandling : Apart edcAfterS1 requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_rqosBitAfterS1 : Apart edcAfterS1 rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_rqosBitAtRevocation : Apart edcAfterS1 rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_sessionTypeFromStack : Apart edcAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem edcAfterS1_or_urspReportsInModification : Apart edcAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_heldBackByModificationBackOff : Apart emergencyDespiteCongestion heldBackByModificationBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_highPriorityDespiteBackOff : Apart emergencyDespiteCongestion highPriorityDespiteBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_mayReleaseDespiteBackOff : Apart emergencyDespiteCongestion mayReleaseDespiteBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_noAuthRetryWhileHeld : Apart emergencyDespiteCongestion noAuthRetryWhileHeld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_noCiotWhileCongested : Apart emergencyDespiteCongestion noCiotWhileCongested := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_noModificationAfterS1Refusal : Apart emergencyDespiteCongestion noModificationAfterS1Refusal := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_noModificationForEmergency : Apart emergencyDespiteCongestion noModificationForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_smContextFirst : Apart emergencyDespiteCongestion smContextFirst := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteCongestion_or_smOnlyWithMmContext : Apart emergencyDespiteCongestion smOnlyWithMmContext := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteNoDnnTimer_or_heldBackByModificationBackOff : Apart emergencyDespiteNoDnnTimer heldBackByModificationBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteNoDnnTimer_or_mayReleaseDespiteBackOff : Apart emergencyDespiteNoDnnTimer mayReleaseDespiteBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteNoDnnTimer_or_noCiotWhileCongested : Apart emergencyDespiteNoDnnTimer noCiotWhileCongested := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteNoDnnTimer_or_noModificationAfterS1Refusal : Apart emergencyDespiteNoDnnTimer noModificationAfterS1Refusal := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDespiteNoDnnTimer_or_noModificationForEmergency : Apart emergencyDespiteNoDnnTimer noModificationForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_ensuresSteeringCapability : Apart endsAtCommandReject ensuresSteeringCapability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_handlesPortContainer : Apart endsAtCommandReject handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_readsSteeringBits : Apart endsAtCommandReject readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_rejectsEmergencyModification : Apart endsAtCommandReject rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_rejectsExemptedModification : Apart endsAtCommandReject rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_rejectsMaWithoutSteering : Apart endsAtCommandReject rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_rejectsUnacceptedModification : Apart endsAtCommandReject rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtCommandReject_or_rejectsUnacceptedRelease : Apart endsAtCommandReject rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_endsAtReleaseReject : Apart endsAtModificationReject endsAtReleaseReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_equivalentBackOff : Apart endsAtModificationReject equivalentBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_ignoresBackOffForSomeCauses : Apart endsAtModificationReject ignoresBackOffForSomeCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_ignoresReattemptAtCongestion : Apart endsAtModificationReject ignoresReattemptAtCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_ignoresReattemptWithoutBackOff : Apart endsAtModificationReject ignoresReattemptWithoutBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def endsAtModificationReject_with_localReleaseAt43 : Agree endsAtModificationReject localReleaseAt43 := ⟨{ facts := [(smMessageIs modificationRejectName, true), (smCauseIs 43, true), (smMessageIs releaseRejectName, false)], deed := stops t3581, done := true }, by decide +kernel⟩
theorem endsAtModificationReject_or_mayAskAgainAfterCongestion : Apart endsAtModificationReject mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_mayModifyAfterZeroBackOff : Apart endsAtModificationReject mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_mayReleaseAt31 : Apart endsAtModificationReject mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_mbsOutcomeAtReject : Apart endsAtModificationReject mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
