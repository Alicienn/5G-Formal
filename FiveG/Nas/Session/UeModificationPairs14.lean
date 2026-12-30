import FiveG.Nas.Session.Authorization
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.StatusAndReport
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem endsAtModificationReject_or_noBackOffWhenIgnored : Apart endsAtModificationReject noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_passesErrorCauseUp : Apart endsAtModificationReject passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_retryTimerFor32And33 : Apart endsAtModificationReject retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_takesCongestionBackOff : Apart endsAtModificationReject takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtModificationReject_or_takesRejectBackOff : Apart endsAtModificationReject takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_equivalentBackOff : Apart endsAtReleaseReject equivalentBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_ignoresBackOffForSomeCauses : Apart endsAtReleaseReject ignoresBackOffForSomeCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_ignoresReattemptAtCongestion : Apart endsAtReleaseReject ignoresReattemptAtCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_ignoresReattemptWithoutBackOff : Apart endsAtReleaseReject ignoresReattemptWithoutBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_localReleaseAt43 : Apart endsAtReleaseReject localReleaseAt43 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_mayAskAgainAfterCongestion : Apart endsAtReleaseReject mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_mayModifyAfterZeroBackOff : Apart endsAtReleaseReject mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_mayReleaseAt31 : Apart endsAtReleaseReject mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_mbsOutcomeAtReject : Apart endsAtReleaseReject mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_noBackOffWhenIgnored : Apart endsAtReleaseReject noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_passesErrorCauseUp : Apart endsAtReleaseReject passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_retryTimerFor32And33 : Apart endsAtReleaseReject retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_stopsTimerAt31 : Apart endsAtReleaseReject stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_takesCongestionBackOff : Apart endsAtReleaseReject takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAtReleaseReject_or_takesRejectBackOff : Apart endsAtReleaseReject takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_ensuresSteeringCapability : Apart endsAuthRound ensuresSteeringCapability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_handlesPortContainer : Apart endsAuthRound handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_readsSteeringBits : Apart endsAuthRound readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_rejectsEmergencyModification : Apart endsAuthRound rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_rejectsExemptedModification : Apart endsAuthRound rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_rejectsMaWithoutSteering : Apart endsAuthRound rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_rejectsUnacceptedModification : Apart endsAuthRound rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsAuthRound_or_rejectsUnacceptedRelease : Apart endsAuthRound rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_ensuresSteeringCapability : Apart endsModificationAtSmf ensuresSteeringCapability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_handlesPortContainer : Apart endsModificationAtSmf handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_readsSteeringBits : Apart endsModificationAtSmf readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_rejectsEmergencyModification : Apart endsModificationAtSmf rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_rejectsExemptedModification : Apart endsModificationAtSmf rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_rejectsMaWithoutSteering : Apart endsModificationAtSmf rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_rejectsUnacceptedModification : Apart endsModificationAtSmf rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsModificationAtSmf_or_rejectsUnacceptedRelease : Apart endsModificationAtSmf rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsOwnRequest_or_ignoresCommandDuringRelease : Apart endsOwnRequest ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def endsOwnRequest_with_releaseCollisionAtUe : Agree endsOwnRequest releaseCollisionAtUe := ⟨{ facts := [(smMessageIs releaseCommandName, true), (ptiOfOwnRelease, true), (releasingIt, true), (noPtiGiven, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false), (maSession, false)], deed := stops t3582, done := true }, by decide +kernel⟩
theorem endsOwnRequest_or_releaseCommandWinsOverModification : Apart endsOwnRequest releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_ensuresSteeringCapability : Apart endsReleaseAtSmf ensuresSteeringCapability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_handlesPortContainer : Apart endsReleaseAtSmf handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_readsSteeringBits : Apart endsReleaseAtSmf readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_rejectsEmergencyModification : Apart endsReleaseAtSmf rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_rejectsExemptedModification : Apart endsReleaseAtSmf rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_rejectsMaWithoutSteering : Apart endsReleaseAtSmf rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_rejectsUnacceptedModification : Apart endsReleaseAtSmf rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsReleaseAtSmf_or_rejectsUnacceptedRelease : Apart endsReleaseAtSmf rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsRemoteReport_or_ignoresCommandDuringRelease : Apart endsRemoteReport ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsRemoteReport_or_releaseCollisionAtUe : Apart endsRemoteReport releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem endsRemoteReport_or_releaseCommandWinsOverModification : Apart endsRemoteReport releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
