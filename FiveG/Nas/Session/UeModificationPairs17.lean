import FiveG.Nas.Session.Authorization
import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.Congestion
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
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

theorem handlesPortContainer_or_readsSteeringBits : Apart handlesPortContainer readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_rejectsEmergencyModification : Apart handlesPortContainer rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_rejectsExemptedModification : Apart handlesPortContainer rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_rejectsMaWithoutSteering : Apart handlesPortContainer rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_rejectsUnacceptedModification : Apart handlesPortContainer rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_rejectsUnacceptedRelease : Apart handlesPortContainer rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_releaseRequestDuringRelease : Apart handlesPortContainer releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_releaseRequestWins : Apart handlesPortContainer releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_smfAnswersInactiveReport : Apart handlesPortContainer smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesPortContainer_or_smfReportYieldsToRelease : Apart handlesPortContainer smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handsPortContainerDown_or_ignoresCommandDuringRelease : Apart handsPortContainerDown ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handsPortContainerDown_or_releaseCollisionAtUe : Apart handsPortContainerDown releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handsPortContainerDown_or_releaseCommandWinsOverModification : Apart handsPortContainerDown releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem heldBackByModificationBackOff_or_highPriorityDespiteBackOff : Apart heldBackByModificationBackOff highPriorityDespiteBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem heldBackByModificationBackOff_or_mayReleaseDespiteBackOff : Apart heldBackByModificationBackOff mayReleaseDespiteBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem heldBackByModificationBackOff_or_noAuthRetryWhileHeld : Apart heldBackByModificationBackOff noAuthRetryWhileHeld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem heldBackByModificationBackOff_or_noCiotWhileCongested : Apart heldBackByModificationBackOff noCiotWhileCongested := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def heldBackByModificationBackOff_with_noModificationAfterS1Refusal : Agree heldBackByModificationBackOff noModificationAfterS1Refusal := ⟨{ facts := [(blockedBy rejectionBackOff, true), (blockedBy s1BackOff, true), (s1BackOffForbidsN1, true), (highPriority, false), (dataOffChange, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
def heldBackByModificationBackOff_with_noModificationForEmergency : Agree heldBackByModificationBackOff noModificationForEmergency := ⟨{ facts := [(blockedBy rejectionBackOff, true), (emergencySession, true), (highPriority, false), (dataOffChange, false), (forCapabilityIndication, false), (forErrorCase, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
theorem heldBackByModificationBackOff_or_smContextFirst : Apart heldBackByModificationBackOff smContextFirst := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem heldBackByModificationBackOff_or_smOnlyWithMmContext : Apart heldBackByModificationBackOff smOnlyWithMmContext := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem highPriorityDespiteBackOff_or_mayReleaseDespiteBackOff : Apart highPriorityDespiteBackOff mayReleaseDespiteBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem highPriorityDespiteBackOff_or_noCiotWhileCongested : Apart highPriorityDespiteBackOff noCiotWhileCongested := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem highPriorityDespiteBackOff_or_noModificationAfterS1Refusal : Apart highPriorityDespiteBackOff noModificationAfterS1Refusal := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem highPriorityDespiteBackOff_or_noModificationForEmergency : Apart highPriorityDespiteBackOff noModificationForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def ignoresBackOffForSomeCauses_with_ignoresReattemptAtCongestion : Agree ignoresBackOffForSomeCauses ignoresReattemptAtCongestion := ⟨{ facts := [(smMessageIs modificationRejectName, true), (smCauseIs 46, true), (smCauseIs 26, true), (backOffInMessage, true), (smMessageIs releaseRejectName, false)], deed := ignores "Re-attempt indicator IE", done := true }, by decide +kernel⟩
def ignoresBackOffForSomeCauses_with_ignoresReattemptWithoutBackOff : Agree ignoresBackOffForSomeCauses ignoresReattemptWithoutBackOff := ⟨{ facts := [(smMessageIs modificationRejectName, true), (smCauseIs 46, true), (smMessageIs releaseRejectName, false), (backOffInMessage, false), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false)], deed := ignores "Re-attempt indicator IE", done := true }, by decide +kernel⟩
theorem ignoresBackOffForSomeCauses_or_localReleaseAt43 : Apart ignoresBackOffForSomeCauses localReleaseAt43 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_mayAskAgainAfterCongestion : Apart ignoresBackOffForSomeCauses mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_mayModifyAfterZeroBackOff : Apart ignoresBackOffForSomeCauses mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_mayReleaseAt31 : Apart ignoresBackOffForSomeCauses mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_mbsOutcomeAtReject : Apart ignoresBackOffForSomeCauses mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_noBackOffWhenIgnored : Apart ignoresBackOffForSomeCauses noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_passesErrorCauseUp : Apart ignoresBackOffForSomeCauses passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_retryTimerFor32And33 : Apart ignoresBackOffForSomeCauses retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_stopsTimerAt31 : Apart ignoresBackOffForSomeCauses stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_takesCongestionBackOff : Apart ignoresBackOffForSomeCauses takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffForSomeCauses_or_takesRejectBackOff : Apart ignoresBackOffForSomeCauses takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffWith39_or_ignoresCommandDuringRelease : Apart ignoresBackOffWith39 ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffWith39_or_releaseCollisionAtUe : Apart ignoresBackOffWith39 releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresBackOffWith39_or_releaseCommandWinsOverModification : Apart ignoresBackOffWith39 releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_ignoresDuringOwnRelease : Apart ignoresCommandDuringRelease ignoresDuringOwnRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_ignoresReattemptWith26 : Apart ignoresCommandDuringRelease ignoresReattemptWith26 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_insufficientResourcesCause : Apart ignoresCommandDuringRelease insufficientResourcesCause := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_keepsAssociationWithoutEbi : Apart ignoresCommandDuringRelease keepsAssociationWithoutEbi := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_keepsEmergencyTimers : Apart ignoresCommandDuringRelease keepsEmergencyTimers := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_leavesMbsAtRelease : Apart ignoresCommandDuringRelease leavesMbsAtRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_mayAskAgainAfterRelease : Apart ignoresCommandDuringRelease mayAskAgainAfterRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_mayAskOneDeletion : Apart ignoresCommandDuringRelease mayAskOneDeletion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_mayGiveLifetimeUp : Apart ignoresCommandDuringRelease mayGiveLifetimeUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
