import FiveG.Nas.Session.Authorization
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.StatusAndReport
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem answersInactiveModification_or_ensuresSteeringCapability : Apart answersInactiveModification ensuresSteeringCapability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_establishmentWinsOverModification : Apart answersInactiveModification establishmentWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_handlesPortContainer : Apart answersInactiveModification handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_ignoresModificationRequest : Apart answersInactiveModification ignoresModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_readsSteeringBits : Apart answersInactiveModification readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_rejectsEmergencyModification : Apart answersInactiveModification rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_rejectsExemptedModification : Apart answersInactiveModification rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_rejectsMaWithoutSteering : Apart answersInactiveModification rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_rejectsUnacceptedModification : Apart answersInactiveModification rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_rejectsUnacceptedRelease : Apart answersInactiveModification rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_releaseRequestDuringRelease : Apart answersInactiveModification releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_releaseRequestWins : Apart answersInactiveModification releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_smfAnswersInactiveReport : Apart answersInactiveModification smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveModification_or_smfReportYieldsToRelease : Apart answersInactiveModification smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_answersRemoteReport : Apart answersInactiveRelease answersRemoteReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_endsAtCommandReject : Apart answersInactiveRelease endsAtCommandReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_endsAuthRound : Apart answersInactiveRelease endsAuthRound := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_endsModificationAtSmf : Apart answersInactiveRelease endsModificationAtSmf := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_endsReleaseAtSmf : Apart answersInactiveRelease endsReleaseAtSmf := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_ensuresSteeringCapability : Apart answersInactiveRelease ensuresSteeringCapability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_establishmentWinsOverModification : Apart answersInactiveRelease establishmentWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_handlesPortContainer : Apart answersInactiveRelease handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_ignoresModificationRequest : Apart answersInactiveRelease ignoresModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_readsSteeringBits : Apart answersInactiveRelease readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_rejectsEmergencyModification : Apart answersInactiveRelease rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_rejectsExemptedModification : Apart answersInactiveRelease rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_rejectsMaWithoutSteering : Apart answersInactiveRelease rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_rejectsUnacceptedModification : Apart answersInactiveRelease rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_rejectsUnacceptedRelease : Apart answersInactiveRelease rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_releaseRequestDuringRelease : Apart answersInactiveRelease releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_releaseRequestWins : Apart answersInactiveRelease releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_smfAnswersInactiveReport : Apart answersInactiveRelease smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveRelease_or_smfReportYieldsToRelease : Apart answersInactiveRelease smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveSession_or_ignoresCommandDuringRelease : Apart answersInactiveSession ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveSession_or_releaseCollisionAtUe : Apart answersInactiveSession releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersInactiveSession_or_releaseCommandWinsOverModification : Apart answersInactiveSession releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_ensuresSteeringCapability : Apart answersRemoteReport ensuresSteeringCapability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_handlesPortContainer : Apart answersRemoteReport handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_readsSteeringBits : Apart answersRemoteReport readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_rejectsEmergencyModification : Apart answersRemoteReport rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_rejectsExemptedModification : Apart answersRemoteReport rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_rejectsMaWithoutSteering : Apart answersRemoteReport rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_rejectsUnacceptedModification : Apart answersRemoteReport rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersRemoteReport_or_rejectsUnacceptedRelease : Apart answersRemoteReport rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSemanticQosErrors_or_ignoresCommandDuringRelease : Apart answersSemanticQosErrors ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSemanticQosErrors_or_releaseCollisionAtUe : Apart answersSemanticQosErrors releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSemanticQosErrors_or_releaseCommandWinsOverModification : Apart answersSemanticQosErrors releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSyntacticQosErrors_or_ignoresCommandDuringRelease : Apart answersSyntacticQosErrors ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSyntacticQosErrors_or_releaseCollisionAtUe : Apart answersSyntacticQosErrors releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSyntacticQosErrors_or_releaseCommandWinsOverModification : Apart answersSyntacticQosErrors releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
