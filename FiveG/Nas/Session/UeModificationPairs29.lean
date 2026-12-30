import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Authorization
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

theorem qriOfRequest_or_urspReportsInModification : Apart qriOfRequest urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_rejectsEmergencyModification : Apart readsSteeringBits rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_rejectsExemptedModification : Apart readsSteeringBits rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_rejectsMaWithoutSteering : Apart readsSteeringBits rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_rejectsUnacceptedModification : Apart readsSteeringBits rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_rejectsUnacceptedRelease : Apart readsSteeringBits rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_releaseRequestDuringRelease : Apart readsSteeringBits releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_releaseRequestWins : Apart readsSteeringBits releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_smfAnswersInactiveReport : Apart readsSteeringBits smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsSteeringBits_or_smfReportYieldsToRelease : Apart readsSteeringBits smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rediscoveryAfterS1_or_requestsQosHandling : Apart rediscoveryAfterS1 requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rediscoveryAfterS1_or_rqosBitAfterS1 : Apart rediscoveryAfterS1 rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rediscoveryAfterS1_or_rqosBitAtRevocation : Apart rediscoveryAfterS1 rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rediscoveryAfterS1_or_sessionTypeFromStack : Apart rediscoveryAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rediscoveryAfterS1_or_urspReportsInModification : Apart rediscoveryAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_rejectsExemptedModification : Apart rejectsEmergencyModification rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_rejectsMaWithoutSteering : Apart rejectsEmergencyModification rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_rejectsUnacceptedModification : Apart rejectsEmergencyModification rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_rejectsUnacceptedRelease : Apart rejectsEmergencyModification rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_releaseRequestDuringRelease : Apart rejectsEmergencyModification releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_releaseRequestWins : Apart rejectsEmergencyModification releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_smfAnswersInactiveReport : Apart rejectsEmergencyModification smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsEmergencyModification_or_smfReportYieldsToRelease : Apart rejectsEmergencyModification smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsExemptedModification_or_rejectsMaWithoutSteering : Apart rejectsExemptedModification rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsExemptedModification_or_rejectsUnacceptedModification : Apart rejectsExemptedModification rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsExemptedModification_or_rejectsUnacceptedRelease : Apart rejectsExemptedModification rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsExemptedModification_or_releaseRequestDuringRelease : Apart rejectsExemptedModification releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsExemptedModification_or_releaseRequestWins : Apart rejectsExemptedModification releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsExemptedModification_or_smfAnswersInactiveReport : Apart rejectsExemptedModification smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsExemptedModification_or_smfReportYieldsToRelease : Apart rejectsExemptedModification smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsMaWithoutSteering_or_rejectsUnacceptedModification : Apart rejectsMaWithoutSteering rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsMaWithoutSteering_or_rejectsUnacceptedRelease : Apart rejectsMaWithoutSteering rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsMaWithoutSteering_or_releaseRequestDuringRelease : Apart rejectsMaWithoutSteering releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsMaWithoutSteering_or_releaseRequestWins : Apart rejectsMaWithoutSteering releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsMaWithoutSteering_or_smfAnswersInactiveReport : Apart rejectsMaWithoutSteering smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsMaWithoutSteering_or_smfReportYieldsToRelease : Apart rejectsMaWithoutSteering smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsModification_or_releaseCollisionAtUe : Apart rejectsModification releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsModification_or_releaseCommandWinsOverModification : Apart rejectsModification releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedModification_or_rejectsUnacceptedRelease : Apart rejectsUnacceptedModification rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedModification_or_releaseRequestDuringRelease : Apart rejectsUnacceptedModification releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedModification_or_releaseRequestWins : Apart rejectsUnacceptedModification releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedModification_or_smfAnswersInactiveReport : Apart rejectsUnacceptedModification smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedModification_or_smfReportYieldsToRelease : Apart rejectsUnacceptedModification smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedRelease_or_releaseRequestDuringRelease : Apart rejectsUnacceptedRelease releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedRelease_or_releaseRequestWins : Apart rejectsUnacceptedRelease releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedRelease_or_smfAnswersInactiveReport : Apart rejectsUnacceptedRelease smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectsUnacceptedRelease_or_smfReportYieldsToRelease : Apart rejectsUnacceptedRelease smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def releaseCollisionAtUe_with_releaseCommandWinsOverModification : Agree releaseCollisionAtUe releaseCommandWinsOverModification := ⟨{ facts := [(smMessageIs releaseCommandName, true), (releasingIt, true), (noPtiGiven, true), (maSession, true), (withIe accessTypeIe, true), (userPlaneOnBoth, true), (modifyingOwnIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := continues nwReleaseProc, done := true }, by decide +kernel⟩
theorem releaseCollisionAtUe_or_releasesAtCommand : Apart releaseCollisionAtUe releasesAtCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_releasesOnOtherAccessAnyway : Apart releaseCollisionAtUe releasesOnOtherAccessAnyway := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
