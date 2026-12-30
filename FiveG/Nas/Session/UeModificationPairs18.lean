import FiveG.Nas.Session.Authorization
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

theorem ignoresCommandDuringRelease_or_mayGiveMbsStartUp : Apart ignoresCommandDuringRelease mayGiveMbsStartUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_mayJoinAfterZeroTimer : Apart ignoresCommandDuringRelease mayJoinAfterZeroTimer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_mayMarkL4s : Apart ignoresCommandDuringRelease mayMarkL4s := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_mayUseDescriptionsOfCommand : Apart ignoresCommandDuringRelease mayUseDescriptionsOfCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_modificationRetransmission : Apart ignoresCommandDuringRelease modificationRetransmission := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_notAlwaysOnOtherwise : Apart ignoresCommandDuringRelease notAlwaysOnOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_ownModificationYields : Apart ignoresCommandDuringRelease ownModificationYields := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_passesDnMessageUp : Apart ignoresCommandDuringRelease passesDnMessageUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_passesEdgeInformationUp : Apart ignoresCommandDuringRelease passesEdgeInformationUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_passesUuaaRevocationUp : Apart ignoresCommandDuringRelease passesUuaaRevocationUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_processesCommandInOrder : Apart ignoresCommandDuringRelease processesCommandInOrder := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_rejectsModification : Apart ignoresCommandDuringRelease rejectsModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_releaseCollisionAtUe : Apart ignoresCommandDuringRelease releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_releaseCommandWinsOverModification : Apart ignoresCommandDuringRelease releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_releasesAtCommand : Apart ignoresCommandDuringRelease releasesAtCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_releasesOnOtherAccessAnyway : Apart ignoresCommandDuringRelease releasesOnOtherAccessAnyway := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_replacesStoredQos : Apart ignoresCommandDuringRelease replacesStoredQos := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_reportYieldsToRelease : Apart ignoresCommandDuringRelease reportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_shouldCopySsc3Session : Apart ignoresCommandDuringRelease shouldCopySsc3Session := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_shouldKeepPti : Apart ignoresCommandDuringRelease shouldKeepPti := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_shouldReestablishAfterRelease : Apart ignoresCommandDuringRelease shouldReestablishAfterRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_shouldReestablishSsc3 : Apart ignoresCommandDuringRelease shouldReestablishSsc3 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_ssc3SliceOfNewSession : Apart ignoresCommandDuringRelease ssc3SliceOfNewSession := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_startsSliceTimerAtRelease : Apart ignoresCommandDuringRelease startsSliceTimerAtRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_stopsBackOffOnCommand : Apart ignoresCommandDuringRelease stopsBackOffOnCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_storesRateControlOfCommand : Apart ignoresCommandDuringRelease storesRateControlOfCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_takesAlternativeSlice : Apart ignoresCommandDuringRelease takesAlternativeSlice := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_takesAlwaysOnOfCommand : Apart ignoresCommandDuringRelease takesAlwaysOnOfCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_takesAuthBackOff : Apart ignoresCommandDuringRelease takesAuthBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_takesL4sIndication : Apart ignoresCommandDuringRelease takesL4sIndication := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_takesMbsDecision : Apart ignoresCommandDuringRelease takesMbsDecision := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_takesProtocolDescriptions : Apart ignoresCommandDuringRelease takesProtocolDescriptions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_takesReleaseBackOff : Apart ignoresCommandDuringRelease takesReleaseBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresCommandDuringRelease_or_updatesEbiAssociation : Apart ignoresCommandDuringRelease updatesEbiAssociation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresDuringOwnRelease_or_releaseCollisionAtUe : Apart ignoresDuringOwnRelease releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresDuringOwnRelease_or_releaseCommandWinsOverModification : Apart ignoresDuringOwnRelease releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresModificationRequest_or_readsSteeringBits : Apart ignoresModificationRequest readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresModificationRequest_or_rejectsEmergencyModification : Apart ignoresModificationRequest rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresModificationRequest_or_rejectsExemptedModification : Apart ignoresModificationRequest rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresModificationRequest_or_rejectsMaWithoutSteering : Apart ignoresModificationRequest rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresModificationRequest_or_rejectsUnacceptedModification : Apart ignoresModificationRequest rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresModificationRequest_or_rejectsUnacceptedRelease : Apart ignoresModificationRequest rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_ignoresReattemptWithoutBackOff : Apart ignoresReattemptAtCongestion ignoresReattemptWithoutBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_localReleaseAt43 : Apart ignoresReattemptAtCongestion localReleaseAt43 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_mayAskAgainAfterCongestion : Apart ignoresReattemptAtCongestion mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_mayModifyAfterZeroBackOff : Apart ignoresReattemptAtCongestion mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_mayReleaseAt31 : Apart ignoresReattemptAtCongestion mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_mbsOutcomeAtReject : Apart ignoresReattemptAtCongestion mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_noBackOffWhenIgnored : Apart ignoresReattemptAtCongestion noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReattemptAtCongestion_or_passesErrorCauseUp : Apart ignoresReattemptAtCongestion passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
