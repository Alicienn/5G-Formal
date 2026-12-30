import FiveG.Nas.Session.Authorization
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.StatusAndReport
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem ensuresSteeringCapability_or_establishmentWinsOverModification : Apart ensuresSteeringCapability establishmentWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_handlesPortContainer : Apart ensuresSteeringCapability handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_ignoresModificationRequest : Apart ensuresSteeringCapability ignoresModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_readsSteeringBits : Apart ensuresSteeringCapability readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_rejectsEmergencyModification : Apart ensuresSteeringCapability rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_rejectsExemptedModification : Apart ensuresSteeringCapability rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_rejectsMaWithoutSteering : Apart ensuresSteeringCapability rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_rejectsUnacceptedModification : Apart ensuresSteeringCapability rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_rejectsUnacceptedRelease : Apart ensuresSteeringCapability rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_releaseRequestDuringRelease : Apart ensuresSteeringCapability releaseRequestDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_releaseRequestWins : Apart ensuresSteeringCapability releaseRequestWins := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_smfAnswersInactiveReport : Apart ensuresSteeringCapability smfAnswersInactiveReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ensuresSteeringCapability_or_smfReportYieldsToRelease : Apart ensuresSteeringCapability smfReportYieldsToRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_ignoresBackOffForSomeCauses : Apart equivalentBackOff ignoresBackOffForSomeCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_ignoresReattemptAtCongestion : Apart equivalentBackOff ignoresReattemptAtCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_ignoresReattemptWithoutBackOff : Apart equivalentBackOff ignoresReattemptWithoutBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_localReleaseAt43 : Apart equivalentBackOff localReleaseAt43 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_mayAskAgainAfterCongestion : Apart equivalentBackOff mayAskAgainAfterCongestion := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_mayModifyAfterZeroBackOff : Apart equivalentBackOff mayModifyAfterZeroBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_mayReleaseAt31 : Apart equivalentBackOff mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_mbsOutcomeAtReject : Apart equivalentBackOff mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_noBackOffWhenIgnored : Apart equivalentBackOff noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_passesErrorCauseUp : Apart equivalentBackOff passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_retryTimerFor32And33 : Apart equivalentBackOff retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_stopsTimerAt31 : Apart equivalentBackOff stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_takesCongestionBackOff : Apart equivalentBackOff takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem equivalentBackOff_or_takesRejectBackOff : Apart equivalentBackOff takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishesInNewNetwork_or_keepsBackOffAcrossChanges : Apart establishesInNewNetwork keepsBackOffAcrossChanges := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishesInNewNetwork_or_keepsModificationBackOff : Apart establishesInNewNetwork keepsModificationBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishesInNewNetwork_or_mayModifyInNewNetwork : Apart establishesInNewNetwork mayModifyInNewNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishesInNewNetwork_or_mayNotRetryInEquivalent : Apart establishesInNewNetwork mayNotRetryInEquivalent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishesInNewNetwork_or_s1BackOffNoBarrier : Apart establishesInNewNetwork s1BackOffNoBarrier := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentWinsOverModification_or_handlesPortContainer : Apart establishmentWinsOverModification handlesPortContainer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentWinsOverModification_or_readsSteeringBits : Apart establishmentWinsOverModification readsSteeringBits := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentWinsOverModification_or_rejectsEmergencyModification : Apart establishmentWinsOverModification rejectsEmergencyModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentWinsOverModification_or_rejectsExemptedModification : Apart establishmentWinsOverModification rejectsExemptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentWinsOverModification_or_rejectsMaWithoutSteering : Apart establishmentWinsOverModification rejectsMaWithoutSteering := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentWinsOverModification_or_rejectsUnacceptedModification : Apart establishmentWinsOverModification rejectsUnacceptedModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentWinsOverModification_or_rejectsUnacceptedRelease : Apart establishmentWinsOverModification rejectsUnacceptedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_givesDataOffStatusInRequests : Apart filterNumberAfterS1 givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_indicatesEdgeSupport : Apart filterNumberAfterS1 indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_indicatesMultiHoming : Apart filterNumberAfterS1 indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_integrityRateAfterS1 : Apart filterNumberAfterS1 integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mayAskMaUpgrade : Apart filterNumberAfterS1 mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mayAskRedundancy : Apart filterNumberAfterS1 mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mayGiveDelayBudget : Apart filterNumberAfterS1 mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mayIndicatePortTransfer : Apart filterNumberAfterS1 mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mayIndicateRtpmmii : Apart filterNumberAfterS1 mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mayLeaveOutUnchangedStatus : Apart filterNumberAfterS1 mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filterNumberAfterS1_or_mayRequestRds : Apart filterNumberAfterS1 mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
