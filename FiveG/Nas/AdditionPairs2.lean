import FiveG.Nas.CommonAdditions
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.General.SliceAdditions
import FiveG.Nas.Mobility.GapAdditions
import FiveG.Nas.Mobility.IdentityAdditions
import FiveG.Nas.Objections
import FiveG.Nas.Registration.Accepting
import FiveG.Nas.Registration.Applying
import FiveG.Nas.Registration.Refusing
import FiveG.Nas.Registration.Slicing
import FiveG.Nas.Registration.UpdateAcceptedMore
import FiveG.Nas.Registration.UpdateAccepting
import FiveG.Nas.Registration.UpdateRefusedMore

/-! The pairs of the rules added after the readings of 24.501 4.4 to 5.5.1.3, part 2: a situation where both are respected, or the proof that there is none. -/
namespace FiveG.Nas

theorem explainsNoReactivation_or_forgetsOldUnavailability : Apart explainsNoReactivation forgetsOldUnavailability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_releasesForMusimAsk : Apart explainsNoReactivation releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_settlesPagingRestriction : Apart explainsNoReactivation settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fitsConfiguredToNssrg_or_pendingSharesNssrg : Apart fitsConfiguredToNssrg pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fitsConfiguredToNssrg_or_replacementInUpdate : Apart fitsConfiguredToNssrg replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_holdsOldResources : Apart forgetsOldUnavailability holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_keepsEmergencyInAccept : Apart forgetsOldUnavailability keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_mayAcceptForEmergency : Apart forgetsOldUnavailability mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_mayAnswerUnknownUe : Apart forgetsOldUnavailability mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_mayExplainNoReactivation : Apart forgetsOldUnavailability mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_mayReactivateForD : Apart forgetsOldUnavailability mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_reactivatesOnUplinkStatus : Apart forgetsOldUnavailability reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_releasesForMusimAsk : Apart forgetsOldUnavailability releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_sendsAcceptWhenAccepted : Apart forgetsOldUnavailability sendsAcceptWhenAccepted := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_settlesPagingRestriction : Apart forgetsOldUnavailability settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_sparesSwitchedSessions : Apart forgetsOldUnavailability sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_storesUeCapabilities : Apart forgetsOldUnavailability storesUeCapabilities := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem forgetsOldUnavailability_or_syncsSessionStatus : Apart forgetsOldUnavailability syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesAllowedToRequest_or_pendingSharesNssrg : Apart givesAllowedToRequest pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesAllowedToRequest_or_replacementInUpdate : Apart givesAllowedToRequest replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesFreeDefaults_or_pendingSharesNssrg : Apart givesFreeDefaults pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesFreeDefaults_or_replacementInUpdate : Apart givesFreeDefaults replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesNewConfigured_or_pendingSharesNssrg : Apart givesNewConfigured pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesNewConfigured_or_replacementInUpdate : Apart givesNewConfigured replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPartialNssais_or_pendingSharesNssrg : Apart givesPartialNssais pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPartialNssais_or_replacementInUpdate : Apart givesPartialNssais replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPendingInUpdate_or_pendingSharesNssrg : Apart givesPendingInUpdate pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPendingInUpdate_or_replacementInUpdate : Apart givesPendingInUpdate replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem gutiInOtherMessages_or_suciInOtherMessages : Apart gutiInOtherMessages suciInOtherMessages := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesFullSlices_or_pendingSharesNssrg : Apart handlesFullSlices pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesFullSlices_or_replacementInUpdate : Apart handlesFullSlices replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_releasesForMusimAsk : Apart holdsOldResources releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_settlesPagingRestriction : Apart holdsOldResources settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_releasesForMusimAsk : Apart keepsEmergencyInAccept releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_settlesPagingRestriction : Apart keepsEmergencyInAccept settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsSessionsWithoutSupport_or_mayWorkDual : Apart keepsSessionsWithoutSupport mayWorkDual := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsSessionsWithoutSupport_or_noPathSwitching : Apart keepsSessionsWithoutSupport noPathSwitching := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsSessionsWithoutSupport_or_tellsUpperLayersAtAccept : Apart keepsSessionsWithoutSupport tellsUpperLayersAtAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem leavesForeignTaisOfReject_or_takesTaisOfUpdateReject : Apart leavesForeignTaisOfReject takesTaisOfUpdateReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsNsagTaiLists_or_pendingSharesNssrg : Apart limitsNsagTaiLists pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsNsagTaiLists_or_replacementInUpdate : Apart limitsNsagTaiLists replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mapsConfiguredSlices_or_pendingSharesNssrg : Apart mapsConfiguredSlices pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mapsConfiguredSlices_or_replacementInUpdate : Apart mapsConfiguredSlices replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_releasesForMusimAsk : Apart mayAcceptForEmergency releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_settlesPagingRestriction : Apart mayAcceptForEmergency settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAnswerUnknownUe_or_releasesForMusimAsk : Apart mayAnswerUnknownUe releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAnswerUnknownUe_or_settlesPagingRestriction : Apart mayAnswerUnknownUe settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayExplainNoReactivation_or_releasesForMusimAsk : Apart mayExplainNoReactivation releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayExplainNoReactivation_or_settlesPagingRestriction : Apart mayExplainNoReactivation settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNewConfigured_or_pendingSharesNssrg : Apart mayGiveNewConfigured pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNewConfigured_or_replacementInUpdate : Apart mayGiveNewConfigured replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNsagInfo_or_pendingSharesNssrg : Apart mayGiveNsagInfo pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNsagInfo_or_replacementInUpdate : Apart mayGiveNsagInfo replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGivePagingProbability_or_noPagingProbabilityWithoutSupport : Apart mayGivePagingProbability noPagingProbabilityWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRejectedNssai_or_pendingSharesNssrg : Apart mayGiveRejectedNssai pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRejectedNssai_or_replacementInUpdate : Apart mayGiveRejectedNssai replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_mayRejectForGateway : Apart mayGiveReturnRangeInReject mayRejectForGateway := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_mayRejectLocalized : Apart mayGiveReturnRangeInReject mayRejectLocalized := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_noBackOffWithOtherCause : Apart mayGiveReturnRangeInReject noBackOffWithOtherCause := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_noCagCauseWithoutCag : Apart mayGiveReturnRangeInReject noCagCauseWithoutCag := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_noReturnRangeOtherwise : Apart mayGiveReturnRangeInReject noReturnRangeOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_rejectsBadRequest : Apart mayGiveReturnRangeInReject rejectsBadRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_rejectsForServices : Apart mayGiveReturnRangeInReject rejectsForServices := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_rejectsForUtilization : Apart mayGiveReturnRangeInReject rejectsForUtilization := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_rejectsInitialRequest : Apart mayGiveReturnRangeInReject rejectsInitialRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveReturnRangeInReject_or_rejectsWithoutCag : Apart mayGiveReturnRangeInReject rejectsWithoutCag := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveSliceBackOff_or_pendingSharesNssrg : Apart mayGiveSliceBackOff pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveSliceBackOff_or_replacementInUpdate : Apart mayGiveSliceBackOff replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveTimeValidity_or_noTimeValidityWithoutSupport : Apart mayGiveTimeValidity noTimeValidityWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateSnpnSi_or_noSnpnSiOtherwise : Apart mayIndicateSnpnSi noSnpnSiOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayIndicateSnpnSi_or_sorAckIndicators : Apart mayIndicateSnpnSi sorAckIndicators := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayPartlyRejectWithPending_or_pendingSharesNssrg : Apart mayPartlyRejectWithPending pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayPartlyRejectWithPending_or_replacementInUpdate : Apart mayPartlyRejectWithPending replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReactivateForD_or_releasesForMusimAsk : Apart mayReactivateForD releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReactivateForD_or_settlesPagingRestriction : Apart mayReactivateForD settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
