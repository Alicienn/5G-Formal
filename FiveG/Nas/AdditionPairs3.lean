import FiveG.Nas.CommonAdditions
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.General.ServiceAdditions
import FiveG.Nas.Objections
import FiveG.Nas.Registration.Accepted
import FiveG.Nas.Registration.Accepting
import FiveG.Nas.Registration.Refused
import FiveG.Nas.Registration.Refusing
import FiveG.Nas.Registration.RegistrationAdditions
import FiveG.Nas.Registration.Slicing
import FiveG.Nas.Registration.UpdateAccepted
import FiveG.Nas.Registration.UpdateAcceptedMore
import FiveG.Nas.Registration.UpdateAccepting
import FiveG.Nas.Registration.UpdateRefused
import FiveG.Nas.Registration.UpdateRefusedMore

/-! The pairs of the rules added after the readings of 24.501 4.4 to 5.5.1.3, part 3: a situation where both are respected, or the proof that there is none. -/
namespace FiveG.Nas

theorem mayRejectForGateway_or_noReturnRangeOtherwise : Apart mayRejectForGateway noReturnRangeOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRejectLocalized_or_noReturnRangeOtherwise : Apart mayRejectLocalized noReturnRangeOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRenewAllowed_or_pendingSharesNssrg : Apart mayRenewAllowed pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRenewAllowed_or_replacementInUpdate : Apart mayRenewAllowed replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayUpdateWithFreeSlices_or_noDefaultSlicesInAreaUpdate : Apart mayUpdateWithFreeSlices noDefaultSlicesInAreaUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem mayUpdateWithFreeSlices_or_noSlicesAborts : Apart mayUpdateWithFreeSlices noSlicesAborts := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem mayUpdateWithFreeSlices_or_noSlicesInArea : Apart mayUpdateWithFreeSlices noSlicesInArea := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem mayUpdateWithFreeSlices_or_noSlicesInAreaUpdate : Apart mayUpdateWithFreeSlices noSlicesInAreaUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem mayUpdateWithFreeSlices_or_noSlicesInUpdate : Apart mayUpdateWithFreeSlices noSlicesInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem mayUpdateWithFreeSlices_or_refusedSlicesSelection : Apart mayUpdateWithFreeSlices refusedSlicesSelection := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem mayUpdateWithoutUas_or_withoutUavIdAgain : Apart mayUpdateWithoutUas withoutUavIdAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noBackOffWithOtherCause_or_noReturnRangeOtherwise : Apart noBackOffWithOtherCause noReturnRangeOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCagCauseWithoutCag_or_noReturnRangeOtherwise : Apart noCagCauseWithoutCag noReturnRangeOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDefaultSlicesInAreaUpdate_or_noSlicesAborts : Apart noDefaultSlicesInAreaUpdate noSlicesAborts := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem noDefaultSlicesInAreaUpdate_or_noSlicesInArea : Apart noDefaultSlicesInAreaUpdate noSlicesInArea := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem noDefaultSlicesInAreaUpdate_or_noSlicesInAreaUpdate : Apart noDefaultSlicesInAreaUpdate noSlicesInAreaUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem noDefaultSlicesInAreaUpdate_or_noSlicesInUpdate : Apart noDefaultSlicesInAreaUpdate noSlicesInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem noDefaultSlicesInAreaUpdate_or_refusedSlicesSelection : Apart noDefaultSlicesInAreaUpdate refusedSlicesSelection := ⟨fun _ h k => Step.casesApart (by decide +kernel) h.2 k.2⟩
theorem noNsacDefaults_or_pendingSharesNssrg : Apart noNsacDefaults pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsacDefaults_or_replacementInUpdate : Apart noNsacDefaults replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_pendingSharesNssrg : Apart noNsagUnasked pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_replacementInUpdate : Apart noNsagUnasked replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPmicWithoutSupport_or_ueSendsPmicByModification : Apart noPmicWithoutSupport ueSendsPmicByModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRejectedInOnboarding_or_pendingSharesNssrg : Apart noRejectedInOnboarding pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRejectedInOnboarding_or_replacementInUpdate : Apart noRejectedInOnboarding replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noReturnRangeOtherwise_or_rejectsBadRequest : Apart noReturnRangeOtherwise rejectsBadRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noReturnRangeOtherwise_or_rejectsForServices : Apart noReturnRangeOtherwise rejectsForServices := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noReturnRangeOtherwise_or_rejectsForUtilization : Apart noReturnRangeOtherwise rejectsForUtilization := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noReturnRangeOtherwise_or_rejectsInitialRequest : Apart noReturnRangeOtherwise rejectsInitialRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noReturnRangeOtherwise_or_rejectsWithoutCag : Apart noReturnRangeOtherwise rejectsWithoutCag := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noSnpnSiOtherwise_or_sorAckIndicators : Apart noSnpnSiOtherwise sorAckIndicators := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noTimerForSliceInUpdate_or_storesSliceRejectedInUpdate : Apart noTimerForSliceInUpdate storesSliceRejectedInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noTimerForSliceInUpdate_or_timesSliceRejectedInUpdate : Apart noTimerForSliceInUpdate timesSliceRejectedInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem notRegisteredToBoth_or_readsBothAsThisAccess : Apart notRegisteredToBoth readsBothAsThisAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem peiRefusedInShared_or_takesPeiRefused : Apart peiRefusedInShared takesPeiRefused := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem peiRefusedInShared_or_tellsEmergencyRefused : Apart peiRefusedInShared tellsEmergencyRefused := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingIsComplete_or_pendingSharesNssrg : Apart pendingIsComplete pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingIsComplete_or_replacementInUpdate : Apart pendingIsComplete replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_rejectedGoesInItsIe : Apart pendingSharesNssrg rejectedGoesInItsIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_rejectedNotInOtherIe : Apart pendingSharesNssrg rejectedNotInOtherIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_replacementInAccept : Apart pendingSharesNssrg replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_replacementInUpdate : Apart pendingSharesNssrg replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_shouldNotAllowFull : Apart pendingSharesNssrg shouldNotAllowFull := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_shouldRejectFullForArea : Apart pendingSharesNssrg shouldRejectFullForArea := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_shouldSpreadSliceBackOffs : Apart pendingSharesNssrg shouldSpreadSliceBackOffs := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_splitSubjectIsNotRejected : Apart pendingSharesNssrg splitSubjectIsNotRejected := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingSharesNssrg_or_updatesSliceInformation : Apart pendingSharesNssrg updatesSliceInformation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem reactivatesOnUplinkStatus_or_releasesForMusimAsk : Apart reactivatesOnUplinkStatus releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem reactivatesOnUplinkStatus_or_settlesPagingRestriction : Apart reactivatesOnUplinkStatus settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsBothAsThisAccess_or_readsRegistrationResult : Apart readsBothAsThisAccess readsRegistrationResult := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsBothAsThisAccess_or_smsAllowedForBoth : Apart readsBothAsThisAccess smsAllowedForBoth := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsBothAsThisAccess_or_takesEmergencyBit : Apart readsBothAsThisAccess takesEmergencyBit := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectedGoesInItsIe_or_replacementInUpdate : Apart rejectedGoesInItsIe replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectedNotInOtherIe_or_replacementInUpdate : Apart rejectedNotInOtherIe replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releasesForMusimAsk_or_sendsAcceptWhenAccepted : Apart releasesForMusimAsk sendsAcceptWhenAccepted := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releasesForMusimAsk_or_settlesPagingRestriction : Apart releasesForMusimAsk settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releasesForMusimAsk_or_sparesSwitchedSessions : Apart releasesForMusimAsk sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releasesForMusimAsk_or_storesUeCapabilities : Apart releasesForMusimAsk storesUeCapabilities := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releasesForMusimAsk_or_syncsSessionStatus : Apart releasesForMusimAsk syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInAccept_or_replacementInUpdate : Apart replacementInAccept replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInUpdate_or_shouldNotAllowFull : Apart replacementInUpdate shouldNotAllowFull := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInUpdate_or_shouldRejectFullForArea : Apart replacementInUpdate shouldRejectFullForArea := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInUpdate_or_shouldSpreadSliceBackOffs : Apart replacementInUpdate shouldSpreadSliceBackOffs := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInUpdate_or_splitSubjectIsNotRejected : Apart replacementInUpdate splitSubjectIsNotRejected := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInUpdate_or_updatesSliceInformation : Apart replacementInUpdate updatesSliceInformation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_settlesPagingRestriction : Apart sendsAcceptWhenAccepted settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem settlesPagingRestriction_or_sparesSwitchedSessions : Apart settlesPagingRestriction sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem settlesPagingRestriction_or_storesUeCapabilities : Apart settlesPagingRestriction storesUeCapabilities := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem settlesPagingRestriction_or_syncsSessionStatus : Apart settlesPagingRestriction syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smfSendsNoPmicWithoutSupport_or_smfSendsPmicByModification : Apart smfSendsNoPmicWithoutSupport smfSendsPmicByModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesSliceRejectedInUpdate_or_timesSliceRejectedInUpdate : Apart storesSliceRejectedInUpdate timesSliceRejectedInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
