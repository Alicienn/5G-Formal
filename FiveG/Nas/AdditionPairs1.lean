import FiveG.Nas.Mobility.Release
import FiveG.Nas.Mobility.GapAdditions
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Objections
import FiveG.Nas.Registration.Applying
import FiveG.Nas.Registration.Failing
import FiveG.Nas.Registration.Refusing
import FiveG.Nas.Registration.RegistrationAdditions
import FiveG.Nas.Registration.Slicing
import FiveG.Nas.Registration.UpdateAccepted
import FiveG.Nas.Registration.UpdateAcceptedMore
import FiveG.Nas.Registration.UpdateAccepting
import FiveG.Nas.Registration.UpdateRefusedMore

/-! The pairs of the rules added after the readings of 24.501 4.4 to 5.5.1.3, part 1: a situation where both are respected, or the proof that there is none. -/
namespace FiveG.Nas

theorem allowedShareNssrg_or_allowsActivePdnSlices : Apart allowedShareNssrg allowsActivePdnSlices := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowedShareNssrg_or_pendingSharesNssrg : Apart allowedShareNssrg pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowedShareNssrg_or_replacementInUpdate : Apart allowedShareNssrg replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_answersSubjectSlices : Apart allowsActivePdnSlices answersSubjectSlices := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_answersWithDefaults : Apart allowsActivePdnSlices answersWithDefaults := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_answersWithoutNssaa : Apart allowsActivePdnSlices answersWithoutNssaa := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_fitsConfiguredToNssrg : Apart allowsActivePdnSlices fitsConfiguredToNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_givesAllowedToRequest : Apart allowsActivePdnSlices givesAllowedToRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_givesFreeDefaults : Apart allowsActivePdnSlices givesFreeDefaults := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_givesNewConfigured : Apart allowsActivePdnSlices givesNewConfigured := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_givesPartialNssais : Apart allowsActivePdnSlices givesPartialNssais := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_givesPendingInUpdate : Apart allowsActivePdnSlices givesPendingInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_handlesFullSlices : Apart allowsActivePdnSlices handlesFullSlices := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_limitsNsagTaiLists : Apart allowsActivePdnSlices limitsNsagTaiLists := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_mapsConfiguredSlices : Apart allowsActivePdnSlices mapsConfiguredSlices := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_mayGiveNewConfigured : Apart allowsActivePdnSlices mayGiveNewConfigured := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_mayGiveNsagInfo : Apart allowsActivePdnSlices mayGiveNsagInfo := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_mayGiveRejectedNssai : Apart allowsActivePdnSlices mayGiveRejectedNssai := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_mayGiveSliceBackOff : Apart allowsActivePdnSlices mayGiveSliceBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_mayPartlyRejectWithPending : Apart allowsActivePdnSlices mayPartlyRejectWithPending := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_mayRenewAllowed : Apart allowsActivePdnSlices mayRenewAllowed := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_noNsacDefaults : Apart allowsActivePdnSlices noNsacDefaults := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_noNsagUnasked : Apart allowsActivePdnSlices noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_noRejectedInOnboarding : Apart allowsActivePdnSlices noRejectedInOnboarding := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_pendingIsComplete : Apart allowsActivePdnSlices pendingIsComplete := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_pendingSharesNssrg : Apart allowsActivePdnSlices pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_rejectedGoesInItsIe : Apart allowsActivePdnSlices rejectedGoesInItsIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_rejectedNotInOtherIe : Apart allowsActivePdnSlices rejectedNotInOtherIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_replacementInAccept : Apart allowsActivePdnSlices replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_replacementInUpdate : Apart allowsActivePdnSlices replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_shouldNotAllowFull : Apart allowsActivePdnSlices shouldNotAllowFull := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_shouldRejectFullForArea : Apart allowsActivePdnSlices shouldRejectFullForArea := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_shouldSpreadSliceBackOffs : Apart allowsActivePdnSlices shouldSpreadSliceBackOffs := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_splitSubjectIsNotRejected : Apart allowsActivePdnSlices splitSubjectIsNotRejected := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsActivePdnSlices_or_updatesSliceInformation : Apart allowsActivePdnSlices updatesSliceInformation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_forgetsOldUnavailability : Apart answersAllowedStatus forgetsOldUnavailability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_releasesForMusimAsk : Apart answersAllowedStatus releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_settlesPagingRestriction : Apart answersAllowedStatus settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_forgetsOldUnavailability : Apart answersBearerStatus forgetsOldUnavailability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_releasesForMusimAsk : Apart answersBearerStatus releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_settlesPagingRestriction : Apart answersBearerStatus settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_forgetsOldUnavailability : Apart answersEmmRegistered forgetsOldUnavailability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_releasesForMusimAsk : Apart answersEmmRegistered releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_settlesPagingRestriction : Apart answersEmmRegistered settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSubjectSlices_or_pendingSharesNssrg : Apart answersSubjectSlices pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSubjectSlices_or_replacementInUpdate : Apart answersSubjectSlices replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithDefaults_or_pendingSharesNssrg : Apart answersWithDefaults pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithDefaults_or_replacementInUpdate : Apart answersWithDefaults replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithoutNssaa_or_pendingSharesNssrg : Apart answersWithoutNssaa pendingSharesNssrg := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithoutNssaa_or_replacementInUpdate : Apart answersWithoutNssaa replacementInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem choosesRegistrationMode_or_keepsSessionsWithoutSupport : Apart choosesRegistrationMode keepsSessionsWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem choosesRejectCause_or_mayGiveReturnRangeInReject : Apart choosesRejectCause mayGiveReturnRangeInReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem choosesRejectCause_or_noReturnRangeOtherwise : Apart choosesRejectCause noReturnRangeOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem countsFailure_or_doesNotCountThen : Apart countsFailure doesNotCountThen := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem countsFailure_or_emergencyDoesNotWait : Apart countsFailure emergencyDoesNotWait := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
/-- The fifth attempt has failed, in case d1). -/
def countsNoFurther_with_doesNotCountThen : Agree countsNoFurther doesNotCountThen := ⟨{ facts := [(attemptsWereFive, true), (failedByD1, true)], deed := countsAttempt, done := false }, by decide +kernel⟩
theorem countsNoFurther_or_emergencyDoesNotWait : Apart countsNoFurther emergencyDoesNotWait := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem doesNotCountThen_or_emergencyDoesNotWait : Apart doesNotCountThen emergencyDoesNotWait := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem doesNotCountThen_or_givesUpForNow : Apart doesNotCountThen givesUpForNow := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem doesNotCountThen_or_keepsForOtherAccess : Apart doesNotCountThen keepsForOtherAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem doesNotCountThen_or_mayDisableForFailure : Apart doesNotCountThen mayDisableForFailure := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem doesNotCountThen_or_triesAgainSoon : Apart doesNotCountThen triesAgainSoon := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem doesNotCountThen_or_turnsToEpc : Apart doesNotCountThen turnsToEpc := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_forgetsOldUnavailability : Apart dropsRadioCapabilityOnAsk forgetsOldUnavailability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_releasesForMusimAsk : Apart dropsRadioCapabilityOnAsk releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_settlesPagingRestriction : Apart dropsRadioCapabilityOnAsk settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_forgetsOldUnavailability : Apart dropsUnaskedSessions forgetsOldUnavailability := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_releasesForMusimAsk : Apart dropsUnaskedSessions releasesForMusimAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_settlesPagingRestriction : Apart dropsUnaskedSessions settlesPagingRestriction := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsWithdrawnIdentities_or_keepsSessionsWithoutSupport : Apart dropsWithdrawnIdentities keepsSessionsWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDoesNotWait_or_givesUpForNow : Apart emergencyDoesNotWait givesUpForNow := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDoesNotWait_or_keepsForOtherAccess : Apart emergencyDoesNotWait keepsForOtherAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDoesNotWait_or_mayDisableForFailure : Apart emergencyDoesNotWait mayDisableForFailure := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDoesNotWait_or_triesAgainSoon : Apart emergencyDoesNotWait triesAgainSoon := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyDoesNotWait_or_turnsToEpc : Apart emergencyDoesNotWait turnsToEpc := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem t3540GoesOnThen_or_t3540StopsForCommon : Apart t3540GoesOnThen t3540StopsForCommon := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
