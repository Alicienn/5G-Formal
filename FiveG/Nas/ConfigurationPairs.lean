import FiveG.Nas.ServicePairs
import FiveG.Nas.Notification
import FiveG.Nas.ConfigurationAccepted
import FiveG.Nas.ConfigurationContent
import FiveG.Nas.ConfigurationCompletion

/-! Pairs of rules of the generic UE configuration update, of the paging and of the notification, among them and with the other rules of NAS, that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). Where the text contradicts itself: `Clash`. -/
namespace FiveG.Nas

/-- Two lists of cases never meet: whichever two are taken, what one asks to be so the other asks not to be so, or they have no deed in common. -/
theorem Step.casesApart {c : Act} {p : Part} {x : Step c p} {l m : List StepCase}
    (h : (l.all fun r => m.all fun s => r.1.any s.2.1.contains || r.2.1.any s.1.contains || r.2.2.all fun a => s.2.2.all fun b => !a.meets b) = true) (k : x.inCase l) (i : x.inCase m) : False := by
  obtain ⟨r, hr, r1, r2, r3⟩ := k
  obtain ⟨s, hs, s1, s2, s3⟩ := i
  have := List.all_eq_true.mp (List.all_eq_true.mp h r hr) s hs
  simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at this
  rcases this with (⟨a, m, n⟩ | ⟨a, m, n⟩) | h
  · exact absurd ((r1 a m).symm.trans (s2 a n)) (by simp)
  · exact absurd ((r2 a m).symm.trans (s1 a n)) (by simp)
  · exact Step.notBoth h r3 s3

/-- After a DEREGISTRATION REQUEST for one access, a CONFIGURATION UPDATE COMMAND received over the other one is to be ignored, says 5.5.2.2.6, whatever the access; both procedures are to go on, says 5.4.4.5 c). -/
def doesNotIgnoreUpdate_against_ignoresConfigurationUpdate : Clash doesNotIgnoreUpdate ignoresConfigurationUpdate where
  situation := { facts := [(isConfigurationUpdate, true), (underWay, true), (asksSwitchOff, false), (over .gpp, true), (requestFor .gpp, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }
  meet := by decide +kernel
  never := fun x _ _ => by simp_all
/-- The same for "switch off". -/
def doesNotIgnoreUpdate_against_ignoresCommonWhileSwitchingOff : Clash doesNotIgnoreUpdate ignoresCommonWhileSwitchingOff where
  situation := { facts := [(isConfigurationUpdate, true), (underWay, true), (asksSwitchOff, true), (over .gpp, true), (requestFor .gpp, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }
  meet := by decide +kernel
  never := fun x _ _ => by simp_all

def ignoresCommonWhileSwitchingOff_with_proceedsWithUpdate : Agree ignoresCommonWhileSwitchingOff proceedsWithUpdate := ⟨{ facts := [(asksSwitchOff, true), (isConfigurationUpdate, true), (underWay, true), (over .gpp, true), (requestFor .gpp, false), (isServiceLevelAa, false)], deed := continues ueDeregistration, done := true }, by decide +kernel⟩
def ignoresConfigurationUpdate_with_proceedsWithUpdate : Agree ignoresConfigurationUpdate proceedsWithUpdate := ⟨{ facts := [(asksSwitchOff, false), (isConfigurationUpdate, true), (underWay, true), (over .gpp, true), (requestFor .gpp, false), (isServiceLevelAa, false)], deed := continues ueDeregistration, done := true }, by decide +kernel⟩
def noVoiceNotification_with_shouldRespectRestriction : Agree noVoiceNotification shouldRespectRestriction := ⟨{ facts := [(pendingIs pendingVoice, true), (supportsVoiceIndication, true), (voiceIndicationOffered, true), (restrictionIs 1, true)], deed := (comesToSend notificationName).over .non, done := false }, by decide +kernel⟩
theorem pagesIdleUe_or_shouldRespectRestriction : Apart pagesIdleUe shouldRespectRestriction := ⟨fun _ h k => k.1 h.2.2.2.2.2.2.2.1⟩
theorem notifiesOverNon3gpp_or_shouldRespectRestriction : Apart notifiesOverNon3gpp shouldRespectRestriction := ⟨fun _ h k => k.1 h.2.2.2.2.2.1⟩
theorem mayPageForSms_or_pagesIdleUe : Apart mayPageForSms pagesIdleUe := ⟨fun x h k => by obtain ⟨a, m, e⟩ := k.2.2.2.2.2.2.1; simp only [notSms, List.map, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl <;> exact absurd (e.symm.trans (by first | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.1)) (by simp)⟩
theorem abortsAfterFailure_or_keepsBothValid : Apart abortsAfterFailure keepsBothValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.deeds⟩
theorem abortsOrSendsAgain_or_mayGiveUp : Apart abortsOrSendsAgain mayGiveUp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.deeds⟩
theorem abortsOrSendsAgain_or_networkAbortsAtFifth : Apart abortsOrSendsAgain networkAbortsAtFifth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (k.2).deeds⟩
theorem abortsOrSendsAgain_or_networkDoesNotAbortYet : Apart abortsOrSendsAgain networkDoesNotAbortYet := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (k.2.2).deeds⟩
theorem abortsOrSendsAgain_or_networkRepeats : Apart abortsOrSendsAgain networkRepeats := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (k.2.2).deeds⟩
theorem abortsOrSendsAgain_or_networkStopsRepeating : Apart abortsOrSendsAgain networkStopsRepeating := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (k.2).deeds⟩
theorem abortsOrSendsAgain_or_shouldTellUnreachable : Apart abortsOrSendsAgain shouldTellUnreachable := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem actsWithIdentityGiven_or_actsWithIdentityNoLonger : Apart actsWithIdentityGiven actsWithIdentityNoLonger := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem adaptsTimers_or_completesConfiguration : Apart adaptsTimers completesConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem adaptsTimers_or_completesOnlyIfAsked : Apart adaptsTimers completesOnlyIfAsked := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem adaptsTimers_or_considersOldStillValid : Apart adaptsTimers considersOldStillValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_considersReceivedValid : Apart adaptsTimers considersReceivedValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_deletesOutdated : Apart adaptsTimers deletesOutdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_followsStatus : Apart adaptsTimers followsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_ignoresCagInSnpn : Apart adaptsTimers ignoresCagInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem adaptsTimers_or_keepsWithoutIe : Apart adaptsTimers keepsWithoutIe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_leavesCellForCag : Apart adaptsTimers leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem adaptsTimers_or_mayRegisterForSms : Apart adaptsTimers mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem adaptsTimers_or_mayStoreDisasterPlmns : Apart adaptsTimers mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem adaptsTimers_or_registersOverExisting : Apart adaptsTimers registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_staysInCellForCag : Apart adaptsTimers staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem adaptsTimers_or_stopsUsingLpWusps : Apart adaptsTimers stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem adaptsTimers_or_storesForEachPlmn : Apart adaptsTimers storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_storesReceived : Apart adaptsTimers storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_tellsLowerLayers : Apart adaptsTimers tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_tellsUpperLayers : Apart adaptsTimers tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem adaptsTimers_or_usesAssistance : Apart adaptsTimers usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem answersByServiceIfNormal_or_answersPaging : Apart answersByServiceIfNormal answersPaging := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem answersByServiceIfNormal_or_doesNotAnswerPaging : Apart answersByServiceIfNormal doesNotAnswerPaging := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem answersByServiceIfNormal_or_musimMayNotAnswer : Apart answersByServiceIfNormal musimMayNotAnswer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem answersByServiceIfNormal_or_musimMayReject : Apart answersByServiceIfNormal musimMayReject := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([musimUe, declinesPaging, pagingRejectionSupported], [], [comesToSend anyServiceRequest])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, (fun _ m => nomatch m), k.2.2.2⟩)⟩
theorem answersByServiceIfNormal_or_resumesWhenPaged : Apart answersByServiceIfNormal resumesWhenPaged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem answersNotificationByService_or_answersOnlySo : Apart answersNotificationByService answersOnlySo := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem answersNotificationByService_or_respondsWhenUnable : Apart answersNotificationByService respondsWhenUnable := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem answersNotificationByService_or_resumesWhenNotified : Apart answersNotificationByService resumesWhenNotified := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem answersOnlySo_or_respondsWhenUnable : Apart answersOnlySo respondsWhenUnable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem answersOnlySo_or_resumesWhenNotified : Apart answersOnlySo resumesWhenNotified := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem answersPaging_or_doesNotAnswerPaging : Apart answersPaging doesNotAnswerPaging := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem answersPaging_or_musimMayNotAnswer : Apart answersPaging musimMayNotAnswer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([musimUe, declinesPaging], [], [answersReach])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, (fun _ m => nomatch m)⟩⟩, (fun _ m => nomatch m), k.2.2⟩)⟩
theorem answersPaging_or_musimMayReject : Apart answersPaging musimMayReject := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem answersPaging_or_resumesWhenPaged : Apart answersPaging resumesWhenPaged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem asksEdrxParameters_or_mayPageWithCagList : Apart asksEdrxParameters mayPageWithCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem asksEdrxParameters_or_noCagListInEmergency : Apart asksEdrxParameters noCagListInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem asksEdrxParameters_or_startsT3513 : Apart asksEdrxParameters startsT3513 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem asksForAcknowledgement_or_commandHasContent : Apart asksForAcknowledgement commandHasContent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem asksForAcknowledgement_or_fitsItsContent : Apart asksForAcknowledgement fitsItsContent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem asksForAcknowledgement_or_leavesOut : Apart asksForAcknowledgement leavesOut := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem asksForAcknowledgement_or_managesParameters : Apart asksForAcknowledgement managesParameters := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem asksForAcknowledgement_or_noAllowedIfUnknown : Apart asksForAcknowledgement noAllowedIfUnknown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem asksForAcknowledgement_or_onlyOver3gpp : Apart asksForAcknowledgement onlyOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem asksForAcknowledgement_or_requestsRegistrationWith : Apart asksForAcknowledgement requestsRegistrationWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem asksForAcknowledgement_or_startsT3555IfAcknowledged : Apart asksForAcknowledgement startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem asksForAcknowledgement_or_updatesWhenConnected : Apart asksForAcknowledgement updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem commandHasContent_or_fitsItsContent : Apart commandHasContent fitsItsContent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem commandHasContent_or_leavesOut : Apart commandHasContent leavesOut := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem commandHasContent_or_managesParameters : Apart commandHasContent managesParameters := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem commandHasContent_or_noAllowedIfUnknown : Apart commandHasContent noAllowedIfUnknown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem commandHasContent_or_onlyOver3gpp : Apart commandHasContent onlyOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem commandHasContent_or_requestsRegistrationWith : Apart commandHasContent requestsRegistrationWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem commandHasContent_or_startsT3555IfAcknowledged : Apart commandHasContent startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem commandHasContent_or_updatesWhenConnected : Apart commandHasContent updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem commonProcedureGoesOn_or_doesNotIgnoreUpdate : Apart commonProcedureGoesOn doesNotIgnoreUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
theorem commonProcedureGoesOn_or_ignoresUpdateForRelease : Apart commonProcedureGoesOn ignoresUpdateForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem commonProcedureGoesOn_or_proceedsWithUpdate : Apart commonProcedureGoesOn proceedsWithUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([underWay], [asksSwitchOff, isConfigurationUpdate, isServiceLevelAa], [continues commonProcedure, continues ueDeregistration])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, h.2.2.2.2⟩) k⟩
theorem completesConfiguration_or_completesOnlyIfAsked : Apart completesConfiguration completesOnlyIfAsked := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem completesConfiguration_or_considersOldStillValid : Apart completesConfiguration considersOldStillValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_considersReceivedValid : Apart completesConfiguration considersReceivedValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_deletesOutdated : Apart completesConfiguration deletesOutdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_followsStatus : Apart completesConfiguration followsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_ignoresCagInSnpn : Apart completesConfiguration ignoresCagInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem completesConfiguration_or_keepsWithoutIe : Apart completesConfiguration keepsWithoutIe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_leavesCellForCag : Apart completesConfiguration leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (k.2.2).deeds⟩
theorem completesConfiguration_or_mayRegisterForSms : Apart completesConfiguration mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem completesConfiguration_or_mayStoreDisasterPlmns : Apart completesConfiguration mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem completesConfiguration_or_registersOverExisting : Apart completesConfiguration registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_staysInCellForCag : Apart completesConfiguration staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (k.2.2).deeds⟩
theorem completesConfiguration_or_stopsUsingLpWusps : Apart completesConfiguration stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem completesConfiguration_or_storesForEachPlmn : Apart completesConfiguration storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_storesReceived : Apart completesConfiguration storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_tellsLowerLayers : Apart completesConfiguration tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_tellsUpperLayers : Apart completesConfiguration tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesConfiguration_or_usesAssistance : Apart completesConfiguration usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem completesOnlyIfAsked_or_considersOldStillValid : Apart completesOnlyIfAsked considersOldStillValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_considersReceivedValid : Apart completesOnlyIfAsked considersReceivedValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_deletesOutdated : Apart completesOnlyIfAsked deletesOutdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_followsStatus : Apart completesOnlyIfAsked followsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_ignoresCagInSnpn : Apart completesOnlyIfAsked ignoresCagInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem completesOnlyIfAsked_or_keepsWithoutIe : Apart completesOnlyIfAsked keepsWithoutIe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_leavesCellForCag : Apart completesOnlyIfAsked leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (k.2.2).deeds⟩
theorem completesOnlyIfAsked_or_mayRegisterForSms : Apart completesOnlyIfAsked mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem completesOnlyIfAsked_or_mayStoreDisasterPlmns : Apart completesOnlyIfAsked mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem completesOnlyIfAsked_or_registersOverExisting : Apart completesOnlyIfAsked registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_staysInCellForCag : Apart completesOnlyIfAsked staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (k.2.2).deeds⟩
theorem completesOnlyIfAsked_or_stopsUsingLpWusps : Apart completesOnlyIfAsked stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem completesOnlyIfAsked_or_storesForEachPlmn : Apart completesOnlyIfAsked storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_storesReceived : Apart completesOnlyIfAsked storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_tellsLowerLayers : Apart completesOnlyIfAsked tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_tellsUpperLayers : Apart completesOnlyIfAsked tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completesOnlyIfAsked_or_usesAssistance : Apart completesOnlyIfAsked usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem configurationCommandDirection_or_configurationCompleteContent : Apart configurationCommandDirection configurationCompleteContent := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_configurationCompleteDirection : Apart configurationCommandDirection configurationCompleteDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_networkAcceptContent : Apart configurationCommandDirection networkAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_networkAcceptDirection : Apart configurationCommandDirection networkAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_networkRequestDirection : Apart configurationCommandDirection networkRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_networkRequestMandatory : Apart configurationCommandDirection networkRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_networkRequestOptional : Apart configurationCommandDirection networkRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_notificationContent : Apart configurationCommandDirection notificationContent := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_notificationDirection : Apart configurationCommandDirection notificationDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_notificationResponseDirection : Apart configurationCommandDirection notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_notificationResponseMandatory : Apart configurationCommandDirection notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_notificationResponseOptional : Apart configurationCommandDirection notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceAcceptDirection : Apart configurationCommandDirection serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceAcceptMandatory : Apart configurationCommandDirection serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceAcceptOptional : Apart configurationCommandDirection serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceRejectDirection : Apart configurationCommandDirection serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceRejectMandatory : Apart configurationCommandDirection serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceRejectOptional : Apart configurationCommandDirection serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceRequestDirection : Apart configurationCommandDirection serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceRequestMandatory : Apart configurationCommandDirection serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_serviceRequestOptional : Apart configurationCommandDirection serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_ueAcceptContent : Apart configurationCommandDirection ueAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_ueAcceptDirection : Apart configurationCommandDirection ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_ueRequestDirection : Apart configurationCommandDirection ueRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_ueRequestMandatory : Apart configurationCommandDirection ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandDirection_or_ueRequestOptional : Apart configurationCommandDirection ueRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_configurationCompleteContent : Apart configurationCommandMandatory configurationCompleteContent := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_configurationCompleteDirection : Apart configurationCommandMandatory configurationCompleteDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_networkAcceptContent : Apart configurationCommandMandatory networkAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_networkAcceptDirection : Apart configurationCommandMandatory networkAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_networkRequestDirection : Apart configurationCommandMandatory networkRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_networkRequestMandatory : Apart configurationCommandMandatory networkRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_networkRequestOptional : Apart configurationCommandMandatory networkRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_notificationContent : Apart configurationCommandMandatory notificationContent := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_notificationDirection : Apart configurationCommandMandatory notificationDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_notificationResponseDirection : Apart configurationCommandMandatory notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_notificationResponseMandatory : Apart configurationCommandMandatory notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_notificationResponseOptional : Apart configurationCommandMandatory notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceAcceptDirection : Apart configurationCommandMandatory serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceAcceptMandatory : Apart configurationCommandMandatory serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceAcceptOptional : Apart configurationCommandMandatory serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceRejectDirection : Apart configurationCommandMandatory serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceRejectMandatory : Apart configurationCommandMandatory serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceRejectOptional : Apart configurationCommandMandatory serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceRequestDirection : Apart configurationCommandMandatory serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceRequestMandatory : Apart configurationCommandMandatory serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_serviceRequestOptional : Apart configurationCommandMandatory serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_ueAcceptContent : Apart configurationCommandMandatory ueAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_ueAcceptDirection : Apart configurationCommandMandatory ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_ueRequestDirection : Apart configurationCommandMandatory ueRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_ueRequestMandatory : Apart configurationCommandMandatory ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandMandatory_or_ueRequestOptional : Apart configurationCommandMandatory ueRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_configurationCompleteContent : Apart configurationCommandOptional configurationCompleteContent := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_configurationCompleteDirection : Apart configurationCommandOptional configurationCompleteDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_networkAcceptContent : Apart configurationCommandOptional networkAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_networkAcceptDirection : Apart configurationCommandOptional networkAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_networkRequestDirection : Apart configurationCommandOptional networkRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_networkRequestMandatory : Apart configurationCommandOptional networkRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_networkRequestOptional : Apart configurationCommandOptional networkRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_notificationContent : Apart configurationCommandOptional notificationContent := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_notificationDirection : Apart configurationCommandOptional notificationDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_notificationResponseDirection : Apart configurationCommandOptional notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_notificationResponseMandatory : Apart configurationCommandOptional notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_notificationResponseOptional : Apart configurationCommandOptional notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceAcceptDirection : Apart configurationCommandOptional serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceAcceptMandatory : Apart configurationCommandOptional serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceAcceptOptional : Apart configurationCommandOptional serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceRejectDirection : Apart configurationCommandOptional serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceRejectMandatory : Apart configurationCommandOptional serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceRejectOptional : Apart configurationCommandOptional serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceRequestDirection : Apart configurationCommandOptional serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceRequestMandatory : Apart configurationCommandOptional serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_serviceRequestOptional : Apart configurationCommandOptional serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_ueAcceptContent : Apart configurationCommandOptional ueAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_ueAcceptDirection : Apart configurationCommandOptional ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_ueRequestDirection : Apart configurationCommandOptional ueRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_ueRequestMandatory : Apart configurationCommandOptional ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCommandOptional_or_ueRequestOptional : Apart configurationCommandOptional ueRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_networkAcceptContent : Apart configurationCompleteContent networkAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_networkAcceptDirection : Apart configurationCompleteContent networkAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_networkRequestDirection : Apart configurationCompleteContent networkRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_networkRequestMandatory : Apart configurationCompleteContent networkRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_networkRequestOptional : Apart configurationCompleteContent networkRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_notificationContent : Apart configurationCompleteContent notificationContent := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_notificationDirection : Apart configurationCompleteContent notificationDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_notificationResponseDirection : Apart configurationCompleteContent notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_notificationResponseMandatory : Apart configurationCompleteContent notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_notificationResponseOptional : Apart configurationCompleteContent notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceAcceptDirection : Apart configurationCompleteContent serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceAcceptMandatory : Apart configurationCompleteContent serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceAcceptOptional : Apart configurationCompleteContent serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceRejectDirection : Apart configurationCompleteContent serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceRejectMandatory : Apart configurationCompleteContent serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceRejectOptional : Apart configurationCompleteContent serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceRequestDirection : Apart configurationCompleteContent serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceRequestMandatory : Apart configurationCompleteContent serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_serviceRequestOptional : Apart configurationCompleteContent serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_ueAcceptContent : Apart configurationCompleteContent ueAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_ueAcceptDirection : Apart configurationCompleteContent ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_ueRequestDirection : Apart configurationCompleteContent ueRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_ueRequestMandatory : Apart configurationCompleteContent ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteContent_or_ueRequestOptional : Apart configurationCompleteContent ueRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_networkAcceptContent : Apart configurationCompleteDirection networkAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_networkAcceptDirection : Apart configurationCompleteDirection networkAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_networkRequestDirection : Apart configurationCompleteDirection networkRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_networkRequestMandatory : Apart configurationCompleteDirection networkRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_networkRequestOptional : Apart configurationCompleteDirection networkRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_notificationContent : Apart configurationCompleteDirection notificationContent := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_notificationDirection : Apart configurationCompleteDirection notificationDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_notificationResponseDirection : Apart configurationCompleteDirection notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_notificationResponseMandatory : Apart configurationCompleteDirection notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_notificationResponseOptional : Apart configurationCompleteDirection notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceAcceptDirection : Apart configurationCompleteDirection serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceAcceptMandatory : Apart configurationCompleteDirection serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceAcceptOptional : Apart configurationCompleteDirection serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceRejectDirection : Apart configurationCompleteDirection serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceRejectMandatory : Apart configurationCompleteDirection serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceRejectOptional : Apart configurationCompleteDirection serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceRequestDirection : Apart configurationCompleteDirection serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceRequestMandatory : Apart configurationCompleteDirection serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_serviceRequestOptional : Apart configurationCompleteDirection serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_ueAcceptContent : Apart configurationCompleteDirection ueAcceptContent := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_ueAcceptDirection : Apart configurationCompleteDirection ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_ueRequestDirection : Apart configurationCompleteDirection ueRequestDirection := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_ueRequestMandatory : Apart configurationCompleteDirection ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem configurationCompleteDirection_or_ueRequestOptional : Apart configurationCompleteDirection ueRequestOptional := ⟨fun x h k => by grind⟩
theorem considersOldStillValid_or_considersReceivedValid : Apart considersOldStillValid considersReceivedValid := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_deletesOutdated : Apart considersOldStillValid deletesOutdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_followsStatus : Apart considersOldStillValid followsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_ignoresCagInSnpn : Apart considersOldStillValid ignoresCagInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem considersOldStillValid_or_keepsWithoutIe : Apart considersOldStillValid keepsWithoutIe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_leavesCellForCag : Apart considersOldStillValid leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem considersOldStillValid_or_mayRegisterForSms : Apart considersOldStillValid mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem considersOldStillValid_or_mayStoreDisasterPlmns : Apart considersOldStillValid mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem considersOldStillValid_or_registersOverExisting : Apart considersOldStillValid registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_staysInCellForCag : Apart considersOldStillValid staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem considersOldStillValid_or_stopsUsingLpWusps : Apart considersOldStillValid stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem considersOldStillValid_or_storesForEachPlmn : Apart considersOldStillValid storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_storesReceived : Apart considersOldStillValid storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_tellsLowerLayers : Apart considersOldStillValid tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_tellsUpperLayers : Apart considersOldStillValid tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersOldStillValid_or_usesAssistance : Apart considersOldStillValid usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_deletesOutdated : Apart considersReceivedValid deletesOutdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_followsStatus : Apart considersReceivedValid followsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_ignoresCagInSnpn : Apart considersReceivedValid ignoresCagInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem considersReceivedValid_or_keepsWithoutIe : Apart considersReceivedValid keepsWithoutIe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_leavesCellForCag : Apart considersReceivedValid leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem considersReceivedValid_or_mayRegisterForSms : Apart considersReceivedValid mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem considersReceivedValid_or_mayStoreDisasterPlmns : Apart considersReceivedValid mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem considersReceivedValid_or_registersOverExisting : Apart considersReceivedValid registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_staysInCellForCag : Apart considersReceivedValid staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem considersReceivedValid_or_stopsUsingLpWusps : Apart considersReceivedValid stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem considersReceivedValid_or_storesForEachPlmn : Apart considersReceivedValid storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_storesReceived : Apart considersReceivedValid storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_tellsLowerLayers : Apart considersReceivedValid tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_tellsUpperLayers : Apart considersReceivedValid tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem considersReceivedValid_or_usesAssistance : Apart considersReceivedValid usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem deletesOutdated_or_followsStatus : Apart deletesOutdated followsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem deletesOutdated_or_ignoresCagInSnpn : Apart deletesOutdated ignoresCagInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem deletesOutdated_or_keepsWithoutIe : Apart deletesOutdated keepsWithoutIe := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem deletesOutdated_or_leavesCellForCag : Apart deletesOutdated leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem deletesOutdated_or_mayRegisterForSms : Apart deletesOutdated mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem deletesOutdated_or_mayStoreDisasterPlmns : Apart deletesOutdated mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem deletesOutdated_or_registersOverExisting : Apart deletesOutdated registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem deletesOutdated_or_staysInCellForCag : Apart deletesOutdated staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem deletesOutdated_or_stopsUsingLpWusps : Apart deletesOutdated stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem deletesOutdated_or_storesForEachPlmn : Apart deletesOutdated storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem deletesOutdated_or_storesReceived : Apart deletesOutdated storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem deletesOutdated_or_tellsLowerLayers : Apart deletesOutdated tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem deletesOutdated_or_tellsUpperLayers : Apart deletesOutdated tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem deletesOutdated_or_usesAssistance : Apart deletesOutdated usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
def doesNotAnswerPaging_with_musimMayNotAnswer : Agree doesNotAnswerPaging musimMayNotAnswer := ⟨{ facts := [(byTmgi, true), (musimUe, true), (declinesPaging, true), (joinedTmgi, false)], deed := answersReach, done := false }, by decide +kernel⟩
theorem doesNotAnswerPaging_or_musimMayReject : Apart doesNotAnswerPaging musimMayReject := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem doesNotAnswerPaging_or_resumesWhenPaged : Apart doesNotAnswerPaging resumesWhenPaged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem doesNotIgnoreCommon_or_doesNotIgnoreUpdate : Apart doesNotIgnoreCommon doesNotIgnoreUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([underWay], [asksSwitchOff, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, h.2.2.2.2⟩) k⟩
theorem doesNotIgnoreCommon_or_ignoresUpdateForRelease : Apart doesNotIgnoreCommon ignoresUpdateForRelease := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([underWay], [asksSwitchOff, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, h.2.2.2.2⟩) (show x.inCase [([isConfigurationUpdate, servicePending, (requestTypeIs 1)], [underWay, asksControlPlane], [ignores theMessage, continues serviceProcedure])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, List.forall_mem_cons.mpr ⟨k.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩, k.2.2.2.2.2⟩)⟩
theorem doesNotIgnoreCommon_or_proceedsWithUpdate : Apart doesNotIgnoreCommon proceedsWithUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
theorem doesNotIgnoreUpdate_or_ignoresServiceLevelAa : Apart doesNotIgnoreUpdate ignoresServiceLevelAa := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([underWay, isServiceLevelAa], [asksSwitchOff], [ignores theMessage, continues ueDeregistration])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.2.1, (fun _ m => nomatch m)⟩⟩, List.forall_mem_cons.mpr ⟨k.2.1, (fun _ m => nomatch m)⟩, k.2.2.2⟩)⟩
theorem doesNotIgnoreUpdate_or_ignoresUpdateForRelease : Apart doesNotIgnoreUpdate ignoresUpdateForRelease := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([isConfigurationUpdate, servicePending, (requestTypeIs 1)], [underWay, asksControlPlane], [ignores theMessage, continues serviceProcedure])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, List.forall_mem_cons.mpr ⟨k.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩, k.2.2.2.2.2⟩)⟩
theorem doesNotIgnoreUpdate_or_proceedsWithUpdate : Apart doesNotIgnoreUpdate proceedsWithUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem doesNotReachInVain_or_indicatesNon3gppOnlyThen : Apart doesNotReachInVain indicatesNon3gppOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem doesNotReachInVain_or_indicatesWithPaging : Apart doesNotReachInVain indicatesWithPaging := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem doesNotReachInVain_or_mayPageForSms : Apart doesNotReachInVain mayPageForSms := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([(pendingIs pendingSms)], [(connected .gpp), (pendingIs pendingData), (pendingIs pendingVoice), (pendingIs pendingMm), (pendingIs pendingSm), (pendingIs pendingVoiceSm)], [pages])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩⟩⟩⟩, k.2.2.2.2.2.2.2⟩)⟩
theorem doesNotReachInVain_or_noVoiceNotification : Apart doesNotReachInVain noVoiceNotification := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem doesNotReachInVain_or_notifiesOver3gpp : Apart doesNotReachInVain notifiesOver3gpp := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([forNon3gppAccess, (connected .gpp)], [(connected .non), onlyControlPlaneSessions], [(comesToSend notificationName).over .gpp])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, (fun _ m => nomatch m)⟩⟩, List.forall_mem_cons.mpr ⟨k.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.1, (fun _ m => nomatch m)⟩⟩, k.2.2.2.2.2⟩)⟩
theorem doesNotReachInVain_or_notifiesOverNon3gpp : Apart doesNotReachInVain notifiesOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2.2.2.2⟩
theorem doesNotReachInVain_or_pagesAheadOfWindow : Apart doesNotReachInVain pagesAheadOfWindow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2.2.2.2.2.2.2⟩
theorem doesNotReachInVain_or_pagesIdleUe : Apart doesNotReachInVain pagesIdleUe := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([(registered .gpp)], [(connected .gpp), (connected .non), micoMode, onlyControlPlaneSessions, slicesNotFor3gpp], [pages])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩⟩⟩, k.2.2.2.2.2.2.2.2.2⟩)⟩
theorem doesNotReachInVain_or_shouldIndicateVoice : Apart doesNotReachInVain shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
def doesNotReachInVain_with_shouldRespectRestriction : Agree doesNotReachInVain shouldRespectRestriction := ⟨{ facts := [(forNon3gppAccess, true), (pendingIs pendingData, true), (onlyControlPlaneSessions, true), (restrictionIs 1, true)], deed := pages, done := false }, by decide +kernel⟩
theorem endsNotification_or_shouldTellSmf : Apart endsNotification shouldTellSmf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem fitsItsContent_or_leavesOut : Apart fitsItsContent leavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem fitsItsContent_or_managesParameters : Apart fitsItsContent managesParameters := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem fitsItsContent_or_noAllowedIfUnknown : Apart fitsItsContent noAllowedIfUnknown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem fitsItsContent_or_onlyOver3gpp : Apart fitsItsContent onlyOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
def fitsItsContent_with_requestsRegistrationWith : Agree fitsItsContent requestsRegistrationWith := ⟨{ facts := [(allowedUnknown, true), (commandSays sliceSubscriptionChanged, true), (carries 0xb0, true)], deed := commandSays registrationRequested, done := true }, by decide +kernel⟩
theorem fitsItsContent_or_startsT3555IfAcknowledged : Apart fitsItsContent startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem fitsItsContent_or_updatesWhenConnected : Apart fitsItsContent updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem followsStatus_or_ignoresCagInSnpn : Apart followsStatus ignoresCagInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem followsStatus_or_keepsWithoutIe : Apart followsStatus keepsWithoutIe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem followsStatus_or_leavesCellForCag : Apart followsStatus leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem followsStatus_or_mayRegisterForSms : Apart followsStatus mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem followsStatus_or_mayStoreDisasterPlmns : Apart followsStatus mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem followsStatus_or_registersOverExisting : Apart followsStatus registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem followsStatus_or_staysInCellForCag : Apart followsStatus staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem followsStatus_or_stopsUsingLpWusps : Apart followsStatus stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem followsStatus_or_storesForEachPlmn : Apart followsStatus storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem followsStatus_or_storesReceived : Apart followsStatus storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem followsStatus_or_tellsLowerLayers : Apart followsStatus tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem followsStatus_or_tellsUpperLayers : Apart followsStatus tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem followsStatus_or_usesAssistance : Apart followsStatus usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
def givesUpdate_with_mayGive : Agree givesUpdate mayGive := ⟨{ facts := [(forItem onDemandRemoved, true), (forItem allowedNssai, true), (supportsUsageControl, false), (registeringForOnboarding, false), (registeredForOnboarding, false)], deed := comesToGive [0x15], done := true }, by decide +kernel⟩
theorem givesUpdate_or_mayGiveGutiAfterSignalling : Apart givesUpdate mayGiveGutiAfterSignalling := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem givesUpdate_or_mayReachToUpdate : Apart givesUpdate mayReachToUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesUpdate_or_requestsRegistration : Apart givesUpdate requestsRegistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesUpdate_or_startsConfigurationUpdate : Apart givesUpdate startsConfigurationUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesUpdate_or_tellsStatus : Apart givesUpdate tellsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ignoresCagInSnpn_or_keepsWithoutIe : Apart ignoresCagInSnpn keepsWithoutIe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem ignoresCagInSnpn_or_leavesCellForCag : Apart ignoresCagInSnpn leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (k.2.2).deeds⟩
theorem ignoresCagInSnpn_or_mayRegisterForSms : Apart ignoresCagInSnpn mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem ignoresCagInSnpn_or_mayStoreDisasterPlmns : Apart ignoresCagInSnpn mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem ignoresCagInSnpn_or_registersOverExisting : Apart ignoresCagInSnpn registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem ignoresCagInSnpn_or_staysInCellForCag : Apart ignoresCagInSnpn staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (k.2.2).deeds⟩
theorem ignoresCagInSnpn_or_stopsUsingLpWusps : Apart ignoresCagInSnpn stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem ignoresCagInSnpn_or_storesForEachPlmn : Apart ignoresCagInSnpn storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem ignoresCagInSnpn_or_storesReceived : Apart ignoresCagInSnpn storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem ignoresCagInSnpn_or_tellsLowerLayers : Apart ignoresCagInSnpn tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem ignoresCagInSnpn_or_tellsUpperLayers : Apart ignoresCagInSnpn tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem ignoresCagInSnpn_or_usesAssistance : Apart ignoresCagInSnpn usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem ignoresCommonWhileSwitchingOff_or_ignoresUpdateForRelease : Apart ignoresCommonWhileSwitchingOff ignoresUpdateForRelease := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([underWay, asksSwitchOff], [], [ignores theMessage, continues ueDeregistration])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, List.forall_mem_cons.mpr ⟨h.2.1, (fun _ m => nomatch m)⟩⟩, (fun _ m => nomatch m), h.2.2⟩) (show x.inCase [([isConfigurationUpdate, servicePending, (requestTypeIs 1)], [underWay, asksControlPlane], [ignores theMessage, continues serviceProcedure])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, List.forall_mem_cons.mpr ⟨k.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩, k.2.2.2.2.2⟩)⟩
theorem ignoresConfigurationUpdate_or_ignoresUpdateForRelease : Apart ignoresConfigurationUpdate ignoresUpdateForRelease := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([underWay, isConfigurationUpdate], [asksSwitchOff], [ignores theMessage, continues ueDeregistration])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, List.forall_mem_cons.mpr ⟨h.2.2.1, (fun _ m => nomatch m)⟩⟩, List.forall_mem_cons.mpr ⟨h.2.1, (fun _ m => nomatch m)⟩, h.2.2.2⟩) (show x.inCase [([isConfigurationUpdate, servicePending, (requestTypeIs 1)], [underWay, asksControlPlane], [ignores theMessage, continues serviceProcedure])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, List.forall_mem_cons.mpr ⟨k.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩, k.2.2.2.2.2⟩)⟩
theorem ignoresServiceLevelAa_or_ignoresUpdateForRelease : Apart ignoresServiceLevelAa ignoresUpdateForRelease := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([underWay, isServiceLevelAa], [asksSwitchOff], [ignores theMessage, continues ueDeregistration])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, List.forall_mem_cons.mpr ⟨h.2.2.1, (fun _ m => nomatch m)⟩⟩, List.forall_mem_cons.mpr ⟨h.2.1, (fun _ m => nomatch m)⟩, h.2.2.2⟩) (show x.inCase [([isConfigurationUpdate, servicePending, (requestTypeIs 1)], [underWay, asksControlPlane], [ignores theMessage, continues serviceProcedure])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, List.forall_mem_cons.mpr ⟨k.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, List.forall_mem_cons.mpr ⟨k.2.2.2.1, List.forall_mem_cons.mpr ⟨k.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩, k.2.2.2.2.2⟩)⟩
theorem ignoresServiceLevelAa_or_proceedsWithUpdate : Apart ignoresServiceLevelAa proceedsWithUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([underWay, isServiceLevelAa], [asksSwitchOff], [ignores theMessage, continues ueDeregistration])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, List.forall_mem_cons.mpr ⟨h.2.2.1, (fun _ m => nomatch m)⟩⟩, List.forall_mem_cons.mpr ⟨h.2.1, (fun _ m => nomatch m)⟩, h.2.2.2⟩) k⟩
theorem ignoresUpdateForRelease_or_proceedsWithUpdate : Apart ignoresUpdateForRelease proceedsWithUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([isConfigurationUpdate, servicePending, (requestTypeIs 1)], [underWay, asksControlPlane], [ignores theMessage, continues serviceProcedure])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, List.forall_mem_cons.mpr ⟨h.2.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩, h.2.2.2.2.2⟩) k⟩
theorem indicatesNon3gppOnlyThen_or_indicatesWithPaging : Apart indicatesNon3gppOnlyThen indicatesWithPaging := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([], [forNon3gppAccess], [pagesWith forNon3gpp])] from ⟨_, List.mem_singleton_self _, (fun _ m => nomatch m), List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, h.2⟩) k⟩
theorem indicatesNon3gppOnlyThen_or_mayPageForSms : Apart indicatesNon3gppOnlyThen mayPageForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2⟩
theorem indicatesNon3gppOnlyThen_or_noVoiceNotification : Apart indicatesNon3gppOnlyThen noVoiceNotification := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem indicatesNon3gppOnlyThen_or_notifiesOver3gpp : Apart indicatesNon3gppOnlyThen notifiesOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem indicatesNon3gppOnlyThen_or_notifiesOverNon3gpp : Apart indicatesNon3gppOnlyThen notifiesOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2.2⟩
theorem indicatesNon3gppOnlyThen_or_pagesAheadOfWindow : Apart indicatesNon3gppOnlyThen pagesAheadOfWindow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2.2.2.2.2⟩
theorem indicatesNon3gppOnlyThen_or_pagesIdleUe : Apart indicatesNon3gppOnlyThen pagesIdleUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2.2.2⟩
theorem indicatesNon3gppOnlyThen_or_shouldIndicateVoice : Apart indicatesNon3gppOnlyThen shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem indicatesNon3gppOnlyThen_or_shouldRespectRestriction : Apart indicatesNon3gppOnlyThen shouldRespectRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (k.2).deeds⟩
theorem indicatesWithPaging_or_mayPageForSms : Apart indicatesWithPaging mayPageForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2.2.2⟩
theorem indicatesWithPaging_or_noVoiceNotification : Apart indicatesWithPaging noVoiceNotification := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem indicatesWithPaging_or_notifiesOver3gpp : Apart indicatesWithPaging notifiesOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem indicatesWithPaging_or_notifiesOverNon3gpp : Apart indicatesWithPaging notifiesOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2.2.2.2⟩
theorem indicatesWithPaging_or_pagesAheadOfWindow : Apart indicatesWithPaging pagesAheadOfWindow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2.2.2.2.2.2.2⟩
theorem indicatesWithPaging_or_pagesIdleUe : Apart indicatesWithPaging pagesIdleUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2.2.2.2.2⟩
theorem indicatesWithPaging_or_shouldIndicateVoice : Apart indicatesWithPaging shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem indicatesWithPaging_or_shouldRespectRestriction : Apart indicatesWithPaging shouldRespectRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2).deeds⟩
theorem keepsEmergencyConnection_or_networkUsesT3447 : Apart keepsEmergencyConnection networkUsesT3447 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem keepsEmergencyConnection_or_releasesAfterUpdate : Apart keepsEmergencyConnection releasesAfterUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyConnection_or_takesNewConfiguration : Apart keepsEmergencyConnection takesNewConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem keepsT3513_or_stopsT3513 : Apart keepsT3513 stopsT3513 := ⟨fun x h k => by grind⟩
theorem keepsWithoutIe_or_leavesCellForCag : Apart keepsWithoutIe leavesCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem keepsWithoutIe_or_mayRegisterForSms : Apart keepsWithoutIe mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem keepsWithoutIe_or_mayStoreDisasterPlmns : Apart keepsWithoutIe mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem keepsWithoutIe_or_registersOverExisting : Apart keepsWithoutIe registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem keepsWithoutIe_or_staysInCellForCag : Apart keepsWithoutIe staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem keepsWithoutIe_or_stopsUsingLpWusps : Apart keepsWithoutIe stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem keepsWithoutIe_or_storesForEachPlmn : Apart keepsWithoutIe storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem keepsWithoutIe_or_storesReceived : Apart keepsWithoutIe storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem keepsWithoutIe_or_tellsLowerLayers : Apart keepsWithoutIe tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem keepsWithoutIe_or_tellsUpperLayers : Apart keepsWithoutIe tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem keepsWithoutIe_or_usesAssistance : Apart keepsWithoutIe usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem leavesCellForCag_or_mayRegisterForSms : Apart leavesCellForCag mayRegisterForSms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.2⟩
theorem leavesCellForCag_or_mayStoreDisasterPlmns : Apart leavesCellForCag mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.2.2⟩
theorem leavesCellForCag_or_registersOverExisting : Apart leavesCellForCag registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem leavesCellForCag_or_staysInCellForCag : Apart leavesCellForCag staysInCellForCag := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h.2.2 k.2.2⟩
theorem leavesCellForCag_or_stopsUsingLpWusps : Apart leavesCellForCag stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.2.2.2.2⟩
theorem leavesCellForCag_or_storesForEachPlmn : Apart leavesCellForCag storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem leavesCellForCag_or_storesReceived : Apart leavesCellForCag storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem leavesCellForCag_or_tellsLowerLayers : Apart leavesCellForCag tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem leavesCellForCag_or_tellsUpperLayers : Apart leavesCellForCag tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem leavesCellForCag_or_usesAssistance : Apart leavesCellForCag usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem leavesEmergencySession_or_releasesForEmergencyOnly : Apart leavesEmergencySession releasesForEmergencyOnly := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem leavesOut_or_managesParameters : Apart leavesOut managesParameters := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
def leavesOut_with_noAllowedIfUnknown : Agree leavesOut noAllowedIfUnknown := ⟨{ facts := [(registeringForOnboarding, true), (allowedUnknown, true), (commandSays sliceSubscriptionChanged, true)], deed := includes 0x15, done := false }, by decide +kernel⟩
def leavesOut_with_onlyOver3gpp : Agree leavesOut onlyOver3gpp := ⟨{ facts := [(over .non, true), (supportsExtendedCagList, false)], deed := includes 0x71, done := false }, by decide +kernel⟩
theorem leavesOut_or_requestsRegistrationWith : Apart leavesOut requestsRegistrationWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem leavesOut_or_startsT3555IfAcknowledged : Apart leavesOut startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem leavesOut_or_updatesWhenConnected : Apart leavesOut updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem listsSlices_or_mayStartSliceTimer : Apart listsSlices mayStartSliceTimer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem listsSlices_or_mayTimeRejection : Apart listsSlices mayTimeRejection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem listsSlices_or_shouldNotAllow : Apart listsSlices shouldNotAllow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem listsSlices_or_shouldRejectInArea : Apart listsSlices shouldRejectInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem managesParameters_or_noAllowedIfUnknown : Apart managesParameters noAllowedIfUnknown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem managesParameters_or_onlyOver3gpp : Apart managesParameters onlyOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem managesParameters_or_requestsRegistrationWith : Apart managesParameters requestsRegistrationWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem managesParameters_or_startsT3555IfAcknowledged : Apart managesParameters startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem managesParameters_or_updatesWhenConnected : Apart managesParameters updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
def mayFreeForCag_with_mayFreeOamSession : Agree mayFreeForCag mayFreeOamSession := ⟨{ facts := [(forItem cagInformation, true), (hasEmergency, true), (cagCell, true), (sessionOn .gpp, true), (forItem mbsrNoLonger, true), (operatesAsMbsr, true), (allowedAsUe, true), (oamSession, true), (cellCagAuthorized, false), (emergencySession, false), (maSession, false)], deed := asksSmfRelease, done := true }, by decide +kernel⟩
theorem mayFreeForCag_or_neverFreesEmergency : Apart mayFreeForCag neverFreesEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h (show x.inCase [([(forItem cagInformation), emergencySession], [], [asksSmfRelease])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, (fun _ m => nomatch m)⟩⟩, (fun _ m => nomatch m), k.2.2⟩)⟩
theorem mayFreeOamSession_or_neverFreesEmergency : Apart mayFreeOamSession neverFreesEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([(forItem mbsrNoLonger), operatesAsMbsr, allowedAsUe, oamSession], [emergencySession], [asksSmfRelease])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩⟩, List.forall_mem_cons.mpr ⟨h.2.2.2.2.1, (fun _ m => nomatch m)⟩, h.2.2.2.2.2⟩) (show x.inCase [([(forItem cagInformation), emergencySession], [], [asksSmfRelease])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, List.forall_mem_cons.mpr ⟨k.2.1, (fun _ m => nomatch m)⟩⟩, (fun _ m => nomatch m), k.2.2⟩)⟩
theorem mayGive_or_mayReachToUpdate : Apart mayGive mayReachToUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
def mayGive_with_requestsRegistration : Agree mayGive requestsRegistration := ⟨{ facts := [(forItem smsfChange, true), (forItem enhancedCoverage, true)], deed := comesToSay registrationWithoutRelease, done := true }, by decide +kernel⟩
theorem mayGive_or_startsConfigurationUpdate : Apart mayGive startsConfigurationUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem mayGive_or_tellsStatus : Apart mayGive tellsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayGiveGutiAfterSignalling_or_mayReachToUpdate : Apart mayGiveGutiAfterSignalling mayReachToUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.deeds⟩
theorem mayGiveGutiAfterSignalling_or_requestsRegistration : Apart mayGiveGutiAfterSignalling requestsRegistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.deeds⟩
theorem mayGiveGutiAfterSignalling_or_startsConfigurationUpdate : Apart mayGiveGutiAfterSignalling startsConfigurationUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem mayGiveGutiAfterSignalling_or_tellsStatus : Apart mayGiveGutiAfterSignalling tellsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.deeds⟩
theorem mayGiveUp_or_networkAbortsAtFifth : Apart mayGiveUp networkAbortsAtFifth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2).deeds⟩
theorem mayGiveUp_or_networkDoesNotAbortYet : Apart mayGiveUp networkDoesNotAbortYet := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem mayGiveUp_or_networkRepeats : Apart mayGiveUp networkRepeats := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem mayGiveUp_or_networkStopsRepeating : Apart mayGiveUp networkStopsRepeating := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2).deeds⟩
def mayGiveUp_with_shouldTellUnreachable : Agree mayGiveUp shouldTellUnreachable := ⟨{ facts := [(guards t3565, true), (fifthExpiry, true), (unanswered .non, true), (unanswered .gpp, true)], deed := performs unreachableNotice, done := true }, by decide +kernel⟩
theorem mayPageAsBefore_or_mayPageAsNow : Apart mayPageAsBefore mayPageAsNow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem mayPageForSms_or_noVoiceNotification : Apart mayPageForSms noVoiceNotification := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2⟩
theorem mayPageForSms_or_notifiesOver3gpp : Apart mayPageForSms notifiesOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem mayPageForSms_or_notifiesOverNon3gpp : Apart mayPageForSms notifiesOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2.2.2.2⟩
theorem mayPageForSms_or_pagesAheadOfWindow : Apart mayPageForSms pagesAheadOfWindow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2.2.2.2.2.2.2⟩
theorem mayPageForSms_or_shouldIndicateVoice : Apart mayPageForSms shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem mayPageForSms_or_shouldRespectRestriction : Apart mayPageForSms shouldRespectRestriction := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([(pendingIs pendingSms)], [(connected .gpp), (pendingIs pendingData), (pendingIs pendingVoice), (pendingIs pendingMm), (pendingIs pendingSm), (pendingIs pendingVoiceSm)], [pages])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩⟩⟩⟩, h.2.2.2.2.2.2.2⟩) k.2⟩
theorem mayPageWithCagList_or_noCagListInEmergency : Apart mayPageWithCagList noCagListInEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([], [hasEmergency], [pagesWith allowedCag])] from ⟨_, List.mem_singleton_self _, (fun _ m => nomatch m), List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, h.2⟩) (show x.inCase [([hasEmergency], [], [pagesWith allowedCag])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨k.1, (fun _ m => nomatch m)⟩, (fun _ m => nomatch m), k.2⟩)⟩
theorem mayPageWithCagList_or_startsT3513 : Apart mayPageWithCagList startsT3513 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem mayReachToUpdate_or_requestsRegistration : Apart mayReachToUpdate requestsRegistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReachToUpdate_or_startsConfigurationUpdate : Apart mayReachToUpdate startsConfigurationUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem mayReachToUpdate_or_tellsStatus : Apart mayReachToUpdate tellsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayRegisterForSms_or_mayStoreDisasterPlmns : Apart mayRegisterForSms mayStoreDisasterPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
def mayRegisterForSms_with_registersOverExisting : Agree mayRegisterForSms registersOverExisting := ⟨{ facts := [(commandSays smsAvailable, true), (commandSays registrationRequested, true), (carries 0xb0, true), (carries 0x15, false), (carries 0x31, false), (carries 0x70, false), (commandSays sliceSubscriptionChanged, false)], deed := updating (comesToSend registrationRequestName), done := true }, by decide +kernel⟩
theorem mayRegisterForSms_or_staysInCellForCag : Apart mayRegisterForSms staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (k.2.2).deeds⟩
theorem mayRegisterForSms_or_stopsUsingLpWusps : Apart mayRegisterForSms stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem mayRegisterForSms_or_storesForEachPlmn : Apart mayRegisterForSms storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem mayRegisterForSms_or_storesReceived : Apart mayRegisterForSms storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem mayRegisterForSms_or_tellsLowerLayers : Apart mayRegisterForSms tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem mayRegisterForSms_or_tellsUpperLayers : Apart mayRegisterForSms tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem mayRegisterForSms_or_usesAssistance : Apart mayRegisterForSms usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem mayStartSliceTimer_or_mayTimeRejection : Apart mayStartSliceTimer mayTimeRejection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayStartSliceTimer_or_shouldNotAllow : Apart mayStartSliceTimer shouldNotAllow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayStartSliceTimer_or_shouldRejectInArea : Apart mayStartSliceTimer shouldRejectInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayStoreDisasterPlmns_or_registersOverExisting : Apart mayStoreDisasterPlmns registersOverExisting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem mayStoreDisasterPlmns_or_staysInCellForCag : Apart mayStoreDisasterPlmns staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (k.2.2).deeds⟩
theorem mayStoreDisasterPlmns_or_stopsUsingLpWusps : Apart mayStoreDisasterPlmns stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayStoreDisasterPlmns_or_storesForEachPlmn : Apart mayStoreDisasterPlmns storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem mayStoreDisasterPlmns_or_storesReceived : Apart mayStoreDisasterPlmns storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem mayStoreDisasterPlmns_or_tellsLowerLayers : Apart mayStoreDisasterPlmns tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem mayStoreDisasterPlmns_or_tellsUpperLayers : Apart mayStoreDisasterPlmns tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem mayStoreDisasterPlmns_or_usesAssistance : Apart mayStoreDisasterPlmns usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem mayTimeRejection_or_shouldNotAllow : Apart mayTimeRejection shouldNotAllow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayTimeRejection_or_shouldRejectInArea : Apart mayTimeRejection shouldRejectInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem musimMayNotAnswer_or_musimMayReject : Apart musimMayNotAnswer musimMayReject := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem musimMayNotAnswer_or_resumesWhenPaged : Apart musimMayNotAnswer resumesWhenPaged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem musimMayReject_or_resumesWhenPaged : Apart musimMayReject resumesWhenPaged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem networkAbortsAtFifth_or_networkDoesNotAbortYet : Apart networkAbortsAtFifth networkDoesNotAbortYet := ⟨fun x h k => by grind⟩
theorem networkAbortsAtFifth_or_networkRepeats : Apart networkAbortsAtFifth networkRepeats := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2).deeds (k.2.2).deeds⟩
theorem networkAbortsAtFifth_or_networkStopsRepeating : Apart networkAbortsAtFifth networkStopsRepeating := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2).deeds (k.2).deeds⟩
theorem networkAbortsAtFifth_or_shouldTellUnreachable : Apart networkAbortsAtFifth shouldTellUnreachable := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2).deeds k.2.2.2⟩
theorem networkAcceptContent_or_notificationContent : Apart networkAcceptContent notificationContent := ⟨fun x h k => by grind⟩
theorem networkAcceptContent_or_notificationDirection : Apart networkAcceptContent notificationDirection := ⟨fun x h k => by grind⟩
theorem networkAcceptContent_or_notificationResponseDirection : Apart networkAcceptContent notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem networkAcceptContent_or_notificationResponseMandatory : Apart networkAcceptContent notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem networkAcceptContent_or_notificationResponseOptional : Apart networkAcceptContent notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem networkAcceptDirection_or_notificationContent : Apart networkAcceptDirection notificationContent := ⟨fun x h k => by grind⟩
theorem networkAcceptDirection_or_notificationDirection : Apart networkAcceptDirection notificationDirection := ⟨fun x h k => by grind⟩
theorem networkAcceptDirection_or_notificationResponseDirection : Apart networkAcceptDirection notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem networkAcceptDirection_or_notificationResponseMandatory : Apart networkAcceptDirection notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem networkAcceptDirection_or_notificationResponseOptional : Apart networkAcceptDirection notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem networkDoesNotAbortYet_or_networkRepeats : Apart networkDoesNotAbortYet networkRepeats := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds (k.2.2).deeds⟩
theorem networkDoesNotAbortYet_or_networkStopsRepeating : Apart networkDoesNotAbortYet networkStopsRepeating := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds (k.2).deeds⟩
theorem networkDoesNotAbortYet_or_shouldTellUnreachable : Apart networkDoesNotAbortYet shouldTellUnreachable := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.2.2.2⟩
theorem networkRepeats_or_networkStopsRepeating : Apart networkRepeats networkStopsRepeating := ⟨fun x h k => by grind⟩
theorem networkRepeats_or_shouldTellUnreachable : Apart networkRepeats shouldTellUnreachable := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.2.2.2⟩
theorem networkRequestDirection_or_notificationContent : Apart networkRequestDirection notificationContent := ⟨fun x h k => by grind⟩
theorem networkRequestDirection_or_notificationDirection : Apart networkRequestDirection notificationDirection := ⟨fun x h k => by grind⟩
theorem networkRequestDirection_or_notificationResponseDirection : Apart networkRequestDirection notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem networkRequestDirection_or_notificationResponseMandatory : Apart networkRequestDirection notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem networkRequestDirection_or_notificationResponseOptional : Apart networkRequestDirection notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem networkRequestMandatory_or_notificationContent : Apart networkRequestMandatory notificationContent := ⟨fun x h k => by grind⟩
theorem networkRequestMandatory_or_notificationDirection : Apart networkRequestMandatory notificationDirection := ⟨fun x h k => by grind⟩
theorem networkRequestMandatory_or_notificationResponseDirection : Apart networkRequestMandatory notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem networkRequestMandatory_or_notificationResponseMandatory : Apart networkRequestMandatory notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem networkRequestMandatory_or_notificationResponseOptional : Apart networkRequestMandatory notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem networkRequestOptional_or_notificationContent : Apart networkRequestOptional notificationContent := ⟨fun x h k => by grind⟩
theorem networkRequestOptional_or_notificationDirection : Apart networkRequestOptional notificationDirection := ⟨fun x h k => by grind⟩
theorem networkRequestOptional_or_notificationResponseDirection : Apart networkRequestOptional notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem networkRequestOptional_or_notificationResponseMandatory : Apart networkRequestOptional notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem networkRequestOptional_or_notificationResponseOptional : Apart networkRequestOptional notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem networkStopsRepeating_or_shouldTellUnreachable : Apart networkStopsRepeating shouldTellUnreachable := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2).deeds k.2.2.2⟩
theorem networkUsesT3447_or_releasesAfterUpdate : Apart networkUsesT3447 releasesAfterUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkUsesT3447_or_takesNewConfiguration : Apart networkUsesT3447 takesNewConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem noAllowedIfUnknown_or_onlyOver3gpp : Apart noAllowedIfUnknown onlyOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noAllowedIfUnknown_or_requestsRegistrationWith : Apart noAllowedIfUnknown requestsRegistrationWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem noAllowedIfUnknown_or_startsT3555IfAcknowledged : Apart noAllowedIfUnknown startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noAllowedIfUnknown_or_updatesWhenConnected : Apart noAllowedIfUnknown updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noCagListInEmergency_or_startsT3513 : Apart noCagListInEmergency startsT3513 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem noCagRemovesEntry_or_noCagReplaces : Apart noCagRemovesEntry noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagRemovesEntry_or_noCagReplacesEntry : Apart noCagRemovesEntry noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noCagReplaces_or_noCagReplacesEntry : Apart noCagReplaces noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noVoiceNotification_or_notifiesOver3gpp : Apart noVoiceNotification notifiesOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem noVoiceNotification_or_notifiesOverNon3gpp : Apart noVoiceNotification notifiesOverNon3gpp := ⟨fun x h k => by grind⟩
theorem noVoiceNotification_or_pagesAheadOfWindow : Apart noVoiceNotification pagesAheadOfWindow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2.2.2.2.2.2.2⟩
theorem noVoiceNotification_or_pagesIdleUe : Apart noVoiceNotification pagesIdleUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2.2.2.2.2⟩
theorem noVoiceNotification_or_shouldIndicateVoice : Apart noVoiceNotification shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem notificationContent_or_notificationResponseDirection : Apart notificationContent notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem notificationContent_or_notificationResponseMandatory : Apart notificationContent notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem notificationContent_or_notificationResponseOptional : Apart notificationContent notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceAcceptDirection : Apart notificationContent serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceAcceptMandatory : Apart notificationContent serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceAcceptOptional : Apart notificationContent serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceRejectDirection : Apart notificationContent serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceRejectMandatory : Apart notificationContent serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceRejectOptional : Apart notificationContent serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceRequestDirection : Apart notificationContent serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceRequestMandatory : Apart notificationContent serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationContent_or_serviceRequestOptional : Apart notificationContent serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationContent_or_ueAcceptContent : Apart notificationContent ueAcceptContent := ⟨fun x h k => by grind⟩
theorem notificationContent_or_ueAcceptDirection : Apart notificationContent ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationContent_or_ueRequestDirection : Apart notificationContent ueRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationContent_or_ueRequestMandatory : Apart notificationContent ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationContent_or_ueRequestOptional : Apart notificationContent ueRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_notificationResponseDirection : Apart notificationDirection notificationResponseDirection := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_notificationResponseMandatory : Apart notificationDirection notificationResponseMandatory := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_notificationResponseOptional : Apart notificationDirection notificationResponseOptional := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceAcceptDirection : Apart notificationDirection serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceAcceptMandatory : Apart notificationDirection serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceAcceptOptional : Apart notificationDirection serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceRejectDirection : Apart notificationDirection serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceRejectMandatory : Apart notificationDirection serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceRejectOptional : Apart notificationDirection serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceRequestDirection : Apart notificationDirection serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceRequestMandatory : Apart notificationDirection serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_serviceRequestOptional : Apart notificationDirection serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_ueAcceptContent : Apart notificationDirection ueAcceptContent := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_ueAcceptDirection : Apart notificationDirection ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_ueRequestDirection : Apart notificationDirection ueRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_ueRequestMandatory : Apart notificationDirection ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationDirection_or_ueRequestOptional : Apart notificationDirection ueRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceAcceptDirection : Apart notificationResponseDirection serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceAcceptMandatory : Apart notificationResponseDirection serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceAcceptOptional : Apart notificationResponseDirection serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceRejectDirection : Apart notificationResponseDirection serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceRejectMandatory : Apart notificationResponseDirection serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceRejectOptional : Apart notificationResponseDirection serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceRequestDirection : Apart notificationResponseDirection serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceRequestMandatory : Apart notificationResponseDirection serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_serviceRequestOptional : Apart notificationResponseDirection serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_ueAcceptContent : Apart notificationResponseDirection ueAcceptContent := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_ueAcceptDirection : Apart notificationResponseDirection ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_ueRequestDirection : Apart notificationResponseDirection ueRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_ueRequestMandatory : Apart notificationResponseDirection ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseDirection_or_ueRequestOptional : Apart notificationResponseDirection ueRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceAcceptDirection : Apart notificationResponseMandatory serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceAcceptMandatory : Apart notificationResponseMandatory serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceAcceptOptional : Apart notificationResponseMandatory serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceRejectDirection : Apart notificationResponseMandatory serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceRejectMandatory : Apart notificationResponseMandatory serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceRejectOptional : Apart notificationResponseMandatory serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceRequestDirection : Apart notificationResponseMandatory serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceRequestMandatory : Apart notificationResponseMandatory serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_serviceRequestOptional : Apart notificationResponseMandatory serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_ueAcceptContent : Apart notificationResponseMandatory ueAcceptContent := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_ueAcceptDirection : Apart notificationResponseMandatory ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_ueRequestDirection : Apart notificationResponseMandatory ueRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_ueRequestMandatory : Apart notificationResponseMandatory ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseMandatory_or_ueRequestOptional : Apart notificationResponseMandatory ueRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceAcceptDirection : Apart notificationResponseOptional serviceAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceAcceptMandatory : Apart notificationResponseOptional serviceAcceptMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceAcceptOptional : Apart notificationResponseOptional serviceAcceptOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceRejectDirection : Apart notificationResponseOptional serviceRejectDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceRejectMandatory : Apart notificationResponseOptional serviceRejectMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceRejectOptional : Apart notificationResponseOptional serviceRejectOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceRequestDirection : Apart notificationResponseOptional serviceRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceRequestMandatory : Apart notificationResponseOptional serviceRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_serviceRequestOptional : Apart notificationResponseOptional serviceRequestOptional := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_ueAcceptContent : Apart notificationResponseOptional ueAcceptContent := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_ueAcceptDirection : Apart notificationResponseOptional ueAcceptDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_ueRequestDirection : Apart notificationResponseOptional ueRequestDirection := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_ueRequestMandatory : Apart notificationResponseOptional ueRequestMandatory := ⟨fun x h k => by grind⟩
theorem notificationResponseOptional_or_ueRequestOptional : Apart notificationResponseOptional ueRequestOptional := ⟨fun x h k => by grind⟩
theorem notifiesAboutOther_or_startsT3565 : Apart notifiesAboutOther startsT3565 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem notifiesOver3gpp_or_notifiesOverNon3gpp : Apart notifiesOver3gpp notifiesOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2.2⟩
theorem notifiesOver3gpp_or_pagesAheadOfWindow : Apart notifiesOver3gpp pagesAheadOfWindow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2.2.2.2.2⟩
theorem notifiesOver3gpp_or_pagesIdleUe : Apart notifiesOver3gpp pagesIdleUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2.2.2⟩
theorem notifiesOver3gpp_or_shouldIndicateVoice : Apart notifiesOver3gpp shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem notifiesOver3gpp_or_shouldRespectRestriction : Apart notifiesOver3gpp shouldRespectRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (k.2).deeds⟩
theorem notifiesOverNon3gpp_or_pagesAheadOfWindow : Apart notifiesOverNon3gpp pagesAheadOfWindow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2.2.2.2.2.2.2.2⟩
theorem notifiesOverNon3gpp_or_pagesIdleUe : Apart notifiesOverNon3gpp pagesIdleUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2.2.2.2.2.2⟩
theorem notifiesOverNon3gpp_or_shouldIndicateVoice : Apart notifiesOverNon3gpp shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem onlyOver3gpp_or_requestsRegistrationWith : Apart onlyOver3gpp requestsRegistrationWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem onlyOver3gpp_or_startsT3555IfAcknowledged : Apart onlyOver3gpp startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem onlyOver3gpp_or_updatesWhenConnected : Apart onlyOver3gpp updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem pagesAheadOfWindow_or_pagesIdleUe : Apart pagesAheadOfWindow pagesIdleUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2.2.2.2 k.2.2.2.2.2.2.2.2.2⟩
theorem pagesAheadOfWindow_or_shouldIndicateVoice : Apart pagesAheadOfWindow shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem pagesAheadOfWindow_or_shouldRespectRestriction : Apart pagesAheadOfWindow shouldRespectRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2.2.2.2 (k.2).deeds⟩
theorem pagesIdleUe_or_shouldIndicateVoice : Apart pagesIdleUe shouldIndicateVoice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem pagesOver3gppOnly_or_providesTimer : Apart pagesOver3gppOnly providesTimer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem registersOverExisting_or_staysInCellForCag : Apart registersOverExisting staysInCellForCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds (k.2.2).deeds⟩
theorem registersOverExisting_or_stopsUsingLpWusps : Apart registersOverExisting stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem registersOverExisting_or_storesForEachPlmn : Apart registersOverExisting storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem registersOverExisting_or_storesReceived : Apart registersOverExisting storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem registersOverExisting_or_tellsLowerLayers : Apart registersOverExisting tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem registersOverExisting_or_tellsUpperLayers : Apart registersOverExisting tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem registersOverExisting_or_usesAssistance : Apart registersOverExisting usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem releasesAfterConfiguration_or_stopsT3555 : Apart releasesAfterConfiguration stopsT3555 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem releasesAfterUpdate_or_takesNewConfiguration : Apart releasesAfterUpdate takesNewConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem requestFreesUserPlane_or_requestKeepsSessions : Apart requestFreesUserPlane requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem requestFreesUserPlane_or_requestReleasesSessions : Apart requestFreesUserPlane requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem requestFreesUserPlane_or_smfRemovesFromMulticast : Apart requestFreesUserPlane smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem requestKeepsSessions_or_requestReleasesSessions : Apart requestKeepsSessions requestReleasesSessions := ⟨fun x h k => by grind⟩
theorem requestKeepsSessions_or_smfRemovesFromMulticast : Apart requestKeepsSessions smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem requestReleasesSessions_or_smfRemovesFromMulticast : Apart requestReleasesSessions smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem requestsRegistration_or_startsConfigurationUpdate : Apart requestsRegistration startsConfigurationUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem requestsRegistration_or_tellsStatus : Apart requestsRegistration tellsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem requestsRegistrationWith_or_startsT3555IfAcknowledged : Apart requestsRegistrationWith startsT3555IfAcknowledged := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem requestsRegistrationWith_or_updatesWhenConnected : Apart requestsRegistrationWith updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem respondsWhenUnable_or_resumesWhenNotified : Apart respondsWhenUnable resumesWhenNotified := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem shouldIndicateVoice_or_shouldRespectRestriction : Apart shouldIndicateVoice shouldRespectRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (k.2).deeds⟩
theorem shouldNotAllow_or_shouldRejectInArea : Apart shouldNotAllow shouldRejectInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem startsConfigurationUpdate_or_tellsStatus : Apart startsConfigurationUpdate tellsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem startsT3555IfAcknowledged_or_updatesWhenConnected : Apart startsT3555IfAcknowledged updatesWhenConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem staysInCellForCag_or_stopsUsingLpWusps : Apart staysInCellForCag stopsUsingLpWusps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.2.2.2.2⟩
theorem staysInCellForCag_or_storesForEachPlmn : Apart staysInCellForCag storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem staysInCellForCag_or_storesReceived : Apart staysInCellForCag storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem staysInCellForCag_or_tellsLowerLayers : Apart staysInCellForCag tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem staysInCellForCag_or_tellsUpperLayers : Apart staysInCellForCag tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem staysInCellForCag_or_usesAssistance : Apart staysInCellForCag usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (h.2.2).deeds k.deeds⟩
theorem stopsUsingLpWusps_or_storesForEachPlmn : Apart stopsUsingLpWusps storesForEachPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
theorem stopsUsingLpWusps_or_storesReceived : Apart stopsUsingLpWusps storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
theorem stopsUsingLpWusps_or_tellsLowerLayers : Apart stopsUsingLpWusps tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
theorem stopsUsingLpWusps_or_tellsUpperLayers : Apart stopsUsingLpWusps tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
theorem stopsUsingLpWusps_or_usesAssistance : Apart stopsUsingLpWusps usesAssistance := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([(carries 0x64), (commandSays (withoutContents lpWuspsInformation)), supportsLpWusps], [(commandSays (withContents lpWuspsInformation))], [uses lpWuspsInformation])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, List.forall_mem_cons.mpr ⟨h.2.2.2.1, (fun _ m => nomatch m)⟩, h.2.2.2.2⟩) k⟩
theorem storesForEachPlmn_or_storesReceived : Apart storesForEachPlmn storesReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem storesForEachPlmn_or_tellsLowerLayers : Apart storesForEachPlmn tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem storesForEachPlmn_or_tellsUpperLayers : Apart storesForEachPlmn tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem storesForEachPlmn_or_usesAssistance : Apart storesForEachPlmn usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem storesReceived_or_tellsLowerLayers : Apart storesReceived tellsLowerLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem storesReceived_or_tellsUpperLayers : Apart storesReceived tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem storesReceived_or_usesAssistance : Apart storesReceived usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem tellsLowerLayers_or_tellsUpperLayers : Apart tellsLowerLayers tellsUpperLayers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem tellsLowerLayers_or_usesAssistance : Apart tellsLowerLayers usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem tellsUpperLayers_or_usesAssistance : Apart tellsUpperLayers usesAssistance := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem updateGoesOnBeside_or_updateIsNotAborted : Apart updateGoesOnBeside updateIsNotAborted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem updateGoesOnBeside_or_updateIsOvertaken : Apart updateGoesOnBeside updateIsOvertaken := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([(cameBy 0x4c)], [(requestTypeIs 1)], [continues configurationUpdate, continues serviceProcedure])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨h.2.1, (fun _ m => nomatch m)⟩, h.2.2⟩) k⟩
theorem updateIsNotAborted_or_updateIsOvertaken : Apart updateIsNotAborted updateIsOvertaken := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) (show x.inCase [([(cameBy 0x4c)], [(requestTypeIs 1), (cameBy 0x45), (cameBy 0x41)], [aborts configurationUpdate])] from ⟨_, List.mem_singleton_self _, List.forall_mem_cons.mpr ⟨h.1, (fun _ m => nomatch m)⟩, List.forall_mem_cons.mpr ⟨h.2.1, List.forall_mem_cons.mpr ⟨h.2.2.1, List.forall_mem_cons.mpr ⟨h.2.2.2.1, (fun _ m => nomatch m)⟩⟩⟩, h.2.2.2.2⟩) k⟩

end FiveG.Nas
