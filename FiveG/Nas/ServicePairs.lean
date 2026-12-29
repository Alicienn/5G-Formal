import FiveG.Nas.Pairs
import FiveG.Nas.ServiceSubjects

/-! Pairs of rules of the service request procedure, and of this one with the de-registration, that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Nas

/-- The only deed that both lists have. -/
theorem Step.sole {c : Act} {p : Part} {x : Step c p} {l m : List Act} {d : Act} (h : (l.all fun a => a.access == none && (!m.contains a || a == d)) = true ∧ (m.all fun a => a.access == none) = true) (k : x.concerns l) (i : x.concerns m) : { x.deed with access := none } = d := by
  have bare : ∀ n : List Act, (n.all fun a => a.access == none) = true → x.concerns n → { x.deed with access := none } ∈ n := by
    intro n a b
    rcases b with b | ⟨_, _, _, _, b⟩
    · have e : x.deed.access = none := by simpa using List.all_eq_true.mp a _ b
      have g : ∀ a : Act, a.access = none → { a with access := none } = a := by intro a h; cases a; simp_all
      rw [g _ e]; exact b
    · exact b
  have a := bare l (by simp only [List.all_eq_true] at h ⊢; intro b hb; have := h.1 b hb; simp_all) k
  have b := bare m h.2 i
  have := List.all_eq_true.mp h.1 _ a
  simp_all
/-- What this rule asks about. -/
theorem deciphersRequest.deeds {x} (h : deciphersRequest.applies x) : x.concerns [deciphers smallContainer, deciphers nasContainer] := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem forwardsUplinkData.deeds {x} (h : forwardsUplinkData.applies x) : x.concerns ([smf, smsf, lmf, locationApplication].map forwardsTo) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem givesForbiddenTais.deeds {x} (h : givesForbiddenTais.applies x) : x.concerns [includes 0x1d, includes 0x1e] := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem payloadContainerType.deeds {x} (h : payloadContainerType.applies x) : x.concerns ([8, 2, 7].map setsPayloadType) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem providesFirst.deeds {x} (h : providesFirst.applies x) : x.concerns ([serviceAreaList, ladnInformation, locationValidity].map updatesConfiguration) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem rejectionCause.deeds {x} (h : rejectionCause.applies x) : x.concerns ([22, 28, 31, 78, 15, 76, 11].map givesCause) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem reregistersOverOther.deeds {x} (h : reregistersOverOther.applies x) : x.concerns (Access.all.map (initial (comesToSend registrationRequestName)).over) := .inl (by simp [Access.all] at h ⊢; grind)
/-- What this rule asks about. -/
theorem shouldGiveCagList.deeds {x} (h : shouldGiveCagList.applies x) : x.concerns [givesCause 76] := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem smallContainerDdx.deeds {x} (h : smallContainerDdx.applies x) : x.concerns ([1, 2].map setsDdx) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem smallContainerType.deeds {x} (h : smallContainerType.applies x) : x.concerns ([ciotUserData, smsData, locationData].map setsDataType) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem stopsBackOffTimers.deeds {x} (h : stopsBackOffTimers.applies x) : x.concerns ([t3346, t3396, t3584, t3585].map stops) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem tellsWhyFailed.deeds {x} (h : tellsWhyFailed.applies x) : x.concerns ([43, 28, 92, 69].map setsErrorCause) := .inl (by simp at h ⊢; grind)
/-- What this rule asks about. -/
theorem reregisters.deeds {x} (h : reregisters.applies x) : x.concerns (Access.all.map (initial (comesToSend registrationRequestName)).over) := .inl (by simp [Access.all] at h ⊢; grind)

theorem acceptCompletesService_or_acceptIgnoresT3448 : Apart acceptCompletesService acceptIgnoresT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem acceptCompletesService_or_acceptMayRegister : Apart acceptCompletesService acceptMayRegister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem acceptCompletesService_or_acceptStartsNoT3448 : Apart acceptCompletesService acceptStartsNoT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem acceptCompletesService_or_acceptStartsT3448 : Apart acceptCompletesService acceptStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem acceptCompletesService_or_acceptStopsT3448 : Apart acceptCompletesService acceptStopsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem acceptIgnoresT3448_or_acceptMayRegister : Apart acceptIgnoresT3448 acceptMayRegister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptIgnoresT3448_or_acceptStartsNoT3448 : Apart acceptIgnoresT3448 acceptStartsNoT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptIgnoresT3448_or_acceptStartsT3448 : Apart acceptIgnoresT3448 acceptStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptIgnoresT3448_or_acceptStopsT3448 : Apart acceptIgnoresT3448 acceptStopsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem acceptLeavesSession_or_acceptMovesSession : Apart acceptLeavesSession acceptMovesSession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem acceptLeavesSession_or_acceptTellsUnsent : Apart acceptLeavesSession acceptTellsUnsent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem acceptLeavesSession_or_answerFreesUserPlane : Apart acceptLeavesSession answerFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem acceptLeavesSession_or_answerKeepsSessions : Apart acceptLeavesSession answerKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptLeavesSession_or_answerLeavesMulticast : Apart acceptLeavesSession answerLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem acceptLeavesSession_or_answerReleasesSessions : Apart acceptLeavesSession answerReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem acceptMayRegister_or_acceptStartsNoT3448 : Apart acceptMayRegister acceptStartsNoT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptMayRegister_or_acceptStartsT3448 : Apart acceptMayRegister acceptStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptMayRegister_or_acceptStopsT3448 : Apart acceptMayRegister acceptStopsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem acceptMovesSession_or_acceptTellsUnsent : Apart acceptMovesSession acceptTellsUnsent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem acceptMovesSession_or_answerFreesUserPlane : Apart acceptMovesSession answerFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem acceptMovesSession_or_answerKeepsSessions : Apart acceptMovesSession answerKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptMovesSession_or_answerLeavesMulticast : Apart acceptMovesSession answerLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem acceptMovesSession_or_answerReleasesSessions : Apart acceptMovesSession answerReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem acceptStartsNoT3448_or_acceptStartsT3448 : Apart acceptStartsNoT3448 acceptStartsT3448 := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptStartsNoT3448_or_acceptStopsT3448 : Apart acceptStartsNoT3448 acceptStopsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem acceptStartsT3448_or_acceptStopsT3448 : Apart acceptStartsT3448 acceptStopsT3448 := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptTellsUnsent_or_answerFreesUserPlane : Apart acceptTellsUnsent answerFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem acceptTellsUnsent_or_answerKeepsSessions : Apart acceptTellsUnsent answerKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptTellsUnsent_or_answerLeavesMulticast : Apart acceptTellsUnsent answerLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem acceptTellsUnsent_or_answerReleasesSessions : Apart acceptTellsUnsent answerReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem acceptsControlPlane_or_acceptsInEmergency : Apart acceptsControlPlane acceptsInEmergency := ⟨fun x h k => by simp_all <;> grind⟩
def acceptsControlPlane_with_acceptsUnderDataCongestion : Agree acceptsControlPlane acceptsUnderDataCongestion := ⟨{ facts := [(asksControlPlane, true), (cannotAccept, false), (serviceFor caseA, true), (controlPlaneTypeIs 1, true), (dataTypeIs 0, true), (ddxIs 1, true), (forwardsData, true), (dataCongestion, true)], deed := comesToSend serviceAcceptName, done := true }, by decide +kernel⟩
theorem acceptsControlPlane_or_answersThePaging : Apart acceptsControlPlane answersThePaging := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptsControlPlane_or_continuesInArea : Apart acceptsControlPlane continuesInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem acceptsControlPlane_or_deciphersRequest : Apart acceptsControlPlane deciphersRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (deciphersRequest.deeds k)⟩
theorem acceptsControlPlane_or_endsControlPlaneBackOff : Apart acceptsControlPlane endsControlPlaneBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsControlPlane_or_forgetsPagingRestriction : Apart acceptsControlPlane forgetsPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsControlPlane_or_forwardsUplinkData : Apart acceptsControlPlane forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (forwardsUplinkData.deeds k)⟩
theorem acceptsControlPlane_or_goesOnDespiteService : Apart acceptsControlPlane goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
def acceptsControlPlane_with_inactiveSessionData : Agree acceptsControlPlane inactiveSessionData := ⟨{ facts := [(asksControlPlane, true), (cannotAccept, false), (serviceFor caseA, true), (controlPlaneTypeIs 1, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := comesToSend serviceAcceptName, done := true }, by decide +kernel⟩
theorem acceptsControlPlane_or_malformedStays : Apart acceptsControlPlane malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem acceptsControlPlane_or_mayAcceptInEmergency : Apart acceptsControlPlane mayAcceptInEmergency := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptsControlPlane_or_mayDiscardData : Apart acceptsControlPlane mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptsControlPlane_or_mayReturnData : Apart acceptsControlPlane mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptsControlPlane_or_mayStartCommon : Apart acceptsControlPlane mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem acceptsControlPlane_or_networkRejects : Apart acceptsControlPlane networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem acceptsControlPlane_or_newRequestReplaces : Apart acceptsControlPlane newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsControlPlane_or_no28InArea : Apart acceptsControlPlane no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptsControlPlane_or_noAcceptAfterLastData : Apart acceptsControlPlane noAcceptAfterLastData := ⟨fun x h k => by simp_all⟩
theorem acceptsControlPlane_or_noCagCheckForFallback : Apart acceptsControlPlane noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem acceptsControlPlane_or_processesContainer : Apart acceptsControlPlane processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsControlPlane_or_providesFirst : Apart acceptsControlPlane providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (providesFirst.deeds k)⟩
theorem acceptsControlPlane_or_refusesPagingRestriction : Apart acceptsControlPlane refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptsControlPlane_or_rejectsInArea : Apart acceptsControlPlane rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem acceptsControlPlane_or_rejectsMalformed : Apart acceptsControlPlane rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem acceptsControlPlane_or_releasesAfterLastData : Apart acceptsControlPlane releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptsControlPlane_or_sameRequestContinues : Apart acceptsControlPlane sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsControlPlane_or_sameRequestIgnored : Apart acceptsControlPlane sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsControlPlane_or_serviceElsewhere : Apart acceptsControlPlane serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsControlPlane_or_storesPagingRestriction : Apart acceptsControlPlane storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem acceptsControlPlane_or_treatsAsEmergency : Apart acceptsControlPlane treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem acceptsControlPlane_or_triggersFallback : Apart acceptsControlPlane triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_acceptsUnderDataCongestion : Apart acceptsInEmergency acceptsUnderDataCongestion := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptsInEmergency_or_answersThePaging : Apart acceptsInEmergency answersThePaging := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptsInEmergency_or_continuesInArea : Apart acceptsInEmergency continuesInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem acceptsInEmergency_or_deciphersRequest : Apart acceptsInEmergency deciphersRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (deciphersRequest.deeds k)⟩
theorem acceptsInEmergency_or_endsControlPlaneBackOff : Apart acceptsInEmergency endsControlPlaneBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_forgetsPagingRestriction : Apart acceptsInEmergency forgetsPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_forwardsUplinkData : Apart acceptsInEmergency forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (forwardsUplinkData.deeds k)⟩
theorem acceptsInEmergency_or_goesOnDespiteService : Apart acceptsInEmergency goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem acceptsInEmergency_or_inactiveSessionData : Apart acceptsInEmergency inactiveSessionData := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptsInEmergency_or_malformedStays : Apart acceptsInEmergency malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
def acceptsInEmergency_with_mayAcceptInEmergency : Agree acceptsInEmergency mayAcceptInEmergency := ⟨{ facts := [(asksControlPlane, false), (emergencyOver3gpp, true), (cellNotAllowed, true), (hasEmergency, true), (taNotAllowed, true)], deed := comesToSend serviceAcceptName, done := true }, by decide +kernel⟩
theorem acceptsInEmergency_or_mayDiscardData : Apart acceptsInEmergency mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptsInEmergency_or_mayReturnData : Apart acceptsInEmergency mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptsInEmergency_or_mayStartCommon : Apart acceptsInEmergency mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem acceptsInEmergency_or_networkRejects : Apart acceptsInEmergency networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem acceptsInEmergency_or_newRequestReplaces : Apart acceptsInEmergency newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_no28InArea : Apart acceptsInEmergency no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptsInEmergency_or_noAcceptAfterLastData : Apart acceptsInEmergency noAcceptAfterLastData := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptsInEmergency_or_noCagCheckForFallback : Apart acceptsInEmergency noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem acceptsInEmergency_or_processesContainer : Apart acceptsInEmergency processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_providesFirst : Apart acceptsInEmergency providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (providesFirst.deeds k)⟩
theorem acceptsInEmergency_or_refusesPagingRestriction : Apart acceptsInEmergency refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptsInEmergency_or_rejectsInArea : Apart acceptsInEmergency rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem acceptsInEmergency_or_rejectsMalformed : Apart acceptsInEmergency rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem acceptsInEmergency_or_releasesAfterLastData : Apart acceptsInEmergency releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptsInEmergency_or_sameRequestContinues : Apart acceptsInEmergency sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_sameRequestIgnored : Apart acceptsInEmergency sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_serviceElsewhere : Apart acceptsInEmergency serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsInEmergency_or_storesPagingRestriction : Apart acceptsInEmergency storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem acceptsInEmergency_or_treatsAsEmergency : Apart acceptsInEmergency treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem acceptsInEmergency_or_triggersFallback : Apart acceptsInEmergency triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_answersThePaging : Apart acceptsUnderDataCongestion answersThePaging := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptsUnderDataCongestion_or_continuesInArea : Apart acceptsUnderDataCongestion continuesInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem acceptsUnderDataCongestion_or_deciphersRequest : Apart acceptsUnderDataCongestion deciphersRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (deciphersRequest.deeds k)⟩
theorem acceptsUnderDataCongestion_or_endsControlPlaneBackOff : Apart acceptsUnderDataCongestion endsControlPlaneBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_forgetsPagingRestriction : Apart acceptsUnderDataCongestion forgetsPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_forwardsUplinkData : Apart acceptsUnderDataCongestion forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (forwardsUplinkData.deeds k)⟩
theorem acceptsUnderDataCongestion_or_goesOnDespiteService : Apart acceptsUnderDataCongestion goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
def acceptsUnderDataCongestion_with_inactiveSessionData : Agree acceptsUnderDataCongestion inactiveSessionData := ⟨{ facts := [(asksControlPlane, true), (dataTypeIs 0, true), (ddxIs 1, true), (forwardsData, true), (dataCongestion, true), (dataForInactiveSession, true)], deed := comesToSend serviceAcceptName, done := true }, by decide +kernel⟩
theorem acceptsUnderDataCongestion_or_malformedStays : Apart acceptsUnderDataCongestion malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem acceptsUnderDataCongestion_or_mayAcceptInEmergency : Apart acceptsUnderDataCongestion mayAcceptInEmergency := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptsUnderDataCongestion_or_mayDiscardData : Apart acceptsUnderDataCongestion mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptsUnderDataCongestion_or_mayReturnData : Apart acceptsUnderDataCongestion mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptsUnderDataCongestion_or_mayStartCommon : Apart acceptsUnderDataCongestion mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k⟩
theorem acceptsUnderDataCongestion_or_networkRejects : Apart acceptsUnderDataCongestion networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem acceptsUnderDataCongestion_or_newRequestReplaces : Apart acceptsUnderDataCongestion newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_no28InArea : Apart acceptsUnderDataCongestion no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptsUnderDataCongestion_or_noAcceptAfterLastData : Apart acceptsUnderDataCongestion noAcceptAfterLastData := ⟨fun x h k => by simp_all <;> grind⟩
theorem acceptsUnderDataCongestion_or_noCagCheckForFallback : Apart acceptsUnderDataCongestion noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem acceptsUnderDataCongestion_or_processesContainer : Apart acceptsUnderDataCongestion processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_providesFirst : Apart acceptsUnderDataCongestion providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (providesFirst.deeds k)⟩
theorem acceptsUnderDataCongestion_or_refusesPagingRestriction : Apart acceptsUnderDataCongestion refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptsUnderDataCongestion_or_rejectsInArea : Apart acceptsUnderDataCongestion rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem acceptsUnderDataCongestion_or_rejectsMalformed : Apart acceptsUnderDataCongestion rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem acceptsUnderDataCongestion_or_releasesAfterLastData : Apart acceptsUnderDataCongestion releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptsUnderDataCongestion_or_sameRequestContinues : Apart acceptsUnderDataCongestion sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_sameRequestIgnored : Apart acceptsUnderDataCongestion sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_serviceElsewhere : Apart acceptsUnderDataCongestion serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem acceptsUnderDataCongestion_or_storesPagingRestriction : Apart acceptsUnderDataCongestion storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem acceptsUnderDataCongestion_or_treatsAsEmergency : Apart acceptsUnderDataCongestion treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem acceptsUnderDataCongestion_or_triggersFallback : Apart acceptsUnderDataCongestion triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem allowedStatusInNonAllowedArea_or_includesAllowedStatus : Apart allowedStatusInNonAllowedArea includesAllowedStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem allowsNoOther_or_allowsOver3gpp : Apart allowsNoOther allowsOver3gpp := ⟨fun x h k => by simp_all <;> grind⟩
theorem answerFreesUserPlane_or_answerKeepsSessions : Apart answerFreesUserPlane answerKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2⟩
theorem answerFreesUserPlane_or_answerLeavesMulticast : Apart answerFreesUserPlane answerLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem answerFreesUserPlane_or_answerReleasesSessions : Apart answerFreesUserPlane answerReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem answerGivesStatus_or_assignsT3346 : Apart answerGivesStatus assignsT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_assignsT3448 : Apart answerGivesStatus assignsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_conveysEap : Apart answerGivesStatus conveysEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_decidesAccepted : Apart answerGivesStatus decidesAccepted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerGivesStatus_or_decidesRejected : Apart answerGivesStatus decidesRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerGivesStatus_or_disasterCause : Apart answerGivesStatus disasterCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem answerGivesStatus_or_forbiddenTaisViaSatellite : Apart answerGivesStatus forbiddenTaisViaSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem answerGivesStatus_or_givesForbiddenTais : Apart answerGivesStatus givesForbiddenTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (givesForbiddenTais.deeds k)⟩
theorem answerGivesStatus_or_givesReactivation : Apart answerGivesStatus givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_givesT3448InAccept : Apart answerGivesStatus givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2⟩
theorem answerGivesStatus_or_givesUtilization : Apart answerGivesStatus givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2⟩
theorem answerGivesStatus_or_inactiveSessionShown : Apart answerGivesStatus inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
def answerGivesStatus_with_inactiveSessionStatus : Agree answerGivesStatus inactiveSessionStatus := ⟨{ facts := [(serviceCarries 0x50, true), (serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := includes 0x50, done := true }, by decide +kernel⟩
def answerGivesStatus_with_informsOfDropped : Agree answerGivesStatus informsOfDropped := ⟨{ facts := [(serviceCarries 0x50, true), (serviceRefused, false), (asksControlPlane, false), (hasEmergency, true), (taNotAllowed, true)], deed := includes 0x50, done := true }, by decide +kernel⟩
theorem answerGivesStatus_or_localizedNoT3346 : Apart answerGivesStatus localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerGivesStatus_or_localizedOtherCause : Apart answerGivesStatus localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerGivesStatus_or_malformedCause : Apart answerGivesStatus malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerGivesStatus_or_mayAssignT3346 : Apart answerGivesStatus mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_mayGiveCagListToo : Apart answerGivesStatus mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem answerGivesStatus_or_mayGiveLowerBoundToo : Apart answerGivesStatus mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_mayGiveT3448 : Apart answerGivesStatus mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_mayGiveWaitRangeToo : Apart answerGivesStatus mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_mayTellCause : Apart answerGivesStatus mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_no76ToOthers : Apart answerGivesStatus no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem answerGivesStatus_or_noCauseWithoutResult : Apart answerGivesStatus noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_noExtendedCagList : Apart answerGivesStatus noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_noOtherEap : Apart answerGivesStatus noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem answerGivesStatus_or_noOtherLowerBound : Apart answerGivesStatus noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_noOtherT3346 : Apart answerGivesStatus noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem answerGivesStatus_or_noT3448AfterCongestion : Apart answerGivesStatus noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerGivesStatus_or_onlyGiveT3448 : Apart answerGivesStatus onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem answerGivesStatus_or_rejectionCause : Apart answerGivesStatus rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (rejectionCause.deeds k)⟩
theorem answerGivesStatus_or_releasesAfterService : Apart answerGivesStatus releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerGivesStatus_or_shouldGiveCagList : Apart answerGivesStatus shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (shouldGiveCagList.deeds k)⟩
theorem answerGivesStatus_or_waitsForConfiguration : Apart answerGivesStatus waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem answerKeepsSessions_or_answerLeavesMulticast : Apart answerKeepsSessions answerLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2.2⟩
theorem answerKeepsSessions_or_answerReleasesSessions : Apart answerKeepsSessions answerReleasesSessions := ⟨fun x h k => by simp_all <;> grind⟩
theorem answerLeavesMulticast_or_answerReleasesSessions : Apart answerLeavesMulticast answerReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem answerStatusActive_or_answerStatusInactive : Apart answerStatusActive answerStatusInactive := ⟨fun x h k => by simp_all <;> grind⟩
theorem answerStatusActive_or_droppedInactive : Apart answerStatusActive droppedInactive := ⟨fun x h k => by simp_all⟩
theorem answerStatusActive_or_mayTellOutsideArea : Apart answerStatusActive mayTellOutsideArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answerStatusActive_or_tellsFailure : Apart answerStatusActive tellsFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answerStatusActive_or_tellsSuccess : Apart answerStatusActive tellsSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem answerStatusActive_or_tellsWhyFailed : Apart answerStatusActive tellsWhyFailed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (tellsWhyFailed.deeds k)⟩
def answerStatusInactive_with_droppedInactive : Agree answerStatusInactive droppedInactive := ⟨{ facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, true), (serviceRefused, false), (asksControlPlane, false), (hasEmergency, true), (emergencySession, false), (taNotAllowed, true)], deed := saysActive, done := false }, by decide +kernel⟩
theorem answerStatusInactive_or_mayTellOutsideArea : Apart answerStatusInactive mayTellOutsideArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem answerStatusInactive_or_tellsFailure : Apart answerStatusInactive tellsFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem answerStatusInactive_or_tellsSuccess : Apart answerStatusInactive tellsSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem answerStatusInactive_or_tellsWhyFailed : Apart answerStatusInactive tellsWhyFailed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (tellsWhyFailed.deeds k)⟩
theorem answersThePaging_or_continuesInArea : Apart answersThePaging continuesInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem answersThePaging_or_deciphersRequest : Apart answersThePaging deciphersRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (deciphersRequest.deeds k)⟩
theorem answersThePaging_or_endsControlPlaneBackOff : Apart answersThePaging endsControlPlaneBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem answersThePaging_or_forgetsPagingRestriction : Apart answersThePaging forgetsPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem answersThePaging_or_forwardsUplinkData : Apart answersThePaging forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (forwardsUplinkData.deeds k)⟩
theorem answersThePaging_or_goesOnDespiteService : Apart answersThePaging goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersThePaging_or_inactiveSessionData : Apart answersThePaging inactiveSessionData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_malformedStays : Apart answersThePaging malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersThePaging_or_mayAcceptInEmergency : Apart answersThePaging mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_mayDiscardData : Apart answersThePaging mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_mayReturnData : Apart answersThePaging mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_mayStartCommon : Apart answersThePaging mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem answersThePaging_or_networkRejects : Apart answersThePaging networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersThePaging_or_newRequestReplaces : Apart answersThePaging newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem answersThePaging_or_no28InArea : Apart answersThePaging no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_noAcceptAfterLastData : Apart answersThePaging noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem answersThePaging_or_noCagCheckForFallback : Apart answersThePaging noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersThePaging_or_processesContainer : Apart answersThePaging processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem answersThePaging_or_providesFirst : Apart answersThePaging providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (providesFirst.deeds k)⟩
theorem answersThePaging_or_refusesPagingRestriction : Apart answersThePaging refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_rejectsInArea : Apart answersThePaging rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem answersThePaging_or_rejectsMalformed : Apart answersThePaging rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersThePaging_or_releasesAfterLastData : Apart answersThePaging releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_sameRequestContinues : Apart answersThePaging sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem answersThePaging_or_sameRequestIgnored : Apart answersThePaging sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem answersThePaging_or_serviceElsewhere : Apart answersThePaging serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem answersThePaging_or_storesPagingRestriction : Apart answersThePaging storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersThePaging_or_treatsAsEmergency : Apart answersThePaging treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem answersThePaging_or_triggersFallback : Apart answersThePaging triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem assignsT3346_or_assignsT3448 : Apart assignsT3346 assignsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_conveysEap : Apart assignsT3346 conveysEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_decidesAccepted : Apart assignsT3346 decidesAccepted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_decidesRejected : Apart assignsT3346 decidesRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_disasterCause : Apart assignsT3346 disasterCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem assignsT3346_or_forbiddenTaisViaSatellite : Apart assignsT3346 forbiddenTaisViaSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem assignsT3346_or_givesForbiddenTais : Apart assignsT3346 givesForbiddenTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (givesForbiddenTais.deeds k)⟩
theorem assignsT3346_or_givesReactivation : Apart assignsT3346 givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_givesT3448InAccept : Apart assignsT3346 givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2⟩
theorem assignsT3346_or_givesUtilization : Apart assignsT3346 givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2⟩
theorem assignsT3346_or_inactiveSessionShown : Apart assignsT3346 inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_inactiveSessionStatus : Apart assignsT3346 inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_informsOfDropped : Apart assignsT3346 informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_localizedNoT3346 : Apart assignsT3346 localizedNoT3346 := ⟨fun x h k => by simp_all⟩
theorem assignsT3346_or_localizedOtherCause : Apart assignsT3346 localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_malformedCause : Apart assignsT3346 malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
def assignsT3346_with_mayAssignT3346 : Agree assignsT3346 mayAssignT3346 := ⟨{ facts := [(serviceRefused, true), (rejectedBecause generalCongestion, true), (rejectedBecause serviceGap, true)], deed := includes 0x5f, done := true }, by decide +kernel⟩
theorem assignsT3346_or_mayGiveCagListToo : Apart assignsT3346 mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem assignsT3346_or_mayGiveLowerBoundToo : Apart assignsT3346 mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_mayGiveT3448 : Apart assignsT3346 mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_mayGiveWaitRangeToo : Apart assignsT3346 mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_mayTellCause : Apart assignsT3346 mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_no76ToOthers : Apart assignsT3346 no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem assignsT3346_or_noCauseWithoutResult : Apart assignsT3346 noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_noExtendedCagList : Apart assignsT3346 noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_noOtherEap : Apart assignsT3346 noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem assignsT3346_or_noOtherLowerBound : Apart assignsT3346 noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_noOtherT3346 : Apart assignsT3346 noOtherT3346 := ⟨fun x h k => by simp_all⟩
theorem assignsT3346_or_noT3448AfterCongestion : Apart assignsT3346 noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_onlyGiveT3448 : Apart assignsT3346 onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3346_or_rejectionCause : Apart assignsT3346 rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem assignsT3346_or_releasesAfterService : Apart assignsT3346 releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3346_or_shouldGiveCagList : Apart assignsT3346 shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem assignsT3346_or_waitsForConfiguration : Apart assignsT3346 waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem assignsT3448_or_conveysEap : Apart assignsT3448 conveysEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_decidesAccepted : Apart assignsT3448 decidesAccepted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_decidesRejected : Apart assignsT3448 decidesRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_disasterCause : Apart assignsT3448 disasterCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem assignsT3448_or_forbiddenTaisViaSatellite : Apart assignsT3448 forbiddenTaisViaSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem assignsT3448_or_givesForbiddenTais : Apart assignsT3448 givesForbiddenTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (givesForbiddenTais.deeds k)⟩
theorem assignsT3448_or_givesReactivation : Apart assignsT3448 givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_givesT3448InAccept : Apart assignsT3448 givesT3448InAccept := ⟨fun x h k => by simp_all <;> grind⟩
theorem assignsT3448_or_givesUtilization : Apart assignsT3448 givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2⟩
theorem assignsT3448_or_inactiveSessionShown : Apart assignsT3448 inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_inactiveSessionStatus : Apart assignsT3448 inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_informsOfDropped : Apart assignsT3448 informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_localizedNoT3346 : Apart assignsT3448 localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_localizedOtherCause : Apart assignsT3448 localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_malformedCause : Apart assignsT3448 malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_mayAssignT3346 : Apart assignsT3448 mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_mayGiveCagListToo : Apart assignsT3448 mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem assignsT3448_or_mayGiveLowerBoundToo : Apart assignsT3448 mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
def assignsT3448_with_mayGiveT3448 : Agree assignsT3448 mayGiveT3448 := ⟨{ facts := [(serviceRefused, true), (rejectedBecause controlPlaneCongestion, true), (dataCongestion, true), (supportsControlPlane, true)], deed := includes 0x6b, done := true }, by decide +kernel⟩
theorem assignsT3448_or_mayGiveWaitRangeToo : Apart assignsT3448 mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_mayTellCause : Apart assignsT3448 mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_no76ToOthers : Apart assignsT3448 no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem assignsT3448_or_noCauseWithoutResult : Apart assignsT3448 noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_noExtendedCagList : Apart assignsT3448 noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_noOtherEap : Apart assignsT3448 noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem assignsT3448_or_noOtherLowerBound : Apart assignsT3448 noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem assignsT3448_or_noOtherT3346 : Apart assignsT3448 noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem assignsT3448_or_noT3448AfterCongestion : Apart assignsT3448 noT3448AfterCongestion := ⟨fun x h k => by simp_all <;> grind⟩
theorem assignsT3448_or_onlyGiveT3448 : Apart assignsT3448 onlyGiveT3448 := ⟨fun x h k => by simp_all⟩
theorem assignsT3448_or_rejectionCause : Apart assignsT3448 rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem assignsT3448_or_releasesAfterService : Apart assignsT3448 releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem assignsT3448_or_shouldGiveCagList : Apart assignsT3448 shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem assignsT3448_or_waitsForConfiguration : Apart assignsT3448 waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem barredNoService_or_barredOnceSent : Apart barredNoService barredOnceSent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem barredNoService_or_barredServiceCore : Apart barredNoService barredServiceCore := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem barredNoService_or_barredServiceStays : Apart barredNoService barredServiceStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem barredOnceSent_or_barredServiceCore : Apart barredOnceSent barredServiceCore := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem barredOnceSent_or_barredServiceStays : Apart barredOnceSent barredServiceStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem barredServiceCore_or_barredServiceStays : Apart barredServiceCore barredServiceStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem changeCompletesFallback_or_changeDisablesN1 : Apart changeCompletesFallback changeDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem congestionAborts_or_congestionIgnoresT3448 : Apart congestionAborts congestionIgnoresT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionAborts_or_congestionNoT3448 : Apart congestionAborts congestionNoT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionAborts_or_congestionNotifies : Apart congestionAborts congestionNotifies := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionAborts_or_congestionStartsRandom : Apart congestionAborts congestionStartsRandom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem congestionAborts_or_congestionStartsReceived : Apart congestionAborts congestionStartsReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionAborts_or_congestionStartsT3448 : Apart congestionAborts congestionStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionAborts_or_congestionStays : Apart congestionAborts congestionStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionAborts_or_congestionT3448 : Apart congestionAborts congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionAborts_or_noUnprotectedValue : Apart congestionAborts noUnprotectedValue := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionIgnoresT3448_or_congestionNoT3448 : Apart congestionIgnoresT3448 congestionNoT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem congestionIgnoresT3448_or_congestionNotifies : Apart congestionIgnoresT3448 congestionNotifies := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionIgnoresT3448_or_congestionStartsRandom : Apart congestionIgnoresT3448 congestionStartsRandom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem congestionIgnoresT3448_or_congestionStartsReceived : Apart congestionIgnoresT3448 congestionStartsReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionIgnoresT3448_or_congestionStartsT3448 : Apart congestionIgnoresT3448 congestionStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem congestionIgnoresT3448_or_congestionStays : Apart congestionIgnoresT3448 congestionStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionIgnoresT3448_or_congestionT3448 : Apart congestionIgnoresT3448 congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem congestionIgnoresT3448_or_noUnprotectedValue : Apart congestionIgnoresT3448 noUnprotectedValue := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionNoT3448_or_congestionNotifies : Apart congestionNoT3448 congestionNotifies := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionNoT3448_or_congestionStartsRandom : Apart congestionNoT3448 congestionStartsRandom := ⟨fun x h k => by have d := Step.sole (d := startsRandom t3448) (by decide +kernel) h.2.2.2 k.2.2; rcases k.2.1 with e | e <;> first | (exact e d) | (simp_all; done) | grind⟩
theorem congestionNoT3448_or_congestionStartsReceived : Apart congestionNoT3448 congestionStartsReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionNoT3448_or_congestionStartsT3448 : Apart congestionNoT3448 congestionStartsT3448 := ⟨fun x h k => by simp_all <;> grind⟩
theorem congestionNoT3448_or_congestionStays : Apart congestionNoT3448 congestionStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionNoT3448_or_congestionT3448 : Apart congestionNoT3448 congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
def congestionNoT3448_with_noUnprotectedValue : Agree congestionNoT3448 noUnprotectedValue := ⟨{ facts := [(usesControlPlane, true), (carries 0x6b, true), (t3448Usable, false), (integrityProtected, false)], deed := startsAsReceived t3448, done := false }, by decide +kernel⟩
theorem congestionNotifies_or_congestionStartsRandom : Apart congestionNotifies congestionStartsRandom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem congestionNotifies_or_congestionStartsReceived : Apart congestionNotifies congestionStartsReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionNotifies_or_congestionStartsT3448 : Apart congestionNotifies congestionStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionNotifies_or_congestionStays : Apart congestionNotifies congestionStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionNotifies_or_congestionT3448 : Apart congestionNotifies congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionNotifies_or_noUnprotectedValue : Apart congestionNotifies noUnprotectedValue := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionStartsRandom_or_congestionStartsReceived : Apart congestionStartsRandom congestionStartsReceived := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem congestionStartsRandom_or_congestionStartsT3448 : Apart congestionStartsRandom congestionStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem congestionStartsRandom_or_congestionStays : Apart congestionStartsRandom congestionStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem congestionStartsRandom_or_congestionT3448 : Apart congestionStartsRandom congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem congestionStartsRandom_or_noUnprotectedValue : Apart congestionStartsRandom noUnprotectedValue := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem congestionStartsReceived_or_congestionStartsT3448 : Apart congestionStartsReceived congestionStartsT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionStartsReceived_or_congestionStays : Apart congestionStartsReceived congestionStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionStartsReceived_or_congestionT3448 : Apart congestionStartsReceived congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionStartsReceived_or_noUnprotectedValue : Apart congestionStartsReceived noUnprotectedValue := ⟨fun x h k => by simp_all <;> grind⟩
theorem congestionStartsT3448_or_congestionStays : Apart congestionStartsT3448 congestionStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem congestionStartsT3448_or_congestionT3448 : Apart congestionStartsT3448 congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem congestionStartsT3448_or_noUnprotectedValue : Apart congestionStartsT3448 noUnprotectedValue := ⟨fun x h k => by simp_all <;> grind⟩
theorem congestionStays_or_congestionT3448 : Apart congestionStays congestionT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem congestionStays_or_noUnprotectedValue : Apart congestionStays noUnprotectedValue := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem congestionT3448_or_noUnprotectedValue : Apart congestionT3448 noUnprotectedValue := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem containerFromIdle_or_givesTmsi : Apart containerFromIdle givesTmsi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem containerFromIdle_or_noEmergencyBesideOther : Apart containerFromIdle noEmergencyBesideOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem continuesInArea_or_deciphersRequest : Apart continuesInArea deciphersRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (deciphersRequest.deeds k)⟩
theorem continuesInArea_or_endsControlPlaneBackOff : Apart continuesInArea endsControlPlaneBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem continuesInArea_or_forgetsPagingRestriction : Apart continuesInArea forgetsPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem continuesInArea_or_forwardsUplinkData : Apart continuesInArea forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (forwardsUplinkData.deeds k)⟩
theorem continuesInArea_or_goesOnDespiteService : Apart continuesInArea goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem continuesInArea_or_inactiveSessionData : Apart continuesInArea inactiveSessionData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_malformedStays : Apart continuesInArea malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem continuesInArea_or_mayAcceptInEmergency : Apart continuesInArea mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_mayDiscardData : Apart continuesInArea mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_mayReturnData : Apart continuesInArea mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_mayStartCommon : Apart continuesInArea mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem continuesInArea_or_networkRejects : Apart continuesInArea networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem continuesInArea_or_newRequestReplaces : Apart continuesInArea newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem continuesInArea_or_no28InArea : Apart continuesInArea no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_noAcceptAfterLastData : Apart continuesInArea noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem continuesInArea_or_noCagCheckForFallback : Apart continuesInArea noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem continuesInArea_or_processesContainer : Apart continuesInArea processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem continuesInArea_or_providesFirst : Apart continuesInArea providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (providesFirst.deeds k)⟩
theorem continuesInArea_or_refusesPagingRestriction : Apart continuesInArea refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_rejectsInArea : Apart continuesInArea rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem continuesInArea_or_rejectsMalformed : Apart continuesInArea rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem continuesInArea_or_releasesAfterLastData : Apart continuesInArea releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_sameRequestContinues : Apart continuesInArea sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem continuesInArea_or_sameRequestIgnored : Apart continuesInArea sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
def continuesInArea_with_serviceElsewhere : Agree continuesInArea serviceElsewhere := ⟨{ facts := [(nonAllowedArea, true), (asksControlPlane, false), (serviceTypeIs 6, true), (underWay, true), (over .non, true), (requestFor .non, false)], deed := continues serviceProcedure, done := true }, by decide +kernel⟩
theorem continuesInArea_or_storesPagingRestriction : Apart continuesInArea storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem continuesInArea_or_treatsAsEmergency : Apart continuesInArea treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem continuesInArea_or_triggersFallback : Apart continuesInArea triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem controlPlaneMessage_or_heldAfterElevated : Apart controlPlaneMessage heldAfterElevated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem controlPlaneMessage_or_heldAfterHighPriority : Apart controlPlaneMessage heldAfterHighPriority := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_heldByT3346 : Apart controlPlaneMessage heldByT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_heldByT3447 : Apart controlPlaneMessage heldByT3447 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_heldByT3448 : Apart controlPlaneMessage heldByT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_heldByT3525 : Apart controlPlaneMessage heldByT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_heldInNonAllowedArea : Apart controlPlaneMessage heldInNonAllowedArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_heldNotice : Apart controlPlaneMessage heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem controlPlaneMessage_or_heldStaysInCell : Apart controlPlaneMessage heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_invokesOnce : Apart controlPlaneMessage invokesOnce := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem controlPlaneMessage_or_invokesOnlyIfUpdated : Apart controlPlaneMessage invokesOnlyIfUpdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_invokesService : Apart controlPlaneMessage invokesService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2.2.2.2⟩
theorem controlPlaneMessage_or_noServiceForDistantLadn : Apart controlPlaneMessage noServiceForDistantLadn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem controlPlaneMessage_or_restartsForEmergency : Apart controlPlaneMessage restartsForEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2⟩
theorem conveysEap_or_decidesAccepted : Apart conveysEap decidesAccepted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_decidesRejected : Apart conveysEap decidesRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_disasterCause : Apart conveysEap disasterCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem conveysEap_or_forbiddenTaisViaSatellite : Apart conveysEap forbiddenTaisViaSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem conveysEap_or_givesForbiddenTais : Apart conveysEap givesForbiddenTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (givesForbiddenTais.deeds k)⟩
theorem conveysEap_or_givesReactivation : Apart conveysEap givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_givesT3448InAccept : Apart conveysEap givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2⟩
theorem conveysEap_or_givesUtilization : Apart conveysEap givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2⟩
theorem conveysEap_or_inactiveSessionShown : Apart conveysEap inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_inactiveSessionStatus : Apart conveysEap inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_informsOfDropped : Apart conveysEap informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_localizedNoT3346 : Apart conveysEap localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_localizedOtherCause : Apart conveysEap localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_malformedCause : Apart conveysEap malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_mayAssignT3346 : Apart conveysEap mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_mayGiveCagListToo : Apart conveysEap mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem conveysEap_or_mayGiveLowerBoundToo : Apart conveysEap mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_mayGiveT3448 : Apart conveysEap mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_mayGiveWaitRangeToo : Apart conveysEap mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_mayTellCause : Apart conveysEap mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_no76ToOthers : Apart conveysEap no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem conveysEap_or_noCauseWithoutResult : Apart conveysEap noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_noExtendedCagList : Apart conveysEap noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_noOtherEap : Apart conveysEap noOtherEap := ⟨fun x h k => by simp_all <;> grind⟩
theorem conveysEap_or_noOtherLowerBound : Apart conveysEap noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_noOtherT3346 : Apart conveysEap noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem conveysEap_or_noT3448AfterCongestion : Apart conveysEap noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_onlyGiveT3448 : Apart conveysEap onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem conveysEap_or_rejectionCause : Apart conveysEap rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem conveysEap_or_releasesAfterService : Apart conveysEap releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem conveysEap_or_shouldGiveCagList : Apart conveysEap shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem conveysEap_or_waitsForConfiguration : Apart conveysEap waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem dataOffNotAllowed_or_notWithoutData : Apart dataOffNotAllowed notWithoutData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_decidesRejected : Apart decidesAccepted decidesRejected := ⟨fun x h k => by simp_all <;> grind⟩
theorem decidesAccepted_or_disasterCause : Apart decidesAccepted disasterCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem decidesAccepted_or_forbiddenTaisViaSatellite : Apart decidesAccepted forbiddenTaisViaSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem decidesAccepted_or_givesForbiddenTais : Apart decidesAccepted givesForbiddenTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (givesForbiddenTais.deeds k)⟩
theorem decidesAccepted_or_givesReactivation : Apart decidesAccepted givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_givesT3448InAccept : Apart decidesAccepted givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem decidesAccepted_or_givesUtilization : Apart decidesAccepted givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem decidesAccepted_or_inactiveSessionShown : Apart decidesAccepted inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_inactiveSessionStatus : Apart decidesAccepted inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_informsOfDropped : Apart decidesAccepted informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_localizedNoT3346 : Apart decidesAccepted localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_localizedOtherCause : Apart decidesAccepted localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_malformedCause : Apart decidesAccepted malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_mayAssignT3346 : Apart decidesAccepted mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_mayGiveCagListToo : Apart decidesAccepted mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem decidesAccepted_or_mayGiveLowerBoundToo : Apart decidesAccepted mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_mayGiveT3448 : Apart decidesAccepted mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_mayGiveWaitRangeToo : Apart decidesAccepted mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_mayTellCause : Apart decidesAccepted mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_no76ToOthers : Apart decidesAccepted no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem decidesAccepted_or_noCauseWithoutResult : Apart decidesAccepted noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_noExtendedCagList : Apart decidesAccepted noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_noOtherEap : Apart decidesAccepted noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem decidesAccepted_or_noOtherLowerBound : Apart decidesAccepted noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_noOtherT3346 : Apart decidesAccepted noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem decidesAccepted_or_noT3448AfterCongestion : Apart decidesAccepted noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_onlyGiveT3448 : Apart decidesAccepted onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesAccepted_or_rejectionCause : Apart decidesAccepted rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (rejectionCause.deeds k)⟩
theorem decidesAccepted_or_releasesAfterService : Apart decidesAccepted releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesAccepted_or_shouldGiveCagList : Apart decidesAccepted shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem decidesAccepted_or_waitsForConfiguration : Apart decidesAccepted waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem decidesRejected_or_disasterCause : Apart decidesRejected disasterCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem decidesRejected_or_forbiddenTaisViaSatellite : Apart decidesRejected forbiddenTaisViaSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem decidesRejected_or_givesForbiddenTais : Apart decidesRejected givesForbiddenTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (givesForbiddenTais.deeds k)⟩
theorem decidesRejected_or_givesReactivation : Apart decidesRejected givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_givesT3448InAccept : Apart decidesRejected givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem decidesRejected_or_givesUtilization : Apart decidesRejected givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem decidesRejected_or_inactiveSessionShown : Apart decidesRejected inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_inactiveSessionStatus : Apart decidesRejected inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_informsOfDropped : Apart decidesRejected informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_localizedNoT3346 : Apart decidesRejected localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_localizedOtherCause : Apart decidesRejected localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_malformedCause : Apart decidesRejected malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_mayAssignT3346 : Apart decidesRejected mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_mayGiveCagListToo : Apart decidesRejected mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem decidesRejected_or_mayGiveLowerBoundToo : Apart decidesRejected mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_mayGiveT3448 : Apart decidesRejected mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_mayGiveWaitRangeToo : Apart decidesRejected mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_mayTellCause : Apart decidesRejected mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_no76ToOthers : Apart decidesRejected no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem decidesRejected_or_noCauseWithoutResult : Apart decidesRejected noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_noExtendedCagList : Apart decidesRejected noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_noOtherEap : Apart decidesRejected noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem decidesRejected_or_noOtherLowerBound : Apart decidesRejected noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_noOtherT3346 : Apart decidesRejected noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem decidesRejected_or_noT3448AfterCongestion : Apart decidesRejected noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_onlyGiveT3448 : Apart decidesRejected onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem decidesRejected_or_rejectionCause : Apart decidesRejected rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (rejectionCause.deeds k)⟩
theorem decidesRejected_or_releasesAfterService : Apart decidesRejected releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem decidesRejected_or_shouldGiveCagList : Apart decidesRejected shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem decidesRejected_or_waitsForConfiguration : Apart decidesRejected waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem deciphersRequest_or_endsControlPlaneBackOff : Apart deciphersRequest endsControlPlaneBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deciphersRequest_or_forgetsPagingRestriction : Apart deciphersRequest forgetsPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deciphersRequest_or_forwardsUplinkData : Apart deciphersRequest forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) (forwardsUplinkData.deeds k)⟩
theorem deciphersRequest_or_goesOnDespiteService : Apart deciphersRequest goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2⟩
theorem deciphersRequest_or_inactiveSessionData : Apart deciphersRequest inactiveSessionData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_malformedStays : Apart deciphersRequest malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2⟩
theorem deciphersRequest_or_mayAcceptInEmergency : Apart deciphersRequest mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_mayDiscardData : Apart deciphersRequest mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_mayReturnData : Apart deciphersRequest mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_mayStartCommon : Apart deciphersRequest mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k⟩
theorem deciphersRequest_or_networkRejects : Apart deciphersRequest networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2⟩
theorem deciphersRequest_or_newRequestReplaces : Apart deciphersRequest newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deciphersRequest_or_no28InArea : Apart deciphersRequest no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_noAcceptAfterLastData : Apart deciphersRequest noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2.2.2⟩
theorem deciphersRequest_or_noCagCheckForFallback : Apart deciphersRequest noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2⟩
theorem deciphersRequest_or_processesContainer : Apart deciphersRequest processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deciphersRequest_or_providesFirst : Apart deciphersRequest providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) (providesFirst.deeds k)⟩
theorem deciphersRequest_or_refusesPagingRestriction : Apart deciphersRequest refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_rejectsInArea : Apart deciphersRequest rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2.2.2⟩
theorem deciphersRequest_or_rejectsMalformed : Apart deciphersRequest rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2⟩
theorem deciphersRequest_or_releasesAfterLastData : Apart deciphersRequest releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_sameRequestContinues : Apart deciphersRequest sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deciphersRequest_or_sameRequestIgnored : Apart deciphersRequest sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deciphersRequest_or_serviceElsewhere : Apart deciphersRequest serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deciphersRequest_or_storesPagingRestriction : Apart deciphersRequest storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2⟩
theorem deciphersRequest_or_treatsAsEmergency : Apart deciphersRequest treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2.2.2⟩
theorem deciphersRequest_or_triggersFallback : Apart deciphersRequest triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (deciphersRequest.deeds h) k.2.2⟩
theorem deregistersAtECallInactivity_or_switchOffDuringService : Apart deregistersAtECallInactivity switchOffDuringService := ⟨fun x h k => by have r := h.1.symm.trans k.1; revert r; decide⟩
def deregistersAtSwitchOff_with_switchOffDuringService : Agree deregistersAtSwitchOff switchOffDuringService := ⟨{ facts := [(registered .gpp, true), (servicePending, true)], reason := switchOff, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem deregistersAtUsimRemoval_or_switchOffDuringService : Apart deregistersAtUsimRemoval switchOffDuringService := ⟨fun x h k => by have r := h.1.symm.trans k.1; revert r; decide⟩
theorem deregistersWhenWanted_or_switchOffDuringService : Apart deregistersWhenWanted switchOffDuringService := ⟨fun x h k => by have r := h.1; rw [k.1] at r; revert r; decide⟩
theorem deregistrationElsewhere_or_deregistrationOvertakes : Apart deregistrationElsewhere deregistrationOvertakes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem deregistrationElsewhere_or_deregistrationProgressed : Apart deregistrationElsewhere deregistrationProgressed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem deregistrationElsewhere_or_doesNotIgnoreRequest : Apart deregistrationElsewhere doesNotIgnoreRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem deregistrationElsewhere_or_forgetsAun3 : Apart deregistrationElsewhere forgetsAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem deregistrationElsewhere_or_ignoresCause : Apart deregistrationElsewhere ignoresCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem deregistrationElsewhere_or_needNotReregister : Apart deregistrationElsewhere needNotReregister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem deregistrationElsewhere_or_reregistersOverOther : Apart deregistrationElsewhere reregistersOverOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (reregistersOverOther.deeds k)⟩
theorem deregistrationElsewhere_or_stops5gsmBackOff : Apart deregistrationElsewhere stops5gsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem deregistrationElsewhere_or_stopsBackOffTimers : Apart deregistrationElsewhere stopsBackOffTimers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (stopsBackOffTimers.deeds k)⟩
theorem deregistrationElsewhere_or_stopsEsmBackOff : Apart deregistrationElsewhere stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem deregistrationElsewhere_or_treatsRequestOtherwise : Apart deregistrationElsewhere treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem deregistrationElsewhere_or_ueAccepts : Apart deregistrationElsewhere ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem deregistrationElsewhere_or_ueDeregistered : Apart deregistrationElsewhere ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem deregistrationElsewhere_or_waitsForRelease : Apart deregistrationElsewhere waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem deregistrationOvertakes_or_deregistrationProgressed : Apart deregistrationOvertakes deregistrationProgressed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem deregistrationOvertakes_or_doesNotIgnoreRequest : Apart deregistrationOvertakes doesNotIgnoreRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem deregistrationOvertakes_or_forgetsAun3 : Apart deregistrationOvertakes forgetsAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem deregistrationOvertakes_or_ignoresCause : Apart deregistrationOvertakes ignoresCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem deregistrationOvertakes_or_needNotReregister : Apart deregistrationOvertakes needNotReregister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem deregistrationOvertakes_or_reregistersOverOther : Apart deregistrationOvertakes reregistersOverOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (reregistersOverOther.deeds k)⟩
theorem deregistrationOvertakes_or_stops5gsmBackOff : Apart deregistrationOvertakes stops5gsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem deregistrationOvertakes_or_stopsBackOffTimers : Apart deregistrationOvertakes stopsBackOffTimers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (stopsBackOffTimers.deeds k)⟩
theorem deregistrationOvertakes_or_stopsEsmBackOff : Apart deregistrationOvertakes stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem deregistrationOvertakes_or_treatsRequestOtherwise : Apart deregistrationOvertakes treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem deregistrationOvertakes_or_ueAccepts : Apart deregistrationOvertakes ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem deregistrationOvertakes_or_ueDeregistered : Apart deregistrationOvertakes ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem deregistrationOvertakes_or_waitsForRelease : Apart deregistrationOvertakes waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem deregistrationProgressed_or_doesNotIgnoreRequest : Apart deregistrationProgressed doesNotIgnoreRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem deregistrationProgressed_or_forgetsAun3 : Apart deregistrationProgressed forgetsAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem deregistrationProgressed_or_ignoresCause : Apart deregistrationProgressed ignoresCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem deregistrationProgressed_or_needNotReregister : Apart deregistrationProgressed needNotReregister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem deregistrationProgressed_or_reregistersOverOther : Apart deregistrationProgressed reregistersOverOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (reregistersOverOther.deeds k)⟩
theorem deregistrationProgressed_or_stops5gsmBackOff : Apart deregistrationProgressed stops5gsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem deregistrationProgressed_or_stopsBackOffTimers : Apart deregistrationProgressed stopsBackOffTimers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (stopsBackOffTimers.deeds k)⟩
theorem deregistrationProgressed_or_stopsEsmBackOff : Apart deregistrationProgressed stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem deregistrationProgressed_or_treatsRequestOtherwise : Apart deregistrationProgressed treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem deregistrationProgressed_or_ueAccepts : Apart deregistrationProgressed ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem deregistrationProgressed_or_ueDeregistered : Apart deregistrationProgressed ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem deregistrationProgressed_or_waitsForRelease : Apart deregistrationProgressed waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem disasterCause_or_forbiddenTaisViaSatellite : Apart disasterCause forbiddenTaisViaSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem disasterCause_or_givesForbiddenTais : Apart disasterCause givesForbiddenTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (givesForbiddenTais.deeds k)⟩
theorem disasterCause_or_givesReactivation : Apart disasterCause givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_givesT3448InAccept : Apart disasterCause givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem disasterCause_or_givesUtilization : Apart disasterCause givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem disasterCause_or_inactiveSessionShown : Apart disasterCause inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_inactiveSessionStatus : Apart disasterCause inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_informsOfDropped : Apart disasterCause informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_localizedNoT3346 : Apart disasterCause localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_localizedOtherCause : Apart disasterCause localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_malformedCause : Apart disasterCause malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_mayAssignT3346 : Apart disasterCause mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_mayGiveCagListToo : Apart disasterCause mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem disasterCause_or_mayGiveLowerBoundToo : Apart disasterCause mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_mayGiveT3448 : Apart disasterCause mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_mayGiveWaitRangeToo : Apart disasterCause mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_mayTellCause : Apart disasterCause mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_no76ToOthers : Apart disasterCause no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem disasterCause_or_noCauseWithoutResult : Apart disasterCause noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_noExtendedCagList : Apart disasterCause noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_noOtherEap : Apart disasterCause noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem disasterCause_or_noOtherLowerBound : Apart disasterCause noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_noOtherT3346 : Apart disasterCause noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem disasterCause_or_noT3448AfterCongestion : Apart disasterCause noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_onlyGiveT3448 : Apart disasterCause onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem disasterCause_or_rejectionCause : Apart disasterCause rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (rejectionCause.deeds k)⟩
theorem disasterCause_or_releasesAfterService : Apart disasterCause releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem disasterCause_or_shouldGiveCagList : Apart disasterCause shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem disasterCause_or_waitsForConfiguration : Apart disasterCause waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem discardsSignalling_or_dropsOtherSessions : Apart discardsSignalling dropsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem discardsSignalling_or_forwardsSignalling : Apart discardsSignalling forwardsSignalling := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem discardsSignalling_or_keepsEmergencySession : Apart discardsSignalling keepsEmergencySession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem discardsSignalling_or_keepsNon3gppSessions : Apart discardsSignalling keepsNon3gppSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2.2.2⟩
theorem discardsSignalling_or_networkMovesSession : Apart discardsSignalling networkMovesSession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem discardsSignalling_or_reactivationImpossible : Apart discardsSignalling reactivationImpossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem discardsSignalling_or_reactivationNotPossible : Apart discardsSignalling reactivationNotPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem discardsSignalling_or_reactivationPossible : Apart discardsSignalling reactivationPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem discardsSignalling_or_requestFreesUserPlane : Apart discardsSignalling requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem discardsSignalling_or_requestKeepsSessions : Apart discardsSignalling requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem discardsSignalling_or_requestReleasesSessions : Apart discardsSignalling requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem discardsSignalling_or_restoresUserPlanes : Apart discardsSignalling restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem discardsSignalling_or_smfRemovesFromMulticast : Apart discardsSignalling smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem discardsSignalling_or_tellsLadnPresence : Apart discardsSignalling tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem discardsSignalling_or_tooManyUserPlanes : Apart discardsSignalling tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem discardsUnprotected_or_rejectLeavesEmm : Apart discardsUnprotected rejectLeavesEmm := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem discardsUnprotected_or_rejectResetsCounter : Apart discardsUnprotected rejectResetsCounter := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem droppedInactive_or_mayTellOutsideArea : Apart droppedInactive mayTellOutsideArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem droppedInactive_or_tellsFailure : Apart droppedInactive tellsFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem droppedInactive_or_tellsSuccess : Apart droppedInactive tellsSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem droppedInactive_or_tellsWhyFailed : Apart droppedInactive tellsWhyFailed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (tellsWhyFailed.deeds k)⟩
theorem dropsOtherSessions_or_forwardsSignalling : Apart dropsOtherSessions forwardsSignalling := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem dropsOtherSessions_or_keepsEmergencySession : Apart dropsOtherSessions keepsEmergencySession := ⟨fun x h k => by simp_all <;> grind⟩
theorem dropsOtherSessions_or_keepsNon3gppSessions : Apart dropsOtherSessions keepsNon3gppSessions := ⟨fun x h k => by simp_all <;> grind⟩
theorem dropsOtherSessions_or_networkMovesSession : Apart dropsOtherSessions networkMovesSession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem dropsOtherSessions_or_reactivationImpossible : Apart dropsOtherSessions reactivationImpossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem dropsOtherSessions_or_reactivationNotPossible : Apart dropsOtherSessions reactivationNotPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem dropsOtherSessions_or_reactivationPossible : Apart dropsOtherSessions reactivationPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem dropsOtherSessions_or_requestFreesUserPlane : Apart dropsOtherSessions requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem dropsOtherSessions_or_requestKeepsSessions : Apart dropsOtherSessions requestKeepsSessions := ⟨fun x h k => by simp_all⟩
def dropsOtherSessions_with_requestReleasesSessions : Agree dropsOtherSessions requestReleasesSessions := ⟨{ facts := [(asksControlPlane, false), (hasEmergency, true), (emergencySession, false), (taNotAllowed, true), (over .gpp, true), (sessionOn .gpp, true), (requestInactive, true), (maSession, false)], deed := asksSmfRelease, done := true }, by decide +kernel⟩
theorem dropsOtherSessions_or_restoresUserPlanes : Apart dropsOtherSessions restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem dropsOtherSessions_or_smfRemovesFromMulticast : Apart dropsOtherSessions smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem dropsOtherSessions_or_tellsLadnPresence : Apart dropsOtherSessions tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem dropsOtherSessions_or_tooManyUserPlanes : Apart dropsOtherSessions tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem emergencyBarredNotice_or_emergencyFailureNotice : Apart emergencyBarredNotice emergencyFailureNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem emergencyBarredNotice_or_failureHandlesAuthentication : Apart emergencyBarredNotice failureHandlesAuthentication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
def emergencyBarredNotice_with_fallbackExpiryNotice : Agree emergencyBarredNotice fallbackExpiryNotice := ⟨{ facts := [(forEmergency, true), (failedBy byBarring, true), (serviceFor caseH, true), (failedBy byExpiry, true)], deed := performs failureNotice, done := true }, by decide +kernel⟩
def emergencyBarredNotice_with_fallbackFailureNotice : Agree emergencyBarredNotice fallbackFailureNotice := ⟨{ facts := [(forEmergency, true), (failedBy byBarring, true), (serviceFor caseH, true), (failedBy byAuthentication, true), (attemptsEutra, false), (campedOn5gcn, true), (samePlmnAsAttempt, true)], deed := performs failureNotice, done := true }, by decide +kernel⟩
theorem emergencyBarredNotice_or_fallbackMaySelectEutra : Apart emergencyBarredNotice fallbackMaySelectEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem emergencyBarredNotice_or_proceedsInEutra : Apart emergencyBarredNotice proceedsInEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem emergencyFailureNotice_or_failureHandlesAuthentication : Apart emergencyFailureNotice failureHandlesAuthentication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem emergencyFailureNotice_or_fallbackExpiryNotice : Apart emergencyFailureNotice fallbackExpiryNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem emergencyFailureNotice_or_fallbackFailureNotice : Apart emergencyFailureNotice fallbackFailureNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem emergencyFailureNotice_or_fallbackMaySelectEutra : Apart emergencyFailureNotice fallbackMaySelectEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem emergencyFailureNotice_or_proceedsInEutra : Apart emergencyFailureNotice proceedsInEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_forgetsPagingRestriction : Apart endsControlPlaneBackOff forgetsPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem endsControlPlaneBackOff_or_forwardsUplinkData : Apart endsControlPlaneBackOff forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (forwardsUplinkData.deeds k)⟩
theorem endsControlPlaneBackOff_or_goesOnDespiteService : Apart endsControlPlaneBackOff goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem endsControlPlaneBackOff_or_inactiveSessionData : Apart endsControlPlaneBackOff inactiveSessionData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_malformedStays : Apart endsControlPlaneBackOff malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem endsControlPlaneBackOff_or_mayAcceptInEmergency : Apart endsControlPlaneBackOff mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_mayDiscardData : Apart endsControlPlaneBackOff mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_mayReturnData : Apart endsControlPlaneBackOff mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_mayStartCommon : Apart endsControlPlaneBackOff mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem endsControlPlaneBackOff_or_networkRejects : Apart endsControlPlaneBackOff networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem endsControlPlaneBackOff_or_newRequestReplaces : Apart endsControlPlaneBackOff newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem endsControlPlaneBackOff_or_no28InArea : Apart endsControlPlaneBackOff no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_noAcceptAfterLastData : Apart endsControlPlaneBackOff noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem endsControlPlaneBackOff_or_noCagCheckForFallback : Apart endsControlPlaneBackOff noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem endsControlPlaneBackOff_or_processesContainer : Apart endsControlPlaneBackOff processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem endsControlPlaneBackOff_or_providesFirst : Apart endsControlPlaneBackOff providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (providesFirst.deeds k)⟩
theorem endsControlPlaneBackOff_or_refusesPagingRestriction : Apart endsControlPlaneBackOff refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_rejectsInArea : Apart endsControlPlaneBackOff rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem endsControlPlaneBackOff_or_rejectsMalformed : Apart endsControlPlaneBackOff rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem endsControlPlaneBackOff_or_releasesAfterLastData : Apart endsControlPlaneBackOff releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_sameRequestContinues : Apart endsControlPlaneBackOff sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem endsControlPlaneBackOff_or_sameRequestIgnored : Apart endsControlPlaneBackOff sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem endsControlPlaneBackOff_or_serviceElsewhere : Apart endsControlPlaneBackOff serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem endsControlPlaneBackOff_or_storesPagingRestriction : Apart endsControlPlaneBackOff storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem endsControlPlaneBackOff_or_treatsAsEmergency : Apart endsControlPlaneBackOff treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem endsControlPlaneBackOff_or_triggersFallback : Apart endsControlPlaneBackOff triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem expiryAborts_or_expiryCounts : Apart expiryAborts expiryCounts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem expiryAborts_or_expiryCountsNot : Apart expiryAborts expiryCountsNot := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem expiryAborts_or_expiryMayLeave : Apart expiryAborts expiryMayLeave := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem expiryAborts_or_expiryNotice : Apart expiryAborts expiryNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem expiryAborts_or_expiryReleases : Apart expiryAborts expiryReleases := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem expiryAborts_or_expiryStartsNoT3525 : Apart expiryAborts expiryStartsNoT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem expiryAborts_or_expiryStartsT3525 : Apart expiryAborts expiryStartsT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem expiryAborts_or_expiryStaysConnected : Apart expiryAborts expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem expiryCounts_or_expiryCountsNot : Apart expiryCounts expiryCountsNot := ⟨fun x h k => by simp_all <;> grind⟩
theorem expiryCounts_or_expiryMayLeave : Apart expiryCounts expiryMayLeave := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem expiryCounts_or_expiryNotice : Apart expiryCounts expiryNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem expiryCounts_or_expiryReleases : Apart expiryCounts expiryReleases := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem expiryCounts_or_expiryStartsNoT3525 : Apart expiryCounts expiryStartsNoT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem expiryCounts_or_expiryStartsT3525 : Apart expiryCounts expiryStartsT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem expiryCounts_or_expiryStaysConnected : Apart expiryCounts expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem expiryCountsNot_or_expiryMayLeave : Apart expiryCountsNot expiryMayLeave := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem expiryCountsNot_or_expiryNotice : Apart expiryCountsNot expiryNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem expiryCountsNot_or_expiryReleases : Apart expiryCountsNot expiryReleases := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem expiryCountsNot_or_expiryStartsNoT3525 : Apart expiryCountsNot expiryStartsNoT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem expiryCountsNot_or_expiryStartsT3525 : Apart expiryCountsNot expiryStartsT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem expiryCountsNot_or_expiryStaysConnected : Apart expiryCountsNot expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem expiryMayLeave_or_expiryNotice : Apart expiryMayLeave expiryNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem expiryMayLeave_or_expiryReleases : Apart expiryMayLeave expiryReleases := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem expiryMayLeave_or_expiryStartsNoT3525 : Apart expiryMayLeave expiryStartsNoT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem expiryMayLeave_or_expiryStartsT3525 : Apart expiryMayLeave expiryStartsT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem expiryMayLeave_or_expiryStaysConnected : Apart expiryMayLeave expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem expiryNotice_or_expiryReleases : Apart expiryNotice expiryReleases := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem expiryNotice_or_expiryStartsNoT3525 : Apart expiryNotice expiryStartsNoT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem expiryNotice_or_expiryStartsT3525 : Apart expiryNotice expiryStartsT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem expiryNotice_or_expiryStaysConnected : Apart expiryNotice expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem expiryReleases_or_expiryStartsNoT3525 : Apart expiryReleases expiryStartsNoT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem expiryReleases_or_expiryStartsT3525 : Apart expiryReleases expiryStartsT3525 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem expiryReleases_or_expiryStaysConnected : Apart expiryReleases expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem expiryStartsNoT3525_or_expiryStartsT3525 : Apart expiryStartsNoT3525 expiryStartsT3525 := ⟨fun x h k => by simp_all <;> grind⟩
theorem expiryStartsNoT3525_or_expiryStaysConnected : Apart expiryStartsNoT3525 expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem expiryStartsT3525_or_expiryStaysConnected : Apart expiryStartsT3525 expiryStaysConnected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem failureElsewhereRegisters_or_failureEndsRelease : Apart failureElsewhereRegisters failureEndsRelease := ⟨fun x h k => by simp_all <;> grind⟩
theorem failureElsewhereRegisters_or_failureNoRestart : Apart failureElsewhereRegisters failureNoRestart := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem failureElsewhereRegisters_or_failureRestarts : Apart failureElsewhereRegisters failureRestarts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem failureEndsRelease_or_failureNoRestart : Apart failureEndsRelease failureNoRestart := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem failureEndsRelease_or_failureRestarts : Apart failureEndsRelease failureRestarts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem failureHandlesAuthentication_or_fallbackExpiryNotice : Apart failureHandlesAuthentication fallbackExpiryNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem failureHandlesAuthentication_or_fallbackFailureNotice : Apart failureHandlesAuthentication fallbackFailureNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem failureHandlesAuthentication_or_fallbackMaySelectEutra : Apart failureHandlesAuthentication fallbackMaySelectEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem failureHandlesAuthentication_or_proceedsInEutra : Apart failureHandlesAuthentication proceedsInEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem failureNoRestart_or_failureRestarts : Apart failureNoRestart failureRestarts := ⟨fun x h k => by simp_all <;> grind⟩
def fallbackExpiryNotice_with_fallbackFailureNotice : Agree fallbackExpiryNotice fallbackFailureNotice := ⟨{ facts := [(serviceFor caseH, true), (failedBy byExpiry, true), (failedBy byAuthentication, true), (attemptsEutra, false), (campedOn5gcn, true), (samePlmnAsAttempt, true)], deed := performs failureNotice, done := true }, by decide +kernel⟩
theorem fallbackExpiryNotice_or_fallbackMaySelectEutra : Apart fallbackExpiryNotice fallbackMaySelectEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem fallbackExpiryNotice_or_proceedsInEutra : Apart fallbackExpiryNotice proceedsInEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem fallbackFailureNotice_or_fallbackMaySelectEutra : Apart fallbackFailureNotice fallbackMaySelectEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem fallbackFailureNotice_or_proceedsInEutra : Apart fallbackFailureNotice proceedsInEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem fallbackMaySelectEutra_or_proceedsInEutra : Apart fallbackMaySelectEutra proceedsInEutra := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_givesForbiddenTais : Apart forbiddenTaisViaSatellite givesForbiddenTais := ⟨fun x h k => by simp_all <;> grind⟩
theorem forbiddenTaisViaSatellite_or_givesReactivation : Apart forbiddenTaisViaSatellite givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_givesT3448InAccept : Apart forbiddenTaisViaSatellite givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_givesUtilization : Apart forbiddenTaisViaSatellite givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_inactiveSessionShown : Apart forbiddenTaisViaSatellite inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_inactiveSessionStatus : Apart forbiddenTaisViaSatellite inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_informsOfDropped : Apart forbiddenTaisViaSatellite informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_localizedNoT3346 : Apart forbiddenTaisViaSatellite localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_localizedOtherCause : Apart forbiddenTaisViaSatellite localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_malformedCause : Apart forbiddenTaisViaSatellite malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_mayAssignT3346 : Apart forbiddenTaisViaSatellite mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_mayGiveCagListToo : Apart forbiddenTaisViaSatellite mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_mayGiveLowerBoundToo : Apart forbiddenTaisViaSatellite mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_mayGiveT3448 : Apart forbiddenTaisViaSatellite mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_mayGiveWaitRangeToo : Apart forbiddenTaisViaSatellite mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_mayTellCause : Apart forbiddenTaisViaSatellite mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_no76ToOthers : Apart forbiddenTaisViaSatellite no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_noCauseWithoutResult : Apart forbiddenTaisViaSatellite noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_noExtendedCagList : Apart forbiddenTaisViaSatellite noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_noOtherEap : Apart forbiddenTaisViaSatellite noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem forbiddenTaisViaSatellite_or_noOtherLowerBound : Apart forbiddenTaisViaSatellite noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_noOtherT3346 : Apart forbiddenTaisViaSatellite noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_noT3448AfterCongestion : Apart forbiddenTaisViaSatellite noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_onlyGiveT3448 : Apart forbiddenTaisViaSatellite onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forbiddenTaisViaSatellite_or_rejectionCause : Apart forbiddenTaisViaSatellite rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (rejectionCause.deeds k)⟩
theorem forbiddenTaisViaSatellite_or_releasesAfterService : Apart forbiddenTaisViaSatellite releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forbiddenTaisViaSatellite_or_shouldGiveCagList : Apart forbiddenTaisViaSatellite shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (shouldGiveCagList.deeds k)⟩
theorem forbiddenTaisViaSatellite_or_waitsForConfiguration : Apart forbiddenTaisViaSatellite waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_forwardsUplinkData : Apart forgetsPagingRestriction forwardsUplinkData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (forwardsUplinkData.deeds k)⟩
theorem forgetsPagingRestriction_or_goesOnDespiteService : Apart forgetsPagingRestriction goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem forgetsPagingRestriction_or_inactiveSessionData : Apart forgetsPagingRestriction inactiveSessionData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_malformedStays : Apart forgetsPagingRestriction malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem forgetsPagingRestriction_or_mayAcceptInEmergency : Apart forgetsPagingRestriction mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_mayDiscardData : Apart forgetsPagingRestriction mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_mayReturnData : Apart forgetsPagingRestriction mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_mayStartCommon : Apart forgetsPagingRestriction mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem forgetsPagingRestriction_or_networkRejects : Apart forgetsPagingRestriction networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem forgetsPagingRestriction_or_newRequestReplaces : Apart forgetsPagingRestriction newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem forgetsPagingRestriction_or_no28InArea : Apart forgetsPagingRestriction no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_noAcceptAfterLastData : Apart forgetsPagingRestriction noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem forgetsPagingRestriction_or_noCagCheckForFallback : Apart forgetsPagingRestriction noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem forgetsPagingRestriction_or_processesContainer : Apart forgetsPagingRestriction processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem forgetsPagingRestriction_or_providesFirst : Apart forgetsPagingRestriction providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (providesFirst.deeds k)⟩
theorem forgetsPagingRestriction_or_refusesPagingRestriction : Apart forgetsPagingRestriction refusesPagingRestriction := ⟨fun x h k => by simp_all <;> grind⟩
theorem forgetsPagingRestriction_or_rejectsInArea : Apart forgetsPagingRestriction rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem forgetsPagingRestriction_or_rejectsMalformed : Apart forgetsPagingRestriction rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem forgetsPagingRestriction_or_releasesAfterLastData : Apart forgetsPagingRestriction releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_sameRequestContinues : Apart forgetsPagingRestriction sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem forgetsPagingRestriction_or_sameRequestIgnored : Apart forgetsPagingRestriction sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem forgetsPagingRestriction_or_serviceElsewhere : Apart forgetsPagingRestriction serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem forgetsPagingRestriction_or_storesPagingRestriction : Apart forgetsPagingRestriction storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem forgetsPagingRestriction_or_treatsAsEmergency : Apart forgetsPagingRestriction treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem forgetsPagingRestriction_or_triggersFallback : Apart forgetsPagingRestriction triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem forwardsSignalling_or_keepsEmergencySession : Apart forwardsSignalling keepsEmergencySession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem forwardsSignalling_or_keepsNon3gppSessions : Apart forwardsSignalling keepsNon3gppSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2.2.2⟩
theorem forwardsSignalling_or_networkMovesSession : Apart forwardsSignalling networkMovesSession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem forwardsSignalling_or_reactivationImpossible : Apart forwardsSignalling reactivationImpossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem forwardsSignalling_or_reactivationNotPossible : Apart forwardsSignalling reactivationNotPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem forwardsSignalling_or_reactivationPossible : Apart forwardsSignalling reactivationPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem forwardsSignalling_or_requestFreesUserPlane : Apart forwardsSignalling requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem forwardsSignalling_or_requestKeepsSessions : Apart forwardsSignalling requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem forwardsSignalling_or_requestReleasesSessions : Apart forwardsSignalling requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem forwardsSignalling_or_restoresUserPlanes : Apart forwardsSignalling restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem forwardsSignalling_or_smfRemovesFromMulticast : Apart forwardsSignalling smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem forwardsSignalling_or_tellsLadnPresence : Apart forwardsSignalling tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem forwardsSignalling_or_tooManyUserPlanes : Apart forwardsSignalling tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem forwardsUplinkData_or_goesOnDespiteService : Apart forwardsUplinkData goesOnDespiteService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2⟩
theorem forwardsUplinkData_or_inactiveSessionData : Apart forwardsUplinkData inactiveSessionData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_malformedStays : Apart forwardsUplinkData malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2⟩
theorem forwardsUplinkData_or_mayAcceptInEmergency : Apart forwardsUplinkData mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_mayDiscardData : Apart forwardsUplinkData mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_mayReturnData : Apart forwardsUplinkData mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_mayStartCommon : Apart forwardsUplinkData mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k⟩
theorem forwardsUplinkData_or_networkRejects : Apart forwardsUplinkData networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2⟩
theorem forwardsUplinkData_or_newRequestReplaces : Apart forwardsUplinkData newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2⟩
theorem forwardsUplinkData_or_no28InArea : Apart forwardsUplinkData no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_noAcceptAfterLastData : Apart forwardsUplinkData noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2.2.2⟩
theorem forwardsUplinkData_or_noCagCheckForFallback : Apart forwardsUplinkData noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2⟩
theorem forwardsUplinkData_or_processesContainer : Apart forwardsUplinkData processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2⟩
theorem forwardsUplinkData_or_providesFirst : Apart forwardsUplinkData providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) (providesFirst.deeds k)⟩
theorem forwardsUplinkData_or_refusesPagingRestriction : Apart forwardsUplinkData refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_rejectsInArea : Apart forwardsUplinkData rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2.2.2⟩
theorem forwardsUplinkData_or_rejectsMalformed : Apart forwardsUplinkData rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2⟩
theorem forwardsUplinkData_or_releasesAfterLastData : Apart forwardsUplinkData releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_sameRequestContinues : Apart forwardsUplinkData sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2⟩
theorem forwardsUplinkData_or_sameRequestIgnored : Apart forwardsUplinkData sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2⟩
theorem forwardsUplinkData_or_serviceElsewhere : Apart forwardsUplinkData serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2⟩
theorem forwardsUplinkData_or_storesPagingRestriction : Apart forwardsUplinkData storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2⟩
theorem forwardsUplinkData_or_treatsAsEmergency : Apart forwardsUplinkData treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2.2.2⟩
theorem forwardsUplinkData_or_triggersFallback : Apart forwardsUplinkData triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (forwardsUplinkData.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_givesReactivation : Apart givesForbiddenTais givesReactivation := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_givesT3448InAccept : Apart givesForbiddenTais givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2.2.2⟩
theorem givesForbiddenTais_or_givesUtilization : Apart givesForbiddenTais givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2.2.2⟩
theorem givesForbiddenTais_or_inactiveSessionShown : Apart givesForbiddenTais inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_inactiveSessionStatus : Apart givesForbiddenTais inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_informsOfDropped : Apart givesForbiddenTais informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_localizedNoT3346 : Apart givesForbiddenTais localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_localizedOtherCause : Apart givesForbiddenTais localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_malformedCause : Apart givesForbiddenTais malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_mayAssignT3346 : Apart givesForbiddenTais mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_mayGiveCagListToo : Apart givesForbiddenTais mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2⟩
theorem givesForbiddenTais_or_mayGiveLowerBoundToo : Apart givesForbiddenTais mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_mayGiveT3448 : Apart givesForbiddenTais mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_mayGiveWaitRangeToo : Apart givesForbiddenTais mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_mayTellCause : Apart givesForbiddenTais mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_no76ToOthers : Apart givesForbiddenTais no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2⟩
theorem givesForbiddenTais_or_noCauseWithoutResult : Apart givesForbiddenTais noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_noExtendedCagList : Apart givesForbiddenTais noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_noOtherEap : Apart givesForbiddenTais noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2⟩
theorem givesForbiddenTais_or_noOtherLowerBound : Apart givesForbiddenTais noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_noOtherT3346 : Apart givesForbiddenTais noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2⟩
theorem givesForbiddenTais_or_noT3448AfterCongestion : Apart givesForbiddenTais noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_onlyGiveT3448 : Apart givesForbiddenTais onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2⟩
theorem givesForbiddenTais_or_rejectionCause : Apart givesForbiddenTais rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) (rejectionCause.deeds k)⟩
theorem givesForbiddenTais_or_releasesAfterService : Apart givesForbiddenTais releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2.2⟩
theorem givesForbiddenTais_or_shouldGiveCagList : Apart givesForbiddenTais shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) (shouldGiveCagList.deeds k)⟩
theorem givesForbiddenTais_or_waitsForConfiguration : Apart givesForbiddenTais waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (givesForbiddenTais.deeds h) k.2.2.2⟩
theorem givesReactivation_or_givesT3448InAccept : Apart givesReactivation givesT3448InAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2⟩
theorem givesReactivation_or_givesUtilization : Apart givesReactivation givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2⟩
theorem givesReactivation_or_inactiveSessionShown : Apart givesReactivation inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_inactiveSessionStatus : Apart givesReactivation inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_informsOfDropped : Apart givesReactivation informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_localizedNoT3346 : Apart givesReactivation localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_localizedOtherCause : Apart givesReactivation localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_malformedCause : Apart givesReactivation malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_mayAssignT3346 : Apart givesReactivation mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_mayGiveCagListToo : Apart givesReactivation mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem givesReactivation_or_mayGiveLowerBoundToo : Apart givesReactivation mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_mayGiveT3448 : Apart givesReactivation mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_mayGiveWaitRangeToo : Apart givesReactivation mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_mayTellCause : Apart givesReactivation mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_no76ToOthers : Apart givesReactivation no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem givesReactivation_or_noCauseWithoutResult : Apart givesReactivation noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_noExtendedCagList : Apart givesReactivation noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_noOtherEap : Apart givesReactivation noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem givesReactivation_or_noOtherLowerBound : Apart givesReactivation noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_noOtherT3346 : Apart givesReactivation noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem givesReactivation_or_noT3448AfterCongestion : Apart givesReactivation noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_onlyGiveT3448 : Apart givesReactivation onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesReactivation_or_rejectionCause : Apart givesReactivation rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem givesReactivation_or_releasesAfterService : Apart givesReactivation releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem givesReactivation_or_shouldGiveCagList : Apart givesReactivation shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem givesReactivation_or_waitsForConfiguration : Apart givesReactivation waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem givesT3448InAccept_or_givesUtilization : Apart givesT3448InAccept givesUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem givesT3448InAccept_or_inactiveSessionShown : Apart givesT3448InAccept inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesT3448InAccept_or_inactiveSessionStatus : Apart givesT3448InAccept inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesT3448InAccept_or_informsOfDropped : Apart givesT3448InAccept informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesT3448InAccept_or_localizedNoT3346 : Apart givesT3448InAccept localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesT3448InAccept_or_localizedOtherCause : Apart givesT3448InAccept localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesT3448InAccept_or_malformedCause : Apart givesT3448InAccept malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesT3448InAccept_or_mayAssignT3346 : Apart givesT3448InAccept mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesT3448InAccept_or_mayGiveCagListToo : Apart givesT3448InAccept mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem givesT3448InAccept_or_mayGiveLowerBoundToo : Apart givesT3448InAccept mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
def givesT3448InAccept_with_mayGiveT3448 : Agree givesT3448InAccept mayGiveT3448 := ⟨{ facts := [(serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (ddxIs 1, true), (forwardsData, true), (dataCongestion, true), (supportsControlPlane, true)], deed := includes 0x6b, done := true }, by decide +kernel⟩
theorem givesT3448InAccept_or_mayGiveWaitRangeToo : Apart givesT3448InAccept mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesT3448InAccept_or_mayTellCause : Apart givesT3448InAccept mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesT3448InAccept_or_no76ToOthers : Apart givesT3448InAccept no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem givesT3448InAccept_or_noCauseWithoutResult : Apart givesT3448InAccept noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesT3448InAccept_or_noExtendedCagList : Apart givesT3448InAccept noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesT3448InAccept_or_noOtherEap : Apart givesT3448InAccept noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2⟩
theorem givesT3448InAccept_or_noOtherLowerBound : Apart givesT3448InAccept noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesT3448InAccept_or_noOtherT3346 : Apart givesT3448InAccept noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem givesT3448InAccept_or_noT3448AfterCongestion : Apart givesT3448InAccept noT3448AfterCongestion := ⟨fun x h k => by simp_all⟩
theorem givesT3448InAccept_or_onlyGiveT3448 : Apart givesT3448InAccept onlyGiveT3448 := ⟨fun x h k => by simp_all <;> grind⟩
theorem givesT3448InAccept_or_rejectionCause : Apart givesT3448InAccept rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 (rejectionCause.deeds k)⟩
theorem givesT3448InAccept_or_releasesAfterService : Apart givesT3448InAccept releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesT3448InAccept_or_shouldGiveCagList : Apart givesT3448InAccept shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem givesT3448InAccept_or_waitsForConfiguration : Apart givesT3448InAccept waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem givesTmsi_or_noEmergencyBesideOther : Apart givesTmsi noEmergencyBesideOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem givesUtilization_or_inactiveSessionShown : Apart givesUtilization inactiveSessionShown := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_inactiveSessionStatus : Apart givesUtilization inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_informsOfDropped : Apart givesUtilization informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_localizedNoT3346 : Apart givesUtilization localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_localizedOtherCause : Apart givesUtilization localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_malformedCause : Apart givesUtilization malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_mayAssignT3346 : Apart givesUtilization mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_mayGiveCagListToo : Apart givesUtilization mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem givesUtilization_or_mayGiveLowerBoundToo : Apart givesUtilization mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_mayGiveT3448 : Apart givesUtilization mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_mayGiveWaitRangeToo : Apart givesUtilization mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_mayTellCause : Apart givesUtilization mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_no76ToOthers : Apart givesUtilization no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem givesUtilization_or_noCauseWithoutResult : Apart givesUtilization noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_noExtendedCagList : Apart givesUtilization noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_noOtherEap : Apart givesUtilization noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2⟩
theorem givesUtilization_or_noOtherLowerBound : Apart givesUtilization noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_noOtherT3346 : Apart givesUtilization noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem givesUtilization_or_noT3448AfterCongestion : Apart givesUtilization noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_onlyGiveT3448 : Apart givesUtilization onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem givesUtilization_or_rejectionCause : Apart givesUtilization rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 (rejectionCause.deeds k)⟩
theorem givesUtilization_or_releasesAfterService : Apart givesUtilization releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem givesUtilization_or_shouldGiveCagList : Apart givesUtilization shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem givesUtilization_or_waitsForConfiguration : Apart givesUtilization waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem goesOnDespiteService_or_inactiveSessionData : Apart goesOnDespiteService inactiveSessionData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_malformedStays : Apart goesOnDespiteService malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem goesOnDespiteService_or_mayAcceptInEmergency : Apart goesOnDespiteService mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_mayDiscardData : Apart goesOnDespiteService mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_mayReturnData : Apart goesOnDespiteService mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_mayStartCommon : Apart goesOnDespiteService mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem goesOnDespiteService_or_networkRejects : Apart goesOnDespiteService networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem goesOnDespiteService_or_newRequestReplaces : Apart goesOnDespiteService newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem goesOnDespiteService_or_no28InArea : Apart goesOnDespiteService no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_noAcceptAfterLastData : Apart goesOnDespiteService noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem goesOnDespiteService_or_noCagCheckForFallback : Apart goesOnDespiteService noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem goesOnDespiteService_or_processesContainer : Apart goesOnDespiteService processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem goesOnDespiteService_or_providesFirst : Apart goesOnDespiteService providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (providesFirst.deeds k)⟩
theorem goesOnDespiteService_or_refusesPagingRestriction : Apart goesOnDespiteService refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_rejectsInArea : Apart goesOnDespiteService rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem goesOnDespiteService_or_rejectsMalformed : Apart goesOnDespiteService rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem goesOnDespiteService_or_releasesAfterLastData : Apart goesOnDespiteService releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_sameRequestContinues : Apart goesOnDespiteService sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem goesOnDespiteService_or_sameRequestIgnored : Apart goesOnDespiteService sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem goesOnDespiteService_or_storesPagingRestriction : Apart goesOnDespiteService storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem goesOnDespiteService_or_treatsAsEmergency : Apart goesOnDespiteService treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem goesOnDespiteService_or_triggersFallback : Apart goesOnDespiteService triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
def heldAfterElevated_with_heldAfterHighPriority : Agree heldAfterElevated heldAfterHighPriority := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (refusedHighPriority, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterElevated_with_heldByT3346 : Agree heldAfterElevated heldByT3346 := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (runs t3346, true), (hasEmergency, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterElevated_with_heldByT3447 : Agree heldAfterElevated heldByT3447 := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (runs t3447, true), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterElevated_with_heldByT3448 : Agree heldAfterElevated heldByT3448 := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterElevated_with_heldByT3525 : Agree heldAfterElevated heldByT3525 := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (runs t3525, true), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseQ, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterElevated_with_heldInNonAllowedArea : Agree heldAfterElevated heldInNonAllowedArea := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (nonAllowedArea, true), (serviceFor caseC, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldAfterElevated_or_heldNotice : Apart heldAfterElevated heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem heldAfterElevated_or_heldStaysInCell : Apart heldAfterElevated heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
def heldAfterElevated_with_invokesOnce : Agree heldAfterElevated invokesOnce := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (servicePending, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterElevated_with_invokesOnlyIfUpdated : Agree heldAfterElevated invokesOnlyIfUpdated := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldAfterElevated_or_invokesService : Apart heldAfterElevated invokesService := ⟨fun x h k => by have f := k.2.2.2.2.2.2.2.2.1; have g := And.intro h.1 h.2.1; clear h k; unfold Step.freeOfArea at f; grind⟩
def heldAfterElevated_with_noServiceForDistantLadn : Agree heldAfterElevated noServiceForDistantLadn := ⟨{ facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldAfterElevated_or_restartsForEmergency : Apart heldAfterElevated restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
def heldAfterHighPriority_with_heldByT3346 : Agree heldAfterHighPriority heldByT3346 := ⟨{ facts := [(refusedHighPriority, true), (runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterHighPriority_with_heldByT3447 : Agree heldAfterHighPriority heldByT3447 := ⟨{ facts := [(refusedHighPriority, true), (runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterHighPriority_with_heldByT3448 : Agree heldAfterHighPriority heldByT3448 := ⟨{ facts := [(refusedHighPriority, true), (runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterHighPriority_with_heldByT3525 : Agree heldAfterHighPriority heldByT3525 := ⟨{ facts := [(refusedHighPriority, true), (runs t3525, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseQ, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterHighPriority_with_heldInNonAllowedArea : Agree heldAfterHighPriority heldInNonAllowedArea := ⟨{ facts := [(refusedHighPriority, true), (nonAllowedArea, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseC, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldAfterHighPriority_or_heldNotice : Apart heldAfterHighPriority heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem heldAfterHighPriority_or_heldStaysInCell : Apart heldAfterHighPriority heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
def heldAfterHighPriority_with_invokesOnce : Agree heldAfterHighPriority invokesOnce := ⟨{ facts := [(refusedHighPriority, true), (servicePending, true), (serviceFor caseH, false), (forEmergency, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldAfterHighPriority_with_invokesOnlyIfUpdated : Agree heldAfterHighPriority invokesOnlyIfUpdated := ⟨{ facts := [(refusedHighPriority, true), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldAfterHighPriority_or_invokesService : Apart heldAfterHighPriority invokesService := ⟨fun x h k => by have f := k.2.2.2.2.2.2.2.2.1; have g := h.1; clear h k; unfold Step.freeOfArea at f; grind⟩
def heldAfterHighPriority_with_noServiceForDistantLadn : Agree heldAfterHighPriority noServiceForDistantLadn := ⟨{ facts := [(refusedHighPriority, true), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldAfterHighPriority_or_restartsForEmergency : Apart heldAfterHighPriority restartsForEmergency := ⟨fun x h k => by simp_all⟩
def heldByT3346_with_heldByT3447 : Agree heldByT3346 heldByT3447 := ⟨{ facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (runs t3447, true), (reachedWhileConnected, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3346_with_heldByT3448 : Agree heldByT3346 heldByT3448 := ⟨{ facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (runs t3448, true), (viaControlPlane, true), (connected .gpp, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3346_with_heldByT3525 : Agree heldByT3346 heldByT3525 := ⟨{ facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (runs t3525, true), (onNewPlmn, false), (serviceFor caseQ, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3346_with_heldInNonAllowedArea : Agree heldByT3346 heldInNonAllowedArea := ⟨{ facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (nonAllowedArea, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3346_or_heldNotice : Apart heldByT3346 heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem heldByT3346_or_heldStaysInCell : Apart heldByT3346 heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
def heldByT3346_with_invokesOnce : Agree heldByT3346 invokesOnce := ⟨{ facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (servicePending, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3346_with_invokesOnlyIfUpdated : Agree heldByT3346 invokesOnlyIfUpdated := ⟨{ facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3346_or_invokesService : Apart heldByT3346 invokesService := ⟨fun x h k => by have f := k.2.2.2.2.2.1; have g := h.1; clear h k; unfold Step.freeOfT3346 at f; grind⟩
def heldByT3346_with_noServiceForDistantLadn : Agree heldByT3346 noServiceForDistantLadn := ⟨{ facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3346_or_restartsForEmergency : Apart heldByT3346 restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
def heldByT3447_with_heldByT3448 : Agree heldByT3447 heldByT3448 := ⟨{ facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (runs t3448, true), (viaControlPlane, true), (connected .gpp, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3447_with_heldByT3525 : Agree heldByT3447 heldByT3525 := ⟨{ facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (runs t3525, true), (onNewPlmn, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseQ, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3447_with_heldInNonAllowedArea : Agree heldByT3447 heldInNonAllowedArea := ⟨{ facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (nonAllowedArea, true), (serviceFor caseB, false), (serviceFor caseG, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3447_or_heldNotice : Apart heldByT3447 heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem heldByT3447_or_heldStaysInCell : Apart heldByT3447 heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
def heldByT3447_with_invokesOnce : Agree heldByT3447 invokesOnce := ⟨{ facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (servicePending, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3447_with_invokesOnlyIfUpdated : Agree heldByT3447 invokesOnlyIfUpdated := ⟨{ facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3447_or_invokesService : Apart heldByT3447 invokesService := ⟨fun x h k => by have f := k.2.2.2.2.2.2.1; have g := h.1; clear h k; unfold Step.freeOfT3447 at f; grind⟩
def heldByT3447_with_noServiceForDistantLadn : Agree heldByT3447 noServiceForDistantLadn := ⟨{ facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3447_or_restartsForEmergency : Apart heldByT3447 restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
def heldByT3448_with_heldByT3525 : Agree heldByT3448 heldByT3525 := ⟨{ facts := [(runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false), (runs t3525, true), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseQ, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3448_with_heldInNonAllowedArea : Agree heldByT3448 heldInNonAllowedArea := ⟨{ facts := [(runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false), (nonAllowedArea, true), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseC, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3448_or_heldNotice : Apart heldByT3448 heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem heldByT3448_or_heldStaysInCell : Apart heldByT3448 heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
def heldByT3448_with_invokesOnce : Agree heldByT3448 invokesOnce := ⟨{ facts := [(runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false), (servicePending, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3448_with_invokesOnlyIfUpdated : Agree heldByT3448 invokesOnlyIfUpdated := ⟨{ facts := [(runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3448_or_invokesService : Apart heldByT3448 invokesService := ⟨fun x h k => by have f := k.2.2.2.2.2.2.2.1; have g := h.1; clear h k; unfold Step.freeOfT3448 at f; grind⟩
def heldByT3448_with_noServiceForDistantLadn : Agree heldByT3448 noServiceForDistantLadn := ⟨{ facts := [(runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3448_or_restartsForEmergency : Apart heldByT3448 restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
def heldByT3525_with_heldInNonAllowedArea : Agree heldByT3525 heldInNonAllowedArea := ⟨{ facts := [(runs t3525, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseQ, false), (nbN1, false), (nonAllowedArea, true), (serviceFor caseC, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3525_or_heldNotice : Apart heldByT3525 heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem heldByT3525_or_heldStaysInCell : Apart heldByT3525 heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
def heldByT3525_with_invokesOnce : Agree heldByT3525 invokesOnce := ⟨{ facts := [(runs t3525, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseQ, false), (nbN1, false), (servicePending, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldByT3525_with_invokesOnlyIfUpdated : Agree heldByT3525 invokesOnlyIfUpdated := ⟨{ facts := [(runs t3525, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseQ, false), (nbN1, false), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3525_or_invokesService : Apart heldByT3525 invokesService := ⟨fun x h k => by have f := k.2.2.2.2.1; have g := h.1; clear h k; unfold Step.freeOfT3525 at f; grind⟩
def heldByT3525_with_noServiceForDistantLadn : Agree heldByT3525 noServiceForDistantLadn := ⟨{ facts := [(runs t3525, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseQ, false), (nbN1, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldByT3525_or_restartsForEmergency : Apart heldByT3525 restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
theorem heldInNonAllowedArea_or_heldNotice : Apart heldInNonAllowedArea heldNotice := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem heldInNonAllowedArea_or_heldStaysInCell : Apart heldInNonAllowedArea heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
def heldInNonAllowedArea_with_invokesOnce : Agree heldInNonAllowedArea invokesOnce := ⟨{ facts := [(nonAllowedArea, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseC, false), (servicePending, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
def heldInNonAllowedArea_with_invokesOnlyIfUpdated : Agree heldInNonAllowedArea invokesOnlyIfUpdated := ⟨{ facts := [(nonAllowedArea, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseC, false), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldInNonAllowedArea_or_invokesService : Apart heldInNonAllowedArea invokesService := ⟨fun x h k => by have f := k.2.2.2.2.2.2.2.2.1; have g := h.1; clear h k; unfold Step.freeOfArea at f; grind⟩
def heldInNonAllowedArea_with_noServiceForDistantLadn : Agree heldInNonAllowedArea noServiceForDistantLadn := ⟨{ facts := [(nonAllowedArea, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseC, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem heldInNonAllowedArea_or_restartsForEmergency : Apart heldInNonAllowedArea restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
theorem heldNotice_or_heldStaysInCell : Apart heldNotice heldStaysInCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem heldNotice_or_invokesOnce : Apart heldNotice invokesOnce := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem heldNotice_or_invokesOnlyIfUpdated : Apart heldNotice invokesOnlyIfUpdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem heldNotice_or_invokesService : Apart heldNotice invokesService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2.2.2.2.2⟩
theorem heldNotice_or_noServiceForDistantLadn : Apart heldNotice noServiceForDistantLadn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem heldNotice_or_restartsForEmergency : Apart heldNotice restartsForEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2.2.2⟩
theorem heldStaysInCell_or_invokesOnce : Apart heldStaysInCell invokesOnce := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem heldStaysInCell_or_invokesOnlyIfUpdated : Apart heldStaysInCell invokesOnlyIfUpdated := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem heldStaysInCell_or_invokesService : Apart heldStaysInCell invokesService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2.2.2.2⟩
theorem heldStaysInCell_or_noServiceForDistantLadn : Apart heldStaysInCell noServiceForDistantLadn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem heldStaysInCell_or_restartsForEmergency : Apart heldStaysInCell restartsForEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2.2.2⟩
theorem ignoresMobility_or_registrationMayOvertakeService : Apart ignoresMobility registrationMayOvertakeService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem ignoresUtilization_or_searchesOtherArea : Apart ignoresUtilization searchesOtherArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem ignoresUtilization_or_storesNoUnprotectedUtilization : Apart ignoresUtilization storesNoUnprotectedUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem inactiveSessionData_or_malformedStays : Apart inactiveSessionData malformedStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem inactiveSessionData_or_mayAcceptInEmergency : Apart inactiveSessionData mayAcceptInEmergency := ⟨fun x h k => by simp_all <;> grind⟩
def inactiveSessionData_with_mayDiscardData : Agree inactiveSessionData mayDiscardData := ⟨{ facts := [(asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true), (serviceCarries 0x80, true), (dataTypeIs 1, true), (noSmsf, true)], deed := discardsData, done := true }, by decide +kernel⟩
theorem inactiveSessionData_or_mayReturnData : Apart inactiveSessionData mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem inactiveSessionData_or_mayStartCommon : Apart inactiveSessionData mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem inactiveSessionData_or_networkRejects : Apart inactiveSessionData networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem inactiveSessionData_or_newRequestReplaces : Apart inactiveSessionData newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem inactiveSessionData_or_no28InArea : Apart inactiveSessionData no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem inactiveSessionData_or_noAcceptAfterLastData : Apart inactiveSessionData noAcceptAfterLastData := ⟨fun x h k => by simp_all <;> grind⟩
theorem inactiveSessionData_or_noCagCheckForFallback : Apart inactiveSessionData noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem inactiveSessionData_or_processesContainer : Apart inactiveSessionData processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem inactiveSessionData_or_providesFirst : Apart inactiveSessionData providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (providesFirst.deeds k)⟩
theorem inactiveSessionData_or_refusesPagingRestriction : Apart inactiveSessionData refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem inactiveSessionData_or_rejectsInArea : Apart inactiveSessionData rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem inactiveSessionData_or_rejectsMalformed : Apart inactiveSessionData rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem inactiveSessionData_or_releasesAfterLastData : Apart inactiveSessionData releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem inactiveSessionData_or_sameRequestContinues : Apart inactiveSessionData sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem inactiveSessionData_or_sameRequestIgnored : Apart inactiveSessionData sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem inactiveSessionData_or_serviceElsewhere : Apart inactiveSessionData serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem inactiveSessionData_or_storesPagingRestriction : Apart inactiveSessionData storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem inactiveSessionData_or_treatsAsEmergency : Apart inactiveSessionData treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionData_or_triggersFallback : Apart inactiveSessionData triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_inactiveSessionStatus : Apart inactiveSessionShown inactiveSessionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionShown_or_informsOfDropped : Apart inactiveSessionShown informsOfDropped := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionShown_or_localizedNoT3346 : Apart inactiveSessionShown localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionShown_or_localizedOtherCause : Apart inactiveSessionShown localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionShown_or_malformedCause : Apart inactiveSessionShown malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionShown_or_mayAssignT3346 : Apart inactiveSessionShown mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_mayGiveCagListToo : Apart inactiveSessionShown mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem inactiveSessionShown_or_mayGiveLowerBoundToo : Apart inactiveSessionShown mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_mayGiveT3448 : Apart inactiveSessionShown mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_mayGiveWaitRangeToo : Apart inactiveSessionShown mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_mayTellCause : Apart inactiveSessionShown mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_no76ToOthers : Apart inactiveSessionShown no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem inactiveSessionShown_or_noCauseWithoutResult : Apart inactiveSessionShown noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_noExtendedCagList : Apart inactiveSessionShown noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_noOtherEap : Apart inactiveSessionShown noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem inactiveSessionShown_or_noOtherLowerBound : Apart inactiveSessionShown noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_noOtherT3346 : Apart inactiveSessionShown noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem inactiveSessionShown_or_noT3448AfterCongestion : Apart inactiveSessionShown noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionShown_or_onlyGiveT3448 : Apart inactiveSessionShown onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionShown_or_rejectionCause : Apart inactiveSessionShown rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (rejectionCause.deeds k)⟩
theorem inactiveSessionShown_or_releasesAfterService : Apart inactiveSessionShown releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionShown_or_shouldGiveCagList : Apart inactiveSessionShown shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem inactiveSessionShown_or_waitsForConfiguration : Apart inactiveSessionShown waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem inactiveSessionStatus_or_informsOfDropped : Apart inactiveSessionStatus informsOfDropped := ⟨fun x h k => by simp_all <;> grind⟩
theorem inactiveSessionStatus_or_localizedNoT3346 : Apart inactiveSessionStatus localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionStatus_or_localizedOtherCause : Apart inactiveSessionStatus localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionStatus_or_malformedCause : Apart inactiveSessionStatus malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionStatus_or_mayAssignT3346 : Apart inactiveSessionStatus mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_mayGiveCagListToo : Apart inactiveSessionStatus mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem inactiveSessionStatus_or_mayGiveLowerBoundToo : Apart inactiveSessionStatus mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_mayGiveT3448 : Apart inactiveSessionStatus mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_mayGiveWaitRangeToo : Apart inactiveSessionStatus mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_mayTellCause : Apart inactiveSessionStatus mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_no76ToOthers : Apart inactiveSessionStatus no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem inactiveSessionStatus_or_noCauseWithoutResult : Apart inactiveSessionStatus noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_noExtendedCagList : Apart inactiveSessionStatus noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_noOtherEap : Apart inactiveSessionStatus noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem inactiveSessionStatus_or_noOtherLowerBound : Apart inactiveSessionStatus noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_noOtherT3346 : Apart inactiveSessionStatus noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem inactiveSessionStatus_or_noT3448AfterCongestion : Apart inactiveSessionStatus noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionStatus_or_onlyGiveT3448 : Apart inactiveSessionStatus onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem inactiveSessionStatus_or_rejectionCause : Apart inactiveSessionStatus rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (rejectionCause.deeds k)⟩
theorem inactiveSessionStatus_or_releasesAfterService : Apart inactiveSessionStatus releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem inactiveSessionStatus_or_shouldGiveCagList : Apart inactiveSessionStatus shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem inactiveSessionStatus_or_waitsForConfiguration : Apart inactiveSessionStatus waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem includesSessionStatus_or_notTooManyInNb : Apart includesSessionStatus notTooManyInNb := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem includesSessionStatus_or_restrictsInNonAllowedArea : Apart includesSessionStatus restrictsInNonAllowedArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem includesSessionStatus_or_startsProcedure : Apart includesSessionStatus startsProcedure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem informsOfDropped_or_localizedNoT3346 : Apart informsOfDropped localizedNoT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem informsOfDropped_or_localizedOtherCause : Apart informsOfDropped localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem informsOfDropped_or_malformedCause : Apart informsOfDropped malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem informsOfDropped_or_mayAssignT3346 : Apart informsOfDropped mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_mayGiveCagListToo : Apart informsOfDropped mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem informsOfDropped_or_mayGiveLowerBoundToo : Apart informsOfDropped mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_mayGiveT3448 : Apart informsOfDropped mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_mayGiveWaitRangeToo : Apart informsOfDropped mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_mayTellCause : Apart informsOfDropped mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_no76ToOthers : Apart informsOfDropped no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem informsOfDropped_or_noCauseWithoutResult : Apart informsOfDropped noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_noExtendedCagList : Apart informsOfDropped noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_noOtherEap : Apart informsOfDropped noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem informsOfDropped_or_noOtherLowerBound : Apart informsOfDropped noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_noOtherT3346 : Apart informsOfDropped noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem informsOfDropped_or_noT3448AfterCongestion : Apart informsOfDropped noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem informsOfDropped_or_onlyGiveT3448 : Apart informsOfDropped onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem informsOfDropped_or_rejectionCause : Apart informsOfDropped rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (rejectionCause.deeds k)⟩
theorem informsOfDropped_or_releasesAfterService : Apart informsOfDropped releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem informsOfDropped_or_shouldGiveCagList : Apart informsOfDropped shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem informsOfDropped_or_waitsForConfiguration : Apart informsOfDropped waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem initiatesAgain_or_updateResetsCounter : Apart initiatesAgain updateResetsCounter := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem invalidCounters_or_onboardingCounter : Apart invalidCounters onboardingCounter := ⟨fun x h k => by simp_all <;> grind⟩
def invokesOnce_with_invokesOnlyIfUpdated : Agree invokesOnce invokesOnlyIfUpdated := ⟨{ facts := [(servicePending, true), (serviceFor caseH, false), (forEmergency, false), (updated, false)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem invokesOnce_or_invokesService : Apart invokesOnce invokesService := ⟨fun x h k => by simp_all <;> grind⟩
def invokesOnce_with_noServiceForDistantLadn : Agree invokesOnce noServiceForDistantLadn := ⟨{ facts := [(servicePending, true), (serviceFor caseH, false), (forEmergency, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem invokesOnce_or_restartsForEmergency : Apart invokesOnce restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
theorem invokesOnlyIfUpdated_or_invokesService : Apart invokesOnlyIfUpdated invokesService := ⟨fun x h k => by simp_all <;> grind⟩
def invokesOnlyIfUpdated_with_noServiceForDistantLadn : Agree invokesOnlyIfUpdated noServiceForDistantLadn := ⟨{ facts := [(updated, false), (dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }, by decide +kernel⟩
theorem invokesOnlyIfUpdated_or_restartsForEmergency : Apart invokesOnlyIfUpdated restartsForEmergency := ⟨fun x h k => by simp_all⟩
theorem invokesService_or_noServiceForDistantLadn : Apart invokesService noServiceForDistantLadn := ⟨fun x h k => by have f := h.2.2.2.2.2.2.2.2.2.1; have g := k.1; clear h k; unfold Step.askable at f; grind⟩
theorem invokesService_or_restartsForEmergency : Apart invokesService restartsForEmergency := ⟨fun x h k => by simp_all <;> grind⟩
def keepsEmergencySession_with_keepsNon3gppSessions : Agree keepsEmergencySession keepsNon3gppSessions := ⟨{ facts := [(asksControlPlane, false), (hasEmergency, true), (cellNotAllowed, true), (taNotAllowed, false), (sessionOn .non, true), (sessionOn .gpp, false), (over .gpp, true), (emergencySession, true), (requestInactive, false)], deed := asksSmfRelease, done := false }, by decide +kernel⟩
theorem keepsEmergencySession_or_networkMovesSession : Apart keepsEmergencySession networkMovesSession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem keepsEmergencySession_or_reactivationImpossible : Apart keepsEmergencySession reactivationImpossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsEmergencySession_or_reactivationNotPossible : Apart keepsEmergencySession reactivationNotPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsEmergencySession_or_reactivationPossible : Apart keepsEmergencySession reactivationPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem keepsEmergencySession_or_requestFreesUserPlane : Apart keepsEmergencySession requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem keepsEmergencySession_or_requestKeepsSessions : Apart keepsEmergencySession requestKeepsSessions := ⟨fun x h k => by simp_all⟩
theorem keepsEmergencySession_or_requestReleasesSessions : Apart keepsEmergencySession requestReleasesSessions := ⟨fun x h k => by simp_all <;> grind⟩
theorem keepsEmergencySession_or_restoresUserPlanes : Apart keepsEmergencySession restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsEmergencySession_or_smfRemovesFromMulticast : Apart keepsEmergencySession smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsEmergencySession_or_tellsLadnPresence : Apart keepsEmergencySession tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem keepsEmergencySession_or_tooManyUserPlanes : Apart keepsEmergencySession tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem keepsNon3gppSessions_or_networkMovesSession : Apart keepsNon3gppSessions networkMovesSession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2⟩
theorem keepsNon3gppSessions_or_reactivationImpossible : Apart keepsNon3gppSessions reactivationImpossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsNon3gppSessions_or_reactivationNotPossible : Apart keepsNon3gppSessions reactivationNotPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsNon3gppSessions_or_reactivationPossible : Apart keepsNon3gppSessions reactivationPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem keepsNon3gppSessions_or_requestFreesUserPlane : Apart keepsNon3gppSessions requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem keepsNon3gppSessions_or_requestKeepsSessions : Apart keepsNon3gppSessions requestKeepsSessions := ⟨fun x h k => by simp_all⟩
theorem keepsNon3gppSessions_or_requestReleasesSessions : Apart keepsNon3gppSessions requestReleasesSessions := ⟨fun x h k => by simp_all <;> grind⟩
theorem keepsNon3gppSessions_or_restoresUserPlanes : Apart keepsNon3gppSessions restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsNon3gppSessions_or_smfRemovesFromMulticast : Apart keepsNon3gppSessions smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem keepsNon3gppSessions_or_tellsLadnPresence : Apart keepsNon3gppSessions tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2⟩
theorem keepsNon3gppSessions_or_tooManyUserPlanes : Apart keepsNon3gppSessions tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2.2 k.2.2.2⟩
theorem leavesDisasterRoaming_or_switchOffDuringService : Apart leavesDisasterRoaming switchOffDuringService := ⟨fun x h k => by have r := h.1.symm.trans k.1; revert r; decide⟩
theorem leavesForSteering_or_switchOffDuringService : Apart leavesForSteering switchOffDuringService := ⟨fun x h k => by have r := h.1.symm.trans k.1; revert r; decide⟩
theorem leavesOnboarding_or_switchOffDuringService : Apart leavesOnboarding switchOffDuringService := ⟨fun x h k => by have r := h.1.symm.trans k.1; revert r; decide⟩
theorem leavesWhenDisasterRoamingDisabled_or_switchOffDuringService : Apart leavesWhenDisasterRoamingDisabled switchOffDuringService := ⟨fun x h k => by have r := h.1.symm.trans k.1; revert r; decide⟩
theorem localizedNoT3346_or_localizedOtherCause : Apart localizedNoT3346 localizedOtherCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem localizedNoT3346_or_malformedCause : Apart localizedNoT3346 malformedCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem localizedNoT3346_or_mayAssignT3346 : Apart localizedNoT3346 mayAssignT3346 := ⟨fun x h k => by simp_all⟩
theorem localizedNoT3346_or_mayGiveCagListToo : Apart localizedNoT3346 mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem localizedNoT3346_or_mayGiveLowerBoundToo : Apart localizedNoT3346 mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedNoT3346_or_mayGiveT3448 : Apart localizedNoT3346 mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedNoT3346_or_mayGiveWaitRangeToo : Apart localizedNoT3346 mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedNoT3346_or_mayTellCause : Apart localizedNoT3346 mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedNoT3346_or_no76ToOthers : Apart localizedNoT3346 no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem localizedNoT3346_or_noCauseWithoutResult : Apart localizedNoT3346 noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedNoT3346_or_noExtendedCagList : Apart localizedNoT3346 noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedNoT3346_or_noOtherEap : Apart localizedNoT3346 noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem localizedNoT3346_or_noOtherLowerBound : Apart localizedNoT3346 noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
def localizedNoT3346_with_noOtherT3346 : Agree localizedNoT3346 noOtherT3346 := ⟨{ facts := [(serviceRefused, true), (rejectedBecause localizedCongestion, true), (congestionControl, false)], deed := includes 0x5f, done := false }, by decide +kernel⟩
theorem localizedNoT3346_or_noT3448AfterCongestion : Apart localizedNoT3346 noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem localizedNoT3346_or_onlyGiveT3448 : Apart localizedNoT3346 onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedNoT3346_or_rejectionCause : Apart localizedNoT3346 rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (rejectionCause.deeds k)⟩
theorem localizedNoT3346_or_releasesAfterService : Apart localizedNoT3346 releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem localizedNoT3346_or_shouldGiveCagList : Apart localizedNoT3346 shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem localizedNoT3346_or_waitsForConfiguration : Apart localizedNoT3346 waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem localizedOtherCause_or_malformedCause : Apart localizedOtherCause malformedCause := ⟨fun x h k => by simp_all⟩
theorem localizedOtherCause_or_mayAssignT3346 : Apart localizedOtherCause mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_mayGiveCagListToo : Apart localizedOtherCause mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem localizedOtherCause_or_mayGiveLowerBoundToo : Apart localizedOtherCause mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_mayGiveT3448 : Apart localizedOtherCause mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_mayGiveWaitRangeToo : Apart localizedOtherCause mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_mayTellCause : Apart localizedOtherCause mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_no76ToOthers : Apart localizedOtherCause no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem localizedOtherCause_or_noCauseWithoutResult : Apart localizedOtherCause noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_noExtendedCagList : Apart localizedOtherCause noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_noOtherEap : Apart localizedOtherCause noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem localizedOtherCause_or_noOtherLowerBound : Apart localizedOtherCause noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_noOtherT3346 : Apart localizedOtherCause noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem localizedOtherCause_or_noT3448AfterCongestion : Apart localizedOtherCause noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem localizedOtherCause_or_onlyGiveT3448 : Apart localizedOtherCause onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem localizedOtherCause_or_rejectionCause : Apart localizedOtherCause rejectionCause := ⟨fun x h k => by rcases k.2.2 with ⟨p, m, e, w, _⟩ | ⟨e, _⟩ | ⟨e, _, s⟩ | ⟨e, _⟩ <;> first | (simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (exact Step.notBoth (by decide +kernel) (.inl (List.mem_singleton.mpr e)) h.2.2.2.2) | grind) | (exact Step.notBoth (by decide +kernel) (.inl (List.mem_singleton.mpr e)) h.2.2.2.2) | grind⟩
theorem localizedOtherCause_or_releasesAfterService : Apart localizedOtherCause releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem localizedOtherCause_or_shouldGiveCagList : Apart localizedOtherCause shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem localizedOtherCause_or_waitsForConfiguration : Apart localizedOtherCause waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem localizedServicesEnd_or_localizedServicesState : Apart localizedServicesEnd localizedServicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.2.2.1 h.2.2.2.2.2⟩
theorem lossAborts_or_lossMayRetry : Apart lossAborts lossMayRetry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem lossAborts_or_lossRetriesFive : Apart lossAborts lossRetriesFive := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem lossMayRetry_or_lossRetriesFive : Apart lossMayRetry lossRetriesFive := ⟨fun x h k => by simp_all <;> grind⟩
theorem malformedCause_or_mayAssignT3346 : Apart malformedCause mayAssignT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_mayGiveCagListToo : Apart malformedCause mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem malformedCause_or_mayGiveLowerBoundToo : Apart malformedCause mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_mayGiveT3448 : Apart malformedCause mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_mayGiveWaitRangeToo : Apart malformedCause mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_mayTellCause : Apart malformedCause mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_no76ToOthers : Apart malformedCause no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem malformedCause_or_noCauseWithoutResult : Apart malformedCause noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_noExtendedCagList : Apart malformedCause noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_noOtherEap : Apart malformedCause noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem malformedCause_or_noOtherLowerBound : Apart malformedCause noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_noOtherT3346 : Apart malformedCause noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem malformedCause_or_noT3448AfterCongestion : Apart malformedCause noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem malformedCause_or_onlyGiveT3448 : Apart malformedCause onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem malformedCause_or_rejectionCause : Apart malformedCause rejectionCause := ⟨fun x h k => by simp_all⟩
theorem malformedCause_or_releasesAfterService : Apart malformedCause releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem malformedCause_or_shouldGiveCagList : Apart malformedCause shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem malformedCause_or_waitsForConfiguration : Apart malformedCause waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem malformedStays_or_mayAcceptInEmergency : Apart malformedStays mayAcceptInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem malformedStays_or_mayDiscardData : Apart malformedStays mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem malformedStays_or_mayReturnData : Apart malformedStays mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem malformedStays_or_mayStartCommon : Apart malformedStays mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem malformedStays_or_networkRejects : Apart malformedStays networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem malformedStays_or_newRequestReplaces : Apart malformedStays newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem malformedStays_or_no28InArea : Apart malformedStays no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem malformedStays_or_noAcceptAfterLastData : Apart malformedStays noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem malformedStays_or_noCagCheckForFallback : Apart malformedStays noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem malformedStays_or_processesContainer : Apart malformedStays processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem malformedStays_or_providesFirst : Apart malformedStays providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (providesFirst.deeds k)⟩
theorem malformedStays_or_refusesPagingRestriction : Apart malformedStays refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem malformedStays_or_rejectsInArea : Apart malformedStays rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem malformedStays_or_rejectsMalformed : Apart malformedStays rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem malformedStays_or_releasesAfterLastData : Apart malformedStays releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem malformedStays_or_sameRequestContinues : Apart malformedStays sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem malformedStays_or_sameRequestIgnored : Apart malformedStays sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem malformedStays_or_serviceElsewhere : Apart malformedStays serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem malformedStays_or_storesPagingRestriction : Apart malformedStays storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem malformedStays_or_treatsAsEmergency : Apart malformedStays treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem malformedStays_or_triggersFallback : Apart malformedStays triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem mayAcceptInEmergency_or_mayDiscardData : Apart mayAcceptInEmergency mayDiscardData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayAcceptInEmergency_or_mayReturnData : Apart mayAcceptInEmergency mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayAcceptInEmergency_or_mayStartCommon : Apart mayAcceptInEmergency mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem mayAcceptInEmergency_or_networkRejects : Apart mayAcceptInEmergency networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayAcceptInEmergency_or_newRequestReplaces : Apart mayAcceptInEmergency newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayAcceptInEmergency_or_no28InArea : Apart mayAcceptInEmergency no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayAcceptInEmergency_or_noAcceptAfterLastData : Apart mayAcceptInEmergency noAcceptAfterLastData := ⟨fun x h k => by simp_all <;> grind⟩
theorem mayAcceptInEmergency_or_noCagCheckForFallback : Apart mayAcceptInEmergency noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayAcceptInEmergency_or_processesContainer : Apart mayAcceptInEmergency processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayAcceptInEmergency_or_providesFirst : Apart mayAcceptInEmergency providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (providesFirst.deeds k)⟩
theorem mayAcceptInEmergency_or_refusesPagingRestriction : Apart mayAcceptInEmergency refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayAcceptInEmergency_or_rejectsInArea : Apart mayAcceptInEmergency rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem mayAcceptInEmergency_or_rejectsMalformed : Apart mayAcceptInEmergency rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayAcceptInEmergency_or_releasesAfterLastData : Apart mayAcceptInEmergency releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayAcceptInEmergency_or_sameRequestContinues : Apart mayAcceptInEmergency sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayAcceptInEmergency_or_sameRequestIgnored : Apart mayAcceptInEmergency sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayAcceptInEmergency_or_serviceElsewhere : Apart mayAcceptInEmergency serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayAcceptInEmergency_or_storesPagingRestriction : Apart mayAcceptInEmergency storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayAcceptInEmergency_or_treatsAsEmergency : Apart mayAcceptInEmergency treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mayAcceptInEmergency_or_triggersFallback : Apart mayAcceptInEmergency triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayAskForMulticast_or_notOutsideLadn : Apart mayAskForMulticast notOutsideLadn := ⟨fun x h k => by simp_all⟩
theorem mayAskForMulticast_or_notOutsideTheSlice : Apart mayAskForMulticast notOutsideTheSlice := ⟨fun x h k => by simp_all⟩
theorem mayAskForMulticast_or_statusOfActiveSessions : Apart mayAskForMulticast statusOfActiveSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem mayAskForMulticast_or_statusOfOtherSessions : Apart mayAskForMulticast statusOfOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem mayAskReleaseToo_or_noOtherRequestTypeInM : Apart mayAskReleaseToo noOtherRequestTypeInM := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem mayAssignT3346_or_mayGiveCagListToo : Apart mayAssignT3346 mayGiveCagListToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayAssignT3346_or_mayGiveLowerBoundToo : Apart mayAssignT3346 mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_mayGiveT3448 : Apart mayAssignT3346 mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_mayGiveWaitRangeToo : Apart mayAssignT3346 mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_mayTellCause : Apart mayAssignT3346 mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_no76ToOthers : Apart mayAssignT3346 no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayAssignT3346_or_noCauseWithoutResult : Apart mayAssignT3346 noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_noExtendedCagList : Apart mayAssignT3346 noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_noOtherEap : Apart mayAssignT3346 noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem mayAssignT3346_or_noOtherLowerBound : Apart mayAssignT3346 noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_noOtherT3346 : Apart mayAssignT3346 noOtherT3346 := ⟨fun x h k => by simp_all <;> grind⟩
theorem mayAssignT3346_or_noT3448AfterCongestion : Apart mayAssignT3346 noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayAssignT3346_or_onlyGiveT3448 : Apart mayAssignT3346 onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayAssignT3346_or_rejectionCause : Apart mayAssignT3346 rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem mayAssignT3346_or_releasesAfterService : Apart mayAssignT3346 releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayAssignT3346_or_shouldGiveCagList : Apart mayAssignT3346 shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem mayAssignT3346_or_waitsForConfiguration : Apart mayAssignT3346 waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
def mayDeregisterDuringT3346_with_switchOffDuringService : Agree mayDeregisterDuringT3346 switchOffDuringService := ⟨{ facts := [(runs t3346, true), (registered .gpp, true), (servicePending, true)], reason := switchOff, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem mayDiscardData_or_mayReturnData : Apart mayDiscardData mayReturnData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayDiscardData_or_mayStartCommon : Apart mayDiscardData mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem mayDiscardData_or_networkRejects : Apart mayDiscardData networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayDiscardData_or_newRequestReplaces : Apart mayDiscardData newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayDiscardData_or_no28InArea : Apart mayDiscardData no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayDiscardData_or_noAcceptAfterLastData : Apart mayDiscardData noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem mayDiscardData_or_noCagCheckForFallback : Apart mayDiscardData noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayDiscardData_or_processesContainer : Apart mayDiscardData processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayDiscardData_or_providesFirst : Apart mayDiscardData providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (providesFirst.deeds k)⟩
theorem mayDiscardData_or_refusesPagingRestriction : Apart mayDiscardData refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayDiscardData_or_rejectsInArea : Apart mayDiscardData rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem mayDiscardData_or_rejectsMalformed : Apart mayDiscardData rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayDiscardData_or_releasesAfterLastData : Apart mayDiscardData releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayDiscardData_or_sameRequestContinues : Apart mayDiscardData sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayDiscardData_or_sameRequestIgnored : Apart mayDiscardData sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayDiscardData_or_serviceElsewhere : Apart mayDiscardData serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayDiscardData_or_storesPagingRestriction : Apart mayDiscardData storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayDiscardData_or_treatsAsEmergency : Apart mayDiscardData treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mayDiscardData_or_triggersFallback : Apart mayDiscardData triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_mayGiveLowerBoundToo : Apart mayGiveCagListToo mayGiveLowerBoundToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_mayGiveT3448 : Apart mayGiveCagListToo mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_mayGiveWaitRangeToo : Apart mayGiveCagListToo mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_mayTellCause : Apart mayGiveCagListToo mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_no76ToOthers : Apart mayGiveCagListToo no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayGiveCagListToo_or_noCauseWithoutResult : Apart mayGiveCagListToo noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_noExtendedCagList : Apart mayGiveCagListToo noExtendedCagList := ⟨fun x h k => by have d := Step.sole (d := includes 0x71) (by decide +kernel) h.2.2.2 k.2.2; rcases h.2.2.1 with e | e <;> first | (exact e d) | (simp_all; done) | grind⟩
theorem mayGiveCagListToo_or_noOtherEap : Apart mayGiveCagListToo noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayGiveCagListToo_or_noOtherLowerBound : Apart mayGiveCagListToo noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_noOtherT3346 : Apart mayGiveCagListToo noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayGiveCagListToo_or_noT3448AfterCongestion : Apart mayGiveCagListToo noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mayGiveCagListToo_or_onlyGiveT3448 : Apart mayGiveCagListToo onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayGiveCagListToo_or_rejectionCause : Apart mayGiveCagListToo rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (rejectionCause.deeds k)⟩
theorem mayGiveCagListToo_or_releasesAfterService : Apart mayGiveCagListToo releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mayGiveCagListToo_or_shouldGiveCagList : Apart mayGiveCagListToo shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem mayGiveCagListToo_or_waitsForConfiguration : Apart mayGiveCagListToo waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayGiveLowerBoundToo_or_mayGiveT3448 : Apart mayGiveLowerBoundToo mayGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveLowerBoundToo_or_mayGiveWaitRangeToo : Apart mayGiveLowerBoundToo mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveLowerBoundToo_or_mayTellCause : Apart mayGiveLowerBoundToo mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveLowerBoundToo_or_no76ToOthers : Apart mayGiveLowerBoundToo no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveLowerBoundToo_or_noCauseWithoutResult : Apart mayGiveLowerBoundToo noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveLowerBoundToo_or_noExtendedCagList : Apart mayGiveLowerBoundToo noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveLowerBoundToo_or_noOtherEap : Apart mayGiveLowerBoundToo noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem mayGiveLowerBoundToo_or_noOtherLowerBound : Apart mayGiveLowerBoundToo noOtherLowerBound := ⟨fun x h k => by simp_all⟩
theorem mayGiveLowerBoundToo_or_noOtherT3346 : Apart mayGiveLowerBoundToo noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveLowerBoundToo_or_noT3448AfterCongestion : Apart mayGiveLowerBoundToo noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayGiveLowerBoundToo_or_onlyGiveT3448 : Apart mayGiveLowerBoundToo onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveLowerBoundToo_or_rejectionCause : Apart mayGiveLowerBoundToo rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem mayGiveLowerBoundToo_or_releasesAfterService : Apart mayGiveLowerBoundToo releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayGiveLowerBoundToo_or_shouldGiveCagList : Apart mayGiveLowerBoundToo shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem mayGiveLowerBoundToo_or_waitsForConfiguration : Apart mayGiveLowerBoundToo waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveT3448_or_mayGiveWaitRangeToo : Apart mayGiveT3448 mayGiveWaitRangeToo := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveT3448_or_mayTellCause : Apart mayGiveT3448 mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveT3448_or_no76ToOthers : Apart mayGiveT3448 no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveT3448_or_noCauseWithoutResult : Apart mayGiveT3448 noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveT3448_or_noExtendedCagList : Apart mayGiveT3448 noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveT3448_or_noOtherEap : Apart mayGiveT3448 noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem mayGiveT3448_or_noOtherLowerBound : Apart mayGiveT3448 noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveT3448_or_noOtherT3346 : Apart mayGiveT3448 noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveT3448_or_noT3448AfterCongestion : Apart mayGiveT3448 noT3448AfterCongestion := ⟨fun x h k => by simp_all⟩
theorem mayGiveT3448_or_onlyGiveT3448 : Apart mayGiveT3448 onlyGiveT3448 := ⟨fun x h k => by simp_all <;> grind⟩
theorem mayGiveT3448_or_rejectionCause : Apart mayGiveT3448 rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem mayGiveT3448_or_releasesAfterService : Apart mayGiveT3448 releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayGiveT3448_or_shouldGiveCagList : Apart mayGiveT3448 shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem mayGiveT3448_or_waitsForConfiguration : Apart mayGiveT3448 waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveWaitRangeToo_or_mayTellCause : Apart mayGiveWaitRangeToo mayTellCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveWaitRangeToo_or_no76ToOthers : Apart mayGiveWaitRangeToo no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveWaitRangeToo_or_noCauseWithoutResult : Apart mayGiveWaitRangeToo noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveWaitRangeToo_or_noExtendedCagList : Apart mayGiveWaitRangeToo noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveWaitRangeToo_or_noOtherEap : Apart mayGiveWaitRangeToo noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem mayGiveWaitRangeToo_or_noOtherLowerBound : Apart mayGiveWaitRangeToo noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveWaitRangeToo_or_noOtherT3346 : Apart mayGiveWaitRangeToo noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayGiveWaitRangeToo_or_noT3448AfterCongestion : Apart mayGiveWaitRangeToo noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayGiveWaitRangeToo_or_onlyGiveT3448 : Apart mayGiveWaitRangeToo onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayGiveWaitRangeToo_or_rejectionCause : Apart mayGiveWaitRangeToo rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem mayGiveWaitRangeToo_or_releasesAfterService : Apart mayGiveWaitRangeToo releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayGiveWaitRangeToo_or_shouldGiveCagList : Apart mayGiveWaitRangeToo shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem mayGiveWaitRangeToo_or_waitsForConfiguration : Apart mayGiveWaitRangeToo waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayIncludeSessionStatus_or_notTooManyInNb : Apart mayIncludeSessionStatus notTooManyInNb := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem mayIncludeSessionStatus_or_restrictsInNonAllowedArea : Apart mayIncludeSessionStatus restrictsInNonAllowedArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem mayIncludeSessionStatus_or_startsProcedure : Apart mayIncludeSessionStatus startsProcedure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem mayRegainNormalServices_or_switchOffDuringService : Apart mayRegainNormalServices switchOffDuringService := ⟨fun x h k => by have r := h.1.symm.trans k.1; revert r; decide⟩
theorem mayReturnData_or_mayStartCommon : Apart mayReturnData mayStartCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem mayReturnData_or_networkRejects : Apart mayReturnData networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayReturnData_or_newRequestReplaces : Apart mayReturnData newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayReturnData_or_no28InArea : Apart mayReturnData no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayReturnData_or_noAcceptAfterLastData : Apart mayReturnData noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem mayReturnData_or_noCagCheckForFallback : Apart mayReturnData noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayReturnData_or_processesContainer : Apart mayReturnData processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayReturnData_or_providesFirst : Apart mayReturnData providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (providesFirst.deeds k)⟩
theorem mayReturnData_or_refusesPagingRestriction : Apart mayReturnData refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayReturnData_or_rejectsInArea : Apart mayReturnData rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem mayReturnData_or_rejectsMalformed : Apart mayReturnData rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayReturnData_or_releasesAfterLastData : Apart mayReturnData releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayReturnData_or_sameRequestContinues : Apart mayReturnData sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayReturnData_or_sameRequestIgnored : Apart mayReturnData sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayReturnData_or_serviceElsewhere : Apart mayReturnData serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayReturnData_or_storesPagingRestriction : Apart mayReturnData storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayReturnData_or_treatsAsEmergency : Apart mayReturnData treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mayReturnData_or_triggersFallback : Apart mayReturnData triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mayStartCommon_or_networkRejects : Apart mayStartCommon networkRejects := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem mayStartCommon_or_newRequestReplaces : Apart mayStartCommon newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem mayStartCommon_or_no28InArea : Apart mayStartCommon no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2⟩
theorem mayStartCommon_or_noAcceptAfterLastData : Apart mayStartCommon noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2.2.2⟩
theorem mayStartCommon_or_noCagCheckForFallback : Apart mayStartCommon noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem mayStartCommon_or_processesContainer : Apart mayStartCommon processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem mayStartCommon_or_providesFirst : Apart mayStartCommon providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h (providesFirst.deeds k)⟩
theorem mayStartCommon_or_refusesPagingRestriction : Apart mayStartCommon refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2⟩
theorem mayStartCommon_or_rejectsInArea : Apart mayStartCommon rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2.2.2⟩
theorem mayStartCommon_or_rejectsMalformed : Apart mayStartCommon rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem mayStartCommon_or_releasesAfterLastData : Apart mayStartCommon releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2⟩
theorem mayStartCommon_or_sameRequestContinues : Apart mayStartCommon sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem mayStartCommon_or_sameRequestIgnored : Apart mayStartCommon sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem mayStartCommon_or_serviceElsewhere : Apart mayStartCommon serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem mayStartCommon_or_storesPagingRestriction : Apart mayStartCommon storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2⟩
theorem mayStartCommon_or_treatsAsEmergency : Apart mayStartCommon treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2.2⟩
theorem mayStartCommon_or_triggersFallback : Apart mayStartCommon triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem mayTellCause_or_no76ToOthers : Apart mayTellCause no76ToOthers := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayTellCause_or_noCauseWithoutResult : Apart mayTellCause noCauseWithoutResult := ⟨fun x h k => by simp_all <;> grind⟩
theorem mayTellCause_or_noExtendedCagList : Apart mayTellCause noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayTellCause_or_noOtherEap : Apart mayTellCause noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem mayTellCause_or_noOtherLowerBound : Apart mayTellCause noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayTellCause_or_noOtherT3346 : Apart mayTellCause noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayTellCause_or_noT3448AfterCongestion : Apart mayTellCause noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayTellCause_or_onlyGiveT3448 : Apart mayTellCause onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayTellCause_or_rejectionCause : Apart mayTellCause rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem mayTellCause_or_releasesAfterService : Apart mayTellCause releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mayTellCause_or_shouldGiveCagList : Apart mayTellCause shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem mayTellCause_or_waitsForConfiguration : Apart mayTellCause waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mayTellOutsideArea_or_tellsFailure : Apart mayTellOutsideArea tellsFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mayTellOutsideArea_or_tellsSuccess : Apart mayTellOutsideArea tellsSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
def mayTellOutsideArea_with_tellsWhyFailed : Agree mayTellOutsideArea tellsWhyFailed := ⟨{ facts := [(serviceRefused, false), (userPlaneFailed, true), (failsBecause outsideAos, true), (failsBecause nsacUnavailable, true), (asksControlPlane, false)], deed := setsErrorCause 69, done := true }, by decide +kernel⟩
theorem mayTryAgainWithHighPriority_or_restrictedArea : Apart mayTryAgainWithHighPriority restrictedArea := ⟨fun x h k => by have d := Step.sole (d := mobility (comesToSend registrationRequestName)) (by decide +kernel) h.2.2 k.2.2.2; rcases k.2.2.1 with e | e <;> first | (exact e d) | (simp_all; done) | grind⟩
theorem memorizesNoProtected_or_memorizesTai : Apart memorizesNoProtected memorizesTai := ⟨fun x h k => by simp_all <;> grind⟩
theorem networkAcceptContent_or_serviceAcceptDirection : Apart networkAcceptContent serviceAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceAcceptMandatory : Apart networkAcceptContent serviceAcceptMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceAcceptOptional : Apart networkAcceptContent serviceAcceptOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceRejectDirection : Apart networkAcceptContent serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceRejectMandatory : Apart networkAcceptContent serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceRejectOptional : Apart networkAcceptContent serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceRequestDirection : Apart networkAcceptContent serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceRequestMandatory : Apart networkAcceptContent serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_serviceRequestOptional : Apart networkAcceptContent serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceAcceptDirection : Apart networkAcceptDirection serviceAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceAcceptMandatory : Apart networkAcceptDirection serviceAcceptMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceAcceptOptional : Apart networkAcceptDirection serviceAcceptOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceRejectDirection : Apart networkAcceptDirection serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceRejectMandatory : Apart networkAcceptDirection serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceRejectOptional : Apart networkAcceptDirection serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceRequestDirection : Apart networkAcceptDirection serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceRequestMandatory : Apart networkAcceptDirection serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_serviceRequestOptional : Apart networkAcceptDirection serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkLosesLowerLayer_or_networkLosesUe : Apart networkLosesLowerLayer networkLosesUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem networkMovesSession_or_reactivationImpossible : Apart networkMovesSession reactivationImpossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem networkMovesSession_or_reactivationNotPossible : Apart networkMovesSession reactivationNotPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem networkMovesSession_or_reactivationPossible : Apart networkMovesSession reactivationPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem networkMovesSession_or_requestFreesUserPlane : Apart networkMovesSession requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem networkMovesSession_or_requestKeepsSessions : Apart networkMovesSession requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem networkMovesSession_or_requestReleasesSessions : Apart networkMovesSession requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem networkMovesSession_or_restoresUserPlanes : Apart networkMovesSession restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem networkMovesSession_or_smfRemovesFromMulticast : Apart networkMovesSession smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem networkMovesSession_or_tellsLadnPresence : Apart networkMovesSession tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem networkMovesSession_or_tooManyUserPlanes : Apart networkMovesSession tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem networkRejects_or_newRequestReplaces : Apart networkRejects newRequestReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem networkRejects_or_no28InArea : Apart networkRejects no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem networkRejects_or_noAcceptAfterLastData : Apart networkRejects noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem networkRejects_or_noCagCheckForFallback : Apart networkRejects noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem networkRejects_or_processesContainer : Apart networkRejects processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem networkRejects_or_providesFirst : Apart networkRejects providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (providesFirst.deeds k)⟩
theorem networkRejects_or_refusesPagingRestriction : Apart networkRejects refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem networkRejects_or_rejectsInArea : Apart networkRejects rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
def networkRejects_with_rejectsMalformed : Agree networkRejects rejectsMalformed := ⟨{ facts := [(cannotAccept, true), (malformed, true)], deed := comesToSend serviceRejectName, done := true }, by decide +kernel⟩
theorem networkRejects_or_releasesAfterLastData : Apart networkRejects releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem networkRejects_or_sameRequestContinues : Apart networkRejects sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem networkRejects_or_sameRequestIgnored : Apart networkRejects sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem networkRejects_or_serviceElsewhere : Apart networkRejects serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem networkRejects_or_storesPagingRestriction : Apart networkRejects storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem networkRejects_or_treatsAsEmergency : Apart networkRejects treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem networkRejects_or_triggersFallback : Apart networkRejects triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem networkRequestDirection_or_serviceAcceptDirection : Apart networkRequestDirection serviceAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceAcceptMandatory : Apart networkRequestDirection serviceAcceptMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceAcceptOptional : Apart networkRequestDirection serviceAcceptOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceRejectDirection : Apart networkRequestDirection serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceRejectMandatory : Apart networkRequestDirection serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceRejectOptional : Apart networkRequestDirection serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceRequestDirection : Apart networkRequestDirection serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceRequestMandatory : Apart networkRequestDirection serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_serviceRequestOptional : Apart networkRequestDirection serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceAcceptDirection : Apart networkRequestMandatory serviceAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceAcceptMandatory : Apart networkRequestMandatory serviceAcceptMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceAcceptOptional : Apart networkRequestMandatory serviceAcceptOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceRejectDirection : Apart networkRequestMandatory serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceRejectMandatory : Apart networkRequestMandatory serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceRejectOptional : Apart networkRequestMandatory serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceRequestDirection : Apart networkRequestMandatory serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceRequestMandatory : Apart networkRequestMandatory serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_serviceRequestOptional : Apart networkRequestMandatory serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceAcceptDirection : Apart networkRequestOptional serviceAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceAcceptMandatory : Apart networkRequestOptional serviceAcceptMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceAcceptOptional : Apart networkRequestOptional serviceAcceptOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceRejectDirection : Apart networkRequestOptional serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceRejectMandatory : Apart networkRequestOptional serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceRejectOptional : Apart networkRequestOptional serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceRequestDirection : Apart networkRequestOptional serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceRequestMandatory : Apart networkRequestOptional serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_serviceRequestOptional : Apart networkRequestOptional serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem newRequestReplaces_or_no28InArea : Apart newRequestReplaces no28InArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem newRequestReplaces_or_noAcceptAfterLastData : Apart newRequestReplaces noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem newRequestReplaces_or_noCagCheckForFallback : Apart newRequestReplaces noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem newRequestReplaces_or_processesContainer : Apart newRequestReplaces processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem newRequestReplaces_or_providesFirst : Apart newRequestReplaces providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (providesFirst.deeds k)⟩
theorem newRequestReplaces_or_refusesPagingRestriction : Apart newRequestReplaces refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem newRequestReplaces_or_rejectsInArea : Apart newRequestReplaces rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem newRequestReplaces_or_rejectsMalformed : Apart newRequestReplaces rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem newRequestReplaces_or_releasesAfterLastData : Apart newRequestReplaces releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem newRequestReplaces_or_sameRequestContinues : Apart newRequestReplaces sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem newRequestReplaces_or_sameRequestIgnored : Apart newRequestReplaces sameRequestIgnored := ⟨fun x h k => by simp_all <;> grind⟩
theorem newRequestReplaces_or_serviceElsewhere : Apart newRequestReplaces serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem newRequestReplaces_or_storesPagingRestriction : Apart newRequestReplaces storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem newRequestReplaces_or_treatsAsEmergency : Apart newRequestReplaces treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem newRequestReplaces_or_triggersFallback : Apart newRequestReplaces triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem no28InArea_or_noAcceptAfterLastData : Apart no28InArea noAcceptAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem no28InArea_or_noCagCheckForFallback : Apart no28InArea noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem no28InArea_or_processesContainer : Apart no28InArea processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no28InArea_or_providesFirst : Apart no28InArea providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (providesFirst.deeds k)⟩
theorem no28InArea_or_refusesPagingRestriction : Apart no28InArea refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem no28InArea_or_rejectsInArea : Apart no28InArea rejectsInArea := ⟨fun x h k => by simp_all <;> grind⟩
theorem no28InArea_or_rejectsMalformed : Apart no28InArea rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem no28InArea_or_releasesAfterLastData : Apart no28InArea releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem no28InArea_or_sameRequestContinues : Apart no28InArea sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no28InArea_or_sameRequestIgnored : Apart no28InArea sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no28InArea_or_serviceElsewhere : Apart no28InArea serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no28InArea_or_storesPagingRestriction : Apart no28InArea storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem no28InArea_or_treatsAsEmergency : Apart no28InArea treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem no28InArea_or_triggersFallback : Apart no28InArea triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no76ToOthers_or_noCauseWithoutResult : Apart no76ToOthers noCauseWithoutResult := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no76ToOthers_or_noExtendedCagList : Apart no76ToOthers noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no76ToOthers_or_noOtherEap : Apart no76ToOthers noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem no76ToOthers_or_noOtherLowerBound : Apart no76ToOthers noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no76ToOthers_or_noOtherT3346 : Apart no76ToOthers noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem no76ToOthers_or_noT3448AfterCongestion : Apart no76ToOthers noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem no76ToOthers_or_onlyGiveT3448 : Apart no76ToOthers onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem no76ToOthers_or_rejectionCause : Apart no76ToOthers rejectionCause := ⟨fun x h k => by rcases k.2.2 with ⟨p, m, e, w, _⟩ | ⟨e, _⟩ | ⟨e, _, s⟩ | ⟨e, _⟩ <;> first | (simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (exact Step.notBoth (by decide +kernel) (.inl (List.mem_singleton.mpr e)) h.2.2.2) | grind) | (exact Step.notBoth (by decide +kernel) (.inl (List.mem_singleton.mpr e)) h.2.2.2) | grind⟩
theorem no76ToOthers_or_releasesAfterService : Apart no76ToOthers releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem no76ToOthers_or_shouldGiveCagList : Apart no76ToOthers shouldGiveCagList := ⟨fun x h k => by simp_all <;> grind⟩
theorem no76ToOthers_or_waitsForConfiguration : Apart no76ToOthers waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noAcceptAfterLastData_or_noCagCheckForFallback : Apart noAcceptAfterLastData noCagCheckForFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem noAcceptAfterLastData_or_processesContainer : Apart noAcceptAfterLastData processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noAcceptAfterLastData_or_providesFirst : Apart noAcceptAfterLastData providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 (providesFirst.deeds k)⟩
theorem noAcceptAfterLastData_or_refusesPagingRestriction : Apart noAcceptAfterLastData refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noAcceptAfterLastData_or_rejectsInArea : Apart noAcceptAfterLastData rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noAcceptAfterLastData_or_rejectsMalformed : Apart noAcceptAfterLastData rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem noAcceptAfterLastData_or_releasesAfterLastData : Apart noAcceptAfterLastData releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noAcceptAfterLastData_or_sameRequestContinues : Apart noAcceptAfterLastData sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noAcceptAfterLastData_or_sameRequestIgnored : Apart noAcceptAfterLastData sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noAcceptAfterLastData_or_serviceElsewhere : Apart noAcceptAfterLastData serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noAcceptAfterLastData_or_storesPagingRestriction : Apart noAcceptAfterLastData storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noAcceptAfterLastData_or_treatsAsEmergency : Apart noAcceptAfterLastData treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noAcceptAfterLastData_or_triggersFallback : Apart noAcceptAfterLastData triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noCagCheckForFallback_or_processesContainer : Apart noCagCheckForFallback processesContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noCagCheckForFallback_or_providesFirst : Apart noCagCheckForFallback providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (providesFirst.deeds k)⟩
theorem noCagCheckForFallback_or_refusesPagingRestriction : Apart noCagCheckForFallback refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noCagCheckForFallback_or_rejectsInArea : Apart noCagCheckForFallback rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem noCagCheckForFallback_or_rejectsMalformed : Apart noCagCheckForFallback rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noCagCheckForFallback_or_releasesAfterLastData : Apart noCagCheckForFallback releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noCagCheckForFallback_or_sameRequestContinues : Apart noCagCheckForFallback sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noCagCheckForFallback_or_sameRequestIgnored : Apart noCagCheckForFallback sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noCagCheckForFallback_or_serviceElsewhere : Apart noCagCheckForFallback serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noCagCheckForFallback_or_storesPagingRestriction : Apart noCagCheckForFallback storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noCagCheckForFallback_or_treatsAsEmergency : Apart noCagCheckForFallback treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem noCagCheckForFallback_or_triggersFallback : Apart noCagCheckForFallback triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noCauseWithoutResult_or_noExtendedCagList : Apart noCauseWithoutResult noExtendedCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCauseWithoutResult_or_noOtherEap : Apart noCauseWithoutResult noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noCauseWithoutResult_or_noOtherLowerBound : Apart noCauseWithoutResult noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCauseWithoutResult_or_noOtherT3346 : Apart noCauseWithoutResult noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCauseWithoutResult_or_noT3448AfterCongestion : Apart noCauseWithoutResult noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noCauseWithoutResult_or_onlyGiveT3448 : Apart noCauseWithoutResult onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCauseWithoutResult_or_rejectionCause : Apart noCauseWithoutResult rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem noCauseWithoutResult_or_releasesAfterService : Apart noCauseWithoutResult releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noCauseWithoutResult_or_shouldGiveCagList : Apart noCauseWithoutResult shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem noCauseWithoutResult_or_waitsForConfiguration : Apart noCauseWithoutResult waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noExtendedCagList_or_noOtherEap : Apart noExtendedCagList noOtherEap := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noExtendedCagList_or_noOtherLowerBound : Apart noExtendedCagList noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noExtendedCagList_or_noOtherT3346 : Apart noExtendedCagList noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noExtendedCagList_or_noT3448AfterCongestion : Apart noExtendedCagList noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noExtendedCagList_or_onlyGiveT3448 : Apart noExtendedCagList onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noExtendedCagList_or_rejectionCause : Apart noExtendedCagList rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem noExtendedCagList_or_releasesAfterService : Apart noExtendedCagList releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noExtendedCagList_or_shouldGiveCagList : Apart noExtendedCagList shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem noExtendedCagList_or_waitsForConfiguration : Apart noExtendedCagList waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noOtherEap_or_noOtherLowerBound : Apart noOtherEap noOtherLowerBound := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noOtherEap_or_noOtherT3346 : Apart noOtherEap noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noOtherEap_or_noT3448AfterCongestion : Apart noOtherEap noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem noOtherEap_or_onlyGiveT3448 : Apart noOtherEap onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noOtherEap_or_rejectionCause : Apart noOtherEap rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (rejectionCause.deeds k)⟩
theorem noOtherEap_or_releasesAfterService : Apart noOtherEap releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem noOtherEap_or_shouldGiveCagList : Apart noOtherEap shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 (shouldGiveCagList.deeds k)⟩
theorem noOtherEap_or_waitsForConfiguration : Apart noOtherEap waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noOtherLowerBound_or_noOtherT3346 : Apart noOtherLowerBound noOtherT3346 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noOtherLowerBound_or_noT3448AfterCongestion : Apart noOtherLowerBound noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noOtherLowerBound_or_onlyGiveT3448 : Apart noOtherLowerBound onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noOtherLowerBound_or_rejectionCause : Apart noOtherLowerBound rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem noOtherLowerBound_or_releasesAfterService : Apart noOtherLowerBound releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noOtherLowerBound_or_shouldGiveCagList : Apart noOtherLowerBound shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem noOtherLowerBound_or_waitsForConfiguration : Apart noOtherLowerBound waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noOtherT3346_or_noT3448AfterCongestion : Apart noOtherT3346 noT3448AfterCongestion := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noOtherT3346_or_onlyGiveT3448 : Apart noOtherT3346 onlyGiveT3448 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noOtherT3346_or_rejectionCause : Apart noOtherT3346 rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (rejectionCause.deeds k)⟩
theorem noOtherT3346_or_releasesAfterService : Apart noOtherT3346 releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noOtherT3346_or_shouldGiveCagList : Apart noOtherT3346 shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem noOtherT3346_or_waitsForConfiguration : Apart noOtherT3346 waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noServiceForDistantLadn_or_restartsForEmergency : Apart noServiceForDistantLadn restartsForEmergency := ⟨fun x h k => by simp_all⟩
def noT3448AfterCongestion_with_onlyGiveT3448 : Agree noT3448AfterCongestion onlyGiveT3448 := ⟨{ facts := [(serviceRefused, false), (asksControlPlane, true), (endsDataCongestion, true), (dataCongestion, false)], deed := includes 0x6b, done := false }, by decide +kernel⟩
theorem noT3448AfterCongestion_or_rejectionCause : Apart noT3448AfterCongestion rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (rejectionCause.deeds k)⟩
theorem noT3448AfterCongestion_or_releasesAfterService : Apart noT3448AfterCongestion releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noT3448AfterCongestion_or_shouldGiveCagList : Apart noT3448AfterCongestion shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem noT3448AfterCongestion_or_waitsForConfiguration : Apart noT3448AfterCongestion waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
def notOutsideLadn_with_notOutsideTheSlice : Agree notOutsideLadn notOutsideTheSlice := ⟨{ facts := [(outsideLadn, true), (outsideNsAos, true)], deed := asksUserPlane, done := false }, by decide +kernel⟩
theorem notOutsideLadn_or_statusOfActiveSessions : Apart notOutsideLadn statusOfActiveSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem notOutsideLadn_or_statusOfOtherSessions : Apart notOutsideLadn statusOfOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notOutsideTheSlice_or_statusOfActiveSessions : Apart notOutsideTheSlice statusOfActiveSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem notOutsideTheSlice_or_statusOfOtherSessions : Apart notOutsideTheSlice statusOfOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notTooManyInNb_or_restrictsInNonAllowedArea : Apart notTooManyInNb restrictsInNonAllowedArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem notTooManyInNb_or_startsProcedure : Apart notTooManyInNb startsProcedure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem oneContainerOnly_or_payloadContainerType : Apart oneContainerOnly payloadContainerType := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (payloadContainerType.deeds k)⟩
theorem oneContainerOnly_or_payloadContainerUsed : Apart oneContainerOnly payloadContainerUsed := ⟨fun x h k => by have n := k.2.1; have c := k.2.2.2.2; rcases h.2.1 with e | e; exact Step.notBoth (by decide +kernel) (.inl (List.mem_singleton.mpr e.2)) c; have m := e.1; clear h k e c; grind⟩
theorem oneContainerOnly_or_smallContainerDdx : Apart oneContainerOnly smallContainerDdx := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (smallContainerDdx.deeds k)⟩
theorem oneContainerOnly_or_smallContainerNoRouting : Apart oneContainerOnly smallContainerNoRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem oneContainerOnly_or_smallContainerRouting : Apart oneContainerOnly smallContainerRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem oneContainerOnly_or_smallContainerType : Apart oneContainerOnly smallContainerType := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (smallContainerType.deeds k)⟩
theorem oneContainerOnly_or_smallContainerUsed : Apart oneContainerOnly smallContainerUsed := ⟨fun x h k => by have d := Step.sole (d := includes 0x6f) (by decide +kernel) h.2.2 k.2.2; rcases h.2.1 with e | e <;> first | (exact absurd e.1 (by grind); done) | (exact e.2 d; done) | grind⟩
theorem onlyGiveT3448_or_rejectionCause : Apart onlyGiveT3448 rejectionCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (rejectionCause.deeds k)⟩
theorem onlyGiveT3448_or_releasesAfterService : Apart onlyGiveT3448 releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem onlyGiveT3448_or_shouldGiveCagList : Apart onlyGiveT3448 shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (shouldGiveCagList.deeds k)⟩
theorem onlyGiveT3448_or_waitsForConfiguration : Apart onlyGiveT3448 waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem payloadContainerType_or_payloadContainerUsed : Apart payloadContainerType payloadContainerUsed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (payloadContainerType.deeds h) k.2.2.2.2⟩
theorem payloadContainerType_or_smallContainerDdx : Apart payloadContainerType smallContainerDdx := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (payloadContainerType.deeds h) (smallContainerDdx.deeds k)⟩
theorem payloadContainerType_or_smallContainerNoRouting : Apart payloadContainerType smallContainerNoRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (payloadContainerType.deeds h) k.2.2.2⟩
theorem payloadContainerType_or_smallContainerRouting : Apart payloadContainerType smallContainerRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (payloadContainerType.deeds h) k.2.2.2⟩
theorem payloadContainerType_or_smallContainerType : Apart payloadContainerType smallContainerType := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (payloadContainerType.deeds h) (smallContainerType.deeds k)⟩
theorem payloadContainerType_or_smallContainerUsed : Apart payloadContainerType smallContainerUsed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (payloadContainerType.deeds h) k.2.2⟩
theorem payloadContainerUsed_or_smallContainerDdx : Apart payloadContainerUsed smallContainerDdx := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (smallContainerDdx.deeds k)⟩
theorem payloadContainerUsed_or_smallContainerNoRouting : Apart payloadContainerUsed smallContainerNoRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem payloadContainerUsed_or_smallContainerRouting : Apart payloadContainerUsed smallContainerRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem payloadContainerUsed_or_smallContainerType : Apart payloadContainerUsed smallContainerType := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (smallContainerType.deeds k)⟩
theorem payloadContainerUsed_or_smallContainerUsed : Apart payloadContainerUsed smallContainerUsed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem pendingOtherMessage_or_pendingWithOptionalIe : Apart pendingOtherMessage pendingWithOptionalIe := ⟨fun x h k => by have d := Step.sole (d := includes 0x71) (by decide +kernel) h.2.2 k.2.2; rcases h.2.1 with e | e <;> first | (rw [e] at d; revert d; decide +kernel) | (simp_all; done) | grind⟩
theorem processesContainer_or_providesFirst : Apart processesContainer providesFirst := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 (providesFirst.deeds k)⟩
theorem processesContainer_or_refusesPagingRestriction : Apart processesContainer refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem processesContainer_or_rejectsInArea : Apart processesContainer rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem processesContainer_or_rejectsMalformed : Apart processesContainer rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem processesContainer_or_releasesAfterLastData : Apart processesContainer releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem processesContainer_or_sameRequestContinues : Apart processesContainer sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem processesContainer_or_sameRequestIgnored : Apart processesContainer sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem processesContainer_or_serviceElsewhere : Apart processesContainer serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem processesContainer_or_storesPagingRestriction : Apart processesContainer storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem processesContainer_or_treatsAsEmergency : Apart processesContainer treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem processesContainer_or_triggersFallback : Apart processesContainer triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem providesFirst_or_refusesPagingRestriction : Apart providesFirst refusesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2.2⟩
theorem providesFirst_or_rejectsInArea : Apart providesFirst rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2.2.2.2⟩
theorem providesFirst_or_rejectsMalformed : Apart providesFirst rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2⟩
theorem providesFirst_or_releasesAfterLastData : Apart providesFirst releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2.2⟩
theorem providesFirst_or_sameRequestContinues : Apart providesFirst sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2⟩
theorem providesFirst_or_sameRequestIgnored : Apart providesFirst sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2⟩
theorem providesFirst_or_serviceElsewhere : Apart providesFirst serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2⟩
theorem providesFirst_or_storesPagingRestriction : Apart providesFirst storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2.2⟩
theorem providesFirst_or_treatsAsEmergency : Apart providesFirst treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2.2.2⟩
theorem providesFirst_or_triggersFallback : Apart providesFirst triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (providesFirst.deeds h) k.2.2⟩
theorem reactivationImpossible_or_reactivationNotPossible : Apart reactivationImpossible reactivationNotPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem reactivationImpossible_or_reactivationPossible : Apart reactivationImpossible reactivationPossible := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reactivationImpossible_or_requestFreesUserPlane : Apart reactivationImpossible requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reactivationImpossible_or_requestKeepsSessions : Apart reactivationImpossible requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reactivationImpossible_or_requestReleasesSessions : Apart reactivationImpossible requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem reactivationImpossible_or_restoresUserPlanes : Apart reactivationImpossible restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem reactivationImpossible_or_smfRemovesFromMulticast : Apart reactivationImpossible smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem reactivationImpossible_or_tellsLadnPresence : Apart reactivationImpossible tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem reactivationImpossible_or_tooManyUserPlanes : Apart reactivationImpossible tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem reactivationNotPossible_or_reactivationPossible : Apart reactivationNotPossible reactivationPossible := ⟨fun x h k => by simp_all <;> grind⟩
theorem reactivationNotPossible_or_requestFreesUserPlane : Apart reactivationNotPossible requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reactivationNotPossible_or_requestKeepsSessions : Apart reactivationNotPossible requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reactivationNotPossible_or_requestReleasesSessions : Apart reactivationNotPossible requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem reactivationNotPossible_or_restoresUserPlanes : Apart reactivationNotPossible restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem reactivationNotPossible_or_smfRemovesFromMulticast : Apart reactivationNotPossible smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem reactivationNotPossible_or_tellsLadnPresence : Apart reactivationNotPossible tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem reactivationNotPossible_or_tooManyUserPlanes : Apart reactivationNotPossible tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem reactivationPossible_or_requestFreesUserPlane : Apart reactivationPossible requestFreesUserPlane := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem reactivationPossible_or_requestKeepsSessions : Apart reactivationPossible requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem reactivationPossible_or_requestReleasesSessions : Apart reactivationPossible requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem reactivationPossible_or_restoresUserPlanes : Apart reactivationPossible restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem reactivationPossible_or_smfRemovesFromMulticast : Apart reactivationPossible smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem reactivationPossible_or_tellsLadnPresence : Apart reactivationPossible tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem reactivationPossible_or_tooManyUserPlanes : Apart reactivationPossible tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem refusesPagingRestriction_or_rejectsInArea : Apart refusesPagingRestriction rejectsInArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem refusesPagingRestriction_or_rejectsMalformed : Apart refusesPagingRestriction rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem refusesPagingRestriction_or_releasesAfterLastData : Apart refusesPagingRestriction releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem refusesPagingRestriction_or_sameRequestContinues : Apart refusesPagingRestriction sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem refusesPagingRestriction_or_sameRequestIgnored : Apart refusesPagingRestriction sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem refusesPagingRestriction_or_serviceElsewhere : Apart refusesPagingRestriction serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem refusesPagingRestriction_or_storesPagingRestriction : Apart refusesPagingRestriction storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem refusesPagingRestriction_or_treatsAsEmergency : Apart refusesPagingRestriction treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem refusesPagingRestriction_or_triggersFallback : Apart refusesPagingRestriction triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
def registrationElsewhere_with_registrationMayOvertakeService : Agree registrationElsewhere registrationMayOvertakeService := ⟨{ facts := [(underWay, true), (over .non, true), (requestFor .non, false), (servicePending, true), (registrationType 1, true)], deed := continues registrationProcedure, done := true }, by decide +kernel⟩
theorem registrationMayOvertakeService_or_registrationOvertakesNetwork : Apart registrationMayOvertakeService registrationOvertakesNetwork := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
def registrationMayOvertakeService_with_registrationOvertakesUe : Agree registrationMayOvertakeService registrationOvertakesUe := ⟨{ facts := [(servicePending, true), (registrationType 1, true), (peerUnderWay, true)], deed := continues registrationProcedure, done := true }, by decide +kernel⟩
def registrationMayOvertakeService_with_yieldsToMobility : Agree registrationMayOvertakeService yieldsToMobility := ⟨{ facts := [(servicePending, true), (registrationType 1, true), (underWay, true), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true), (causeIs 11, true)], deed := continues registrationProcedure, done := true }, by decide +kernel⟩
theorem rejectLeavesEmm_or_rejectResetsCounter : Apart rejectLeavesEmm rejectResetsCounter := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem rejectionCause_or_releasesAfterService : Apart rejectionCause releasesAfterService := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (rejectionCause.deeds h) k.2.2.2.2⟩
theorem rejectionCause_or_waitsForConfiguration : Apart rejectionCause waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (rejectionCause.deeds h) k.2.2.2⟩
theorem rejectsInArea_or_rejectsMalformed : Apart rejectsInArea rejectsMalformed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem rejectsInArea_or_releasesAfterLastData : Apart rejectsInArea releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem rejectsInArea_or_sameRequestContinues : Apart rejectsInArea sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem rejectsInArea_or_sameRequestIgnored : Apart rejectsInArea sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem rejectsInArea_or_serviceElsewhere : Apart rejectsInArea serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem rejectsInArea_or_storesPagingRestriction : Apart rejectsInArea storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem rejectsInArea_or_treatsAsEmergency : Apart rejectsInArea treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem rejectsInArea_or_triggersFallback : Apart rejectsInArea triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem rejectsMalformed_or_releasesAfterLastData : Apart rejectsMalformed releasesAfterLastData := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem rejectsMalformed_or_sameRequestContinues : Apart rejectsMalformed sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem rejectsMalformed_or_sameRequestIgnored : Apart rejectsMalformed sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem rejectsMalformed_or_serviceElsewhere : Apart rejectsMalformed serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem rejectsMalformed_or_storesPagingRestriction : Apart rejectsMalformed storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem rejectsMalformed_or_treatsAsEmergency : Apart rejectsMalformed treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem rejectsMalformed_or_triggersFallback : Apart rejectsMalformed triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem releaseMayRegister_or_reregisters : Apart releaseMayRegister reregisters := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (reregisters.deeds k)⟩
theorem releaseMayRegister_or_seeksHigherPriority : Apart releaseMayRegister seeksHigherPriority := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem releasesAfterLastData_or_sameRequestContinues : Apart releasesAfterLastData sameRequestContinues := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem releasesAfterLastData_or_sameRequestIgnored : Apart releasesAfterLastData sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem releasesAfterLastData_or_serviceElsewhere : Apart releasesAfterLastData serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem releasesAfterLastData_or_storesPagingRestriction : Apart releasesAfterLastData storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem releasesAfterLastData_or_treatsAsEmergency : Apart releasesAfterLastData treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem releasesAfterLastData_or_triggersFallback : Apart releasesAfterLastData triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem releasesAfterService_or_shouldGiveCagList : Apart releasesAfterService shouldGiveCagList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (shouldGiveCagList.deeds k)⟩
theorem releasesAfterService_or_waitsForConfiguration : Apart releasesAfterService waitsForConfiguration := ⟨fun x h k => by simp_all⟩
theorem requestFreesUserPlane_or_requestKeepsSessions : Apart requestFreesUserPlane requestKeepsSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem requestFreesUserPlane_or_requestReleasesSessions : Apart requestFreesUserPlane requestReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem requestFreesUserPlane_or_restoresUserPlanes : Apart requestFreesUserPlane restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem requestFreesUserPlane_or_smfRemovesFromMulticast : Apart requestFreesUserPlane smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem requestFreesUserPlane_or_tellsLadnPresence : Apart requestFreesUserPlane tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem requestFreesUserPlane_or_tooManyUserPlanes : Apart requestFreesUserPlane tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem requestKeepsSessions_or_requestReleasesSessions : Apart requestKeepsSessions requestReleasesSessions := ⟨fun x h k => by simp_all <;> grind⟩
theorem requestKeepsSessions_or_restoresUserPlanes : Apart requestKeepsSessions restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem requestKeepsSessions_or_smfRemovesFromMulticast : Apart requestKeepsSessions smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem requestKeepsSessions_or_tellsLadnPresence : Apart requestKeepsSessions tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem requestKeepsSessions_or_tooManyUserPlanes : Apart requestKeepsSessions tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem requestReleasesSessions_or_restoresUserPlanes : Apart requestReleasesSessions restoresUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem requestReleasesSessions_or_smfRemovesFromMulticast : Apart requestReleasesSessions smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem requestReleasesSessions_or_tellsLadnPresence : Apart requestReleasesSessions tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem requestReleasesSessions_or_tooManyUserPlanes : Apart requestReleasesSessions tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem restoresUserPlanes_or_smfRemovesFromMulticast : Apart restoresUserPlanes smfRemovesFromMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem restoresUserPlanes_or_tellsLadnPresence : Apart restoresUserPlanes tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem restoresUserPlanes_or_tooManyUserPlanes : Apart restoresUserPlanes tooManyUserPlanes := ⟨fun x h k => by simp_all <;> grind⟩
theorem restrictsInNonAllowedArea_or_startsProcedure : Apart restrictsInNonAllowedArea startsProcedure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem sameRequestContinues_or_sameRequestIgnored : Apart sameRequestContinues sameRequestIgnored := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem sameRequestContinues_or_serviceElsewhere : Apart sameRequestContinues serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem sameRequestContinues_or_storesPagingRestriction : Apart sameRequestContinues storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem sameRequestContinues_or_treatsAsEmergency : Apart sameRequestContinues treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem sameRequestContinues_or_triggersFallback : Apart sameRequestContinues triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem sameRequestIgnored_or_serviceElsewhere : Apart sameRequestIgnored serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem sameRequestIgnored_or_storesPagingRestriction : Apart sameRequestIgnored storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem sameRequestIgnored_or_treatsAsEmergency : Apart sameRequestIgnored treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem sameRequestIgnored_or_triggersFallback : Apart sameRequestIgnored triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem searchesOtherArea_or_storesNoUnprotectedUtilization : Apart searchesOtherArea storesNoUnprotectedUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem serviceAcceptDirection_or_serviceRejectDirection : Apart serviceAcceptDirection serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_serviceRejectMandatory : Apart serviceAcceptDirection serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_serviceRejectOptional : Apart serviceAcceptDirection serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_serviceRequestDirection : Apart serviceAcceptDirection serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_serviceRequestMandatory : Apart serviceAcceptDirection serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_serviceRequestOptional : Apart serviceAcceptDirection serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_ueAcceptContent : Apart serviceAcceptDirection ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_ueAcceptDirection : Apart serviceAcceptDirection ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_ueRequestDirection : Apart serviceAcceptDirection ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_ueRequestMandatory : Apart serviceAcceptDirection ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptDirection_or_ueRequestOptional : Apart serviceAcceptDirection ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_serviceRejectDirection : Apart serviceAcceptMandatory serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_serviceRejectMandatory : Apart serviceAcceptMandatory serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_serviceRejectOptional : Apart serviceAcceptMandatory serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_serviceRequestDirection : Apart serviceAcceptMandatory serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_serviceRequestMandatory : Apart serviceAcceptMandatory serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_serviceRequestOptional : Apart serviceAcceptMandatory serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_ueAcceptContent : Apart serviceAcceptMandatory ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_ueAcceptDirection : Apart serviceAcceptMandatory ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_ueRequestDirection : Apart serviceAcceptMandatory ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_ueRequestMandatory : Apart serviceAcceptMandatory ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptMandatory_or_ueRequestOptional : Apart serviceAcceptMandatory ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_serviceRejectDirection : Apart serviceAcceptOptional serviceRejectDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_serviceRejectMandatory : Apart serviceAcceptOptional serviceRejectMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_serviceRejectOptional : Apart serviceAcceptOptional serviceRejectOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_serviceRequestDirection : Apart serviceAcceptOptional serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_serviceRequestMandatory : Apart serviceAcceptOptional serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_serviceRequestOptional : Apart serviceAcceptOptional serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_ueAcceptContent : Apart serviceAcceptOptional ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_ueAcceptDirection : Apart serviceAcceptOptional ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_ueRequestDirection : Apart serviceAcceptOptional ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_ueRequestMandatory : Apart serviceAcceptOptional ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceAcceptOptional_or_ueRequestOptional : Apart serviceAcceptOptional ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceElsewhere_or_storesPagingRestriction : Apart serviceElsewhere storesPagingRestriction := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem serviceElsewhere_or_treatsAsEmergency : Apart serviceElsewhere treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem serviceElsewhere_or_triggersFallback : Apart serviceElsewhere triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem serviceRejectDirection_or_serviceRequestDirection : Apart serviceRejectDirection serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectDirection_or_serviceRequestMandatory : Apart serviceRejectDirection serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRejectDirection_or_serviceRequestOptional : Apart serviceRejectDirection serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRejectDirection_or_ueAcceptContent : Apart serviceRejectDirection ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceRejectDirection_or_ueAcceptDirection : Apart serviceRejectDirection ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectDirection_or_ueRequestDirection : Apart serviceRejectDirection ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectDirection_or_ueRequestMandatory : Apart serviceRejectDirection ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRejectDirection_or_ueRequestOptional : Apart serviceRejectDirection ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_serviceRequestDirection : Apart serviceRejectMandatory serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_serviceRequestMandatory : Apart serviceRejectMandatory serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_serviceRequestOptional : Apart serviceRejectMandatory serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_ueAcceptContent : Apart serviceRejectMandatory ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_ueAcceptDirection : Apart serviceRejectMandatory ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_ueRequestDirection : Apart serviceRejectMandatory ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_ueRequestMandatory : Apart serviceRejectMandatory ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRejectMandatory_or_ueRequestOptional : Apart serviceRejectMandatory ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_serviceRequestDirection : Apart serviceRejectOptional serviceRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_serviceRequestMandatory : Apart serviceRejectOptional serviceRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_serviceRequestOptional : Apart serviceRejectOptional serviceRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_ueAcceptContent : Apart serviceRejectOptional ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_ueAcceptDirection : Apart serviceRejectOptional ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_ueRequestDirection : Apart serviceRejectOptional ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_ueRequestMandatory : Apart serviceRejectOptional ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRejectOptional_or_ueRequestOptional : Apart serviceRejectOptional ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRequestDirection_or_ueAcceptContent : Apart serviceRequestDirection ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceRequestDirection_or_ueAcceptDirection : Apart serviceRequestDirection ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRequestDirection_or_ueRequestDirection : Apart serviceRequestDirection ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRequestDirection_or_ueRequestMandatory : Apart serviceRequestDirection ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRequestDirection_or_ueRequestOptional : Apart serviceRequestDirection ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRequestMandatory_or_ueAcceptContent : Apart serviceRequestMandatory ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceRequestMandatory_or_ueAcceptDirection : Apart serviceRequestMandatory ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRequestMandatory_or_ueRequestDirection : Apart serviceRequestMandatory ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRequestMandatory_or_ueRequestMandatory : Apart serviceRequestMandatory ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRequestMandatory_or_ueRequestOptional : Apart serviceRequestMandatory ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem serviceRequestOptional_or_ueAcceptContent : Apart serviceRequestOptional ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem serviceRequestOptional_or_ueAcceptDirection : Apart serviceRequestOptional ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRequestOptional_or_ueRequestDirection : Apart serviceRequestOptional ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem serviceRequestOptional_or_ueRequestMandatory : Apart serviceRequestOptional ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem serviceRequestOptional_or_ueRequestOptional : Apart serviceRequestOptional ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem shouldGiveCagList_or_waitsForConfiguration : Apart shouldGiveCagList waitsForConfiguration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (shouldGiveCagList.deeds h) k.2.2.2⟩
theorem smallContainerDdx_or_smallContainerNoRouting : Apart smallContainerDdx smallContainerNoRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (smallContainerDdx.deeds h) k.2.2.2⟩
theorem smallContainerDdx_or_smallContainerRouting : Apart smallContainerDdx smallContainerRouting := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (smallContainerDdx.deeds h) k.2.2.2⟩
theorem smallContainerDdx_or_smallContainerType : Apart smallContainerDdx smallContainerType := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (smallContainerDdx.deeds h) (smallContainerType.deeds k)⟩
theorem smallContainerDdx_or_smallContainerUsed : Apart smallContainerDdx smallContainerUsed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (smallContainerDdx.deeds h) k.2.2⟩
theorem smallContainerNoRouting_or_smallContainerRouting : Apart smallContainerNoRouting smallContainerRouting := ⟨fun x h k => by simp_all <;> grind⟩
theorem smallContainerNoRouting_or_smallContainerType : Apart smallContainerNoRouting smallContainerType := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (smallContainerType.deeds k)⟩
theorem smallContainerNoRouting_or_smallContainerUsed : Apart smallContainerNoRouting smallContainerUsed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem smallContainerRouting_or_smallContainerType : Apart smallContainerRouting smallContainerType := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (smallContainerType.deeds k)⟩
theorem smallContainerRouting_or_smallContainerUsed : Apart smallContainerRouting smallContainerUsed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem smallContainerType_or_smallContainerUsed : Apart smallContainerType smallContainerUsed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) (smallContainerType.deeds h) k.2.2⟩
theorem smfRemovesFromMulticast_or_tellsLadnPresence : Apart smfRemovesFromMulticast tellsLadnPresence := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem smfRemovesFromMulticast_or_tooManyUserPlanes : Apart smfRemovesFromMulticast tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem statusOfActiveSessions_or_statusOfOtherSessions : Apart statusOfActiveSessions statusOfOtherSessions := ⟨fun x h k => by simp_all <;> grind⟩
theorem storesPagingRestriction_or_treatsAsEmergency : Apart storesPagingRestriction treatsAsEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem storesPagingRestriction_or_triggersFallback : Apart storesPagingRestriction triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem tellsFailure_or_tellsSuccess : Apart tellsFailure tellsSuccess := ⟨fun x h k => by simp_all⟩
theorem tellsFailure_or_tellsWhyFailed : Apart tellsFailure tellsWhyFailed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 (tellsWhyFailed.deeds k)⟩
theorem tellsLadnPresence_or_tooManyUserPlanes : Apart tellsLadnPresence tooManyUserPlanes := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem tellsSuccess_or_tellsWhyFailed : Apart tellsSuccess tellsWhyFailed := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 (tellsWhyFailed.deeds k)⟩
theorem treatsAsEmergency_or_triggersFallback : Apart treatsAsEmergency triggersFallback := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem unauthorizedEps_or_unauthorizedSearch : Apart unauthorizedEps unauthorizedSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem unauthorizedEps_or_unauthorizedSearchNon3gpp : Apart unauthorizedEps unauthorizedSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem unauthorizedEps_or_unauthorizedStatus : Apart unauthorizedEps unauthorizedStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem unauthorizedSearch_or_unauthorizedSearchNon3gpp : Apart unauthorizedSearch unauthorizedSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem unauthorizedSearch_or_unauthorizedStatus : Apart unauthorizedSearch unauthorizedStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem unauthorizedSearchNon3gpp_or_unauthorizedStatus : Apart unauthorizedSearchNon3gpp unauthorizedStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩

end FiveG.Nas
