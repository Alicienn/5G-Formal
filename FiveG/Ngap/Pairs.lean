import FiveG.Ngap.Subjects

/-! Pairs of NGAP rules that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Ngap

/-- Two lists of cases have no case in common: message, path or purpose differ. -/
def UseCase.disjoint (a b : List UseCase) : Bool := a.all fun x => b.all fun y => x.message != y.message || x.path != y.path || x.purpose != y.purpose
theorem useCasesApart {a b : List UseCase} (d : UseCase.disjoint a b = true) (x : Use) : (∃ c ∈ a, c.covers x = true) → ¬ ∃ c ∈ b, c.covers x = true := by
  rintro ⟨c, hc, h⟩ ⟨e, he, k⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp d c hc) e he
  simp only [UseCase.covers, Bool.and_eq_true, beq_iff_eq] at h k
  simp [h.1.1.1.1, h.1.1.1.2, h.1.1.2, k.1.1.1.1, k.1.1.1.2, k.1.1.2] at this
/-- No case is for one of these paths. -/
theorem useCasesNotAt {a : List UseCase} {p : List (List String)} (d : (a.all fun c => !p.contains c.path) = true) (x : Use) (h : ∃ c ∈ a, c.covers x = true) : x.path ∉ p := by
  obtain ⟨c, hc, h⟩ := h
  have := List.all_eq_true.mp d c hc
  simp only [UseCase.covers, Bool.and_eq_true, beq_iff_eq] at h
  simpa [h.1.1.1.2] using this
/-- Every case for this path asks for this circumstance. -/
theorem useCaseNeeds {a : List UseCase} {p : List String} {n : Circumstance} (d : (a.all fun c => c.path != p || c.when_.contains n) = true) (x : Use) (h : ∃ c ∈ a, c.covers x = true) (e : x.path = p) : n ∈ x.holds := by
  obtain ⟨c, hc, h⟩ := h
  have := List.all_eq_true.mp d c hc
  simp only [UseCase.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  simp [h.1.1.1.2, e] at this
  simpa using h.1.2 n this

def StoreCase.disjoint (a b : List StoreCase) : Bool := a.all fun x => b.all fun y => x.message != y.message || x.path != y.path
theorem storeCasesApart {a b : List StoreCase} (d : StoreCase.disjoint a b = true) (x : Storing) : (∃ c ∈ a, c.covers x = true) → ¬ ∃ c ∈ b, c.covers x = true := by
  rintro ⟨c, hc, h⟩ ⟨e, he, k⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp d c hc) e he
  simp only [StoreCase.covers, Bool.and_eq_true, beq_iff_eq] at h k
  simp [h.1.1, h.1.2, k.1.1, k.1.2] at this
theorem storeCasesNotAt {a : List StoreCase} {p : List String} (d : (a.all fun c => c.path != p) = true) (x : Storing) (h : ∃ c ∈ a, c.covers x = true) : x.path ≠ p := by
  obtain ⟨c, hc, h⟩ := h
  have := List.all_eq_true.mp d c hc
  simp only [StoreCase.covers, Bool.and_eq_true, beq_iff_eq] at h
  simpa [h.1.2] using this

theorem mayUseIes_or_usesFlowIes : Apart mayUseIes usesFlowIes := ⟨useCasesApart (by decide +kernel)⟩
theorem mayUseIes_or_usesSessionIes : Apart mayUseIes usesSessionIes := ⟨useCasesApart (by decide +kernel)⟩
theorem mayUseIes_or_usesUeIes : Apart mayUseIes usesUeIes := ⟨useCasesApart (by decide +kernel)⟩
theorem usesFlowIes_or_usesSessionIes : Apart usesFlowIes usesSessionIes := ⟨useCasesApart (by decide +kernel)⟩
theorem usesFlowIes_or_usesUeIes : Apart usesFlowIes usesUeIes := ⟨useCasesApart (by decide +kernel)⟩
theorem usesSessionIes_or_usesUeIes : Apart usesSessionIes usesUeIes := ⟨useCasesApart (by decide +kernel)⟩
theorem smfTakesNewValues_or_smfUsesIes : Apart smfTakesNewValues smfUsesIes := ⟨useCasesApart (by decide +kernel)⟩
theorem commonNetworkInstancePrevails_or_mayUseIes : Apart commonNetworkInstancePrevails mayUseIes := ⟨fun x h k => useCasesNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem commonNetworkInstancePrevails_or_usesFlowIes : Apart commonNetworkInstancePrevails usesFlowIes := ⟨fun x h k => useCasesNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem commonNetworkInstancePrevails_or_usesUeIes : Apart commonNetworkInstancePrevails usesUeIes := ⟨fun x h k => useCasesNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem extendedOldAmfPrevails_or_mayUseIes : Apart extendedOldAmfPrevails mayUseIes := ⟨fun x h k => useCasesNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩
theorem extendedOldAmfPrevails_or_usesFlowIes : Apart extendedOldAmfPrevails usesFlowIes := ⟨fun x h k => useCasesNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩
theorem extendedOldAmfPrevails_or_usesSessionIes : Apart extendedOldAmfPrevails usesSessionIes := ⟨fun x h k => useCasesNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩
theorem extendedOldAmfPrevails_or_usesUeIes : Apart extendedOldAmfPrevails usesUeIes := ⟨fun x h k => h.2.2 (useCaseNeeds (by decide +kernel) x k h.2.1)⟩
theorem commonNetworkInstancePrevails_or_usesSessionIes : Apart commonNetworkInstancePrevails usesSessionIes := ⟨fun x h k => h.2 (h.1.elim (useCaseNeeds (by decide +kernel) x k) (useCaseNeeds (by decide +kernel) x k))⟩
theorem commonNetworkInstancePrevails_or_extendedOldAmfPrevails : Apart commonNetworkInstancePrevails extendedOldAmfPrevails := ⟨fun x h k => by have e := k.2.1; rcases h.1 with h | h <;> rw [e] at h <;> exact absurd h (by decide)⟩
theorem storesSessionIes_or_storesFlowIes : Apart storesSessionIes storesFlowIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem storesSessionIes_or_storesUeIes : Apart storesSessionIes storesUeIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem storesFlowIes_or_storesUeIes : Apart storesFlowIes storesUeIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem overwritesFlowItem_or_storesSessionIes : Apart overwritesFlowItem storesSessionIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem replacesSnssai_or_storesSessionIes : Apart replacesSnssai storesSessionIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2⟩
theorem coverageRestrictionPrevails_or_storesSessionIes : Apart coverageRestrictionPrevails storesSessionIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem overwritesFlowItem_or_storesFlowIes : Apart overwritesFlowItem storesFlowIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem replacesSnssai_or_storesFlowIes : Apart replacesSnssai storesFlowIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2⟩
theorem coverageRestrictionPrevails_or_storesFlowIes : Apart coverageRestrictionPrevails storesFlowIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem overwritesFlowItem_or_storesUeIes : Apart overwritesFlowItem storesUeIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem replacesSnssai_or_storesUeIes : Apart replacesSnssai storesUeIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2⟩
theorem coverageRestrictionPrevails_or_storesUeIes : Apart coverageRestrictionPrevails storesUeIes := ⟨fun x h k => by
  obtain ⟨c, hc, k⟩ := k
  have := List.all_eq_true.mp (show (ueStoreCases.all fun c => c.path != ["CE-mode-B Restricted"] || c.when_.contains .coverageNotRestricted) = true by decide +kernel) c hc
  simp only [StoreCase.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
  simp [k.1.2, h.2.1] at this
  exact h.2.2 (by simpa using k.2 _ this)⟩
theorem overwritesFlowItem_or_replacesSnssai : Apart overwritesFlowItem replacesSnssai := ⟨fun x h k => absurd (h.2.1.symm.trans k.2) (by decide)⟩
theorem coverageRestrictionPrevails_or_overwritesFlowItem : Apart coverageRestrictionPrevails overwritesFlowItem := ⟨fun x h k => absurd (h.2.1.symm.trans k.2.1) (by decide)⟩
theorem coverageRestrictionPrevails_or_replacesSnssai : Apart coverageRestrictionPrevails replacesSnssai := ⟨fun x h k => absurd (h.2.1.symm.trans k.2) (by decide)⟩
theorem acceptsOnlyWhatItFulfils_or_mayAcceptWithAlternatives : Apart acceptsOnlyWhatItFulfils mayAcceptWithAlternatives := ⟨fun x h k => by simp_all⟩
theorem mayCompressEthernet_or_neverCompressesUnstructured : Apart mayCompressEthernet neverCompressesUnstructured := ⟨fun x h k => by simp_all⟩
theorem mayTriggerPreemption_or_triggersPreemptionOnlyIfAllowed : Apart mayTriggerPreemption triggersPreemptionOnlyIfAllowed := ⟨fun x h k => by simp_all⟩
theorem modifiedFlowMayKeepItsDrb_or_releasedFlowLeavesItsDrb : Apart modifiedFlowMayKeepItsDrb releasedFlowLeavesItsDrb := ⟨fun x h k => by simp_all⟩
theorem omitsUnneededProtection_or_performsPreferredProtection : Apart omitsUnneededProtection performsPreferredProtection := ⟨fun x h k => by simp_all⟩
theorem omitsUnneededProtection_or_performsRequiredProtection : Apart omitsUnneededProtection performsRequiredProtection := ⟨fun x h k => by simp_all⟩
theorem performsPreferredProtection_or_performsRequiredProtection : Apart performsPreferredProtection performsRequiredProtection := ⟨fun x h k => by simp_all⟩
theorem passesNasOfRequest_or_passesNasOfSession : Apart passesNasOfRequest passesNasOfSession := ⟨fun x h k => by simp_all⟩
theorem passesNasOfRequest_or_withholdsNasOfFailedSession : Apart passesNasOfRequest withholdsNasOfFailedSession := ⟨fun x h k => by simp_all⟩
theorem passesNasOfSession_or_withholdsNasOfFailedSession : Apart passesNasOfSession withholdsNasOfFailedSession := ⟨fun x h k => by simp_all⟩
theorem smfConfirmsUplinkAddress_or_smfMayConfirmFurtherAddresses : Apart smfConfirmsUplinkAddress smfMayConfirmFurtherAddresses := ⟨fun x h k => by simp_all⟩
theorem containersHoldTheirContent_or_enumeratedValues : Apart containersHoldTheirContent enumeratedValues := ⟨fun x h k => by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨e, he, k⟩ := k
  have := List.all_eq_true.mp (List.all_eq_true.mp (show (containerRows.all fun r => enumeratedIes.all fun e => r.message != e.1) = true by decide +kernel) r hr) e he
  simp [ContainerRow.found] at h this
  exact this (h.1.symm.trans k.1.symm)⟩
def acceptedFlowHasADrb_with_releasedFlowLeavesItsDrb : Agree acceptedFlowHasADrb releasedFlowLeavesItsDrb := ⟨⟨modify.request, true, false, true, some 1, some 2, [1, 2]⟩, by decide +kernel⟩
def initialWithCriticality : Message := { simpleInitial with criticality := [("UE Context Request", .ignore)] }
def criticalityAsAssigned_with_enumeratedValues : Agree criticalityAsAssigned enumeratedValues := ⟨initialWithCriticality, by decide +kernel, by decide +kernel, by decide +kernel⟩

end FiveG.Ngap
