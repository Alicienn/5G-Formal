import FiveG.Ngap.ExclusionSubjects
import FiveG.Ngap.ContextPairs
import FiveG.Ngap.InterfacePairs

/-! Pairs of the rules of `Exclusions.lean` and `ElementExclusions.lean` with the others that no known situation brings together: they never meet. -/
namespace FiveG.Ngap

/-! ## After the cancellation of a handover -/

/-- Each case of `b` with the message, path and action of a case of `a` needs this occasion. -/
def ActionCase.apartBy (o : Occasion) (a b : List ActionCase) : Bool := a.all fun x => b.all fun y => x.message != y.message || x.path != y.path || x.action != y.action || y.when_.contains o
theorem actionCasesApartBy {o : Occasion} {a b : List ActionCase} (d : ActionCase.apartBy o a b = true) (x : Doing) (hx : o ∉ x.holds) : (∃ c ∈ a, c.covers x = true) → ¬ ∃ c ∈ b, c.covers x = true := by
  rintro ⟨c, hc, h⟩ ⟨e, he, k⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp d c hc) e he
  simp only [ActionCase.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h k
  simp only [h.1.1.1.1, h.1.1.1.2, h.1.1.2, k.1.1.1.1, k.1.1.1.2, k.1.1.2, bne_self_eq_false, Bool.false_or] at this
  exact hx (by simpa using k.2 o (by simpa using this))
theorem cancelledApart {b : List ActionCase} (d : ActionCase.apartBy .notCancelled cancelledActions b = true) (x : Doing) (h : ignoresCommandAfterCancel.applies x) : ¬ ∃ c ∈ b, c.covers x = true :=
  actionCasesApartBy d x h.2 h.1

theorem actsOnContextRequest_or_ignoresCommandAfterCancel : Apart actsOnContextRequest ignoresCommandAfterCancel := ⟨fun x k h => cancelledApart (by decide +kernel) x h k⟩
theorem actsOnInterfaceMessage_or_ignoresCommandAfterCancel : Apart actsOnInterfaceMessage ignoresCommandAfterCancel := ⟨fun x k h => cancelledApart (by decide +kernel) x h k⟩
theorem actsOnMobility_or_ignoresCommandAfterCancel : Apart actsOnMobility ignoresCommandAfterCancel := ⟨fun x k h => cancelledApart (by decide +kernel) x h k⟩
theorem actsOnReleaseSuspendOrPaging_or_ignoresCommandAfterCancel : Apart actsOnReleaseSuspendOrPaging ignoresCommandAfterCancel := ⟨fun x k h => cancelledApart (by decide +kernel) x h k⟩
theorem carriesOutReset_or_ignoresCommandAfterCancel : Apart carriesOutReset ignoresCommandAfterCancel := ⟨fun x k h => cancelledApart (by decide +kernel) x h k⟩
theorem ignoresCommandAfterCancel_or_mayActOnContext : Apart ignoresCommandAfterCancel mayActOnContext := ⟨fun x h k => cancelledApart (by decide +kernel) x h k⟩
theorem ignoresCommandAfterCancel_or_mayActOnInterfaceMessage : Apart ignoresCommandAfterCancel mayActOnInterfaceMessage := ⟨fun x h k => cancelledApart (by decide +kernel) x h k⟩
theorem ignoresCommandAfterCancel_or_shouldActOnContext : Apart ignoresCommandAfterCancel shouldActOnContext := ⟨fun x h k => cancelledApart (by decide +kernel) x h k⟩
theorem ignoresCommandAfterCancel_or_shouldActOnInterfaceMessage : Apart ignoresCommandAfterCancel shouldActOnInterfaceMessage := ⟨fun x h k => cancelledApart (by decide +kernel) x h k⟩
theorem contextsFollowRetention_or_ignoresCommandAfterCancel : Apart contextsFollowRetention ignoresCommandAfterCancel := ⟨fun x k h => by
  obtain ⟨⟨c, hc, e⟩, _⟩ := h
  have : ∀ c ∈ cancelledActions, c.action ≠ forgetsContexts := by decide +kernel
  simp only [ActionCase.covers, Bool.and_eq_true, beq_iff_eq] at e
  exact this c hc (e.1.1.2.trans k.1)⟩

/-- What the source uses of a HANDOVER COMMAND only when it did not cancel, and what a target uses of the No PDU Session Indication IE only for a mobile IAB-MT, is never used without that. -/
theorem ignoresCommandIesAfterCancel_or_mayUseIes : Apart ignoresCommandIesAfterCancel mayUseIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresCommandIesAfterCancel_or_mayUseInterfaceIes : Apart ignoresCommandIesAfterCancel mayUseInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresCommandIesAfterCancel_or_usesFlowIes : Apart ignoresCommandIesAfterCancel usesFlowIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresCommandIesAfterCancel_or_usesInterfaceIes : Apart ignoresCommandIesAfterCancel usesInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresCommandIesAfterCancel_or_usesSessionIes : Apart ignoresCommandIesAfterCancel usesSessionIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresCommandIesAfterCancel_or_usesUeIes : Apart ignoresCommandIesAfterCancel usesUeIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresNoSessionIndicationOtherwise_or_mayUseIes : Apart ignoresNoSessionIndicationOtherwise mayUseIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresNoSessionIndicationOtherwise_or_mayUseInterfaceIes : Apart ignoresNoSessionIndicationOtherwise mayUseInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresNoSessionIndicationOtherwise_or_usesFlowIes : Apart ignoresNoSessionIndicationOtherwise usesFlowIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresNoSessionIndicationOtherwise_or_usesInterfaceIes : Apart ignoresNoSessionIndicationOtherwise usesInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresNoSessionIndicationOtherwise_or_usesSessionIes : Apart ignoresNoSessionIndicationOtherwise usesSessionIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresNoSessionIndicationOtherwise_or_usesUeIes : Apart ignoresNoSessionIndicationOtherwise usesUeIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem identifiesUeByTmsi_or_ignoresCommandIesAfterCancel : Apart identifiesUeByTmsi ignoresCommandIesAfterCancel :=
  ⟨fun x k h => ignoredOrUsed (a := [tmsiCase]) (by decide +kernel) x h ⟨tmsiCase, by simp, k⟩⟩
theorem identifiesUeByTmsi_or_ignoresNoSessionIndicationOtherwise : Apart identifiesUeByTmsi ignoresNoSessionIndicationOtherwise :=
  ⟨fun x k h => ignoredOrUsed (a := [tmsiCase]) (by decide +kernel) x h ⟨tmsiCase, by simp, k⟩⟩

/-- Two IEs to be ignored, at other places. -/
theorem ignoresCommandIesAfterCancel_or_ignoresContextIes : Apart ignoresCommandIesAfterCancel ignoresContextIes := ⟨ignoredApart (by decide +kernel)⟩
theorem ignoresCommandIesAfterCancel_or_ignoresInterfaceIes : Apart ignoresCommandIesAfterCancel ignoresInterfaceIes := ⟨ignoredApart (by decide +kernel)⟩
theorem ignoresCommandIesAfterCancel_or_ignoresNoSessionIndicationOtherwise : Apart ignoresCommandIesAfterCancel ignoresNoSessionIndicationOtherwise := ⟨ignoredApart (by decide +kernel)⟩
theorem ignoresContextIes_or_ignoresNoSessionIndicationOtherwise : Apart ignoresContextIes ignoresNoSessionIndicationOtherwise := ⟨ignoredApart (by decide +kernel)⟩
theorem ignoresInterfaceIes_or_ignoresNoSessionIndicationOtherwise : Apart ignoresInterfaceIes ignoresNoSessionIndicationOtherwise := ⟨ignoredApart (by decide +kernel)⟩
theorem commonNetworkInstancePrevails_or_ignoresCommandIesAfterCancel : Apart commonNetworkInstancePrevails ignoresCommandIesAfterCancel :=
  ⟨fun x h k => ignoredNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem commonNetworkInstancePrevails_or_ignoresNoSessionIndicationOtherwise : Apart commonNetworkInstancePrevails ignoresNoSessionIndicationOtherwise :=
  ⟨fun x h k => ignoredNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem extendedOldAmfPrevails_or_ignoresCommandIesAfterCancel : Apart extendedOldAmfPrevails ignoresCommandIesAfterCancel := ⟨fun x h k => ignoredNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩
theorem extendedOldAmfPrevails_or_ignoresNoSessionIndicationOtherwise : Apart extendedOldAmfPrevails ignoresNoSessionIndicationOtherwise := ⟨fun x h k => ignoredNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩

/-- Each case of the list with the message and path of the Cell CAG Information of a HANDOVER PREPARATION FAILURE needs that the handover was not cancelled. -/
def StoreCase.cagNeedsNoCancel (b : List StoreCase) : Bool := b.all fun c => c.message != preparationFailure || c.path != inFailureContainer ["Cell CAG Information"] || c.when_.contains .notCancelled
theorem cagStoredApart {b : List StoreCase} (d : StoreCase.cagNeedsNoCancel b = true) (x : Storing) (h : keepsCagAfterCancel.applies x) : ¬ ∃ c ∈ b, c.covers x = true := by
  rintro ⟨c, hc, k⟩
  have := List.all_eq_true.mp d c hc
  obtain ⟨hm, hp, hn⟩ := h
  simp only [StoreCase.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
  simp only [k.1.1, k.1.2, hm, hp, bne_self_eq_false, Bool.false_or] at this
  exact hn (by simpa using k.2 _ (by simpa using this))
theorem keepsCagAfterCancel_or_storesFlowIes : Apart keepsCagAfterCancel storesFlowIes := ⟨fun x h k => cagStoredApart (by decide +kernel) x h k⟩
theorem keepsCagAfterCancel_or_storesInterfaceIes : Apart keepsCagAfterCancel storesInterfaceIes := ⟨fun x h k => cagStoredApart (by decide +kernel) x h k⟩
theorem keepsCagAfterCancel_or_storesSessionIes : Apart keepsCagAfterCancel storesSessionIes := ⟨fun x h k => cagStoredApart (by decide +kernel) x h k⟩
theorem keepsCagAfterCancel_or_storesUeIes : Apart keepsCagAfterCancel storesUeIes := ⟨fun x h k => cagStoredApart (by decide +kernel) x h k⟩
theorem keepsCagAfterCancel_or_mayStoreNames : Apart keepsCagAfterCancel mayStoreNames := ⟨fun x h k => cagStoredApart (by decide +kernel) x h k⟩
theorem coverageRestrictionPrevails_or_keepsCagAfterCancel : Apart coverageRestrictionPrevails keepsCagAfterCancel := ⟨fun x h k => by obtain ⟨_, hp, _⟩ := h; obtain ⟨_, kp, _⟩ := k; exact absurd (kp.symm.trans hp) (by decide)⟩
theorem keepsCagAfterCancel_or_overwritesFlowItem : Apart keepsCagAfterCancel overwritesFlowItem := ⟨fun x h k => by obtain ⟨hm, _, _⟩ := h; obtain ⟨km, _, _⟩ := k; exact absurd (hm.symm.trans km) (by decide)⟩
theorem keepsCagAfterCancel_or_replacesSnssai : Apart keepsCagAfterCancel replacesSnssai := ⟨fun x h k => by obtain ⟨hm, _, _⟩ := h; obtain ⟨km, _⟩ := k; exact absurd (hm.symm.trans km) (by decide)⟩

/-! ## The other rules -/

theorem mayReportAnDelayBudget_or_omitsDelayBudgetWithoutBurst : Apart mayReportAnDelayBudget omitsDelayBudgetWithoutBurst :=
  ⟨fun x h k => absurd (h.symm.trans k) (by decide)⟩

theorem includesWhatIsDue_or_omitsWhatItsConditionExcludes : Apart includesWhatIsDue omitsWhatItsConditionExcludes := ⟨fun x h k => by
  obtain ⟨d, hd, e1, e2, e3, _⟩ := h
  obtain ⟨c, hc, f1, f2, f3⟩ := k
  have : ∀ d ∈ iesDue, ∀ c ∈ conditionsUnmet, ¬ (d.1 = c.1 ∧ d.2.1 = c.2.1 ∧ d.2.2.1 = c.2.2) := by decide +kernel
  exact this d hd c hc ⟨e1.trans f1.symm, e2.trans f2.symm, e3.trans f3.symm⟩⟩

theorem givesAmountsInTheirUnit_or_windowStartIsNegative : Apart givesAmountsInTheirUnit windowStartIsNegative := ⟨fun x k h => by
  obtain ⟨s, hs, _⟩ := k
  have none_ : scaleOf ⟨"Burst Arrival Time Window", "Burst Arrival Time Window Start", 0, .none_⟩ = none := by decide +kernel
  have same : scaleOf x = scaleOf ⟨"Burst Arrival Time Window", "Burst Arrival Time Window Start", 0, .none_⟩ := by simp only [scaleOf, h.1, h.2.1]
  rw [same, none_] at hs
  exact absurd hs (by simp)⟩

theorem givesTheWarningAsReceived_or_passesTransparentIes : Apart givesTheWarningAsReceived passesTransparentIes := ⟨fun x h k => by
  obtain ⟨p, hp, e⟩ := k
  have : ∀ p ∈ passages, p.ie ∉ ["Message Identifier", "Data Coding Scheme"] := by decide +kernel
  exact this p hp (e ▸ h)⟩

/-- Only the NR Frequency Info has a meaning in `frequencyMeanings`. -/
theorem frequencyOnlyThere {e : String} {m : Meaning} (h : m ∈ frequencyMeaningOf e) : e = "NR Frequency Info" := by
  by_cases he : e = "NR Frequency Info"
  · exact he
  · have b : (e == "NR Frequency Info") = false := by simpa using he
    have : frequencyMeaningOf e = [] := by simp [frequencyMeaningOf, frequencyMeanings, List.lookup, b]
    rw [this] at h; exact absurd h (by simp)
theorem arfcnIsPointA_or_valuesAreChosenAsAdvised : Apart arfcnIsPointA valuesAreChosenAsAdvised := ⟨fun x h k => by
  change x.meaning ∈ frequencyMeaningOf x.element at h; change x.meaning ∈ adviceOn x.element at k
  have e := frequencyOnlyThere h; rw [e] at h k
  have : ∀ m ∈ frequencyMeaningOf "NR Frequency Info", m ∉ adviceOn "NR Frequency Info" := by decide +kernel
  exact this _ h k⟩
theorem arfcnIsPointA_or_valuesMayBe : Apart arfcnIsPointA valuesMayBe := ⟨fun x h k => by
  change x.meaning ∈ frequencyMeaningOf x.element at h; change x.meaning ∈ allowedOf x.element at k
  have e := frequencyOnlyThere h; rw [e] at h k
  have : ∀ m ∈ frequencyMeaningOf "NR Frequency Info", m ∉ allowedOf "NR Frequency Info" := by decide +kernel
  exact this _ h k⟩
theorem arfcnIsPointA_or_valuesMeanWhatTheTextSays : Apart arfcnIsPointA valuesMeanWhatTheTextSays := ⟨fun x h k => by
  change x.meaning ∈ frequencyMeaningOf x.element at h; change x.meaning ∈ meaningsOf x.element at k
  have e := frequencyOnlyThere h; rw [e] at h k
  have : ∀ m ∈ frequencyMeaningOf "NR Frequency Info", m ∉ meaningsOf "NR Frequency Info" := by decide +kernel
  exact this _ h k⟩

end FiveG.Ngap
