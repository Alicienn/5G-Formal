import FiveG.Ngap.Pairs
import FiveG.Ngap.ContextSubjects

/-! Pairs of rules about the UE context (38.413 8.3) that no known situation brings together: they never meet. -/
namespace FiveG.Ngap

/-- Two lists of cases have no case in common: message, path or action differ. -/
def ActionCase.disjoint (a b : List ActionCase) : Bool := a.all fun x => b.all fun y => x.message != y.message || x.path != y.path || x.action != y.action
theorem actionCasesApart {a b : List ActionCase} (d : ActionCase.disjoint a b = true) (x : Doing) : (∃ c ∈ a, c.covers x = true) → ¬ ∃ c ∈ b, c.covers x = true := by
  rintro ⟨c, hc, h⟩ ⟨e, he, k⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp d c hc) e he
  simp only [ActionCase.covers, Bool.and_eq_true, beq_iff_eq] at h k
  simp [h.1.1.1.1, h.1.1.1.2, h.1.1.2, k.1.1.1.1, k.1.1.1.2, k.1.1.2] at this

/-- What a list of cases asks to be used is never to be ignored: another message or path, or it needs the circumstance without which the IE is ignored. -/
def usedOnlyWhenNotIgnored (ignored : List IgnoreCase) (a : List UseCase) : Bool := ignored.all fun i => a.all fun c => i.message != c.message || i.path != c.path || i.unless_.any c.when_.contains
theorem ignoredOrUsed {ignored : List IgnoreCase} {a : List UseCase} (d : usedOnlyWhenNotIgnored ignored a = true) (x : Use) : (∃ i ∈ ignored, i.covers x = true) → ¬ ∃ c ∈ a, c.covers x = true := by
  rintro ⟨i, hi, h⟩ ⟨c, hc, k⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp d i hi) c hc
  simp only [IgnoreCase.covers, UseCase.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h k
  simp only [h.1.1, h.1.2, k.1.1.1.1, k.1.1.1.2, bne_self_eq_false, Bool.false_or, Option.any_eq_true] at this
  obtain ⟨n, hn, m⟩ := this
  have held := k.1.2 n (by simpa using m)
  simp [hn] at h
  exact h.2 (by simpa using held)
/-- No IE to be ignored is at one of these paths. -/
theorem ignoredNotAt {ignored : List IgnoreCase} {p : List (List String)} (d : (ignored.all fun c => !p.contains c.path) = true) (x : Use) (h : ∃ c ∈ ignored, c.covers x = true) : x.path ∉ p := by
  obtain ⟨c, hc, h⟩ := h
  have := List.all_eq_true.mp d c hc
  simp only [IgnoreCase.covers, Bool.and_eq_true, beq_iff_eq] at h
  simpa [h.1.2] using this

theorem actsOnContextRequest_or_actsOnReleaseSuspendOrPaging : Apart actsOnContextRequest actsOnReleaseSuspendOrPaging := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnContextRequest_or_mayActOnContext : Apart actsOnContextRequest mayActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnContextRequest_or_shouldActOnContext : Apart actsOnContextRequest shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnReleaseSuspendOrPaging_or_mayActOnContext : Apart actsOnReleaseSuspendOrPaging mayActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnReleaseSuspendOrPaging_or_shouldActOnContext : Apart actsOnReleaseSuspendOrPaging shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsAsDefined_or_mayActOnContext : Apart amfActsAsDefined mayActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsAsDefined_or_shouldActOnContext : Apart amfActsAsDefined shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem mayActOnContext_or_shouldActOnContext : Apart mayActOnContext shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem ignoresContextIes_or_mayUseIes : Apart ignoresContextIes mayUseIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresContextIes_or_usesFlowIes : Apart ignoresContextIes usesFlowIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresContextIes_or_usesSessionIes : Apart ignoresContextIes usesSessionIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresContextIes_or_usesUeIes : Apart ignoresContextIes usesUeIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem amfMayUseIes_or_amfUsesIes : Apart amfMayUseIes amfUsesIes := ⟨useCasesApart (by decide +kernel)⟩
theorem commonNetworkInstancePrevails_or_ignoresContextIes : Apart commonNetworkInstancePrevails ignoresContextIes :=
  ⟨fun x h k => ignoredNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem extendedOldAmfPrevails_or_ignoresContextIes : Apart extendedOldAmfPrevails ignoresContextIes := ⟨fun x h k => ignoredNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩

end FiveG.Ngap
