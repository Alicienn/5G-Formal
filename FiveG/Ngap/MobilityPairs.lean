import FiveG.Ngap.ContextPairs
import FiveG.Ngap.MobilitySubjects

/-! Pairs of rules about the mobility of the UE (38.413 8.4) that no known situation brings together: they never meet. -/
namespace FiveG.Ngap

theorem actsOnContextRequest_or_actsOnMobility : Apart actsOnContextRequest actsOnMobility := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnMobility_or_actsOnReleaseSuspendOrPaging : Apart actsOnMobility actsOnReleaseSuspendOrPaging := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnMobility_or_mayActOnContext : Apart actsOnMobility mayActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnMobility_or_shouldActOnContext : Apart actsOnMobility shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem smfMayUseIes_or_smfTakesNewValues : Apart smfMayUseIes smfTakesNewValues := ⟨useCasesApart (by decide +kernel)⟩
theorem smfMayUseIes_or_smfUsesIes : Apart smfMayUseIes smfUsesIes := ⟨useCasesApart (by decide +kernel)⟩
/-- An occasion on which an IE is due is none of those on which it is allowed. -/
theorem includesWhatIsDue_or_mayIncludeOrOmit : Apart includesWhatIsDue mayIncludeOrOmit := ⟨fun x h k => by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨a, ha, k⟩ := k
  have := List.all_eq_true.mp (List.all_eq_true.mp (show (iesDue.all fun d => iesAllowed.all fun a => d.2.1 != a.2.1) = true by decide +kernel) d hd) a ha
  simp [h.2.1, k.2.1] at this⟩

end FiveG.Ngap
