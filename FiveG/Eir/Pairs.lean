import FiveG.Eir.Subjects

/-! Pairs of rules on the same decision that never apply together. -/
namespace FiveG.Eir

/-- A circumstance does not hold and not hold at once. -/
theorem eirNeverBoth {c : EirChoice} {x : EirDecided c} {k : EirCondition} (h : x.is k = true) (g : x.isNot k = true) : False := nomatch (eq_of_beq h).symm.trans (eq_of_beq g)

theorem eirRedirectionFeatureIsCarriedOut_or_eirOldRedirectionWithoutTheFeature : Apart eirRedirectionFeatureIsCarriedOut eirOldRedirectionWithoutTheFeature := ⟨fun _ h k => eirNeverBoth h.2.2.2 k.2.2.2⟩

end FiveG.Eir
