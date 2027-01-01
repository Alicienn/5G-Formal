import FiveG.Ausf.Subjects

/-! Pairs of rules on the same decision that never apply together, and one that does. -/
namespace FiveG.Ausf

/-- A circumstance does not hold and not hold at once. -/
theorem ausfNeverBoth {c : AusfChoice} {x : AusfDecided c} {k : AusfCondition} (h : x.is k = true) (g : x.isNot k = true) : False := nomatch (eq_of_beq h).symm.trans (eq_of_beq g)
/-- An expression is not true and false at once. -/
theorem ausfTrueNotFalse {b : Bool} (h : b = true) (g : b = false) : False := nomatch h.symm.trans g

/-- No feature of the AUSF is both mandatory and optional. -/
theorem noAusfFeatureIsBoth : ∀ f ∈ ausfRedirectionFeatures, f ∉ ausfTransparentFeatures := by decide +kernel
theorem ausfExtendedRedirectionIsSupported_or_transparentFeaturesAreOptional : Apart ausfExtendedRedirectionIsSupported transparentFeaturesAreOptional :=
  ⟨fun _ h k => noAusfFeatureIsBoth _ h.2 k.2⟩
theorem ausfFeatureIsCarriedOut_or_ausfOldRedirectionWithoutTheFeature : Apart ausfFeatureIsCarriedOut ausfOldRedirectionWithoutTheFeature := ⟨fun _ h k => ausfNeverBoth h.2.2 k.2.2.2⟩
theorem staleContextIsCleared_or_latestKausfIsNotCleared : Apart staleContextIsCleared latestKausfIsNotCleared := ⟨fun _ h k => ausfTrueNotFalse k.2.2.1 h.2.2.2⟩
theorem oneSubresourcePerUe_or_subresourceIsCreated : Apart oneSubresourcePerUe subresourceIsCreated := ⟨fun _ h k => ausfNeverBoth h.2.2 k.2.2.2⟩
theorem contextMayBeClearedAfterDeregistration_or_latestKausfIsNotCleared : Apart contextMayBeClearedAfterDeregistration latestKausfIsNotCleared := ⟨fun _ h k => h.2.2.2 ⟨k.2.2.1, k.2.2.2⟩⟩
theorem otherEapMethodsMayBeUsed_or_eapMethodsNeedTheirAnnex : Apart otherEapMethodsMayBeUsed eapMethodsNeedTheirAnnex := ⟨fun x h k => by
  rcases h.2 with ⟨a, _, b⟩ | ⟨a, _, b⟩ <;> rcases k.2 with ⟨c, d⟩ | ⟨c, d⟩
  · exact ausfTrueNotFalse d b
  · rw [a] at c; exact nomatch c
  · rw [a] at c; exact nomatch c
  · exact ausfTrueNotFalse d b⟩
def staleContextIsCleared_and_contextMayBeClearedAfterDeregistration : Agree staleContextIsCleared contextMayBeClearedAfterDeregistration :=
  ⟨{ nfType := "UDM", told := [(.authenticatedViaAnotherAusf, true), (.noLongerRegistered, true)], done := true }, by decide +kernel⟩

end FiveG.Ausf
