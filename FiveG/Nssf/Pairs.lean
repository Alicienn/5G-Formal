import FiveG.Nssf.Subjects

/-! Pairs of rules on the same decision that never apply together, and one that does. -/
namespace FiveG.Nssf

/-- A circumstance does not hold and not hold at once. -/
theorem neverBoth {c : NssfChoice} {x : NssfDecided c} {k : NssfCondition} (h : x.is k = true) (g : x.isNot k = true) : False := nomatch (eq_of_beq h).symm.trans (eq_of_beq g)
/-- An expression is not true and false at once. -/
theorem trueNotFalse {b : Bool} (h : b = true) (g : b = false) : False := nomatch h.symm.trans g

theorem eventsAreNotified_or_noticesAreHeldBack : Apart eventsAreNotified noticesAreHeldBack := ⟨fun _ h k => trueNotFalse k.2 h.2.2.2⟩
theorem nrfMayBeAskedForTheAmfSet_or_knownAmfSetIsNotAskedFor : Apart nrfMayBeAskedForTheAmfSet knownAmfSetIsNotAskedFor := ⟨fun _ h k => neverBoth h.2 k.2⟩
theorem ownSubscriptionMayBeModified_or_otherSubscriptionsAreNotModified : Apart ownSubscriptionMayBeModified otherSubscriptionsAreNotModified := ⟨fun _ h k => k.2.elim (neverBoth h.2.1) (neverBoth h.2.2)⟩
theorem supportedFeatureIsCarriedOut_or_withoutTheFeatureOldRedirection : Apart supportedFeatureIsCarriedOut withoutTheFeatureOldRedirection := ⟨fun _ h k => neverBoth h.2.2 k.2.2.2⟩
/-- No feature is both mandatory and optional. -/
theorem noFeatureIsBoth : ∀ f ∈ redirectionFeatures, f ∉ optionalNssfFeatures := by decide +kernel
theorem extendedRedirectionIsSupported_or_otherNssfFeaturesAreOptional : Apart extendedRedirectionIsSupported otherNssfFeaturesAreOptional := ⟨fun _ h k => noFeatureIsBoth _ h.2 k.2⟩
theorem amfDoesNotSubscribeAtHome_or_replacementIsSubscribedStepByStep : Apart amfDoesNotSubscribeAtHome replacementIsSubscribedStepByStep := ⟨fun x h k => by
  rcases k.2.2 with ⟨_, a, _⟩ | ⟨a, _⟩
  · rw [h.2.2.2] at a; revert a; decide
  · have b := (Bool.and_eq_true _ _ ▸ a : _ ∧ _).2; rw [h.2.1] at b; revert b; decide⟩
theorem operationsServeTheirPurpose_or_updateMayCarryGroups : Apart operationsServeTheirPurpose updateMayCarryGroups := ⟨fun x h k => by
  have a := h.2.1; unfold servesHere at a; rw [k.2.2] at a; exact nomatch a⟩
theorem homeEventsArePassedOn_or_noticesAreHeldBack : Apart homeEventsArePassedOn noticesAreHeldBack := ⟨fun x h k => by
  have a := k.2; unfold noticeExcluded at a
  have s : x.isNot .subscribedToIt = false := by cases g : x.isNot .subscribedToIt with | false => rfl | true => exact (neverBoth h.2.2.2.1 g).elim
  have e : (x.about == statusEvent) = false := by
    cases g : x.about == statusEvent with
    | false => rfl
    | true => have b := h.2.1; rw [eq_of_beq g] at b; revert b; decide
  rw [s, h.2.2.2.2, e] at a; exact nomatch a⟩
def eventsAreNotified_and_homeEventsArePassedOn : Agree eventsAreNotified homeEventsArePassedOn :=
  ⟨{ nfType := "NSSF", about := replacementEvent, told := [(.subscribedToIt, true), (.homeNssfNotified, true), (.snssaiUnavailable, true), (.featureSupported, true)], done := true }, by decide +kernel⟩

end FiveG.Nssf
