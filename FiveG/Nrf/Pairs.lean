import FiveG.Nrf.DecisionSubjects
import FiveG.Nrf.MessageSubjects

/-! Pairs of rules on the same decision that never apply together. -/
namespace FiveG.Nrf

/-- A circumstance does not hold and not hold at once. -/
theorem notBoth {c : NrfChoice} {x : NrfDecided c} {k : NrfCondition} (h : x.is k = true) (g : x.isNot k = true) : False := nomatch (eq_of_beq h).symm.trans (eq_of_beq g)
theorem isNotSo {c : NrfChoice} {x : NrfDecided c} {k : NrfCondition} (g : x.isNot k = true) : x.is k = false := by
  cases h : x.is k with
  | false => rfl
  | true => exact (notBoth h g).elim
theorem noOccasion {x : NrfDecided .notifies} (h : isOccasion x = true) : isNoOccasion x = false := by
  unfold isOccasion at h; cases k : isNoOccasion x with
  | false => rfl
  | true => rw [k] at h; cases h
theorem occasionOrNot {x : NrfDecided .notifies} (h : isOccasion x = true) (k : isNoOccasion x = true) : False := nomatch (noOccasion h).symm.trans k

theorem intermediateNrfHandsOver_or_unknownNextHopEndsTheRequest : Apart intermediateNrfHandsOver unknownNextHopEndsTheRequest := ⟨fun _ h k => notBoth h.2.2 k.2.2⟩
theorem oneUnknownSharedDataIsRead_or_severalUnknownSharedDataAreRead : Apart oneUnknownSharedDataIsRead severalUnknownSharedDataAreRead := ⟨fun _ h k => by have a := k.1; rw [h.1] at a; revert a; decide⟩
theorem registeredNfIsDiscoverable_or_suspendedNfIsNotDiscoverable : Apart registeredNfIsDiscoverable suspendedNfIsNotDiscoverable := ⟨fun _ h k => nomatch h.2.2.symm.trans k.2.2⟩
theorem sharedDataOperationsAreSupported_or_configuredSharedDataNeedNoOperation : Apart sharedDataOperationsAreSupported configuredSharedDataNeedNoOperation := ⟨fun _ h k => notBoth k.2.2.2 h.2.2.2⟩
theorem silentNfIsSuspended_or_nfIsNotSuspendedTooEarly : Apart silentNfIsSuspended nfIsNotSuspendedTooEarly := ⟨fun _ h k => notBoth h.2 k.2.2⟩
theorem unauthorizedSubscriptionIsRejected_or_partlyAuthorizedSetMayBeAccepted : Apart unauthorizedSubscriptionIsRejected partlyAuthorizedSetMayBeAccepted := ⟨fun _ h k => notBoth h.2 k.2.2.2⟩
theorem sameQueryReusesTheResult_or_otherQueriesMayReuseTheResult : Apart sameQueryReusesTheResult otherQueriesMayReuseTheResult := ⟨fun _ h k => notBoth h.1 k.2.2⟩
theorem cachedCompleteProfilesMayServe_or_unauthorizedRequesterIsNotServed : Apart cachedCompleteProfilesMayServe unauthorizedRequesterIsNotServed := ⟨fun _ h k => notBoth h.2.2 k.2.2⟩
theorem telescopicNameIsConfigured_or_seppNameIsConfigured : Apart telescopicNameIsConfigured seppNameIsConfigured := ⟨fun _ h k => by have a := k.2.1; rw [h.2.1] at a; revert a; decide⟩
theorem telescopicNameIsConfigured_or_scpNameIsConfigured : Apart telescopicNameIsConfigured scpNameIsConfigured := ⟨fun _ h k => by have a := k.2.1; rw [h.2.1] at a; revert a; decide⟩
theorem seppNameIsConfigured_or_scpNameIsConfigured : Apart seppNameIsConfigured scpNameIsConfigured := ⟨fun _ h k => notBoth k.2.2.2 h.2.2.2⟩
theorem tlsAuthenticatesTheTokenRequest_or_ndsAuthenticatesTheTokenRequest : Apart tlsAuthenticatesTheTokenRequest ndsAuthenticatesTheTokenRequest := ⟨fun _ h k => notBoth h.2 k.2⟩
theorem otherChecksFollow_or_mismatchEndsTheChecks : Apart otherChecksFollow mismatchEndsTheChecks := ⟨fun _ h k => notBoth h.2.2 k.2.2⟩
theorem unknownVersionsAreBootstrapped_or_bootstrappingMayServeInThePlmn : Apart unknownVersionsAreBootstrapped bootstrappingMayServeInThePlmn := ⟨fun _ h k => by have a := k.1; rw [h.2.1] at a; revert a; decide⟩
theorem upgradedInstanceBecomesUndiscoverable_or_emptiedInstanceMayBeSuspended : Apart upgradedInstanceBecomesUndiscoverable emptiedInstanceMayBeSuspended := ⟨fun _ h k => by have a := k.1; rw [h.1] at a; revert a; decide⟩
theorem canaryNeedsItsConditions_or_canaryRelayNeedsItsConditions : Apart canaryNeedsItsConditions canaryRelayNeedsItsConditions := ⟨fun _ h k => by have a := k.1; rw [h.1] at a; revert a; decide⟩
theorem canaryNeedsItsConditions_or_matchingCanaryIsPreferred : Apart canaryNeedsItsConditions matchingCanaryIsPreferred := ⟨fun _ h k => notBoth k.2.2.1 h.2.2⟩
theorem canaryNeedsItsConditions_or_exclusiveSelectionTakesCanaries : Apart canaryNeedsItsConditions exclusiveSelectionTakesCanaries := ⟨fun _ h k => notBoth k.2.2.2.1 h.2.2⟩
theorem canaryRelayNeedsItsConditions_or_matchingCanaryIsPreferred : Apart canaryRelayNeedsItsConditions matchingCanaryIsPreferred := ⟨fun _ h k => notBoth k.2.2.1 h.2⟩
theorem canaryRelayNeedsItsConditions_or_exclusiveSelectionTakesCanaries : Apart canaryRelayNeedsItsConditions exclusiveSelectionTakesCanaries := ⟨fun _ h k => notBoth k.2.2.2.1 h.2⟩
theorem scpGetsTheInformationOnTheUe_or_headersMayCarryTheUe : Apart scpGetsTheInformationOnTheUe headersMayCarryTheUe := ⟨fun _ h k => by have a := k.1; rw [h.1] at a; revert a; decide⟩
theorem changesOfUnknownServicesAreIgnored_or_otherChangesAreApplied : Apart changesOfUnknownServicesAreIgnored otherChangesAreApplied := ⟨fun _ h k => k.2.elim (notBoth · h.2.1) (notBoth · h.2.2)⟩
theorem selectionInfoIsForOneType_or_selectionInfoIsApplied : Apart selectionInfoIsForOneType selectionInfoIsApplied := ⟨fun _ h k => k.elim (fun a => by rw [h.1] at a; revert a; decide) (notBoth ·.2 h.2)⟩
theorem changesAreNotified_or_expiredSubscriptionsAreNotServed : Apart changesAreNotified expiredSubscriptionsAreNotServed := ⟨fun _ h k => occasionOrNot h.2 (by simp [isNoOccasion, k.2])⟩
theorem changesAreNotified_or_inaccessibleInstancesAreNotNotified : Apart changesAreNotified inaccessibleInstancesAreNotNotified := ⟨fun _ h k => occasionOrNot h.2 (by simp [isNoOccasion, k.2.1, k.2.2])⟩
theorem changesAreNotified_or_otherAuthorizationChangesAreNotNotified : Apart changesAreNotified otherAuthorizationChangesAreNotNotified := ⟨fun _ h k => occasionOrNot h.2 (by simp [isNoOccasion, k.2.1, isNotSo k.2.2.1, isNotSo k.2.2.2])⟩
theorem changesAreNotified_or_canaryRegistrationIsNotNotified : Apart changesAreNotified canaryRegistrationIsNotNotified := ⟨fun _ h k => occasionOrNot h.2 (by simp [isNoOccasion, k.2.1, k.2.2.1, k.2.2.2])⟩

end FiveG.Nrf
