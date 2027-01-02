import FiveG.Sbi.Encoding

/-! The pairs of rules of 29.500 5.2 that no example of a rule settles: these ones never apply together. -/
namespace FiveG.Sbi

/-! ## What the proofs share -/

/-- The sort of a capability, as a number. -/
def SbiCapability.sort : SbiCapability → Nat
  | .processesHeader .. => 0
  | .cacheDirective _ => 1
  | .processesStatus _ => 2
  | .processesDetails _ => 3
  | .generatesStatus _ => 4
  | .forwardsStatus _ => 5
  | .sendsNewOptional => 6
  | .serverPush | .testsConnection true => 7
  | _ => 8
theorem sortsApart {r s : Rule CapabilityTold} {m n : Nat} (h : ∀ x, r.applies x → x.capability.sort = m) (k : ∀ x, s.applies x → x.capability.sort = n) (d : m ≠ n) : Apart r s :=
  ⟨fun x a b => d ((h x a).symm.trans (k x b))⟩
theorem mandatoryHeadersAreProcessed_sort : ∀ x, mandatoryHeadersAreProcessed.applies x → x.capability.sort = 0 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem otherHeadersMayBeProcessed_sort : ∀ x, otherHeadersMayBeProcessed.applies x → x.capability.sort = 0 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem cacheDirectivesAreSupported_sort : ∀ x, cacheDirectivesAreSupported.applies x → x.capability.sort = 1 := fun ⟨_, c, _⟩ h => by
  obtain ⟨u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem statusCodesAreProcessed_sort : ∀ x, statusCodesAreProcessed.applies x → x.capability.sort = 2 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem clientsHandleTheOtherClasses_sort : ∀ x, clientsHandleTheOtherClasses.applies x → x.capability.sort = 2 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem problemDetailsAreProcessed_sort : ∀ x, problemDetailsAreProcessed.applies x → x.capability.sort = 3 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem serversGenerateStatusCodes_sort : ∀ x, serversGenerateStatusCodes.applies x → x.capability.sort = 4 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem relayGeneratesStatusCodes_sort : ∀ x, relayGeneratesStatusCodes.applies x → x.capability.sort = 4 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem newOptionalElementsAreSafe_sort : ∀ x, newOptionalElementsAreSafe.applies x → x.capability.sort = 6 := fun x h => by rw [show x.capability = _ from h]; rfl
theorem relayForwardsStatusCodes_sort : ∀ x, relayForwardsStatusCodes.applies x → x.capability.sort = 5 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem connectionsAreSupported_sort : ∀ x, connectionsAreSupported.applies x → x.capability.sort = 8 := fun ⟨_, c, _⟩ h => by
  cases c with
  | testsConnection b => cases b <;> first | rfl | exact nomatch h
  | _ => first | rfl | exact nomatch h
theorem pushAndServerTestsAreOptional_sort : ∀ x, pushAndServerTestsAreOptional.applies x → x.capability.sort = 7 := fun x h => by
  rcases h with h | h <;> rw [h] <;> rfl

theorem faultyBy {x : RequestOutcome} {f : SbiFinding} (h : f ∈ x.found) (r : isReason f = true) : x.faulty = true := List.any_eq_true.2 ⟨f, h, r⟩
theorem faultyByRejection {x : RequestOutcome} (h : x.found.filterMap rejection ≠ []) : x.faulty = true := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨f, hf, e⟩ := List.mem_filterMap.1 hr
  refine faultyBy hf ?_
  cases f <;> first | rfl | exact nomatch e
theorem faultyByFailure {x : RequestOutcome} (h : x.failures ≠ []) : x.faulty = true := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨f, hf, e⟩ := List.mem_filterMap.1 hr
  refine faultyBy hf ?_
  cases f <;> first | rfl | exact nomatch e
theorem faultyByQuery {x : RequestOutcome} (h : x.unsupportedQuery ≠ []) : x.faulty = true := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨f, hf, e⟩ := List.mem_flatMap.1 hr
  refine faultyBy hf ?_
  cases f with
  | unsupportedQuery l b => cases b <;> first | rfl | exact nomatch e
  | _ => first | rfl | exact nomatch e
theorem noCauseInSuccess {x : RequestOutcome} (h : x.status / 100 = 2) : x.cause = none := ite_eq_left (by omega)
/-- The causes that need `invalidParams` go with 4xx codes. -/
theorem invalidIsRejection {x : RequestOutcome} (h : invalidParametersAreListed.applies x) : x.status / 100 = 4 := by
  obtain ⟨c, _, r, hr, g, s⟩ := h
  have all : ∀ k, ∀ r ∈ causesOf k, r.givesInvalid = true → ∀ n ∈ r.codes, n / 100 = 4 := by
    intro k; cases k <;> decide
  exact all _ r (List.mem_of_find?_eq_some hr) g _ s

/-! ## The pairs -/

theorem userAgentTellsTheType_or_serverHasTheFormat : Apart userAgentTellsTheType serverHasTheFormat := ⟨fun _ h k => nomatch (h.1).symm.trans k.1⟩
theorem userAgentTellsTheType_or_serverNamesAKnownType : Apart userAgentTellsTheType serverNamesAKnownType := ⟨fun _ h k => nomatch (h.1).symm.trans k.1⟩
theorem userAgentTellsTheType_or_ageIsForCachedResponses : Apart userAgentTellsTheType ageIsForCachedResponses := ⟨fun _ h k => nomatch (h.1).symm.trans k.1⟩
theorem userAgentStartsWithTheType_or_serverHasTheFormat : Apart userAgentStartsWithTheType serverHasTheFormat := ⟨fun _ h k => nomatch (h.1).symm.trans k.1⟩
theorem userAgentStartsWithTheType_or_serverNamesAKnownType : Apart userAgentStartsWithTheType serverNamesAKnownType := ⟨fun _ h k => nomatch (h.1).symm.trans k.1⟩
theorem userAgentStartsWithTheType_or_ageIsForCachedResponses : Apart userAgentStartsWithTheType ageIsForCachedResponses := ⟨fun _ h k => nomatch (h.1).symm.trans k.1⟩
theorem serverHasTheFormat_or_prefixMayBeGiven : Apart serverHasTheFormat prefixMayBeGiven := ⟨fun _ h k => nomatch ((Bool.and_eq_true_iff.mp k.1).1).symm.trans h.1⟩
theorem serverHasTheFormat_or_exclusiveTargetHasNoRoutingBinding : Apart serverHasTheFormat exclusiveTargetHasNoRoutingBinding := ⟨fun _ h k => nomatch (k.1).symm.trans h.1⟩
theorem serverHasTheFormat_or_restrictionMayNameTheCallback : Apart serverHasTheFormat restrictionMayNameTheCallback := ⟨fun _ h k => nomatch ((Bool.and_eq_true_iff.mp k.1).1).symm.trans h.1⟩
theorem serverNamesAKnownType_or_prefixMayBeGiven : Apart serverNamesAKnownType prefixMayBeGiven := ⟨fun _ h k => nomatch ((Bool.and_eq_true_iff.mp k.1).1).symm.trans h.1⟩
theorem serverNamesAKnownType_or_exclusiveTargetHasNoRoutingBinding : Apart serverNamesAKnownType exclusiveTargetHasNoRoutingBinding := ⟨fun _ h k => nomatch (k.1).symm.trans h.1⟩
theorem serverNamesAKnownType_or_restrictionMayNameTheCallback : Apart serverNamesAKnownType restrictionMayNameTheCallback := ⟨fun _ h k => nomatch ((Bool.and_eq_true_iff.mp k.1).1).symm.trans h.1⟩
theorem ageIsForCachedResponses_or_prefixMayBeGiven : Apart ageIsForCachedResponses prefixMayBeGiven := ⟨fun _ h k => nomatch ((Bool.and_eq_true_iff.mp k.1).1).symm.trans h.1⟩
theorem ageIsForCachedResponses_or_exclusiveTargetHasNoRoutingBinding : Apart ageIsForCachedResponses exclusiveTargetHasNoRoutingBinding := ⟨fun _ h k => nomatch (k.1).symm.trans h.1⟩
theorem ageIsForCachedResponses_or_restrictionMayNameTheCallback : Apart ageIsForCachedResponses restrictionMayNameTheCallback := ⟨fun _ h k => nomatch ((Bool.and_eq_true_iff.mp k.1).1).symm.trans h.1⟩
theorem instanceIdsAreUuids_or_correlationValuesHaveTheirFormat : Apart instanceIdsAreUuids correlationValuesHaveTheirFormat := ⟨fun x h k => h (by unfold CustomHeader.instances; rw [k.1]; rfl)⟩
theorem capacityMayBeGiven_or_registrationTimersMayBeExtended : Apart capacityMayBeGiven registrationTimersMayBeExtended := ⟨fun _ h k => nomatch h.1.symm.trans k⟩
theorem nextRelayIsNamed_or_seppMayNameTheNextSepp : Apart nextRelayIsNamed seppMayNameTheNextSepp := ⟨fun x h k => by
  obtain ⟨n, hn, h⟩ := h; obtain ⟨s, m, hm, k⟩ := k; cases Option.some.inj (hn.symm.trans hm)
  exact h.elim (fun h => nomatch h.symm.trans k) (fun h => h.2 s)⟩
theorem mandatoryHeadersAreProcessed_or_otherHeadersMayBeProcessed : Apart mandatoryHeadersAreProcessed otherHeadersMayBeProcessed := ⟨fun x h k => by
  obtain ⟨_, u, hu, h⟩ := h; obtain ⟨_, v, hv, k, _⟩ := k; cases Option.some.inj (hu.symm.trans hv); exact nomatch h.symm.trans k⟩
theorem mandatoryHeadersAreProcessed_or_cacheDirectivesAreSupported : Apart mandatoryHeadersAreProcessed cacheDirectivesAreSupported := sortsApart mandatoryHeadersAreProcessed_sort cacheDirectivesAreSupported_sort (by decide)
theorem mandatoryHeadersAreProcessed_or_statusCodesAreProcessed : Apart mandatoryHeadersAreProcessed statusCodesAreProcessed := sortsApart mandatoryHeadersAreProcessed_sort statusCodesAreProcessed_sort (by decide)
theorem mandatoryHeadersAreProcessed_or_problemDetailsAreProcessed : Apart mandatoryHeadersAreProcessed problemDetailsAreProcessed := sortsApart mandatoryHeadersAreProcessed_sort problemDetailsAreProcessed_sort (by decide)
theorem mandatoryHeadersAreProcessed_or_serversGenerateStatusCodes : Apart mandatoryHeadersAreProcessed serversGenerateStatusCodes := sortsApart mandatoryHeadersAreProcessed_sort serversGenerateStatusCodes_sort (by decide)
theorem mandatoryHeadersAreProcessed_or_clientsHandleTheOtherClasses : Apart mandatoryHeadersAreProcessed clientsHandleTheOtherClasses := sortsApart mandatoryHeadersAreProcessed_sort clientsHandleTheOtherClasses_sort (by decide)
theorem mandatoryHeadersAreProcessed_or_newOptionalElementsAreSafe : Apart mandatoryHeadersAreProcessed newOptionalElementsAreSafe := sortsApart mandatoryHeadersAreProcessed_sort newOptionalElementsAreSafe_sort (by decide)
theorem mandatoryHeadersAreProcessed_or_connectionsAreSupported : Apart mandatoryHeadersAreProcessed connectionsAreSupported := sortsApart mandatoryHeadersAreProcessed_sort connectionsAreSupported_sort (by decide)
theorem mandatoryHeadersAreProcessed_or_pushAndServerTestsAreOptional : Apart mandatoryHeadersAreProcessed pushAndServerTestsAreOptional := sortsApart mandatoryHeadersAreProcessed_sort pushAndServerTestsAreOptional_sort (by decide)
theorem otherHeadersMayBeProcessed_or_cacheDirectivesAreSupported : Apart otherHeadersMayBeProcessed cacheDirectivesAreSupported := sortsApart otherHeadersMayBeProcessed_sort cacheDirectivesAreSupported_sort (by decide)
theorem otherHeadersMayBeProcessed_or_statusCodesAreProcessed : Apart otherHeadersMayBeProcessed statusCodesAreProcessed := sortsApart otherHeadersMayBeProcessed_sort statusCodesAreProcessed_sort (by decide)
theorem otherHeadersMayBeProcessed_or_problemDetailsAreProcessed : Apart otherHeadersMayBeProcessed problemDetailsAreProcessed := sortsApart otherHeadersMayBeProcessed_sort problemDetailsAreProcessed_sort (by decide)
theorem otherHeadersMayBeProcessed_or_serversGenerateStatusCodes : Apart otherHeadersMayBeProcessed serversGenerateStatusCodes := sortsApart otherHeadersMayBeProcessed_sort serversGenerateStatusCodes_sort (by decide)
theorem otherHeadersMayBeProcessed_or_clientsHandleTheOtherClasses : Apart otherHeadersMayBeProcessed clientsHandleTheOtherClasses := sortsApart otherHeadersMayBeProcessed_sort clientsHandleTheOtherClasses_sort (by decide)
theorem otherHeadersMayBeProcessed_or_newOptionalElementsAreSafe : Apart otherHeadersMayBeProcessed newOptionalElementsAreSafe := sortsApart otherHeadersMayBeProcessed_sort newOptionalElementsAreSafe_sort (by decide)
theorem otherHeadersMayBeProcessed_or_connectionsAreSupported : Apart otherHeadersMayBeProcessed connectionsAreSupported := sortsApart otherHeadersMayBeProcessed_sort connectionsAreSupported_sort (by decide)
theorem otherHeadersMayBeProcessed_or_pushAndServerTestsAreOptional : Apart otherHeadersMayBeProcessed pushAndServerTestsAreOptional := sortsApart otherHeadersMayBeProcessed_sort pushAndServerTestsAreOptional_sort (by decide)
theorem cacheDirectivesAreSupported_or_statusCodesAreProcessed : Apart cacheDirectivesAreSupported statusCodesAreProcessed := sortsApart cacheDirectivesAreSupported_sort statusCodesAreProcessed_sort (by decide)
theorem cacheDirectivesAreSupported_or_problemDetailsAreProcessed : Apart cacheDirectivesAreSupported problemDetailsAreProcessed := sortsApart cacheDirectivesAreSupported_sort problemDetailsAreProcessed_sort (by decide)
theorem cacheDirectivesAreSupported_or_serversGenerateStatusCodes : Apart cacheDirectivesAreSupported serversGenerateStatusCodes := sortsApart cacheDirectivesAreSupported_sort serversGenerateStatusCodes_sort (by decide)
theorem cacheDirectivesAreSupported_or_clientsHandleTheOtherClasses : Apart cacheDirectivesAreSupported clientsHandleTheOtherClasses := sortsApart cacheDirectivesAreSupported_sort clientsHandleTheOtherClasses_sort (by decide)
theorem cacheDirectivesAreSupported_or_newOptionalElementsAreSafe : Apart cacheDirectivesAreSupported newOptionalElementsAreSafe := sortsApart cacheDirectivesAreSupported_sort newOptionalElementsAreSafe_sort (by decide)
theorem cacheDirectivesAreSupported_or_relayForwardsStatusCodes : Apart cacheDirectivesAreSupported relayForwardsStatusCodes := sortsApart cacheDirectivesAreSupported_sort relayForwardsStatusCodes_sort (by decide)
theorem cacheDirectivesAreSupported_or_relayGeneratesStatusCodes : Apart cacheDirectivesAreSupported relayGeneratesStatusCodes := sortsApart cacheDirectivesAreSupported_sort relayGeneratesStatusCodes_sort (by decide)
theorem cacheDirectivesAreSupported_or_connectionsAreSupported : Apart cacheDirectivesAreSupported connectionsAreSupported := sortsApart cacheDirectivesAreSupported_sort connectionsAreSupported_sort (by decide)
theorem cacheDirectivesAreSupported_or_pushAndServerTestsAreOptional : Apart cacheDirectivesAreSupported pushAndServerTestsAreOptional := sortsApart cacheDirectivesAreSupported_sort pushAndServerTestsAreOptional_sort (by decide)
theorem statusCodesAreProcessed_or_problemDetailsAreProcessed : Apart statusCodesAreProcessed problemDetailsAreProcessed := sortsApart statusCodesAreProcessed_sort problemDetailsAreProcessed_sort (by decide)
theorem statusCodesAreProcessed_or_serversGenerateStatusCodes : Apart statusCodesAreProcessed serversGenerateStatusCodes := sortsApart statusCodesAreProcessed_sort serversGenerateStatusCodes_sort (by decide)
theorem statusCodesAreProcessed_or_newOptionalElementsAreSafe : Apart statusCodesAreProcessed newOptionalElementsAreSafe := sortsApart statusCodesAreProcessed_sort newOptionalElementsAreSafe_sort (by decide)
theorem statusCodesAreProcessed_or_connectionsAreSupported : Apart statusCodesAreProcessed connectionsAreSupported := sortsApart statusCodesAreProcessed_sort connectionsAreSupported_sort (by decide)
theorem statusCodesAreProcessed_or_pushAndServerTestsAreOptional : Apart statusCodesAreProcessed pushAndServerTestsAreOptional := sortsApart statusCodesAreProcessed_sort pushAndServerTestsAreOptional_sort (by decide)
theorem problemDetailsAreProcessed_or_serversGenerateStatusCodes : Apart problemDetailsAreProcessed serversGenerateStatusCodes := sortsApart problemDetailsAreProcessed_sort serversGenerateStatusCodes_sort (by decide)
theorem problemDetailsAreProcessed_or_clientsHandleTheOtherClasses : Apart problemDetailsAreProcessed clientsHandleTheOtherClasses := sortsApart problemDetailsAreProcessed_sort clientsHandleTheOtherClasses_sort (by decide)
theorem problemDetailsAreProcessed_or_newOptionalElementsAreSafe : Apart problemDetailsAreProcessed newOptionalElementsAreSafe := sortsApart problemDetailsAreProcessed_sort newOptionalElementsAreSafe_sort (by decide)
theorem problemDetailsAreProcessed_or_connectionsAreSupported : Apart problemDetailsAreProcessed connectionsAreSupported := sortsApart problemDetailsAreProcessed_sort connectionsAreSupported_sort (by decide)
theorem problemDetailsAreProcessed_or_pushAndServerTestsAreOptional : Apart problemDetailsAreProcessed pushAndServerTestsAreOptional := sortsApart problemDetailsAreProcessed_sort pushAndServerTestsAreOptional_sort (by decide)
theorem serversGenerateStatusCodes_or_clientsHandleTheOtherClasses : Apart serversGenerateStatusCodes clientsHandleTheOtherClasses := sortsApart serversGenerateStatusCodes_sort clientsHandleTheOtherClasses_sort (by decide)
theorem serversGenerateStatusCodes_or_newOptionalElementsAreSafe : Apart serversGenerateStatusCodes newOptionalElementsAreSafe := sortsApart serversGenerateStatusCodes_sort newOptionalElementsAreSafe_sort (by decide)
theorem serversGenerateStatusCodes_or_connectionsAreSupported : Apart serversGenerateStatusCodes connectionsAreSupported := sortsApart serversGenerateStatusCodes_sort connectionsAreSupported_sort (by decide)
theorem serversGenerateStatusCodes_or_pushAndServerTestsAreOptional : Apart serversGenerateStatusCodes pushAndServerTestsAreOptional := sortsApart serversGenerateStatusCodes_sort pushAndServerTestsAreOptional_sort (by decide)
theorem clientsHandleTheOtherClasses_or_newOptionalElementsAreSafe : Apart clientsHandleTheOtherClasses newOptionalElementsAreSafe := sortsApart clientsHandleTheOtherClasses_sort newOptionalElementsAreSafe_sort (by decide)
theorem clientsHandleTheOtherClasses_or_connectionsAreSupported : Apart clientsHandleTheOtherClasses connectionsAreSupported := sortsApart clientsHandleTheOtherClasses_sort connectionsAreSupported_sort (by decide)
theorem clientsHandleTheOtherClasses_or_pushAndServerTestsAreOptional : Apart clientsHandleTheOtherClasses pushAndServerTestsAreOptional := sortsApart clientsHandleTheOtherClasses_sort pushAndServerTestsAreOptional_sort (by decide)
theorem newOptionalElementsAreSafe_or_connectionsAreSupported : Apart newOptionalElementsAreSafe connectionsAreSupported := sortsApart newOptionalElementsAreSafe_sort connectionsAreSupported_sort (by decide)
theorem newOptionalElementsAreSafe_or_pushAndServerTestsAreOptional : Apart newOptionalElementsAreSafe pushAndServerTestsAreOptional := sortsApart newOptionalElementsAreSafe_sort pushAndServerTestsAreOptional_sort (by decide)
theorem relayForwardsStatusCodes_or_relayGeneratesStatusCodes : Apart relayForwardsStatusCodes relayGeneratesStatusCodes := sortsApart relayForwardsStatusCodes_sort relayGeneratesStatusCodes_sort (by decide)
theorem relayForwardsStatusCodes_or_connectionsAreSupported : Apart relayForwardsStatusCodes connectionsAreSupported := sortsApart relayForwardsStatusCodes_sort connectionsAreSupported_sort (by decide)
theorem relayForwardsStatusCodes_or_pushAndServerTestsAreOptional : Apart relayForwardsStatusCodes pushAndServerTestsAreOptional := sortsApart relayForwardsStatusCodes_sort pushAndServerTestsAreOptional_sort (by decide)
theorem relayGeneratesStatusCodes_or_connectionsAreSupported : Apart relayGeneratesStatusCodes connectionsAreSupported := sortsApart relayGeneratesStatusCodes_sort connectionsAreSupported_sort (by decide)
theorem relayGeneratesStatusCodes_or_pushAndServerTestsAreOptional : Apart relayGeneratesStatusCodes pushAndServerTestsAreOptional := sortsApart relayGeneratesStatusCodes_sort pushAndServerTestsAreOptional_sort (by decide)
theorem connectionsAreSupported_or_pushAndServerTestsAreOptional : Apart connectionsAreSupported pushAndServerTestsAreOptional := sortsApart connectionsAreSupported_sort pushAndServerTestsAreOptional_sort (by decide)
theorem nfRejectsWithTheRightCode_or_patchResultMayBeGiven : Apart nfRejectsWithTheRightCode patchResultMayBeGiven := ⟨fun _ h k => nomatch (faultyByRejection h.2).symm.trans (k.2.2.2.1)⟩
theorem relayRejectsTooLarge_or_relayMayRedirect : Apart relayRejectsTooLarge relayMayRedirect := ⟨fun _ h k => nomatch (faultyBy h.2 rfl).symm.trans (k.2.2.2)⟩
theorem loopIsRejected_or_relayMayRedirect : Apart loopIsRejected relayMayRedirect := ⟨fun _ h k => nomatch (faultyBy h.2 rfl).symm.trans (k.2.2.2)⟩
theorem excessiveTrafficIsRejected_or_relayMayRedirect : Apart excessiveTrafficIsRejected relayMayRedirect := ⟨fun _ h k => nomatch (faultyBy h.2.1 rfl).symm.trans (k.2.2.2)⟩
theorem nonCompliantRequestIsRejected_or_patchResultMayBeGiven : Apart nonCompliantRequestIsRejected patchResultMayBeGiven := ⟨fun _ h k => nomatch (faultyBy h.2 rfl).symm.trans (k.2.2.2.1)⟩
theorem failureIsTold_or_relayMayRedirect : Apart failureIsTold relayMayRedirect := ⟨fun _ h k => nomatch (faultyByFailure h.2.1).symm.trans (k.2.2.2)⟩
theorem failureIsTold_or_patchResultMayBeGiven : Apart failureIsTold patchResultMayBeGiven := ⟨fun _ h k => nomatch (faultyByFailure h.2.1).symm.trans (k.2.2.2.1)⟩
theorem causeGoesWithItsCode_or_patchResultMayBeGiven : Apart causeGoesWithItsCode patchResultMayBeGiven := ⟨fun x h k => by
  obtain ⟨c, h, _⟩ := h; exact nomatch h.symm.trans (noCauseInSuccess k.2.2.2.2)⟩
theorem invalidParametersAreListed_or_congestionMayHaveRetryAfter : Apart invalidParametersAreListed congestionMayHaveRetryAfter := ⟨fun x h k => by
  have a := invalidIsRejection h; have b := k.1; omega⟩
theorem invalidParametersAreListed_or_relayMayRedirect : Apart invalidParametersAreListed relayMayRedirect := ⟨fun x h k => by
  have a := invalidIsRejection h; have b := k.2.1; omega⟩
theorem invalidParametersAreListed_or_patchResultMayBeGiven : Apart invalidParametersAreListed patchResultMayBeGiven := ⟨fun x h k => by
  obtain ⟨c, h, _⟩ := h; exact nomatch h.symm.trans (noCauseInSuccess k.2.2.2.2)⟩
theorem congestionMayHaveRetryAfter_or_relayMayRedirect : Apart congestionMayHaveRetryAfter relayMayRedirect := ⟨fun x h k => by
  have a := h.1; have b := k.2.1; omega⟩
theorem congestionMayHaveRetryAfter_or_patchResultMayBeGiven : Apart congestionMayHaveRetryAfter patchResultMayBeGiven := ⟨fun x h k => by
  have a := h.1; have b := k.2.2.2.2; omega⟩
theorem statusIsOfTheTables_or_patchResultMayBeGiven : Apart statusIsOfTheTables patchResultMayBeGiven := ⟨fun x h k => by
  have a := h.2; have b := k.2.2.2.2; omega⟩
theorem patchResultMayBeGiven_or_unsupportedQueryIsHandled : Apart patchResultMayBeGiven unsupportedQueryIsHandled := ⟨fun _ h k => nomatch (faultyByQuery k.2.2).symm.trans (h.2.2.2.1)⟩
theorem restIsProcessed_or_unknownElementsMayBeDiscarded : Apart restIsProcessed unknownElementsMayBeDiscarded := ⟨fun _ h k => nomatch h.2.2.symm.trans k.2.2⟩
theorem restIsProcessed_or_nonCompliantResponseStops : Apart restIsProcessed nonCompliantResponseStops := ⟨fun _ h k => h.2.1 k.2.1⟩
theorem restIsProcessed_or_unknownAttributesOfAPatch : Apart restIsProcessed unknownAttributesOfAPatch := ⟨fun x h k => by
  obtain ⟨_, b, _, _, k⟩ := k; rw [h.2.2] at k; cases k⟩
theorem restIsProcessed_or_unsupportedPatchIsIgnored : Apart restIsProcessed unsupportedPatchIsIgnored := ⟨fun _ h k => nomatch h.2.2.symm.trans k.2.2⟩
theorem unknownElementsMayBeDiscarded_or_nonCompliantResponseStops : Apart unknownElementsMayBeDiscarded nonCompliantResponseStops := ⟨fun _ h k => h.2.1 k.2.1⟩
theorem unknownElementsMayBeDiscarded_or_unknownAttributesOfAPatch : Apart unknownElementsMayBeDiscarded unknownAttributesOfAPatch := ⟨fun x h k => by
  obtain ⟨_, b, _, _, k⟩ := k; rw [h.2.2] at k; cases k⟩
theorem unknownElementsMayBeDiscarded_or_unsupportedPatchIsIgnored : Apart unknownElementsMayBeDiscarded unsupportedPatchIsIgnored := ⟨fun _ h k => nomatch h.2.2.symm.trans k.2.2⟩
theorem nonCompliantResponseStops_or_unknownAttributesOfAPatch : Apart nonCompliantResponseStops unknownAttributesOfAPatch := ⟨fun _ h k => nomatch h.1.symm.trans k.1⟩
theorem nonCompliantResponseStops_or_unsupportedPatchIsIgnored : Apart nonCompliantResponseStops unsupportedPatchIsIgnored := ⟨fun _ h k => nomatch h.1.symm.trans k.1⟩
theorem unknownAttributesOfAPatch_or_unsupportedPatchIsIgnored : Apart unknownAttributesOfAPatch unsupportedPatchIsIgnored := ⟨fun x k h => by
  obtain ⟨_, b, _, _, k⟩ := k; rw [h.2.2] at k; cases k⟩
theorem unlistedSuccessIsTreatedAs200Or204_or_unrecognizedCodeIsTheClass : Apart unlistedSuccessIsTreatedAs200Or204 unrecognizedCodeIsTheClass := ⟨fun x h k => by
  have k := k.2; rw [h.1] at k; revert k; decide⟩
theorem notAllConnectionsAreExhausted_or_shutdownIsWithoutError : Apart notAllConnectionsAreExhausted shutdownIsWithoutError := ⟨fun _ h k => nomatch h.symm.trans k⟩
theorem notAllConnectionsAreExhausted_or_streamsInProgressAreFinished : Apart notAllConnectionsAreExhausted streamsInProgressAreFinished := ⟨fun _ h k => nomatch h.symm.trans k⟩
theorem shutdownIsWithoutError_or_streamsInProgressAreFinished : Apart shutdownIsWithoutError streamsInProgressAreFinished := ⟨fun _ h k => nomatch h.symm.trans k⟩
theorem idempotentRequestsMayBeRetried_or_conditionalRequestsMayProtect : Apart idempotentRequestsMayBeRetried conditionalRequestsMayProtect := ⟨fun _ h k => nomatch h.1.symm.trans k⟩
theorem uriComponentsAreEncoded_or_formBodiesAreEncoded : Apart uriComponentsAreEncoded formBodiesAreEncoded := ⟨fun _ h k => h k⟩
theorem formBodiesAreEncoded_or_reservedCharactersStayDelimiters : Apart formBodiesAreEncoded reservedCharactersStayDelimiters := ⟨fun _ h k => nomatch h.symm.trans k⟩

end FiveG.Sbi
