import FiveG.Sbi.IndirectSubjects
import FiveG.Sbi.Pairs

/-! The pairs of rules of 29.500 6.10 and 6.12 that no example of a rule settles: these ones never apply together. -/
namespace FiveG.Sbi

theorem scpSupportsTheFactors_sort : ∀ x, scpSupportsTheFactors.applies x → x.capability.sort = 0 := fun ⟨_, c, _⟩ h => by
  obtain ⟨_, u, hu, _⟩ := h; cases c <;> first | rfl | exact nomatch hu
theorem scpSupportsTheFactors_or_cacheDirectivesAreSupported : Apart scpSupportsTheFactors cacheDirectivesAreSupported := sortsApart scpSupportsTheFactors_sort cacheDirectivesAreSupported_sort (by decide)
theorem scpSupportsTheFactors_or_relayForwardsStatusCodes : Apart scpSupportsTheFactors relayForwardsStatusCodes := sortsApart scpSupportsTheFactors_sort relayForwardsStatusCodes_sort (by decide)
theorem scpSupportsTheFactors_or_relayGeneratesStatusCodes : Apart scpSupportsTheFactors relayGeneratesStatusCodes := sortsApart scpSupportsTheFactors_sort relayGeneratesStatusCodes_sort (by decide)
theorem scpSupportsTheFactors_or_connectionsAreSupported : Apart scpSupportsTheFactors connectionsAreSupported := sortsApart scpSupportsTheFactors_sort connectionsAreSupported_sort (by decide)
theorem scpSupportsTheFactors_or_pushAndServerTestsAreOptional : Apart scpSupportsTheFactors pushAndServerTestsAreOptional := sortsApart scpSupportsTheFactors_sort pushAndServerTestsAreOptional_sort (by decide)

theorem pathChangeIsNotFollowed_or_scpMayFollowTheRedirection : Apart pathChangeIsNotFollowed scpMayFollowTheRedirection := ⟨fun x h k => by grind [Decided.is, Decided.isNot]⟩
theorem newInstanceIsNamed_or_newServiceInstanceMayBeNamed : Apart newInstanceIsNamed newServiceInstanceMayBeNamed := ⟨fun x h k => by grind [About.is, About.isNot]⟩
theorem missingScopeNeedsANewToken_or_targetScpRequestsTheToken : Apart missingScopeNeedsANewToken targetScpRequestsTheToken := ⟨fun x h k => by grind [Decided.is, Decided.isNot]⟩
theorem scpFetchesTheMissingToken_or_scpMayTryANewToken : Apart scpFetchesTheMissingToken scpMayTryANewToken := ⟨fun x h k => by grind [Decided.is, Decided.isNot]⟩
theorem addressedRequestMayGoToAnScp_or_reselectableRequestGoesToAnScp : Apart addressedRequestMayGoToAnScp reselectableRequestGoesToAnScp := ⟨fun x h k => by grind⟩
theorem knownScpRoutingMayDoWithoutTls_or_tlsNeedsTheKnownScpRouting : Apart knownScpRoutingMayDoWithoutTls tlsNeedsTheKnownScpRouting := ⟨fun x h k => by grind [Decided.is, Decided.isNot]⟩

theorem errorIsNoRequest {x : SbiSent} (h : x.isError = true) : x.isRequest = false := by
  cases hr : x.response with
  | none => simp [SbiSent.isError, SbiSent.status, hr] at h
  | some r => simp [SbiSent.isRequest, hr]
theorem relayedErrorNamesTheRelay_or_scpForwardsTheKey : Apart relayedErrorNamesTheRelay scpForwardsTheKey := ⟨fun x h k => by have := errorIsNoRequest h.2; grind⟩
theorem relayedErrorNamesTheRelay_or_scpForwardsUserAgent : Apart relayedErrorNamesTheRelay scpForwardsUserAgent := ⟨fun x h k => by have := errorIsNoRequest h.2; grind⟩
theorem relayedErrorNamesTheRelay_or_networkIdIsNotInsertedTwice : Apart relayedErrorNamesTheRelay networkIdIsNotInsertedTwice := ⟨fun x h k => by have := errorIsNoRequest h.2; grind⟩
/-- An SCP forwards an error response, and updates 3gpp-Sbi-NF-Peer-Info in it. -/
def relayedErrorNamesTheRelay_with_relaysMayUpdatePeers : Agree relayedErrorNamesTheRelay relaysMayUpdatePeers :=
  ⟨scpAnswers 404 [("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceB)] [("via", "2.0 SCP-scp1.example.com"), ("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceB ++ "; srcscp=SCP-scp1.example.com")],
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

end FiveG.Sbi
