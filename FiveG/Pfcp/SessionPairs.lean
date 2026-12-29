import FiveG.Pfcp.SessionSubjects

/-! Pairs of rules of the PFCP sessions, and of the notes of the node related messages, that no example settles: they agree in the situation written here, or never meet. -/
namespace FiveG.Pfcp

/-- A modification with a rule that is not there, refused with the Rule ID of this rule. -/
def refusedForBoth : SessionAnswer := { request := .sessionModificationRequest, failed := some (1, 6), unknownRule := true, partialAnnounced := some true, cause := 73, failedRule := some (1, 6) }
/-- The first inactivity timer of a session, given because the timer of the slice was updated. -/
def firstTimer : InactivityTimerSent := ⟨true, some 120, false, some 120⟩

theorem no_use {u : RuleUse} {a b : List RuleUse} (h : u ∈ a) (k : u ∈ b) (d : ∀ x ∈ a, x ∉ b) : False := d u h k
theorem header_use {x : ProvisionSeen} (h : headerRemovalTowardsTheCpFunction.applies x) : x.what.use ∈ [.toBuffer, .ciotData, .uePackets] := by
  rcases h.2 with h | h
  · exact List.mem_append_left [.uePackets] h
  · simp [h.1]

/-! ## AddressUsed -/

theorem anyAddressFoundMayServeLater_setupGoesToAnAddressFound : Apart anyAddressFoundMayServeLater setupGoesToAnAddressFound := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## ClassifierChange -/

theorem classifierMayBeInserted_classifierMayBeRemoved : Apart classifierMayBeInserted classifierMayBeRemoved := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem classifierMayBeRemoved_classifierNeedsItsPduSessionType : Apart classifierMayBeRemoved classifierNeedsItsPduSessionType := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## CpAllocationAnswered -/

theorem cpAllocationIsRefused_restorationKeepsItsFteids : Apart cpAllocationIsRefused restorationKeepsItsFteids := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## RulesHeld -/

theorem deletionLeavesNothing_refusedRequestChangesNothing : Apart deletionLeavesNothing refusedRequestChangesNothing := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem deletionLeavesNothing_requestedRulesAreStored : Apart deletionLeavesNothing requestedRulesAreStored := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem refusedRequestChangesNothing_requestedRulesAreStored : Apart refusedRequestChangesNothing requestedRulesAreStored := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## ForwardedPacket -/

theorem extensionHeadersAreKept_whatTheSharedTunnelCarries : Apart extensionHeadersAreKept whatTheSharedTunnelCarries := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem onlyTheTunnelHeaderIsAdded_whatTheSharedTunnelCarries : Apart onlyTheTunnelHeaderIsAdded whatTheSharedTunnelCarries := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## PrefixProvisioned -/

theorem delegatedPrefixIsProvisioned_otherPrefixLengthIsIndicated : Apart delegatedPrefixIsProvisioned otherPrefixLengthIsIndicated := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## ProvisionSeen -/

theorem endMarkersAreForwardedUnchanged_farTowardsTheCpFunction : Apart endMarkersAreForwardedUnchanged farTowardsTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem endMarkersAreForwardedUnchanged_farTowardsTheRan : Apart endMarkersAreForwardedUnchanged farTowardsTheRan := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem endMarkersAreForwardedUnchanged_forwardingFromEps : Apart endMarkersAreForwardedUnchanged forwardingFromEps := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem endMarkersAreForwardedUnchanged_forwardingToEps : Apart endMarkersAreForwardedUnchanged forwardingToEps := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem endMarkersAreForwardedUnchanged_headerRemovalTowardsTheCpFunction : Apart endMarkersAreForwardedUnchanged headerRemovalTowardsTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (header_use k) (by decide)⟩
theorem endMarkersAreForwardedUnchanged_interceptedTrafficIsDuplicated : Apart endMarkersAreForwardedUnchanged interceptedTrafficIsDuplicated := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem endMarkersAreForwardedUnchanged_pdrTowardsTheCpFunctionMatchesItsDirection : Apart endMarkersAreForwardedUnchanged pdrTowardsTheCpFunctionMatchesItsDirection := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem farTowardsTheCpFunction_farTowardsTheRan : Apart farTowardsTheCpFunction farTowardsTheRan := ⟨fun _ h k => no_use h (List.mem_singleton.mpr k) (by decide)⟩
theorem farTowardsTheCpFunction_forwardingFromEps : Apart farTowardsTheCpFunction forwardingFromEps := ⟨fun _ h k => no_use h (List.mem_singleton.mpr k) (by decide)⟩
theorem farTowardsTheCpFunction_forwardingToEps : Apart farTowardsTheCpFunction forwardingToEps := ⟨fun _ h k => no_use h (List.mem_singleton.mpr k) (by decide)⟩
theorem farTowardsTheCpFunction_fromTheCpFunctionMayBeMeasured : Apart farTowardsTheCpFunction fromTheCpFunctionMayBeMeasured := ⟨fun _ h k => no_use h k (by decide)⟩
theorem farTowardsTheCpFunction_interceptedTrafficIsDuplicated : Apart farTowardsTheCpFunction interceptedTrafficIsDuplicated := ⟨fun _ h k => no_use h (List.mem_singleton.mpr k) (by decide)⟩
theorem farTowardsTheCpFunction_pdrFromTheCpFunction : Apart farTowardsTheCpFunction pdrFromTheCpFunction := ⟨fun _ h k => no_use h k (by decide)⟩
theorem farTowardsTheRan_forwardingFromEps : Apart farTowardsTheRan forwardingFromEps := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem farTowardsTheRan_forwardingToEps : Apart farTowardsTheRan forwardingToEps := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem farTowardsTheRan_headerRemovalTowardsTheCpFunction : Apart farTowardsTheRan headerRemovalTowardsTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (header_use k) (by decide)⟩
theorem farTowardsTheRan_interceptedTrafficIsDuplicated : Apart farTowardsTheRan interceptedTrafficIsDuplicated := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem farTowardsTheRan_pdrTowardsTheCpFunctionMatchesItsDirection : Apart farTowardsTheRan pdrTowardsTheCpFunctionMatchesItsDirection := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem forwardingFromEps_forwardingToEps : Apart forwardingFromEps forwardingToEps := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem forwardingFromEps_fromTheCpFunctionMayBeMeasured : Apart forwardingFromEps fromTheCpFunctionMayBeMeasured := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem forwardingFromEps_headerRemovalTowardsTheCpFunction : Apart forwardingFromEps headerRemovalTowardsTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (header_use k) (by decide)⟩
theorem forwardingFromEps_interceptedTrafficIsDuplicated : Apart forwardingFromEps interceptedTrafficIsDuplicated := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem forwardingFromEps_pdrFromTheCpFunction : Apart forwardingFromEps pdrFromTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem forwardingFromEps_pdrTowardsTheCpFunctionMatchesItsDirection : Apart forwardingFromEps pdrTowardsTheCpFunctionMatchesItsDirection := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem forwardingToEps_fromTheCpFunctionMayBeMeasured : Apart forwardingToEps fromTheCpFunctionMayBeMeasured := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem forwardingToEps_headerRemovalTowardsTheCpFunction : Apart forwardingToEps headerRemovalTowardsTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (header_use k) (by decide)⟩
theorem forwardingToEps_interceptedTrafficIsDuplicated : Apart forwardingToEps interceptedTrafficIsDuplicated := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) (List.mem_singleton.mpr k) (by decide)⟩
theorem forwardingToEps_pdrFromTheCpFunction : Apart forwardingToEps pdrFromTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem forwardingToEps_pdrTowardsTheCpFunctionMatchesItsDirection : Apart forwardingToEps pdrTowardsTheCpFunctionMatchesItsDirection := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem fromTheCpFunctionMayBeMeasured_headerRemovalTowardsTheCpFunction : Apart fromTheCpFunctionMayBeMeasured headerRemovalTowardsTheCpFunction := ⟨fun _ h k => no_use h (header_use k) (by decide)⟩
theorem fromTheCpFunctionMayBeMeasured_interceptedTrafficIsDuplicated : Apart fromTheCpFunctionMayBeMeasured interceptedTrafficIsDuplicated := ⟨fun _ h k => no_use h (List.mem_singleton.mpr k) (by decide)⟩
theorem fromTheCpFunctionMayBeMeasured_pdrTowardsTheCpFunctionMatchesItsDirection : Apart fromTheCpFunctionMayBeMeasured pdrTowardsTheCpFunctionMatchesItsDirection := ⟨fun _ h k => no_use h k (by decide)⟩
theorem headerRemovalTowardsTheCpFunction_interceptedTrafficIsDuplicated : Apart headerRemovalTowardsTheCpFunction interceptedTrafficIsDuplicated := ⟨fun _ h k => no_use (header_use h) (List.mem_singleton.mpr k) (by decide)⟩
theorem headerRemovalTowardsTheCpFunction_pdrFromTheCpFunction : Apart headerRemovalTowardsTheCpFunction pdrFromTheCpFunction := ⟨fun _ h k => no_use (header_use h) k (by decide)⟩
theorem interceptedTrafficIsDuplicated_pdrFromTheCpFunction : Apart interceptedTrafficIsDuplicated pdrFromTheCpFunction := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem interceptedTrafficIsDuplicated_pdrTowardsTheCpFunctionMatchesItsDirection : Apart interceptedTrafficIsDuplicated pdrTowardsTheCpFunctionMatchesItsDirection := ⟨fun _ h k => no_use (List.mem_singleton.mpr h) k (by decide)⟩
theorem pdrFromTheCpFunction_pdrTowardsTheCpFunctionMatchesItsDirection : Apart pdrFromTheCpFunction pdrTowardsTheCpFunctionMatchesItsDirection := ⟨fun _ h k => no_use h k (by decide)⟩

/-! ## SessionAnswer -/

theorem establishmentShouldBeAcceptedInPart_failedModificationIsExplained : Apart establishmentShouldBeAcceptedInPart failedModificationIsExplained := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem establishmentShouldBeAcceptedInPart_modificationIsAcceptedInPart : Apart establishmentShouldBeAcceptedInPart modificationIsAcceptedInPart := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem establishmentShouldBeAcceptedInPart_unknownRuleIsRefused : Apart establishmentShouldBeAcceptedInPart unknownRuleIsRefused := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem failedEstablishmentNamesTheRule_failedModificationIsExplained : Apart failedEstablishmentNamesTheRule failedModificationIsExplained := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem failedEstablishmentNamesTheRule_modificationIsAcceptedInPart : Apart failedEstablishmentNamesTheRule modificationIsAcceptedInPart := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem failedEstablishmentNamesTheRule_unknownRuleIsRefused : Apart failedEstablishmentNamesTheRule unknownRuleIsRefused := ⟨fun x h k => by dsimp only at h k; grind⟩
def failedModificationIsExplained_unknownRuleIsRefused : Agree failedModificationIsExplained unknownRuleIsRefused := ⟨refusedForBoth, by decide +kernel⟩
theorem modificationIsAcceptedInPart_unknownRuleIsRefused : Apart modificationIsAcceptedInPart unknownRuleIsRefused := ⟨fun x h k => by dsimp only at h k; grind⟩
def partialAcceptanceNeedsTheFeature_unknownRuleIsRefused : Agree partialAcceptanceNeedsTheFeature unknownRuleIsRefused := ⟨refusedForBoth, by decide +kernel⟩

/-! ## InactivityTimerSent -/

theorem inactivityMayBeWatched_inactivityTimerMayBeUpdated : Apart inactivityMayBeWatched inactivityTimerMayBeUpdated := ⟨fun x h k => by dsimp only at h k; grind⟩
def inactivityMayBeWatched_newSliceTimerIsPassedOn : Agree inactivityMayBeWatched newSliceTimerIsPassedOn := ⟨firstTimer, by decide +kernel⟩

/-! ## GroupSent -/

theorem measurementOrFailure_reportTellsItsNwTt : Apart measurementOrFailure reportTellsItsNwTt := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## ReleaseDetermined -/

theorem noEnhancedReleaseWithinASet_releaseIsPreparedByBoth : Apart noEnhancedReleaseWithinASet releaseIsPreparedByBoth := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## SessionRequestAnswered -/

theorem noSessionWithoutAssociation_sessionRequestsAreTakenInAnAssociation : Apart noSessionWithoutAssociation sessionRequestsAreTakenInAnAssociation := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## ResponseTaken -/

theorem partialSuccessHasItsClause_successLetsTheProcedureGoOn : Apart partialSuccessHasItsClause successLetsTheProcedureGoOn := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem successLetsTheProcedureGoOn_successMeansDone : Apart successLetsTheProcedureGoOn successMeansDone := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## SuspensionHandled -/

theorem resumedPacketsAreForwarded_suspendedPacketsAreDiscarded : Apart resumedPacketsAreForwarded suspendedPacketsAreDiscarded := ⟨fun x h k => by dsimp only at h k; grind⟩

end FiveG.Pfcp
