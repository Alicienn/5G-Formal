import FiveG.Pfcp.NodePairs
import FiveG.Pfcp.RuleSubjects

/-! Pairs of rules of the packet forwarding model, of policy and charging control and of Ethernet traffic that no example settles: they agree in the situation written here, or never meet. -/
namespace FiveG.Pfcp

/-! ## What a node supports -/

theorem optional_optimization : Apart featuresAreOptional pdiOptimizationShouldBeSupported := ⟨fun _ h k => in_neither (optional_among h) (List.mem_singleton.mpr k) (by decide)⟩
theorem supported_optimization : Apart controlParametersSupported pdiOptimizationShouldBeSupported := ⟨fun _ h k => in_neither (supported_among h) (List.mem_singleton.mpr k) (by decide)⟩
theorem loss_optimization : Apart lossSupported pdiOptimizationShouldBeSupported := ⟨fun _ h k => absurd (h.2.2.symm.trans k) (by decide)⟩
theorem mandatory_optimization : Apart mandatoryCapabilitiesSupported pdiOptimizationShouldBeSupported := ⟨fun _ h k => in_neither (mandatory_among h) (List.mem_singleton.mpr k) (by decide)⟩
theorem byUp_optimization : Apart setupByUpMayBeSupported pdiOptimizationShouldBeSupported := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem additionalReportsMayBeSupported_partialSuccessIsAnnounced : Apart additionalReportsMayBeSupported partialSuccessIsAnnounced := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## Sessions, filters and reports -/

theorem sessionsDoNotOverlap_theseSessionsMayOverlap : Apart sessionsDoNotOverlap theseSessionsMayOverlap := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem bidirectionalFilterIsDefinedOnce_filterMayBeNamedByItsId : Apart bidirectionalFilterIsDefinedOnce filterMayBeNamedByItsId := ⟨fun x h k => by dsimp only at h k; grind⟩
/-- A report triggered by these events alone is not one on a query. -/
theorem eventReportsHaveNoMeasurement_queryReferenceComesBack : Apart eventReportsHaveNoMeasurement queryReferenceComesBack := ⟨fun x h k => by
  have h : withoutUsage x.report = true := h
  have k := k.2
  unfold withoutUsage at h
  cases e : x.report.first 63 with
  | none => simp [e] at h
  | some o => simp [e, triggersWithoutUsage] at h k; grind⟩

/-! ## Requests refused, whole or in part -/

theorem failureIsRefusedWithoutTheFeature_requestShouldBeAcceptedInPart : Apart failureIsRefusedWithoutTheFeature requestShouldBeAcceptedInPart := ⟨fun x h k => by dsimp only at h k; grind⟩
def failureIsRefusedWithoutTheFeature_unknownRuleIsRefused : Agree failureIsRefusedWithoutTheFeature unknownRuleIsRefused :=
  ⟨{ request := .sessionModificationRequest, failed := some (1, 6), unknownRule := true, partialAnnounced := some false, cause := 73, failedRule := some (1, 6) }, by decide +kernel⟩

end FiveG.Pfcp
