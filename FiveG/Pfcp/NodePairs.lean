import FiveG.Pfcp.NodeSubjects

/-! Pairs of rules of the PFCP node related procedures that no example settles: they agree in the situation written here, or never meet. -/
namespace FiveG.Pfcp

theorem no_bool {b : Bool} (h : b = true) : ¬ b = false := by simp [h]
theorem no_bool' {b : Bool} (h : b = false) : ¬ b = true := by simp [h]

/-! ## Elements -/

/-- The Operator Configurable UPF Capabilities in an Association Update Request, two of them: conditional, and only from the UPF. -/
def capabilitiesTold : RowUse := { container := .message .associationUpdateRequest, place := 14, elements := [(359, [1]), (359, [2])], truths := [(.sentBy .up, true), (.told .operatorCapabilitiesChanged, true)], asSaid := some true }
/-- Two pools of UE IP addresses in an Association Setup Request: optional, and only from the UP function. -/
def poolsTold : RowUse := { container := .message .associationSetupRequest, place := 7, elements := [(233, [1]), (233, [2])], truths := [(.sentBy .up, true), (.told .poolsConfigured, true)], asSaid := some true }
/-- The N6 delay measurement protocols in an Association Update Request. -/
def protocolsTold : RowUse := { container := .message .associationUpdateRequest, place := 13, elements := [(354, [3])], truths := [(.sentBy .up, true), (.told .n6ProtocolsChanged, true)], asSaid := some true }
/-- The remote GTP-U peers of a failure report. -/
def peersTold : RowUse := { container := .group 102, place := 0, elements := [(103, [2, 10, 0, 0, 1]), (103, [2, 10, 0, 0, 2])], asSaid := some true }

def conditional_says : Agree conditionalElementsPresent elementsSayWhatTheTableWants := ⟨capabilitiesTold, by decide +kernel⟩
def conditional_several : Agree conditionalElementsPresent severalElementsAllowed := ⟨capabilitiesTold, by decide +kernel⟩
def says_outside : Agree elementsSayWhatTheTableWants noElementOutsideItsCondition := ⟨capabilitiesTold, by decide +kernel⟩
def says_optional : Agree elementsSayWhatTheTableWants optionalElementsPresent := ⟨poolsTold, by decide +kernel⟩
def says_several : Agree elementsSayWhatTheTableWants severalElementsAllowed := ⟨peersTold, by decide +kernel⟩
def says_recommended : Agree elementsSayWhatTheTableWants recommendedElementsPresent := ⟨protocolsTold, by decide +kernel⟩
def says_cpRecommended : Agree elementsSayWhatTheTableWants cpRecommendedElementsPresent := ⟨{ cpRecommendedElementsPresent.kept with asSaid := some true }, by decide +kernel⟩
/-- The answer to a report, by an SMF that took the session over and gives its F-SEID (57) and its Node ID. -/
def takenOver : RowUse := { container := .message .sessionReportResponse, place := 9, elements := [(57, [2]), (60, [0, 10, 0, 0, 1])], truths := [(.alongside 57, true)] }
def outside_cpRecommended : Agree noElementOutsideItsCondition cpRecommendedElementsPresent := ⟨takenOver, by decide +kernel⟩
def outside_optional : Agree noElementOutsideItsCondition optionalElementsPresent := ⟨poolsTold, by decide +kernel⟩
def outside_several : Agree noElementOutsideItsCondition severalElementsAllowed := ⟨poolsTold, by decide +kernel⟩
def optional_several : Agree optionalElementsPresent severalElementsAllowed := ⟨poolsTold, by decide +kernel⟩
/-- A row has one presence requirement. -/
theorem one_need {x : RowUse} {a b : Need} {P Q : ElementRow → Prop} (h : ∃ r ∈ x.row, r.need = a ∧ P r) (k : ∃ r ∈ x.row, r.need = b ∧ Q r) (ab : a ≠ b) : False := by
  obtain ⟨r, hr, e, _⟩ := h; obtain ⟨s, hs, f, _⟩ := k
  rw [Option.mem_def] at hr hs; rw [hr] at hs; cases hs; exact ab (e.symm.trans f)
theorem conditional_mandatory : Apart conditionalElementsPresent mandatoryElementsPresent := ⟨fun _ h k => one_need h k.2 (by decide)⟩
theorem conditional_optional : Apart conditionalElementsPresent optionalElementsPresent := ⟨fun _ h k => one_need h k.2 (by decide)⟩
theorem conditional_recommended : Apart conditionalElementsPresent recommendedElementsPresent := ⟨fun _ h k => one_need h k.2 (by decide)⟩
theorem mandatory_optional : Apart mandatoryElementsPresent optionalElementsPresent := ⟨fun _ h k => one_need h.2 k.2 (by decide)⟩
theorem mandatory_recommended : Apart mandatoryElementsPresent recommendedElementsPresent := ⟨fun _ h k => one_need h.2 k.2 (by decide)⟩
theorem optional_recommended : Apart optionalElementsPresent recommendedElementsPresent := ⟨fun _ h k => one_need h.2 k.2 (by decide)⟩
theorem conditional_cpRecommended : Apart conditionalElementsPresent cpRecommendedElementsPresent := ⟨fun _ h k => one_need h k.2 (by decide)⟩
theorem mandatory_cpRecommended : Apart mandatoryElementsPresent cpRecommendedElementsPresent := ⟨fun _ h k => one_need h.2 k.2 (by decide)⟩
theorem optional_cpRecommended : Apart optionalElementsPresent cpRecommendedElementsPresent := ⟨fun _ h k => one_need h.2 k.2 (by decide)⟩
theorem recommended_cpRecommended : Apart recommendedElementsPresent cpRecommendedElementsPresent := ⟨fun x h k => by
  obtain ⟨_, r, hr, _, e, _⟩ := h; obtain ⟨_, s, hs, _, o, _⟩ := k
  rw [Option.mem_def] at hr hs; rw [hr] at hs; cases hs; exact no_bool e o⟩

/-- No mandatory element has a condition, and no recommended one may be there several times. -/
def plainRow (r : ElementRow) : Bool := (r.need != .mandatory || r.only.isEmpty) && (r.need != .recommended || !r.several)
theorem plain_node (c : Container) : c.nodeRows.all plainRow = true := by unfold Container.nodeRows; split <;> decide
theorem plain_establishment (c : Container) : c.establishmentRows.all plainRow = true := by unfold Container.establishmentRows; split <;> decide
theorem plain_detection (c : Container) : c.detectionRows.all plainRow = true := by unfold Container.detectionRows; split <;> decide
theorem plain_forwarding (c : Container) : c.forwardingRows.all plainRow = true := by unfold Container.forwardingRows; split <;> decide
theorem plain_rule (c : Container) : c.ruleRows.all plainRow = true := by unfold Container.ruleRows; split <;> decide
theorem plain_established (c : Container) : c.establishedRows.all plainRow = true := by unfold Container.establishedRows; split <;> decide
theorem plain_modification (c : Container) : c.modificationRows.all plainRow = true := by unfold Container.modificationRows; split <;> decide
theorem plain_update (c : Container) : c.updateRows.all plainRow = true := by unfold Container.updateRows; split <;> decide
theorem plain_report (c : Container) : c.reportRows.all plainRow = true := by unfold Container.reportRows; split <;> decide
/-- In the tables, no mandatory element has a condition, and no recommended one may be there several times. -/
theorem plain_rows (c : Container) : c.rows.all (fun r => (r.need != .mandatory || r.only.isEmpty) && (r.need != .recommended || !r.several)) = true := by
  have h : c.rows.all plainRow = true := by
    unfold Container.rows
    simp only [List.all_append, plain_node, plain_establishment, plain_detection, plain_forwarding, plain_rule, plain_established, plain_modification, plain_update, plain_report, Bool.and_self]
  exact h
theorem row_mem {x : RowUse} {r : ElementRow} (h : r ∈ x.row) : r ∈ x.container.rows := List.mem_of_getElem? h
theorem mandatory_outside : Apart mandatoryElementsPresent noElementOutsideItsCondition := ⟨fun x h k => by
  obtain ⟨_, r, hr, e, _⟩ := h; obtain ⟨s, hs, o, _⟩ := k
  have p := List.all_eq_true.mp (plain_rows x.container) r (row_mem hr)
  rw [Option.mem_def] at hr hs; rw [hr] at hs; cases hs
  simp [e] at p; exact o p⟩
theorem recommended_several : Apart recommendedElementsPresent severalElementsAllowed := ⟨fun x h k => by
  obtain ⟨_, r, hr, e, _⟩ := h; obtain ⟨s, hs, o, _⟩ := k
  have p := List.all_eq_true.mp (plain_rows x.container) r (row_mem hr)
  rw [Option.mem_def] at hr hs; rw [hr] at hs; cases hs
  simp [e, o] at p⟩
theorem cpRecommended_several : Apart cpRecommendedElementsPresent severalElementsAllowed := ⟨fun x h k => by
  obtain ⟨_, r, hr, e, _⟩ := h; obtain ⟨s, hs, o, _⟩ := k
  have p := List.all_eq_true.mp (plain_rows x.container) r (row_mem hr)
  rw [Option.mem_def] at hr hs; rw [hr] at hs; cases hs
  simp [e, o] at p⟩

/-! ## Requests, responses and causes -/

theorem answered_unsupported : Apart requestsAreAnswered unsupportedVersionIsAnswered := ⟨fun _ h k => no_bool h.2 k⟩
theorem outcome_release : Apart causeTellsTheOutcome releaseIsAlwaysAccepted := ⟨fun x h k => by
  have k : x.request = .associationReleaseRequest := k
  rcases h.2 with h | h
  · rw [k] at h; revert h; decide
  · have h := h.1; rw [k] at h; revert h; decide⟩
theorem release_unknown : Apart releaseIsAlwaysAccepted unknownNodeIsRefused := ⟨fun _ h k => absurd (h.symm.trans k.1) (by decide)⟩
theorem partial_success : Apart partialSuccessHasItsClause successMeansDone := ⟨fun _ h k => absurd (h.2.1.symm.trans k.2.1) (by decide)⟩

/-! ## Associations -/

/-- A second setup that keeps the sessions, and is accepted. -/
def second_retained : Agree secondSetupReplacesTheFirst sessionsAreRetainedOnRequest := ⟨{ retention := some [], cause := some 1, sessions := [(1, [10, 0, 0, 1])], kept := some [1] }, by decide +kernel⟩
theorem true_needsBoth : Apart flagsSayWhatIsTrue preparationNeedsBothFunctions := ⟨fun _ h k => h k.1⟩
theorem true_prepared : Apart flagsSayWhatIsTrue releaseMayBePrepared := ⟨fun _ h k => h k.1⟩
theorem stays_deletes : Apart associationStaysUntilTheRelease releaseDeletesTheAssociation := ⟨fun _ h k => no_bool k h.2.1⟩
theorem onRequest_endOfReports : Apart cpReleasesOnRequest endOfReportsBringsTheRelease := ⟨fun _ h k => no_bool k h⟩
theorem local_noLocal : Apart mayReleaseLocally noLocalReleaseBefore := ⟨fun _ h k => no_bool h k⟩
/-- The CP function prepared the release; the UP function has sent its last report, then the end of the reports, and has had its time. -/
def allReported : FinalUsage := { preparedBy := .cp, reports := true, usageSentNow := true, usageSent := true, settled := true }
def notBefore_told : Agree endOfReportsIsNotToldBefore endOfReportsIsTold := ⟨allReported, by decide +kernel⟩
def notBefore_reported : Agree endOfReportsIsNotToldBefore finalUsageIsReported := ⟨allReported, by decide +kernel⟩
def notBefore_response : Agree endOfReportsIsNotToldBefore responseComesBeforeTheReports := ⟨allReported, by decide +kernel⟩
def told_response : Agree endOfReportsIsTold responseComesBeforeTheReports := ⟨allReported, by decide +kernel⟩
def reported_response : Agree finalUsageIsReported responseComesBeforeTheReports := ⟨allReported, by decide +kernel⟩

/-! ## Load and overload control -/

/-- One capability cannot be in two lists that have nothing in common. -/
theorem supported_among {x : CapabilitySupport} (h : controlParametersSupported.applies x) : x.capability ∈ [.loadSequenceNumber, .loadMetric, .overloadSequenceNumber, .reductionMetric, .periodOfValidity] := by
  rcases h with h | h <;> (have h := h.2; revert h; cases x.capability <;> decide)
theorem optional_among {x : CapabilitySupport} (h : featuresAreOptional.applies x) : x.capability ∈ [.loadControl, .overloadControl, .pfdManagement, .enhancedRelease, .predefinedPdrs, .addressUsageReporting, .multipleValuePfds, .reflectiveQos, .deferredPdrs, .ethernetSessions, .mbsCharging, .multicastDelivery, .pagingPolicyControl, .l4sMarking, .pduSetMarking, .jitterMeasurement, .headerActions, .bundling, .addressesByUp, .framedRouting, .atsss, .mptcpSteering, .lowLayerSteering, .mpquicUdpSteering, .mpquicIpSteering, .mpquicEthernetSteering, .sessionRestoration, .groupCommunication, .lowLatency, .iptv, .timeSensitiveNetwork, .timeSensitiveCommunication, .deterministicNetwork, .pauseOfCharging, .l2tp, .tsnTalker, .dynamicTraffic, .multiplexedMedia, .moqRelay, .connectUdp, .udpOption, .eventSubscription] := by
  rcases h with h | h
  · revert h; cases x.capability <;> decide
  · have h := h.2; revert h; cases x.capability <;> decide
theorem mandatory_among {x : CapabilitySupport} (h : mandatoryCapabilitiesSupported.applies x) : x.capability ∈ [.setupByCp, .fteidByUp, .endMarkersByUp, .addressesByCp] := by
  have h : (x.side, x.capability) ∈ mandatoryCapabilities := h
  revert h; cases x.side <;> cases x.capability <;> decide
theorem in_neither {c : Capability} {a b : List Capability} (h : c ∈ a) (k : c ∈ b) (n : a.all (fun x => !b.contains x) = true) : False := by
  have p := List.all_eq_true.mp n c h; simp [k] at p
theorem supported_optional : Apart controlParametersSupported featuresAreOptional := ⟨fun _ h k => in_neither (supported_among h) (optional_among k) (by decide)⟩
theorem supported_loss : Apart controlParametersSupported lossSupported := ⟨fun _ h k => in_neither (supported_among h) (List.mem_singleton.mpr k.2.2) (by decide)⟩
theorem supported_mandatory : Apart controlParametersSupported mandatoryCapabilitiesSupported := ⟨fun _ h k => in_neither (supported_among h) (mandatory_among k) (by decide)⟩
theorem supported_byUp : Apart controlParametersSupported setupByUpMayBeSupported := ⟨fun _ h k => in_neither (supported_among h) (List.mem_singleton.mpr k) (by decide)⟩
theorem optional_loss : Apart featuresAreOptional lossSupported := ⟨fun _ h k => in_neither (optional_among h) (List.mem_singleton.mpr k.2.2) (by decide)⟩
theorem features_mandatory : Apart featuresAreOptional mandatoryCapabilitiesSupported := ⟨fun _ h k => in_neither (optional_among h) (mandatory_among k) (by decide)⟩
theorem optional_byUp : Apart featuresAreOptional setupByUpMayBeSupported := ⟨fun _ h k => in_neither (optional_among h) (List.mem_singleton.mpr k) (by decide)⟩
theorem loss_mandatory : Apart lossSupported mandatoryCapabilitiesSupported := ⟨fun _ h k => in_neither (List.mem_singleton.mpr h.2.2) (mandatory_among k) (by decide)⟩
theorem loss_byUp : Apart lossSupported setupByUpMayBeSupported := ⟨fun _ h k => absurd (h.2.2.symm.trans k) (by decide)⟩
theorem mandatory_byUp : Apart mandatoryCapabilitiesSupported setupByUpMayBeSupported := ⟨fun _ h k => in_neither (mandatory_among h) (List.mem_singleton.mpr k) (by decide)⟩
theorem critical_uncritical : Apart criticalParameterNeedsSupport uncriticalParameterMayBeSent := ⟨fun _ h k => no_bool h.2.1 k.2⟩
theorem larger_small : Apart largerVariationsAreEnough smallVariationsAreKept := ⟨fun _ h k => no_bool k.2 h.2.1⟩
theorem afterReset_newest : Apart lowerNumberAfterResetIsProcessed newestInformationIsKept := ⟨fun _ h k => no_bool h.2.2.1 k.2⟩
theorem afterReset_same : Apart lowerNumberAfterResetIsProcessed sameNumberMayBeDiscarded := ⟨fun _ h k => by
  obtain ⟨a, ha, l⟩ := h.2.2.2; obtain ⟨b, hb, e⟩ := k.2.2
  rw [Option.mem_def] at ha hb; rw [ha] at hb; cases hb; omega⟩
theorem period_usage : Apart overloadLastsItsPeriod usageLastsItsTime := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem low_priority : Apart lowPriorityIsFirst priorityTrafficIsLast := ⟨fun x h k => by have k := k.2.1; revert k; simp [show x.related = _ from h]⟩
theorem default_requests : Apart requestWithoutPriorityGetsTheDefault responseWithoutPriorityGetsItsRequests := ⟨fun _ h k => no_bool h.2 k.2.1⟩

/-! ## Packet Flow Descriptions -/

/-- A request that failed: nothing changed, and the response says so. -/
def pfdsRefused : PfdUpdate := { before := [⟨[1], [[7]]⟩], request := [⟨[1], [[9]]⟩], done := false, after := some [⟨[1], [[7]]⟩], cause := some 69, offending := some 58 }
def refused_discarded : Agree failedPfdsAreRefused refusedPfdsAreDiscarded := ⟨pfdsRefused, by decide +kernel⟩
theorem refused_replaced : Apart failedPfdsAreRefused pfdsAreReplaced := ⟨fun _ h k => no_bool k.1 h.1⟩
theorem refused_inPart : Apart failedPfdsAreRefused pfdsShouldBeAcceptedInPart := ⟨fun _ h k => no_bool k.2.1 h.2.1⟩
theorem replaced_inPart : Apart pfdsAreReplaced pfdsShouldBeAcceptedInPart := ⟨fun _ h k => no_bool h.1 k.1⟩
theorem replaced_discarded : Apart pfdsAreReplaced refusedPfdsAreDiscarded := ⟨fun _ h k => no_bool h.1 k.1⟩
theorem inPart_discarded : Apart pfdsShouldBeAcceptedInPart refusedPfdsAreDiscarded := ⟨fun _ h k => no_bool h.2.1 k.2.1⟩

end FiveG.Pfcp
