import FiveG.Ngap.ElementSubjects

/-! Pairs of rules about the elements of the radio network layer and about errors in messages (38.413 9.3.1 and 10) that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Ngap

theorem handlesLocally_or_handlesUnknownProcedures : Apart handlesLocally handlesUnknownProcedures := ⟨fun x h k => by simp_all⟩
theorem handlesLocally_or_ignoresAndContinues : Apart handlesLocally ignoresAndContinues := ⟨fun x h k => by simp_all [ErrorsHandled.ends]⟩
theorem handlesLocally_or_indicatesTransferSyntaxErrors : Apart handlesLocally indicatesTransferSyntaxErrors := ⟨fun x h k => by simp_all [ErrorsHandled.readable]⟩
theorem handlesLocally_or_rejectsOrTerminates : Apart handlesLocally rejectsOrTerminates := ⟨fun x h k => by simp_all⟩
theorem handlesUnknownProcedures_or_ignoresAndContinues : Apart handlesUnknownProcedures ignoresAndContinues := ⟨fun x h k => by simp_all⟩
theorem handlesUnknownProcedures_or_indicatesTransferSyntaxErrors : Apart handlesUnknownProcedures indicatesTransferSyntaxErrors := ⟨fun x h k => by simp_all⟩
theorem handlesUnknownProcedures_or_rejectsOrTerminates : Apart handlesUnknownProcedures rejectsOrTerminates := ⟨fun x h k => by simp_all⟩
theorem causeReflectsTheEndingError_or_handlesUnknownProcedures : Apart causeReflectsTheEndingError handlesUnknownProcedures := ⟨fun x h k => by simp_all⟩
theorem causeReflectsTheEndingError_or_ignoresAndContinues : Apart causeReflectsTheEndingError ignoresAndContinues := ⟨fun x h k => by simp_all⟩
theorem causeReflectsTheEndingError_or_indicatesTransferSyntaxErrors : Apart causeReflectsTheEndingError indicatesTransferSyntaxErrors := ⟨fun x h k => by simp_all [ErrorsHandled.readable]⟩
theorem ignoresAndContinues_or_indicatesTransferSyntaxErrors : Apart ignoresAndContinues indicatesTransferSyntaxErrors := ⟨fun x h k => by simp_all [ErrorsHandled.readable]⟩
theorem ignoresAndContinues_or_rejectsOrTerminates : Apart ignoresAndContinues rejectsOrTerminates := ⟨fun x h k => by simp_all⟩
theorem indicatesTransferSyntaxErrors_or_rejectsOrTerminates : Apart indicatesTransferSyntaxErrors rejectsOrTerminates := ⟨fun x h k => by simp_all [ErrorsHandled.readable]⟩
theorem indicatesTransferSyntaxErrors_or_reportsWhatWasWrong : Apart indicatesTransferSyntaxErrors reportsWhatWasWrong := ⟨fun x h k => by simp_all⟩

theorem lookupIsMember {b : List (String × List Meaning)} {e : String} {l : List Meaning} (h : b.lookup e = some l) : (e, l) ∈ b := by
  induction b with
  | nil => simp at h
  | cons p b ih =>
    obtain ⟨k, m⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)
/-- No fact is in both tables for the same element. -/
def Meaning.disjoint (a b : List (String × List Meaning)) : Bool := b.all fun (e, l) => l.all fun f => !((a.lookup e).getD []).contains f
theorem meaningsApart {a b : List (String × List Meaning)} (d : Meaning.disjoint a b = true) (x : Meant) (h : x.meaning ∈ (a.lookup x.element).getD []) : ¬ x.meaning ∈ (b.lookup x.element).getD [] := by
  intro k
  cases hb : b.lookup x.element with
  | none => simp [hb] at k
  | some l =>
    rw [hb] at k
    have := List.all_eq_true.mp (List.all_eq_true.mp d _ (lookupIsMember hb)) _ k
    simp_all
theorem valuesAreChosenAsAdvised_or_valuesMayBe : Apart valuesAreChosenAsAdvised valuesMayBe := ⟨meaningsApart (by decide +kernel)⟩
theorem valuesAreChosenAsAdvised_or_valuesMeanWhatTheTextSays : Apart valuesAreChosenAsAdvised valuesMeanWhatTheTextSays := ⟨fun x h k => meaningsApart (by decide +kernel) x k h⟩
theorem valuesMayBe_or_valuesMeanWhatTheTextSays : Apart valuesMayBe valuesMeanWhatTheTextSays := ⟨fun x h k => meaningsApart (by decide +kernel) x k h⟩

/-- No case is for the same IE under the same condition. -/
def PresenceCase.disjoint (a b : List PresenceCase) : Bool := a.all fun x => b.all fun y => !(x.element == y.element && x.place == y.place && x.ie == y.ie && x.given == y.given)
theorem mayBePresent_or_presentOnItsCondition : Apart mayBePresent presentOnItsCondition := ⟨by
  rintro x ⟨_, c, hc, h⟩ ⟨e, he, k, _⟩
  have d : PresenceCase.disjoint permittedParts presenceCases = true := by decide +kernel
  have := List.all_eq_true.mp (List.all_eq_true.mp d c hc) e he
  simp only [PresenceCase.covers, Bool.and_eq_true, beq_iff_eq] at h k
  simp [h.1.1.1, h.1.1.2, h.1.2, h.2, k.1.1.1, k.1.1.2, k.1.2, k.2] at this⟩

/-- No IE kept whole by a kind of node is the Transport Layer Address. -/
theorem interpretsNoOpaqueContent_or_leavesAddressesToTransportLayer : Apart interpretsNoOpaqueContent leavesAddressesToTransportLayer := ⟨fun x h k => by
  have d : (opaqueContents.all fun c => c.2.1 != "Transport Layer Address") = true := by decide +kernel
  simp only [List.any_eq_true, List.all_eq_true] at h k d
  obtain ⟨⟨kind, ie, clause⟩, hc, e⟩ := h
  have := d _ hc
  simp_all⟩

/-- A rejected message whose failure message has more than the least. -/
def rejectedWithMore : ErrorsHandled := mayReportMore.respected
/-- The failure message was sent, although the node could not determine to whom an ERROR INDICATION would go: it handles the error locally too. -/
def handledLocallyWithMore : ErrorsHandled := { rejectedWithMore with canReturn := false, did := [("initiates local error handling", true), ("considers the procedure as unsuccessfully terminated", true)] }
/-- An unknown procedure that is ignored and reported. -/
def ignoredWithMore : ErrorsHandled := { handlesUnknownProcedures.respected with errors := [{ kind := .procedureCode, criticality := .notify }], indicated := some { procedureCode := true, triggeringMessage := true, procedureCriticality := true, others := true } }
def continuedWithMore : ErrorsHandled := { ignoresAndContinues.respected with responded := some { items := [(300, "notify", "not understood")], others := true } }
def causeReflectsTheEndingError_with_handlesLocally : Agree causeReflectsTheEndingError handlesLocally := ⟨handledLocallyWithMore, by decide +kernel⟩
def causeReflectsTheEndingError_with_mayReportMore : Agree causeReflectsTheEndingError mayReportMore := ⟨rejectedWithMore, by decide +kernel⟩
def handlesLocally_with_mayReportMore : Agree handlesLocally mayReportMore := ⟨handledLocallyWithMore, by decide +kernel⟩
def handlesLocally_with_reportsWhatWasWrong : Agree handlesLocally reportsWhatWasWrong := ⟨handledLocallyWithMore, by decide +kernel, by decide +kernel⟩
def handlesUnknownProcedures_with_mayReportMore : Agree handlesUnknownProcedures mayReportMore := ⟨ignoredWithMore, by decide +kernel⟩
def handlesUnknownProcedures_with_reportsWhatWasWrong : Agree handlesUnknownProcedures reportsWhatWasWrong := ⟨ignoredWithMore, by decide +kernel, by decide +kernel⟩
def ignoresAndContinues_with_mayReportMore : Agree ignoresAndContinues mayReportMore := ⟨continuedWithMore, by decide +kernel⟩
def indicatesTransferSyntaxErrors_with_mayReportMore : Agree indicatesTransferSyntaxErrors mayReportMore := ⟨{ indicatesTransferSyntaxErrors.respected with indicated := some { cause := some "Transfer syntax error", others := true } }, by decide +kernel⟩
def mayReportMore_with_rejectsOrTerminates : Agree mayReportMore rejectsOrTerminates := ⟨rejectedWithMore, by decide +kernel⟩
def mayReportMore_with_reportsWhatWasWrong : Agree mayReportMore reportsWhatWasWrong := ⟨rejectedWithMore, by decide +kernel⟩

end FiveG.Ngap
