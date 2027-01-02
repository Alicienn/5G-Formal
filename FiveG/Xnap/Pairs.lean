import FiveG.Xnap.DualConnectivityReports
import FiveG.Xnap.Principles

/-! XnAP, pairs of rules that never apply together, and that no situation can show together. -/
namespace FiveG.Xnap

open FiveG.F1ap (ReceiverDuty)

/-- What is due comes from a duty about this deed. -/
theorem dueByDeed {name : String} {x : Handled name} {l : List ReceiverDuty} (h : x.due l ≠ []) : ∃ d ∈ l, d.deed = x.deed.what := by
  unfold Handled.due FiveG.F1ap.Handled.due at h
  match e : l.filter (·.calls (⟨"", x.ies, x.deed⟩ : FiveG.F1ap.Handled name)) with
  | [] => simp [e] at h
  | d :: r =>
    have m := List.mem_filter.mp (e ▸ List.mem_cons_self : d ∈ l.filter (·.calls (⟨"", x.ies, x.deed⟩ : FiveG.F1ap.Handled name)))
    have c := m.2
    simp only [ReceiverDuty.calls, Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨d, m.1, c.1.2⟩

/-- Duties about other deeds are never due together. -/
theorem otherDeeds {name : String} {x : Handled name} {a b : List ReceiverDuty} (o : ∀ d ∈ a, ∀ e ∈ b, d.deed ≠ e.deed) (h : x.due a ≠ []) : ¬ x.due b ≠ [] := by
  intro k
  obtain ⟨d, hd, h⟩ := dueByDeed h
  obtain ⟨e, he, k⟩ := dueByDeed k
  exact o d hd e he (h.trans k.symm)

theorem cellTrafficTraceUse_or_cellTrafficTraceUseAdvised : Apart cellTrafficTraceUse cellTrafficTraceUseAdvised := ⟨fun _ => otherDeeds (by decide +kernel)⟩

/-- A node performs what it is asked, or does not. -/
theorem ableOrNot {x : EndedRequest} (h : x.able = some false) : ¬ x.able = some true := by rw [h]; decide
theorem mayTellUnsupported_or_unableAnswersWithFailure : Apart mayTellUnsupported unableAnswersWithFailure := ⟨fun _ h k => ableOrNot k.1 h.2⟩
theorem mayTellUnsupported_or_unableGivesFittingCause : Apart mayTellUnsupported unableGivesFittingCause := ⟨fun _ h k => ableOrNot k.1 h.2⟩
theorem unsupportedGoesOn_or_unableAnswersWithFailure : Apart unsupportedGoesOn unableAnswersWithFailure := ⟨fun _ h k => ableOrNot k.1 h.2.1⟩
theorem unsupportedGoesOn_or_unableGivesFittingCause : Apart unsupportedGoesOn unableGivesFittingCause := ⟨fun _ h k => ableOrNot k.1 h.2.1⟩

end FiveG.Xnap
