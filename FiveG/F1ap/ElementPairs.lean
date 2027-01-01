import FiveG.F1ap.Qos
import FiveG.F1ap.Eutra

/-! F1AP, pairs of rules on the elements of 38.473 clause 9.3 that the examples of the rules do not settle: two that are never due together, and situations where two are respected together. Written by hand. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What is due comes from a duty that calls for it. -/
theorem calledBy {name : String} {x : Handled name} {l : List ReceiverDuty} (h : x.due l ≠ []) : ∃ d ∈ l, d.calls x = true := by
  match e : l.filter (·.calls x) with
  | [] => simp [Handled.due, e] at h
  | d :: r => exact ⟨d, by simpa using List.mem_filter.mp (e ▸ List.mem_cons_self : d ∈ l.filter (·.calls x))⟩
/-- The same for the duties of a number. -/
theorem calledByNumber {name : String} {x : Handled name} {l : List NumberDuty} (h : x.dueByNumber l ≠ []) : ∃ d ∈ l, d.calls x = true := by
  match e : l.filter (·.calls x) with
  | [] => simp [Handled.dueByNumber, e] at h
  | d :: r => exact ⟨d, by simpa using List.mem_filter.mp (e ▸ List.mem_cons_self : d ∈ l.filter (·.calls x))⟩

/-- Duties and duties of a number with other deeds are never due together. -/
theorem otherDeed {name : String} {x : Handled name} {a : List ReceiverDuty} {b : List NumberDuty} (o : ∀ d ∈ a, ∀ e ∈ b, d.deed ≠ e.deed) (h : x.due a ≠ []) : ¬ x.dueByNumber b ≠ [] := by
  intro k
  obtain ⟨d, hd, h⟩ := calledBy h
  obtain ⟨e, he, k⟩ := calledByNumber k
  simp only [ReceiverDuty.calls, NumberDuty.calls, Bool.and_eq_true, beq_iff_eq] at h k
  exact o d hd e he (h.1.2.trans k.1.2.symm)

/-- What may be done in one case and is forbidden in another, each time another deed, or the same one with conditions that exclude each other. -/
def excludes (d e : ReceiverDuty) : Bool := d.deed != e.deed || (d.ie.length == 1 && e.ie == d.ie && match e.when with | .both _ (.not w) => w == d.when | _ => false)
theorem otherCase {name : String} {x : Handled name} {a b : List ReceiverDuty} (o : (a.all fun d => b.all (excludes d)) = true) (h : x.due a ≠ []) : ¬ x.due b ≠ [] := by
  intro k
  obtain ⟨d, hd, h⟩ := calledBy h
  obtain ⟨e, he, k⟩ := calledBy k
  have o := List.all_eq_true.mp (List.all_eq_true.mp o d hd) e he
  obtain ⟨die, ddeed, dwhen, dyes⟩ := d
  obtain ⟨eie, edeed, ewhen, eyes⟩ := e
  simp only [ReceiverDuty.calls, Bool.and_eq_true, beq_iff_eq] at h k
  simp only [excludes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at o
  rcases o with o | ⟨⟨one, same⟩, o⟩
  · exact o (h.1.2.trans k.1.2.symm)
  · subst same
    match eie, one with
    | [n], _ =>
      split at o
      · rename_i w u
        have o := eq_of_beq o
        subst o
        have h := h.2; have k := k.2
        simp [scopes] at h k
        simp [When.holds, h.2] at k
        split at k <;> simp_all
      · simp at o

/-! ## 9.3.1.20 and 9.3.1.48, allocation and retention -/

theorem allocationUse_or_allocationUseAllowed : Apart allocationAndRetentionPriorityIeUse allocationAndRetentionPriorityIeUseAllowed := ⟨fun _ => otherCase (by decide +kernel)⟩
theorem allocationUse_or_allocationUseOfNumber : Apart allocationAndRetentionPriorityIeUse allocationAndRetentionPriorityIeUseOfNumber := ⟨fun _ => otherDeed (by decide +kernel)⟩
theorem allocationUseAllowed_or_allocationUseOfNumber : Apart allocationAndRetentionPriorityIeUseAllowed allocationAndRetentionPriorityIeUseOfNumber := ⟨fun _ => otherDeed (by decide +kernel)⟩
theorem ngRanAllocationUse_or_ngRanAllocationUseAllowed : Apart ngRanAllocationAndRetentionPriorityIeUse ngRanAllocationAndRetentionPriorityIeUseAllowed := ⟨fun _ => otherCase (by decide +kernel)⟩

/-! ## 9.3.1.75 Resource Coordination E-UTRA Cell Information -/

/-- A TDD cell that is an NB-IoT one. -/
def narrowbandTddCell : ElementSent "Resource Coordination E-UTRA Cell Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := resourceCoordinationEUtraCellInformationIeExample2.ies
  facts := [
    { what := "the cell is an NB-IoT one" },
    { what := "it is about the E-UTRA cell, for the E-UTRA - NR resource coordination of a UE" }]
def narrowbandContentAndMeaning : Agree resourceCoordinationEUtraCellInformationIeContentAsSaid resourceCoordinationEUtraCellInformationIeSaysWhatIsSo := ⟨narrowbandTddCell, by decide +kernel⟩
/-- The first rule looks at a TDD cell and the second at an FDD one. The two alternatives together are no valid element, for its composition; here they only show that the two rules do not contradict each other. -/
def narrowbandContentAndCase : Agree resourceCoordinationEUtraCellInformationIeContentAsSaid resourceCoordinationEUtraCellInformationIeIesInTheirCase :=
  ⟨{ narrowbandTddCell with ies := narrowbandTddCell.ies ++ resourceCoordinationEUtraCellInformationIeExample.ies }, by decide +kernel⟩

end FiveG.F1ap
