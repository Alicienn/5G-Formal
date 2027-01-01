import FiveG.NrRrc.ReconfFailure
import FiveG.NrRrc.ResumePairs

/-! Pairs of rules of 5.3.5 with each other and with the rules written before, on the same deeds: the proof that they never meet. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act)

/-- A message has one name. -/
theorem reconfOneName {l : List Act} (x : RrcDeed l) (a b : String) (h : x.got a = true) (k : x.got b = true) : a = b := by
  simp only [RrcDeed.got, Bool.and_eq_true, beq_iff_eq] at h k
  exact h.2.symm.trans k.2
theorem reconfHeedsGot {l : List Act} (x : RrcDeed l) (h : reconfHeeds x = true) : x.got rrcReconfiguration = true := by
  simp only [reconfHeeds, Bool.and_eq_true] at h
  exact h.1.1.1
theorem reconfResumeGot {l : List Act} (x : RrcDeed l) (h : resumeHeeds x = true) : x.got rrcResume = true := by
  simp only [resumeHeeds, Bool.and_eq_true] at h
  exact h.1
/-- A sync comes with one of three messages. -/
theorem reconfSyncingGot {l : List Act} (x : RrcDeed l) (h : reconfSyncing x = true) : x.got rrcReconfiguration = true ∨ x.got rrcSetup = true ∨ x.got rrcResume = true := by
  simp only [reconfSyncing, reconfGroupHeeds, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1.1 with (a | a) | a
  · exact Or.inl (reconfHeedsGot x a)
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (reconfResumeGot x a))

theorem reconfCompleteLogs_apart_reconfCompleteLogsOnlyOnSync : Apart reconfCompleteLogs reconfCompleteLogsOnlyOnSync := ⟨fun _ h k => Bool.noConfusion (h.2.symm.trans k.2)⟩
theorem reconfReportsAppLayer_apart_resumeReportsAppLayer : Apart reconfReportsAppLayer resumeReportsAppLayer := ⟨fun x h k => absurd (reconfOneName x _ _ (reconfHeedsGot x h) (reconfResumeGot x k)) (by decide +kernel)⟩
theorem reconfEndsAppLayer_apart_setupAppLayerOutsidePlmn : Apart reconfEndsAppLayer setupAppLayerOutsidePlmn := ⟨fun x h k => by
  have g := reconfHeedsGot x h.1
  have m := k.1
  simp only [RrcDeed.got, RrcDeed.gotOne, Bool.and_eq_true, beq_iff_eq] at g m
  rw [g.2] at m
  exact absurd m.2 (by decide +kernel)⟩
theorem reconfRelayTells_apart_rejectRelayTells : Apart reconfRelayTells rejectRelayTells := ⟨fun x h k => by
  rcases reconfSyncingGot x h.1 with a | a | a <;> exact absurd (reconfOneName x _ _ a k.1) (by decide +kernel)⟩
theorem reconfRelayTells_apart_resumeRelayTells : Apart reconfRelayTells resumeRelayTells := ⟨fun x h k => by
  have no (a : Act) (e : x.after a = true) (d : a.verb ≠ (receivesRrc {}).verb) : False := by
    rcases reconfSyncingGot x h.1 with g | g | g <;> exact d (resumeNoMessage x a _ e g)
  rcases k.1 with a | a
  · exact no _ a (by decide +kernel)
  · simp only [resumeFails, resumeSdtFails, Bool.or_eq_true, Bool.and_eq_true, List.any_cons, List.any_nil] at a
    rcases a with a | ⟨_, a | ⟨_, a | a | a | a | a⟩⟩
    · exact no _ a.1 (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact Bool.noConfusion a⟩

end FiveG.NrRrc
