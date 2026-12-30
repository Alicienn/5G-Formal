import FiveG.Ngap.Principles
import FiveG.Ngap.Aiot

/-! Pairs of rules about the principles of 38.413 (4.1, 6, 9.0, 9.1) and about A-IoT (8.20) that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Ngap

def aiotOnlyWithGnb_with_sentInItsDirection : Agree aiotOnlyWithGnb sentInItsDirection := ⟨⟨"INVENTORY REPORT", "NG-RAN node", "AIOTF"⟩, by decide +kernel⟩

/-- No message with an ENUMERATED IE of `enumeratedIes` is one of `neverIndicated`. -/
theorem enumeratedNeverIndicated : ∀ a ∈ enumeratedIes, ∀ b ∈ neverIndicated, a.1 ≠ b.1 := by decide +kernel
theorem enumeratedValues_or_includesOnlyIndicatedIes : Apart enumeratedValues includesOnlyIndicatedIes :=
  ⟨fun x h k => by obtain ⟨a, ha, ea, _⟩ := h; obtain ⟨b, hb, eb⟩ := k; exact enumeratedNeverIndicated a ha b hb (ea.trans eb.symm)⟩

theorem deliversInSequence_or_notifiesBrokenConnection : Apart deliversInSequence notifiesBrokenConnection :=
  ⟨fun x h k => absurd ((show x.service = "delivers in sequence" from h).symm.trans (show x.service = "notifies a break" from k)) (by decide)⟩

abbrev failedDistribution (c : List (String × IeCriticality)) : Message := { name := "DISTRIBUTION SETUP FAILURE", ies := [num "MBS Session ID" 1, word "Cause" "Unspecified"], criticality := c }

def containersHoldTheirContent_with_includesOnlyIndicatedIes : Agree containersHoldTheirContent includesOnlyIndicatedIes :=
  ⟨{ name := "DISTRIBUTION SETUP FAILURE", ies := [num "MBS Session ID" 1, group "MBS Distribution Setup Unsuccessful Transfer" [group "MBS Distribution Setup Unsuccessful Transfer" []]] }, by decide +kernel⟩
def criticalityAsAssigned_with_includesOnlyIndicatedIes : Agree criticalityAsAssigned includesOnlyIndicatedIes :=
  ⟨failedDistribution [("Message Type", .reject)], ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
def includesOnlyIndicatedIes_with_noCriticalityWhereNone : Agree includesOnlyIndicatedIes noCriticalityWhereNone := ⟨failedDistribution [("Message Type", .reject)], by decide +kernel⟩
def includesOnlyIndicatedIes_with_sameCriticalityForRepetitions : Agree includesOnlyIndicatedIes sameCriticalityForRepetitions := ⟨failedDistribution [("Cause", .ignore), ("Cause", .ignore)], by decide +kernel⟩
def enumeratedValues_with_sameCriticalityForRepetitions : Agree enumeratedValues sameCriticalityForRepetitions :=
  ⟨{ simpleInitial with criticality := [("Message Type", .ignore), ("Message Type", .ignore)] }, by decide +kernel⟩

end FiveG.Ngap
