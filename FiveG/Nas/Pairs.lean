import FiveG.Nas.Subjects

/-! Pairs of rules of the de-registration procedure that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Nas

/-- An act that a list of deeds, as in `Step.concerns`, can have in common with another. -/
def Act.meets (a b : Act) : Bool := a == b || { a with access := none } == b || { b with access := none } == a
/-- No deed is one of both lists. -/
theorem Step.notBoth {c : Act} {p : Part} {x : Step c p} {l m : List Act} (h : (l.all fun a => m.all fun b => !a.meets b) = true) (k : x.concerns l) (i : x.concerns m) : False := by
  have h : ∀ a ∈ l, ∀ b ∈ m, a.meets b = false := by simpa using h
  rcases k with k | ⟨a, _, ha, _, k⟩ <;> rcases i with i | ⟨b, _, hb, _, i⟩
  · have := h _ k _ i; simp [Act.meets] at this
  · have := h _ k _ i; simp [Act.meets] at this
  · have := h _ k _ i; simp [Act.meets] at this
  · have := h _ k _ i; simp [Act.meets] at this
/-- The deed has not this verb if none of the list has. -/
theorem Step.notVerb {c : Act} {p : Part} {x : Step c p} {v : String} {l : List Act} (h : (l.all fun a => a.verb != v) = true) (i : x.deed.verb = v) (k : x.concerns l) : False := by
  have h : ∀ a ∈ l, a.verb ≠ v := by simpa using h
  rcases k with k | ⟨a, _, _, _, k⟩
  · exact h _ k i
  · exact h _ k i

theorem abnormalAttempts_or_abnormalAttemptsOrSearches : Apart abnormalAttempts abnormalAttemptsOrSearches := ⟨fun x h k => by grind⟩
theorem abnormalAttempts_or_abnormalDisablesN1 : Apart abnormalAttempts abnormalDisablesN1 := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2.2⟩
theorem abnormalAttempts_or_abnormalEps : Apart abnormalAttempts abnormalEps := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2.2⟩
theorem abnormalAttempts_or_abnormalForgetsIds : Apart abnormalAttempts abnormalForgetsIds := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2⟩
theorem abnormalAttempts_or_abnormalKeepsIds : Apart abnormalAttempts abnormalKeepsIds := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2⟩
theorem abnormalAttempts_or_abnormalMaySearch : Apart abnormalAttempts abnormalMaySearch := ⟨fun x h k => by grind⟩
theorem abnormalAttempts_or_abnormalPlmns : Apart abnormalAttempts abnormalPlmns := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2⟩
theorem abnormalAttempts_or_abnormalSelectsEutran : Apart abnormalAttempts abnormalSelectsEutran := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2.2⟩
theorem abnormalAttempts_or_abnormalSelectsPlmn : Apart abnormalAttempts abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2.2⟩
theorem abnormalAttempts_or_abnormalSingleState : Apart abnormalAttempts abnormalSingleState := ⟨fun x h k => by grind⟩
theorem abnormalAttempts_or_abnormalSnpns : Apart abnormalAttempts abnormalSnpns := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2⟩
theorem abnormalAttempts_or_abnormalStatus : Apart abnormalAttempts abnormalStatus := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2⟩
theorem abnormalAttempts_or_leavesEpsAlone : Apart abnormalAttempts leavesEpsAlone := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalDisablesN1 : Apart abnormalAttemptsOrSearches abnormalDisablesN1 := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalEps : Apart abnormalAttemptsOrSearches abnormalEps := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalForgetsIds : Apart abnormalAttemptsOrSearches abnormalForgetsIds := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalKeepsIds : Apart abnormalAttemptsOrSearches abnormalKeepsIds := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalPlmns : Apart abnormalAttemptsOrSearches abnormalPlmns := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalSelectsEutran : Apart abnormalAttemptsOrSearches abnormalSelectsEutran := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalSelectsPlmn : Apart abnormalAttemptsOrSearches abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2.2⟩
def abnormalAttemptsOrSearches_with_abnormalSingleState : Agree abnormalAttemptsOrSearches abnormalSingleState := ⟨{ facts := [(supportsS1, false), (singleRegistration, true), (requestFor .gpp, true)], deed := enters plmnSearch, done := true }, by decide +kernel⟩
theorem abnormalAttemptsOrSearches_or_abnormalSnpns : Apart abnormalAttemptsOrSearches abnormalSnpns := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2.2⟩
theorem abnormalAttemptsOrSearches_or_abnormalStatus : Apart abnormalAttemptsOrSearches abnormalStatus := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2⟩
theorem abnormalAttemptsOrSearches_or_leavesEpsAlone : Apart abnormalAttemptsOrSearches leavesEpsAlone := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.1 k.2⟩
theorem abnormalDisablesN1_or_abnormalEps : Apart abnormalDisablesN1 abnormalEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem abnormalDisablesN1_or_abnormalForgetsIds : Apart abnormalDisablesN1 abnormalForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalDisablesN1_or_abnormalKeepsIds : Apart abnormalDisablesN1 abnormalKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalDisablesN1_or_abnormalMaySearch : Apart abnormalDisablesN1 abnormalMaySearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalDisablesN1_or_abnormalPlmns : Apart abnormalDisablesN1 abnormalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalDisablesN1_or_abnormalSelectsEutran : Apart abnormalDisablesN1 abnormalSelectsEutran := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem abnormalDisablesN1_or_abnormalSelectsPlmn : Apart abnormalDisablesN1 abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem abnormalDisablesN1_or_abnormalSingleState : Apart abnormalDisablesN1 abnormalSingleState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.1 h.2.2.2⟩
theorem abnormalDisablesN1_or_abnormalSnpns : Apart abnormalDisablesN1 abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalDisablesN1_or_abnormalStatus : Apart abnormalDisablesN1 abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem abnormalDisablesN1_or_leavesEpsAlone : Apart abnormalDisablesN1 leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem abnormalEps_or_abnormalForgetsIds : Apart abnormalEps abnormalForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalEps_or_abnormalKeepsIds : Apart abnormalEps abnormalKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalEps_or_abnormalMaySearch : Apart abnormalEps abnormalMaySearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalEps_or_abnormalPlmns : Apart abnormalEps abnormalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalEps_or_abnormalSelectsEutran : Apart abnormalEps abnormalSelectsEutran := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem abnormalEps_or_abnormalSelectsPlmn : Apart abnormalEps abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem abnormalEps_or_abnormalSingleState : Apart abnormalEps abnormalSingleState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.1 h.2.2.2⟩
theorem abnormalEps_or_abnormalSnpns : Apart abnormalEps abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalEps_or_abnormalStatus : Apart abnormalEps abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem abnormalEps_or_leavesEpsAlone : Apart abnormalEps leavesEpsAlone := ⟨fun x h k => by grind⟩
theorem abnormalForgetsIds_or_abnormalKeepsIds : Apart abnormalForgetsIds abnormalKeepsIds := ⟨fun x h k => by grind⟩
theorem abnormalForgetsIds_or_abnormalMaySearch : Apart abnormalForgetsIds abnormalMaySearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalForgetsIds_or_abnormalPlmns : Apart abnormalForgetsIds abnormalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalForgetsIds_or_abnormalSelectsEutran : Apart abnormalForgetsIds abnormalSelectsEutran := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem abnormalForgetsIds_or_abnormalSelectsPlmn : Apart abnormalForgetsIds abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem abnormalForgetsIds_or_abnormalSingleState : Apart abnormalForgetsIds abnormalSingleState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.1 h.2.2⟩
theorem abnormalForgetsIds_or_abnormalSnpns : Apart abnormalForgetsIds abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalForgetsIds_or_abnormalStatus : Apart abnormalForgetsIds abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalForgetsIds_or_leavesEpsAlone : Apart abnormalForgetsIds leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalKeepsIds_or_abnormalMaySearch : Apart abnormalKeepsIds abnormalMaySearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalKeepsIds_or_abnormalPlmns : Apart abnormalKeepsIds abnormalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalKeepsIds_or_abnormalSelectsEutran : Apart abnormalKeepsIds abnormalSelectsEutran := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem abnormalKeepsIds_or_abnormalSelectsPlmn : Apart abnormalKeepsIds abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem abnormalKeepsIds_or_abnormalSingleState : Apart abnormalKeepsIds abnormalSingleState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.1 h.2.2⟩
theorem abnormalKeepsIds_or_abnormalSnpns : Apart abnormalKeepsIds abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalKeepsIds_or_abnormalStatus : Apart abnormalKeepsIds abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalKeepsIds_or_leavesEpsAlone : Apart abnormalKeepsIds leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalMaySearch_or_abnormalPlmns : Apart abnormalMaySearch abnormalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalMaySearch_or_abnormalSelectsEutran : Apart abnormalMaySearch abnormalSelectsEutran := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem abnormalMaySearch_or_abnormalSelectsPlmn : Apart abnormalMaySearch abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
def abnormalMaySearch_with_abnormalSingleState : Agree abnormalMaySearch abnormalSingleState := ⟨{ facts := [(supportsS1, false), (singleRegistration, true), (requestFor .gpp, true)], deed := enters plmnSearch, done := true }, by decide +kernel⟩
theorem abnormalMaySearch_or_abnormalSnpns : Apart abnormalMaySearch abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalMaySearch_or_abnormalStatus : Apart abnormalMaySearch abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalMaySearch_or_leavesEpsAlone : Apart abnormalMaySearch leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalPlmns_or_abnormalSelectsEutran : Apart abnormalPlmns abnormalSelectsEutran := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem abnormalPlmns_or_abnormalSelectsPlmn : Apart abnormalPlmns abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem abnormalPlmns_or_abnormalSingleState : Apart abnormalPlmns abnormalSingleState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.1 h.2.2⟩
theorem abnormalPlmns_or_abnormalSnpns : Apart abnormalPlmns abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem abnormalPlmns_or_abnormalStatus : Apart abnormalPlmns abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalPlmns_or_leavesEpsAlone : Apart abnormalPlmns leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalSelectsEutran_or_abnormalSelectsPlmn : Apart abnormalSelectsEutran abnormalSelectsPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem abnormalSelectsEutran_or_abnormalSingleState : Apart abnormalSelectsEutran abnormalSingleState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.1 h.2.2.2⟩
theorem abnormalSelectsEutran_or_abnormalSnpns : Apart abnormalSelectsEutran abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalSelectsEutran_or_abnormalStatus : Apart abnormalSelectsEutran abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem abnormalSelectsEutran_or_leavesEpsAlone : Apart abnormalSelectsEutran leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem abnormalSelectsPlmn_or_abnormalSingleState : Apart abnormalSelectsPlmn abnormalSingleState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.2.2.1 h.2.2.2⟩
theorem abnormalSelectsPlmn_or_abnormalSnpns : Apart abnormalSelectsPlmn abnormalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem abnormalSelectsPlmn_or_abnormalStatus : Apart abnormalSelectsPlmn abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem abnormalSelectsPlmn_or_leavesEpsAlone : Apart abnormalSelectsPlmn leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem abnormalSingleState_or_abnormalSnpns : Apart abnormalSingleState abnormalSnpns := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2.2⟩
theorem abnormalSingleState_or_abnormalStatus : Apart abnormalSingleState abnormalStatus := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2⟩
theorem abnormalSingleState_or_leavesEpsAlone : Apart abnormalSingleState leavesEpsAlone := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.2.2.1 k.2⟩
theorem abnormalSnpns_or_abnormalStatus : Apart abnormalSnpns abnormalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalSnpns_or_leavesEpsAlone : Apart abnormalSnpns leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem abnormalStatus_or_leavesEpsAlone : Apart abnormalStatus leavesEpsAlone := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem acceptsDeregistration_or_answersCagCellsOnly : Apart acceptsDeregistration answersCagCellsOnly := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem acceptsDeregistration_or_answersCagNotAuthorized : Apart acceptsDeregistration answersCagNotAuthorized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem acceptsDeregistration_or_answersPermanentlyNotAuthorized : Apart acceptsDeregistration answersPermanentlyNotAuthorized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem acceptsDeregistration_or_answersTemporarilyNotAuthorized : Apart acceptsDeregistration answersTemporarilyNotAuthorized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem acceptsDeregistration_or_answersWithoutCag : Apart acceptsDeregistration answersWithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem acceptsDeregistration_or_bothCompleted : Apart acceptsDeregistration bothCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem acceptsDeregistration_or_doesNotAnswerSwitchOff : Apart acceptsDeregistration doesNotAnswerSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem acceptsDeregistration_or_initiatesForTheRest : Apart acceptsDeregistration initiatesForTheRest := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := k; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) h.2⟩
theorem acceptsDeregistration_or_marksInactive3gpp : Apart acceptsDeregistration marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem acceptsDeregistration_or_marksInactiveNon3gpp : Apart acceptsDeregistration marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem acceptsDeregistration_or_no76WithoutCag : Apart acceptsDeregistration no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem acceptsDeregistration_or_noAcceptForSwitchOff : Apart acceptsDeregistration noAcceptForSwitchOff := ⟨fun x h k => by grind⟩
theorem acceptsDeregistration_or_switchOffCompletesAtReceipt : Apart acceptsDeregistration switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem acceptsDeregistration_or_ueOneCompleted : Apart acceptsDeregistration ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem acceptsInCollision_or_answersCagCellsOnly : Apart acceptsInCollision answersCagCellsOnly := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem acceptsInCollision_or_answersCagNotAuthorized : Apart acceptsInCollision answersCagNotAuthorized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem acceptsInCollision_or_answersPermanentlyNotAuthorized : Apart acceptsInCollision answersPermanentlyNotAuthorized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem acceptsInCollision_or_answersTemporarilyNotAuthorized : Apart acceptsInCollision answersTemporarilyNotAuthorized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem acceptsInCollision_or_answersWithoutCag : Apart acceptsInCollision answersWithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem acceptsInCollision_or_bothCompleted : Apart acceptsInCollision bothCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem acceptsInCollision_or_doesNotAnswerSwitchOff : Apart acceptsInCollision doesNotAnswerSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem acceptsInCollision_or_initiatesForTheRest : Apart acceptsInCollision initiatesForTheRest := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := k; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) h.2.2⟩
theorem acceptsInCollision_or_marksInactive3gpp : Apart acceptsInCollision marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem acceptsInCollision_or_marksInactiveNon3gpp : Apart acceptsInCollision marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem acceptsInCollision_or_no76WithoutCag : Apart acceptsInCollision no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem acceptsInCollision_or_noAcceptForSwitchOff : Apart acceptsInCollision noAcceptForSwitchOff := ⟨fun x h k => by grind⟩
theorem acceptsInCollision_or_switchOffCompletesAtReceipt : Apart acceptsInCollision switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem acceptsInCollision_or_ueOneCompleted : Apart acceptsInCollision ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem amfFreesUserPlane3gpp_or_amfFreesUserPlaneBesidePdn : Apart amfFreesUserPlane3gpp amfFreesUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlane3gpp_or_amfFreesUserPlaneNon3gpp : Apart amfFreesUserPlane3gpp amfFreesUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlane3gpp_or_amfKeepsOtherSessions : Apart amfFreesUserPlane3gpp amfKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem amfFreesUserPlane3gpp_or_amfLeavesMulticast : Apart amfFreesUserPlane3gpp amfLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlane3gpp_or_amfReleasesMa3gpp : Apart amfFreesUserPlane3gpp amfReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlane3gpp_or_amfReleasesMaNon3gpp : Apart amfFreesUserPlane3gpp amfReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem amfFreesUserPlane3gpp_or_amfReleasesSessions : Apart amfFreesUserPlane3gpp amfReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
def amfFreesUserPlaneBesidePdn_with_amfFreesUserPlaneNon3gpp : Agree amfFreesUserPlaneBesidePdn amfFreesUserPlaneNon3gpp := ⟨{ facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true), (sessionOn .gpp, true)], deed := releasesUserPlane .non, done := true }, by decide +kernel⟩
theorem amfFreesUserPlaneBesidePdn_or_amfKeepsOtherSessions : Apart amfFreesUserPlaneBesidePdn amfKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem amfFreesUserPlaneBesidePdn_or_amfLeavesMulticast : Apart amfFreesUserPlaneBesidePdn amfLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlaneBesidePdn_or_amfReleasesMa3gpp : Apart amfFreesUserPlaneBesidePdn amfReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlaneBesidePdn_or_amfReleasesMaNon3gpp : Apart amfFreesUserPlaneBesidePdn amfReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem amfFreesUserPlaneBesidePdn_or_amfReleasesSessions : Apart amfFreesUserPlaneBesidePdn amfReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem amfFreesUserPlaneNon3gpp_or_amfKeepsOtherSessions : Apart amfFreesUserPlaneNon3gpp amfKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem amfFreesUserPlaneNon3gpp_or_amfLeavesMulticast : Apart amfFreesUserPlaneNon3gpp amfLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlaneNon3gpp_or_amfReleasesMa3gpp : Apart amfFreesUserPlaneNon3gpp amfReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfFreesUserPlaneNon3gpp_or_amfReleasesMaNon3gpp : Apart amfFreesUserPlaneNon3gpp amfReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem amfFreesUserPlaneNon3gpp_or_amfReleasesSessions : Apart amfFreesUserPlaneNon3gpp amfReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem amfKeepsOtherSessions_or_amfLeavesMulticast : Apart amfKeepsOtherSessions amfLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem amfKeepsOtherSessions_or_amfReleasesMa3gpp : Apart amfKeepsOtherSessions amfReleasesMa3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem amfKeepsOtherSessions_or_amfReleasesMaNon3gpp : Apart amfKeepsOtherSessions amfReleasesMaNon3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem amfKeepsOtherSessions_or_amfReleasesSessions : Apart amfKeepsOtherSessions amfReleasesSessions := ⟨fun x h k => by grind [Access.all]⟩
theorem amfLeavesMulticast_or_amfReleasesMa3gpp : Apart amfLeavesMulticast amfReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfLeavesMulticast_or_amfReleasesMaNon3gpp : Apart amfLeavesMulticast amfReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem amfLeavesMulticast_or_amfReleasesSessions : Apart amfLeavesMulticast amfReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem amfOwnKeepsOtherSessions_or_amfOwnLeavesMulticast : Apart amfOwnKeepsOtherSessions amfOwnLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem amfOwnKeepsOtherSessions_or_amfOwnReleasesMa3gpp : Apart amfOwnKeepsOtherSessions amfOwnReleasesMa3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem amfOwnKeepsOtherSessions_or_amfOwnReleasesMaNon3gpp : Apart amfOwnKeepsOtherSessions amfOwnReleasesMaNon3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem amfOwnKeepsOtherSessions_or_amfOwnReleasesMaOnBoth : Apart amfOwnKeepsOtherSessions amfOwnReleasesMaOnBoth := ⟨fun x h k => by grind [Access.all]⟩
theorem amfOwnKeepsOtherSessions_or_amfOwnReleasesSessions : Apart amfOwnKeepsOtherSessions amfOwnReleasesSessions := ⟨fun x h k => by grind [Access.all]⟩
theorem amfOwnLeavesMulticast_or_amfOwnReleasesMa3gpp : Apart amfOwnLeavesMulticast amfOwnReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem amfOwnLeavesMulticast_or_amfOwnReleasesMaNon3gpp : Apart amfOwnLeavesMulticast amfOwnReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem amfOwnLeavesMulticast_or_amfOwnReleasesMaOnBoth : Apart amfOwnLeavesMulticast amfOwnReleasesMaOnBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem amfOwnLeavesMulticast_or_amfOwnReleasesSessions : Apart amfOwnLeavesMulticast amfOwnReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem amfOwnReleasesMa3gpp_or_amfOwnReleasesMaNon3gpp : Apart amfOwnReleasesMa3gpp amfOwnReleasesMaNon3gpp := ⟨fun x h k => by grind⟩
def amfOwnReleasesMa3gpp_with_amfOwnReleasesMaOnBoth : Agree amfOwnReleasesMa3gpp amfOwnReleasesMaOnBoth := ⟨{ facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true), (requestFor .non, true)], deed := releases, done := true }, by decide +kernel⟩
theorem amfOwnReleasesMa3gpp_or_amfOwnReleasesSessions : Apart amfOwnReleasesMa3gpp amfOwnReleasesSessions := ⟨fun x h k => by grind⟩
def amfOwnReleasesMaNon3gpp_with_amfOwnReleasesMaOnBoth : Agree amfOwnReleasesMaNon3gpp amfOwnReleasesMaOnBoth := ⟨{ facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true), (requestFor .gpp, true)], deed := releases, done := true }, by decide +kernel⟩
theorem amfOwnReleasesMaNon3gpp_or_amfOwnReleasesSessions : Apart amfOwnReleasesMaNon3gpp amfOwnReleasesSessions := ⟨fun x h k => by grind⟩
theorem amfOwnReleasesMaOnBoth_or_amfOwnReleasesSessions : Apart amfOwnReleasesMaOnBoth amfOwnReleasesSessions := ⟨fun x h k => by grind⟩
theorem amfReleasesMa3gpp_or_amfReleasesMaNon3gpp : Apart amfReleasesMa3gpp amfReleasesMaNon3gpp := ⟨fun x h k => by grind⟩
theorem amfReleasesMa3gpp_or_amfReleasesSessions : Apart amfReleasesMa3gpp amfReleasesSessions := ⟨fun x h k => by grind⟩
theorem amfReleasesMaNon3gpp_or_amfReleasesSessions : Apart amfReleasesMaNon3gpp amfReleasesSessions := ⟨fun x h k => by grind⟩
theorem answersCagCellsOnly_or_answersCagNotAuthorized : Apart answersCagCellsOnly answersCagNotAuthorized := ⟨fun x h k => by grind⟩
def answersCagCellsOnly_with_answersPermanentlyNotAuthorized : Agree answersCagCellsOnly answersPermanentlyNotAuthorized := ⟨{ facts := [(asksSwitchOff, false), (cagCell, false), (onlyViaCag, true), (supportsCag, true), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, true)], deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
def answersCagCellsOnly_with_answersTemporarilyNotAuthorized : Agree answersCagCellsOnly answersTemporarilyNotAuthorized := ⟨{ facts := [(asksSwitchOff, false), (cagCell, false), (onlyViaCag, true), (supportsCag, true), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, false)], deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
theorem answersCagCellsOnly_or_answersWithoutCag : Apart answersCagCellsOnly answersWithoutCag := ⟨fun x h k => by grind⟩
theorem answersCagCellsOnly_or_bothCompleted : Apart answersCagCellsOnly bothCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersCagCellsOnly_or_doesNotAnswerSwitchOff : Apart answersCagCellsOnly doesNotAnswerSwitchOff := ⟨fun x h k => by grind⟩
theorem answersCagCellsOnly_or_initiatesForTheRest : Apart answersCagCellsOnly initiatesForTheRest := ⟨fun x h k => by grind⟩
theorem answersCagCellsOnly_or_marksInactive3gpp : Apart answersCagCellsOnly marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagCellsOnly_or_marksInactiveNon3gpp : Apart answersCagCellsOnly marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagCellsOnly_or_no76WithoutCag : Apart answersCagCellsOnly no76WithoutCag := ⟨fun x h k => by grind⟩
theorem answersCagCellsOnly_or_noAcceptForSwitchOff : Apart answersCagCellsOnly noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagCellsOnly_or_switchOffCompletesAtReceipt : Apart answersCagCellsOnly switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagCellsOnly_or_ueOneCompleted : Apart answersCagCellsOnly ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
def answersCagNotAuthorized_with_answersPermanentlyNotAuthorized : Agree answersCagNotAuthorized answersPermanentlyNotAuthorized := ⟨{ facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, true), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, true)], deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
def answersCagNotAuthorized_with_answersTemporarilyNotAuthorized : Agree answersCagNotAuthorized answersTemporarilyNotAuthorized := ⟨{ facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, true), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, false)], deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
theorem answersCagNotAuthorized_or_answersWithoutCag : Apart answersCagNotAuthorized answersWithoutCag := ⟨fun x h k => by grind⟩
theorem answersCagNotAuthorized_or_bothCompleted : Apart answersCagNotAuthorized bothCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersCagNotAuthorized_or_doesNotAnswerSwitchOff : Apart answersCagNotAuthorized doesNotAnswerSwitchOff := ⟨fun x h k => by grind⟩
theorem answersCagNotAuthorized_or_initiatesForTheRest : Apart answersCagNotAuthorized initiatesForTheRest := ⟨fun x h k => by grind⟩
theorem answersCagNotAuthorized_or_marksInactive3gpp : Apart answersCagNotAuthorized marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagNotAuthorized_or_marksInactiveNon3gpp : Apart answersCagNotAuthorized marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagNotAuthorized_or_no76WithoutCag : Apart answersCagNotAuthorized no76WithoutCag := ⟨fun x h k => by grind⟩
theorem answersCagNotAuthorized_or_noAcceptForSwitchOff : Apart answersCagNotAuthorized noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagNotAuthorized_or_switchOffCompletesAtReceipt : Apart answersCagNotAuthorized switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersCagNotAuthorized_or_ueOneCompleted : Apart answersCagNotAuthorized ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersPermanentlyNotAuthorized_or_answersTemporarilyNotAuthorized : Apart answersPermanentlyNotAuthorized answersTemporarilyNotAuthorized := ⟨fun x h k => by grind⟩
def answersPermanentlyNotAuthorized_with_answersWithoutCag : Agree answersPermanentlyNotAuthorized answersWithoutCag := ⟨{ facts := [(asksSwitchOff, false), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, true), (cagCell, true), (cellCagAuthorized, false), (supportsCag, false)], deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
theorem answersPermanentlyNotAuthorized_or_bothCompleted : Apart answersPermanentlyNotAuthorized bothCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersPermanentlyNotAuthorized_or_doesNotAnswerSwitchOff : Apart answersPermanentlyNotAuthorized doesNotAnswerSwitchOff := ⟨fun x h k => by grind⟩
theorem answersPermanentlyNotAuthorized_or_initiatesForTheRest : Apart answersPermanentlyNotAuthorized initiatesForTheRest := ⟨fun x h k => by grind⟩
theorem answersPermanentlyNotAuthorized_or_marksInactive3gpp : Apart answersPermanentlyNotAuthorized marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersPermanentlyNotAuthorized_or_marksInactiveNon3gpp : Apart answersPermanentlyNotAuthorized marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersPermanentlyNotAuthorized_or_no76WithoutCag : Apart answersPermanentlyNotAuthorized no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersPermanentlyNotAuthorized_or_noAcceptForSwitchOff : Apart answersPermanentlyNotAuthorized noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersPermanentlyNotAuthorized_or_switchOffCompletesAtReceipt : Apart answersPermanentlyNotAuthorized switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersPermanentlyNotAuthorized_or_ueOneCompleted : Apart answersPermanentlyNotAuthorized ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
def answersTemporarilyNotAuthorized_with_answersWithoutCag : Agree answersTemporarilyNotAuthorized answersWithoutCag := ⟨{ facts := [(asksSwitchOff, false), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, false)], deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
theorem answersTemporarilyNotAuthorized_or_bothCompleted : Apart answersTemporarilyNotAuthorized bothCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersTemporarilyNotAuthorized_or_doesNotAnswerSwitchOff : Apart answersTemporarilyNotAuthorized doesNotAnswerSwitchOff := ⟨fun x h k => by grind⟩
theorem answersTemporarilyNotAuthorized_or_initiatesForTheRest : Apart answersTemporarilyNotAuthorized initiatesForTheRest := ⟨fun x h k => by grind⟩
theorem answersTemporarilyNotAuthorized_or_marksInactive3gpp : Apart answersTemporarilyNotAuthorized marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersTemporarilyNotAuthorized_or_marksInactiveNon3gpp : Apart answersTemporarilyNotAuthorized marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersTemporarilyNotAuthorized_or_no76WithoutCag : Apart answersTemporarilyNotAuthorized no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersTemporarilyNotAuthorized_or_noAcceptForSwitchOff : Apart answersTemporarilyNotAuthorized noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersTemporarilyNotAuthorized_or_switchOffCompletesAtReceipt : Apart answersTemporarilyNotAuthorized switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem answersTemporarilyNotAuthorized_or_ueOneCompleted : Apart answersTemporarilyNotAuthorized ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem answersWithoutCag_or_bothCompleted : Apart answersWithoutCag bothCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersWithoutCag_or_doesNotAnswerSwitchOff : Apart answersWithoutCag doesNotAnswerSwitchOff := ⟨fun x h k => by grind⟩
theorem answersWithoutCag_or_initiatesForTheRest : Apart answersWithoutCag initiatesForTheRest := ⟨fun x h k => by grind⟩
theorem answersWithoutCag_or_marksInactive3gpp : Apart answersWithoutCag marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersWithoutCag_or_marksInactiveNon3gpp : Apart answersWithoutCag marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersWithoutCag_or_no76WithoutCag : Apart answersWithoutCag no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem answersWithoutCag_or_noAcceptForSwitchOff : Apart answersWithoutCag noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersWithoutCag_or_switchOffCompletesAtReceipt : Apart answersWithoutCag switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem answersWithoutCag_or_ueOneCompleted : Apart answersWithoutCag ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
def aun3First_with_containerOnlyThen : Agree aun3First containerOnlyThen := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (connected .gpp, false), (needsNonCleartext, true)], container := true }, by decide +kernel⟩
def aun3First_with_disasterRoamingLeftOver3gpp : Agree aun3First disasterRoamingLeftOver3gpp := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (registeredForDisasterRoaming, true)], reason := registeredElsewhere }, by decide +kernel⟩
def aun3First_with_identifiesByGuti : Agree aun3First identifiesByGuti := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (hasValidGuti, true)], identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
def aun3First_with_identifiesByPei : Agree aun3First identifiesByPei := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (hasValidGuti, false), (hasValidSuci, false)], identity := imeiExample }, by decide +kernel⟩
def aun3First_with_identifiesByStoredSuci : Agree aun3First identifiesByStoredSuci := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (hasValidGuti, false), (runs t3519, true)], identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def aun3First_with_identifiesBySuci : Agree aun3First identifiesBySuci := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (hasValidGuti, false), (hasValidSuci, true)], identity := suciExample }, by decide +kernel⟩
def aun3First_with_includesContainer : Agree aun3First includesContainer := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (connected .gpp, false), (needsNonCleartext, true)], container := true }, by decide +kernel⟩
def aun3First_with_indicatesSwitchOff : Agree aun3First indicatesSwitchOff := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false)], reason := usimRemoval, switchOff := true }, by decide +kernel⟩
def aun3First_with_indicatesWantedAccess : Agree aun3First indicatesWantedAccess := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (wanted .gpp, true), (wanted .non, false)] }, by decide +kernel⟩
def aun3First_with_leavesBothInSamePlmn : Agree aun3First leavesBothInSamePlmn := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (samePlmnOnBoth, true)], accesses := [.gpp, .non] }, by decide +kernel⟩
def aun3First_with_leavesWhereRegistered : Agree aun3First leavesWhereRegistered := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (registered .gpp, true)] }, by decide +kernel⟩
def aun3First_with_mayTellUnavailability : Agree aun3First mayTellUnavailability := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [0])] }, by decide +kernel⟩
def aun3First_with_noSwitchOffOtherwise : Agree aun3First noSwitchOffOtherwise := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false)], reason := otherReason }, by decide +kernel⟩
def aun3First_with_tellsUnavailability : Agree aun3First tellsUnavailability := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [8, 0, 1, 0])] }, by decide +kernel⟩
def aun3First_with_unavailabilityOnlyThen : Agree aun3First unavailabilityOnlyThen := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false)], reason := unavailability, ies := [(0x3c, [0])] }, by decide +kernel⟩
def aun3First_with_unavailabilityOver3gpp : Agree aun3First unavailabilityOver3gpp := ⟨{ facts := [(is5gRg, true), (hasRegisteredAun3, false), (canStoreContexts, false)], reason := unavailability }, by decide +kernel⟩
theorem barredKeepsCoreNetwork_or_barredMayLeaveLocally : Apart barredKeepsCoreNetwork barredMayLeaveLocally := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem barredKeepsCoreNetwork_or_barredNotSent : Apart barredKeepsCoreNetwork barredNotSent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem barredKeepsCoreNetwork_or_barredStays : Apart barredKeepsCoreNetwork barredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem barredMayLeaveLocally_or_barredNotSent : Apart barredMayLeaveLocally barredNotSent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem barredMayLeaveLocally_or_barredStays : Apart barredMayLeaveLocally barredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem barredNotSent_or_barredStays : Apart barredNotSent barredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem bothCompleted_or_doesNotAnswerSwitchOff : Apart bothCompleted doesNotAnswerSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem bothCompleted_or_initiatesForTheRest : Apart bothCompleted initiatesForTheRest := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := k; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) h.2.2.2⟩
theorem bothCompleted_or_marksInactive3gpp : Apart bothCompleted marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem bothCompleted_or_marksInactiveNon3gpp : Apart bothCompleted marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem bothCompleted_or_no76WithoutCag : Apart bothCompleted no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem bothCompleted_or_noAcceptForSwitchOff : Apart bothCompleted noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem bothCompleted_or_ueOneCompleted : Apart bothCompleted ueOneCompleted := ⟨fun x h k => by simp_all⟩
theorem causeForAdmission_or_causeForCag : Apart causeForAdmission causeForCag := ⟨fun x h k => by simp_all [sliceAdmission, cagRestrictions]⟩
theorem causeForAdmission_or_causeForDisasterAllowable : Apart causeForAdmission causeForDisasterAllowable := ⟨fun x h k => by simp_all [sliceAdmission, disasterOver]⟩
theorem causeForAdmission_or_causeForDisasterForbidden : Apart causeForAdmission causeForDisasterForbidden := ⟨fun x h k => by simp_all [sliceAdmission, disasterOver]⟩
theorem causeForAdmission_or_causeForIab : Apart causeForAdmission causeForIab := ⟨fun x h k => by simp_all [sliceAdmission, iabNotAuthorized]⟩
theorem causeForAdmission_or_causeForLocation : Apart causeForAdmission causeForLocation := ⟨fun x h k => by simp_all [sliceAdmission, locationNotAllowed]⟩
theorem causeForAdmission_or_causeForNssaa : Apart causeForAdmission causeForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, sliceAdmission]⟩
theorem causeForAdmission_or_causeForUas : Apart causeForAdmission causeForUas := ⟨fun x h k => by simp_all [sliceAdmission, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForAdmission_with_causeIfProvided : Agree causeForAdmission causeIfProvided := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (causeProvided, true)], reason := sliceAdmission, cause := some 62, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForAdmission_or_extendedForNssaa : Apart causeForAdmission extendedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, sliceAdmission]⟩
theorem causeForAdmission_or_givesCagList : Apart causeForAdmission givesCagList := ⟨fun x h k => by simp_all [sliceAdmission, cagRestrictions]⟩
def causeForAdmission_with_indicatesReregistration : Agree causeForAdmission indicatesReregistration := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (reregistrationNeeded, true)], reason := sliceAdmission, reregister := true, cause := some 62 }, by decide +kernel⟩
theorem causeForAdmission_or_listsForbiddenTais : Apart causeForAdmission listsForbiddenTais := ⟨fun x h k => by simp_all [sliceAdmission, satelliteTaisForbidden]⟩
def causeForAdmission_with_mayAssignWaitRange : Agree causeForAdmission mayAssignWaitRange := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (hasNewWaitRange, true)], reason := sliceAdmission, cause := some 62, ies := [(0x2c, [])] }, by decide +kernel⟩
def causeForAdmission_with_mayGiveCagList : Agree causeForAdmission mayGiveCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (hasNewCagList, true)], reason := sliceAdmission, cause := some 62, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForAdmission_with_mayGiveExtendedCagList : Agree causeForAdmission mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := sliceAdmission, cause := some 62, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForAdmission_with_mayGiveExtendedRejected : Agree causeForAdmission mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := sliceAdmission, cause := some 62, ies := [(0x68, [])] }, by decide +kernel⟩
theorem causeForAdmission_or_mayGiveLowerBound : Apart causeForAdmission mayGiveLowerBound := ⟨fun x h k => by simp_all [sliceAdmission, locationNotAllowed, otherNetworkReason]⟩
def causeForAdmission_with_mayGiveRejected : Agree causeForAdmission mayGiveRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := sliceAdmission, cause := some 62, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForAdmission_with_mayGiveT3346 : Agree causeForAdmission mayGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (congestionControl, true)], reason := sliceAdmission, cause := some 62, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForAdmission_or_mayGiveWaitRange : Apart causeForAdmission mayGiveWaitRange := ⟨fun x h k => by simp_all [sliceAdmission, disasterOver]⟩
theorem causeForAdmission_or_mbsrLeaves : Apart causeForAdmission mbsrLeaves := ⟨fun x h k => by simp_all [sliceAdmission, mbsrNoLonger]⟩
theorem causeForAdmission_or_mbsrReturns : Apart causeForAdmission mbsrReturns := ⟨fun x h k => by simp_all [sliceAdmission, mbsrNow]⟩
theorem causeForAdmission_or_mbsrStaysAsUe : Apart causeForAdmission mbsrStaysAsUe := ⟨fun x h k => by simp_all [sliceAdmission, mbsrNoLonger]⟩
def causeForAdmission_with_networkBothInSamePlmn : Agree causeForAdmission networkBothInSamePlmn := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (samePlmnOnBoth, true)], reason := sliceAdmission, accesses := [.gpp, .non], cause := some 62 }, by decide +kernel⟩
def causeForAdmission_with_networkIndicatesWantedAccess : Agree causeForAdmission networkIndicatesWantedAccess := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (wanted .gpp, true), (wanted .non, false)], reason := sliceAdmission, cause := some 62 }, by decide +kernel⟩
def causeForAdmission_with_networkWhereRegistered : Agree causeForAdmission networkWhereRegistered := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (registered .gpp, true)], reason := sliceAdmission, cause := some 62 }, by decide +kernel⟩
def causeForAdmission_with_onlyGiveExtendedCagList : Agree causeForAdmission onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsExtendedCagList, true)], reason := sliceAdmission, cause := some 62, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForAdmission_with_onlyGiveT3346 : Agree causeForAdmission onlyGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (congestionControl, true)], reason := sliceAdmission, cause := some 62, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForAdmission_or_otherCauseWithoutCag : Apart causeForAdmission otherCauseWithoutCag := ⟨fun x h k => by simp_all [sliceAdmission, cagRestrictions]⟩
def causeForAdmission_with_providesMapped : Agree causeForAdmission providesMapped := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (mappedRequired, true)], reason := sliceAdmission, cause := some 62, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeForAdmission_with_regionalTaisViaSatellite : Agree causeForAdmission regionalTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], reason := sliceAdmission, cause := some 62, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem causeForAdmission_or_rejectedForNssaa : Apart causeForAdmission rejectedForNssaa := ⟨fun x h k => by grind⟩
def causeForAdmission_with_roamingTaisViaSatellite : Agree causeForAdmission roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], reason := sliceAdmission, cause := some 62, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem causeForAdmission_or_updatesUtilization : Apart causeForAdmission updatesUtilization := ⟨fun x h k => by simp_all [sliceAdmission, utilizationUpdate]⟩
theorem causeForAdmission_or_updatesUtilizationBySatellite : Apart causeForAdmission updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [sliceAdmission, utilizationUpdate]⟩
def causeForAdmission_with_utilizationRestricts : Agree causeForAdmission utilizationRestricts := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], reason := sliceAdmission, cause := some 62, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem causeForCag_or_causeForDisasterAllowable : Apart causeForCag causeForDisasterAllowable := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
theorem causeForCag_or_causeForDisasterForbidden : Apart causeForCag causeForDisasterForbidden := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
theorem causeForCag_or_causeForIab : Apart causeForCag causeForIab := ⟨fun x h k => by simp_all [cagRestrictions, iabNotAuthorized]⟩
theorem causeForCag_or_causeForLocation : Apart causeForCag causeForLocation := ⟨fun x h k => by simp_all [cagRestrictions, locationNotAllowed]⟩
theorem causeForCag_or_causeForNssaa : Apart causeForCag causeForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
theorem causeForCag_or_causeForUas : Apart causeForCag causeForUas := ⟨fun x h k => by simp_all [cagRestrictions, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForCag_with_causeIfProvided : Agree causeForCag causeIfProvided := ⟨{ facts := [(supportsCag, true), (causeProvided, true)], reason := cagRestrictions, cause := some 76, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForCag_or_extendedForNssaa : Apart causeForCag extendedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def causeForCag_with_indicatesReregistration : Agree causeForCag indicatesReregistration := ⟨{ facts := [(supportsCag, true), (reregistrationNeeded, true)], reason := cagRestrictions, reregister := true, cause := some 76 }, by decide +kernel⟩
theorem causeForCag_or_listsForbiddenTais : Apart causeForCag listsForbiddenTais := ⟨fun x h k => by simp_all [cagRestrictions, satelliteTaisForbidden]⟩
def causeForCag_with_mayAssignWaitRange : Agree causeForCag mayAssignWaitRange := ⟨{ facts := [(supportsCag, true), (hasNewWaitRange, true)], reason := cagRestrictions, cause := some 76, ies := [(0x2c, [])] }, by decide +kernel⟩
theorem causeForCag_or_mayGiveBackOff : Apart causeForCag mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, cagRestrictions]⟩
def causeForCag_with_mayGiveCagList : Agree causeForCag mayGiveCagList := ⟨{ facts := [(supportsCag, true), (hasNewCagList, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForCag_with_mayGiveExtendedCagList : Agree causeForCag mayGiveExtendedCagList := ⟨{ facts := [(supportsCag, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := cagRestrictions, cause := some 76, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForCag_with_mayGiveExtendedRejected : Agree causeForCag mayGiveExtendedRejected := ⟨{ facts := [(supportsCag, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := cagRestrictions, cause := some 76, ies := [(0x68, [])] }, by decide +kernel⟩
theorem causeForCag_or_mayGiveLowerBound : Apart causeForCag mayGiveLowerBound := ⟨fun x h k => by simp_all [cagRestrictions, locationNotAllowed, otherNetworkReason]⟩
def causeForCag_with_mayGiveRejected : Agree causeForCag mayGiveRejected := ⟨{ facts := [(supportsCag, true), (rejectsSlices, true)], reason := cagRestrictions, cause := some 76, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForCag_with_mayGiveT3346 : Agree causeForCag mayGiveT3346 := ⟨{ facts := [(supportsCag, true), (congestionControl, true)], reason := cagRestrictions, cause := some 76, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForCag_or_mayGiveWaitRange : Apart causeForCag mayGiveWaitRange := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
theorem causeForCag_or_mbsrLeaves : Apart causeForCag mbsrLeaves := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNoLonger]⟩
theorem causeForCag_or_mbsrReturns : Apart causeForCag mbsrReturns := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNow]⟩
theorem causeForCag_or_mbsrStaysAsUe : Apart causeForCag mbsrStaysAsUe := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNoLonger]⟩
def causeForCag_with_networkBothInSamePlmn : Agree causeForCag networkBothInSamePlmn := ⟨{ facts := [(supportsCag, true), (samePlmnOnBoth, true)], reason := cagRestrictions, accesses := [.gpp, .non], cause := some 76 }, by decide +kernel⟩
def causeForCag_with_networkIndicatesWantedAccess : Agree causeForCag networkIndicatesWantedAccess := ⟨{ facts := [(supportsCag, true), (wanted .gpp, true), (wanted .non, false)], reason := cagRestrictions, cause := some 76 }, by decide +kernel⟩
def causeForCag_with_networkWhereRegistered : Agree causeForCag networkWhereRegistered := ⟨{ facts := [(supportsCag, true), (registered .gpp, true)], reason := cagRestrictions, cause := some 76 }, by decide +kernel⟩
def causeForCag_with_onlyGiveExtendedCagList : Agree causeForCag onlyGiveExtendedCagList := ⟨{ facts := [(supportsCag, true), (supportsExtendedCagList, true)], reason := cagRestrictions, cause := some 76, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForCag_with_onlyGiveExtendedRejected : Agree causeForCag onlyGiveExtendedRejected := ⟨{ facts := [(supportsCag, true), (supportsExtendedRejectedNssai, true)], reason := cagRestrictions, cause := some 76, ies := [(0x68, [])] }, by decide +kernel⟩
def causeForCag_with_onlyGiveT3346 : Agree causeForCag onlyGiveT3346 := ⟨{ facts := [(supportsCag, true), (congestionControl, true)], reason := cagRestrictions, cause := some 76, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForCag_or_otherCauseWithoutCag : Apart causeForCag otherCauseWithoutCag := ⟨fun x h k => by grind⟩
def causeForCag_with_providesMapped : Agree causeForCag providesMapped := ⟨{ facts := [(supportsCag, true), (mappedRequired, true)], reason := cagRestrictions, cause := some 76, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeForCag_with_regionalTaisViaSatellite : Agree causeForCag regionalTaisViaSatellite := ⟨{ facts := [(supportsCag, true), (satelliteAccess, true)], reason := cagRestrictions, cause := some 76, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem causeForCag_or_rejectedForNssaa : Apart causeForCag rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def causeForCag_with_roamingTaisViaSatellite : Agree causeForCag roamingTaisViaSatellite := ⟨{ facts := [(supportsCag, true), (satelliteAccess, true)], reason := cagRestrictions, cause := some 76, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem causeForCag_or_updatesUtilization : Apart causeForCag updatesUtilization := ⟨fun x h k => by simp_all [cagRestrictions, utilizationUpdate]⟩
theorem causeForCag_or_updatesUtilizationBySatellite : Apart causeForCag updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [cagRestrictions, utilizationUpdate]⟩
def causeForCag_with_utilizationRestricts : Agree causeForCag utilizationRestricts := ⟨{ facts := [(supportsCag, true)], reason := cagRestrictions, cause := some 76, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_causeForDisasterForbidden : Apart causeForDisasterAllowable causeForDisasterForbidden := ⟨fun x h k => by grind⟩
theorem causeForDisasterAllowable_or_causeForIab : Apart causeForDisasterAllowable causeForIab := ⟨fun x h k => by simp_all [disasterOver, iabNotAuthorized]⟩
theorem causeForDisasterAllowable_or_causeForLocation : Apart causeForDisasterAllowable causeForLocation := ⟨fun x h k => by simp_all [locationNotAllowed, disasterOver]⟩
theorem causeForDisasterAllowable_or_causeForNssaa : Apart causeForDisasterAllowable causeForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
theorem causeForDisasterAllowable_or_causeForUas : Apart causeForDisasterAllowable causeForUas := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, disasterOver]⟩
def causeForDisasterAllowable_with_causeIfProvided : Agree causeForDisasterAllowable causeIfProvided := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (causeProvided, true)], reason := disasterOver, cause := some 13, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_extendedForNssaa : Apart causeForDisasterAllowable extendedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
theorem causeForDisasterAllowable_or_givesCagList : Apart causeForDisasterAllowable givesCagList := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
def causeForDisasterAllowable_with_indicatesReregistration : Agree causeForDisasterAllowable indicatesReregistration := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (reregistrationNeeded, true)], reason := disasterOver, reregister := true, cause := some 13 }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_listsForbiddenTais : Apart causeForDisasterAllowable listsForbiddenTais := ⟨fun x h k => by simp_all [disasterOver, satelliteTaisForbidden]⟩
def causeForDisasterAllowable_with_mayAssignWaitRange : Agree causeForDisasterAllowable mayAssignWaitRange := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (hasNewWaitRange, true)], reason := disasterOver, cause := some 13, ies := [(0x2c, [])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_mayGiveBackOff : Apart causeForDisasterAllowable mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, disasterOver]⟩
def causeForDisasterAllowable_with_mayGiveCagList : Agree causeForDisasterAllowable mayGiveCagList := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (hasNewCagList, true)], reason := disasterOver, cause := some 13, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForDisasterAllowable_with_mayGiveExtendedCagList : Agree causeForDisasterAllowable mayGiveExtendedCagList := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := disasterOver, cause := some 13, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForDisasterAllowable_with_mayGiveExtendedRejected : Agree causeForDisasterAllowable mayGiveExtendedRejected := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := disasterOver, cause := some 13, ies := [(0x68, [])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_mayGiveLowerBound : Apart causeForDisasterAllowable mayGiveLowerBound := ⟨fun x h k => by simp_all [locationNotAllowed, disasterOver, otherNetworkReason]⟩
def causeForDisasterAllowable_with_mayGiveRejected : Agree causeForDisasterAllowable mayGiveRejected := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (rejectsSlices, true)], reason := disasterOver, cause := some 13, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForDisasterAllowable_with_mayGiveT3346 : Agree causeForDisasterAllowable mayGiveT3346 := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (congestionControl, true)], reason := disasterOver, cause := some 13, ies := [(0x5f, [])] }, by decide +kernel⟩
def causeForDisasterAllowable_with_mayGiveWaitRange : Agree causeForDisasterAllowable mayGiveWaitRange := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false)], reason := disasterOver, cause := some 13, ies := [(0x2c, [1, 2])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_mbsrLeaves : Apart causeForDisasterAllowable mbsrLeaves := ⟨fun x h k => by simp_all [disasterOver, mbsrNoLonger]⟩
theorem causeForDisasterAllowable_or_mbsrReturns : Apart causeForDisasterAllowable mbsrReturns := ⟨fun x h k => by simp_all [disasterOver, mbsrNow]⟩
theorem causeForDisasterAllowable_or_mbsrStaysAsUe : Apart causeForDisasterAllowable mbsrStaysAsUe := ⟨fun x h k => by simp_all [disasterOver, mbsrNoLonger]⟩
def causeForDisasterAllowable_with_networkBothInSamePlmn : Agree causeForDisasterAllowable networkBothInSamePlmn := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (samePlmnOnBoth, true)], reason := disasterOver, accesses := [.gpp, .non], cause := some 13 }, by decide +kernel⟩
def causeForDisasterAllowable_with_networkIndicatesWantedAccess : Agree causeForDisasterAllowable networkIndicatesWantedAccess := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (wanted .gpp, true), (wanted .non, false)], reason := disasterOver, cause := some 13 }, by decide +kernel⟩
def causeForDisasterAllowable_with_networkWhereRegistered : Agree causeForDisasterAllowable networkWhereRegistered := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (registered .gpp, true)], reason := disasterOver, cause := some 13 }, by decide +kernel⟩
def causeForDisasterAllowable_with_onlyGiveExtendedCagList : Agree causeForDisasterAllowable onlyGiveExtendedCagList := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (supportsExtendedCagList, true)], reason := disasterOver, cause := some 13, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForDisasterAllowable_with_onlyGiveExtendedRejected : Agree causeForDisasterAllowable onlyGiveExtendedRejected := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (supportsExtendedRejectedNssai, true)], reason := disasterOver, cause := some 13, ies := [(0x68, [])] }, by decide +kernel⟩
def causeForDisasterAllowable_with_onlyGiveT3346 : Agree causeForDisasterAllowable onlyGiveT3346 := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (congestionControl, true)], reason := disasterOver, cause := some 13, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_otherCauseWithoutCag : Apart causeForDisasterAllowable otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
def causeForDisasterAllowable_with_providesMapped : Agree causeForDisasterAllowable providesMapped := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (mappedRequired, true)], reason := disasterOver, cause := some 13, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeForDisasterAllowable_with_regionalTaisViaSatellite : Agree causeForDisasterAllowable regionalTaisViaSatellite := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (satelliteAccess, true)], reason := disasterOver, cause := some 13, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_rejectedForNssaa : Apart causeForDisasterAllowable rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
def causeForDisasterAllowable_with_roamingTaisViaSatellite : Agree causeForDisasterAllowable roamingTaisViaSatellite := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false), (satelliteAccess, true)], reason := disasterOver, cause := some 13, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem causeForDisasterAllowable_or_updatesUtilization : Apart causeForDisasterAllowable updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, disasterOver]⟩
theorem causeForDisasterAllowable_or_updatesUtilizationBySatellite : Apart causeForDisasterAllowable updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, disasterOver]⟩
def causeForDisasterAllowable_with_utilizationRestricts : Agree causeForDisasterAllowable utilizationRestricts := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, false)], reason := disasterOver, cause := some 13, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_causeForIab : Apart causeForDisasterForbidden causeForIab := ⟨fun x h k => by simp_all [disasterOver, iabNotAuthorized]⟩
theorem causeForDisasterForbidden_or_causeForLocation : Apart causeForDisasterForbidden causeForLocation := ⟨fun x h k => by simp_all [locationNotAllowed, disasterOver]⟩
theorem causeForDisasterForbidden_or_causeForNssaa : Apart causeForDisasterForbidden causeForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
theorem causeForDisasterForbidden_or_causeForUas : Apart causeForDisasterForbidden causeForUas := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, disasterOver]⟩
def causeForDisasterForbidden_with_causeIfProvided : Agree causeForDisasterForbidden causeIfProvided := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (causeProvided, true)], reason := disasterOver, cause := some 11, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_extendedForNssaa : Apart causeForDisasterForbidden extendedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
theorem causeForDisasterForbidden_or_givesCagList : Apart causeForDisasterForbidden givesCagList := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
def causeForDisasterForbidden_with_indicatesReregistration : Agree causeForDisasterForbidden indicatesReregistration := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (reregistrationNeeded, true)], reason := disasterOver, reregister := true, cause := some 11 }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_listsForbiddenTais : Apart causeForDisasterForbidden listsForbiddenTais := ⟨fun x h k => by simp_all [disasterOver, satelliteTaisForbidden]⟩
def causeForDisasterForbidden_with_mayAssignWaitRange : Agree causeForDisasterForbidden mayAssignWaitRange := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (hasNewWaitRange, true)], reason := disasterOver, cause := some 11, ies := [(0x2c, [])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_mayGiveBackOff : Apart causeForDisasterForbidden mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, disasterOver]⟩
def causeForDisasterForbidden_with_mayGiveCagList : Agree causeForDisasterForbidden mayGiveCagList := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (hasNewCagList, true)], reason := disasterOver, cause := some 11, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForDisasterForbidden_with_mayGiveExtendedCagList : Agree causeForDisasterForbidden mayGiveExtendedCagList := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := disasterOver, cause := some 11, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForDisasterForbidden_with_mayGiveExtendedRejected : Agree causeForDisasterForbidden mayGiveExtendedRejected := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := disasterOver, cause := some 11, ies := [(0x68, [])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_mayGiveLowerBound : Apart causeForDisasterForbidden mayGiveLowerBound := ⟨fun x h k => by simp_all [locationNotAllowed, disasterOver, otherNetworkReason]⟩
def causeForDisasterForbidden_with_mayGiveRejected : Agree causeForDisasterForbidden mayGiveRejected := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (rejectsSlices, true)], reason := disasterOver, cause := some 11, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForDisasterForbidden_with_mayGiveT3346 : Agree causeForDisasterForbidden mayGiveT3346 := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (congestionControl, true)], reason := disasterOver, cause := some 11, ies := [(0x5f, [])] }, by decide +kernel⟩
def causeForDisasterForbidden_with_mayGiveWaitRange : Agree causeForDisasterForbidden mayGiveWaitRange := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true)], reason := disasterOver, cause := some 11, ies := [(0x2c, [1, 2])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_mbsrLeaves : Apart causeForDisasterForbidden mbsrLeaves := ⟨fun x h k => by simp_all [disasterOver, mbsrNoLonger]⟩
theorem causeForDisasterForbidden_or_mbsrReturns : Apart causeForDisasterForbidden mbsrReturns := ⟨fun x h k => by simp_all [disasterOver, mbsrNow]⟩
theorem causeForDisasterForbidden_or_mbsrStaysAsUe : Apart causeForDisasterForbidden mbsrStaysAsUe := ⟨fun x h k => by simp_all [disasterOver, mbsrNoLonger]⟩
def causeForDisasterForbidden_with_networkBothInSamePlmn : Agree causeForDisasterForbidden networkBothInSamePlmn := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (samePlmnOnBoth, true)], reason := disasterOver, accesses := [.gpp, .non], cause := some 11 }, by decide +kernel⟩
def causeForDisasterForbidden_with_networkIndicatesWantedAccess : Agree causeForDisasterForbidden networkIndicatesWantedAccess := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (wanted .gpp, true), (wanted .non, false)], reason := disasterOver, cause := some 11 }, by decide +kernel⟩
def causeForDisasterForbidden_with_networkWhereRegistered : Agree causeForDisasterForbidden networkWhereRegistered := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (registered .gpp, true)], reason := disasterOver, cause := some 11 }, by decide +kernel⟩
def causeForDisasterForbidden_with_onlyGiveExtendedCagList : Agree causeForDisasterForbidden onlyGiveExtendedCagList := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (supportsExtendedCagList, true)], reason := disasterOver, cause := some 11, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForDisasterForbidden_with_onlyGiveExtendedRejected : Agree causeForDisasterForbidden onlyGiveExtendedRejected := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (supportsExtendedRejectedNssai, true)], reason := disasterOver, cause := some 11, ies := [(0x68, [])] }, by decide +kernel⟩
def causeForDisasterForbidden_with_onlyGiveT3346 : Agree causeForDisasterForbidden onlyGiveT3346 := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (congestionControl, true)], reason := disasterOver, cause := some 11, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_otherCauseWithoutCag : Apart causeForDisasterForbidden otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
def causeForDisasterForbidden_with_providesMapped : Agree causeForDisasterForbidden providesMapped := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (mappedRequired, true)], reason := disasterOver, cause := some 11, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeForDisasterForbidden_with_regionalTaisViaSatellite : Agree causeForDisasterForbidden regionalTaisViaSatellite := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (satelliteAccess, true)], reason := disasterOver, cause := some 11, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_rejectedForNssaa : Apart causeForDisasterForbidden rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
def causeForDisasterForbidden_with_roamingTaisViaSatellite : Agree causeForDisasterForbidden roamingTaisViaSatellite := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true), (satelliteAccess, true)], reason := disasterOver, cause := some 11, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem causeForDisasterForbidden_or_updatesUtilization : Apart causeForDisasterForbidden updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, disasterOver]⟩
theorem causeForDisasterForbidden_or_updatesUtilizationBySatellite : Apart causeForDisasterForbidden updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, disasterOver]⟩
def causeForDisasterForbidden_with_utilizationRestricts : Agree causeForDisasterForbidden utilizationRestricts := ⟨{ facts := [(supportsMint, true), (forbiddenPlmn, true)], reason := disasterOver, cause := some 11, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem causeForIab_or_causeForLocation : Apart causeForIab causeForLocation := ⟨fun x h k => by simp_all [locationNotAllowed, iabNotAuthorized]⟩
theorem causeForIab_or_causeForNssaa : Apart causeForIab causeForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, iabNotAuthorized]⟩
theorem causeForIab_or_causeForUas : Apart causeForIab causeForUas := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, iabNotAuthorized]⟩
def causeForIab_with_causeIfProvided : Agree causeForIab causeIfProvided := ⟨{ facts := [(causeProvided, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForIab_or_extendedForNssaa : Apart causeForIab extendedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, iabNotAuthorized]⟩
theorem causeForIab_or_givesCagList : Apart causeForIab givesCagList := ⟨fun x h k => by simp_all [cagRestrictions, iabNotAuthorized]⟩
def causeForIab_with_indicatesReregistration : Agree causeForIab indicatesReregistration := ⟨{ facts := [(reregistrationNeeded, true)], reason := iabNotAuthorized, reregister := true, cause := some 36 }, by decide +kernel⟩
theorem causeForIab_or_listsForbiddenTais : Apart causeForIab listsForbiddenTais := ⟨fun x h k => by simp_all [satelliteTaisForbidden, iabNotAuthorized]⟩
def causeForIab_with_mayAssignWaitRange : Agree causeForIab mayAssignWaitRange := ⟨{ facts := [(hasNewWaitRange, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x2c, [])] }, by decide +kernel⟩
theorem causeForIab_or_mayGiveBackOff : Apart causeForIab mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, iabNotAuthorized]⟩
def causeForIab_with_mayGiveCagList : Agree causeForIab mayGiveCagList := ⟨{ facts := [(hasNewCagList, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForIab_with_mayGiveExtendedCagList : Agree causeForIab mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForIab_with_mayGiveExtendedRejected : Agree causeForIab mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x68, [])] }, by decide +kernel⟩
theorem causeForIab_or_mayGiveLowerBound : Apart causeForIab mayGiveLowerBound := ⟨fun x h k => by simp_all [locationNotAllowed, iabNotAuthorized, otherNetworkReason]⟩
def causeForIab_with_mayGiveRejected : Agree causeForIab mayGiveRejected := ⟨{ facts := [(rejectsSlices, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForIab_with_mayGiveT3346 : Agree causeForIab mayGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForIab_or_mayGiveWaitRange : Apart causeForIab mayGiveWaitRange := ⟨fun x h k => by simp_all [disasterOver, iabNotAuthorized]⟩
theorem causeForIab_or_mbsrLeaves : Apart causeForIab mbsrLeaves := ⟨fun x h k => by simp_all [iabNotAuthorized, mbsrNoLonger]⟩
theorem causeForIab_or_mbsrReturns : Apart causeForIab mbsrReturns := ⟨fun x h k => by simp_all [iabNotAuthorized, mbsrNow]⟩
theorem causeForIab_or_mbsrStaysAsUe : Apart causeForIab mbsrStaysAsUe := ⟨fun x h k => by simp_all [iabNotAuthorized, mbsrNoLonger]⟩
def causeForIab_with_networkBothInSamePlmn : Agree causeForIab networkBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], reason := iabNotAuthorized, accesses := [.gpp, .non], cause := some 36 }, by decide +kernel⟩
def causeForIab_with_networkIndicatesWantedAccess : Agree causeForIab networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := iabNotAuthorized, cause := some 36 }, by decide +kernel⟩
def causeForIab_with_networkWhereRegistered : Agree causeForIab networkWhereRegistered := ⟨{ facts := [(registered .gpp, true)], reason := iabNotAuthorized, cause := some 36 }, by decide +kernel⟩
def causeForIab_with_onlyGiveExtendedCagList : Agree causeForIab onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForIab_with_onlyGiveExtendedRejected : Agree causeForIab onlyGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x68, [])] }, by decide +kernel⟩
def causeForIab_with_onlyGiveT3346 : Agree causeForIab onlyGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForIab_or_otherCauseWithoutCag : Apart causeForIab otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, iabNotAuthorized]⟩
def causeForIab_with_providesMapped : Agree causeForIab providesMapped := ⟨{ facts := [(mappedRequired, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeForIab_with_regionalTaisViaSatellite : Agree causeForIab regionalTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem causeForIab_or_rejectedForNssaa : Apart causeForIab rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, iabNotAuthorized]⟩
def causeForIab_with_roamingTaisViaSatellite : Agree causeForIab roamingTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := iabNotAuthorized, cause := some 36, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem causeForIab_or_updatesUtilization : Apart causeForIab updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, iabNotAuthorized]⟩
theorem causeForIab_or_updatesUtilizationBySatellite : Apart causeForIab updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, iabNotAuthorized]⟩
def causeForIab_with_utilizationRestricts : Agree causeForIab utilizationRestricts := ⟨{ facts := [], reason := iabNotAuthorized, cause := some 36, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem causeForLocation_or_causeForNssaa : Apart causeForLocation causeForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, locationNotAllowed]⟩
theorem causeForLocation_or_causeForUas : Apart causeForLocation causeForUas := ⟨fun x h k => by simp_all [locationNotAllowed, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForLocation_with_causeIfProvided : Agree causeForLocation causeIfProvided := ⟨{ facts := [(satelliteAccess, true), (causeProvided, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForLocation_or_extendedForNssaa : Apart causeForLocation extendedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, locationNotAllowed]⟩
theorem causeForLocation_or_givesCagList : Apart causeForLocation givesCagList := ⟨fun x h k => by simp_all [cagRestrictions, locationNotAllowed]⟩
def causeForLocation_with_indicatesReregistration : Agree causeForLocation indicatesReregistration := ⟨{ facts := [(satelliteAccess, true), (reregistrationNeeded, true)], reason := locationNotAllowed, reregister := true, cause := some 78 }, by decide +kernel⟩
theorem causeForLocation_or_listsForbiddenTais : Apart causeForLocation listsForbiddenTais := ⟨fun x h k => by simp_all [locationNotAllowed, satelliteTaisForbidden]⟩
def causeForLocation_with_mayAssignWaitRange : Agree causeForLocation mayAssignWaitRange := ⟨{ facts := [(satelliteAccess, true), (hasNewWaitRange, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x2c, [])] }, by decide +kernel⟩
theorem causeForLocation_or_mayGiveBackOff : Apart causeForLocation mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, locationNotAllowed]⟩
def causeForLocation_with_mayGiveCagList : Agree causeForLocation mayGiveCagList := ⟨{ facts := [(satelliteAccess, true), (hasNewCagList, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForLocation_with_mayGiveExtendedCagList : Agree causeForLocation mayGiveExtendedCagList := ⟨{ facts := [(satelliteAccess, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForLocation_with_mayGiveExtendedRejected : Agree causeForLocation mayGiveExtendedRejected := ⟨{ facts := [(satelliteAccess, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x68, [])] }, by decide +kernel⟩
def causeForLocation_with_mayGiveLowerBound : Agree causeForLocation mayGiveLowerBound := ⟨{ facts := [(satelliteAccess, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x3a, [33])] }, by decide +kernel⟩
def causeForLocation_with_mayGiveRejected : Agree causeForLocation mayGiveRejected := ⟨{ facts := [(satelliteAccess, true), (rejectsSlices, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForLocation_with_mayGiveT3346 : Agree causeForLocation mayGiveT3346 := ⟨{ facts := [(satelliteAccess, true), (congestionControl, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForLocation_or_mayGiveWaitRange : Apart causeForLocation mayGiveWaitRange := ⟨fun x h k => by simp_all [locationNotAllowed, disasterOver]⟩
theorem causeForLocation_or_mbsrLeaves : Apart causeForLocation mbsrLeaves := ⟨fun x h k => by simp_all [locationNotAllowed, mbsrNoLonger]⟩
theorem causeForLocation_or_mbsrReturns : Apart causeForLocation mbsrReturns := ⟨fun x h k => by simp_all [locationNotAllowed, mbsrNow]⟩
theorem causeForLocation_or_mbsrStaysAsUe : Apart causeForLocation mbsrStaysAsUe := ⟨fun x h k => by simp_all [locationNotAllowed, mbsrNoLonger]⟩
def causeForLocation_with_networkBothInSamePlmn : Agree causeForLocation networkBothInSamePlmn := ⟨{ facts := [(satelliteAccess, true), (samePlmnOnBoth, true)], reason := locationNotAllowed, accesses := [.gpp, .non], cause := some 78 }, by decide +kernel⟩
def causeForLocation_with_networkIndicatesWantedAccess : Agree causeForLocation networkIndicatesWantedAccess := ⟨{ facts := [(satelliteAccess, true), (wanted .gpp, true), (wanted .non, false)], reason := locationNotAllowed, cause := some 78 }, by decide +kernel⟩
def causeForLocation_with_networkWhereRegistered : Agree causeForLocation networkWhereRegistered := ⟨{ facts := [(satelliteAccess, true), (registered .gpp, true)], reason := locationNotAllowed, cause := some 78 }, by decide +kernel⟩
def causeForLocation_with_onlyGiveExtendedCagList : Agree causeForLocation onlyGiveExtendedCagList := ⟨{ facts := [(satelliteAccess, true), (supportsExtendedCagList, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForLocation_with_onlyGiveExtendedRejected : Agree causeForLocation onlyGiveExtendedRejected := ⟨{ facts := [(satelliteAccess, true), (supportsExtendedRejectedNssai, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x68, [])] }, by decide +kernel⟩
def causeForLocation_with_onlyGiveT3346 : Agree causeForLocation onlyGiveT3346 := ⟨{ facts := [(satelliteAccess, true), (congestionControl, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForLocation_or_otherCauseWithoutCag : Apart causeForLocation otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, locationNotAllowed]⟩
def causeForLocation_with_providesMapped : Agree causeForLocation providesMapped := ⟨{ facts := [(satelliteAccess, true), (mappedRequired, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
theorem causeForLocation_or_rejectedForNssaa : Apart causeForLocation rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, locationNotAllowed]⟩
theorem causeForLocation_or_updatesUtilization : Apart causeForLocation updatesUtilization := ⟨fun x h k => by simp_all [locationNotAllowed, utilizationUpdate]⟩
theorem causeForLocation_or_updatesUtilizationBySatellite : Apart causeForLocation updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [locationNotAllowed, utilizationUpdate]⟩
def causeForLocation_with_utilizationRestricts : Agree causeForLocation utilizationRestricts := ⟨{ facts := [(satelliteAccess, true)], reason := locationNotAllowed, cause := some 78, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem causeForNssaa_or_causeForUas : Apart causeForNssaa causeForUas := ⟨fun x h k => by simp_all [nssaaFailure, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForNssaa_with_causeIfProvided : Agree causeForNssaa causeIfProvided := ⟨{ facts := [(causeProvided, true)], reason := nssaaFailure, cause := some 62, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForNssaa_or_givesCagList : Apart causeForNssaa givesCagList := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def causeForNssaa_with_indicatesReregistration : Agree causeForNssaa indicatesReregistration := ⟨{ facts := [(reregistrationNeeded, true)], reason := nssaaFailure, reregister := true, cause := some 62 }, by decide +kernel⟩
theorem causeForNssaa_or_listsForbiddenTais : Apart causeForNssaa listsForbiddenTais := ⟨fun x h k => by simp_all [nssaaFailure, satelliteTaisForbidden]⟩
def causeForNssaa_with_mayAssignWaitRange : Agree causeForNssaa mayAssignWaitRange := ⟨{ facts := [(hasNewWaitRange, true)], reason := nssaaFailure, cause := some 62, ies := [(0x2c, [])] }, by decide +kernel⟩
theorem causeForNssaa_or_mayGiveBackOff : Apart causeForNssaa mayGiveBackOff := ⟨fun x h k => by simp_all [nssaaFailure, sliceAdmission]⟩
def causeForNssaa_with_mayGiveCagList : Agree causeForNssaa mayGiveCagList := ⟨{ facts := [(hasNewCagList, true)], reason := nssaaFailure, cause := some 62, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForNssaa_with_mayGiveExtendedCagList : Agree causeForNssaa mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], reason := nssaaFailure, cause := some 62, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForNssaa_with_mayGiveExtendedRejected : Agree causeForNssaa mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, [])] }, by decide +kernel⟩
theorem causeForNssaa_or_mayGiveLowerBound : Apart causeForNssaa mayGiveLowerBound := ⟨fun x h k => by simp_all [nssaaFailure, locationNotAllowed, otherNetworkReason]⟩
def causeForNssaa_with_mayGiveRejected : Agree causeForNssaa mayGiveRejected := ⟨{ facts := [(rejectsSlices, true)], reason := nssaaFailure, cause := some 62, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForNssaa_with_mayGiveT3346 : Agree causeForNssaa mayGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := nssaaFailure, cause := some 62, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForNssaa_or_mayGiveWaitRange : Apart causeForNssaa mayGiveWaitRange := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
theorem causeForNssaa_or_mbsrLeaves : Apart causeForNssaa mbsrLeaves := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNoLonger]⟩
theorem causeForNssaa_or_mbsrReturns : Apart causeForNssaa mbsrReturns := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNow]⟩
theorem causeForNssaa_or_mbsrStaysAsUe : Apart causeForNssaa mbsrStaysAsUe := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNoLonger]⟩
def causeForNssaa_with_networkBothInSamePlmn : Agree causeForNssaa networkBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], reason := nssaaFailure, accesses := [.gpp, .non], cause := some 62 }, by decide +kernel⟩
def causeForNssaa_with_networkIndicatesWantedAccess : Agree causeForNssaa networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := nssaaFailure, cause := some 62 }, by decide +kernel⟩
def causeForNssaa_with_networkWhereRegistered : Agree causeForNssaa networkWhereRegistered := ⟨{ facts := [(registered .gpp, true)], reason := nssaaFailure, cause := some 62 }, by decide +kernel⟩
def causeForNssaa_with_onlyGiveExtendedCagList : Agree causeForNssaa onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true)], reason := nssaaFailure, cause := some 62, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForNssaa_with_onlyGiveT3346 : Agree causeForNssaa onlyGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := nssaaFailure, cause := some 62, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForNssaa_or_otherCauseWithoutCag : Apart causeForNssaa otherCauseWithoutCag := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def causeForNssaa_with_providesMapped : Agree causeForNssaa providesMapped := ⟨{ facts := [(mappedRequired, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeForNssaa_with_regionalTaisViaSatellite : Agree causeForNssaa regionalTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := nssaaFailure, cause := some 62, ies := [(0x1e, [])] }, by decide +kernel⟩
def causeForNssaa_with_roamingTaisViaSatellite : Agree causeForNssaa roamingTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := nssaaFailure, cause := some 62, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem causeForNssaa_or_updatesUtilization : Apart causeForNssaa updatesUtilization := ⟨fun x h k => by simp_all [nssaaFailure, utilizationUpdate]⟩
theorem causeForNssaa_or_updatesUtilizationBySatellite : Apart causeForNssaa updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [nssaaFailure, utilizationUpdate]⟩
def causeForNssaa_with_utilizationRestricts : Agree causeForNssaa utilizationRestricts := ⟨{ facts := [], reason := nssaaFailure, cause := some 62, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def causeForUas_with_causeIfProvided : Agree causeForUas causeIfProvided := ⟨{ facts := [(causeProvided, true)], reason := uuaaFailure, cause := some 79, ies := [(0x58, [7])] }, by decide +kernel⟩
theorem causeForUas_or_extendedForNssaa : Apart causeForUas extendedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
theorem causeForUas_or_givesCagList : Apart causeForUas givesCagList := ⟨fun x h k => by simp_all [cagRestrictions, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForUas_with_indicatesReregistration : Agree causeForUas indicatesReregistration := ⟨{ facts := [(reregistrationNeeded, true)], reason := uuaaFailure, reregister := true, cause := some 79 }, by decide +kernel⟩
theorem causeForUas_or_listsForbiddenTais : Apart causeForUas listsForbiddenTais := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, satelliteTaisForbidden]⟩
def causeForUas_with_mayAssignWaitRange : Agree causeForUas mayAssignWaitRange := ⟨{ facts := [(hasNewWaitRange, true)], reason := uuaaFailure, cause := some 79, ies := [(0x2c, [])] }, by decide +kernel⟩
theorem causeForUas_or_mayGiveBackOff : Apart causeForUas mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForUas_with_mayGiveCagList : Agree causeForUas mayGiveCagList := ⟨{ facts := [(hasNewCagList, true)], reason := uuaaFailure, cause := some 79, ies := [(0x75, [])] }, by decide +kernel⟩
def causeForUas_with_mayGiveExtendedCagList : Agree causeForUas mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], reason := uuaaFailure, cause := some 79, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForUas_with_mayGiveExtendedRejected : Agree causeForUas mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := uuaaFailure, cause := some 79, ies := [(0x68, [])] }, by decide +kernel⟩
theorem causeForUas_or_mayGiveLowerBound : Apart causeForUas mayGiveLowerBound := ⟨fun x h k => by grind [locationNotAllowed, uuaaFailure, uuaaRevocation, aerialSubscription, otherNetworkReason]⟩
def causeForUas_with_mayGiveRejected : Agree causeForUas mayGiveRejected := ⟨{ facts := [(rejectsSlices, true)], reason := uuaaFailure, cause := some 79, ies := [(0x6d, [])] }, by decide +kernel⟩
def causeForUas_with_mayGiveT3346 : Agree causeForUas mayGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := uuaaFailure, cause := some 79, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForUas_or_mayGiveWaitRange : Apart causeForUas mayGiveWaitRange := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, disasterOver]⟩
theorem causeForUas_or_mbsrLeaves : Apart causeForUas mbsrLeaves := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, mbsrNoLonger]⟩
theorem causeForUas_or_mbsrReturns : Apart causeForUas mbsrReturns := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, mbsrNow]⟩
theorem causeForUas_or_mbsrStaysAsUe : Apart causeForUas mbsrStaysAsUe := ⟨fun x h k => by simp_all [uuaaFailure, uuaaRevocation, aerialSubscription, mbsrNoLonger]⟩
def causeForUas_with_networkBothInSamePlmn : Agree causeForUas networkBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], reason := uuaaFailure, accesses := [.gpp, .non], cause := some 79 }, by decide +kernel⟩
def causeForUas_with_networkIndicatesWantedAccess : Agree causeForUas networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := uuaaFailure, cause := some 79 }, by decide +kernel⟩
def causeForUas_with_networkWhereRegistered : Agree causeForUas networkWhereRegistered := ⟨{ facts := [(registered .gpp, true)], reason := uuaaFailure, cause := some 79 }, by decide +kernel⟩
def causeForUas_with_onlyGiveExtendedCagList : Agree causeForUas onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true)], reason := uuaaFailure, cause := some 79, ies := [(0x71, [])] }, by decide +kernel⟩
def causeForUas_with_onlyGiveExtendedRejected : Agree causeForUas onlyGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], reason := uuaaFailure, cause := some 79, ies := [(0x68, [])] }, by decide +kernel⟩
def causeForUas_with_onlyGiveT3346 : Agree causeForUas onlyGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := uuaaFailure, cause := some 79, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem causeForUas_or_otherCauseWithoutCag : Apart causeForUas otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForUas_with_providesMapped : Agree causeForUas providesMapped := ⟨{ facts := [(mappedRequired, true)], reason := uuaaFailure, cause := some 79, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeForUas_with_regionalTaisViaSatellite : Agree causeForUas regionalTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := uuaaFailure, cause := some 79, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem causeForUas_or_rejectedForNssaa : Apart causeForUas rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForUas_with_roamingTaisViaSatellite : Agree causeForUas roamingTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := uuaaFailure, cause := some 79, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem causeForUas_or_updatesUtilization : Apart causeForUas updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
theorem causeForUas_or_updatesUtilizationBySatellite : Apart causeForUas updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, uuaaFailure, uuaaRevocation, aerialSubscription]⟩
def causeForUas_with_utilizationRestricts : Agree causeForUas utilizationRestricts := ⟨{ facts := [], reason := uuaaFailure, cause := some 79, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def causeIfProvided_with_extendedForNssaa : Agree causeIfProvided extendedForNssaa := ⟨{ facts := [(causeProvided, true), (supportsExtendedRejectedNssai, true)], reason := nssaaFailure, cause := some 62, ies := [(0x58, [7]), (0x68, [])] }, by decide +kernel⟩
def causeIfProvided_with_givesCagList : Agree causeIfProvided givesCagList := ⟨{ facts := [(causeProvided, true), (supportsCag, true)], reason := cagRestrictions, cause := some 76, ies := [(0x58, [7]), (0x75, [])] }, by decide +kernel⟩
def causeIfProvided_with_indicatesReregistration : Agree causeIfProvided indicatesReregistration := ⟨{ facts := [(causeProvided, true), (reregistrationNeeded, true)], reregister := true, ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_listsForbiddenTais : Agree causeIfProvided listsForbiddenTais := ⟨{ facts := [(causeProvided, true)], reason := satelliteTaisForbidden, ies := [(0x58, [7]), (0x1d, [])] }, by decide +kernel⟩
def causeIfProvided_with_mayAssignWaitRange : Agree causeIfProvided mayAssignWaitRange := ⟨{ facts := [(causeProvided, true), (hasNewWaitRange, true)], ies := [(0x58, [7]), (0x2c, [])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveBackOff : Agree causeIfProvided mayGiveBackOff := ⟨{ facts := [(causeProvided, true), (supportsExtendedRejectedNssai, true)], reason := sliceAdmission, cause := some 62, ies := [(0x58, [7])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveCagList : Agree causeIfProvided mayGiveCagList := ⟨{ facts := [(causeProvided, true), (hasNewCagList, true)], ies := [(0x58, [7]), (0x75, [])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveCause : Agree causeIfProvided mayGiveCause := ⟨{ facts := [(causeProvided, true)], cause := some 7, ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveExtendedCagList : Agree causeIfProvided mayGiveExtendedCagList := ⟨{ facts := [(causeProvided, true), (supportsExtendedCagList, true), (hasNewCagList, true)], ies := [(0x58, [7]), (0x71, [])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveExtendedRejected : Agree causeIfProvided mayGiveExtendedRejected := ⟨{ facts := [(causeProvided, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], ies := [(0x58, [7]), (0x68, [])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveLowerBound : Agree causeIfProvided mayGiveLowerBound := ⟨{ facts := [(causeProvided, true)], cause := some 78, ies := [(0x58, [7]), (0x3a, [33])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveRejected : Agree causeIfProvided mayGiveRejected := ⟨{ facts := [(causeProvided, true), (rejectsSlices, true)], ies := [(0x58, [7]), (0x6d, [])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveT3346 : Agree causeIfProvided mayGiveT3346 := ⟨{ facts := [(causeProvided, true), (congestionControl, true)], ies := [(0x58, [7]), (0x5f, [])] }, by decide +kernel⟩
def causeIfProvided_with_mayGiveWaitRange : Agree causeIfProvided mayGiveWaitRange := ⟨{ facts := [(causeProvided, true), (supportsMint, true)], reason := disasterOver, ies := [(0x58, [7]), (0x2c, [1, 2])] }, by decide +kernel⟩
def causeIfProvided_with_mbsrLeaves : Agree causeIfProvided mbsrLeaves := ⟨{ facts := [(causeProvided, true), (allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_mbsrReturns : Agree causeIfProvided mbsrReturns := ⟨{ facts := [(causeProvided, true)], reason := mbsrNow, reregister := true, ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_mbsrStaysAsUe : Agree causeIfProvided mbsrStaysAsUe := ⟨{ facts := [(causeProvided, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_networkBothInSamePlmn : Agree causeIfProvided networkBothInSamePlmn := ⟨{ facts := [(causeProvided, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_networkIndicatesWantedAccess : Agree causeIfProvided networkIndicatesWantedAccess := ⟨{ facts := [(causeProvided, true), (wanted .gpp, true), (wanted .non, false)], ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_networkWhereRegistered : Agree causeIfProvided networkWhereRegistered := ⟨{ facts := [(causeProvided, true), (registered .gpp, true)], ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_onlyGiveExtendedCagList : Agree causeIfProvided onlyGiveExtendedCagList := ⟨{ facts := [(causeProvided, true), (supportsExtendedCagList, true)], ies := [(0x58, [7]), (0x71, [])] }, by decide +kernel⟩
def causeIfProvided_with_onlyGiveExtendedRejected : Agree causeIfProvided onlyGiveExtendedRejected := ⟨{ facts := [(causeProvided, true), (supportsExtendedRejectedNssai, true)], ies := [(0x58, [7]), (0x68, [])] }, by decide +kernel⟩
def causeIfProvided_with_onlyGiveT3346 : Agree causeIfProvided onlyGiveT3346 := ⟨{ facts := [(causeProvided, true), (congestionControl, true)], ies := [(0x58, [7]), (0x5f, [])] }, by decide +kernel⟩
def causeIfProvided_with_otherCauseWithoutCag : Agree causeIfProvided otherCauseWithoutCag := ⟨{ facts := [(causeProvided, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x58, [7])] }, by decide +kernel⟩
def causeIfProvided_with_providesMapped : Agree causeIfProvided providesMapped := ⟨{ facts := [(causeProvided, true), (mappedRequired, true)], ies := [(0x58, [7]), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def causeIfProvided_with_regionalTaisViaSatellite : Agree causeIfProvided regionalTaisViaSatellite := ⟨{ facts := [(causeProvided, true), (satelliteAccess, true)], ies := [(0x58, [7]), (0x1e, [])] }, by decide +kernel⟩
def causeIfProvided_with_rejectedForNssaa : Agree causeIfProvided rejectedForNssaa := ⟨{ facts := [(causeProvided, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x58, [7]), (0x6d, [])] }, by decide +kernel⟩
def causeIfProvided_with_roamingTaisViaSatellite : Agree causeIfProvided roamingTaisViaSatellite := ⟨{ facts := [(causeProvided, true), (satelliteAccess, true)], ies := [(0x58, [7]), (0x1d, [])] }, by decide +kernel⟩
def causeIfProvided_with_updatesUtilization : Agree causeIfProvided updatesUtilization := ⟨{ facts := [(causeProvided, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x58, [7]), (0x63, [0, 8])] }, by decide +kernel⟩
def causeIfProvided_with_updatesUtilizationBySatellite : Agree causeIfProvided updatesUtilizationBySatellite := ⟨{ facts := [(causeProvided, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x58, [7]), (0x63, [0, 32])] }, by decide +kernel⟩
def causeIfProvided_with_utilizationRestricts : Agree causeIfProvided utilizationRestricts := ⟨{ facts := [(causeProvided, true)], ies := [(0x58, [7]), (0x63, [0, 8])] }, by decide +kernel⟩
theorem commonProcedureGoesOn_or_doesNotIgnoreCommon : Apart commonProcedureGoesOn doesNotIgnoreCommon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem commonProcedureGoesOn_or_ignoresCommonWhileSwitchingOff : Apart commonProcedureGoesOn ignoresCommonWhileSwitchingOff := ⟨fun x h k => by grind⟩
theorem commonProcedureGoesOn_or_ignoresConfigurationUpdate : Apart commonProcedureGoesOn ignoresConfigurationUpdate := ⟨fun x h k => by grind⟩
theorem commonProcedureGoesOn_or_ignoresServiceLevelAa : Apart commonProcedureGoesOn ignoresServiceLevelAa := ⟨fun x h k => by grind⟩
theorem congestionEps_or_congestionStatus : Apart congestionEps congestionStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem congestionEps_or_congestionStops : Apart congestionEps congestionStops := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem congestionStatus_or_congestionStops : Apart congestionStatus congestionStops := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem connectionLossAborts_or_connectionLossEntersDeregistered : Apart connectionLossAborts connectionLossEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem connectionLossAborts_or_connectionLossEntersNull : Apart connectionLossAborts connectionLossEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem connectionLossAborts_or_connectionLossStopsT3521 : Apart connectionLossAborts connectionLossStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem connectionLossEntersDeregistered_or_connectionLossEntersNull : Apart connectionLossEntersDeregistered connectionLossEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem connectionLossEntersDeregistered_or_connectionLossStopsT3521 : Apart connectionLossEntersDeregistered connectionLossStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem connectionLossEntersNull_or_connectionLossStopsT3521 : Apart connectionLossEntersNull connectionLossStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
def containerOnlyThen_with_disasterRoamingLeftOver3gpp : Agree containerOnlyThen disasterRoamingLeftOver3gpp := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (registeredForDisasterRoaming, true)], reason := registeredElsewhere, container := true }, by decide +kernel⟩
def containerOnlyThen_with_identifiesByGuti : Agree containerOnlyThen identifiesByGuti := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (hasValidGuti, true)], identity := gutiExample, container := true, guti := some gutiExample }, by decide +kernel⟩
def containerOnlyThen_with_identifiesByPei : Agree containerOnlyThen identifiesByPei := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (hasValidGuti, false), (hasValidSuci, false)], identity := imeiExample, container := true }, by decide +kernel⟩
def containerOnlyThen_with_identifiesByStoredSuci : Agree containerOnlyThen identifiesByStoredSuci := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (hasValidGuti, false), (runs t3519, true)], identity := suciExample, container := true, suci := some suciExample }, by decide +kernel⟩
def containerOnlyThen_with_identifiesBySuci : Agree containerOnlyThen identifiesBySuci := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (hasValidGuti, false), (hasValidSuci, true)], identity := suciExample, container := true }, by decide +kernel⟩
def containerOnlyThen_with_indicatesSwitchOff : Agree containerOnlyThen indicatesSwitchOff := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true)], reason := usimRemoval, switchOff := true, container := true }, by decide +kernel⟩
def containerOnlyThen_with_indicatesWantedAccess : Agree containerOnlyThen indicatesWantedAccess := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (wanted .gpp, true), (wanted .non, false)], container := true }, by decide +kernel⟩
def containerOnlyThen_with_leavesBothInSamePlmn : Agree containerOnlyThen leavesBothInSamePlmn := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], container := true }, by decide +kernel⟩
def containerOnlyThen_with_leavesWhereRegistered : Agree containerOnlyThen leavesWhereRegistered := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (registered .gpp, true)], container := true }, by decide +kernel⟩
def containerOnlyThen_with_mayTellUnavailability : Agree containerOnlyThen mayTellUnavailability := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [0])], container := true }, by decide +kernel⟩
def containerOnlyThen_with_noSwitchOffOtherwise : Agree containerOnlyThen noSwitchOffOtherwise := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true)], reason := otherReason, container := true }, by decide +kernel⟩
def containerOnlyThen_with_tellsUnavailability : Agree containerOnlyThen tellsUnavailability := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [8, 0, 1, 0])], container := true }, by decide +kernel⟩
def containerOnlyThen_with_unavailabilityOnlyThen : Agree containerOnlyThen unavailabilityOnlyThen := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true)], reason := unavailability, ies := [(0x3c, [0])], container := true }, by decide +kernel⟩
def containerOnlyThen_with_unavailabilityOver3gpp : Agree containerOnlyThen unavailabilityOver3gpp := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (canStoreContexts, false)], reason := unavailability, container := true }, by decide +kernel⟩
theorem deregisteredOver3gpp_or_deregisteredOverNon3gpp : Apart deregisteredOver3gpp deregisteredOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem deregisteredOver3gpp_or_disablesN1AfterDeregistration : Apart deregisteredOver3gpp disablesN1AfterDeregistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem deregisteredOver3gpp_or_keepsN1AfterDeregistration : Apart deregisteredOver3gpp keepsN1AfterDeregistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem deregisteredOver3gpp_or_noDetachAcceptOtherwise : Apart deregisteredOver3gpp noDetachAcceptOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem deregisteredOver3gpp_or_nullOver3gpp : Apart deregisteredOver3gpp nullOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem deregisteredOver3gpp_or_nullOverNon3gpp : Apart deregisteredOver3gpp nullOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem deregisteredOver3gpp_or_proceedsAsDetachAccept : Apart deregisteredOver3gpp proceedsAsDetachAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem deregisteredOverNon3gpp_or_disablesN1AfterDeregistration : Apart deregisteredOverNon3gpp disablesN1AfterDeregistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem deregisteredOverNon3gpp_or_keepsN1AfterDeregistration : Apart deregisteredOverNon3gpp keepsN1AfterDeregistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem deregisteredOverNon3gpp_or_noDetachAcceptOtherwise : Apart deregisteredOverNon3gpp noDetachAcceptOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem deregisteredOverNon3gpp_or_nullOver3gpp : Apart deregisteredOverNon3gpp nullOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem deregisteredOverNon3gpp_or_nullOverNon3gpp : Apart deregisteredOverNon3gpp nullOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem deregisteredOverNon3gpp_or_proceedsAsDetachAccept : Apart deregisteredOverNon3gpp proceedsAsDetachAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem deregistersAtECallInactivity_or_deregistersAtSwitchOff : Apart deregistersAtECallInactivity deregistersAtSwitchOff := ⟨fun x h k => by simp_all [switchOff, eCallInactivity]⟩
theorem deregistersAtECallInactivity_or_deregistersAtUsimRemoval : Apart deregistersAtECallInactivity deregistersAtUsimRemoval := ⟨fun x h k => by simp_all [usimRemoval, eCallInactivity]⟩
theorem deregistersAtECallInactivity_or_deregistersWhenWanted : Apart deregistersAtECallInactivity deregistersWhenWanted := ⟨fun x h k => by simp_all [eCallInactivity, disabling5gs, unavailability, otherReason]⟩
theorem deregistersAtECallInactivity_or_leavesDisasterRoaming : Apart deregistersAtECallInactivity leavesDisasterRoaming := ⟨fun x h k => by simp_all [eCallInactivity, registeredElsewhere]⟩
theorem deregistersAtECallInactivity_or_leavesForSteering : Apart deregistersAtECallInactivity leavesForSteering := ⟨fun x h k => by simp_all [eCallInactivity, steering]⟩
theorem deregistersAtECallInactivity_or_leavesOnboarding : Apart deregistersAtECallInactivity leavesOnboarding := ⟨fun x h k => by simp_all [eCallInactivity, subscriberDataConfigured]⟩
theorem deregistersAtECallInactivity_or_leavesWhenDisasterRoamingDisabled : Apart deregistersAtECallInactivity leavesWhenDisasterRoamingDisabled := ⟨fun x h k => by simp_all [eCallInactivity, disasterRoamingDisabled]⟩
def deregistersAtECallInactivity_with_mayDeregisterDuringT3346 : Agree deregistersAtECallInactivity mayDeregisterDuringT3346 := ⟨{ facts := [(registered .gpp, true), (runs t3346, true)], reason := eCallInactivity, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem deregistersAtECallInactivity_or_mayRegainNormalServices : Apart deregistersAtECallInactivity mayRegainNormalServices := ⟨fun x h k => by simp_all [eCallInactivity, emergencyOver]⟩
theorem deregistersAtSwitchOff_or_deregistersAtUsimRemoval : Apart deregistersAtSwitchOff deregistersAtUsimRemoval := ⟨fun x h k => by simp_all [switchOff, usimRemoval]⟩
theorem deregistersAtSwitchOff_or_deregistersWhenWanted : Apart deregistersAtSwitchOff deregistersWhenWanted := ⟨fun x h k => by simp_all [switchOff, disabling5gs, unavailability, otherReason]⟩
theorem deregistersAtSwitchOff_or_leavesDisasterRoaming : Apart deregistersAtSwitchOff leavesDisasterRoaming := ⟨fun x h k => by simp_all [switchOff, registeredElsewhere]⟩
theorem deregistersAtSwitchOff_or_leavesForSteering : Apart deregistersAtSwitchOff leavesForSteering := ⟨fun x h k => by simp_all [switchOff, steering]⟩
theorem deregistersAtSwitchOff_or_leavesOnboarding : Apart deregistersAtSwitchOff leavesOnboarding := ⟨fun x h k => by simp_all [switchOff, subscriberDataConfigured]⟩
theorem deregistersAtSwitchOff_or_leavesWhenDisasterRoamingDisabled : Apart deregistersAtSwitchOff leavesWhenDisasterRoamingDisabled := ⟨fun x h k => by simp_all [switchOff, disasterRoamingDisabled]⟩
def deregistersAtSwitchOff_with_mayDeregisterDuringT3346 : Agree deregistersAtSwitchOff mayDeregisterDuringT3346 := ⟨{ facts := [(registered .gpp, true), (runs t3346, true)], reason := switchOff, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem deregistersAtSwitchOff_or_mayRegainNormalServices : Apart deregistersAtSwitchOff mayRegainNormalServices := ⟨fun x h k => by simp_all [switchOff, emergencyOver]⟩
theorem deregistersAtUsimRemoval_or_deregistersWhenWanted : Apart deregistersAtUsimRemoval deregistersWhenWanted := ⟨fun x h k => by simp_all [usimRemoval, disabling5gs, unavailability, otherReason]⟩
theorem deregistersAtUsimRemoval_or_leavesDisasterRoaming : Apart deregistersAtUsimRemoval leavesDisasterRoaming := ⟨fun x h k => by simp_all [usimRemoval, registeredElsewhere]⟩
theorem deregistersAtUsimRemoval_or_leavesForSteering : Apart deregistersAtUsimRemoval leavesForSteering := ⟨fun x h k => by simp_all [usimRemoval, steering]⟩
theorem deregistersAtUsimRemoval_or_leavesOnboarding : Apart deregistersAtUsimRemoval leavesOnboarding := ⟨fun x h k => by simp_all [usimRemoval, subscriberDataConfigured]⟩
theorem deregistersAtUsimRemoval_or_leavesWhenDisasterRoamingDisabled : Apart deregistersAtUsimRemoval leavesWhenDisasterRoamingDisabled := ⟨fun x h k => by simp_all [usimRemoval, disasterRoamingDisabled]⟩
def deregistersAtUsimRemoval_with_mayDeregisterDuringT3346 : Agree deregistersAtUsimRemoval mayDeregisterDuringT3346 := ⟨{ facts := [(registered .gpp, true), (runs t3346, true)], reason := usimRemoval, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem deregistersAtUsimRemoval_or_mayRegainNormalServices : Apart deregistersAtUsimRemoval mayRegainNormalServices := ⟨fun x h k => by simp_all [usimRemoval, emergencyOver]⟩
theorem deregistersWhenWanted_or_leavesDisasterRoaming : Apart deregistersWhenWanted leavesDisasterRoaming := ⟨fun x h k => by simp_all [disabling5gs, unavailability, registeredElsewhere, otherReason]⟩
theorem deregistersWhenWanted_or_leavesForSteering : Apart deregistersWhenWanted leavesForSteering := ⟨fun x h k => by simp_all [disabling5gs, unavailability, steering, otherReason]⟩
theorem deregistersWhenWanted_or_leavesOnboarding : Apart deregistersWhenWanted leavesOnboarding := ⟨fun x h k => by simp_all [disabling5gs, unavailability, subscriberDataConfigured, otherReason]⟩
theorem deregistersWhenWanted_or_leavesWhenDisasterRoamingDisabled : Apart deregistersWhenWanted leavesWhenDisasterRoamingDisabled := ⟨fun x h k => by simp_all [disabling5gs, unavailability, disasterRoamingDisabled, otherReason]⟩
theorem deregistersWhenWanted_or_mayRegainNormalServices : Apart deregistersWhenWanted mayRegainNormalServices := ⟨fun x h k => by simp_all [disabling5gs, unavailability, emergencyOver, otherReason]⟩
theorem disablesN1AfterDeregistration_or_keepsN1AfterDeregistration : Apart disablesN1AfterDeregistration keepsN1AfterDeregistration := ⟨fun x h k => by grind⟩
theorem disablesN1AfterDeregistration_or_noDetachAcceptOtherwise : Apart disablesN1AfterDeregistration noDetachAcceptOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem disablesN1AfterDeregistration_or_nullOver3gpp : Apart disablesN1AfterDeregistration nullOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem disablesN1AfterDeregistration_or_nullOverNon3gpp : Apart disablesN1AfterDeregistration nullOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem disablesN1AfterDeregistration_or_proceedsAsDetachAccept : Apart disablesN1AfterDeregistration proceedsAsDetachAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
def disasterRoamingLeftOver3gpp_with_identifiesByGuti : Agree disasterRoamingLeftOver3gpp identifiesByGuti := ⟨{ facts := [(registeredForDisasterRoaming, true), (hasValidGuti, true)], reason := registeredElsewhere, identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
def disasterRoamingLeftOver3gpp_with_identifiesByPei : Agree disasterRoamingLeftOver3gpp identifiesByPei := ⟨{ facts := [(registeredForDisasterRoaming, true), (hasValidGuti, false), (hasValidSuci, false)], reason := registeredElsewhere, identity := imeiExample }, by decide +kernel⟩
def disasterRoamingLeftOver3gpp_with_identifiesByStoredSuci : Agree disasterRoamingLeftOver3gpp identifiesByStoredSuci := ⟨{ facts := [(registeredForDisasterRoaming, true), (hasValidGuti, false), (runs t3519, true)], reason := registeredElsewhere, identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def disasterRoamingLeftOver3gpp_with_identifiesBySuci : Agree disasterRoamingLeftOver3gpp identifiesBySuci := ⟨{ facts := [(registeredForDisasterRoaming, true), (hasValidGuti, false), (hasValidSuci, true)], reason := registeredElsewhere, identity := suciExample }, by decide +kernel⟩
def disasterRoamingLeftOver3gpp_with_includesContainer : Agree disasterRoamingLeftOver3gpp includesContainer := ⟨{ facts := [(registeredForDisasterRoaming, true), (connected .gpp, false), (needsNonCleartext, true)], reason := registeredElsewhere, container := true }, by decide +kernel⟩
theorem disasterRoamingLeftOver3gpp_or_indicatesSwitchOff : Apart disasterRoamingLeftOver3gpp indicatesSwitchOff := ⟨fun x h k => by simp_all [switchOff, usimRemoval, registeredElsewhere]⟩
def disasterRoamingLeftOver3gpp_with_indicatesWantedAccess : Agree disasterRoamingLeftOver3gpp indicatesWantedAccess := ⟨{ facts := [(registeredForDisasterRoaming, true), (wanted .gpp, true), (wanted .non, false)], reason := registeredElsewhere }, by decide +kernel⟩
def disasterRoamingLeftOver3gpp_with_leavesBothInSamePlmn : Agree disasterRoamingLeftOver3gpp leavesBothInSamePlmn := ⟨{ facts := [(registeredForDisasterRoaming, true), (samePlmnOnBoth, false)], reason := registeredElsewhere }, by decide +kernel⟩
def disasterRoamingLeftOver3gpp_with_leavesWhereRegistered : Agree disasterRoamingLeftOver3gpp leavesWhereRegistered := ⟨{ facts := [(registeredForDisasterRoaming, true), (registered .gpp, true)], reason := registeredElsewhere }, by decide +kernel⟩
theorem disasterRoamingLeftOver3gpp_or_mayTellUnavailability : Apart disasterRoamingLeftOver3gpp mayTellUnavailability := ⟨fun x h k => by simp_all [unavailability, registeredElsewhere]⟩
theorem disasterRoamingLeftOver3gpp_or_tellsUnavailability : Apart disasterRoamingLeftOver3gpp tellsUnavailability := ⟨fun x h k => by simp_all [switchOff, unavailability, registeredElsewhere]⟩
theorem disasterRoamingLeftOver3gpp_or_unavailabilityOver3gpp : Apart disasterRoamingLeftOver3gpp unavailabilityOver3gpp := ⟨fun x h k => by simp_all [unavailability, registeredElsewhere]⟩
theorem doesNotAbortBeforeFifth_or_doesNotRepeatAtFifth : Apart doesNotAbortBeforeFifth doesNotRepeatAtFifth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem doesNotAbortBeforeFifth_or_fifthExpiryAborts : Apart doesNotAbortBeforeFifth fifthExpiryAborts := ⟨fun x h k => by grind⟩
theorem doesNotAbortBeforeFifth_or_fifthExpiryEntersDeregistered : Apart doesNotAbortBeforeFifth fifthExpiryEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem doesNotAbortBeforeFifth_or_fifthExpiryEntersNull : Apart doesNotAbortBeforeFifth fifthExpiryEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem doesNotAbortBeforeFifth_or_repeatsAtExpiry : Apart doesNotAbortBeforeFifth repeatsAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem doesNotAbortBeforeFifth_or_steeringDoesNotRepeat : Apart doesNotAbortBeforeFifth steeringDoesNotRepeat := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem doesNotAbortBeforeFifth_or_steeringGivesUpAtExpiry : Apart doesNotAbortBeforeFifth steeringGivesUpAtExpiry := ⟨fun x h k => by grind⟩
theorem doesNotAnswerSwitchOff_or_initiatesForTheRest : Apart doesNotAnswerSwitchOff initiatesForTheRest := ⟨fun x h k => by grind⟩
theorem doesNotAnswerSwitchOff_or_marksInactive3gpp : Apart doesNotAnswerSwitchOff marksInactive3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem doesNotAnswerSwitchOff_or_marksInactiveNon3gpp : Apart doesNotAnswerSwitchOff marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem doesNotAnswerSwitchOff_or_no76WithoutCag : Apart doesNotAnswerSwitchOff no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem doesNotAnswerSwitchOff_or_noAcceptForSwitchOff : Apart doesNotAnswerSwitchOff noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem doesNotAnswerSwitchOff_or_switchOffCompletesAtReceipt : Apart doesNotAnswerSwitchOff switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem doesNotAnswerSwitchOff_or_ueOneCompleted : Apart doesNotAnswerSwitchOff ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem doesNotIgnoreCommon_or_ignoresCommonWhileSwitchingOff : Apart doesNotIgnoreCommon ignoresCommonWhileSwitchingOff := ⟨fun x h k => by grind⟩
theorem doesNotIgnoreCommon_or_ignoresConfigurationUpdate : Apart doesNotIgnoreCommon ignoresConfigurationUpdate := ⟨fun x h k => by grind⟩
theorem doesNotIgnoreCommon_or_ignoresServiceLevelAa : Apart doesNotIgnoreCommon ignoresServiceLevelAa := ⟨fun x h k => by grind⟩
theorem doesNotIgnoreRequest_or_forgetsAun3 : Apart doesNotIgnoreRequest forgetsAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem doesNotIgnoreRequest_or_ignoresCause : Apart doesNotIgnoreRequest ignoresCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem doesNotIgnoreRequest_or_needNotReregister : Apart doesNotIgnoreRequest needNotReregister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem doesNotIgnoreRequest_or_reregistersOverOther : Apart doesNotIgnoreRequest reregistersOverOther := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := k; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) h.2.2⟩
theorem doesNotIgnoreRequest_or_stops5gsmBackOff : Apart doesNotIgnoreRequest stops5gsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem doesNotIgnoreRequest_or_stopsBackOffTimers : Apart doesNotIgnoreRequest stopsBackOffTimers := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := k; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) h.2.2⟩
theorem doesNotIgnoreRequest_or_stopsEsmBackOff : Apart doesNotIgnoreRequest stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem doesNotIgnoreRequest_or_treatsRequestOtherwise : Apart doesNotIgnoreRequest treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem doesNotIgnoreRequest_or_ueAccepts : Apart doesNotIgnoreRequest ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem doesNotIgnoreRequest_or_ueDeregistered : Apart doesNotIgnoreRequest ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem doesNotIgnoreRequest_or_waitsForRelease : Apart doesNotIgnoreRequest waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem doesNotRepeatAtFifth_or_fifthExpiryAborts : Apart doesNotRepeatAtFifth fifthExpiryAborts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem doesNotRepeatAtFifth_or_fifthExpiryEntersDeregistered : Apart doesNotRepeatAtFifth fifthExpiryEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem doesNotRepeatAtFifth_or_fifthExpiryEntersNull : Apart doesNotRepeatAtFifth fifthExpiryEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem doesNotRepeatAtFifth_or_repeatsAtExpiry : Apart doesNotRepeatAtFifth repeatsAtExpiry := ⟨fun x h k => by grind⟩
def doesNotRepeatAtFifth_with_steeringDoesNotRepeat : Agree doesNotRepeatAtFifth steeringDoesNotRepeat := ⟨{ facts := [(underWay, true), (fifthExpiry, true)], reason := steering, deed := sendsKind ueRequestName, done := false }, by decide +kernel⟩
theorem doesNotRepeatAtFifth_or_steeringGivesUpAtExpiry : Apart doesNotRepeatAtFifth steeringGivesUpAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem doesNotUseRejectedForArea_or_doesNotUseRejectedForMaximum : Apart doesNotUseRejectedForArea doesNotUseRejectedForMaximum := ⟨fun x h k => by simp_all⟩
theorem doesNotUseRejectedForArea_or_doesNotUseRejectedForNssaa : Apart doesNotUseRejectedForArea doesNotUseRejectedForNssaa := ⟨fun x h k => by simp_all⟩
theorem doesNotUseRejectedForArea_or_doesNotUseRejectedForPlmn : Apart doesNotUseRejectedForArea doesNotUseRejectedForPlmn := ⟨fun x h k => by simp_all⟩
theorem doesNotUseRejectedForMaximum_or_doesNotUseRejectedForNssaa : Apart doesNotUseRejectedForMaximum doesNotUseRejectedForNssaa := ⟨fun x h k => by simp_all⟩
theorem doesNotUseRejectedForMaximum_or_doesNotUseRejectedForPlmn : Apart doesNotUseRejectedForMaximum doesNotUseRejectedForPlmn := ⟨fun x h k => by simp_all⟩
theorem doesNotUseRejectedForNssaa_or_doesNotUseRejectedForPlmn : Apart doesNotUseRejectedForNssaa doesNotUseRejectedForPlmn := ⟨fun x h k => by simp_all⟩
theorem endsOnboardingInConnected_or_endsOnboardingInIdle : Apart endsOnboardingInConnected endsOnboardingInIdle := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
def endsOnboardingInConnected_with_informsOfReregistration : Agree endsOnboardingInConnected informsOfReregistration := ⟨{ facts := [(registeredForOnboarding, true), (connected .gpp, true), (reregistrationNeeded, true), (registered .gpp, true)], reason := onboardingTooLong, deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
def endsOnboardingInConnected_with_informsUe : Agree endsOnboardingInConnected informsUe := ⟨{ facts := [(registeredForOnboarding, true), (connected .gpp, true), (toBeInformed, true), (registered .gpp, true)], reason := onboardingTooLong, deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
theorem endsOnboardingInConnected_or_releasesOthersInEmergency : Apart endsOnboardingInConnected releasesOthersInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem endsOnboardingInConnected_or_sparesEmergencySession : Apart endsOnboardingInConnected sparesEmergencySession := ⟨fun x h k => by simp_all⟩
theorem endsOnboardingInIdle_or_informsOfReregistration : Apart endsOnboardingInIdle informsOfReregistration := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem endsOnboardingInIdle_or_informsUe : Apart endsOnboardingInIdle informsUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem endsOnboardingInIdle_or_releasesOthersInEmergency : Apart endsOnboardingInIdle releasesOthersInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem endsOnboardingInIdle_or_sparesEmergencySession : Apart endsOnboardingInIdle sparesEmergencySession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem entersDeregisteredInitiated_or_generatesFreshSuci : Apart entersDeregisteredInitiated generatesFreshSuci := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2.2.2⟩
theorem entersDeregisteredInitiated_or_noFreshSuciOtherwise : Apart entersDeregisteredInitiated noFreshSuciOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem entersDeregisteredInitiated_or_noT3521AtSwitchOff : Apart entersDeregisteredInitiated noT3521AtSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem entersDeregisteredInitiated_or_startsT3521 : Apart entersDeregisteredInitiated startsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
def entersDeregisteredInitiated_with_unavailabilityStartsT3521 : Agree entersDeregisteredInitiated unavailabilityStartsT3521 := ⟨{ facts := [(asksSwitchOff, false), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, deed := enters deregisteredInitiated, done := true }, by decide +kernel⟩
theorem entryInvalid_or_entryInvalidFor3gpp : Apart entryInvalid entryInvalidFor3gpp := ⟨fun x h k => by simp_all [subscriberEntry, subscriberEntryFor3gpp]⟩
theorem entryInvalid_or_usimInvalidFor5gs : Apart entryInvalid usimInvalidFor5gs := ⟨fun x h k => by simp_all [usimFor5gs, subscriberEntry]⟩
theorem entryInvalid_or_usimInvalidForNonEps : Apart entryInvalid usimInvalidForNonEps := ⟨fun x h k => by simp_all [usimForNonEps, subscriberEntry]⟩
theorem entryInvalid_or_usimInvalidForSnpn : Apart entryInvalid usimInvalidForSnpn := ⟨fun x h k => by simp_all [usimForSnpn, subscriberEntry]⟩
theorem entryInvalidFor3gpp_or_usimInvalidFor5gs : Apart entryInvalidFor3gpp usimInvalidFor5gs := ⟨fun x h k => by simp_all [usimFor5gs, subscriberEntryFor3gpp]⟩
theorem entryInvalidFor3gpp_or_usimInvalidForNonEps : Apart entryInvalidFor3gpp usimInvalidForNonEps := ⟨fun x h k => by simp_all [usimForNonEps, subscriberEntryFor3gpp]⟩
theorem entryInvalidFor3gpp_or_usimInvalidForSnpn : Apart entryInvalidFor3gpp usimInvalidForSnpn := ⟨fun x h k => by simp_all [usimForSnpn, subscriberEntryFor3gpp]⟩
theorem extendedForNssaa_or_givesCagList : Apart extendedForNssaa givesCagList := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def extendedForNssaa_with_indicatesReregistration : Agree extendedForNssaa indicatesReregistration := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (reregistrationNeeded, true)], reason := nssaaFailure, reregister := true, cause := some 62, ies := [(0x68, [])] }, by decide +kernel⟩
theorem extendedForNssaa_or_listsForbiddenTais : Apart extendedForNssaa listsForbiddenTais := ⟨fun x h k => by simp_all [nssaaFailure, satelliteTaisForbidden]⟩
def extendedForNssaa_with_mayAssignWaitRange : Agree extendedForNssaa mayAssignWaitRange := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (hasNewWaitRange, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x2c, [])] }, by decide +kernel⟩
theorem extendedForNssaa_or_mayGiveBackOff : Apart extendedForNssaa mayGiveBackOff := ⟨fun x h k => by simp_all [nssaaFailure, sliceAdmission]⟩
def extendedForNssaa_with_mayGiveCagList : Agree extendedForNssaa mayGiveCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (hasNewCagList, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x75, [])] }, by decide +kernel⟩
def extendedForNssaa_with_mayGiveExtendedCagList : Agree extendedForNssaa mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x71, [])] }, by decide +kernel⟩
def extendedForNssaa_with_mayGiveExtendedRejected : Agree extendedForNssaa mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, [])] }, by decide +kernel⟩
theorem extendedForNssaa_or_mayGiveLowerBound : Apart extendedForNssaa mayGiveLowerBound := ⟨fun x h k => by simp_all [nssaaFailure, locationNotAllowed, otherNetworkReason]⟩
def extendedForNssaa_with_mayGiveRejected : Agree extendedForNssaa mayGiveRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x6d, [])] }, by decide +kernel⟩
def extendedForNssaa_with_mayGiveT3346 : Agree extendedForNssaa mayGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (congestionControl, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x5f, [])] }, by decide +kernel⟩
theorem extendedForNssaa_or_mayGiveWaitRange : Apart extendedForNssaa mayGiveWaitRange := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
theorem extendedForNssaa_or_mbsrLeaves : Apart extendedForNssaa mbsrLeaves := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNoLonger]⟩
theorem extendedForNssaa_or_mbsrReturns : Apart extendedForNssaa mbsrReturns := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNow]⟩
theorem extendedForNssaa_or_mbsrStaysAsUe : Apart extendedForNssaa mbsrStaysAsUe := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNoLonger]⟩
def extendedForNssaa_with_networkBothInSamePlmn : Agree extendedForNssaa networkBothInSamePlmn := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (samePlmnOnBoth, true)], reason := nssaaFailure, accesses := [.gpp, .non], cause := some 62, ies := [(0x68, [])] }, by decide +kernel⟩
def extendedForNssaa_with_networkIndicatesWantedAccess : Agree extendedForNssaa networkIndicatesWantedAccess := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (wanted .gpp, true), (wanted .non, false)], reason := nssaaFailure, cause := some 62, ies := [(0x68, [])] }, by decide +kernel⟩
def extendedForNssaa_with_networkWhereRegistered : Agree extendedForNssaa networkWhereRegistered := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (registered .gpp, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, [])] }, by decide +kernel⟩
def extendedForNssaa_with_onlyGiveExtendedCagList : Agree extendedForNssaa onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsExtendedCagList, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x71, [])] }, by decide +kernel⟩
def extendedForNssaa_with_onlyGiveT3346 : Agree extendedForNssaa onlyGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (congestionControl, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x5f, [])] }, by decide +kernel⟩
theorem extendedForNssaa_or_otherCauseWithoutCag : Apart extendedForNssaa otherCauseWithoutCag := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def extendedForNssaa_with_providesMapped : Agree extendedForNssaa providesMapped := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (mappedRequired, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def extendedForNssaa_with_regionalTaisViaSatellite : Agree extendedForNssaa regionalTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x1e, [])] }, by decide +kernel⟩
theorem extendedForNssaa_or_rejectedForNssaa : Apart extendedForNssaa rejectedForNssaa := ⟨fun x h k => by grind⟩
def extendedForNssaa_with_roamingTaisViaSatellite : Agree extendedForNssaa roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x1d, [])] }, by decide +kernel⟩
theorem extendedForNssaa_or_updatesUtilization : Apart extendedForNssaa updatesUtilization := ⟨fun x h k => by simp_all [nssaaFailure, utilizationUpdate]⟩
theorem extendedForNssaa_or_updatesUtilizationBySatellite : Apart extendedForNssaa updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [nssaaFailure, utilizationUpdate]⟩
def extendedForNssaa_with_utilizationRestricts : Agree extendedForNssaa utilizationRestricts := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x63, [0, 8])] }, by decide +kernel⟩
theorem failureElsewhereAborts_or_failureElsewhereLeavesLocally : Apart failureElsewhereAborts failureElsewhereLeavesLocally := ⟨fun x h k => by simp_all⟩
theorem failureElsewhereAborts_or_failureElsewhereStopsT3521 : Apart failureElsewhereAborts failureElsewhereStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem failureElsewhereAborts_or_failureElsewhereWaits : Apart failureElsewhereAborts failureElsewhereWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem failureElsewhereAborts_or_restartsAfterFailure : Apart failureElsewhereAborts restartsAfterFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem failureElsewhereLeavesLocally_or_failureElsewhereStopsT3521 : Apart failureElsewhereLeavesLocally failureElsewhereStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem failureElsewhereLeavesLocally_or_failureElsewhereWaits : Apart failureElsewhereLeavesLocally failureElsewhereWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem failureElsewhereLeavesLocally_or_restartsAfterFailure : Apart failureElsewhereLeavesLocally restartsAfterFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem failureElsewhereStopsT3521_or_failureElsewhereWaits : Apart failureElsewhereStopsT3521 failureElsewhereWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem failureElsewhereStopsT3521_or_restartsAfterFailure : Apart failureElsewhereStopsT3521 restartsAfterFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem failureElsewhereWaits_or_restartsAfterFailure : Apart failureElsewhereWaits restartsAfterFailure := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem fifthExpiryAborts_or_fifthExpiryEntersDeregistered : Apart fifthExpiryAborts fifthExpiryEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem fifthExpiryAborts_or_fifthExpiryEntersNull : Apart fifthExpiryAborts fifthExpiryEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem fifthExpiryAborts_or_repeatsAtExpiry : Apart fifthExpiryAborts repeatsAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem fifthExpiryAborts_or_steeringDoesNotRepeat : Apart fifthExpiryAborts steeringDoesNotRepeat := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem fifthExpiryAborts_or_steeringGivesUpAtExpiry : Apart fifthExpiryAborts steeringGivesUpAtExpiry := ⟨fun x h k => by grind⟩
theorem fifthExpiryEntersDeregistered_or_fifthExpiryEntersNull : Apart fifthExpiryEntersDeregistered fifthExpiryEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem fifthExpiryEntersDeregistered_or_repeatsAtExpiry : Apart fifthExpiryEntersDeregistered repeatsAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem fifthExpiryEntersDeregistered_or_steeringDoesNotRepeat : Apart fifthExpiryEntersDeregistered steeringDoesNotRepeat := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem fifthExpiryEntersDeregistered_or_steeringGivesUpAtExpiry : Apart fifthExpiryEntersDeregistered steeringGivesUpAtExpiry := ⟨fun x h k => by grind⟩
theorem fifthExpiryEntersNull_or_repeatsAtExpiry : Apart fifthExpiryEntersNull repeatsAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem fifthExpiryEntersNull_or_steeringDoesNotRepeat : Apart fifthExpiryEntersNull steeringDoesNotRepeat := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem fifthExpiryEntersNull_or_steeringGivesUpAtExpiry : Apart fifthExpiryEntersNull steeringGivesUpAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem forgetsAun3_or_ignoresCause : Apart forgetsAun3 ignoresCause := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forgetsAun3_or_needNotReregister : Apart forgetsAun3 needNotReregister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forgetsAun3_or_reregistersOverOther : Apart forgetsAun3 reregistersOverOther := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := k; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) h.2⟩
theorem forgetsAun3_or_stops5gsmBackOff : Apart forgetsAun3 stops5gsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem forgetsAun3_or_stopsBackOffTimers : Apart forgetsAun3 stopsBackOffTimers := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := k; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) h.2⟩
theorem forgetsAun3_or_stopsEsmBackOff : Apart forgetsAun3 stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem forgetsAun3_or_treatsRequestOtherwise : Apart forgetsAun3 treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem forgetsAun3_or_ueAccepts : Apart forgetsAun3 ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem forgetsAun3_or_ueDeregistered : Apart forgetsAun3 ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem forgetsAun3_or_waitsForRelease : Apart forgetsAun3 waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem generatesFreshSuci_or_noFreshSuciOtherwise : Apart generatesFreshSuci noFreshSuciOtherwise := ⟨fun x h k => by grind⟩
theorem generatesFreshSuci_or_noT3521AtSwitchOff : Apart generatesFreshSuci noT3521AtSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem generatesFreshSuci_or_startsT3521 : Apart generatesFreshSuci startsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem generatesFreshSuci_or_unavailabilityStartsT3521 : Apart generatesFreshSuci unavailabilityStartsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
def givesCagList_with_indicatesReregistration : Agree givesCagList indicatesReregistration := ⟨{ facts := [(supportsCag, true), (reregistrationNeeded, true)], reason := cagRestrictions, reregister := true, cause := some 76, ies := [(0x75, [])] }, by decide +kernel⟩
theorem givesCagList_or_listsForbiddenTais : Apart givesCagList listsForbiddenTais := ⟨fun x h k => by simp_all [cagRestrictions, satelliteTaisForbidden]⟩
def givesCagList_with_mayAssignWaitRange : Agree givesCagList mayAssignWaitRange := ⟨{ facts := [(supportsCag, true), (hasNewWaitRange, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x2c, [])] }, by decide +kernel⟩
theorem givesCagList_or_mayGiveBackOff : Apart givesCagList mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, cagRestrictions]⟩
def givesCagList_with_mayGiveCagList : Agree givesCagList mayGiveCagList := ⟨{ facts := [(supportsCag, true), (hasNewCagList, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, [])] }, by decide +kernel⟩
def givesCagList_with_mayGiveExtendedCagList : Agree givesCagList mayGiveExtendedCagList := ⟨{ facts := [(supportsCag, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x71, [])] }, by decide +kernel⟩
def givesCagList_with_mayGiveExtendedRejected : Agree givesCagList mayGiveExtendedRejected := ⟨{ facts := [(supportsCag, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x68, [])] }, by decide +kernel⟩
theorem givesCagList_or_mayGiveLowerBound : Apart givesCagList mayGiveLowerBound := ⟨fun x h k => by simp_all [cagRestrictions, locationNotAllowed, otherNetworkReason]⟩
def givesCagList_with_mayGiveRejected : Agree givesCagList mayGiveRejected := ⟨{ facts := [(supportsCag, true), (rejectsSlices, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x6d, [])] }, by decide +kernel⟩
def givesCagList_with_mayGiveT3346 : Agree givesCagList mayGiveT3346 := ⟨{ facts := [(supportsCag, true), (congestionControl, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x5f, [])] }, by decide +kernel⟩
theorem givesCagList_or_mayGiveWaitRange : Apart givesCagList mayGiveWaitRange := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
theorem givesCagList_or_mbsrLeaves : Apart givesCagList mbsrLeaves := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNoLonger]⟩
theorem givesCagList_or_mbsrReturns : Apart givesCagList mbsrReturns := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNow]⟩
theorem givesCagList_or_mbsrStaysAsUe : Apart givesCagList mbsrStaysAsUe := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNoLonger]⟩
def givesCagList_with_networkBothInSamePlmn : Agree givesCagList networkBothInSamePlmn := ⟨{ facts := [(supportsCag, true), (samePlmnOnBoth, true)], reason := cagRestrictions, accesses := [.gpp, .non], cause := some 76, ies := [(0x75, [])] }, by decide +kernel⟩
def givesCagList_with_networkIndicatesWantedAccess : Agree givesCagList networkIndicatesWantedAccess := ⟨{ facts := [(supportsCag, true), (wanted .gpp, true), (wanted .non, false)], reason := cagRestrictions, cause := some 76, ies := [(0x75, [])] }, by decide +kernel⟩
def givesCagList_with_networkWhereRegistered : Agree givesCagList networkWhereRegistered := ⟨{ facts := [(supportsCag, true), (registered .gpp, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, [])] }, by decide +kernel⟩
def givesCagList_with_onlyGiveExtendedCagList : Agree givesCagList onlyGiveExtendedCagList := ⟨{ facts := [(supportsCag, true), (supportsExtendedCagList, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x71, [])] }, by decide +kernel⟩
def givesCagList_with_onlyGiveExtendedRejected : Agree givesCagList onlyGiveExtendedRejected := ⟨{ facts := [(supportsCag, true), (supportsExtendedRejectedNssai, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x68, [])] }, by decide +kernel⟩
def givesCagList_with_onlyGiveT3346 : Agree givesCagList onlyGiveT3346 := ⟨{ facts := [(supportsCag, true), (congestionControl, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x5f, [])] }, by decide +kernel⟩
theorem givesCagList_or_otherCauseWithoutCag : Apart givesCagList otherCauseWithoutCag := ⟨fun x h k => by grind⟩
def givesCagList_with_providesMapped : Agree givesCagList providesMapped := ⟨{ facts := [(supportsCag, true), (mappedRequired, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def givesCagList_with_regionalTaisViaSatellite : Agree givesCagList regionalTaisViaSatellite := ⟨{ facts := [(supportsCag, true), (satelliteAccess, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x1e, [])] }, by decide +kernel⟩
theorem givesCagList_or_rejectedForNssaa : Apart givesCagList rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def givesCagList_with_roamingTaisViaSatellite : Agree givesCagList roamingTaisViaSatellite := ⟨{ facts := [(supportsCag, true), (satelliteAccess, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x1d, [])] }, by decide +kernel⟩
theorem givesCagList_or_updatesUtilization : Apart givesCagList updatesUtilization := ⟨fun x h k => by simp_all [cagRestrictions, utilizationUpdate]⟩
theorem givesCagList_or_updatesUtilizationBySatellite : Apart givesCagList updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [cagRestrictions, utilizationUpdate]⟩
def givesCagList_with_utilizationRestricts : Agree givesCagList utilizationRestricts := ⟨{ facts := [(supportsCag, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, []), (0x63, [0, 8])] }, by decide +kernel⟩
theorem goesOnDespiteService_or_serviceElsewhere : Apart goesOnDespiteService serviceElsewhere := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem identifiesByGuti_or_identifiesByPei : Apart identifiesByGuti identifiesByPei := ⟨fun x h k => by grind⟩
theorem identifiesByGuti_or_identifiesByStoredSuci : Apart identifiesByGuti identifiesByStoredSuci := ⟨fun x h k => by grind⟩
theorem identifiesByGuti_or_identifiesBySuci : Apart identifiesByGuti identifiesBySuci := ⟨fun x h k => by grind⟩
def identifiesByGuti_with_includesContainer : Agree identifiesByGuti includesContainer := ⟨{ facts := [(hasValidGuti, true), (connected .gpp, false), (needsNonCleartext, true)], identity := gutiExample, container := true, guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_indicatesSwitchOff : Agree identifiesByGuti indicatesSwitchOff := ⟨{ facts := [(hasValidGuti, true)], reason := usimRemoval, switchOff := true, identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_indicatesWantedAccess : Agree identifiesByGuti indicatesWantedAccess := ⟨{ facts := [(hasValidGuti, true), (wanted .gpp, true), (wanted .non, false)], identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_leavesBothInSamePlmn : Agree identifiesByGuti leavesBothInSamePlmn := ⟨{ facts := [(hasValidGuti, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_leavesWhereRegistered : Agree identifiesByGuti leavesWhereRegistered := ⟨{ facts := [(hasValidGuti, true), (registered .gpp, true)], identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_mayTellUnavailability : Agree identifiesByGuti mayTellUnavailability := ⟨{ facts := [(hasValidGuti, true), (discontinuousCoverage, false)], reason := unavailability, identity := gutiExample, ies := [(0x3c, [0])], guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_noSwitchOffOtherwise : Agree identifiesByGuti noSwitchOffOtherwise := ⟨{ facts := [(hasValidGuti, true)], reason := otherReason, identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_tellsUnavailability : Agree identifiesByGuti tellsUnavailability := ⟨{ facts := [(hasValidGuti, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, identity := gutiExample, ies := [(0x3c, [8, 0, 1, 0])], guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_unavailabilityOnlyThen : Agree identifiesByGuti unavailabilityOnlyThen := ⟨{ facts := [(hasValidGuti, true)], reason := unavailability, identity := gutiExample, ies := [(0x3c, [0])], guti := some gutiExample }, by decide +kernel⟩
def identifiesByGuti_with_unavailabilityOver3gpp : Agree identifiesByGuti unavailabilityOver3gpp := ⟨{ facts := [(hasValidGuti, true), (canStoreContexts, false)], reason := unavailability, identity := gutiExample, guti := some gutiExample }, by decide +kernel⟩
theorem identifiesByPei_or_identifiesByStoredSuci : Apart identifiesByPei identifiesByStoredSuci := ⟨fun x h k => by simp_all⟩
theorem identifiesByPei_or_identifiesBySuci : Apart identifiesByPei identifiesBySuci := ⟨fun x h k => by grind⟩
def identifiesByPei_with_includesContainer : Agree identifiesByPei includesContainer := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false), (connected .gpp, false), (needsNonCleartext, true)], identity := imeiExample, container := true }, by decide +kernel⟩
def identifiesByPei_with_indicatesSwitchOff : Agree identifiesByPei indicatesSwitchOff := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false)], reason := usimRemoval, switchOff := true, identity := imeiExample }, by decide +kernel⟩
def identifiesByPei_with_indicatesWantedAccess : Agree identifiesByPei indicatesWantedAccess := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false), (wanted .gpp, true), (wanted .non, false)], identity := imeiExample }, by decide +kernel⟩
def identifiesByPei_with_leavesBothInSamePlmn : Agree identifiesByPei leavesBothInSamePlmn := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false), (samePlmnOnBoth, true)], accesses := [.gpp, .non], identity := imeiExample }, by decide +kernel⟩
def identifiesByPei_with_leavesWhereRegistered : Agree identifiesByPei leavesWhereRegistered := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false), (registered .gpp, true)], identity := imeiExample }, by decide +kernel⟩
def identifiesByPei_with_mayTellUnavailability : Agree identifiesByPei mayTellUnavailability := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false), (discontinuousCoverage, false)], reason := unavailability, identity := imeiExample, ies := [(0x3c, [0])] }, by decide +kernel⟩
def identifiesByPei_with_noSwitchOffOtherwise : Agree identifiesByPei noSwitchOffOtherwise := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false)], reason := otherReason, identity := imeiExample }, by decide +kernel⟩
def identifiesByPei_with_tellsUnavailability : Agree identifiesByPei tellsUnavailability := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, identity := imeiExample, ies := [(0x3c, [8, 0, 1, 0])] }, by decide +kernel⟩
def identifiesByPei_with_unavailabilityOnlyThen : Agree identifiesByPei unavailabilityOnlyThen := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false)], reason := unavailability, identity := imeiExample, ies := [(0x3c, [0])] }, by decide +kernel⟩
def identifiesByPei_with_unavailabilityOver3gpp : Agree identifiesByPei unavailabilityOver3gpp := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, false), (canStoreContexts, false)], reason := unavailability, identity := imeiExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_identifiesBySuci : Agree identifiesByStoredSuci identifiesBySuci := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (hasValidSuci, true)], identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_includesContainer : Agree identifiesByStoredSuci includesContainer := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (connected .gpp, false), (needsNonCleartext, true)], identity := suciExample, container := true, suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_indicatesSwitchOff : Agree identifiesByStoredSuci indicatesSwitchOff := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true)], reason := usimRemoval, switchOff := true, identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_indicatesWantedAccess : Agree identifiesByStoredSuci indicatesWantedAccess := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (wanted .gpp, true), (wanted .non, false)], identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_leavesBothInSamePlmn : Agree identifiesByStoredSuci leavesBothInSamePlmn := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_leavesWhereRegistered : Agree identifiesByStoredSuci leavesWhereRegistered := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (registered .gpp, true)], identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_mayTellUnavailability : Agree identifiesByStoredSuci mayTellUnavailability := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (discontinuousCoverage, false)], reason := unavailability, identity := suciExample, ies := [(0x3c, [0])], suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_noSwitchOffOtherwise : Agree identifiesByStoredSuci noSwitchOffOtherwise := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true)], reason := otherReason, identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_tellsUnavailability : Agree identifiesByStoredSuci tellsUnavailability := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, identity := suciExample, ies := [(0x3c, [8, 0, 1, 0])], suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_unavailabilityOnlyThen : Agree identifiesByStoredSuci unavailabilityOnlyThen := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true)], reason := unavailability, identity := suciExample, ies := [(0x3c, [0])], suci := some suciExample }, by decide +kernel⟩
def identifiesByStoredSuci_with_unavailabilityOver3gpp : Agree identifiesByStoredSuci unavailabilityOver3gpp := ⟨{ facts := [(hasValidGuti, false), (runs t3519, true), (canStoreContexts, false)], reason := unavailability, identity := suciExample, suci := some suciExample }, by decide +kernel⟩
def identifiesBySuci_with_includesContainer : Agree identifiesBySuci includesContainer := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true), (connected .gpp, false), (needsNonCleartext, true)], identity := suciExample, container := true }, by decide +kernel⟩
def identifiesBySuci_with_indicatesSwitchOff : Agree identifiesBySuci indicatesSwitchOff := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true)], reason := usimRemoval, switchOff := true, identity := suciExample }, by decide +kernel⟩
def identifiesBySuci_with_indicatesWantedAccess : Agree identifiesBySuci indicatesWantedAccess := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true), (wanted .gpp, true), (wanted .non, false)], identity := suciExample }, by decide +kernel⟩
def identifiesBySuci_with_leavesBothInSamePlmn : Agree identifiesBySuci leavesBothInSamePlmn := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], identity := suciExample }, by decide +kernel⟩
def identifiesBySuci_with_leavesWhereRegistered : Agree identifiesBySuci leavesWhereRegistered := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true), (registered .gpp, true)], identity := suciExample }, by decide +kernel⟩
def identifiesBySuci_with_mayTellUnavailability : Agree identifiesBySuci mayTellUnavailability := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true), (discontinuousCoverage, false)], reason := unavailability, identity := suciExample, ies := [(0x3c, [0])] }, by decide +kernel⟩
def identifiesBySuci_with_noSwitchOffOtherwise : Agree identifiesBySuci noSwitchOffOtherwise := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true)], reason := otherReason, identity := suciExample }, by decide +kernel⟩
def identifiesBySuci_with_tellsUnavailability : Agree identifiesBySuci tellsUnavailability := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, identity := suciExample, ies := [(0x3c, [8, 0, 1, 0])] }, by decide +kernel⟩
def identifiesBySuci_with_unavailabilityOnlyThen : Agree identifiesBySuci unavailabilityOnlyThen := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true)], reason := unavailability, identity := suciExample, ies := [(0x3c, [0])] }, by decide +kernel⟩
def identifiesBySuci_with_unavailabilityOver3gpp : Agree identifiesBySuci unavailabilityOver3gpp := ⟨{ facts := [(hasValidGuti, false), (hasValidSuci, true), (canStoreContexts, false)], reason := unavailability, identity := suciExample }, by decide +kernel⟩
theorem ignoresCause_or_needNotReregister : Apart ignoresCause needNotReregister := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem ignoresCause_or_reregistersOverOther : Apart ignoresCause reregistersOverOther := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := k; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) h.2.2⟩
theorem ignoresCause_or_stops5gsmBackOff : Apart ignoresCause stops5gsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem ignoresCause_or_stopsBackOffTimers : Apart ignoresCause stopsBackOffTimers := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := k; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) h.2.2⟩
theorem ignoresCause_or_stopsEsmBackOff : Apart ignoresCause stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2.2⟩
theorem ignoresCause_or_treatsRequestOtherwise : Apart ignoresCause treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem ignoresCause_or_ueAccepts : Apart ignoresCause ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem ignoresCause_or_ueDeregistered : Apart ignoresCause ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem ignoresCause_or_waitsForRelease : Apart ignoresCause waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem ignoresCommonWhileSwitchingOff_or_ignoresConfigurationUpdate : Apart ignoresCommonWhileSwitchingOff ignoresConfigurationUpdate := ⟨fun x h k => by grind⟩
theorem ignoresCommonWhileSwitchingOff_or_ignoresServiceLevelAa : Apart ignoresCommonWhileSwitchingOff ignoresServiceLevelAa := ⟨fun x h k => by grind⟩
def ignoresConfigurationUpdate_with_ignoresServiceLevelAa : Agree ignoresConfigurationUpdate ignoresServiceLevelAa := ⟨{ facts := [(underWay, true), (asksSwitchOff, false), (isConfigurationUpdate, true), (isServiceLevelAa, true)], deed := ignores theMessage, done := true }, by decide +kernel⟩
theorem ignoresForeignTais_or_ignoresOtherRegional : Apart ignoresForeignTais ignoresOtherRegional := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem ignoresForeignTais_or_ignoresOtherRoaming : Apart ignoresForeignTais ignoresOtherRoaming := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem ignoresForeignTais_or_storesRegional : Apart ignoresForeignTais storesRegional := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem ignoresForeignTais_or_storesRoaming : Apart ignoresForeignTais storesRoaming := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem ignoresForeignTais_or_utilizationInstead : Apart ignoresForeignTais utilizationInstead := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
def ignoresMobility_with_registrationElsewhere : Agree ignoresMobility registrationElsewhere := ⟨{ facts := [(underWay, true), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true), (over .non, true), (requestFor .non, false)], deed := continues networkDeregistration, done := true }, by decide +kernel⟩
theorem ignoresMobility_or_registrationOvertakesNetwork : Apart ignoresMobility registrationOvertakesNetwork := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem ignoresMobility_or_registrationOvertakesUe : Apart ignoresMobility registrationOvertakesUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem ignoresMobility_or_yieldsToMobility : Apart ignoresMobility yieldsToMobility := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ignoresOtherRegional_or_ignoresOtherRoaming : Apart ignoresOtherRegional ignoresOtherRoaming := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem ignoresOtherRegional_or_storesRegional : Apart ignoresOtherRegional storesRegional := ⟨fun x h k => by grind⟩
theorem ignoresOtherRegional_or_storesRoaming : Apart ignoresOtherRegional storesRoaming := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem ignoresOtherRegional_or_utilizationInstead : Apart ignoresOtherRegional utilizationInstead := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem ignoresOtherRoaming_or_storesRegional : Apart ignoresOtherRoaming storesRegional := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem ignoresOtherRoaming_or_storesRoaming : Apart ignoresOtherRoaming storesRoaming := ⟨fun x h k => by grind⟩
def ignoresOtherRoaming_with_utilizationInstead : Agree ignoresOtherRoaming utilizationInstead := ⟨{ facts := [(satelliteAccess, true), (listedForRoaming, true), (ofOwnPlmns, false), (carries 0x63, true)], deed := stores taiForRoaming, done := false }, by decide +kernel⟩
theorem ignoresRequestWhileSwitchingOff_or_noAcceptWhileSwitchingOff : Apart ignoresRequestWhileSwitchingOff noAcceptWhileSwitchingOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem illegalEmm_or_illegalEntry : Apart illegalEmm illegalEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem illegalEmm_or_illegalEntryFor3gpp : Apart illegalEmm illegalEntryFor3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem illegalEmm_or_illegalNoSupi : Apart illegalEmm illegalNoSupi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem illegalEmm_or_illegalNonEps : Apart illegalEmm illegalNonEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEmm_or_illegalOnboarding : Apart illegalEmm illegalOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEmm_or_illegalOtherAccess : Apart illegalEmm illegalOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEmm_or_illegalPlmns : Apart illegalEmm illegalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEmm_or_illegalSnpns : Apart illegalEmm illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEmm_or_illegalStatus : Apart illegalEmm illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem illegalEmm_or_illegalUsim : Apart illegalEmm illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem illegalEmm_or_illegalUsimInSnpn : Apart illegalEmm illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEntry_or_illegalEntryFor3gpp : Apart illegalEntry illegalEntryFor3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem illegalEntry_or_illegalNoSupi : Apart illegalEntry illegalNoSupi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem illegalEntry_or_illegalNonEps : Apart illegalEntry illegalNonEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem illegalEntry_or_illegalOnboarding : Apart illegalEntry illegalOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem illegalEntry_or_illegalOtherAccess : Apart illegalEntry illegalOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem illegalEntry_or_illegalPlmns : Apart illegalEntry illegalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem illegalEntry_or_illegalSnpns : Apart illegalEntry illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem illegalEntry_or_illegalStatus : Apart illegalEntry illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem illegalEntry_or_illegalUsim : Apart illegalEntry illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem illegalEntry_or_illegalUsimInSnpn : Apart illegalEntry illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem illegalEntryFor3gpp_or_illegalNoSupi : Apart illegalEntryFor3gpp illegalNoSupi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem illegalEntryFor3gpp_or_illegalNonEps : Apart illegalEntryFor3gpp illegalNonEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEntryFor3gpp_or_illegalOnboarding : Apart illegalEntryFor3gpp illegalOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEntryFor3gpp_or_illegalOtherAccess : Apart illegalEntryFor3gpp illegalOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEntryFor3gpp_or_illegalPlmns : Apart illegalEntryFor3gpp illegalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEntryFor3gpp_or_illegalSnpns : Apart illegalEntryFor3gpp illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalEntryFor3gpp_or_illegalStatus : Apart illegalEntryFor3gpp illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem illegalEntryFor3gpp_or_illegalUsim : Apart illegalEntryFor3gpp illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem illegalEntryFor3gpp_or_illegalUsimInSnpn : Apart illegalEntryFor3gpp illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem illegalNoSupi_or_illegalNonEps : Apart illegalNoSupi illegalNonEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem illegalNoSupi_or_illegalOnboarding : Apart illegalNoSupi illegalOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem illegalNoSupi_or_illegalOtherAccess : Apart illegalNoSupi illegalOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem illegalNoSupi_or_illegalPlmns : Apart illegalNoSupi illegalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem illegalNoSupi_or_illegalSnpns : Apart illegalNoSupi illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem illegalNoSupi_or_illegalStatus : Apart illegalNoSupi illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem illegalNoSupi_or_illegalUsim : Apart illegalNoSupi illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem illegalNoSupi_or_illegalUsimInSnpn : Apart illegalNoSupi illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem illegalNonEps_or_illegalOnboarding : Apart illegalNonEps illegalOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalNonEps_or_illegalOtherAccess : Apart illegalNonEps illegalOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalNonEps_or_illegalPlmns : Apart illegalNonEps illegalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalNonEps_or_illegalSnpns : Apart illegalNonEps illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalNonEps_or_illegalStatus : Apart illegalNonEps illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem illegalNonEps_or_illegalUsim : Apart illegalNonEps illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem illegalNonEps_or_illegalUsimInSnpn : Apart illegalNonEps illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalOnboarding_or_illegalOtherAccess : Apart illegalOnboarding illegalOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalOnboarding_or_illegalPlmns : Apart illegalOnboarding illegalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalOnboarding_or_illegalSnpns : Apart illegalOnboarding illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalOnboarding_or_illegalStatus : Apart illegalOnboarding illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem illegalOnboarding_or_illegalUsim : Apart illegalOnboarding illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem illegalOnboarding_or_illegalUsimInSnpn : Apart illegalOnboarding illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalOtherAccess_or_illegalPlmns : Apart illegalOtherAccess illegalPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalOtherAccess_or_illegalSnpns : Apart illegalOtherAccess illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalOtherAccess_or_illegalStatus : Apart illegalOtherAccess illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem illegalOtherAccess_or_illegalUsim : Apart illegalOtherAccess illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem illegalOtherAccess_or_illegalUsimInSnpn : Apart illegalOtherAccess illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalPlmns_or_illegalSnpns : Apart illegalPlmns illegalSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalPlmns_or_illegalStatus : Apart illegalPlmns illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem illegalPlmns_or_illegalUsim : Apart illegalPlmns illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem illegalPlmns_or_illegalUsimInSnpn : Apart illegalPlmns illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalSnpns_or_illegalStatus : Apart illegalSnpns illegalStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem illegalSnpns_or_illegalUsim : Apart illegalSnpns illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem illegalSnpns_or_illegalUsimInSnpn : Apart illegalSnpns illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem illegalStatus_or_illegalUsim : Apart illegalStatus illegalUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem illegalStatus_or_illegalUsimInSnpn : Apart illegalStatus illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem illegalUsim_or_illegalUsimInSnpn : Apart illegalUsim illegalUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
def includesContainer_with_indicatesSwitchOff : Agree includesContainer indicatesSwitchOff := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true)], reason := usimRemoval, switchOff := true, container := true }, by decide +kernel⟩
def includesContainer_with_indicatesWantedAccess : Agree includesContainer indicatesWantedAccess := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (wanted .gpp, true), (wanted .non, false)], container := true }, by decide +kernel⟩
def includesContainer_with_leavesBothInSamePlmn : Agree includesContainer leavesBothInSamePlmn := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], container := true }, by decide +kernel⟩
def includesContainer_with_leavesWhereRegistered : Agree includesContainer leavesWhereRegistered := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (registered .gpp, true)], container := true }, by decide +kernel⟩
def includesContainer_with_mayTellUnavailability : Agree includesContainer mayTellUnavailability := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [0])], container := true }, by decide +kernel⟩
def includesContainer_with_noSwitchOffOtherwise : Agree includesContainer noSwitchOffOtherwise := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true)], reason := otherReason, container := true }, by decide +kernel⟩
def includesContainer_with_tellsUnavailability : Agree includesContainer tellsUnavailability := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [8, 0, 1, 0])], container := true }, by decide +kernel⟩
def includesContainer_with_unavailabilityOnlyThen : Agree includesContainer unavailabilityOnlyThen := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true)], reason := unavailability, ies := [(0x3c, [0])], container := true }, by decide +kernel⟩
def includesContainer_with_unavailabilityOver3gpp : Agree includesContainer unavailabilityOver3gpp := ⟨{ facts := [(connected .gpp, false), (needsNonCleartext, true), (canStoreContexts, false)], reason := unavailability, container := true }, by decide +kernel⟩
def indicatesReregistration_with_listsForbiddenTais : Agree indicatesReregistration listsForbiddenTais := ⟨{ facts := [(reregistrationNeeded, true)], reason := satelliteTaisForbidden, reregister := true, ies := [(0x1d, [])] }, by decide +kernel⟩
def indicatesReregistration_with_mayAssignWaitRange : Agree indicatesReregistration mayAssignWaitRange := ⟨{ facts := [(reregistrationNeeded, true), (hasNewWaitRange, true)], reregister := true, ies := [(0x2c, [])] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveBackOff : Agree indicatesReregistration mayGiveBackOff := ⟨{ facts := [(reregistrationNeeded, true), (supportsExtendedRejectedNssai, true)], reason := sliceAdmission, reregister := true, cause := some 62, extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveCagList : Agree indicatesReregistration mayGiveCagList := ⟨{ facts := [(reregistrationNeeded, true), (hasNewCagList, true)], reregister := true, ies := [(0x75, [])] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveCause : Agree indicatesReregistration mayGiveCause := ⟨{ facts := [(reregistrationNeeded, true)], reregister := true, cause := some 7 }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveExtendedCagList : Agree indicatesReregistration mayGiveExtendedCagList := ⟨{ facts := [(reregistrationNeeded, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reregister := true, ies := [(0x71, [])] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveExtendedRejected : Agree indicatesReregistration mayGiveExtendedRejected := ⟨{ facts := [(reregistrationNeeded, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reregister := true, ies := [(0x68, [])] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveLowerBound : Agree indicatesReregistration mayGiveLowerBound := ⟨{ facts := [(reregistrationNeeded, true)], reregister := true, cause := some 78, ies := [(0x3a, [33])] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveRejected : Agree indicatesReregistration mayGiveRejected := ⟨{ facts := [(reregistrationNeeded, true), (rejectsSlices, true)], reregister := true, ies := [(0x6d, [])] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveT3346 : Agree indicatesReregistration mayGiveT3346 := ⟨{ facts := [(reregistrationNeeded, true), (congestionControl, true)], reregister := true, ies := [(0x5f, [])] }, by decide +kernel⟩
def indicatesReregistration_with_mayGiveWaitRange : Agree indicatesReregistration mayGiveWaitRange := ⟨{ facts := [(reregistrationNeeded, true), (supportsMint, true)], reason := disasterOver, reregister := true, ies := [(0x2c, [1, 2])] }, by decide +kernel⟩
def indicatesReregistration_with_mbsrLeaves : Agree indicatesReregistration mbsrLeaves := ⟨{ facts := [(reregistrationNeeded, false), (allowedAsUe, false)], reason := mbsrNoLonger }, by decide +kernel⟩
def indicatesReregistration_with_mbsrReturns : Agree indicatesReregistration mbsrReturns := ⟨{ facts := [(reregistrationNeeded, true)], reason := mbsrNow, reregister := true }, by decide +kernel⟩
def indicatesReregistration_with_mbsrStaysAsUe : Agree indicatesReregistration mbsrStaysAsUe := ⟨{ facts := [(reregistrationNeeded, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true }, by decide +kernel⟩
def indicatesReregistration_with_networkBothInSamePlmn : Agree indicatesReregistration networkBothInSamePlmn := ⟨{ facts := [(reregistrationNeeded, true), (samePlmnOnBoth, true)], reregister := true, accesses := [.gpp, .non] }, by decide +kernel⟩
def indicatesReregistration_with_networkIndicatesWantedAccess : Agree indicatesReregistration networkIndicatesWantedAccess := ⟨{ facts := [(reregistrationNeeded, true), (wanted .gpp, true), (wanted .non, false)], reregister := true }, by decide +kernel⟩
def indicatesReregistration_with_networkWhereRegistered : Agree indicatesReregistration networkWhereRegistered := ⟨{ facts := [(reregistrationNeeded, true), (registered .gpp, true)], reregister := true }, by decide +kernel⟩
def indicatesReregistration_with_onlyGiveExtendedCagList : Agree indicatesReregistration onlyGiveExtendedCagList := ⟨{ facts := [(reregistrationNeeded, true), (supportsExtendedCagList, true)], reregister := true, ies := [(0x71, [])] }, by decide +kernel⟩
def indicatesReregistration_with_onlyGiveExtendedRejected : Agree indicatesReregistration onlyGiveExtendedRejected := ⟨{ facts := [(reregistrationNeeded, true), (supportsExtendedRejectedNssai, true)], reregister := true, ies := [(0x68, [])] }, by decide +kernel⟩
def indicatesReregistration_with_onlyGiveT3346 : Agree indicatesReregistration onlyGiveT3346 := ⟨{ facts := [(reregistrationNeeded, true), (congestionControl, true)], reregister := true, ies := [(0x5f, [])] }, by decide +kernel⟩
def indicatesReregistration_with_otherCauseWithoutCag : Agree indicatesReregistration otherCauseWithoutCag := ⟨{ facts := [(reregistrationNeeded, true), (supportsCag, false)], reason := cagRestrictions, reregister := true, cause := some 7 }, by decide +kernel⟩
def indicatesReregistration_with_providesMapped : Agree indicatesReregistration providesMapped := ⟨{ facts := [(reregistrationNeeded, true), (mappedRequired, true)], reregister := true, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def indicatesReregistration_with_regionalTaisViaSatellite : Agree indicatesReregistration regionalTaisViaSatellite := ⟨{ facts := [(reregistrationNeeded, true), (satelliteAccess, true)], reregister := true, ies := [(0x1e, [])] }, by decide +kernel⟩
def indicatesReregistration_with_rejectedForNssaa : Agree indicatesReregistration rejectedForNssaa := ⟨{ facts := [(reregistrationNeeded, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, reregister := true, cause := some 62, ies := [(0x6d, [])] }, by decide +kernel⟩
def indicatesReregistration_with_roamingTaisViaSatellite : Agree indicatesReregistration roamingTaisViaSatellite := ⟨{ facts := [(reregistrationNeeded, true), (satelliteAccess, true)], reregister := true, ies := [(0x1d, [])] }, by decide +kernel⟩
def indicatesReregistration_with_updatesUtilization : Agree indicatesReregistration updatesUtilization := ⟨{ facts := [(reregistrationNeeded, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, reregister := true, cause := some 15, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def indicatesReregistration_with_updatesUtilizationBySatellite : Agree indicatesReregistration updatesUtilizationBySatellite := ⟨{ facts := [(reregistrationNeeded, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, reregister := true, cause := some 15, ies := [(0x63, [0, 32])] }, by decide +kernel⟩
def indicatesReregistration_with_utilizationRestricts : Agree indicatesReregistration utilizationRestricts := ⟨{ facts := [(reregistrationNeeded, true)], reregister := true, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def indicatesSwitchOff_with_indicatesWantedAccess : Agree indicatesSwitchOff indicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := usimRemoval, switchOff := true }, by decide +kernel⟩
def indicatesSwitchOff_with_leavesBothInSamePlmn : Agree indicatesSwitchOff leavesBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], reason := usimRemoval, switchOff := true, accesses := [.gpp, .non] }, by decide +kernel⟩
def indicatesSwitchOff_with_leavesWhereRegistered : Agree indicatesSwitchOff leavesWhereRegistered := ⟨{ facts := [(registered .gpp, true)], reason := usimRemoval, switchOff := true }, by decide +kernel⟩
theorem indicatesSwitchOff_or_mayTellUnavailability : Apart indicatesSwitchOff mayTellUnavailability := ⟨fun x h k => by simp_all [switchOff, usimRemoval, unavailability]⟩
theorem indicatesSwitchOff_or_noSwitchOffOtherwise : Apart indicatesSwitchOff noSwitchOffOtherwise := ⟨fun x h k => by grind⟩
theorem indicatesSwitchOff_or_tellsUnavailability : Apart indicatesSwitchOff tellsUnavailability := ⟨fun x h k => by simp_all [switchOff, usimRemoval, unavailability]⟩
theorem indicatesSwitchOff_or_unavailabilityOver3gpp : Apart indicatesSwitchOff unavailabilityOver3gpp := ⟨fun x h k => by simp_all [switchOff, usimRemoval, unavailability]⟩
def indicatesWantedAccess_with_leavesBothInSamePlmn : Agree indicatesWantedAccess leavesBothInSamePlmn := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (samePlmnOnBoth, false)] }, by decide +kernel⟩
def indicatesWantedAccess_with_leavesWhereRegistered : Agree indicatesWantedAccess leavesWhereRegistered := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (registered .gpp, true)] }, by decide +kernel⟩
def indicatesWantedAccess_with_mayTellUnavailability : Agree indicatesWantedAccess mayTellUnavailability := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [0])] }, by decide +kernel⟩
def indicatesWantedAccess_with_noSwitchOffOtherwise : Agree indicatesWantedAccess noSwitchOffOtherwise := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := otherReason }, by decide +kernel⟩
def indicatesWantedAccess_with_tellsUnavailability : Agree indicatesWantedAccess tellsUnavailability := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [8, 0, 1, 0])] }, by decide +kernel⟩
def indicatesWantedAccess_with_unavailabilityOnlyThen : Agree indicatesWantedAccess unavailabilityOnlyThen := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := unavailability, ies := [(0x3c, [0])] }, by decide +kernel⟩
def indicatesWantedAccess_with_unavailabilityOver3gpp : Agree indicatesWantedAccess unavailabilityOver3gpp := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (canStoreContexts, false)], reason := unavailability }, by decide +kernel⟩
def informsOfReregistration_with_informsUe : Agree informsOfReregistration informsUe := ⟨{ facts := [(reregistrationNeeded, true), (registered .gpp, true), (toBeInformed, true)], deed := comesToSend networkRequestName, done := true }, by decide +kernel⟩
theorem informsOfReregistration_or_releasesOthersInEmergency : Apart informsOfReregistration releasesOthersInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem informsOfReregistration_or_sparesEmergencySession : Apart informsOfReregistration sparesEmergencySession := ⟨fun x h k => by simp_all⟩
theorem informsUe_or_releasesOthersInEmergency : Apart informsUe releasesOthersInEmergency := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem informsUe_or_sparesEmergencySession : Apart informsUe sparesEmergencySession := ⟨fun x h k => by simp_all⟩
theorem initiatesForTheRest_or_marksInactive3gpp : Apart initiatesForTheRest marksInactive3gpp := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2⟩
theorem initiatesForTheRest_or_marksInactiveNon3gpp : Apart initiatesForTheRest marksInactiveNon3gpp := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2⟩
theorem initiatesForTheRest_or_no76WithoutCag : Apart initiatesForTheRest no76WithoutCag := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2.2.2⟩
theorem initiatesForTheRest_or_noAcceptForSwitchOff : Apart initiatesForTheRest noAcceptForSwitchOff := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2⟩
theorem initiatesForTheRest_or_switchOffCompletesAtReceipt : Apart initiatesForTheRest switchOffCompletesAtReceipt := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2⟩
theorem initiatesForTheRest_or_ueOneCompleted : Apart initiatesForTheRest ueOneCompleted := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(comesToSend networkRequestName).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2.2.2⟩
theorem keepsN1AfterDeregistration_or_noDetachAcceptOtherwise : Apart keepsN1AfterDeregistration noDetachAcceptOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem keepsN1AfterDeregistration_or_nullOver3gpp : Apart keepsN1AfterDeregistration nullOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem keepsN1AfterDeregistration_or_nullOverNon3gpp : Apart keepsN1AfterDeregistration nullOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem keepsN1AfterDeregistration_or_proceedsAsDetachAccept : Apart keepsN1AfterDeregistration proceedsAsDetachAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
def leavesBothInSamePlmn_with_leavesWhereRegistered : Agree leavesBothInSamePlmn leavesWhereRegistered := ⟨{ facts := [(samePlmnOnBoth, true), (registered .gpp, true), (registered .non, true), (causeProvided, true), (wanted .gpp, true), (wanted .non, false)], accesses := [.gpp, .non] }, by decide +kernel⟩
def leavesBothInSamePlmn_with_mayTellUnavailability : Agree leavesBothInSamePlmn mayTellUnavailability := ⟨{ facts := [(samePlmnOnBoth, true), (discontinuousCoverage, false)], reason := unavailability, accesses := [.gpp, .non], ies := [(0x3c, [0])] }, by decide +kernel⟩
def leavesBothInSamePlmn_with_noSwitchOffOtherwise : Agree leavesBothInSamePlmn noSwitchOffOtherwise := ⟨{ facts := [(samePlmnOnBoth, true)], reason := otherReason, accesses := [.gpp, .non] }, by decide +kernel⟩
def leavesBothInSamePlmn_with_tellsUnavailability : Agree leavesBothInSamePlmn tellsUnavailability := ⟨{ facts := [(samePlmnOnBoth, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, accesses := [.gpp, .non], ies := [(0x3c, [8, 0, 1, 0])] }, by decide +kernel⟩
def leavesBothInSamePlmn_with_unavailabilityOnlyThen : Agree leavesBothInSamePlmn unavailabilityOnlyThen := ⟨{ facts := [(samePlmnOnBoth, true)], reason := unavailability, accesses := [.gpp, .non], ies := [(0x3c, [0])] }, by decide +kernel⟩
def leavesBothInSamePlmn_with_unavailabilityOver3gpp : Agree leavesBothInSamePlmn unavailabilityOver3gpp := ⟨{ facts := [(samePlmnOnBoth, true), (canStoreContexts, false)], reason := unavailability, accesses := [.gpp, .non] }, by decide +kernel⟩
theorem leavesDisasterRoaming_or_leavesForSteering : Apart leavesDisasterRoaming leavesForSteering := ⟨fun x h k => by simp_all [steering, registeredElsewhere]⟩
theorem leavesDisasterRoaming_or_leavesOnboarding : Apart leavesDisasterRoaming leavesOnboarding := ⟨fun x h k => by simp_all [registeredElsewhere, subscriberDataConfigured]⟩
theorem leavesDisasterRoaming_or_leavesWhenDisasterRoamingDisabled : Apart leavesDisasterRoaming leavesWhenDisasterRoamingDisabled := ⟨fun x h k => by simp_all [disasterRoamingDisabled, registeredElsewhere]⟩
def leavesDisasterRoaming_with_mayDeregisterDuringT3346 : Agree leavesDisasterRoaming mayDeregisterDuringT3346 := ⟨{ facts := [(registeredForDisasterRoaming, true), (registered .gpp, true), (runs t3346, true)], reason := registeredElsewhere, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem leavesDisasterRoaming_or_mayRegainNormalServices : Apart leavesDisasterRoaming mayRegainNormalServices := ⟨fun x h k => by simp_all [registeredElsewhere, emergencyOver]⟩
theorem leavesForSteering_or_leavesOnboarding : Apart leavesForSteering leavesOnboarding := ⟨fun x h k => by simp_all [steering, subscriberDataConfigured]⟩
theorem leavesForSteering_or_leavesWhenDisasterRoamingDisabled : Apart leavesForSteering leavesWhenDisasterRoamingDisabled := ⟨fun x h k => by simp_all [steering, disasterRoamingDisabled]⟩
def leavesForSteering_with_mayDeregisterDuringT3346 : Agree leavesForSteering mayDeregisterDuringT3346 := ⟨{ facts := [(annexCConditions, true), (connected .gpp, true), (runs t3346, true), (registered .gpp, true)], reason := steering, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem leavesForSteering_or_mayRegainNormalServices : Apart leavesForSteering mayRegainNormalServices := ⟨fun x h k => by simp_all [steering, emergencyOver]⟩
theorem leavesOnboarding_or_leavesWhenDisasterRoamingDisabled : Apart leavesOnboarding leavesWhenDisasterRoamingDisabled := ⟨fun x h k => by simp_all [disasterRoamingDisabled, subscriberDataConfigured]⟩
def leavesOnboarding_with_mayDeregisterDuringT3346 : Agree leavesOnboarding mayDeregisterDuringT3346 := ⟨{ facts := [(registeredForOnboarding, true), (runs t3346, true), (registered .gpp, true)], reason := subscriberDataConfigured, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem leavesOnboarding_or_mayRegainNormalServices : Apart leavesOnboarding mayRegainNormalServices := ⟨fun x h k => by simp_all [emergencyOver, subscriberDataConfigured]⟩
def leavesWhenDisasterRoamingDisabled_with_mayDeregisterDuringT3346 : Agree leavesWhenDisasterRoamingDisabled mayDeregisterDuringT3346 := ⟨{ facts := [(registeredForDisasterRoaming, true), (runs t3346, true), (registered .gpp, true)], reason := disasterRoamingDisabled, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
theorem leavesWhenDisasterRoamingDisabled_or_mayRegainNormalServices : Apart leavesWhenDisasterRoamingDisabled mayRegainNormalServices := ⟨fun x h k => by simp_all [disasterRoamingDisabled, emergencyOver]⟩
def leavesWhereRegistered_with_mayTellUnavailability : Agree leavesWhereRegistered mayTellUnavailability := ⟨{ facts := [(registered .gpp, true), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [0])] }, by decide +kernel⟩
def leavesWhereRegistered_with_noSwitchOffOtherwise : Agree leavesWhereRegistered noSwitchOffOtherwise := ⟨{ facts := [(registered .gpp, true)], reason := otherReason }, by decide +kernel⟩
def leavesWhereRegistered_with_tellsUnavailability : Agree leavesWhereRegistered tellsUnavailability := ⟨{ facts := [(registered .gpp, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [8, 0, 1, 0])] }, by decide +kernel⟩
def leavesWhereRegistered_with_unavailabilityOnlyThen : Agree leavesWhereRegistered unavailabilityOnlyThen := ⟨{ facts := [(registered .gpp, true)], reason := unavailability, ies := [(0x3c, [0])] }, by decide +kernel⟩
def leavesWhereRegistered_with_unavailabilityOver3gpp : Agree leavesWhereRegistered unavailabilityOver3gpp := ⟨{ facts := [(registered .gpp, true), (canStoreContexts, false)], reason := unavailability }, by decide +kernel⟩
def listsForbiddenTais_with_mayAssignWaitRange : Agree listsForbiddenTais mayAssignWaitRange := ⟨{ facts := [(hasNewWaitRange, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x2c, [])] }, by decide +kernel⟩
theorem listsForbiddenTais_or_mayGiveBackOff : Apart listsForbiddenTais mayGiveBackOff := ⟨fun x h k => by simp_all [sliceAdmission, satelliteTaisForbidden]⟩
def listsForbiddenTais_with_mayGiveCagList : Agree listsForbiddenTais mayGiveCagList := ⟨{ facts := [(hasNewCagList, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x75, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_mayGiveCause : Agree listsForbiddenTais mayGiveCause := ⟨{ facts := [], reason := satelliteTaisForbidden, cause := some 7, ies := [(0x1d, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_mayGiveExtendedCagList : Agree listsForbiddenTais mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x71, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_mayGiveExtendedRejected : Agree listsForbiddenTais mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x68, [])] }, by decide +kernel⟩
theorem listsForbiddenTais_or_mayGiveLowerBound : Apart listsForbiddenTais mayGiveLowerBound := ⟨fun x h k => by simp_all [locationNotAllowed, satelliteTaisForbidden, otherNetworkReason]⟩
def listsForbiddenTais_with_mayGiveRejected : Agree listsForbiddenTais mayGiveRejected := ⟨{ facts := [(rejectsSlices, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x6d, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_mayGiveT3346 : Agree listsForbiddenTais mayGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x5f, [])] }, by decide +kernel⟩
theorem listsForbiddenTais_or_mayGiveWaitRange : Apart listsForbiddenTais mayGiveWaitRange := ⟨fun x h k => by simp_all [disasterOver, satelliteTaisForbidden]⟩
theorem listsForbiddenTais_or_mbsrLeaves : Apart listsForbiddenTais mbsrLeaves := ⟨fun x h k => by simp_all [satelliteTaisForbidden, mbsrNoLonger]⟩
theorem listsForbiddenTais_or_mbsrReturns : Apart listsForbiddenTais mbsrReturns := ⟨fun x h k => by simp_all [satelliteTaisForbidden, mbsrNow]⟩
theorem listsForbiddenTais_or_mbsrStaysAsUe : Apart listsForbiddenTais mbsrStaysAsUe := ⟨fun x h k => by simp_all [satelliteTaisForbidden, mbsrNoLonger]⟩
def listsForbiddenTais_with_networkBothInSamePlmn : Agree listsForbiddenTais networkBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], reason := satelliteTaisForbidden, accesses := [.gpp, .non], ies := [(0x1d, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_networkIndicatesWantedAccess : Agree listsForbiddenTais networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := satelliteTaisForbidden, ies := [(0x1d, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_networkWhereRegistered : Agree listsForbiddenTais networkWhereRegistered := ⟨{ facts := [(registered .gpp, true)], reason := satelliteTaisForbidden, ies := [(0x1d, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_onlyGiveExtendedCagList : Agree listsForbiddenTais onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x71, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_onlyGiveExtendedRejected : Agree listsForbiddenTais onlyGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x68, [])] }, by decide +kernel⟩
def listsForbiddenTais_with_onlyGiveT3346 : Agree listsForbiddenTais onlyGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x5f, [])] }, by decide +kernel⟩
theorem listsForbiddenTais_or_otherCauseWithoutCag : Apart listsForbiddenTais otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, satelliteTaisForbidden]⟩
def listsForbiddenTais_with_providesMapped : Agree listsForbiddenTais providesMapped := ⟨{ facts := [(mappedRequired, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def listsForbiddenTais_with_regionalTaisViaSatellite : Agree listsForbiddenTais regionalTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x1e, [])] }, by decide +kernel⟩
theorem listsForbiddenTais_or_rejectedForNssaa : Apart listsForbiddenTais rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, satelliteTaisForbidden]⟩
def listsForbiddenTais_with_roamingTaisViaSatellite : Agree listsForbiddenTais roamingTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := satelliteTaisForbidden, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem listsForbiddenTais_or_updatesUtilization : Apart listsForbiddenTais updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, satelliteTaisForbidden]⟩
theorem listsForbiddenTais_or_updatesUtilizationBySatellite : Apart listsForbiddenTais updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, satelliteTaisForbidden]⟩
def listsForbiddenTais_with_utilizationRestricts : Agree listsForbiddenTais utilizationRestricts := ⟨{ facts := [], reason := satelliteTaisForbidden, ies := [(0x1d, []), (0x63, [0, 8])] }, by decide +kernel⟩
theorem marksInactive3gpp_or_marksInactiveNon3gpp : Apart marksInactive3gpp marksInactiveNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem marksInactive3gpp_or_no76WithoutCag : Apart marksInactive3gpp no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem marksInactive3gpp_or_noAcceptForSwitchOff : Apart marksInactive3gpp noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem marksInactive3gpp_or_switchOffCompletesAtReceipt : Apart marksInactive3gpp switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem marksInactive3gpp_or_ueOneCompleted : Apart marksInactive3gpp ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem marksInactiveNon3gpp_or_no76WithoutCag : Apart marksInactiveNon3gpp no76WithoutCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem marksInactiveNon3gpp_or_noAcceptForSwitchOff : Apart marksInactiveNon3gpp noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem marksInactiveNon3gpp_or_switchOffCompletesAtReceipt : Apart marksInactiveNon3gpp switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem marksInactiveNon3gpp_or_ueOneCompleted : Apart marksInactiveNon3gpp ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
def mayAssignWaitRange_with_mayGiveBackOff : Agree mayAssignWaitRange mayGiveBackOff := ⟨{ facts := [(hasNewWaitRange, true), (supportsExtendedRejectedNssai, true)], reason := sliceAdmission, cause := some 62, ies := [(0x2c, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveCagList : Agree mayAssignWaitRange mayGiveCagList := ⟨{ facts := [(hasNewWaitRange, true), (hasNewCagList, true)], ies := [(0x2c, []), (0x75, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveCause : Agree mayAssignWaitRange mayGiveCause := ⟨{ facts := [(hasNewWaitRange, true)], cause := some 7, ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveExtendedCagList : Agree mayAssignWaitRange mayGiveExtendedCagList := ⟨{ facts := [(hasNewWaitRange, true), (supportsExtendedCagList, true), (hasNewCagList, true)], ies := [(0x2c, []), (0x71, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveExtendedRejected : Agree mayAssignWaitRange mayGiveExtendedRejected := ⟨{ facts := [(hasNewWaitRange, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], ies := [(0x2c, []), (0x68, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveLowerBound : Agree mayAssignWaitRange mayGiveLowerBound := ⟨{ facts := [(hasNewWaitRange, true)], cause := some 78, ies := [(0x2c, []), (0x3a, [33])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveRejected : Agree mayAssignWaitRange mayGiveRejected := ⟨{ facts := [(hasNewWaitRange, true), (rejectsSlices, true)], ies := [(0x2c, []), (0x6d, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveT3346 : Agree mayAssignWaitRange mayGiveT3346 := ⟨{ facts := [(hasNewWaitRange, true), (congestionControl, true)], ies := [(0x2c, []), (0x5f, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mayGiveWaitRange : Agree mayAssignWaitRange mayGiveWaitRange := ⟨{ facts := [(hasNewWaitRange, true), (supportsMint, true)], reason := disasterOver, ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mbsrLeaves : Agree mayAssignWaitRange mbsrLeaves := ⟨{ facts := [(hasNewWaitRange, true), (allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mbsrReturns : Agree mayAssignWaitRange mbsrReturns := ⟨{ facts := [(hasNewWaitRange, true)], reason := mbsrNow, reregister := true, ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_mbsrStaysAsUe : Agree mayAssignWaitRange mbsrStaysAsUe := ⟨{ facts := [(hasNewWaitRange, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_networkBothInSamePlmn : Agree mayAssignWaitRange networkBothInSamePlmn := ⟨{ facts := [(hasNewWaitRange, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_networkIndicatesWantedAccess : Agree mayAssignWaitRange networkIndicatesWantedAccess := ⟨{ facts := [(hasNewWaitRange, true), (wanted .gpp, true), (wanted .non, false)], ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_networkWhereRegistered : Agree mayAssignWaitRange networkWhereRegistered := ⟨{ facts := [(hasNewWaitRange, true), (registered .gpp, true)], ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_onlyGiveExtendedCagList : Agree mayAssignWaitRange onlyGiveExtendedCagList := ⟨{ facts := [(hasNewWaitRange, true), (supportsExtendedCagList, true)], ies := [(0x2c, []), (0x71, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_onlyGiveExtendedRejected : Agree mayAssignWaitRange onlyGiveExtendedRejected := ⟨{ facts := [(hasNewWaitRange, true), (supportsExtendedRejectedNssai, true)], ies := [(0x2c, []), (0x68, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_onlyGiveT3346 : Agree mayAssignWaitRange onlyGiveT3346 := ⟨{ facts := [(hasNewWaitRange, true), (congestionControl, true)], ies := [(0x2c, []), (0x5f, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_otherCauseWithoutCag : Agree mayAssignWaitRange otherCauseWithoutCag := ⟨{ facts := [(hasNewWaitRange, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x2c, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_providesMapped : Agree mayAssignWaitRange providesMapped := ⟨{ facts := [(hasNewWaitRange, true), (mappedRequired, true)], ies := [(0x2c, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayAssignWaitRange_with_regionalTaisViaSatellite : Agree mayAssignWaitRange regionalTaisViaSatellite := ⟨{ facts := [(hasNewWaitRange, true), (satelliteAccess, true)], ies := [(0x2c, []), (0x1e, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_rejectedForNssaa : Agree mayAssignWaitRange rejectedForNssaa := ⟨{ facts := [(hasNewWaitRange, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x2c, []), (0x6d, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_roamingTaisViaSatellite : Agree mayAssignWaitRange roamingTaisViaSatellite := ⟨{ facts := [(hasNewWaitRange, true), (satelliteAccess, true)], ies := [(0x2c, []), (0x1d, [])] }, by decide +kernel⟩
def mayAssignWaitRange_with_updatesUtilization : Agree mayAssignWaitRange updatesUtilization := ⟨{ facts := [(hasNewWaitRange, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x2c, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayAssignWaitRange_with_updatesUtilizationBySatellite : Agree mayAssignWaitRange updatesUtilizationBySatellite := ⟨{ facts := [(hasNewWaitRange, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x2c, []), (0x63, [0, 32])] }, by decide +kernel⟩
def mayAssignWaitRange_with_utilizationRestricts : Agree mayAssignWaitRange utilizationRestricts := ⟨{ facts := [(hasNewWaitRange, true)], ies := [(0x2c, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayDeregisterDuringT3346_with_mayRegainNormalServices : Agree mayDeregisterDuringT3346 mayRegainNormalServices := ⟨{ facts := [(runs t3346, true), (registered .gpp, true), (registeredForEmergency, true), (inSuitableCell, true)], reason := emergencyOver, deed := comesToSend ueRequestName, done := true }, by decide +kernel⟩
def mayGiveBackOff_with_mayGiveCagList : Agree mayGiveBackOff mayGiveCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (hasNewCagList, true)], reason := sliceAdmission, cause := some 62, ies := [(0x75, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_mayGiveExtendedCagList : Agree mayGiveBackOff mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsExtendedCagList, true), (hasNewCagList, true)], reason := sliceAdmission, cause := some 62, ies := [(0x71, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_mayGiveExtendedRejected : Agree mayGiveBackOff mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := sliceAdmission, cause := some 62, ies := [(0x68, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
theorem mayGiveBackOff_or_mayGiveLowerBound : Apart mayGiveBackOff mayGiveLowerBound := ⟨fun x h k => by simp_all [sliceAdmission, locationNotAllowed, otherNetworkReason]⟩
def mayGiveBackOff_with_mayGiveRejected : Agree mayGiveBackOff mayGiveRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := sliceAdmission, cause := some 62, ies := [(0x6d, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_mayGiveT3346 : Agree mayGiveBackOff mayGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (congestionControl, true)], reason := sliceAdmission, cause := some 62, ies := [(0x5f, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
theorem mayGiveBackOff_or_mayGiveWaitRange : Apart mayGiveBackOff mayGiveWaitRange := ⟨fun x h k => by simp_all [sliceAdmission, disasterOver]⟩
theorem mayGiveBackOff_or_mbsrLeaves : Apart mayGiveBackOff mbsrLeaves := ⟨fun x h k => by simp_all [sliceAdmission, mbsrNoLonger]⟩
theorem mayGiveBackOff_or_mbsrReturns : Apart mayGiveBackOff mbsrReturns := ⟨fun x h k => by simp_all [sliceAdmission, mbsrNow]⟩
theorem mayGiveBackOff_or_mbsrStaysAsUe : Apart mayGiveBackOff mbsrStaysAsUe := ⟨fun x h k => by simp_all [sliceAdmission, mbsrNoLonger]⟩
def mayGiveBackOff_with_networkBothInSamePlmn : Agree mayGiveBackOff networkBothInSamePlmn := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (samePlmnOnBoth, true)], reason := sliceAdmission, accesses := [.gpp, .non], cause := some 62, extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_networkIndicatesWantedAccess : Agree mayGiveBackOff networkIndicatesWantedAccess := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (wanted .gpp, true), (wanted .non, false)], reason := sliceAdmission, cause := some 62, extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_networkWhereRegistered : Agree mayGiveBackOff networkWhereRegistered := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (registered .gpp, true)], reason := sliceAdmission, cause := some 62, extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_onlyGiveExtendedCagList : Agree mayGiveBackOff onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsExtendedCagList, true)], reason := sliceAdmission, cause := some 62, ies := [(0x71, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_onlyGiveT3346 : Agree mayGiveBackOff onlyGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (congestionControl, true)], reason := sliceAdmission, cause := some 62, ies := [(0x5f, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
theorem mayGiveBackOff_or_otherCauseWithoutCag : Apart mayGiveBackOff otherCauseWithoutCag := ⟨fun x h k => by simp_all [sliceAdmission, cagRestrictions]⟩
def mayGiveBackOff_with_providesMapped : Agree mayGiveBackOff providesMapped := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (mappedRequired, true)], reason := sliceAdmission, cause := some 62, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveBackOff_with_regionalTaisViaSatellite : Agree mayGiveBackOff regionalTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], reason := sliceAdmission, cause := some 62, ies := [(0x1e, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
theorem mayGiveBackOff_or_rejectedForNssaa : Apart mayGiveBackOff rejectedForNssaa := ⟨fun x h k => by grind⟩
def mayGiveBackOff_with_roamingTaisViaSatellite : Agree mayGiveBackOff roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], reason := sliceAdmission, cause := some 62, ies := [(0x1d, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
theorem mayGiveBackOff_or_updatesUtilization : Apart mayGiveBackOff updatesUtilization := ⟨fun x h k => by simp_all [sliceAdmission, utilizationUpdate]⟩
theorem mayGiveBackOff_or_updatesUtilizationBySatellite : Apart mayGiveBackOff updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [sliceAdmission, utilizationUpdate]⟩
def mayGiveBackOff_with_utilizationRestricts : Agree mayGiveBackOff utilizationRestricts := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], reason := sliceAdmission, cause := some 62, ies := [(0x63, [0, 8])], extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }, by decide +kernel⟩
def mayGiveCagList_with_mayGiveCause : Agree mayGiveCagList mayGiveCause := ⟨{ facts := [(hasNewCagList, true)], cause := some 7, ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_mayGiveExtendedCagList : Agree mayGiveCagList mayGiveExtendedCagList := ⟨{ facts := [(hasNewCagList, true), (supportsExtendedCagList, true)], ies := [(0x75, []), (0x71, [])] }, by decide +kernel⟩
def mayGiveCagList_with_mayGiveExtendedRejected : Agree mayGiveCagList mayGiveExtendedRejected := ⟨{ facts := [(hasNewCagList, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], ies := [(0x75, []), (0x68, [])] }, by decide +kernel⟩
def mayGiveCagList_with_mayGiveLowerBound : Agree mayGiveCagList mayGiveLowerBound := ⟨{ facts := [(hasNewCagList, true)], cause := some 78, ies := [(0x75, []), (0x3a, [33])] }, by decide +kernel⟩
def mayGiveCagList_with_mayGiveRejected : Agree mayGiveCagList mayGiveRejected := ⟨{ facts := [(hasNewCagList, true), (rejectsSlices, true)], ies := [(0x75, []), (0x6d, [])] }, by decide +kernel⟩
def mayGiveCagList_with_mayGiveT3346 : Agree mayGiveCagList mayGiveT3346 := ⟨{ facts := [(hasNewCagList, true), (congestionControl, true)], ies := [(0x75, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveCagList_with_mayGiveWaitRange : Agree mayGiveCagList mayGiveWaitRange := ⟨{ facts := [(hasNewCagList, true), (supportsMint, true)], reason := disasterOver, ies := [(0x75, []), (0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveCagList_with_mbsrLeaves : Agree mayGiveCagList mbsrLeaves := ⟨{ facts := [(hasNewCagList, true), (allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_mbsrReturns : Agree mayGiveCagList mbsrReturns := ⟨{ facts := [(hasNewCagList, true)], reason := mbsrNow, reregister := true, ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_mbsrStaysAsUe : Agree mayGiveCagList mbsrStaysAsUe := ⟨{ facts := [(hasNewCagList, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_networkBothInSamePlmn : Agree mayGiveCagList networkBothInSamePlmn := ⟨{ facts := [(hasNewCagList, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_networkIndicatesWantedAccess : Agree mayGiveCagList networkIndicatesWantedAccess := ⟨{ facts := [(hasNewCagList, true), (wanted .gpp, true), (wanted .non, false)], ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_networkWhereRegistered : Agree mayGiveCagList networkWhereRegistered := ⟨{ facts := [(hasNewCagList, true), (registered .gpp, true)], ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_onlyGiveExtendedCagList : Agree mayGiveCagList onlyGiveExtendedCagList := ⟨{ facts := [(hasNewCagList, true), (supportsExtendedCagList, true)], ies := [(0x75, []), (0x71, [])] }, by decide +kernel⟩
def mayGiveCagList_with_onlyGiveExtendedRejected : Agree mayGiveCagList onlyGiveExtendedRejected := ⟨{ facts := [(hasNewCagList, true), (supportsExtendedRejectedNssai, true)], ies := [(0x75, []), (0x68, [])] }, by decide +kernel⟩
def mayGiveCagList_with_onlyGiveT3346 : Agree mayGiveCagList onlyGiveT3346 := ⟨{ facts := [(hasNewCagList, true), (congestionControl, true)], ies := [(0x75, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveCagList_with_otherCauseWithoutCag : Agree mayGiveCagList otherCauseWithoutCag := ⟨{ facts := [(hasNewCagList, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x75, [])] }, by decide +kernel⟩
def mayGiveCagList_with_providesMapped : Agree mayGiveCagList providesMapped := ⟨{ facts := [(hasNewCagList, true), (mappedRequired, true)], ies := [(0x75, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveCagList_with_regionalTaisViaSatellite : Agree mayGiveCagList regionalTaisViaSatellite := ⟨{ facts := [(hasNewCagList, true), (satelliteAccess, true)], ies := [(0x75, []), (0x1e, [])] }, by decide +kernel⟩
def mayGiveCagList_with_rejectedForNssaa : Agree mayGiveCagList rejectedForNssaa := ⟨{ facts := [(hasNewCagList, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x75, []), (0x6d, [])] }, by decide +kernel⟩
def mayGiveCagList_with_roamingTaisViaSatellite : Agree mayGiveCagList roamingTaisViaSatellite := ⟨{ facts := [(hasNewCagList, true), (satelliteAccess, true)], ies := [(0x75, []), (0x1d, [])] }, by decide +kernel⟩
def mayGiveCagList_with_updatesUtilization : Agree mayGiveCagList updatesUtilization := ⟨{ facts := [(hasNewCagList, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x75, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveCagList_with_updatesUtilizationBySatellite : Agree mayGiveCagList updatesUtilizationBySatellite := ⟨{ facts := [(hasNewCagList, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x75, []), (0x63, [0, 32])] }, by decide +kernel⟩
def mayGiveCagList_with_utilizationRestricts : Agree mayGiveCagList utilizationRestricts := ⟨{ facts := [(hasNewCagList, true)], ies := [(0x75, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveCause_with_mayGiveExtendedCagList : Agree mayGiveCause mayGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], cause := some 7, ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveCause_with_mayGiveExtendedRejected : Agree mayGiveCause mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], cause := some 7, ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveCause_with_mayGiveRejected : Agree mayGiveCause mayGiveRejected := ⟨{ facts := [(rejectsSlices, true)], cause := some 7, ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveCause_with_mayGiveT3346 : Agree mayGiveCause mayGiveT3346 := ⟨{ facts := [(congestionControl, true)], cause := some 7, ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveCause_with_mayGiveWaitRange : Agree mayGiveCause mayGiveWaitRange := ⟨{ facts := [(supportsMint, true)], reason := disasterOver, cause := some 7, ies := [(0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveCause_with_mbsrLeaves : Agree mayGiveCause mbsrLeaves := ⟨{ facts := [(allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, cause := some 7 }, by decide +kernel⟩
def mayGiveCause_with_mbsrReturns : Agree mayGiveCause mbsrReturns := ⟨{ facts := [], reason := mbsrNow, reregister := true, cause := some 7 }, by decide +kernel⟩
def mayGiveCause_with_mbsrStaysAsUe : Agree mayGiveCause mbsrStaysAsUe := ⟨{ facts := [(allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, cause := some 7 }, by decide +kernel⟩
def mayGiveCause_with_networkBothInSamePlmn : Agree mayGiveCause networkBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], accesses := [.gpp, .non], cause := some 7 }, by decide +kernel⟩
def mayGiveCause_with_networkIndicatesWantedAccess : Agree mayGiveCause networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], cause := some 7 }, by decide +kernel⟩
def mayGiveCause_with_networkWhereRegistered : Agree mayGiveCause networkWhereRegistered := ⟨{ facts := [(registered .gpp, true)], cause := some 7 }, by decide +kernel⟩
def mayGiveCause_with_onlyGiveExtendedCagList : Agree mayGiveCause onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true)], cause := some 7, ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveCause_with_onlyGiveT3346 : Agree mayGiveCause onlyGiveT3346 := ⟨{ facts := [(congestionControl, true)], cause := some 7, ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveCause_with_providesMapped : Agree mayGiveCause providesMapped := ⟨{ facts := [(mappedRequired, true)], cause := some 7, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mayGiveExtendedRejected : Agree mayGiveExtendedCagList mayGiveExtendedRejected := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (supportsExtendedRejectedNssai, true), (rejectsSlices, true)], ies := [(0x71, []), (0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mayGiveLowerBound : Agree mayGiveExtendedCagList mayGiveLowerBound := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], cause := some 78, ies := [(0x71, []), (0x3a, [33])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mayGiveRejected : Agree mayGiveExtendedCagList mayGiveRejected := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (rejectsSlices, true)], ies := [(0x71, []), (0x6d, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mayGiveT3346 : Agree mayGiveExtendedCagList mayGiveT3346 := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (congestionControl, true)], ies := [(0x71, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mayGiveWaitRange : Agree mayGiveExtendedCagList mayGiveWaitRange := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (supportsMint, true)], reason := disasterOver, ies := [(0x71, []), (0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mbsrLeaves : Agree mayGiveExtendedCagList mbsrLeaves := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mbsrReturns : Agree mayGiveExtendedCagList mbsrReturns := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], reason := mbsrNow, reregister := true, ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_mbsrStaysAsUe : Agree mayGiveExtendedCagList mbsrStaysAsUe := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_networkBothInSamePlmn : Agree mayGiveExtendedCagList networkBothInSamePlmn := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_networkIndicatesWantedAccess : Agree mayGiveExtendedCagList networkIndicatesWantedAccess := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (wanted .gpp, true), (wanted .non, false)], ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_networkWhereRegistered : Agree mayGiveExtendedCagList networkWhereRegistered := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (registered .gpp, true)], ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_onlyGiveExtendedRejected : Agree mayGiveExtendedCagList onlyGiveExtendedRejected := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (supportsExtendedRejectedNssai, true)], ies := [(0x71, []), (0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_onlyGiveT3346 : Agree mayGiveExtendedCagList onlyGiveT3346 := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (congestionControl, true)], ies := [(0x71, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_otherCauseWithoutCag : Agree mayGiveExtendedCagList otherCauseWithoutCag := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_providesMapped : Agree mayGiveExtendedCagList providesMapped := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (mappedRequired, true)], ies := [(0x71, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_regionalTaisViaSatellite : Agree mayGiveExtendedCagList regionalTaisViaSatellite := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (satelliteAccess, true)], ies := [(0x71, []), (0x1e, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_rejectedForNssaa : Agree mayGiveExtendedCagList rejectedForNssaa := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x71, []), (0x6d, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_roamingTaisViaSatellite : Agree mayGiveExtendedCagList roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (satelliteAccess, true)], ies := [(0x71, []), (0x1d, [])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_updatesUtilization : Agree mayGiveExtendedCagList updatesUtilization := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x71, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_updatesUtilizationBySatellite : Agree mayGiveExtendedCagList updatesUtilizationBySatellite := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x71, []), (0x63, [0, 32])] }, by decide +kernel⟩
def mayGiveExtendedCagList_with_utilizationRestricts : Agree mayGiveExtendedCagList utilizationRestricts := ⟨{ facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], ies := [(0x71, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_mayGiveLowerBound : Agree mayGiveExtendedRejected mayGiveLowerBound := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], cause := some 78, ies := [(0x68, []), (0x3a, [33])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_mayGiveRejected : Agree mayGiveExtendedRejected mayGiveRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], ies := [(0x68, []), (0x6d, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_mayGiveT3346 : Agree mayGiveExtendedRejected mayGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (congestionControl, true)], ies := [(0x68, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_mayGiveWaitRange : Agree mayGiveExtendedRejected mayGiveWaitRange := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (supportsMint, true)], reason := disasterOver, ies := [(0x68, []), (0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_mbsrLeaves : Agree mayGiveExtendedRejected mbsrLeaves := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_mbsrReturns : Agree mayGiveExtendedRejected mbsrReturns := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], reason := mbsrNow, reregister := true, ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_mbsrStaysAsUe : Agree mayGiveExtendedRejected mbsrStaysAsUe := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_networkBothInSamePlmn : Agree mayGiveExtendedRejected networkBothInSamePlmn := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_networkIndicatesWantedAccess : Agree mayGiveExtendedRejected networkIndicatesWantedAccess := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (wanted .gpp, true), (wanted .non, false)], ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_networkWhereRegistered : Agree mayGiveExtendedRejected networkWhereRegistered := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (registered .gpp, true)], ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_onlyGiveExtendedCagList : Agree mayGiveExtendedRejected onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (supportsExtendedCagList, true)], ies := [(0x68, []), (0x71, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_onlyGiveT3346 : Agree mayGiveExtendedRejected onlyGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (congestionControl, true)], ies := [(0x68, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_otherCauseWithoutCag : Agree mayGiveExtendedRejected otherCauseWithoutCag := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x68, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_providesMapped : Agree mayGiveExtendedRejected providesMapped := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (mappedRequired, true)], ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_regionalTaisViaSatellite : Agree mayGiveExtendedRejected regionalTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (satelliteAccess, true)], ies := [(0x68, []), (0x1e, [])] }, by decide +kernel⟩
theorem mayGiveExtendedRejected_or_rejectedForNssaa : Apart mayGiveExtendedRejected rejectedForNssaa := ⟨fun x h k => by grind⟩
def mayGiveExtendedRejected_with_roamingTaisViaSatellite : Agree mayGiveExtendedRejected roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (satelliteAccess, true)], ies := [(0x68, []), (0x1d, [])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_updatesUtilization : Agree mayGiveExtendedRejected updatesUtilization := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x68, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_updatesUtilizationBySatellite : Agree mayGiveExtendedRejected updatesUtilizationBySatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x68, []), (0x63, [0, 32])] }, by decide +kernel⟩
def mayGiveExtendedRejected_with_utilizationRestricts : Agree mayGiveExtendedRejected utilizationRestricts := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], ies := [(0x68, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveLowerBound_with_mayGiveRejected : Agree mayGiveLowerBound mayGiveRejected := ⟨{ facts := [(rejectsSlices, true)], cause := some 78, ies := [(0x3a, [33]), (0x6d, [])] }, by decide +kernel⟩
def mayGiveLowerBound_with_mayGiveT3346 : Agree mayGiveLowerBound mayGiveT3346 := ⟨{ facts := [(congestionControl, true)], cause := some 78, ies := [(0x3a, [33]), (0x5f, [])] }, by decide +kernel⟩
theorem mayGiveLowerBound_or_mayGiveWaitRange : Apart mayGiveLowerBound mayGiveWaitRange := ⟨fun x h k => by simp_all [locationNotAllowed, disasterOver, otherNetworkReason]⟩
theorem mayGiveLowerBound_or_mbsrLeaves : Apart mayGiveLowerBound mbsrLeaves := ⟨fun x h k => by simp_all [locationNotAllowed, mbsrNoLonger, otherNetworkReason]⟩
theorem mayGiveLowerBound_or_mbsrReturns : Apart mayGiveLowerBound mbsrReturns := ⟨fun x h k => by simp_all [locationNotAllowed, mbsrNow, otherNetworkReason]⟩
theorem mayGiveLowerBound_or_mbsrStaysAsUe : Apart mayGiveLowerBound mbsrStaysAsUe := ⟨fun x h k => by simp_all [locationNotAllowed, mbsrNoLonger, otherNetworkReason]⟩
def mayGiveLowerBound_with_networkBothInSamePlmn : Agree mayGiveLowerBound networkBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], accesses := [.gpp, .non], cause := some 78, ies := [(0x3a, [33])] }, by decide +kernel⟩
def mayGiveLowerBound_with_networkIndicatesWantedAccess : Agree mayGiveLowerBound networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], cause := some 78, ies := [(0x3a, [33])] }, by decide +kernel⟩
def mayGiveLowerBound_with_networkWhereRegistered : Agree mayGiveLowerBound networkWhereRegistered := ⟨{ facts := [(registered .gpp, true)], cause := some 78, ies := [(0x3a, [33])] }, by decide +kernel⟩
def mayGiveLowerBound_with_onlyGiveExtendedCagList : Agree mayGiveLowerBound onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true)], cause := some 78, ies := [(0x3a, [33]), (0x71, [])] }, by decide +kernel⟩
def mayGiveLowerBound_with_onlyGiveExtendedRejected : Agree mayGiveLowerBound onlyGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], cause := some 78, ies := [(0x3a, [33]), (0x68, [])] }, by decide +kernel⟩
def mayGiveLowerBound_with_onlyGiveT3346 : Agree mayGiveLowerBound onlyGiveT3346 := ⟨{ facts := [(congestionControl, true)], cause := some 78, ies := [(0x3a, [33]), (0x5f, [])] }, by decide +kernel⟩
theorem mayGiveLowerBound_or_otherCauseWithoutCag : Apart mayGiveLowerBound otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, locationNotAllowed, otherNetworkReason]⟩
def mayGiveLowerBound_with_providesMapped : Agree mayGiveLowerBound providesMapped := ⟨{ facts := [(mappedRequired, true)], cause := some 78, ies := [(0x3a, [33]), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveLowerBound_with_regionalTaisViaSatellite : Agree mayGiveLowerBound regionalTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], cause := some 78, ies := [(0x3a, [33]), (0x1e, [])] }, by decide +kernel⟩
theorem mayGiveLowerBound_or_rejectedForNssaa : Apart mayGiveLowerBound rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, locationNotAllowed, otherNetworkReason]⟩
def mayGiveLowerBound_with_roamingTaisViaSatellite : Agree mayGiveLowerBound roamingTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], cause := some 78, ies := [(0x3a, [33]), (0x1d, [])] }, by decide +kernel⟩
theorem mayGiveLowerBound_or_updatesUtilization : Apart mayGiveLowerBound updatesUtilization := ⟨fun x h k => by simp_all [locationNotAllowed, utilizationUpdate, otherNetworkReason]⟩
theorem mayGiveLowerBound_or_updatesUtilizationBySatellite : Apart mayGiveLowerBound updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [locationNotAllowed, utilizationUpdate, otherNetworkReason]⟩
def mayGiveLowerBound_with_utilizationRestricts : Agree mayGiveLowerBound utilizationRestricts := ⟨{ facts := [], cause := some 78, ies := [(0x3a, [33]), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveRejected_with_mayGiveT3346 : Agree mayGiveRejected mayGiveT3346 := ⟨{ facts := [(rejectsSlices, true), (congestionControl, true)], ies := [(0x6d, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveRejected_with_mayGiveWaitRange : Agree mayGiveRejected mayGiveWaitRange := ⟨{ facts := [(rejectsSlices, true), (supportsMint, true)], reason := disasterOver, ies := [(0x6d, []), (0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveRejected_with_mbsrLeaves : Agree mayGiveRejected mbsrLeaves := ⟨{ facts := [(rejectsSlices, true), (allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_mbsrReturns : Agree mayGiveRejected mbsrReturns := ⟨{ facts := [(rejectsSlices, true)], reason := mbsrNow, reregister := true, ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_mbsrStaysAsUe : Agree mayGiveRejected mbsrStaysAsUe := ⟨{ facts := [(rejectsSlices, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_networkBothInSamePlmn : Agree mayGiveRejected networkBothInSamePlmn := ⟨{ facts := [(rejectsSlices, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_networkIndicatesWantedAccess : Agree mayGiveRejected networkIndicatesWantedAccess := ⟨{ facts := [(rejectsSlices, true), (wanted .gpp, true), (wanted .non, false)], ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_networkWhereRegistered : Agree mayGiveRejected networkWhereRegistered := ⟨{ facts := [(rejectsSlices, true), (registered .gpp, true)], ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_onlyGiveExtendedCagList : Agree mayGiveRejected onlyGiveExtendedCagList := ⟨{ facts := [(rejectsSlices, true), (supportsExtendedCagList, true)], ies := [(0x6d, []), (0x71, [])] }, by decide +kernel⟩
def mayGiveRejected_with_onlyGiveExtendedRejected : Agree mayGiveRejected onlyGiveExtendedRejected := ⟨{ facts := [(rejectsSlices, true), (supportsExtendedRejectedNssai, true)], ies := [(0x6d, []), (0x68, [])] }, by decide +kernel⟩
def mayGiveRejected_with_onlyGiveT3346 : Agree mayGiveRejected onlyGiveT3346 := ⟨{ facts := [(rejectsSlices, true), (congestionControl, true)], ies := [(0x6d, []), (0x5f, [])] }, by decide +kernel⟩
def mayGiveRejected_with_otherCauseWithoutCag : Agree mayGiveRejected otherCauseWithoutCag := ⟨{ facts := [(rejectsSlices, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_providesMapped : Agree mayGiveRejected providesMapped := ⟨{ facts := [(rejectsSlices, true), (mappedRequired, true)], ies := [(0x6d, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveRejected_with_regionalTaisViaSatellite : Agree mayGiveRejected regionalTaisViaSatellite := ⟨{ facts := [(rejectsSlices, true), (satelliteAccess, true)], ies := [(0x6d, []), (0x1e, [])] }, by decide +kernel⟩
def mayGiveRejected_with_rejectedForNssaa : Agree mayGiveRejected rejectedForNssaa := ⟨{ facts := [(rejectsSlices, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x6d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_roamingTaisViaSatellite : Agree mayGiveRejected roamingTaisViaSatellite := ⟨{ facts := [(rejectsSlices, true), (satelliteAccess, true)], ies := [(0x6d, []), (0x1d, [])] }, by decide +kernel⟩
def mayGiveRejected_with_updatesUtilization : Agree mayGiveRejected updatesUtilization := ⟨{ facts := [(rejectsSlices, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x6d, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveRejected_with_updatesUtilizationBySatellite : Agree mayGiveRejected updatesUtilizationBySatellite := ⟨{ facts := [(rejectsSlices, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x6d, []), (0x63, [0, 32])] }, by decide +kernel⟩
def mayGiveRejected_with_utilizationRestricts : Agree mayGiveRejected utilizationRestricts := ⟨{ facts := [(rejectsSlices, true)], ies := [(0x6d, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveT3346_with_mayGiveWaitRange : Agree mayGiveT3346 mayGiveWaitRange := ⟨{ facts := [(congestionControl, true), (supportsMint, true)], reason := disasterOver, ies := [(0x5f, []), (0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveT3346_with_mbsrLeaves : Agree mayGiveT3346 mbsrLeaves := ⟨{ facts := [(congestionControl, true), (allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveT3346_with_mbsrReturns : Agree mayGiveT3346 mbsrReturns := ⟨{ facts := [(congestionControl, true)], reason := mbsrNow, reregister := true, ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveT3346_with_mbsrStaysAsUe : Agree mayGiveT3346 mbsrStaysAsUe := ⟨{ facts := [(congestionControl, true), (allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveT3346_with_networkBothInSamePlmn : Agree mayGiveT3346 networkBothInSamePlmn := ⟨{ facts := [(congestionControl, true), (samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveT3346_with_networkIndicatesWantedAccess : Agree mayGiveT3346 networkIndicatesWantedAccess := ⟨{ facts := [(congestionControl, true), (wanted .gpp, true), (wanted .non, false)], ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveT3346_with_networkWhereRegistered : Agree mayGiveT3346 networkWhereRegistered := ⟨{ facts := [(congestionControl, true), (registered .gpp, true)], ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveT3346_with_onlyGiveExtendedCagList : Agree mayGiveT3346 onlyGiveExtendedCagList := ⟨{ facts := [(congestionControl, true), (supportsExtendedCagList, true)], ies := [(0x5f, []), (0x71, [])] }, by decide +kernel⟩
def mayGiveT3346_with_onlyGiveExtendedRejected : Agree mayGiveT3346 onlyGiveExtendedRejected := ⟨{ facts := [(congestionControl, true), (supportsExtendedRejectedNssai, true)], ies := [(0x5f, []), (0x68, [])] }, by decide +kernel⟩
def mayGiveT3346_with_otherCauseWithoutCag : Agree mayGiveT3346 otherCauseWithoutCag := ⟨{ facts := [(congestionControl, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x5f, [])] }, by decide +kernel⟩
def mayGiveT3346_with_providesMapped : Agree mayGiveT3346 providesMapped := ⟨{ facts := [(congestionControl, true), (mappedRequired, true)], ies := [(0x5f, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveT3346_with_regionalTaisViaSatellite : Agree mayGiveT3346 regionalTaisViaSatellite := ⟨{ facts := [(congestionControl, true), (satelliteAccess, true)], ies := [(0x5f, []), (0x1e, [])] }, by decide +kernel⟩
def mayGiveT3346_with_rejectedForNssaa : Agree mayGiveT3346 rejectedForNssaa := ⟨{ facts := [(congestionControl, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x5f, []), (0x6d, [])] }, by decide +kernel⟩
def mayGiveT3346_with_roamingTaisViaSatellite : Agree mayGiveT3346 roamingTaisViaSatellite := ⟨{ facts := [(congestionControl, true), (satelliteAccess, true)], ies := [(0x5f, []), (0x1d, [])] }, by decide +kernel⟩
def mayGiveT3346_with_updatesUtilization : Agree mayGiveT3346 updatesUtilization := ⟨{ facts := [(congestionControl, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x5f, []), (0x63, [0, 8])] }, by decide +kernel⟩
def mayGiveT3346_with_updatesUtilizationBySatellite : Agree mayGiveT3346 updatesUtilizationBySatellite := ⟨{ facts := [(congestionControl, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x5f, []), (0x63, [0, 32])] }, by decide +kernel⟩
def mayGiveT3346_with_utilizationRestricts : Agree mayGiveT3346 utilizationRestricts := ⟨{ facts := [(congestionControl, true)], ies := [(0x5f, []), (0x63, [0, 8])] }, by decide +kernel⟩
theorem mayGiveWaitRange_or_mbsrLeaves : Apart mayGiveWaitRange mbsrLeaves := ⟨fun x h k => by simp_all [disasterOver, mbsrNoLonger]⟩
theorem mayGiveWaitRange_or_mbsrReturns : Apart mayGiveWaitRange mbsrReturns := ⟨fun x h k => by simp_all [disasterOver, mbsrNow]⟩
theorem mayGiveWaitRange_or_mbsrStaysAsUe : Apart mayGiveWaitRange mbsrStaysAsUe := ⟨fun x h k => by simp_all [disasterOver, mbsrNoLonger]⟩
def mayGiveWaitRange_with_networkBothInSamePlmn : Agree mayGiveWaitRange networkBothInSamePlmn := ⟨{ facts := [(supportsMint, true), (samePlmnOnBoth, true)], reason := disasterOver, accesses := [.gpp, .non], ies := [(0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveWaitRange_with_networkIndicatesWantedAccess : Agree mayGiveWaitRange networkIndicatesWantedAccess := ⟨{ facts := [(supportsMint, true), (wanted .gpp, true), (wanted .non, false)], reason := disasterOver, ies := [(0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveWaitRange_with_networkWhereRegistered : Agree mayGiveWaitRange networkWhereRegistered := ⟨{ facts := [(supportsMint, true), (registered .gpp, true)], reason := disasterOver, ies := [(0x2c, [1, 2])] }, by decide +kernel⟩
def mayGiveWaitRange_with_onlyGiveExtendedCagList : Agree mayGiveWaitRange onlyGiveExtendedCagList := ⟨{ facts := [(supportsMint, true), (supportsExtendedCagList, true)], reason := disasterOver, ies := [(0x2c, [1, 2]), (0x71, [])] }, by decide +kernel⟩
def mayGiveWaitRange_with_onlyGiveExtendedRejected : Agree mayGiveWaitRange onlyGiveExtendedRejected := ⟨{ facts := [(supportsMint, true), (supportsExtendedRejectedNssai, true)], reason := disasterOver, ies := [(0x2c, [1, 2]), (0x68, [])] }, by decide +kernel⟩
def mayGiveWaitRange_with_onlyGiveT3346 : Agree mayGiveWaitRange onlyGiveT3346 := ⟨{ facts := [(supportsMint, true), (congestionControl, true)], reason := disasterOver, ies := [(0x2c, [1, 2]), (0x5f, [])] }, by decide +kernel⟩
theorem mayGiveWaitRange_or_otherCauseWithoutCag : Apart mayGiveWaitRange otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, disasterOver]⟩
def mayGiveWaitRange_with_providesMapped : Agree mayGiveWaitRange providesMapped := ⟨{ facts := [(supportsMint, true), (mappedRequired, true)], reason := disasterOver, ies := [(0x2c, [1, 2]), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mayGiveWaitRange_with_regionalTaisViaSatellite : Agree mayGiveWaitRange regionalTaisViaSatellite := ⟨{ facts := [(supportsMint, true), (satelliteAccess, true)], reason := disasterOver, ies := [(0x2c, [1, 2]), (0x1e, [])] }, by decide +kernel⟩
theorem mayGiveWaitRange_or_rejectedForNssaa : Apart mayGiveWaitRange rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, disasterOver]⟩
def mayGiveWaitRange_with_roamingTaisViaSatellite : Agree mayGiveWaitRange roamingTaisViaSatellite := ⟨{ facts := [(supportsMint, true), (satelliteAccess, true)], reason := disasterOver, ies := [(0x2c, [1, 2]), (0x1d, [])] }, by decide +kernel⟩
theorem mayGiveWaitRange_or_updatesUtilization : Apart mayGiveWaitRange updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, disasterOver]⟩
theorem mayGiveWaitRange_or_updatesUtilizationBySatellite : Apart mayGiveWaitRange updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, disasterOver]⟩
def mayGiveWaitRange_with_utilizationRestricts : Agree mayGiveWaitRange utilizationRestricts := ⟨{ facts := [(supportsMint, true)], reason := disasterOver, ies := [(0x2c, [1, 2]), (0x63, [0, 8])] }, by decide +kernel⟩
theorem mbsrLeaves_or_mbsrReturns : Apart mbsrLeaves mbsrReturns := ⟨fun x h k => by simp_all [mbsrNoLonger, mbsrNow]⟩
theorem mbsrLeaves_or_mbsrStaysAsUe : Apart mbsrLeaves mbsrStaysAsUe := ⟨fun x h k => by grind⟩
def mbsrLeaves_with_networkBothInSamePlmn : Agree mbsrLeaves networkBothInSamePlmn := ⟨{ facts := [(allowedAsUe, false), (samePlmnOnBoth, true)], reason := mbsrNoLonger, reregister := false, accesses := [.gpp, .non] }, by decide +kernel⟩
def mbsrLeaves_with_networkIndicatesWantedAccess : Agree mbsrLeaves networkIndicatesWantedAccess := ⟨{ facts := [(allowedAsUe, false), (wanted .gpp, true), (wanted .non, false)], reason := mbsrNoLonger, reregister := false }, by decide +kernel⟩
def mbsrLeaves_with_networkWhereRegistered : Agree mbsrLeaves networkWhereRegistered := ⟨{ facts := [(allowedAsUe, false), (registered .gpp, true)], reason := mbsrNoLonger, reregister := false }, by decide +kernel⟩
def mbsrLeaves_with_onlyGiveExtendedCagList : Agree mbsrLeaves onlyGiveExtendedCagList := ⟨{ facts := [(allowedAsUe, false), (supportsExtendedCagList, true)], reason := mbsrNoLonger, reregister := false, ies := [(0x71, [])] }, by decide +kernel⟩
def mbsrLeaves_with_onlyGiveExtendedRejected : Agree mbsrLeaves onlyGiveExtendedRejected := ⟨{ facts := [(allowedAsUe, false), (supportsExtendedRejectedNssai, true)], reason := mbsrNoLonger, reregister := false, ies := [(0x68, [])] }, by decide +kernel⟩
def mbsrLeaves_with_onlyGiveT3346 : Agree mbsrLeaves onlyGiveT3346 := ⟨{ facts := [(allowedAsUe, false), (congestionControl, true)], reason := mbsrNoLonger, reregister := false, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem mbsrLeaves_or_otherCauseWithoutCag : Apart mbsrLeaves otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNoLonger]⟩
def mbsrLeaves_with_providesMapped : Agree mbsrLeaves providesMapped := ⟨{ facts := [(allowedAsUe, false), (mappedRequired, true)], reason := mbsrNoLonger, reregister := false, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mbsrLeaves_with_regionalTaisViaSatellite : Agree mbsrLeaves regionalTaisViaSatellite := ⟨{ facts := [(allowedAsUe, false), (satelliteAccess, true)], reason := mbsrNoLonger, reregister := false, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem mbsrLeaves_or_rejectedForNssaa : Apart mbsrLeaves rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNoLonger]⟩
def mbsrLeaves_with_roamingTaisViaSatellite : Agree mbsrLeaves roamingTaisViaSatellite := ⟨{ facts := [(allowedAsUe, false), (satelliteAccess, true)], reason := mbsrNoLonger, reregister := false, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem mbsrLeaves_or_updatesUtilization : Apart mbsrLeaves updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, mbsrNoLonger]⟩
theorem mbsrLeaves_or_updatesUtilizationBySatellite : Apart mbsrLeaves updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, mbsrNoLonger]⟩
def mbsrLeaves_with_utilizationRestricts : Agree mbsrLeaves utilizationRestricts := ⟨{ facts := [(allowedAsUe, false)], reason := mbsrNoLonger, reregister := false, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem mbsrReturns_or_mbsrStaysAsUe : Apart mbsrReturns mbsrStaysAsUe := ⟨fun x h k => by simp_all [mbsrNoLonger, mbsrNow]⟩
def mbsrReturns_with_networkBothInSamePlmn : Agree mbsrReturns networkBothInSamePlmn := ⟨{ facts := [(samePlmnOnBoth, true)], reason := mbsrNow, reregister := true, accesses := [.gpp, .non] }, by decide +kernel⟩
def mbsrReturns_with_networkIndicatesWantedAccess : Agree mbsrReturns networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], reason := mbsrNow, reregister := true }, by decide +kernel⟩
def mbsrReturns_with_networkWhereRegistered : Agree mbsrReturns networkWhereRegistered := ⟨{ facts := [(registered .gpp, true)], reason := mbsrNow, reregister := true }, by decide +kernel⟩
def mbsrReturns_with_onlyGiveExtendedCagList : Agree mbsrReturns onlyGiveExtendedCagList := ⟨{ facts := [(supportsExtendedCagList, true)], reason := mbsrNow, reregister := true, ies := [(0x71, [])] }, by decide +kernel⟩
def mbsrReturns_with_onlyGiveExtendedRejected : Agree mbsrReturns onlyGiveExtendedRejected := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], reason := mbsrNow, reregister := true, ies := [(0x68, [])] }, by decide +kernel⟩
def mbsrReturns_with_onlyGiveT3346 : Agree mbsrReturns onlyGiveT3346 := ⟨{ facts := [(congestionControl, true)], reason := mbsrNow, reregister := true, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem mbsrReturns_or_otherCauseWithoutCag : Apart mbsrReturns otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNow]⟩
def mbsrReturns_with_providesMapped : Agree mbsrReturns providesMapped := ⟨{ facts := [(mappedRequired, true)], reason := mbsrNow, reregister := true, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mbsrReturns_with_regionalTaisViaSatellite : Agree mbsrReturns regionalTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := mbsrNow, reregister := true, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem mbsrReturns_or_rejectedForNssaa : Apart mbsrReturns rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNow]⟩
def mbsrReturns_with_roamingTaisViaSatellite : Agree mbsrReturns roamingTaisViaSatellite := ⟨{ facts := [(satelliteAccess, true)], reason := mbsrNow, reregister := true, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem mbsrReturns_or_updatesUtilization : Apart mbsrReturns updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, mbsrNow]⟩
theorem mbsrReturns_or_updatesUtilizationBySatellite : Apart mbsrReturns updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, mbsrNow]⟩
def mbsrReturns_with_utilizationRestricts : Agree mbsrReturns utilizationRestricts := ⟨{ facts := [], reason := mbsrNow, reregister := true, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def mbsrStaysAsUe_with_networkBothInSamePlmn : Agree mbsrStaysAsUe networkBothInSamePlmn := ⟨{ facts := [(allowedAsUe, true), (samePlmnOnBoth, true)], reason := mbsrNoLonger, reregister := true, accesses := [.gpp, .non] }, by decide +kernel⟩
def mbsrStaysAsUe_with_networkIndicatesWantedAccess : Agree mbsrStaysAsUe networkIndicatesWantedAccess := ⟨{ facts := [(allowedAsUe, true), (wanted .gpp, true), (wanted .non, false)], reason := mbsrNoLonger, reregister := true }, by decide +kernel⟩
def mbsrStaysAsUe_with_networkWhereRegistered : Agree mbsrStaysAsUe networkWhereRegistered := ⟨{ facts := [(allowedAsUe, true), (registered .gpp, true)], reason := mbsrNoLonger, reregister := true }, by decide +kernel⟩
def mbsrStaysAsUe_with_onlyGiveExtendedCagList : Agree mbsrStaysAsUe onlyGiveExtendedCagList := ⟨{ facts := [(allowedAsUe, true), (supportsExtendedCagList, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x71, [])] }, by decide +kernel⟩
def mbsrStaysAsUe_with_onlyGiveExtendedRejected : Agree mbsrStaysAsUe onlyGiveExtendedRejected := ⟨{ facts := [(allowedAsUe, true), (supportsExtendedRejectedNssai, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x68, [])] }, by decide +kernel⟩
def mbsrStaysAsUe_with_onlyGiveT3346 : Agree mbsrStaysAsUe onlyGiveT3346 := ⟨{ facts := [(allowedAsUe, true), (congestionControl, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x5f, [])] }, by decide +kernel⟩
theorem mbsrStaysAsUe_or_otherCauseWithoutCag : Apart mbsrStaysAsUe otherCauseWithoutCag := ⟨fun x h k => by simp_all [cagRestrictions, mbsrNoLonger]⟩
def mbsrStaysAsUe_with_providesMapped : Agree mbsrStaysAsUe providesMapped := ⟨{ facts := [(allowedAsUe, true), (mappedRequired, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def mbsrStaysAsUe_with_regionalTaisViaSatellite : Agree mbsrStaysAsUe regionalTaisViaSatellite := ⟨{ facts := [(allowedAsUe, true), (satelliteAccess, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem mbsrStaysAsUe_or_rejectedForNssaa : Apart mbsrStaysAsUe rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, mbsrNoLonger]⟩
def mbsrStaysAsUe_with_roamingTaisViaSatellite : Agree mbsrStaysAsUe roamingTaisViaSatellite := ⟨{ facts := [(allowedAsUe, true), (satelliteAccess, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem mbsrStaysAsUe_or_updatesUtilization : Apart mbsrStaysAsUe updatesUtilization := ⟨fun x h k => by simp_all [utilizationUpdate, mbsrNoLonger]⟩
theorem mbsrStaysAsUe_or_updatesUtilizationBySatellite : Apart mbsrStaysAsUe updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [utilizationUpdate, mbsrNoLonger]⟩
def mbsrStaysAsUe_with_utilizationRestricts : Agree mbsrStaysAsUe utilizationRestricts := ⟨{ facts := [(allowedAsUe, true)], reason := mbsrNoLonger, reregister := true, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem mostBarredKeepsCoreNetwork_or_mostBarredMayLeaveLocally : Apart mostBarredKeepsCoreNetwork mostBarredMayLeaveLocally := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredKeepsCoreNetwork_or_mostBarredNotSent : Apart mostBarredKeepsCoreNetwork mostBarredNotSent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredKeepsCoreNetwork_or_mostBarredOnceSentAborts : Apart mostBarredKeepsCoreNetwork mostBarredOnceSentAborts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mostBarredKeepsCoreNetwork_or_mostBarredOnceSentEntersDeregistered : Apart mostBarredKeepsCoreNetwork mostBarredOnceSentEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mostBarredKeepsCoreNetwork_or_mostBarredOnceSentEntersNull : Apart mostBarredKeepsCoreNetwork mostBarredOnceSentEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredKeepsCoreNetwork_or_mostBarredStays : Apart mostBarredKeepsCoreNetwork mostBarredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredKeepsCoreNetwork_or_mostBarredStopsT3521 : Apart mostBarredKeepsCoreNetwork mostBarredStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredMayLeaveLocally_or_mostBarredNotSent : Apart mostBarredMayLeaveLocally mostBarredNotSent := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredMayLeaveLocally_or_mostBarredOnceSentAborts : Apart mostBarredMayLeaveLocally mostBarredOnceSentAborts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mostBarredMayLeaveLocally_or_mostBarredOnceSentEntersDeregistered : Apart mostBarredMayLeaveLocally mostBarredOnceSentEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mostBarredMayLeaveLocally_or_mostBarredOnceSentEntersNull : Apart mostBarredMayLeaveLocally mostBarredOnceSentEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredMayLeaveLocally_or_mostBarredStays : Apart mostBarredMayLeaveLocally mostBarredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredMayLeaveLocally_or_mostBarredStopsT3521 : Apart mostBarredMayLeaveLocally mostBarredStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredNotSent_or_mostBarredOnceSentAborts : Apart mostBarredNotSent mostBarredOnceSentAborts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem mostBarredNotSent_or_mostBarredOnceSentEntersDeregistered : Apart mostBarredNotSent mostBarredOnceSentEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem mostBarredNotSent_or_mostBarredOnceSentEntersNull : Apart mostBarredNotSent mostBarredOnceSentEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredNotSent_or_mostBarredStays : Apart mostBarredNotSent mostBarredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredNotSent_or_mostBarredStopsT3521 : Apart mostBarredNotSent mostBarredStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredOnceSentAborts_or_mostBarredOnceSentEntersDeregistered : Apart mostBarredOnceSentAborts mostBarredOnceSentEntersDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem mostBarredOnceSentAborts_or_mostBarredOnceSentEntersNull : Apart mostBarredOnceSentAborts mostBarredOnceSentEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mostBarredOnceSentAborts_or_mostBarredStays : Apart mostBarredOnceSentAborts mostBarredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mostBarredOnceSentAborts_or_mostBarredStopsT3521 : Apart mostBarredOnceSentAborts mostBarredStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem mostBarredOnceSentEntersDeregistered_or_mostBarredOnceSentEntersNull : Apart mostBarredOnceSentEntersDeregistered mostBarredOnceSentEntersNull := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem mostBarredOnceSentEntersDeregistered_or_mostBarredStays : Apart mostBarredOnceSentEntersDeregistered mostBarredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem mostBarredOnceSentEntersDeregistered_or_mostBarredStopsT3521 : Apart mostBarredOnceSentEntersDeregistered mostBarredStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem mostBarredOnceSentEntersNull_or_mostBarredStays : Apart mostBarredOnceSentEntersNull mostBarredStays := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredOnceSentEntersNull_or_mostBarredStopsT3521 : Apart mostBarredOnceSentEntersNull mostBarredStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem mostBarredStays_or_mostBarredStopsT3521 : Apart mostBarredStays mostBarredStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem needNotReregister_or_reregistersOverOther : Apart needNotReregister reregistersOverOther := ⟨fun x h k => by grind⟩
theorem needNotReregister_or_stops5gsmBackOff : Apart needNotReregister stops5gsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem needNotReregister_or_stopsBackOffTimers : Apart needNotReregister stopsBackOffTimers := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := k; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) h.2.2.2.2⟩
theorem needNotReregister_or_stopsEsmBackOff : Apart needNotReregister stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem needNotReregister_or_treatsRequestOtherwise : Apart needNotReregister treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem needNotReregister_or_ueAccepts : Apart needNotReregister ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem needNotReregister_or_ueDeregistered : Apart needNotReregister ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem needNotReregister_or_waitsForRelease : Apart needNotReregister waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem networkAbortsAtFifth_or_networkDoesNotAbortYet : Apart networkAbortsAtFifth networkDoesNotAbortYet := ⟨fun x h k => by grind⟩
theorem networkAbortsAtFifth_or_networkRepeats : Apart networkAbortsAtFifth networkRepeats := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem networkAbortsAtFifth_or_networkStopsRepeating : Apart networkAbortsAtFifth networkStopsRepeating := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem networkAcceptContent_or_networkRequestDirection : Apart networkAcceptContent networkRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_networkRequestMandatory : Apart networkAcceptContent networkRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_networkRequestOptional : Apart networkAcceptContent networkRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_ueAcceptContent : Apart networkAcceptContent ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_ueAcceptDirection : Apart networkAcceptContent ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_ueRequestDirection : Apart networkAcceptContent ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_ueRequestMandatory : Apart networkAcceptContent ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptContent_or_ueRequestOptional : Apart networkAcceptContent ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_networkRequestDirection : Apart networkAcceptDirection networkRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_networkRequestMandatory : Apart networkAcceptDirection networkRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_networkRequestOptional : Apart networkAcceptDirection networkRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_ueAcceptContent : Apart networkAcceptDirection ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_ueAcceptDirection : Apart networkAcceptDirection ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_ueRequestDirection : Apart networkAcceptDirection ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_ueRequestMandatory : Apart networkAcceptDirection ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkAcceptDirection_or_ueRequestOptional : Apart networkAcceptDirection ueRequestOptional := ⟨fun x h k => by simp_all⟩
def networkBothInSamePlmn_with_networkIndicatesWantedAccess : Agree networkBothInSamePlmn networkIndicatesWantedAccess := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (samePlmnOnBoth, false)] }, by decide +kernel⟩
def networkBothInSamePlmn_with_networkWhereRegistered : Agree networkBothInSamePlmn networkWhereRegistered := ⟨{ facts := [(samePlmnOnBoth, true), (registered .gpp, true), (registered .non, true), (causeProvided, true), (wanted .gpp, true), (wanted .non, false)], accesses := [.gpp, .non] }, by decide +kernel⟩
def networkBothInSamePlmn_with_onlyGiveExtendedCagList : Agree networkBothInSamePlmn onlyGiveExtendedCagList := ⟨{ facts := [(samePlmnOnBoth, true), (supportsExtendedCagList, true)], accesses := [.gpp, .non], ies := [(0x71, [])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_onlyGiveExtendedRejected : Agree networkBothInSamePlmn onlyGiveExtendedRejected := ⟨{ facts := [(samePlmnOnBoth, true), (supportsExtendedRejectedNssai, true)], accesses := [.gpp, .non], ies := [(0x68, [])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_onlyGiveT3346 : Agree networkBothInSamePlmn onlyGiveT3346 := ⟨{ facts := [(samePlmnOnBoth, true), (congestionControl, true)], accesses := [.gpp, .non], ies := [(0x5f, [])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_otherCauseWithoutCag : Agree networkBothInSamePlmn otherCauseWithoutCag := ⟨{ facts := [(samePlmnOnBoth, true), (supportsCag, false)], reason := cagRestrictions, accesses := [.gpp, .non], cause := some 7 }, by decide +kernel⟩
def networkBothInSamePlmn_with_providesMapped : Agree networkBothInSamePlmn providesMapped := ⟨{ facts := [(samePlmnOnBoth, true), (mappedRequired, true)], accesses := [.gpp, .non], ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def networkBothInSamePlmn_with_regionalTaisViaSatellite : Agree networkBothInSamePlmn regionalTaisViaSatellite := ⟨{ facts := [(samePlmnOnBoth, true), (satelliteAccess, true)], accesses := [.gpp, .non], ies := [(0x1e, [])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_rejectedForNssaa : Agree networkBothInSamePlmn rejectedForNssaa := ⟨{ facts := [(samePlmnOnBoth, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, accesses := [.gpp, .non], cause := some 62, ies := [(0x6d, [])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_roamingTaisViaSatellite : Agree networkBothInSamePlmn roamingTaisViaSatellite := ⟨{ facts := [(samePlmnOnBoth, true), (satelliteAccess, true)], accesses := [.gpp, .non], ies := [(0x1d, [])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_updatesUtilization : Agree networkBothInSamePlmn updatesUtilization := ⟨{ facts := [(samePlmnOnBoth, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, accesses := [.gpp, .non], cause := some 15, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_updatesUtilizationBySatellite : Agree networkBothInSamePlmn updatesUtilizationBySatellite := ⟨{ facts := [(samePlmnOnBoth, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, accesses := [.gpp, .non], cause := some 15, ies := [(0x63, [0, 32])] }, by decide +kernel⟩
def networkBothInSamePlmn_with_utilizationRestricts : Agree networkBothInSamePlmn utilizationRestricts := ⟨{ facts := [(samePlmnOnBoth, true)], accesses := [.gpp, .non], ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem networkDeregisteredAtAccept_or_stopsT3522 : Apart networkDeregisteredAtAccept stopsT3522 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem networkDoesNotAbortYet_or_networkRepeats : Apart networkDoesNotAbortYet networkRepeats := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem networkDoesNotAbortYet_or_networkStopsRepeating : Apart networkDoesNotAbortYet networkStopsRepeating := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem networkEntersInitiated_or_startsT3522 : Apart networkEntersInitiated startsT3522 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
def networkIndicatesWantedAccess_with_networkWhereRegistered : Agree networkIndicatesWantedAccess networkWhereRegistered := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (registered .gpp, true)] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_onlyGiveExtendedCagList : Agree networkIndicatesWantedAccess onlyGiveExtendedCagList := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (supportsExtendedCagList, true)], ies := [(0x71, [])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_onlyGiveExtendedRejected : Agree networkIndicatesWantedAccess onlyGiveExtendedRejected := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (supportsExtendedRejectedNssai, true)], ies := [(0x68, [])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_onlyGiveT3346 : Agree networkIndicatesWantedAccess onlyGiveT3346 := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (congestionControl, true)], ies := [(0x5f, [])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_otherCauseWithoutCag : Agree networkIndicatesWantedAccess otherCauseWithoutCag := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (supportsCag, false)], reason := cagRestrictions, cause := some 7 }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_providesMapped : Agree networkIndicatesWantedAccess providesMapped := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (mappedRequired, true)], ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_regionalTaisViaSatellite : Agree networkIndicatesWantedAccess regionalTaisViaSatellite := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (satelliteAccess, true)], ies := [(0x1e, [])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_rejectedForNssaa : Agree networkIndicatesWantedAccess rejectedForNssaa := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x6d, [])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_roamingTaisViaSatellite : Agree networkIndicatesWantedAccess roamingTaisViaSatellite := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (satelliteAccess, true)], ies := [(0x1d, [])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_updatesUtilization : Agree networkIndicatesWantedAccess updatesUtilization := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_updatesUtilizationBySatellite : Agree networkIndicatesWantedAccess updatesUtilizationBySatellite := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 32])] }, by decide +kernel⟩
def networkIndicatesWantedAccess_with_utilizationRestricts : Agree networkIndicatesWantedAccess utilizationRestricts := ⟨{ facts := [(wanted .gpp, true), (wanted .non, false)], ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem networkRepeats_or_networkStopsRepeating : Apart networkRepeats networkStopsRepeating := ⟨fun x h k => by grind⟩
theorem networkRequestDirection_or_ueAcceptContent : Apart networkRequestDirection ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_ueAcceptDirection : Apart networkRequestDirection ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_ueRequestDirection : Apart networkRequestDirection ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_ueRequestMandatory : Apart networkRequestDirection ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestDirection_or_ueRequestOptional : Apart networkRequestDirection ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_ueAcceptContent : Apart networkRequestMandatory ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_ueAcceptDirection : Apart networkRequestMandatory ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_ueRequestDirection : Apart networkRequestMandatory ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_ueRequestMandatory : Apart networkRequestMandatory ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestMandatory_or_ueRequestOptional : Apart networkRequestMandatory ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_ueAcceptContent : Apart networkRequestOptional ueAcceptContent := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_ueAcceptDirection : Apart networkRequestOptional ueAcceptDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_ueRequestDirection : Apart networkRequestOptional ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_ueRequestMandatory : Apart networkRequestOptional ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem networkRequestOptional_or_ueRequestOptional : Apart networkRequestOptional ueRequestOptional := ⟨fun x h k => by simp_all⟩
def networkWhereRegistered_with_onlyGiveExtendedCagList : Agree networkWhereRegistered onlyGiveExtendedCagList := ⟨{ facts := [(registered .gpp, true), (supportsExtendedCagList, true)], ies := [(0x71, [])] }, by decide +kernel⟩
def networkWhereRegistered_with_onlyGiveExtendedRejected : Agree networkWhereRegistered onlyGiveExtendedRejected := ⟨{ facts := [(registered .gpp, true), (supportsExtendedRejectedNssai, true)], ies := [(0x68, [])] }, by decide +kernel⟩
def networkWhereRegistered_with_onlyGiveT3346 : Agree networkWhereRegistered onlyGiveT3346 := ⟨{ facts := [(registered .gpp, true), (congestionControl, true)], ies := [(0x5f, [])] }, by decide +kernel⟩
def networkWhereRegistered_with_otherCauseWithoutCag : Agree networkWhereRegistered otherCauseWithoutCag := ⟨{ facts := [(registered .gpp, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7 }, by decide +kernel⟩
def networkWhereRegistered_with_providesMapped : Agree networkWhereRegistered providesMapped := ⟨{ facts := [(registered .gpp, true), (mappedRequired, true)], ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def networkWhereRegistered_with_regionalTaisViaSatellite : Agree networkWhereRegistered regionalTaisViaSatellite := ⟨{ facts := [(registered .gpp, true), (satelliteAccess, true)], ies := [(0x1e, [])] }, by decide +kernel⟩
def networkWhereRegistered_with_rejectedForNssaa : Agree networkWhereRegistered rejectedForNssaa := ⟨{ facts := [(registered .gpp, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x6d, [])] }, by decide +kernel⟩
def networkWhereRegistered_with_roamingTaisViaSatellite : Agree networkWhereRegistered roamingTaisViaSatellite := ⟨{ facts := [(registered .gpp, true), (satelliteAccess, true)], ies := [(0x1d, [])] }, by decide +kernel⟩
def networkWhereRegistered_with_updatesUtilization : Agree networkWhereRegistered updatesUtilization := ⟨{ facts := [(registered .gpp, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def networkWhereRegistered_with_updatesUtilizationBySatellite : Agree networkWhereRegistered updatesUtilizationBySatellite := ⟨{ facts := [(registered .gpp, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 32])] }, by decide +kernel⟩
def networkWhereRegistered_with_utilizationRestricts : Agree networkWhereRegistered utilizationRestricts := ⟨{ facts := [(registered .gpp, true)], ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem no76WithoutCag_or_noAcceptForSwitchOff : Apart no76WithoutCag noAcceptForSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem no76WithoutCag_or_switchOffCompletesAtReceipt : Apart no76WithoutCag switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem no76WithoutCag_or_ueOneCompleted : Apart no76WithoutCag ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noAcceptForSwitchOff_or_switchOffCompletesAtReceipt : Apart noAcceptForSwitchOff switchOffCompletesAtReceipt := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAcceptForSwitchOff_or_ueOneCompleted : Apart noAcceptForSwitchOff ueOneCompleted := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noAreaEmm_or_noAreaForgetsArea : Apart noAreaEmm noAreaForgetsArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem noAreaEmm_or_noAreaForgetsIds : Apart noAreaEmm noAreaForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noAreaEmm_or_noAreaKeepsIds : Apart noAreaEmm noAreaKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noAreaEmm_or_noAreaLeavesTai : Apart noAreaEmm noAreaLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noAreaEmm_or_noAreaLimited : Apart noAreaEmm noAreaLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem noAreaEmm_or_noAreaStatus : Apart noAreaEmm noAreaStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noAreaEmm_or_noAreaStoresTai : Apart noAreaEmm noAreaStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noAreaEmm_or_noAreaStoresTaiOfSnpn : Apart noAreaEmm noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noAreaEmm_or_noAreaStoresTaiWithGins : Apart noAreaEmm noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noAreaForgetsArea_or_noAreaForgetsIds : Apart noAreaForgetsArea noAreaForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noAreaForgetsArea_or_noAreaKeepsIds : Apart noAreaForgetsArea noAreaKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noAreaForgetsArea_or_noAreaLeavesTai : Apart noAreaForgetsArea noAreaLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noAreaForgetsArea_or_noAreaLimited : Apart noAreaForgetsArea noAreaLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem noAreaForgetsArea_or_noAreaStatus : Apart noAreaForgetsArea noAreaStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noAreaForgetsArea_or_noAreaStoresTai : Apart noAreaForgetsArea noAreaStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem noAreaForgetsArea_or_noAreaStoresTaiOfSnpn : Apart noAreaForgetsArea noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noAreaForgetsArea_or_noAreaStoresTaiWithGins : Apart noAreaForgetsArea noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem noAreaForgetsIds_or_noAreaKeepsIds : Apart noAreaForgetsIds noAreaKeepsIds := ⟨fun x h k => by grind⟩
theorem noAreaForgetsIds_or_noAreaLeavesTai : Apart noAreaForgetsIds noAreaLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaForgetsIds_or_noAreaLimited : Apart noAreaForgetsIds noAreaLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem noAreaForgetsIds_or_noAreaStatus : Apart noAreaForgetsIds noAreaStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaForgetsIds_or_noAreaStoresTai : Apart noAreaForgetsIds noAreaStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noAreaForgetsIds_or_noAreaStoresTaiOfSnpn : Apart noAreaForgetsIds noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaForgetsIds_or_noAreaStoresTaiWithGins : Apart noAreaForgetsIds noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noAreaKeepsIds_or_noAreaLeavesTai : Apart noAreaKeepsIds noAreaLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaKeepsIds_or_noAreaLimited : Apart noAreaKeepsIds noAreaLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem noAreaKeepsIds_or_noAreaStatus : Apart noAreaKeepsIds noAreaStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaKeepsIds_or_noAreaStoresTai : Apart noAreaKeepsIds noAreaStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noAreaKeepsIds_or_noAreaStoresTaiOfSnpn : Apart noAreaKeepsIds noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaKeepsIds_or_noAreaStoresTaiWithGins : Apart noAreaKeepsIds noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noAreaLeavesTai_or_noAreaLimited : Apart noAreaLeavesTai noAreaLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem noAreaLeavesTai_or_noAreaStatus : Apart noAreaLeavesTai noAreaStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaLeavesTai_or_noAreaStoresTai : Apart noAreaLeavesTai noAreaStoresTai := ⟨fun x h k => by grind⟩
theorem noAreaLeavesTai_or_noAreaStoresTaiOfSnpn : Apart noAreaLeavesTai noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaLeavesTai_or_noAreaStoresTaiWithGins : Apart noAreaLeavesTai noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noAreaLimited_or_noAreaStatus : Apart noAreaLimited noAreaStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noAreaLimited_or_noAreaStoresTai : Apart noAreaLimited noAreaStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem noAreaLimited_or_noAreaStoresTaiOfSnpn : Apart noAreaLimited noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noAreaLimited_or_noAreaStoresTaiWithGins : Apart noAreaLimited noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem noAreaStatus_or_noAreaStoresTai : Apart noAreaStatus noAreaStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noAreaStatus_or_noAreaStoresTaiOfSnpn : Apart noAreaStatus noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noAreaStatus_or_noAreaStoresTaiWithGins : Apart noAreaStatus noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noAreaStoresTai_or_noAreaStoresTaiOfSnpn : Apart noAreaStoresTai noAreaStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noAreaStoresTai_or_noAreaStoresTaiWithGins : Apart noAreaStoresTai noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noAreaStoresTaiOfSnpn_or_noAreaStoresTaiWithGins : Apart noAreaStoresTaiOfSnpn noAreaStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noCagAddsEntry_or_noCagCell : Apart noCagAddsEntry noCagCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagCellPlmn : Apart noCagAddsEntry noCagCellPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagCreatesList : Apart noCagAddsEntry noCagCreatesList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagEps : Apart noCagAddsEntry noCagEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagForgetsCell : Apart noCagAddsEntry noCagForgetsCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagNonCag : Apart noCagAddsEntry noCagNonCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagNonCagPlmn : Apart noCagAddsEntry noCagNonCagPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagOnlyReplaces : Apart noCagAddsEntry noCagOnlyReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noCagAddsEntry_or_noCagRemovesEntry : Apart noCagAddsEntry noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagReplaces : Apart noCagAddsEntry noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagReplacesEntry : Apart noCagAddsEntry noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagAddsEntry_or_noCagStatus : Apart noCagAddsEntry noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noCagAddsEntry_or_noCagStoresIndication : Apart noCagAddsEntry noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCell_or_noCagCellPlmn : Apart noCagCell noCagCellPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noCagCell_or_noCagCreatesList : Apart noCagCell noCagCreatesList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagCell_or_noCagEps : Apart noCagCell noCagEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagCell_or_noCagForgetsCell : Apart noCagCell noCagForgetsCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagCell_or_noCagNonCag : Apart noCagCell noCagNonCag := ⟨fun x h k => by grind⟩
theorem noCagCell_or_noCagNonCagPlmn : Apart noCagCell noCagNonCagPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCell_or_noCagOnlyReplaces : Apart noCagCell noCagOnlyReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagCell_or_noCagRemovesEntry : Apart noCagCell noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCell_or_noCagReplaces : Apart noCagCell noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagCell_or_noCagReplacesEntry : Apart noCagCell noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCell_or_noCagStatus : Apart noCagCell noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagCell_or_noCagStoresIndication : Apart noCagCell noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagCreatesList : Apart noCagCellPlmn noCagCreatesList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagEps : Apart noCagCellPlmn noCagEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagForgetsCell : Apart noCagCellPlmn noCagForgetsCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagNonCag : Apart noCagCellPlmn noCagNonCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagNonCagPlmn : Apart noCagCellPlmn noCagNonCagPlmn := ⟨fun x h k => by grind⟩
theorem noCagCellPlmn_or_noCagOnlyReplaces : Apart noCagCellPlmn noCagOnlyReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2⟩
theorem noCagCellPlmn_or_noCagRemovesEntry : Apart noCagCellPlmn noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagReplaces : Apart noCagCellPlmn noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagReplacesEntry : Apart noCagCellPlmn noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCellPlmn_or_noCagStatus : Apart noCagCellPlmn noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2⟩
theorem noCagCellPlmn_or_noCagStoresIndication : Apart noCagCellPlmn noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCreatesList_or_noCagEps : Apart noCagCreatesList noCagEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagCreatesList_or_noCagForgetsCell : Apart noCagCreatesList noCagForgetsCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagCreatesList_or_noCagNonCag : Apart noCagCreatesList noCagNonCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCreatesList_or_noCagNonCagPlmn : Apart noCagCreatesList noCagNonCagPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCreatesList_or_noCagOnlyReplaces : Apart noCagCreatesList noCagOnlyReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noCagCreatesList_or_noCagRemovesEntry : Apart noCagCreatesList noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCreatesList_or_noCagReplaces : Apart noCagCreatesList noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagCreatesList_or_noCagReplacesEntry : Apart noCagCreatesList noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagCreatesList_or_noCagStatus : Apart noCagCreatesList noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noCagCreatesList_or_noCagStoresIndication : Apart noCagCreatesList noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagEps_or_noCagForgetsCell : Apart noCagEps noCagForgetsCell := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noCagEps_or_noCagNonCag : Apart noCagEps noCagNonCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagEps_or_noCagNonCagPlmn : Apart noCagEps noCagNonCagPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagEps_or_noCagOnlyReplaces : Apart noCagEps noCagOnlyReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCagEps_or_noCagRemovesEntry : Apart noCagEps noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagEps_or_noCagReplaces : Apart noCagEps noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noCagEps_or_noCagReplacesEntry : Apart noCagEps noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagEps_or_noCagStatus : Apart noCagEps noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCagEps_or_noCagStoresIndication : Apart noCagEps noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagForgetsCell_or_noCagNonCag : Apart noCagForgetsCell noCagNonCag := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagForgetsCell_or_noCagNonCagPlmn : Apart noCagForgetsCell noCagNonCagPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagForgetsCell_or_noCagOnlyReplaces : Apart noCagForgetsCell noCagOnlyReplaces := ⟨fun x h k => by grind⟩
theorem noCagForgetsCell_or_noCagRemovesEntry : Apart noCagForgetsCell noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagForgetsCell_or_noCagReplaces : Apart noCagForgetsCell noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagForgetsCell_or_noCagReplacesEntry : Apart noCagForgetsCell noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagForgetsCell_or_noCagStatus : Apart noCagForgetsCell noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noCagForgetsCell_or_noCagStoresIndication : Apart noCagForgetsCell noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagNonCag_or_noCagNonCagPlmn : Apart noCagNonCag noCagNonCagPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagNonCag_or_noCagOnlyReplaces : Apart noCagNonCag noCagOnlyReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagNonCag_or_noCagRemovesEntry : Apart noCagNonCag noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagNonCag_or_noCagReplaces : Apart noCagNonCag noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagNonCag_or_noCagReplacesEntry : Apart noCagNonCag noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagNonCag_or_noCagStatus : Apart noCagNonCag noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagNonCag_or_noCagStoresIndication : Apart noCagNonCag noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagNonCagPlmn_or_noCagOnlyReplaces : Apart noCagNonCagPlmn noCagOnlyReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagNonCagPlmn_or_noCagRemovesEntry : Apart noCagNonCagPlmn noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagNonCagPlmn_or_noCagReplaces : Apart noCagNonCagPlmn noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagNonCagPlmn_or_noCagReplacesEntry : Apart noCagNonCagPlmn noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagNonCagPlmn_or_noCagStatus : Apart noCagNonCagPlmn noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagNonCagPlmn_or_noCagStoresIndication : Apart noCagNonCagPlmn noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagOnlyReplaces_or_noCagRemovesEntry : Apart noCagOnlyReplaces noCagRemovesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem noCagOnlyReplaces_or_noCagReplaces : Apart noCagOnlyReplaces noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noCagOnlyReplaces_or_noCagReplacesEntry : Apart noCagOnlyReplaces noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem noCagOnlyReplaces_or_noCagStatus : Apart noCagOnlyReplaces noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noCagOnlyReplaces_or_noCagStoresIndication : Apart noCagOnlyReplaces noCagStoresIndication := ⟨fun x h k => by grind⟩
theorem noCagRemovesEntry_or_noCagReplaces : Apart noCagRemovesEntry noCagReplaces := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noCagRemovesEntry_or_noCagReplacesEntry : Apart noCagRemovesEntry noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagRemovesEntry_or_noCagStatus : Apart noCagRemovesEntry noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagRemovesEntry_or_noCagStoresIndication : Apart noCagRemovesEntry noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagReplaces_or_noCagReplacesEntry : Apart noCagReplaces noCagReplacesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagReplaces_or_noCagStatus : Apart noCagReplaces noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCagReplaces_or_noCagStoresIndication : Apart noCagReplaces noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagReplacesEntry_or_noCagStatus : Apart noCagReplacesEntry noCagStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noCagReplacesEntry_or_noCagStoresIndication : Apart noCagReplacesEntry noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noCagStatus_or_noCagStoresIndication : Apart noCagStatus noCagStoresIndication := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem noCellEmm_or_noCellForgetsArea : Apart noCellEmm noCellForgetsArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noCellEmm_or_noCellForgetsIds : Apart noCellEmm noCellForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCellEmm_or_noCellKeepsIds : Apart noCellEmm noCellKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCellEmm_or_noCellLeavesTai : Apart noCellEmm noCellLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noCellEmm_or_noCellLimited : Apart noCellEmm noCellLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noCellEmm_or_noCellStatus : Apart noCellEmm noCellStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noCellEmm_or_noCellStoresTai : Apart noCellEmm noCellStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noCellEmm_or_noCellStoresTaiOfSnpn : Apart noCellEmm noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noCellEmm_or_noCellStoresTaiWithGins : Apart noCellEmm noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCellEmm_or_noCellUtilization : Apart noCellEmm noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCellForgetsArea_or_noCellForgetsIds : Apart noCellForgetsArea noCellForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellForgetsArea_or_noCellKeepsIds : Apart noCellForgetsArea noCellKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellForgetsArea_or_noCellLeavesTai : Apart noCellForgetsArea noCellLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellForgetsArea_or_noCellLimited : Apart noCellForgetsArea noCellLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellForgetsArea_or_noCellStatus : Apart noCellForgetsArea noCellStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellForgetsArea_or_noCellStoresTai : Apart noCellForgetsArea noCellStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noCellForgetsArea_or_noCellStoresTaiOfSnpn : Apart noCellForgetsArea noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellForgetsArea_or_noCellStoresTaiWithGins : Apart noCellForgetsArea noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellForgetsArea_or_noCellUtilization : Apart noCellForgetsArea noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellForgetsIds_or_noCellKeepsIds : Apart noCellForgetsIds noCellKeepsIds := ⟨fun x h k => by grind⟩
theorem noCellForgetsIds_or_noCellLeavesTai : Apart noCellForgetsIds noCellLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellForgetsIds_or_noCellLimited : Apart noCellForgetsIds noCellLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellForgetsIds_or_noCellStatus : Apart noCellForgetsIds noCellStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellForgetsIds_or_noCellStoresTai : Apart noCellForgetsIds noCellStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noCellForgetsIds_or_noCellStoresTaiOfSnpn : Apart noCellForgetsIds noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellForgetsIds_or_noCellStoresTaiWithGins : Apart noCellForgetsIds noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noCellForgetsIds_or_noCellUtilization : Apart noCellForgetsIds noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noCellKeepsIds_or_noCellLeavesTai : Apart noCellKeepsIds noCellLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellKeepsIds_or_noCellLimited : Apart noCellKeepsIds noCellLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellKeepsIds_or_noCellStatus : Apart noCellKeepsIds noCellStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellKeepsIds_or_noCellStoresTai : Apart noCellKeepsIds noCellStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noCellKeepsIds_or_noCellStoresTaiOfSnpn : Apart noCellKeepsIds noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noCellKeepsIds_or_noCellStoresTaiWithGins : Apart noCellKeepsIds noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noCellKeepsIds_or_noCellUtilization : Apart noCellKeepsIds noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noCellLeavesTai_or_noCellLimited : Apart noCellLeavesTai noCellLimited := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellLeavesTai_or_noCellStatus : Apart noCellLeavesTai noCellStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellLeavesTai_or_noCellStoresTai : Apart noCellLeavesTai noCellStoresTai := ⟨fun x h k => by grind⟩
theorem noCellLeavesTai_or_noCellStoresTaiOfSnpn : Apart noCellLeavesTai noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellLeavesTai_or_noCellStoresTaiWithGins : Apart noCellLeavesTai noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellLeavesTai_or_noCellUtilization : Apart noCellLeavesTai noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellLimited_or_noCellStatus : Apart noCellLimited noCellStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellLimited_or_noCellStoresTai : Apart noCellLimited noCellStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noCellLimited_or_noCellStoresTaiOfSnpn : Apart noCellLimited noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellLimited_or_noCellStoresTaiWithGins : Apart noCellLimited noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellLimited_or_noCellUtilization : Apart noCellLimited noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellStatus_or_noCellStoresTai : Apart noCellStatus noCellStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem noCellStatus_or_noCellStoresTaiOfSnpn : Apart noCellStatus noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noCellStatus_or_noCellStoresTaiWithGins : Apart noCellStatus noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellStatus_or_noCellUtilization : Apart noCellStatus noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellStoresTai_or_noCellStoresTaiOfSnpn : Apart noCellStoresTai noCellStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noCellStoresTai_or_noCellStoresTaiWithGins : Apart noCellStoresTai noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCellStoresTai_or_noCellUtilization : Apart noCellStoresTai noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noCellStoresTaiOfSnpn_or_noCellStoresTaiWithGins : Apart noCellStoresTaiOfSnpn noCellStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellStoresTaiOfSnpn_or_noCellUtilization : Apart noCellStoresTaiOfSnpn noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noCellStoresTaiWithGins_or_noCellUtilization : Apart noCellStoresTaiWithGins noCellUtilization := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noDetachAcceptOtherwise_or_nullOver3gpp : Apart noDetachAcceptOtherwise nullOver3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2⟩
theorem noDetachAcceptOtherwise_or_nullOverNon3gpp : Apart noDetachAcceptOtherwise nullOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noDetachAcceptOtherwise_or_proceedsAsDetachAccept : Apart noDetachAcceptOtherwise proceedsAsDetachAccept := ⟨fun x h k => by grind⟩
theorem noFreshSuciOtherwise_or_noT3521AtSwitchOff : Apart noFreshSuciOtherwise noT3521AtSwitchOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noFreshSuciOtherwise_or_startsT3521 : Apart noFreshSuciOtherwise startsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noFreshSuciOtherwise_or_unavailabilityStartsT3521 : Apart noFreshSuciOtherwise unavailabilityStartsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem noIabEmm_or_noIabForbids : Apart noIabEmm noIabForbids := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabEmm_or_noIabList : Apart noIabEmm noIabList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noIabEmm_or_noIabListLocalized : Apart noIabEmm noIabListLocalized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noIabEmm_or_noIabListLocalizedWithGins : Apart noIabEmm noIabListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noIabEmm_or_noIabListOnboarding : Apart noIabEmm noIabListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabEmm_or_noIabListPlain : Apart noIabEmm noIabListPlain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noIabEmm_or_noIabListWithGins : Apart noIabEmm noIabListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabEmm_or_noIabNoT3245 : Apart noIabEmm noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabEmm_or_noIabSearch : Apart noIabEmm noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabEmm_or_noIabSearchSnpn : Apart noIabEmm noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabEmm_or_noIabStatus : Apart noIabEmm noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabEmm_or_noIabT3245 : Apart noIabEmm noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabForbids_or_noIabList : Apart noIabForbids noIabList := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2.2⟩
theorem noIabForbids_or_noIabListLocalized : Apart noIabForbids noIabListLocalized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem noIabForbids_or_noIabListLocalizedWithGins : Apart noIabForbids noIabListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem noIabForbids_or_noIabListOnboarding : Apart noIabForbids noIabListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noIabForbids_or_noIabListPlain : Apart noIabForbids noIabListPlain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noIabForbids_or_noIabListWithGins : Apart noIabForbids noIabListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noIabForbids_or_noIabNoT3245 : Apart noIabForbids noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noIabForbids_or_noIabSearch : Apart noIabForbids noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noIabForbids_or_noIabSearchSnpn : Apart noIabForbids noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noIabForbids_or_noIabStatus : Apart noIabForbids noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noIabForbids_or_noIabT3245 : Apart noIabForbids noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noIabList_or_noIabListLocalized : Apart noIabList noIabListLocalized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noIabList_or_noIabListLocalizedWithGins : Apart noIabList noIabListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noIabList_or_noIabListOnboarding : Apart noIabList noIabListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabList_or_noIabListPlain : Apart noIabList noIabListPlain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noIabList_or_noIabListWithGins : Apart noIabList noIabListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabList_or_noIabNoT3245 : Apart noIabList noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabList_or_noIabSearch : Apart noIabList noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noIabList_or_noIabSearchSnpn : Apart noIabList noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noIabList_or_noIabStatus : Apart noIabList noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noIabList_or_noIabT3245 : Apart noIabList noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalized_or_noIabListLocalizedWithGins : Apart noIabListLocalized noIabListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noIabListLocalized_or_noIabListOnboarding : Apart noIabListLocalized noIabListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalized_or_noIabListPlain : Apart noIabListLocalized noIabListPlain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noIabListLocalized_or_noIabListWithGins : Apart noIabListLocalized noIabListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalized_or_noIabNoT3245 : Apart noIabListLocalized noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalized_or_noIabSearch : Apart noIabListLocalized noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabListLocalized_or_noIabSearchSnpn : Apart noIabListLocalized noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabListLocalized_or_noIabStatus : Apart noIabListLocalized noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabListLocalized_or_noIabT3245 : Apart noIabListLocalized noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabListOnboarding : Apart noIabListLocalizedWithGins noIabListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabListPlain : Apart noIabListLocalizedWithGins noIabListPlain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabListWithGins : Apart noIabListLocalizedWithGins noIabListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabNoT3245 : Apart noIabListLocalizedWithGins noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabSearch : Apart noIabListLocalizedWithGins noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabSearchSnpn : Apart noIabListLocalizedWithGins noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabStatus : Apart noIabListLocalizedWithGins noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noIabListLocalizedWithGins_or_noIabT3245 : Apart noIabListLocalizedWithGins noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListOnboarding_or_noIabListPlain : Apart noIabListOnboarding noIabListPlain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2.2.2⟩
theorem noIabListOnboarding_or_noIabListWithGins : Apart noIabListOnboarding noIabListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noIabListOnboarding_or_noIabNoT3245 : Apart noIabListOnboarding noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noIabListOnboarding_or_noIabSearch : Apart noIabListOnboarding noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabListOnboarding_or_noIabSearchSnpn : Apart noIabListOnboarding noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabListOnboarding_or_noIabStatus : Apart noIabListOnboarding noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabListOnboarding_or_noIabT3245 : Apart noIabListOnboarding noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noIabListPlain_or_noIabListWithGins : Apart noIabListPlain noIabListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListPlain_or_noIabNoT3245 : Apart noIabListPlain noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListPlain_or_noIabSearch : Apart noIabListPlain noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2⟩
theorem noIabListPlain_or_noIabSearchSnpn : Apart noIabListPlain noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2⟩
theorem noIabListPlain_or_noIabStatus : Apart noIabListPlain noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2⟩
theorem noIabListPlain_or_noIabT3245 : Apart noIabListPlain noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noIabListWithGins_or_noIabNoT3245 : Apart noIabListWithGins noIabNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noIabListWithGins_or_noIabSearch : Apart noIabListWithGins noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabListWithGins_or_noIabSearchSnpn : Apart noIabListWithGins noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabListWithGins_or_noIabStatus : Apart noIabListWithGins noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabListWithGins_or_noIabT3245 : Apart noIabListWithGins noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noIabNoT3245_or_noIabSearch : Apart noIabNoT3245 noIabSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabNoT3245_or_noIabSearchSnpn : Apart noIabNoT3245 noIabSearchSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabNoT3245_or_noIabStatus : Apart noIabNoT3245 noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noIabNoT3245_or_noIabT3245 : Apart noIabNoT3245 noIabT3245 := ⟨fun x h k => by grind⟩
theorem noIabSearch_or_noIabSearchSnpn : Apart noIabSearch noIabSearchSnpn := ⟨fun x h k => by grind⟩
theorem noIabSearch_or_noIabStatus : Apart noIabSearch noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noIabSearch_or_noIabT3245 : Apart noIabSearch noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noIabSearchSnpn_or_noIabStatus : Apart noIabSearchSnpn noIabStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noIabSearchSnpn_or_noIabT3245 : Apart noIabSearchSnpn noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noIabStatus_or_noIabT3245 : Apart noIabStatus noIabT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noN1Disables_or_noN1Eps : Apart noN1Disables noN1Eps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noN1Disables_or_noN1Status : Apart noN1Disables noN1Status := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noN1Eps_or_noN1Status : Apart noN1Eps noN1Status := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noNon3gppDisables_or_noNon3gppSearch : Apart noNon3gppDisables noNon3gppSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noNon3gppDisables_or_noNon3gppStatus : Apart noNon3gppDisables noNon3gppStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noNon3gppSearch_or_noNon3gppStatus : Apart noNon3gppSearch noNon3gppStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noPlmnEmm_or_noPlmnForbids : Apart noPlmnEmm noPlmnForbids := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem noPlmnEmm_or_noPlmnNoT3245 : Apart noPlmnEmm noPlmnNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noPlmnEmm_or_noPlmnNoWaitRange : Apart noPlmnEmm noPlmnNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noPlmnEmm_or_noPlmnOtherAccess : Apart noPlmnEmm noPlmnOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noPlmnEmm_or_noPlmnSearch : Apart noPlmnEmm noPlmnSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noPlmnEmm_or_noPlmnSearchNon3gpp : Apart noPlmnEmm noPlmnSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noPlmnEmm_or_noPlmnStatus : Apart noPlmnEmm noPlmnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noPlmnEmm_or_noPlmnT3245 : Apart noPlmnEmm noPlmnT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noPlmnEmm_or_noPlmnWaitRange : Apart noPlmnEmm noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noPlmnForbids_or_noPlmnNoT3245 : Apart noPlmnForbids noPlmnNoT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noPlmnForbids_or_noPlmnNoWaitRange : Apart noPlmnForbids noPlmnNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noPlmnForbids_or_noPlmnOtherAccess : Apart noPlmnForbids noPlmnOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noPlmnForbids_or_noPlmnSearch : Apart noPlmnForbids noPlmnSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noPlmnForbids_or_noPlmnSearchNon3gpp : Apart noPlmnForbids noPlmnSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noPlmnForbids_or_noPlmnStatus : Apart noPlmnForbids noPlmnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noPlmnForbids_or_noPlmnT3245 : Apart noPlmnForbids noPlmnT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noPlmnForbids_or_noPlmnWaitRange : Apart noPlmnForbids noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noPlmnNoT3245_or_noPlmnNoWaitRange : Apart noPlmnNoT3245 noPlmnNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoT3245_or_noPlmnOtherAccess : Apart noPlmnNoT3245 noPlmnOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noPlmnNoT3245_or_noPlmnSearch : Apart noPlmnNoT3245 noPlmnSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoT3245_or_noPlmnSearchNon3gpp : Apart noPlmnNoT3245 noPlmnSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoT3245_or_noPlmnStatus : Apart noPlmnNoT3245 noPlmnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoT3245_or_noPlmnT3245 : Apart noPlmnNoT3245 noPlmnT3245 := ⟨fun x h k => by grind⟩
theorem noPlmnNoT3245_or_noPlmnWaitRange : Apart noPlmnNoT3245 noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noPlmnNoWaitRange_or_noPlmnOtherAccess : Apart noPlmnNoWaitRange noPlmnOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noPlmnNoWaitRange_or_noPlmnSearch : Apart noPlmnNoWaitRange noPlmnSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoWaitRange_or_noPlmnSearchNon3gpp : Apart noPlmnNoWaitRange noPlmnSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoWaitRange_or_noPlmnStatus : Apart noPlmnNoWaitRange noPlmnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoWaitRange_or_noPlmnT3245 : Apart noPlmnNoWaitRange noPlmnT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnNoWaitRange_or_noPlmnWaitRange : Apart noPlmnNoWaitRange noPlmnWaitRange := ⟨fun x h k => by grind⟩
theorem noPlmnOtherAccess_or_noPlmnSearch : Apart noPlmnOtherAccess noPlmnSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noPlmnOtherAccess_or_noPlmnSearchNon3gpp : Apart noPlmnOtherAccess noPlmnSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noPlmnOtherAccess_or_noPlmnStatus : Apart noPlmnOtherAccess noPlmnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noPlmnOtherAccess_or_noPlmnT3245 : Apart noPlmnOtherAccess noPlmnT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noPlmnOtherAccess_or_noPlmnWaitRange : Apart noPlmnOtherAccess noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noPlmnSearch_or_noPlmnSearchNon3gpp : Apart noPlmnSearch noPlmnSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnSearch_or_noPlmnStatus : Apart noPlmnSearch noPlmnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnSearch_or_noPlmnT3245 : Apart noPlmnSearch noPlmnT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnSearch_or_noPlmnWaitRange : Apart noPlmnSearch noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noPlmnSearchNon3gpp_or_noPlmnStatus : Apart noPlmnSearchNon3gpp noPlmnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnSearchNon3gpp_or_noPlmnT3245 : Apart noPlmnSearchNon3gpp noPlmnT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnSearchNon3gpp_or_noPlmnWaitRange : Apart noPlmnSearchNon3gpp noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noPlmnStatus_or_noPlmnT3245 : Apart noPlmnStatus noPlmnT3245 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noPlmnStatus_or_noPlmnWaitRange : Apart noPlmnStatus noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noPlmnT3245_or_noPlmnWaitRange : Apart noPlmnT3245 noPlmnWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingEmm_or_noRoamingForgetsArea : Apart noRoamingEmm noRoamingForgetsArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingEmm_or_noRoamingForgetsIds : Apart noRoamingEmm noRoamingForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingEmm_or_noRoamingForgetsPlmns : Apart noRoamingEmm noRoamingForgetsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noRoamingEmm_or_noRoamingForgetsSnpns : Apart noRoamingEmm noRoamingForgetsSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noRoamingEmm_or_noRoamingKeepsIds : Apart noRoamingEmm noRoamingKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingEmm_or_noRoamingKeepsPlmns : Apart noRoamingEmm noRoamingKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingEmm_or_noRoamingLeavesTai : Apart noRoamingEmm noRoamingLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingEmm_or_noRoamingNoWaitRange : Apart noRoamingEmm noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingEmm_or_noRoamingSearch : Apart noRoamingEmm noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingEmm_or_noRoamingSearchNon3gpp : Apart noRoamingEmm noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingEmm_or_noRoamingStatus : Apart noRoamingEmm noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingEmm_or_noRoamingStoresTai : Apart noRoamingEmm noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingEmm_or_noRoamingStoresTaiOfSnpn : Apart noRoamingEmm noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingEmm_or_noRoamingStoresTaiWithGins : Apart noRoamingEmm noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingEmm_or_noRoamingWaitRange : Apart noRoamingEmm noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingForgetsIds : Apart noRoamingForgetsArea noRoamingForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingForgetsPlmns : Apart noRoamingForgetsArea noRoamingForgetsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingForgetsSnpns : Apart noRoamingForgetsArea noRoamingForgetsSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingKeepsIds : Apart noRoamingForgetsArea noRoamingKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingKeepsPlmns : Apart noRoamingForgetsArea noRoamingKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingLeavesTai : Apart noRoamingForgetsArea noRoamingLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingForgetsArea_or_noRoamingNoWaitRange : Apart noRoamingForgetsArea noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingForgetsArea_or_noRoamingSearch : Apart noRoamingForgetsArea noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingSearchNon3gpp : Apart noRoamingForgetsArea noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingStatus : Apart noRoamingForgetsArea noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingForgetsArea_or_noRoamingStoresTai : Apart noRoamingForgetsArea noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingStoresTaiOfSnpn : Apart noRoamingForgetsArea noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingForgetsArea_or_noRoamingStoresTaiWithGins : Apart noRoamingForgetsArea noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingForgetsArea_or_noRoamingWaitRange : Apart noRoamingForgetsArea noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingForgetsPlmns : Apart noRoamingForgetsIds noRoamingForgetsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingForgetsSnpns : Apart noRoamingForgetsIds noRoamingForgetsSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingKeepsIds : Apart noRoamingForgetsIds noRoamingKeepsIds := ⟨fun x h k => by grind⟩
theorem noRoamingForgetsIds_or_noRoamingKeepsPlmns : Apart noRoamingForgetsIds noRoamingKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingLeavesTai : Apart noRoamingForgetsIds noRoamingLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingForgetsIds_or_noRoamingNoWaitRange : Apart noRoamingForgetsIds noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingForgetsIds_or_noRoamingSearch : Apart noRoamingForgetsIds noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingSearchNon3gpp : Apart noRoamingForgetsIds noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingStatus : Apart noRoamingForgetsIds noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingForgetsIds_or_noRoamingStoresTai : Apart noRoamingForgetsIds noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingStoresTaiOfSnpn : Apart noRoamingForgetsIds noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingForgetsIds_or_noRoamingStoresTaiWithGins : Apart noRoamingForgetsIds noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingForgetsIds_or_noRoamingWaitRange : Apart noRoamingForgetsIds noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingForgetsSnpns : Apart noRoamingForgetsPlmns noRoamingForgetsSnpns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingKeepsIds : Apart noRoamingForgetsPlmns noRoamingKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingKeepsPlmns : Apart noRoamingForgetsPlmns noRoamingKeepsPlmns := ⟨fun x h k => by grind⟩
theorem noRoamingForgetsPlmns_or_noRoamingLeavesTai : Apart noRoamingForgetsPlmns noRoamingLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingNoWaitRange : Apart noRoamingForgetsPlmns noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingSearch : Apart noRoamingForgetsPlmns noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingSearchNon3gpp : Apart noRoamingForgetsPlmns noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingStatus : Apart noRoamingForgetsPlmns noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingStoresTai : Apart noRoamingForgetsPlmns noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingStoresTaiOfSnpn : Apart noRoamingForgetsPlmns noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingStoresTaiWithGins : Apart noRoamingForgetsPlmns noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsPlmns_or_noRoamingWaitRange : Apart noRoamingForgetsPlmns noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingKeepsIds : Apart noRoamingForgetsSnpns noRoamingKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingKeepsPlmns : Apart noRoamingForgetsSnpns noRoamingKeepsPlmns := ⟨fun x h k => by grind⟩
theorem noRoamingForgetsSnpns_or_noRoamingLeavesTai : Apart noRoamingForgetsSnpns noRoamingLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingNoWaitRange : Apart noRoamingForgetsSnpns noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingSearch : Apart noRoamingForgetsSnpns noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingSearchNon3gpp : Apart noRoamingForgetsSnpns noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingStatus : Apart noRoamingForgetsSnpns noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingStoresTai : Apart noRoamingForgetsSnpns noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingStoresTaiOfSnpn : Apart noRoamingForgetsSnpns noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingStoresTaiWithGins : Apart noRoamingForgetsSnpns noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noRoamingForgetsSnpns_or_noRoamingWaitRange : Apart noRoamingForgetsSnpns noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noRoamingKeepsIds_or_noRoamingKeepsPlmns : Apart noRoamingKeepsIds noRoamingKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsIds_or_noRoamingLeavesTai : Apart noRoamingKeepsIds noRoamingLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsIds_or_noRoamingNoWaitRange : Apart noRoamingKeepsIds noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsIds_or_noRoamingSearch : Apart noRoamingKeepsIds noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsIds_or_noRoamingSearchNon3gpp : Apart noRoamingKeepsIds noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsIds_or_noRoamingStatus : Apart noRoamingKeepsIds noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsIds_or_noRoamingStoresTai : Apart noRoamingKeepsIds noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsIds_or_noRoamingStoresTaiOfSnpn : Apart noRoamingKeepsIds noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsIds_or_noRoamingStoresTaiWithGins : Apart noRoamingKeepsIds noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsIds_or_noRoamingWaitRange : Apart noRoamingKeepsIds noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingLeavesTai : Apart noRoamingKeepsPlmns noRoamingLeavesTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingNoWaitRange : Apart noRoamingKeepsPlmns noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingSearch : Apart noRoamingKeepsPlmns noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingSearchNon3gpp : Apart noRoamingKeepsPlmns noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingStatus : Apart noRoamingKeepsPlmns noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingStoresTai : Apart noRoamingKeepsPlmns noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingStoresTaiOfSnpn : Apart noRoamingKeepsPlmns noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingStoresTaiWithGins : Apart noRoamingKeepsPlmns noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingKeepsPlmns_or_noRoamingWaitRange : Apart noRoamingKeepsPlmns noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingLeavesTai_or_noRoamingNoWaitRange : Apart noRoamingLeavesTai noRoamingNoWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingLeavesTai_or_noRoamingSearch : Apart noRoamingLeavesTai noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingLeavesTai_or_noRoamingSearchNon3gpp : Apart noRoamingLeavesTai noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingLeavesTai_or_noRoamingStatus : Apart noRoamingLeavesTai noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingLeavesTai_or_noRoamingStoresTai : Apart noRoamingLeavesTai noRoamingStoresTai := ⟨fun x h k => by grind⟩
theorem noRoamingLeavesTai_or_noRoamingStoresTaiOfSnpn : Apart noRoamingLeavesTai noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingLeavesTai_or_noRoamingStoresTaiWithGins : Apart noRoamingLeavesTai noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingLeavesTai_or_noRoamingWaitRange : Apart noRoamingLeavesTai noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noRoamingNoWaitRange_or_noRoamingSearch : Apart noRoamingNoWaitRange noRoamingSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingNoWaitRange_or_noRoamingSearchNon3gpp : Apart noRoamingNoWaitRange noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingNoWaitRange_or_noRoamingStatus : Apart noRoamingNoWaitRange noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingNoWaitRange_or_noRoamingStoresTai : Apart noRoamingNoWaitRange noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingNoWaitRange_or_noRoamingStoresTaiOfSnpn : Apart noRoamingNoWaitRange noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingNoWaitRange_or_noRoamingStoresTaiWithGins : Apart noRoamingNoWaitRange noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingNoWaitRange_or_noRoamingWaitRange : Apart noRoamingNoWaitRange noRoamingWaitRange := ⟨fun x h k => by grind⟩
theorem noRoamingSearch_or_noRoamingSearchNon3gpp : Apart noRoamingSearch noRoamingSearchNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingSearch_or_noRoamingStatus : Apart noRoamingSearch noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingSearch_or_noRoamingStoresTai : Apart noRoamingSearch noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingSearch_or_noRoamingStoresTaiOfSnpn : Apart noRoamingSearch noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingSearch_or_noRoamingStoresTaiWithGins : Apart noRoamingSearch noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingSearch_or_noRoamingWaitRange : Apart noRoamingSearch noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingSearchNon3gpp_or_noRoamingStatus : Apart noRoamingSearchNon3gpp noRoamingStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingSearchNon3gpp_or_noRoamingStoresTai : Apart noRoamingSearchNon3gpp noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingSearchNon3gpp_or_noRoamingStoresTaiOfSnpn : Apart noRoamingSearchNon3gpp noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingSearchNon3gpp_or_noRoamingStoresTaiWithGins : Apart noRoamingSearchNon3gpp noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingSearchNon3gpp_or_noRoamingWaitRange : Apart noRoamingSearchNon3gpp noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingStatus_or_noRoamingStoresTai : Apart noRoamingStatus noRoamingStoresTai := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingStatus_or_noRoamingStoresTaiOfSnpn : Apart noRoamingStatus noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noRoamingStatus_or_noRoamingStoresTaiWithGins : Apart noRoamingStatus noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingStatus_or_noRoamingWaitRange : Apart noRoamingStatus noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noRoamingStoresTai_or_noRoamingStoresTaiOfSnpn : Apart noRoamingStoresTai noRoamingStoresTaiOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noRoamingStoresTai_or_noRoamingStoresTaiWithGins : Apart noRoamingStoresTai noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noRoamingStoresTai_or_noRoamingWaitRange : Apart noRoamingStoresTai noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noRoamingStoresTaiOfSnpn_or_noRoamingStoresTaiWithGins : Apart noRoamingStoresTaiOfSnpn noRoamingStoresTaiWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noRoamingStoresTaiOfSnpn_or_noRoamingWaitRange : Apart noRoamingStoresTaiOfSnpn noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2⟩
theorem noRoamingStoresTaiWithGins_or_noRoamingWaitRange : Apart noRoamingStoresTaiWithGins noRoamingWaitRange := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem noServicesEmm_or_noServicesEntry : Apart noServicesEmm noServicesEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noServicesEmm_or_noServicesEntryFor3gpp : Apart noServicesEmm noServicesEntryFor3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem noServicesEmm_or_noServicesNoSupi : Apart noServicesEmm noServicesNoSupi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noServicesEmm_or_noServicesOnboarding : Apart noServicesEmm noServicesOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noServicesEmm_or_noServicesOtherAccess : Apart noServicesEmm noServicesOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noServicesEmm_or_noServicesStatus : Apart noServicesEmm noServicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem noServicesEmm_or_noServicesUsim : Apart noServicesEmm noServicesUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noServicesEmm_or_noServicesUsimInSnpn : Apart noServicesEmm noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noServicesEntry_or_noServicesEntryFor3gpp : Apart noServicesEntry noServicesEntryFor3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noServicesEntry_or_noServicesNoSupi : Apart noServicesEntry noServicesNoSupi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem noServicesEntry_or_noServicesOnboarding : Apart noServicesEntry noServicesOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noServicesEntry_or_noServicesOtherAccess : Apart noServicesEntry noServicesOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noServicesEntry_or_noServicesStatus : Apart noServicesEntry noServicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem noServicesEntry_or_noServicesUsim : Apart noServicesEntry noServicesUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem noServicesEntry_or_noServicesUsimInSnpn : Apart noServicesEntry noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noServicesEntryFor3gpp_or_noServicesNoSupi : Apart noServicesEntryFor3gpp noServicesNoSupi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noServicesEntryFor3gpp_or_noServicesOnboarding : Apart noServicesEntryFor3gpp noServicesOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noServicesEntryFor3gpp_or_noServicesOtherAccess : Apart noServicesEntryFor3gpp noServicesOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noServicesEntryFor3gpp_or_noServicesStatus : Apart noServicesEntryFor3gpp noServicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem noServicesEntryFor3gpp_or_noServicesUsim : Apart noServicesEntryFor3gpp noServicesUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noServicesEntryFor3gpp_or_noServicesUsimInSnpn : Apart noServicesEntryFor3gpp noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noServicesNoSupi_or_noServicesOnboarding : Apart noServicesNoSupi noServicesOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noServicesNoSupi_or_noServicesOtherAccess : Apart noServicesNoSupi noServicesOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noServicesNoSupi_or_noServicesStatus : Apart noServicesNoSupi noServicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem noServicesNoSupi_or_noServicesUsim : Apart noServicesNoSupi noServicesUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem noServicesNoSupi_or_noServicesUsimInSnpn : Apart noServicesNoSupi noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noServicesOnboarding_or_noServicesOtherAccess : Apart noServicesOnboarding noServicesOtherAccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noServicesOnboarding_or_noServicesStatus : Apart noServicesOnboarding noServicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem noServicesOnboarding_or_noServicesUsim : Apart noServicesOnboarding noServicesUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noServicesOnboarding_or_noServicesUsimInSnpn : Apart noServicesOnboarding noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noServicesOtherAccess_or_noServicesStatus : Apart noServicesOtherAccess noServicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem noServicesOtherAccess_or_noServicesUsim : Apart noServicesOtherAccess noServicesUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noServicesOtherAccess_or_noServicesUsimInSnpn : Apart noServicesOtherAccess noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noServicesStatus_or_noServicesUsim : Apart noServicesStatus noServicesUsim := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem noServicesStatus_or_noServicesUsimInSnpn : Apart noServicesStatus noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem noServicesUsim_or_noServicesUsimInSnpn : Apart noServicesUsim noServicesUsimInSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noSlicesArea_or_noSlicesAreaTais : Apart noSlicesArea noSlicesAreaTais := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noSlicesArea_or_noSlicesAreaTaisLeft : Apart noSlicesArea noSlicesAreaTaisLeft := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noSlicesArea_or_noSlicesAreaTaisOfEntry : Apart noSlicesArea noSlicesAreaTaisOfEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noSlicesArea_or_noSlicesAreaTaisOfSnpn : Apart noSlicesArea noSlicesAreaTaisOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesArea_or_noSlicesDefaultDisablesN1 : Apart noSlicesArea noSlicesDefaultDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesArea_or_noSlicesDefaultSelection : Apart noSlicesArea noSlicesDefaultSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesArea_or_noSlicesDefaultSlices : Apart noSlicesArea noSlicesDefaultSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noSlicesArea_or_noSlicesDisablesN1 : Apart noSlicesArea noSlicesDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesArea_or_noSlicesEps : Apart noSlicesArea noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesArea_or_noSlicesKeepsN1 : Apart noSlicesArea noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem noSlicesArea_or_noSlicesOtherSlices : Apart noSlicesArea noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesArea_or_noSlicesSelection : Apart noSlicesArea noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesArea_or_noSlicesState : Apart noSlicesArea noSlicesState := ⟨fun x h k => by simp_all⟩
theorem noSlicesArea_or_noSlicesStatus : Apart noSlicesArea noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k⟩
theorem noSlicesArea_or_noSlicesWaitsForRoom : Apart noSlicesArea noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTais_or_noSlicesAreaTaisLeft : Apart noSlicesAreaTais noSlicesAreaTaisLeft := ⟨fun x h k => by grind⟩
theorem noSlicesAreaTais_or_noSlicesAreaTaisOfEntry : Apart noSlicesAreaTais noSlicesAreaTaisOfEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noSlicesAreaTais_or_noSlicesAreaTaisOfSnpn : Apart noSlicesAreaTais noSlicesAreaTaisOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesAreaTais_or_noSlicesDefaultDisablesN1 : Apart noSlicesAreaTais noSlicesDefaultDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesAreaTais_or_noSlicesDefaultSelection : Apart noSlicesAreaTais noSlicesDefaultSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTais_or_noSlicesDefaultSlices : Apart noSlicesAreaTais noSlicesDefaultSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noSlicesAreaTais_or_noSlicesDisablesN1 : Apart noSlicesAreaTais noSlicesDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTais_or_noSlicesEps : Apart noSlicesAreaTais noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTais_or_noSlicesKeepsN1 : Apart noSlicesAreaTais noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2⟩
theorem noSlicesAreaTais_or_noSlicesOtherSlices : Apart noSlicesAreaTais noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTais_or_noSlicesSelection : Apart noSlicesAreaTais noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTais_or_noSlicesState : Apart noSlicesAreaTais noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2.2.2.2⟩
theorem noSlicesAreaTais_or_noSlicesStatus : Apart noSlicesAreaTais noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k⟩
theorem noSlicesAreaTais_or_noSlicesWaitsForRoom : Apart noSlicesAreaTais noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesAreaTaisOfEntry : Apart noSlicesAreaTaisLeft noSlicesAreaTaisOfEntry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesAreaTaisOfSnpn : Apart noSlicesAreaTaisLeft noSlicesAreaTaisOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesDefaultDisablesN1 : Apart noSlicesAreaTaisLeft noSlicesDefaultDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesDefaultSelection : Apart noSlicesAreaTaisLeft noSlicesDefaultSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesDefaultSlices : Apart noSlicesAreaTaisLeft noSlicesDefaultSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesDisablesN1 : Apart noSlicesAreaTaisLeft noSlicesDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesEps : Apart noSlicesAreaTaisLeft noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesKeepsN1 : Apart noSlicesAreaTaisLeft noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesOtherSlices : Apart noSlicesAreaTaisLeft noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesSelection : Apart noSlicesAreaTaisLeft noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesState : Apart noSlicesAreaTaisLeft noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2.2.2.2⟩
theorem noSlicesAreaTaisLeft_or_noSlicesStatus : Apart noSlicesAreaTaisLeft noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k⟩
theorem noSlicesAreaTaisLeft_or_noSlicesWaitsForRoom : Apart noSlicesAreaTaisLeft noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesAreaTaisOfSnpn : Apart noSlicesAreaTaisOfEntry noSlicesAreaTaisOfSnpn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesDefaultDisablesN1 : Apart noSlicesAreaTaisOfEntry noSlicesDefaultDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesDefaultSelection : Apart noSlicesAreaTaisOfEntry noSlicesDefaultSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesDefaultSlices : Apart noSlicesAreaTaisOfEntry noSlicesDefaultSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesDisablesN1 : Apart noSlicesAreaTaisOfEntry noSlicesDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesEps : Apart noSlicesAreaTaisOfEntry noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesKeepsN1 : Apart noSlicesAreaTaisOfEntry noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesOtherSlices : Apart noSlicesAreaTaisOfEntry noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesSelection : Apart noSlicesAreaTaisOfEntry noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesState : Apart noSlicesAreaTaisOfEntry noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2.2.2.2⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesStatus : Apart noSlicesAreaTaisOfEntry noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k⟩
theorem noSlicesAreaTaisOfEntry_or_noSlicesWaitsForRoom : Apart noSlicesAreaTaisOfEntry noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesDefaultDisablesN1 : Apart noSlicesAreaTaisOfSnpn noSlicesDefaultDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesDefaultSelection : Apart noSlicesAreaTaisOfSnpn noSlicesDefaultSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesDefaultSlices : Apart noSlicesAreaTaisOfSnpn noSlicesDefaultSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesDisablesN1 : Apart noSlicesAreaTaisOfSnpn noSlicesDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesEps : Apart noSlicesAreaTaisOfSnpn noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesKeepsN1 : Apart noSlicesAreaTaisOfSnpn noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesOtherSlices : Apart noSlicesAreaTaisOfSnpn noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesSelection : Apart noSlicesAreaTaisOfSnpn noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesState : Apart noSlicesAreaTaisOfSnpn noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2.2.2⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesStatus : Apart noSlicesAreaTaisOfSnpn noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k⟩
theorem noSlicesAreaTaisOfSnpn_or_noSlicesWaitsForRoom : Apart noSlicesAreaTaisOfSnpn noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesDefaultSelection : Apart noSlicesDefaultDisablesN1 noSlicesDefaultSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesDefaultSlices : Apart noSlicesDefaultDisablesN1 noSlicesDefaultSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesDisablesN1 : Apart noSlicesDefaultDisablesN1 noSlicesDisablesN1 := ⟨fun x h k => by grind⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesEps : Apart noSlicesDefaultDisablesN1 noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesKeepsN1 : Apart noSlicesDefaultDisablesN1 noSlicesKeepsN1 := ⟨fun x h k => by grind⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesOtherSlices : Apart noSlicesDefaultDisablesN1 noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesSelection : Apart noSlicesDefaultDisablesN1 noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesState : Apart noSlicesDefaultDisablesN1 noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2.2.2⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesStatus : Apart noSlicesDefaultDisablesN1 noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k⟩
theorem noSlicesDefaultDisablesN1_or_noSlicesWaitsForRoom : Apart noSlicesDefaultDisablesN1 noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultSelection_or_noSlicesDefaultSlices : Apart noSlicesDefaultSelection noSlicesDefaultSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem noSlicesDefaultSelection_or_noSlicesDisablesN1 : Apart noSlicesDefaultSelection noSlicesDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem noSlicesDefaultSelection_or_noSlicesEps : Apart noSlicesDefaultSelection noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultSelection_or_noSlicesKeepsN1 : Apart noSlicesDefaultSelection noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem noSlicesDefaultSelection_or_noSlicesOtherSlices : Apart noSlicesDefaultSelection noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultSelection_or_noSlicesSelection : Apart noSlicesDefaultSelection noSlicesSelection := ⟨fun x h k => by grind⟩
theorem noSlicesDefaultSelection_or_noSlicesState : Apart noSlicesDefaultSelection noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2.2⟩
theorem noSlicesDefaultSelection_or_noSlicesStatus : Apart noSlicesDefaultSelection noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem noSlicesDefaultSelection_or_noSlicesWaitsForRoom : Apart noSlicesDefaultSelection noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noSlicesDefaultSlices_or_noSlicesDisablesN1 : Apart noSlicesDefaultSlices noSlicesDisablesN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem noSlicesDefaultSlices_or_noSlicesEps : Apart noSlicesDefaultSlices noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noSlicesDefaultSlices_or_noSlicesKeepsN1 : Apart noSlicesDefaultSlices noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noSlicesDefaultSlices_or_noSlicesOtherSlices : Apart noSlicesDefaultSlices noSlicesOtherSlices := ⟨fun x h k => by grind⟩
theorem noSlicesDefaultSlices_or_noSlicesSelection : Apart noSlicesDefaultSlices noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noSlicesDefaultSlices_or_noSlicesState : Apart noSlicesDefaultSlices noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2⟩
theorem noSlicesDefaultSlices_or_noSlicesStatus : Apart noSlicesDefaultSlices noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k⟩
theorem noSlicesDefaultSlices_or_noSlicesWaitsForRoom : Apart noSlicesDefaultSlices noSlicesWaitsForRoom := ⟨fun x h k => by grind⟩
theorem noSlicesDisablesN1_or_noSlicesEps : Apart noSlicesDisablesN1 noSlicesEps := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noSlicesDisablesN1_or_noSlicesKeepsN1 : Apart noSlicesDisablesN1 noSlicesKeepsN1 := ⟨fun x h k => by grind⟩
theorem noSlicesDisablesN1_or_noSlicesOtherSlices : Apart noSlicesDisablesN1 noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noSlicesDisablesN1_or_noSlicesSelection : Apart noSlicesDisablesN1 noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noSlicesDisablesN1_or_noSlicesState : Apart noSlicesDisablesN1 noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2.2⟩
theorem noSlicesDisablesN1_or_noSlicesStatus : Apart noSlicesDisablesN1 noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem noSlicesDisablesN1_or_noSlicesWaitsForRoom : Apart noSlicesDisablesN1 noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem noSlicesEps_or_noSlicesKeepsN1 : Apart noSlicesEps noSlicesKeepsN1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem noSlicesEps_or_noSlicesOtherSlices : Apart noSlicesEps noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noSlicesEps_or_noSlicesSelection : Apart noSlicesEps noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noSlicesEps_or_noSlicesState : Apart noSlicesEps noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2⟩
theorem noSlicesEps_or_noSlicesStatus : Apart noSlicesEps noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem noSlicesEps_or_noSlicesWaitsForRoom : Apart noSlicesEps noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noSlicesKeepsN1_or_noSlicesOtherSlices : Apart noSlicesKeepsN1 noSlicesOtherSlices := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noSlicesKeepsN1_or_noSlicesSelection : Apart noSlicesKeepsN1 noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noSlicesKeepsN1_or_noSlicesState : Apart noSlicesKeepsN1 noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2⟩
theorem noSlicesKeepsN1_or_noSlicesStatus : Apart noSlicesKeepsN1 noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem noSlicesKeepsN1_or_noSlicesWaitsForRoom : Apart noSlicesKeepsN1 noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem noSlicesOtherSlices_or_noSlicesSelection : Apart noSlicesOtherSlices noSlicesSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noSlicesOtherSlices_or_noSlicesState : Apart noSlicesOtherSlices noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2⟩
theorem noSlicesOtherSlices_or_noSlicesStatus : Apart noSlicesOtherSlices noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem noSlicesOtherSlices_or_noSlicesWaitsForRoom : Apart noSlicesOtherSlices noSlicesWaitsForRoom := ⟨fun x h k => by grind⟩
theorem noSlicesSelection_or_noSlicesState : Apart noSlicesSelection noSlicesState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2⟩
theorem noSlicesSelection_or_noSlicesStatus : Apart noSlicesSelection noSlicesStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem noSlicesSelection_or_noSlicesWaitsForRoom : Apart noSlicesSelection noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem noSlicesState_or_noSlicesStatus : Apart noSlicesState noSlicesStatus := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.1 k⟩
theorem noSlicesState_or_noSlicesWaitsForRoom : Apart noSlicesState noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.1 k.2.2⟩
theorem noSlicesStatus_or_noSlicesWaitsForRoom : Apart noSlicesStatus noSlicesWaitsForRoom := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem noT3521AtSwitchOff_or_startsT3521 : Apart noT3521AtSwitchOff startsT3521 := ⟨fun x h k => by grind⟩
theorem noT3521AtSwitchOff_or_unavailabilityStartsT3521 : Apart noT3521AtSwitchOff unavailabilityStartsT3521 := ⟨fun x h k => by grind⟩
theorem noT3526Otherwise_or_startsT3526AsReceived : Apart noT3526Otherwise startsT3526AsReceived := ⟨fun x h k => by grind⟩
theorem noT3526Otherwise_or_startsT3526WithOwnValue : Apart noT3526Otherwise startsT3526WithOwnValue := ⟨fun x h k => by grind⟩
theorem noT3526Otherwise_or_stopsT3526 : Apart noT3526Otherwise stopsT3526 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noT3526Otherwise_or_storesRejectedForArea : Apart noT3526Otherwise storesRejectedForArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noT3526Otherwise_or_storesRejectedForMaximum : Apart noT3526Otherwise storesRejectedForMaximum := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noT3526Otherwise_or_storesRejectedForNssaa : Apart noT3526Otherwise storesRejectedForNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noT3526Otherwise_or_storesRejectedForPlmn : Apart noT3526Otherwise storesRejectedForPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noT3526Otherwise_or_zeroBackOffNotRejected : Apart noT3526Otherwise zeroBackOffNotRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem noUasEps_or_noUasState : Apart noUasEps noUasState := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) k.2.2.1 h.2.2.2⟩
theorem noUasEps_or_noUasStatus : Apart noUasEps noUasStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem noUasState_or_noUasStatus : Apart noUasState noUasStatus := ⟨fun x h k => by exact Step.notVerb (by decide +kernel) h.2.2.1 k.2⟩
theorem notHereEmm_or_notHereForgetsArea : Apart notHereEmm notHereForgetsArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem notHereEmm_or_notHereForgetsIds : Apart notHereEmm notHereForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem notHereEmm_or_notHereForgetsPlmns : Apart notHereEmm notHereForgetsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem notHereEmm_or_notHereKeepsIds : Apart notHereEmm notHereKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem notHereEmm_or_notHereKeepsPlmns : Apart notHereEmm notHereKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem notHereEmm_or_notHereSatellite : Apart notHereEmm notHereSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem notHereEmm_or_notHereSearch : Apart notHereEmm notHereSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem notHereEmm_or_notHereStatus : Apart notHereEmm notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem notHereEmm_or_notHereTerrestrial : Apart notHereEmm notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem notHereForgetsArea_or_notHereForgetsIds : Apart notHereForgetsArea notHereForgetsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereForgetsArea_or_notHereForgetsPlmns : Apart notHereForgetsArea notHereForgetsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereForgetsArea_or_notHereKeepsIds : Apart notHereForgetsArea notHereKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereForgetsArea_or_notHereKeepsPlmns : Apart notHereForgetsArea notHereKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereForgetsArea_or_notHereSatellite : Apart notHereForgetsArea notHereSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereForgetsArea_or_notHereSearch : Apart notHereForgetsArea notHereSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem notHereForgetsArea_or_notHereStatus : Apart notHereForgetsArea notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereForgetsArea_or_notHereTerrestrial : Apart notHereForgetsArea notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereForgetsIds_or_notHereForgetsPlmns : Apart notHereForgetsIds notHereForgetsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsIds_or_notHereKeepsIds : Apart notHereForgetsIds notHereKeepsIds := ⟨fun x h k => by grind⟩
theorem notHereForgetsIds_or_notHereKeepsPlmns : Apart notHereForgetsIds notHereKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsIds_or_notHereSatellite : Apart notHereForgetsIds notHereSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsIds_or_notHereSearch : Apart notHereForgetsIds notHereSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem notHereForgetsIds_or_notHereStatus : Apart notHereForgetsIds notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsIds_or_notHereTerrestrial : Apart notHereForgetsIds notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsPlmns_or_notHereKeepsIds : Apart notHereForgetsPlmns notHereKeepsIds := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsPlmns_or_notHereKeepsPlmns : Apart notHereForgetsPlmns notHereKeepsPlmns := ⟨fun x h k => by grind⟩
theorem notHereForgetsPlmns_or_notHereSatellite : Apart notHereForgetsPlmns notHereSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsPlmns_or_notHereSearch : Apart notHereForgetsPlmns notHereSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem notHereForgetsPlmns_or_notHereStatus : Apart notHereForgetsPlmns notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereForgetsPlmns_or_notHereTerrestrial : Apart notHereForgetsPlmns notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereKeepsIds_or_notHereKeepsPlmns : Apart notHereKeepsIds notHereKeepsPlmns := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereKeepsIds_or_notHereSatellite : Apart notHereKeepsIds notHereSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereKeepsIds_or_notHereSearch : Apart notHereKeepsIds notHereSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem notHereKeepsIds_or_notHereStatus : Apart notHereKeepsIds notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereKeepsIds_or_notHereTerrestrial : Apart notHereKeepsIds notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereKeepsPlmns_or_notHereSatellite : Apart notHereKeepsPlmns notHereSatellite := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereKeepsPlmns_or_notHereSearch : Apart notHereKeepsPlmns notHereSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem notHereKeepsPlmns_or_notHereStatus : Apart notHereKeepsPlmns notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereKeepsPlmns_or_notHereTerrestrial : Apart notHereKeepsPlmns notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereSatellite_or_notHereSearch : Apart notHereSatellite notHereSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem notHereSatellite_or_notHereStatus : Apart notHereSatellite notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereSatellite_or_notHereTerrestrial : Apart notHereSatellite notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem notHereSearch_or_notHereStatus : Apart notHereSearch notHereStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereSearch_or_notHereTerrestrial : Apart notHereSearch notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem notHereStatus_or_notHereTerrestrial : Apart notHereStatus notHereTerrestrial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem nullOver3gpp_or_nullOverNon3gpp : Apart nullOver3gpp nullOverNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem nullOver3gpp_or_proceedsAsDetachAccept : Apart nullOver3gpp proceedsAsDetachAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem nullOverNon3gpp_or_proceedsAsDetachAccept : Apart nullOverNon3gpp proceedsAsDetachAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem onboardingEndsPlmn_or_onboardingEndsSnpn : Apart onboardingEndsPlmn onboardingEndsSnpn := ⟨fun x h k => by grind⟩
def onlyGiveExtendedCagList_with_onlyGiveExtendedRejected : Agree onlyGiveExtendedCagList onlyGiveExtendedRejected := ⟨{ facts := [(supportsExtendedCagList, true), (supportsExtendedRejectedNssai, true)], ies := [(0x71, []), (0x68, [])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_onlyGiveT3346 : Agree onlyGiveExtendedCagList onlyGiveT3346 := ⟨{ facts := [(supportsExtendedCagList, true), (congestionControl, true)], ies := [(0x71, []), (0x5f, [])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_otherCauseWithoutCag : Agree onlyGiveExtendedCagList otherCauseWithoutCag := ⟨{ facts := [(supportsExtendedCagList, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x71, [])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_providesMapped : Agree onlyGiveExtendedCagList providesMapped := ⟨{ facts := [(supportsExtendedCagList, true), (mappedRequired, true)], ies := [(0x71, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_regionalTaisViaSatellite : Agree onlyGiveExtendedCagList regionalTaisViaSatellite := ⟨{ facts := [(supportsExtendedCagList, true), (satelliteAccess, true)], ies := [(0x71, []), (0x1e, [])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_rejectedForNssaa : Agree onlyGiveExtendedCagList rejectedForNssaa := ⟨{ facts := [(supportsExtendedCagList, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x71, []), (0x6d, [])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_roamingTaisViaSatellite : Agree onlyGiveExtendedCagList roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedCagList, true), (satelliteAccess, true)], ies := [(0x71, []), (0x1d, [])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_updatesUtilization : Agree onlyGiveExtendedCagList updatesUtilization := ⟨{ facts := [(supportsExtendedCagList, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x71, []), (0x63, [0, 8])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_updatesUtilizationBySatellite : Agree onlyGiveExtendedCagList updatesUtilizationBySatellite := ⟨{ facts := [(supportsExtendedCagList, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x71, []), (0x63, [0, 32])] }, by decide +kernel⟩
def onlyGiveExtendedCagList_with_utilizationRestricts : Agree onlyGiveExtendedCagList utilizationRestricts := ⟨{ facts := [(supportsExtendedCagList, true)], ies := [(0x71, []), (0x63, [0, 8])] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_onlyGiveT3346 : Agree onlyGiveExtendedRejected onlyGiveT3346 := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (congestionControl, true)], ies := [(0x68, []), (0x5f, [])] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_otherCauseWithoutCag : Agree onlyGiveExtendedRejected otherCauseWithoutCag := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x68, [])] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_providesMapped : Agree onlyGiveExtendedRejected providesMapped := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (mappedRequired, true)], ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_regionalTaisViaSatellite : Agree onlyGiveExtendedRejected regionalTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], ies := [(0x68, []), (0x1e, [])] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_roamingTaisViaSatellite : Agree onlyGiveExtendedRejected roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (satelliteAccess, true)], ies := [(0x68, []), (0x1d, [])] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_updatesUtilization : Agree onlyGiveExtendedRejected updatesUtilization := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x68, []), (0x63, [0, 8])] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_updatesUtilizationBySatellite : Agree onlyGiveExtendedRejected updatesUtilizationBySatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x68, []), (0x63, [0, 32])] }, by decide +kernel⟩
def onlyGiveExtendedRejected_with_utilizationRestricts : Agree onlyGiveExtendedRejected utilizationRestricts := ⟨{ facts := [(supportsExtendedRejectedNssai, true)], ies := [(0x68, []), (0x63, [0, 8])] }, by decide +kernel⟩
def onlyGiveT3346_with_otherCauseWithoutCag : Agree onlyGiveT3346 otherCauseWithoutCag := ⟨{ facts := [(congestionControl, true), (supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x5f, [])] }, by decide +kernel⟩
def onlyGiveT3346_with_providesMapped : Agree onlyGiveT3346 providesMapped := ⟨{ facts := [(congestionControl, true), (mappedRequired, true)], ies := [(0x5f, []), (0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def onlyGiveT3346_with_regionalTaisViaSatellite : Agree onlyGiveT3346 regionalTaisViaSatellite := ⟨{ facts := [(congestionControl, true), (satelliteAccess, true)], ies := [(0x5f, []), (0x1e, [])] }, by decide +kernel⟩
def onlyGiveT3346_with_rejectedForNssaa : Agree onlyGiveT3346 rejectedForNssaa := ⟨{ facts := [(congestionControl, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x5f, []), (0x6d, [])] }, by decide +kernel⟩
def onlyGiveT3346_with_roamingTaisViaSatellite : Agree onlyGiveT3346 roamingTaisViaSatellite := ⟨{ facts := [(congestionControl, true), (satelliteAccess, true)], ies := [(0x5f, []), (0x1d, [])] }, by decide +kernel⟩
def onlyGiveT3346_with_updatesUtilization : Agree onlyGiveT3346 updatesUtilization := ⟨{ facts := [(congestionControl, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x5f, []), (0x63, [0, 8])] }, by decide +kernel⟩
def onlyGiveT3346_with_updatesUtilizationBySatellite : Agree onlyGiveT3346 updatesUtilizationBySatellite := ⟨{ facts := [(congestionControl, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x5f, []), (0x63, [0, 32])] }, by decide +kernel⟩
def onlyGiveT3346_with_utilizationRestricts : Agree onlyGiveT3346 utilizationRestricts := ⟨{ facts := [(congestionControl, true)], ies := [(0x5f, []), (0x63, [0, 8])] }, by decide +kernel⟩
def otherCauseWithoutCag_with_providesMapped : Agree otherCauseWithoutCag providesMapped := ⟨{ facts := [(supportsCag, false), (mappedRequired, true)], reason := cagRestrictions, cause := some 7, ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def otherCauseWithoutCag_with_regionalTaisViaSatellite : Agree otherCauseWithoutCag regionalTaisViaSatellite := ⟨{ facts := [(supportsCag, false), (satelliteAccess, true)], reason := cagRestrictions, cause := some 7, ies := [(0x1e, [])] }, by decide +kernel⟩
theorem otherCauseWithoutCag_or_rejectedForNssaa : Apart otherCauseWithoutCag rejectedForNssaa := ⟨fun x h k => by simp_all [nssaaFailure, cagRestrictions]⟩
def otherCauseWithoutCag_with_roamingTaisViaSatellite : Agree otherCauseWithoutCag roamingTaisViaSatellite := ⟨{ facts := [(supportsCag, false), (satelliteAccess, true)], reason := cagRestrictions, cause := some 7, ies := [(0x1d, [])] }, by decide +kernel⟩
theorem otherCauseWithoutCag_or_updatesUtilization : Apart otherCauseWithoutCag updatesUtilization := ⟨fun x h k => by simp_all [cagRestrictions, utilizationUpdate]⟩
theorem otherCauseWithoutCag_or_updatesUtilizationBySatellite : Apart otherCauseWithoutCag updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [cagRestrictions, utilizationUpdate]⟩
def otherCauseWithoutCag_with_utilizationRestricts : Agree otherCauseWithoutCag utilizationRestricts := ⟨{ facts := [(supportsCag, false)], reason := cagRestrictions, cause := some 7, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
def providesMapped_with_regionalTaisViaSatellite : Agree providesMapped regionalTaisViaSatellite := ⟨{ facts := [(mappedRequired, true), (satelliteAccess, true)], ies := [(0x68, []), (0x1e, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def providesMapped_with_rejectedForNssaa : Agree providesMapped rejectedForNssaa := ⟨{ facts := [(mappedRequired, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x68, []), (0x6d, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def providesMapped_with_roamingTaisViaSatellite : Agree providesMapped roamingTaisViaSatellite := ⟨{ facts := [(mappedRequired, true), (satelliteAccess, true)], ies := [(0x68, []), (0x1d, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def providesMapped_with_updatesUtilization : Agree providesMapped updatesUtilization := ⟨{ facts := [(mappedRequired, true), (supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x68, []), (0x63, [0, 8])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def providesMapped_with_updatesUtilizationBySatellite : Agree providesMapped updatesUtilizationBySatellite := ⟨{ facts := [(mappedRequired, true), (supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x68, []), (0x63, [0, 32])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
def providesMapped_with_utilizationRestricts : Agree providesMapped utilizationRestricts := ⟨{ facts := [(mappedRequired, true)], ies := [(0x68, []), (0x63, [0, 8])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }, by decide +kernel⟩
theorem reestablishesMa3gpp_or_reestablishesMaNon3gpp : Apart reestablishesMa3gpp reestablishesMaNon3gpp := ⟨fun x h k => by grind⟩
def reestablishesMa3gpp_with_reestablishesMaOfBoth : Agree reestablishesMa3gpp reestablishesMaOfBoth := ⟨{ facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (reregistrationDue .non, true)], deed := reestablishes, done := true }, by decide +kernel⟩
theorem reestablishesMa3gpp_or_reestablishesSessions3gpp : Apart reestablishesMa3gpp reestablishesSessions3gpp := ⟨fun x h k => by grind⟩
theorem reestablishesMa3gpp_or_reestablishesSessionsNon3gpp : Apart reestablishesMa3gpp reestablishesSessionsNon3gpp := ⟨fun x h k => by grind⟩
theorem reestablishesMa3gpp_or_restoresUserPlane3gpp : Apart reestablishesMa3gpp restoresUserPlane3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesMa3gpp_or_restoresUserPlaneBesidePdn : Apart reestablishesMa3gpp restoresUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesMa3gpp_or_restoresUserPlaneNon3gpp : Apart reestablishesMa3gpp restoresUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
def reestablishesMaNon3gpp_with_reestablishesMaOfBoth : Agree reestablishesMaNon3gpp reestablishesMaOfBoth := ⟨{ facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (reregistrationDue .gpp, true)], deed := reestablishes, done := true }, by decide +kernel⟩
theorem reestablishesMaNon3gpp_or_reestablishesSessions3gpp : Apart reestablishesMaNon3gpp reestablishesSessions3gpp := ⟨fun x h k => by grind⟩
theorem reestablishesMaNon3gpp_or_reestablishesSessionsNon3gpp : Apart reestablishesMaNon3gpp reestablishesSessionsNon3gpp := ⟨fun x h k => by grind⟩
theorem reestablishesMaNon3gpp_or_restoresUserPlane3gpp : Apart reestablishesMaNon3gpp restoresUserPlane3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesMaNon3gpp_or_restoresUserPlaneBesidePdn : Apart reestablishesMaNon3gpp restoresUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesMaNon3gpp_or_restoresUserPlaneNon3gpp : Apart reestablishesMaNon3gpp restoresUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesMaOfBoth_or_reestablishesSessions3gpp : Apart reestablishesMaOfBoth reestablishesSessions3gpp := ⟨fun x h k => by grind⟩
theorem reestablishesMaOfBoth_or_reestablishesSessionsNon3gpp : Apart reestablishesMaOfBoth reestablishesSessionsNon3gpp := ⟨fun x h k => by grind⟩
theorem reestablishesMaOfBoth_or_restoresUserPlane3gpp : Apart reestablishesMaOfBoth restoresUserPlane3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesMaOfBoth_or_restoresUserPlaneBesidePdn : Apart reestablishesMaOfBoth restoresUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesMaOfBoth_or_restoresUserPlaneNon3gpp : Apart reestablishesMaOfBoth restoresUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2.2⟩
def reestablishesSessions3gpp_with_reestablishesSessionsNon3gpp : Agree reestablishesSessions3gpp reestablishesSessionsNon3gpp := ⟨{ facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, false), (sessionOn .gpp, true), (over .non, true), (reregistrationDue .non, true), (sessionOn .non, true)], deed := reestablishes, done := true }, by decide +kernel⟩
theorem reestablishesSessions3gpp_or_restoresUserPlane3gpp : Apart reestablishesSessions3gpp restoresUserPlane3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesSessions3gpp_or_restoresUserPlaneBesidePdn : Apart reestablishesSessions3gpp restoresUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesSessions3gpp_or_restoresUserPlaneNon3gpp : Apart reestablishesSessions3gpp restoresUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesSessionsNon3gpp_or_restoresUserPlane3gpp : Apart reestablishesSessionsNon3gpp restoresUserPlane3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesSessionsNon3gpp_or_restoresUserPlaneBesidePdn : Apart reestablishesSessionsNon3gpp restoresUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem reestablishesSessionsNon3gpp_or_restoresUserPlaneNon3gpp : Apart reestablishesSessionsNon3gpp restoresUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
def regionalTaisViaSatellite_with_rejectedForNssaa : Agree regionalTaisViaSatellite rejectedForNssaa := ⟨{ facts := [(satelliteAccess, true), (supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x1e, []), (0x6d, [])] }, by decide +kernel⟩
def regionalTaisViaSatellite_with_updatesUtilization : Agree regionalTaisViaSatellite updatesUtilization := ⟨{ facts := [(supportsUtilizationControl, true), (satelliteAccess, false)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem registrationElsewhere_or_registrationOvertakesNetwork : Apart registrationElsewhere registrationOvertakesNetwork := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
def registrationElsewhere_with_registrationOvertakesUe : Agree registrationElsewhere registrationOvertakesUe := ⟨{ facts := [(underWay, true), (over .non, true), (requestFor .non, false), (peerUnderWay, true), (registrationType 1, true)], deed := continues registrationProcedure, done := true }, by decide +kernel⟩
def registrationElsewhere_with_yieldsToMobility : Agree registrationElsewhere yieldsToMobility := ⟨{ facts := [(underWay, true), (over .non, true), (requestFor .non, false), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true), (causeIs 11, true)], deed := continues registrationProcedure, done := true }, by decide +kernel⟩
theorem registrationOvertakesNetwork_or_registrationOvertakesUe : Apart registrationOvertakesNetwork registrationOvertakesUe := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
def registrationOvertakesNetwork_with_yieldsToMobility : Agree registrationOvertakesNetwork yieldsToMobility := ⟨{ facts := [(underWay, true), (registrationType 1, true), (over .gpp, true), (requestFor .gpp, true), (registrationType 2, true), (causeIs 11, true)], deed := aborts networkDeregistration, done := true }, by decide +kernel⟩
def registrationOvertakesUe_with_yieldsToMobility : Agree registrationOvertakesUe yieldsToMobility := ⟨{ facts := [(peerUnderWay, true), (registrationType 1, true), (underWay, true), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true), (causeIs 11, true)], deed := continues registrationProcedure, done := true }, by decide +kernel⟩
def rejectedForNssaa_with_roamingTaisViaSatellite : Agree rejectedForNssaa roamingTaisViaSatellite := ⟨{ facts := [(supportsExtendedRejectedNssai, false), (satelliteAccess, true)], reason := nssaaFailure, cause := some 62, ies := [(0x6d, []), (0x1d, [])] }, by decide +kernel⟩
theorem rejectedForNssaa_or_updatesUtilization : Apart rejectedForNssaa updatesUtilization := ⟨fun x h k => by simp_all [nssaaFailure, utilizationUpdate]⟩
theorem rejectedForNssaa_or_updatesUtilizationBySatellite : Apart rejectedForNssaa updatesUtilizationBySatellite := ⟨fun x h k => by simp_all [nssaaFailure, utilizationUpdate]⟩
def rejectedForNssaa_with_utilizationRestricts : Agree rejectedForNssaa utilizationRestricts := ⟨{ facts := [(supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x6d, []), (0x63, [0, 8])] }, by decide +kernel⟩
theorem releasesOthersInEmergency_or_sparesEmergencySession : Apart releasesOthersInEmergency sparesEmergencySession := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem repeatsAtExpiry_or_steeringDoesNotRepeat : Apart repeatsAtExpiry steeringDoesNotRepeat := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem repeatsAtExpiry_or_steeringGivesUpAtExpiry : Apart repeatsAtExpiry steeringGivesUpAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem reregisters_or_seeksHigherPriority : Apart reregisters seeksHigherPriority := ⟨fun x h k => by grind⟩
theorem reregistersOverOther_or_stops5gsmBackOff : Apart reregistersOverOther stops5gsmBackOff := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2.2.2.2⟩
theorem reregistersOverOther_or_stopsBackOffTimers : Apart reregistersOverOther stopsBackOffTimers := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; obtain ⟨_, _, hb, _, e2⟩ := k; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (m := [t3346, t3396, t3584, t3585].map stops) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) (Or.inl (e2 ▸ List.mem_map_of_mem hb))⟩
theorem reregistersOverOther_or_stopsEsmBackOff : Apart reregistersOverOther stopsEsmBackOff := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2.2.2.2.2⟩
theorem reregistersOverOther_or_treatsRequestOtherwise : Apart reregistersOverOther treatsRequestOtherwise := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2.2⟩
theorem reregistersOverOther_or_ueAccepts : Apart reregistersOverOther ueAccepts := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k⟩
theorem reregistersOverOther_or_ueDeregistered : Apart reregistersOverOther ueDeregistered := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k⟩
theorem reregistersOverOther_or_waitsForRelease : Apart reregistersOverOther waitsForRelease := ⟨fun x h k => by obtain ⟨_, _, _, a, _, _, _, e⟩ := h; exact Step.notBoth (l := [(initial (comesToSend registrationRequestName)).over a]) (by cases a <;> decide +kernel) (Or.inl (List.mem_singleton.mpr e)) k.2⟩
theorem restoresUserPlane3gpp_or_restoresUserPlaneBesidePdn : Apart restoresUserPlane3gpp restoresUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem restoresUserPlane3gpp_or_restoresUserPlaneNon3gpp : Apart restoresUserPlane3gpp restoresUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
def restoresUserPlaneBesidePdn_with_restoresUserPlaneNon3gpp : Agree restoresUserPlaneBesidePdn restoresUserPlaneNon3gpp := ⟨{ facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (pdnLeg, true), (sessionOn .non, true), (sessionOn .gpp, true)], deed := reestablishesUserPlane .non, done := true }, by decide +kernel⟩
def roamingTaisViaSatellite_with_updatesUtilization : Agree roamingTaisViaSatellite updatesUtilization := ⟨{ facts := [(supportsUtilizationControl, true), (satelliteAccess, false)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 8])] }, by decide +kernel⟩
theorem snpnForGoodList_or_snpnForGoodListLocalized : Apart snpnForGoodList snpnForGoodListLocalized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2.2⟩
theorem snpnForGoodList_or_snpnForGoodListLocalizedWithGins : Apart snpnForGoodList snpnForGoodListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem snpnForGoodList_or_snpnForGoodListOnboarding : Apart snpnForGoodList snpnForGoodListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodList_or_snpnForGoodListWithGins : Apart snpnForGoodList snpnForGoodListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodList_or_snpnForGoodSearch : Apart snpnForGoodList snpnForGoodSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem snpnForGoodList_or_snpnForGoodSelection : Apart snpnForGoodList snpnForGoodSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodList_or_snpnForGoodSelectionAny : Apart snpnForGoodList snpnForGoodSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodList_or_snpnForGoodStatus : Apart snpnForGoodList snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalized_or_snpnForGoodListLocalizedWithGins : Apart snpnForGoodListLocalized snpnForGoodListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2.2⟩
theorem snpnForGoodListLocalized_or_snpnForGoodListOnboarding : Apart snpnForGoodListLocalized snpnForGoodListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalized_or_snpnForGoodListWithGins : Apart snpnForGoodListLocalized snpnForGoodListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalized_or_snpnForGoodSearch : Apart snpnForGoodListLocalized snpnForGoodSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2⟩
theorem snpnForGoodListLocalized_or_snpnForGoodSelection : Apart snpnForGoodListLocalized snpnForGoodSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalized_or_snpnForGoodSelectionAny : Apart snpnForGoodListLocalized snpnForGoodSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalized_or_snpnForGoodStatus : Apart snpnForGoodListLocalized snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalizedWithGins_or_snpnForGoodListOnboarding : Apart snpnForGoodListLocalizedWithGins snpnForGoodListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalizedWithGins_or_snpnForGoodListWithGins : Apart snpnForGoodListLocalizedWithGins snpnForGoodListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalizedWithGins_or_snpnForGoodSearch : Apart snpnForGoodListLocalizedWithGins snpnForGoodSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem snpnForGoodListLocalizedWithGins_or_snpnForGoodSelection : Apart snpnForGoodListLocalizedWithGins snpnForGoodSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalizedWithGins_or_snpnForGoodSelectionAny : Apart snpnForGoodListLocalizedWithGins snpnForGoodSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListLocalizedWithGins_or_snpnForGoodStatus : Apart snpnForGoodListLocalizedWithGins snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListOnboarding_or_snpnForGoodListWithGins : Apart snpnForGoodListOnboarding snpnForGoodListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListOnboarding_or_snpnForGoodSearch : Apart snpnForGoodListOnboarding snpnForGoodSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForGoodListOnboarding_or_snpnForGoodSelection : Apart snpnForGoodListOnboarding snpnForGoodSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListOnboarding_or_snpnForGoodSelectionAny : Apart snpnForGoodListOnboarding snpnForGoodSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListOnboarding_or_snpnForGoodStatus : Apart snpnForGoodListOnboarding snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListWithGins_or_snpnForGoodSearch : Apart snpnForGoodListWithGins snpnForGoodSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForGoodListWithGins_or_snpnForGoodSelection : Apart snpnForGoodListWithGins snpnForGoodSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListWithGins_or_snpnForGoodSelectionAny : Apart snpnForGoodListWithGins snpnForGoodSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodListWithGins_or_snpnForGoodStatus : Apart snpnForGoodListWithGins snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodSearch_or_snpnForGoodSelection : Apart snpnForGoodSearch snpnForGoodSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodSearch_or_snpnForGoodSelectionAny : Apart snpnForGoodSearch snpnForGoodSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodSearch_or_snpnForGoodStatus : Apart snpnForGoodSearch snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodSelection_or_snpnForGoodSelectionAny : Apart snpnForGoodSelection snpnForGoodSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodSelection_or_snpnForGoodStatus : Apart snpnForGoodSelection snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForGoodSelectionAny_or_snpnForGoodStatus : Apart snpnForGoodSelectionAny snpnForGoodStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForNowList_or_snpnForNowListLocalized : Apart snpnForNowList snpnForNowListLocalized := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem snpnForNowList_or_snpnForNowListLocalizedWithGins : Apart snpnForNowList snpnForNowListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem snpnForNowList_or_snpnForNowListOnboarding : Apart snpnForNowList snpnForNowListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowList_or_snpnForNowListWithGins : Apart snpnForNowList snpnForNowListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowList_or_snpnForNowSearch : Apart snpnForNowList snpnForNowSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem snpnForNowList_or_snpnForNowSelection : Apart snpnForNowList snpnForNowSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowList_or_snpnForNowSelectionAny : Apart snpnForNowList snpnForNowSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowList_or_snpnForNowStatus : Apart snpnForNowList snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalized_or_snpnForNowListLocalizedWithGins : Apart snpnForNowListLocalized snpnForNowListLocalizedWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem snpnForNowListLocalized_or_snpnForNowListOnboarding : Apart snpnForNowListLocalized snpnForNowListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalized_or_snpnForNowListWithGins : Apart snpnForNowListLocalized snpnForNowListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalized_or_snpnForNowSearch : Apart snpnForNowListLocalized snpnForNowSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem snpnForNowListLocalized_or_snpnForNowSelection : Apart snpnForNowListLocalized snpnForNowSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalized_or_snpnForNowSelectionAny : Apart snpnForNowListLocalized snpnForNowSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalized_or_snpnForNowStatus : Apart snpnForNowListLocalized snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalizedWithGins_or_snpnForNowListOnboarding : Apart snpnForNowListLocalizedWithGins snpnForNowListOnboarding := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalizedWithGins_or_snpnForNowListWithGins : Apart snpnForNowListLocalizedWithGins snpnForNowListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalizedWithGins_or_snpnForNowSearch : Apart snpnForNowListLocalizedWithGins snpnForNowSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem snpnForNowListLocalizedWithGins_or_snpnForNowSelection : Apart snpnForNowListLocalizedWithGins snpnForNowSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalizedWithGins_or_snpnForNowSelectionAny : Apart snpnForNowListLocalizedWithGins snpnForNowSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListLocalizedWithGins_or_snpnForNowStatus : Apart snpnForNowListLocalizedWithGins snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem snpnForNowListOnboarding_or_snpnForNowListWithGins : Apart snpnForNowListOnboarding snpnForNowListWithGins := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowListOnboarding_or_snpnForNowSearch : Apart snpnForNowListOnboarding snpnForNowSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem snpnForNowListOnboarding_or_snpnForNowSelection : Apart snpnForNowListOnboarding snpnForNowSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowListOnboarding_or_snpnForNowSelectionAny : Apart snpnForNowListOnboarding snpnForNowSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowListOnboarding_or_snpnForNowStatus : Apart snpnForNowListOnboarding snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowListWithGins_or_snpnForNowSearch : Apart snpnForNowListWithGins snpnForNowSearch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem snpnForNowListWithGins_or_snpnForNowSelection : Apart snpnForNowListWithGins snpnForNowSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowListWithGins_or_snpnForNowSelectionAny : Apart snpnForNowListWithGins snpnForNowSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowListWithGins_or_snpnForNowStatus : Apart snpnForNowListWithGins snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowSearch_or_snpnForNowSelection : Apart snpnForNowSearch snpnForNowSelection := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem snpnForNowSearch_or_snpnForNowSelectionAny : Apart snpnForNowSearch snpnForNowSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem snpnForNowSearch_or_snpnForNowStatus : Apart snpnForNowSearch snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem snpnForNowSelection_or_snpnForNowSelectionAny : Apart snpnForNowSelection snpnForNowSelectionAny := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowSelection_or_snpnForNowStatus : Apart snpnForNowSelection snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem snpnForNowSelectionAny_or_snpnForNowStatus : Apart snpnForNowSelectionAny snpnForNowStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
def startsT3521_with_unavailabilityStartsT3521 : Agree startsT3521 unavailabilityStartsT3521 := ⟨{ facts := [(asksSwitchOff, false), (requestFor .gpp, true), (registered .gpp, true), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, deed := starts t3521, done := true }, by decide +kernel⟩
theorem startsT3526AsReceived_or_startsT3526WithOwnValue : Apart startsT3526AsReceived startsT3526WithOwnValue := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem startsT3526AsReceived_or_stopsT3526 : Apart startsT3526AsReceived stopsT3526 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem startsT3526AsReceived_or_storesRejectedForArea : Apart startsT3526AsReceived storesRejectedForArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem startsT3526AsReceived_or_storesRejectedForMaximum : Apart startsT3526AsReceived storesRejectedForMaximum := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem startsT3526AsReceived_or_storesRejectedForNssaa : Apart startsT3526AsReceived storesRejectedForNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem startsT3526AsReceived_or_storesRejectedForPlmn : Apart startsT3526AsReceived storesRejectedForPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem startsT3526AsReceived_or_zeroBackOffNotRejected : Apart startsT3526AsReceived zeroBackOffNotRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem startsT3526WithOwnValue_or_stopsT3526 : Apart startsT3526WithOwnValue stopsT3526 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem startsT3526WithOwnValue_or_storesRejectedForArea : Apart startsT3526WithOwnValue storesRejectedForArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem startsT3526WithOwnValue_or_storesRejectedForMaximum : Apart startsT3526WithOwnValue storesRejectedForMaximum := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem startsT3526WithOwnValue_or_storesRejectedForNssaa : Apart startsT3526WithOwnValue storesRejectedForNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem startsT3526WithOwnValue_or_storesRejectedForPlmn : Apart startsT3526WithOwnValue storesRejectedForPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem startsT3526WithOwnValue_or_zeroBackOffNotRejected : Apart startsT3526WithOwnValue zeroBackOffNotRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem steeringDoesNotRepeat_or_steeringGivesUpAtExpiry : Apart steeringDoesNotRepeat steeringGivesUpAtExpiry := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem stops5gsmBackOff_or_stopsBackOffTimers : Apart stops5gsmBackOff stopsBackOffTimers := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := k; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) h.2.2.2.2⟩
theorem stops5gsmBackOff_or_stopsEsmBackOff : Apart stops5gsmBackOff stopsEsmBackOff := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem stops5gsmBackOff_or_treatsRequestOtherwise : Apart stops5gsmBackOff treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem stops5gsmBackOff_or_ueAccepts : Apart stops5gsmBackOff ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem stops5gsmBackOff_or_ueDeregistered : Apart stops5gsmBackOff ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k⟩
theorem stops5gsmBackOff_or_waitsForRelease : Apart stops5gsmBackOff waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem stopsBackOffTimers_or_stopsEsmBackOff : Apart stopsBackOffTimers stopsEsmBackOff := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := h; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) k.2.2.2.2.2⟩
theorem stopsBackOffTimers_or_treatsRequestOtherwise : Apart stopsBackOffTimers treatsRequestOtherwise := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := h; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) k.2.2⟩
theorem stopsBackOffTimers_or_ueAccepts : Apart stopsBackOffTimers ueAccepts := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := h; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) k⟩
theorem stopsBackOffTimers_or_ueDeregistered : Apart stopsBackOffTimers ueDeregistered := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := h; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) k⟩
theorem stopsBackOffTimers_or_waitsForRelease : Apart stopsBackOffTimers waitsForRelease := ⟨fun x h k => by obtain ⟨_, _, ha, _, e⟩ := h; exact Step.notBoth (l := [t3346, t3396, t3584, t3585].map stops) (by decide +kernel) (Or.inl (e ▸ List.mem_map_of_mem ha)) k.2⟩
theorem stopsEsmBackOff_or_treatsRequestOtherwise : Apart stopsEsmBackOff treatsRequestOtherwise := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem stopsEsmBackOff_or_ueAccepts : Apart stopsEsmBackOff ueAccepts := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k⟩
theorem stopsEsmBackOff_or_ueDeregistered : Apart stopsEsmBackOff ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k⟩
theorem stopsEsmBackOff_or_waitsForRelease : Apart stopsEsmBackOff waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem stopsT3519AtAccept_or_stopsT3521AtAccept : Apart stopsT3519AtAccept stopsT3521AtAccept := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k⟩
theorem stopsT3526_or_storesRejectedForArea : Apart stopsT3526 storesRejectedForArea := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem stopsT3526_or_storesRejectedForMaximum : Apart stopsT3526 storesRejectedForMaximum := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem stopsT3526_or_storesRejectedForNssaa : Apart stopsT3526 storesRejectedForNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem stopsT3526_or_storesRejectedForPlmn : Apart stopsT3526 storesRejectedForPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem stopsT3526_or_zeroBackOffNotRejected : Apart stopsT3526 zeroBackOffNotRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem storesRegional_or_storesRoaming : Apart storesRegional storesRoaming := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem storesRegional_or_utilizationInstead : Apart storesRegional utilizationInstead := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem storesRejectedForArea_or_storesRejectedForMaximum : Apart storesRejectedForArea storesRejectedForMaximum := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem storesRejectedForArea_or_storesRejectedForNssaa : Apart storesRejectedForArea storesRejectedForNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem storesRejectedForArea_or_storesRejectedForPlmn : Apart storesRejectedForArea storesRejectedForPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem storesRejectedForArea_or_zeroBackOffNotRejected : Apart storesRejectedForArea zeroBackOffNotRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem storesRejectedForMaximum_or_storesRejectedForNssaa : Apart storesRejectedForMaximum storesRejectedForNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem storesRejectedForMaximum_or_storesRejectedForPlmn : Apart storesRejectedForMaximum storesRejectedForPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem storesRejectedForMaximum_or_zeroBackOffNotRejected : Apart storesRejectedForMaximum zeroBackOffNotRejected := ⟨fun x h k => by grind⟩
theorem storesRejectedForNssaa_or_storesRejectedForPlmn : Apart storesRejectedForNssaa storesRejectedForPlmn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem storesRejectedForNssaa_or_zeroBackOffNotRejected : Apart storesRejectedForNssaa zeroBackOffNotRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem storesRejectedForPlmn_or_zeroBackOffNotRejected : Apart storesRejectedForPlmn zeroBackOffNotRejected := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem storesRoaming_or_utilizationInstead : Apart storesRoaming utilizationInstead := ⟨fun x h k => by grind⟩
theorem suspendedMayLeaveLocally_or_suspendedStartsWait : Apart suspendedMayLeaveLocally suspendedStartsWait := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem suspendedMayLeaveLocally_or_suspendedStopsT3521 : Apart suspendedMayLeaveLocally suspendedStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem suspendedMayLeaveLocally_or_suspendedWaits : Apart suspendedMayLeaveLocally suspendedWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem suspendedStartsWait_or_suspendedStopsT3521 : Apart suspendedStartsWait suspendedStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem suspendedStartsWait_or_suspendedWaits : Apart suspendedStartsWait suspendedWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem suspendedStopsT3521_or_suspendedWaits : Apart suspendedStopsT3521 suspendedWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem taiChangeAborts_or_taiChangeLeavesLocally : Apart taiChangeAborts taiChangeLeavesLocally := ⟨fun x h k => by simp_all⟩
theorem taiChangeAborts_or_taiChangeStopsT3521 : Apart taiChangeAborts taiChangeStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2⟩
theorem taiChangeAborts_or_taiChangeWaits : Apart taiChangeAborts taiChangeWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem taiChangeLeavesLocally_or_taiChangeStopsT3521 : Apart taiChangeLeavesLocally taiChangeStopsT3521 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem taiChangeLeavesLocally_or_taiChangeWaits : Apart taiChangeLeavesLocally taiChangeWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem taiChangeStopsT3521_or_taiChangeWaits : Apart taiChangeStopsT3521 taiChangeWaits := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2⟩
theorem treatsRequestOtherwise_or_ueDeregistered : Apart treatsRequestOtherwise ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem treatsRequestOtherwise_or_waitsForRelease : Apart treatsRequestOtherwise waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem ueAcceptContent_or_ueRequestDirection : Apart ueAcceptContent ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem ueAcceptContent_or_ueRequestMandatory : Apart ueAcceptContent ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem ueAcceptContent_or_ueRequestOptional : Apart ueAcceptContent ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem ueAcceptDirection_or_ueRequestDirection : Apart ueAcceptDirection ueRequestDirection := ⟨fun x h k => by simp_all⟩
theorem ueAcceptDirection_or_ueRequestMandatory : Apart ueAcceptDirection ueRequestMandatory := ⟨fun x h k => by simp_all⟩
theorem ueAcceptDirection_or_ueRequestOptional : Apart ueAcceptDirection ueRequestOptional := ⟨fun x h k => by simp_all⟩
theorem ueAccepts_or_ueDeregistered : Apart ueAccepts ueDeregistered := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem ueAccepts_or_waitsForRelease : Apart ueAccepts waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedFreesUserPlaneBesidePdn : Apart ueAskedFreesUserPlane3gpp ueAskedFreesUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedFreesUserPlaneNon3gpp : Apart ueAskedFreesUserPlane3gpp ueAskedFreesUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedKeepsOtherSessions : Apart ueAskedFreesUserPlane3gpp ueAskedKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedLeavesMulticast : Apart ueAskedFreesUserPlane3gpp ueAskedLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedReleasesMa3gpp : Apart ueAskedFreesUserPlane3gpp ueAskedReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedReleasesMaNon3gpp : Apart ueAskedFreesUserPlane3gpp ueAskedReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedReleasesMaOnBoth : Apart ueAskedFreesUserPlane3gpp ueAskedReleasesMaOnBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem ueAskedFreesUserPlane3gpp_or_ueAskedReleasesSessions : Apart ueAskedFreesUserPlane3gpp ueAskedReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
def ueAskedFreesUserPlaneBesidePdn_with_ueAskedFreesUserPlaneNon3gpp : Agree ueAskedFreesUserPlaneBesidePdn ueAskedFreesUserPlaneNon3gpp := ⟨{ facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true), (requestFor .gpp, false), (sessionOn .gpp, true)], deed := releasesUserPlane .non, done := true }, by decide +kernel⟩
theorem ueAskedFreesUserPlaneBesidePdn_or_ueAskedKeepsOtherSessions : Apart ueAskedFreesUserPlaneBesidePdn ueAskedKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem ueAskedFreesUserPlaneBesidePdn_or_ueAskedLeavesMulticast : Apart ueAskedFreesUserPlaneBesidePdn ueAskedLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem ueAskedFreesUserPlaneBesidePdn_or_ueAskedReleasesMa3gpp : Apart ueAskedFreesUserPlaneBesidePdn ueAskedReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem ueAskedFreesUserPlaneBesidePdn_or_ueAskedReleasesMaNon3gpp : Apart ueAskedFreesUserPlaneBesidePdn ueAskedReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem ueAskedFreesUserPlaneBesidePdn_or_ueAskedReleasesMaOnBoth : Apart ueAskedFreesUserPlaneBesidePdn ueAskedReleasesMaOnBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem ueAskedFreesUserPlaneBesidePdn_or_ueAskedReleasesSessions : Apart ueAskedFreesUserPlaneBesidePdn ueAskedReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem ueAskedFreesUserPlaneNon3gpp_or_ueAskedKeepsOtherSessions : Apart ueAskedFreesUserPlaneNon3gpp ueAskedKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2⟩
theorem ueAskedFreesUserPlaneNon3gpp_or_ueAskedLeavesMulticast : Apart ueAskedFreesUserPlaneNon3gpp ueAskedLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem ueAskedFreesUserPlaneNon3gpp_or_ueAskedReleasesMa3gpp : Apart ueAskedFreesUserPlaneNon3gpp ueAskedReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2⟩
theorem ueAskedFreesUserPlaneNon3gpp_or_ueAskedReleasesMaNon3gpp : Apart ueAskedFreesUserPlaneNon3gpp ueAskedReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2.2.2⟩
theorem ueAskedFreesUserPlaneNon3gpp_or_ueAskedReleasesMaOnBoth : Apart ueAskedFreesUserPlaneNon3gpp ueAskedReleasesMaOnBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem ueAskedFreesUserPlaneNon3gpp_or_ueAskedReleasesSessions : Apart ueAskedFreesUserPlaneNon3gpp ueAskedReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2⟩
theorem ueAskedKeepsOtherSessions_or_ueAskedLeavesMulticast : Apart ueAskedKeepsOtherSessions ueAskedLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem ueAskedKeepsOtherSessions_or_ueAskedReleasesMa3gpp : Apart ueAskedKeepsOtherSessions ueAskedReleasesMa3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem ueAskedKeepsOtherSessions_or_ueAskedReleasesMaNon3gpp : Apart ueAskedKeepsOtherSessions ueAskedReleasesMaNon3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem ueAskedKeepsOtherSessions_or_ueAskedReleasesMaOnBoth : Apart ueAskedKeepsOtherSessions ueAskedReleasesMaOnBoth := ⟨fun x h k => by grind [Access.all]⟩
theorem ueAskedKeepsOtherSessions_or_ueAskedReleasesSessions : Apart ueAskedKeepsOtherSessions ueAskedReleasesSessions := ⟨fun x h k => by grind [Access.all]⟩
theorem ueAskedLeavesMulticast_or_ueAskedReleasesMa3gpp : Apart ueAskedLeavesMulticast ueAskedReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueAskedLeavesMulticast_or_ueAskedReleasesMaNon3gpp : Apart ueAskedLeavesMulticast ueAskedReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem ueAskedLeavesMulticast_or_ueAskedReleasesMaOnBoth : Apart ueAskedLeavesMulticast ueAskedReleasesMaOnBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2⟩
theorem ueAskedLeavesMulticast_or_ueAskedReleasesSessions : Apart ueAskedLeavesMulticast ueAskedReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem ueAskedReleasesMa3gpp_or_ueAskedReleasesMaNon3gpp : Apart ueAskedReleasesMa3gpp ueAskedReleasesMaNon3gpp := ⟨fun x h k => by grind⟩
def ueAskedReleasesMa3gpp_with_ueAskedReleasesMaOnBoth : Agree ueAskedReleasesMa3gpp ueAskedReleasesMaOnBoth := ⟨{ facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true), (requestFor .non, true)], deed := releases, done := true }, by decide +kernel⟩
theorem ueAskedReleasesMa3gpp_or_ueAskedReleasesSessions : Apart ueAskedReleasesMa3gpp ueAskedReleasesSessions := ⟨fun x h k => by grind⟩
def ueAskedReleasesMaNon3gpp_with_ueAskedReleasesMaOnBoth : Agree ueAskedReleasesMaNon3gpp ueAskedReleasesMaOnBoth := ⟨{ facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true), (requestFor .gpp, true)], deed := releases, done := true }, by decide +kernel⟩
theorem ueAskedReleasesMaNon3gpp_or_ueAskedReleasesSessions : Apart ueAskedReleasesMaNon3gpp ueAskedReleasesSessions := ⟨fun x h k => by grind⟩
theorem ueAskedReleasesMaOnBoth_or_ueAskedReleasesSessions : Apart ueAskedReleasesMaOnBoth ueAskedReleasesSessions := ⟨fun x h k => by grind⟩
theorem ueDeregistered_or_waitsForRelease : Apart ueDeregistered waitsForRelease := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem ueFreesUserPlane3gpp_or_ueFreesUserPlaneBesidePdn : Apart ueFreesUserPlane3gpp ueFreesUserPlaneBesidePdn := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlane3gpp_or_ueFreesUserPlaneNon3gpp : Apart ueFreesUserPlane3gpp ueFreesUserPlaneNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlane3gpp_or_ueKeepsOtherSessions : Apart ueFreesUserPlane3gpp ueKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem ueFreesUserPlane3gpp_or_ueLeavesMulticast : Apart ueFreesUserPlane3gpp ueLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlane3gpp_or_ueReleasesMa3gpp : Apart ueFreesUserPlane3gpp ueReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlane3gpp_or_ueReleasesMaNon3gpp : Apart ueFreesUserPlane3gpp ueReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem ueFreesUserPlane3gpp_or_ueReleasesSessions : Apart ueFreesUserPlane3gpp ueReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
def ueFreesUserPlaneBesidePdn_with_ueFreesUserPlaneNon3gpp : Agree ueFreesUserPlaneBesidePdn ueFreesUserPlaneNon3gpp := ⟨{ facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true), (sessionOn .gpp, true)], deed := releasesUserPlane .non, done := true }, by decide +kernel⟩
theorem ueFreesUserPlaneBesidePdn_or_ueKeepsOtherSessions : Apart ueFreesUserPlaneBesidePdn ueKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem ueFreesUserPlaneBesidePdn_or_ueLeavesMulticast : Apart ueFreesUserPlaneBesidePdn ueLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlaneBesidePdn_or_ueReleasesMa3gpp : Apart ueFreesUserPlaneBesidePdn ueReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlaneBesidePdn_or_ueReleasesMaNon3gpp : Apart ueFreesUserPlaneBesidePdn ueReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem ueFreesUserPlaneBesidePdn_or_ueReleasesSessions : Apart ueFreesUserPlaneBesidePdn ueReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem ueFreesUserPlaneNon3gpp_or_ueKeepsOtherSessions : Apart ueFreesUserPlaneNon3gpp ueKeepsOtherSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2⟩
theorem ueFreesUserPlaneNon3gpp_or_ueLeavesMulticast : Apart ueFreesUserPlaneNon3gpp ueLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlaneNon3gpp_or_ueReleasesMa3gpp : Apart ueFreesUserPlaneNon3gpp ueReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueFreesUserPlaneNon3gpp_or_ueReleasesMaNon3gpp : Apart ueFreesUserPlaneNon3gpp ueReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem ueFreesUserPlaneNon3gpp_or_ueReleasesSessions : Apart ueFreesUserPlaneNon3gpp ueReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem ueKeepsOtherSessions_or_ueLeavesMulticast : Apart ueKeepsOtherSessions ueLeavesMulticast := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2.2.2⟩
theorem ueKeepsOtherSessions_or_ueReleasesMa3gpp : Apart ueKeepsOtherSessions ueReleasesMa3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem ueKeepsOtherSessions_or_ueReleasesMaNon3gpp : Apart ueKeepsOtherSessions ueReleasesMaNon3gpp := ⟨fun x h k => by grind [Access.all]⟩
theorem ueKeepsOtherSessions_or_ueReleasesSessions : Apart ueKeepsOtherSessions ueReleasesSessions := ⟨fun x h k => by grind [Access.all]⟩
theorem ueLeavesMulticast_or_ueReleasesMa3gpp : Apart ueLeavesMulticast ueReleasesMa3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2⟩
theorem ueLeavesMulticast_or_ueReleasesMaNon3gpp : Apart ueLeavesMulticast ueReleasesMaNon3gpp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2.2.2.2.2⟩
theorem ueLeavesMulticast_or_ueReleasesSessions : Apart ueLeavesMulticast ueReleasesSessions := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.2⟩
theorem ueReleasesMa3gpp_or_ueReleasesMaNon3gpp : Apart ueReleasesMa3gpp ueReleasesMaNon3gpp := ⟨fun x h k => by grind⟩
theorem ueReleasesMa3gpp_or_ueReleasesSessions : Apart ueReleasesMa3gpp ueReleasesSessions := ⟨fun x h k => by grind⟩
theorem ueReleasesMaNon3gpp_or_ueReleasesSessions : Apart ueReleasesMaNon3gpp ueReleasesSessions := ⟨fun x h k => by grind⟩
theorem updatesUtilization_or_updatesUtilizationBySatellite : Apart updatesUtilization updatesUtilizationBySatellite := ⟨fun x h k => by simp_all⟩
theorem usimInvalidFor5gs_or_usimInvalidForNonEps : Apart usimInvalidFor5gs usimInvalidForNonEps := ⟨fun x h k => by simp_all [usimFor5gs, usimForNonEps]⟩
theorem usimInvalidFor5gs_or_usimInvalidForSnpn : Apart usimInvalidFor5gs usimInvalidForSnpn := ⟨fun x h k => by simp_all [usimFor5gs, usimForSnpn]⟩
theorem usimInvalidForNonEps_or_usimInvalidForSnpn : Apart usimInvalidForNonEps usimInvalidForSnpn := ⟨fun x h k => by simp_all [usimForNonEps, usimForSnpn]⟩

end FiveG.Nas
