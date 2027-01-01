import FiveG.NrIdle.OnlyThen
import FiveG.NrIdle.Overview
import FiveG.NrIdle.Priorities
import FiveG.NrIdle.MeasurementOptions
import FiveG.NrIdle.Reports
import FiveG.NrIdle.Cells
import FiveG.NrIdle.Measurements
import FiveG.NrIdle.Slices

/-! Pairs of rules of 38.304 that no example brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.NrIdle
open FiveG.Nas

/-! ## Situations -/

/-- The UE may act at once, and has to at the latest when MICO mode ends: it acts just then. -/
def micoMayActAtOnce_with_micoActsAtTheEnd : Agree micoMayActAtOnce micoActsAtTheEnd := ⟨{ deed := expiryAction, known := [micoEnds, Nas.micoMode, expiredDuringMico] }, by decide +kernel⟩
/-- A UE that has chosen a cell by cell selection, and one by reselection, registers in the same way. -/
def registersInChosenCell_with_registersOutsideAreas : Agree registersInChosenCell registersOutsideAreas := ⟨{ deed := registers, known := [cellChosen, cellReselected, registrationNecessary] }, by decide +kernel⟩
/-- An exclude-listed cell whose exclusion of 5.2.4.4 also still runs, and that the UE leaves out. -/
def excludedCellsStayOut_with_notCandidates : Agree excludedCellsStayOut notCandidates := ⟨{ deed := considersCandidate, done := false, known := [excludedForNow, excludeListed] }, by decide +kernel⟩
/-- A frequency without the MBS service that is also deprioritised while T325 runs. -/
def mayBeLowest_with_mustBeLowest : Agree mayBeLowest mustBeLowest :=
  ⟨{ deed := considersFrequency lowest, known := [t325Runs, deprioritisedFrequency, sharedSpectrum, bestNotCandidate, secondAlsoUnsuitable] }, by decide +kernel⟩
/-- The SIB1 request configuration is missing, and the MIB does not allow the frequency: up to 300 seconds for the cell, 300 seconds for the others. -/
def barredFrequencyExcluded_with_mayExcludeBarredCell : Agree barredFrequencyExcluded mayExcludeBarredCell := ⟨{ reason := noSib1Request, seconds := 100, others := 300, mibAllows := false }, by decide +kernel⟩

/-! ## Never together -/

theorem suitable_is_not_acceptable : suitable ≠ acceptable := by decide +kernel
theorem suitableCells_apart_acceptableCells : Apart suitableCells acceptableCells := ⟨fun _ h k => suitable_is_not_acceptable (h.2.symm.trans k.2.1)⟩
theorem suitableCells_apart_exemptedForEmergencyCalls : Apart suitableCells exemptedForEmergencyCalls := ⟨fun _ h k => suitable_is_not_acceptable (h.2.symm.trans k.2.1)⟩
theorem barredFrequencyExcluded_apart_maySelectSameFrequency : Apart barredFrequencyExcluded maySelectSameFrequency := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k)⟩
theorem mayChooseMrOrLr_apart_usesLrWhenRelaxed : Apart mayChooseMrOrLr usesLrWhenRelaxed := ⟨fun _ h k => h k⟩
theorem noRegistrationWithoutNeed_apart_registersInChosenCell : Apart noRegistrationWithoutNeed registersInChosenCell := ⟨fun _ h k => k.2.2.1 h⟩
theorem noRegistrationWithoutNeed_apart_registersOutsideAreas : Apart noRegistrationWithoutNeed registersOutsideAreas := ⟨fun _ h k => k.2.2.1 h⟩
theorem stopIsNoStart : stopsOffloadToLr ∉ [relaxesOnMr, offloadsToLr] := by decide +kernel
theorem lowPowerOnlyThen_apart_offloadingStops : Apart lowPowerOnlyThen offloadingStops := ⟨fun _ h k => stopIsNoStart (k.1 ▸ h.1)⟩
theorem mayUseLowPower_apart_offloadingStops : Apart mayUseLowPower offloadingStops := ⟨fun _ h k => stopIsNoStart (k.1 ▸ h.1)⟩
theorem higherIsNoOther : higherFrequencies ∉ [intraFrequency, otherFrequencies] := by decide +kernel
theorem mayOmitMeasurements_apart_measuresWhenNeeded : Apart mayOmitMeasurements measuresWhenNeeded := ⟨fun _ h k => match h, k.2.2 with
  | .inl s, _ => Bool.noConfusion (s.symm.trans k.2.1)
  | .inr a, .inl b => higherIsNoOther (b ▸ a.1)
  | .inr a, .inr b => Bool.noConfusion (a.2.symm.trans b.2)⟩
theorem mayReadMoreCells_apart_mayReadOnlyStrongest : Apart mayReadMoreCells mayReadOnlyStrongest := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.2.1)⟩
theorem mayReadOnlyStrongest_apart_readsStrongestCell : Apart mayReadOnlyStrongest readsStrongestCell := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem manualSelectionReport_apart_qualityIsReported : Apart manualSelectionReport qualityIsReported := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k.2.2)⟩
theorem manualSelectionReport_apart_sameQualityInACell : Apart manualSelectionReport sameQualityInACell := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k.2.1)⟩
theorem sameFrequencyOnlyLicensed : ∀ r ∈ networkReasons, ∀ seconds, CandidatesExcluded.excluded ⟨r, sameFrequency, true, false, seconds⟩ = false := by
  intro r h seconds
  simp only [networkReasons, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> subst h <;> rfl
theorem considersOthersInSharedSpectrum_apart_excludesUnsuitableCells : Apart considersOthersInSharedSpectrum excludesUnsuitableCells := ⟨by
  rintro ⟨r, w, n, l, s⟩ ⟨hn, hl, hr, hw⟩ k
  dsimp only at hn hl hr hw
  subst hn hl hw
  exact Bool.noConfusion (k.symm.trans (sameFrequencyOnlyLicensed r hr s))⟩

theorem mayBeHighest_apart_noOtherHighest : Apart mayBeHighest noOtherHighest := ⟨fun _ h k => k.1 h⟩
theorem mustBeLowest_apart_noOtherLowest : Apart mustBeLowest noOtherLowest := ⟨fun _ h k => k.1 h⟩
theorem mayBeLowest_apart_noOtherLowest : Apart mayBeLowest noOtherLowest := ⟨fun _ h k => k.2 h⟩

end FiveG.NrIdle
