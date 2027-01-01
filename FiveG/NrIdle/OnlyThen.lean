import FiveG.NrIdle.Priorities

/-! What the priorities and the measurements of 38.304 exclude (5.2.4.1, 5.2.4.9.0). -/
namespace FiveG.NrIdle
open FiveG.Nas

def noFrequencyForBothSidelinks := fact "unable to find a frequency that provides the configurations of both NR sidelink and V2X sidelink communication"
def leavesOutFrequency := performs "omission of the measurements on a frequency, as 5.2.4.2 would allow"

/-- The UE considers no frequency to be of the highest priority outside the cases that the clause gives: those for an Aerial UE, for sidelink, for ranging, for a UE on a vehicle with a mobile-IAB cell and for MBS broadcast; for a UE configured for both kinds of sidelink communication that finds no frequency for both, one for either of them too. -/
abbrev noOtherHighest : Rule (IdleDeed [considersFrequency highest]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ ((x.is aerialUe ∧ x.is uavPrioritized ∧ (¬ x.is uavAltitudeRange ∨ x.is withinUavAltitude)) ∨ (x.is configuredForNrSidelink ∧ x.is configuredForV2x ∧ x.is providesNrSidelink ∧ x.is providesV2x) ∨ (x.is configuredForNrSidelink ∧ ¬ x.is configuredForV2x ∧ x.is providesNrSidelink) ∨ (x.is configuredForV2x ∧ ¬ x.is configuredForNrSidelink ∧ x.is providesV2x) ∨ (x.is configuredForRanging ∧ x.is providesRanging) ∨ (x.is vehicleUe ∧ x.is bestCellIsMobileIab) ∨ (x.is mbsProvidedThere ∧ x.is mbsOnlyThere ∧ x.is wantsMbs ∧ x.is duringMbsSession ∧ x.is sib20Scheduled ∧ (x.is mbsBroadcastCapable ∨ (x.is mbsIsaCapable ∧ x.is onNtnCellWithIsa ∧ x.is withinIsa)) ∧ (x.is fsaiInSib21AndUsd ∨ (x.is frequencyInUsd ∧ (x.is noSib21 ∨ x.is sib21WithoutMapping))))) ∧ ¬ (x.is configuredForNrSidelink ∧ x.is configuredForV2x ∧ x.is noFrequencyForBothSidelinks ∧ (x.is providesNrSidelink ∨ x.is providesV2x))
  demands x := x.done = false
  respected := { deed := considersFrequency highest, done := false, known := [aerialUe] }
  broken := { deed := considersFrequency highest, known := [aerialUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherHighest.watch : Watch noOtherHighest where read := occasions [considersFrequency highest]

/-- The UE considers no frequency to be of the lowest priority outside the cases that the clause gives: dedicated priorities only for other frequencies, a deprioritisation while T325 runs, a frequency without the MBS broadcast service wanted, and shared spectrum channel access. -/
abbrev noOtherLowest : Rule (IdleDeed [considersFrequency lowest]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ ((x.is campedNormally ∧ x.is dedicatedOnlyForOthers ∧ x.is currentFrequency) ∨ (x.is t325Runs ∧ (x.is deprioritisedFrequency ∨ x.is deprioritisedNr))) ∧ ¬ ((x.is mbsNotReceivableThere ∧ x.is wantsMbs ∧ x.is duringMbsSession ∧ x.is sib20OnMbsFrequency ∧ (x.is mbsBroadcastCapable ∨ (x.is mbsIsaCapable ∧ x.is onNtnCellWithIsa ∧ ¬ x.is withinIsa)) ∧ (x.is fsaiInSib21AndUsd ∨ (x.is frequencyInUsd ∧ (x.is noSib21 ∨ x.is sib21WithoutMapping)))) ∨ (x.is sharedSpectrum ∧ x.is bestNotCandidate ∧ x.is secondAlsoUnsuitable))
  demands x := x.done = false
  respected := { deed := considersFrequency lowest, done := false, known := [campedNormally, currentFrequency] }
  broken := { deed := considersFrequency lowest, known := [campedNormally, currentFrequency] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherLowest.watch : Watch noOtherLowest where read := occasions [considersFrequency lowest]

/-- The UE does not leave out the measurements on a frequency of VarMeasIdleConfig that it can use together with the serving frequency for dual connectivity or carrier aggregation. -/
abbrev measuresIdleConfigFrequencies : Rule (IdleDeed [leavesOutFrequency]) where
  sources := [⟨"38.304", "5.2.4.9.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inIdleConfigWithCa
  demands x := x.done = false
  respected := { deed := leavesOutFrequency, done := false, known := [inIdleConfigWithCa] }
  broken := { deed := leavesOutFrequency, known := [inIdleConfigWithCa] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measuresIdleConfigFrequencies.watch : Watch measuresIdleConfigFrequencies where read := occasions [leavesOutFrequency]

def idleOnlyThenScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, aerialUe), (.omission, considersFrequency highest)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, campedNormally), (.fact, currentFrequency), (.omission, considersFrequency lowest)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, inIdleConfigWithCa), (.omission, leavesOutFrequency)]

def idleOnlyThenSubject : Subject where
  title := "38.304: priorities and omissions that the text excludes"
  members := [⟨noOtherHighest.watch⟩, ⟨noOtherLowest.watch⟩, ⟨measuresIdleConfigFrequencies.watch⟩]
  scenario := idleOnlyThenScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
