import FiveG.NetworkSelection.Events

/-! Signal level enhanced network selection: when it applies (23.122 3.11). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- A phone supporting NB-IoT, GERAN EC-GSM-IoT, or Category M1 or M2 of E-UTRA, applies signal level enhanced network selection when it is in automatic PLMN selection mode, supports the "Operator controlled signal threshold per access technology", is configured for using it both in the ME and in the USIM, and this threshold is configured in the USIM. It applies only to these access technologies. -/
abbrev senseApplied : Rule (IdleDeed [senseUse]) where
  sources := [⟨"23.122", "3.11"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = (x.is supportsIotTechnology && x.is automaticMode && x.is supportsThresholds && x.is senseInMe && x.is senseInUsim && x.is thresholdsInUsim)
  respected := { deed := senseUse, known := [supportsIotTechnology, automaticMode, supportsThresholds, senseInMe, senseInUsim, thresholdsInUsim] }
  broken := { deed := senseUse, done := false, known := [supportsIotTechnology, automaticMode, supportsThresholds, senseInMe, senseInUsim, thresholdsInUsim] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def senseApplied.watch : Watch senseApplied where read := occasions [senseUse]

/-- When applicable, the threshold of an access technology applies to all allowable PLMNs with this access technology. -/
abbrev thresholdForAllPlmns : Rule (IdleDeed [appliesThreshold]) where
  sources := [⟨"23.122", "3.11"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is senseApplicable ∧ x.is aboutListedTechnology
  demands x := x.done = true
  respected := { deed := appliesThreshold, known := [senseApplicable, aboutListedTechnology] }
  broken := { deed := appliesThreshold, done := false, known := [senseApplicable, aboutListedTechnology] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdForAllPlmns.watch : Watch thresholdForAllPlmns where read := occasions [appliesThreshold]

/-- After a USAT REFRESH command indicates that the "Operator controlled signal threshold per access technology" stored in the USIM has been updated, a phone that applies signal level enhanced network selection uses the one provided by the HPLMN for the subsequent PLMN selections. -/
abbrev newThresholdsUsed : Rule (IdleDeed [usesNewThresholds]) where
  sources := [⟨"23.122", "3.11"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is senseApplicable ∧ x.is refreshedThresholds ∧ x.is selectingPlmn
  demands x := x.done = true
  respected := { deed := usesNewThresholds, known := [senseApplicable, refreshedThresholds, selectingPlmn] }
  broken := { deed := usesNewThresholds, done := false, known := [senseApplicable, refreshedThresholds, selectingPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newThresholdsUsed.watch : Watch newThresholdsUsed where read := occasions [usesNewThresholds]

/-- The home operator may support signal level enhanced network selection; the HPLMN may configure the thresholds in the USIM, and may update them by steering of roaming. -/
abbrev homeMayUseSense : Rule (IdleDeed [senseSupportOfOperator, configuresThresholds, steersThresholds]) where
  sources := [⟨"23.122", "3.11"⟩, ⟨"23.122", "C.1.1"⟩]
  strength := .may
  actors := ["HPLMN"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := senseSupportOfOperator }
  broken := { deed := senseSupportOfOperator, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeMayUseSense.watch : Watch homeMayUseSense where read := occasions [senseSupportOfOperator, configuresThresholds, steersThresholds]

def signalLevelScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsIotTechnology), (.fact, automaticMode), (.fact, supportsThresholds), (.fact, senseInMe), (.fact, senseInUsim), (.fact, thresholdsInUsim), (.deed, senseUse)] ++
  story 9 "ue 2" [(.fact, isUe), (.fact, senseApplicable), (.fact, aboutListedTechnology), (.deed, appliesThreshold)] ++
  story 13 "ue 3" [(.fact, isUe), (.fact, senseApplicable), (.fact, refreshedThresholds), (.fact, selectingPlmn), (.deed, usesNewThresholds)] ++
  story 18 "network 4" [(.fact, isUe), (.deed, senseSupportOfOperator)]

def signalLevelSubject : Subject where
  title := "23.122: signal level enhanced network selection"
  members := [⟨senseApplied.watch⟩, ⟨thresholdForAllPlmns.watch⟩, ⟨newThresholdsUsed.watch⟩, ⟨homeMayUseSense.watch⟩]
  scenario := signalLevelScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
