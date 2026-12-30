import FiveG.Mac.Transfer
import FiveG.Mac.Initialization

/-! Demands of the Random Access procedure (38.321 5.1.2, 5.1.2a, 5.1.4, 5.1.5) and of the maintenance of uplink time alignment (5.2) that the rules of `Selection.lean`, `Failure.lean` and `Alignment.lean` leave to these:
the PRACH occasion of an SI or SIB1 request in its association period, the PUSCH occasion of a contention-free MSGA, the step and the scaling factor after a change of RO type, the order of the stop of a timeAlignmentTimer after an SI request, and the PUSCH of the multi-panel SDM scheme. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

/-- The numbers of a PRACH occasion selected for an SI or SIB1 request with an association period: `occasionAt` (7 numbers), then the association period of the occasion counted in its request period, and 1 if it is the next available one there for the SSB selected, 0 if not. -/
def periodOccasion (place : List Int) (period : Int) (next : Bool) : List Int := place ++ [period, if next then 1 else 0]
/-- The PUSCH occasion of a contention-free MSGA as the entity selects it: `selects pusch "" (cfraOccasion slot index)`, the PRACH slot it corresponds to and its index in msgA-CFRA-PUSCH. -/
def cfraOccasion (slot index : Int) : List Int := [slot, index]
/-- The TAGs of the two TCI states that the multi-panel SDM transmission of a cell uses. -/
def sdmFirstTag (c tag : String) : Act := fact "TAG of the first TCI state for multi-panel SDM" tag c
def sdmSecondTag (c tag : String) : Act := fact "TAG of the second TCI state for multi-panel SDM" tag c

/-! ## The PRACH occasion in its association period (5.1.2) -/

/-- A resource selection of 4-step RA type for an SI request with ra-AssociationPeriodIndex and si-RequestPeriod configured, or else for a SIB1 request with sib1-RA-AssociationPeriodIndex and sib1-RequestPeriod.
`index`: the association period configured; `period`: the one of the occasion selected; `next`: it is the next available one there.
From: 38.321 5.1.2 -/
structure PeriodChoice where
  sib1 : Bool := false
  index : Int
  period : Option Int := none
  next : Option Int := none
deriving DecidableEq

def periodChoices (s : Step) (r : List Step) : List PeriodChoice :=
  if !s.isDeed "performs" "5.1.2" then [] else
  let m := s.before; let r := r.takeWhile fun x => !x.isDeed "instructs the physical layer"
  let occ := ((deedsAfter r).find? fun (a, d) => d && a.verb == "selects" && a.name == prachOccasion).map (·.1.numbers)
  let si := m.isFor forSiRequest && m.has "ra-AssociationPeriodIndex" && m.has "si-RequestPeriod"
  let sib1 := !si && m.isFor forSib1Request && m.has "sib1-RA-AssociationPeriodIndex" && m.has "sib1-RequestPeriod"
  match (if si then m.param "ra-AssociationPeriodIndex" else if sib1 then m.param "sib1-RA-AssociationPeriodIndex" else none) with
  | some i => [{ sib1, index := i, period := occ.bind (·[7]?), next := occ.bind (·[8]?) }]
  | none => []

/-- For an SI request with ra-AssociationPeriodIndex and si-RequestPeriod configured, and else for a SIB1 request with sib1-RA-AssociationPeriodIndex and sib1-RequestPeriod configured, the PRACH occasion selected lies in the association period that the index names within the request period, and is the next available one there for the SSB selected. -/
abbrev occasionInPeriod : Rule PeriodChoice where
  sources := [⟨"38.321", "5.1.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.period.isSome
  demands x := x.period = some x.index ∧ x.next ≠ some 0
  respected := { index := 2, period := some 2, next := some 1 }
  broken := { index := 2, period := some 3, next := some 1 }
  respected_ok := by decide
  broken_ok := by decide
def occasionInPeriod.watch : Watch occasionInPeriod where read := look periodChoices

/-! ## The PUSCH occasion of a contention-free MSGA (5.1.2a) -/

/-- A resource selection of 2-step RA type with a preamble not selected among the contention-based ones. `said`: the PUSCH occasion selected, as `cfraOccasion`; `slot`: the PRACH slot of the PRACH occasion selected;
`index`: msgA-PUSCH-Resource-Index of the SSB selected.
From: 38.321 5.1.2a -/
structure CfraPusch where
  said : List Int
  slot : Option Int := none
  index : Option Int := none
deriving DecidableEq

def cfraPuschs (s : Step) (r : List Step) : List CfraPusch :=
  if !s.isDeed "performs" "5.1.2a" then [] else
  let m := s.before; let deeds := (deedsAfter (r.takeWhile fun x => !x.isDeed "instructs the physical layer")).filter (·.2)
  let cf := deeds.any fun (a, _) => a.verb == "sets" && a.name == preambleIndex && a.value != cbPreamble
  let beam := (deeds.find? fun (a, _) => a.verb == "selects" && a.name == ssb).bind (·.1.num)
  let occ := (deeds.find? fun (a, _) => a.verb == "selects" && a.name == prachOccasion).map (·.1.numbers)
  match cf, deeds.find? fun (a, _) => a.verb == "selects" && a.name == pusch && a.numbers != [] with
  | true, some (p, _) => [{ said := p.numbers, slot := occ.bind (·[5]?), index := beam.bind fun i => m.param "msgA-PUSCH-Resource-Index" (beamKey ssb i) }]
  | _, _ => []

/-- With a contention-free preamble, the PUSCH occasion of the MSGA is one of msgA-CFRA-PUSCH for the PRACH slot of the PRACH occasion selected, the one that msgA-PUSCH-Resource-Index gives for the SSB selected. -/
abbrev cfraPuschOccasion : Rule CfraPusch where
  sources := [⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (∀ t ∈ x.slot, x.said[0]? = some t) ∧ (∀ i ∈ x.index, x.said[1]? = some i)
  respected := { said := cfraOccasion 4 1, slot := some 4, index := some 1 }
  broken := { said := cfraOccasion 4 0, slot := some 4, index := some 1 }
  respected_ok := by decide
  broken_ok := by decide
def cfraPuschOccasion.watch : Watch cfraPuschOccasion where read := look cfraPuschs

/-! ## After a change of RO type (5.1.4, 5.1.5) -/

/-- A change of RO type with sbfd-RACH-DualConfig configured, after a response window or a contention resolution of 4-step RA type. `step`, `scaling`: what PREAMBLE_POWER_RAMPING_STEP and SCALING_FACTOR_BI were set to;
`init`: the variables of 5.1.1a as the new set of Random Access resources gives them, whose step and scaling factor are expected.
From: 38.321 5.1.4, 38.321 5.1.5 -/
structure RoReinit where
  init : TypeInit
  step : Option Int := none
  scaling : Option Int := none
deriving DecidableEq

/-- What 5.1.1a gives for 4-step RA type, with `base` as powerRampingStep. -/
def typeInitFor (m : Memory) (base : Option Int) : TypeInit :=
  let nsags := (m.facts.filter (·.name == "NSAG-ID")).filterMap (·.num)
  let ais : List Int := (m.facts.filter (·.name == "Access Identity")).filterMap (·.num); let bits : List Int := ((m.config "ra-PrioritizationForAI").map (·.numbers)).getD []
  { spCellBfr := m.isFor forSpCellBfr, bfr := m.isFor forBeamFailureRecovery || m.isFor forSpCellBfr,
    reconfigOrScg := (m.isFor forReconfigurationWithSync && !m.isFor forLtmRecovery) || m.isFor forScgActivation, bfrConfig := m.has "beamFailureRecoveryConfig", dedicatedConfig := m.has "rach-ConfigDedicated",
    prioBfr := m.prioritization false "ra-Prioritization" "beamFailureRecoveryConfig", prioDedicated := m.prioritization false "ra-Prioritization" "rach-ConfigDedicated",
    prioSlicing := nsags.findSome? fun n => m.prioritization false "ra-PrioritizationForSlicing" ("NSAG-ID " ++ toString n), prioAi := m.prioritization false "ra-PrioritizationForAccessIdentity" "",
    aiBit := (ais.contains 1 && bits.getD 0 0 == 1) || (ais.contains 2 && bits.getD 1 0 == 1), enableSlicing := (m.param "enableRA-PrioritizationForSlicing").map (· == 1),
    baseStep := base, bfrStep := m.param "powerRampingStep" "beamFailureRecoveryConfig" }

def roReinits (s : Step) (r : List Step) : List RoReinit :=
  (failures s r).filterMap fun f =>
    if !(f.switchesRo && f.dual) then none else
    let m := s.before; let r := sameCause r
    let base := (f.setChosen.bind fun set => m.param "powerRampingStep" set).or (m.param "powerRampingStep")
    some { init := typeInitFor m base, step := numberAfter r rampingStep, scaling := numberAfter r scalingFactorBi }

/-- After a change of RO type with sbfd-RACH-DualConfig, PREAMBLE_POWER_RAMPING_STEP and SCALING_FACTOR_BI are initialized again as clause 5.1.1a gives them, with the values that RRC configured for the set of resources now selected:
powerRampingStep of that set unless a prioritization replaces it, and 1 unless a prioritization gives a scalingFactorBI. -/
abbrev roTypeReinit : Rule RoReinit where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.step.isSome ∨ x.scaling.isSome
  demands x := (∀ v ∈ x.step, ∀ e ∈ x.init.expectedStep, v = e) ∧ (∀ v ∈ x.scaling, ∀ e ∈ x.init.expectedScaling, v = e)
  respected := { init := { baseStep := some 400 }, step := some 400, scaling := some 100 }
  broken := { init := { baseStep := some 400 }, step := some 200, scaling := some 100 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roTypeReinit.watch : Watch roTypeReinit where read := look roReinits

/-! ## The stop of a timeAlignmentTimer after an SI request (5.2) -/

/-- A MAC PDU received while a timeAlignmentTimer started by a Random Access Response after a contention-based preamble runs, in a procedure for SI request on a cell without two TAGs.
`success`: the contention resolution is considered successful upon it; `stopAt`, `feedbackAt`: the places, among the deeds that follow it, of the stop of that timer and of the first HARQ feedback.
From: 38.321 5.2 -/
structure SiStop where
  success : Bool
  stopAt : Option Nat := none
  feedbackAt : Option Nat := none
deriving DecidableEq

def siStops (s : Step) (r : List Step) : List SiStop :=
  if !(s.saying == .cause && s.act.verb == "receives a MAC PDU") then [] else
  let m := s.after
  if !(m.isFor forSiRequest && m.tatPending != [] && (m.tagsOf m.raCell).length != 2) then [] else
  let deeds := ((deedsAfter r).filter (·.2)).map (·.1)
  let tags := m.tatPending.map (·.1)
  [{ success := deeds.any (fun a => a.verb == "considers" && a.name == contentionResolution && a.value == successful),
     stopAt := deeds.findIdx? fun a => a.verb == "stops" && a.name == timeAlignmentTimer && tags.contains a.about,
     feedbackAt := deeds.findIdx? fun a => a.verb == sendsHarqFeedback.verb || (a.verb == "instructs the physical layer" && a.name == acknowledgement) }]

/-- When the contention resolution of an SI request succeeds, the timeAlignmentTimer that the Random Access Response started is stopped only after the HARQ feedback for the MAC PDU with the UE Contention Resolution Identity MAC CE is transmitted, not before. -/
abbrev tatStopAfterFeedback : Rule SiStop where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.success = true ∧ x.stopAt.isSome
  demands x := ∀ i ∈ x.stopAt, ∃ j ∈ x.feedbackAt, j < i
  respected := { success := true, stopAt := some 3, feedbackAt := some 1 }
  broken := { success := true, stopAt := some 1, feedbackAt := some 3 }
  respected_ok := by decide
  broken_ok := by decide
def tatStopAfterFeedback.watch : Watch tatStopAfterFeedback where read := look siStops

/-! ## The PUSCH of the multi-panel SDM scheme (5.2) -/

/-- A PUSCH transmission on a Serving Cell configured with multipanelSchemeSDM: for each TCI state that it uses, its TAG and whether the timeAlignmentTimer of that TAG runs.
From: 38.321 5.2 -/
structure SdmPusch where
  tags : List (String × Bool)
deriving DecidableEq

def sdmPuschs (s : Step) (_ : List Step) : List SdmPusch :=
  if !(s.isDeed "transmits" pusch) then [] else
  let m := s.before; let c := s.act.about
  if !m.has "multipanelSchemeSDM" c then [] else
  let tags := ([m.get "is" "TAG of the first TCI state for multi-panel SDM" c, m.get "is" "TAG of the second TCI state for multi-panel SDM" c].filterMap id).map (·.value)
  if tags.isEmpty then [] else [⟨tags.map fun t => (t, m.runs timeAlignmentTimer t)⟩]

/-- With the multi-panel SDM scheme, no PUSCH is transmitted on a Serving Cell when the timeAlignmentTimer of the TAG of any TCI state that the transmission uses does not run. -/
abbrev sdmNeedsAlignment : Rule SdmPusch where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.tags.all (·.2) = true
  respected := ⟨[("TAG0", true), ("TAG1", true)]⟩
  broken := ⟨[("TAG0", true), ("TAG1", false)]⟩
  respected_ok := by decide
  broken_ok := by decide
def sdmNeedsAlignment.watch : Watch sdmNeedsAlignment where read := look sdmPuschs

end FiveG.Mac
