import FiveG.Mac.Events

/-! The initialization of a Random Access procedure (38.321 5.1.1), and of the variables of its RA type (5.1.1a). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- Where a Random Access procedure runs: on the SpCell, on an SCell, or for an LTM candidate cell. `unknown`: the course does not say.
From: 38.321 5.1.1 -/
inductive RaCell where
  | spCell
  | sCell
  | ltmCandidate
  | unknown
deriving DecidableEq

def Memory.kindOf (m : Memory) (c : String) : RaCell :=
  if m.cellIs spCell c then .spCell else if m.cellIs sCell c then .sCell else if m.cellIs ltmCandidate c then .ltmCandidate else .unknown

/-- Facts that only the initialization uses. -/
def occasionTypeSbfd := fact "ra-OccasionType set to sbfd"
def roFieldSet := fact "RO field of the (Enhanced) LTM Cell Switch Command set to 1"
def sbfdSingle := fact "sbfd-RACH-SingleConfig configured"
def sbfdDual := fact "sbfd-RACH-DualConfig configured"
/-- The RA types for which the BWP selected has resources, within the set of Random Access resources selected: `twoStep`, `fourStep`, one fact for each. -/
def resourcesFor (kind : String) : Act := fact "Random Access resources configured in the selected set for" kind

/-! ## Initialization -/

/-- A Random Access procedure that the MAC entity initiates, as 5.1.1 sees it.
`place`: where. `byOrder`: by a PDCCH order, with `orderIndex` its ra-PreambleIndex and `roIndicator` its RACH occasion indicator. `ltmOrder`: by a PDCCH order for an LTM candidate cell; `ltmInitial`: the order indicates initial transmission (else re-transmission);
`otherCell`: the cell of the order is not the one of the last preamble transmission. `rampingBefore`: PREAMBLE_POWER_RAMPING_COUNTER before.
What the entity did, `none` when the course does not say: `counter`, `ramping`, `backoff` (in ms), `offset2Step`, `offsetRoType`: the values it gave to PREAMBLE_TRANSMISSION_COUNTER, PREAMBLE_POWER_RAMPING_COUNTER, PREAMBLE_BACKOFF, POWER_OFFSET_2STEP_RA, POWER_OFFSET_RO_TYPE;
`msg3Flushed`, `msgAFlushed`: whether it flushed the Msg3 and the MSGA buffers.
Carrier: `signalled`, the carrier explicitly signalled, if one was; `withSul`: the serving cell is configured with supplementary uplink; `rsrp`: RSRP of the downlink pathloss reference; `sulThreshold`: rsrp-ThresholdSSB-SUL; `carrier`: the one selected; `pcmax`: the value given to PCMAX; `pcmaxOf`: PCMAX,f,c of each carrier.
`bwp`: whether it performed the BWP operation of clause 5.15.
RO type: `spCellBfr`, `bfrForBwp`: initiated for SpCell beam failure recovery, with contention-free resources for beam failure recovery request for 4-step RA type explicitly provided by RRC for the BWP selected; `occasionSbfd`: ra-OccasionType is sbfd;
`reconfig`, `ltmRecovery`: initiated for reconfiguration with sync, for recovery using an LTM candidate configuration; `cfDedicated`, `cfDedicated2`: contention-free resources for 4-step, for 2-step RA type, explicitly provided in rach-ConfigDedicated for the BWP selected;
`cfLtm`: contention-free resources provided in the (Enhanced) LTM Cell Switch Command MAC CE, `roField`: whose RO field is 1; `cfAny`: some contention-free resources were provided; `siProvided`: resources for SI request were provided;
`single`, `dual`: sbfd-RACH-SingleConfig, sbfd-RACH-DualConfig is configured; `roTypeConfig`: sbfd-RO-Type, `sbfd` or `non-sbfd`; `roThreshold`, `roUsage`: sbfd-RSRP-ThresholdRO-Type, and sbfd-RSRP-ThresholdRO-TypeUsage, `below` or `above`. `ro`: the RO_TYPE it set.
RA type: `siRequest`, `sib1Request`, `sib1Provided`: initiated for SI request, for SIB1 request, and its resources provided; `has2`, `has4`: the BWP has 2-step, 4-step resources in the set selected; `msgAThreshold`: msgA-RSRP-Threshold. `ra`: the RA_TYPE it set.
The procedures that it went on with: `setSelection` (5.1.1b), `typeInit` (5.1.1a), `selection4` (5.1.2), `selection2` (5.1.2a).
From: 38.321 5.1.1 -/
structure Initiation where
  place : RaCell := .spCell
  byOrder : Bool := false
  orderIndex : Option Int := none
  roIndicator : Option Int := none
  ltmOrder : Bool := false
  ltmInitial : Option Bool := none
  otherCell : Bool := false
  rampingBefore : Option Int := none
  counter : Option Int := none
  ramping : Option Int := none
  backoff : Option Int := none
  offset2Step : Option Int := none
  offsetRoType : Option Int := none
  msg3Flushed : Option Bool := none
  msgAFlushed : Option Bool := none
  signalled : Option String := none
  withSul : Bool := false
  rsrp : Option Int := none
  sulThreshold : Option Int := none
  carrier : Option String := none
  pcmax : Option Int := none
  pcmaxOf : List (String × Int) := []
  bwp : Option Bool := none
  spCellBfr : Bool := false
  bfrForBwp : Bool := false
  occasionSbfd : Bool := false
  reconfig : Bool := false
  ltmRecovery : Bool := false
  cfDedicated : Bool := false
  cfDedicated2 : Bool := false
  cfLtm : Bool := false
  roField : Bool := false
  cfAny : Bool := false
  siProvided : Bool := false
  single : Bool := false
  dual : Bool := false
  roTypeConfig : Option String := none
  roThreshold : Option Int := none
  roUsage : Option String := none
  ro : Option String := none
  siRequest : Bool := false
  sib1Request : Bool := false
  sib1Provided : Bool := false
  has2 : Bool := false
  has4 : Bool := true
  msgAThreshold : Option Int := none
  ra : Option String := none
  setSelection : Option Bool := none
  typeInit : Option Bool := none
  selection4 : Option Bool := none
  selection2 : Option Bool := none
deriving DecidableEq

/-- The PDCCH order explicitly gives an ra-PreambleIndex other than 0b000000. -/
def Initiation.dedicatedOrder (x : Initiation) : Bool := x.byOrder && x.orderIndex.any (· != 0)

/-- PREAMBLE_POWER_RAMPING_COUNTER is set to 1: on a serving cell; for an LTM candidate cell, when the order indicates initial transmission, or re-transmission for a cell other than the one of the last preamble transmission. -/
def Initiation.resetsRamping (x : Initiation) : Bool :=
  x.place != .ltmCandidate || (x.ltmOrder && x.ltmInitial == some true) || (x.ltmOrder && x.otherCell && x.ltmInitial == some false)

/-- The carrier to select: the signalled one; else SUL if the cell has it and the RSRP is below rsrp-ThresholdSSB-SUL; else NUL. `none` when what decides is unknown. -/
def Initiation.expectedCarrier (x : Initiation) : Option String :=
  match x.signalled with
  | some c => some c
  | none => if !x.withSul then some nul else match x.rsrp, x.sulThreshold with
    | some r, some t => some (if r < t then sul else nul)
    | _, _ => none

/-- The RO_TYPE to set. `none`: the text leaves it to the UE, or what decides is unknown. -/
def Initiation.expectedRo (x : Initiation) : Option String :=
  if (x.dedicatedOrder && x.roIndicator == some 1) || (x.spCellBfr && x.bfrForBwp && x.occasionSbfd) || (x.reconfig && !x.ltmRecovery && x.cfDedicated && x.occasionSbfd) || (x.cfLtm && x.roField) then some secondRo
  else if !x.cfAny && !x.siProvided && (x.single || x.dual) then
    match x.roTypeConfig with
    | some "sbfd" => some secondRo
    | some "non-sbfd" => some firstRo
    | some _ => none
    | none => match x.roThreshold, x.roUsage, x.rsrp with
      | some t, some u, some r => some (if (r < t && u == "below") || (r > t && u == "above") then secondRo else firstRo)
      | _, _, _ => none
  else some firstRo

/-- The RA_TYPE to set, knowing the RO_TYPE set. `none` when what decides is unknown. -/
def Initiation.expectedRa (x : Initiation) : Option String :=
  if x.dedicatedOrder || (x.siRequest && x.siProvided) || (x.spCellBfr && x.bfrForBwp) || (x.reconfig && !x.ltmRecovery && x.cfDedicated) || x.cfLtm || x.ro == some secondRo || (x.sib1Request && x.sib1Provided) then some fourStep
  else if x.has2 && !x.has4 || (x.reconfig && !x.ltmRecovery && x.cfDedicated2) then some twoStep
  else if x.has2 && x.has4 then (match x.rsrp, x.msgAThreshold with | some r, some t => some (if r > t then twoStep else fourStep) | _, _ => none)
  else some fourStep

def initiationOf (s : Step) (r : List Step) : List Initiation :=
  if !s.isDeed "initiates" then [] else
  let m := s.before; let c := s.act.about; let r := r.takeWhile fun x => !x.isDeed "instructs the physical layer" && !x.isDeed "initiates"
  let ltmOrder := m.isFor forLtmCandidate
  [{ place := m.kindOf c, byOrder := m.isFor byPdcchOrder || ltmOrder, orderIndex := m.ordered "ra-PreambleIndex", roIndicator := m.ordered "RACH occasion indicator", ltmOrder,
     ltmInitial := (m.ordered "initial transmission").map (· == 1), otherCell := m.previous.any (·.cell != c), rampingBefore := m.number rampingCounter,
     counter := numberAfter r preambleTransmissionCounter, ramping := numberAfter r rampingCounter, backoff := numberAfter r preambleBackoff, offset2Step := numberAfter r powerOffset2Step, offsetRoType := numberAfter r powerOffsetRoType,
     msg3Flushed := saidAfter r "flushes" msg3Buffer, msgAFlushed := saidAfter r "flushes" msgABuffer,
     signalled := (m.facts.find? fun f => f.name == "carrier explicitly signalled").map (·.value), withSul := m.is (withSul c), rsrp := m.knows "RSRP of the downlink pathloss reference",
     sulThreshold := m.param "rsrp-ThresholdSSB-SUL", carrier := ((deedsAfter r).find? fun (a, d) => d && a.verb == "selects" && a.name == carrier).map (·.1.value), pcmax := numberAfter r pcmax,
     pcmaxOf := [nul, sul].filterMap fun k => (m.knows "PCMAX,f,c" k).map (k, ·), bwp := saidAfter r "performs" "5.15",
     spCellBfr := m.isFor forSpCellBfr, bfrForBwp := m.is bfrResourcesForBwp, occasionSbfd := m.is occasionTypeSbfd, reconfig := m.isFor forReconfigurationWithSync, ltmRecovery := m.isFor forLtmRecovery,
     cfDedicated := m.is (contentionFree inDedicated), cfDedicated2 := m.is cfreeTwoStep, cfLtm := m.is (contentionFree inLtmSwitch), roField := m.is roFieldSet,
     cfAny := m.facts.any (·.name == "contention-free resources provided") || m.is cfreeTwoStep, siProvided := m.is siResources, single := m.is sbfdSingle, dual := m.is sbfdDual,
     roTypeConfig := (m.facts.find? fun f => f.verb == "is configured with" && f.name == "sbfd-RO-Type").map (·.value), roThreshold := m.param "sbfd-RSRP-ThresholdRO-Type",
     roUsage := (m.facts.find? fun f => f.verb == "is configured with" && f.name == "sbfd-RSRP-ThresholdRO-TypeUsage").map (·.value), ro := wordAfter r roType,
     siRequest := m.isFor forSiRequest, sib1Request := m.isFor forSib1Request, sib1Provided := m.is sib1Resources, has2 := m.is (resourcesFor twoStep), has4 := m.is (resourcesFor fourStep),
     msgAThreshold := m.param "msgA-RSRP-Threshold", ra := wordAfter r raType,
     setSelection := saidAfter r "performs" "5.1.1b", typeInit := saidAfter r "performs" "5.1.1a", selection4 := saidAfter r "performs" "5.1.2", selection2 := saidAfter r "performs" "5.1.2a" }]

/-- An initiation on the SpCell where everything is said and right: the base of the examples. -/
def goodInitiation : Initiation :=
  { counter := some 1, ramping := some 1, backoff := some 0, offset2Step := some 0, offsetRoType := some 0, msg3Flushed := some true, msgAFlushed := some true, carrier := some nul, pcmax := some 2300,
    pcmaxOf := [(nul, 2300)], bwp := some true, ro := some firstRo, ra := some fourStep, setSelection := some true, typeInit := some true, selection4 := some true, selection2 := some false }

/-- A Random Access procedure on an SCell, or for an LTM candidate cell, is only initiated by a PDCCH order whose ra-PreambleIndex is not 0b000000. -/
abbrev raOnSCellByOrder : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.place = .sCell ∨ x.place = .ltmCandidate
  demands x := x.dedicatedOrder = true
  respected := { goodInitiation with place := .sCell, byOrder := true, orderIndex := some 5 }
  broken := { goodInitiation with place := .sCell, byOrder := true, orderIndex := some 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raOnSCellByOrder.watch : Watch raOnSCellByOrder where read := look initiationOf

/-- At the initiation, the entity flushes the Msg3 buffer and the MSGA buffer, and sets PREAMBLE_TRANSMISSION_COUNTER to 1, PREAMBLE_BACKOFF to 0 ms, POWER_OFFSET_2STEP_RA and POWER_OFFSET_RO_TYPE to 0 dB. -/
abbrev initialValues : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.counter.isSome ∨ x.backoff.isSome ∨ x.offset2Step.isSome ∨ x.offsetRoType.isSome ∨ x.msg3Flushed.isSome ∨ x.msgAFlushed.isSome
  demands x := (∀ v ∈ x.counter, v = 1) ∧ (∀ v ∈ x.backoff, v = 0) ∧ (∀ v ∈ x.offset2Step, v = 0) ∧ (∀ v ∈ x.offsetRoType, v = 0) ∧ x.msg3Flushed ≠ some false ∧ x.msgAFlushed ≠ some false
  respected := goodInitiation
  broken := { goodInitiation with counter := some 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialValues.watch : Watch initialValues where read := look initiationOf

/-- PREAMBLE_POWER_RAMPING_COUNTER is set to 1 for a procedure on a serving cell, and for one initiated by a PDCCH order for an LTM candidate cell that indicates initial transmission, or re-transmission for a cell other than the one of the last preamble transmission.
In the remaining case, a re-transmission ordered for the same LTM candidate cell, the counter is not set and keeps its value. -/
abbrev rampingCounterAtInitiation : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ramping.isSome
  demands x := if x.resetsRamping then x.ramping = some 1 else x.ramping = x.rampingBefore
  respected := goodInitiation
  broken := { goodInitiation with ramping := some 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rampingCounterAtInitiation.watch : Watch rampingCounterAtInitiation where read := look initiationOf

/-- The carrier: the one explicitly signalled; else, the SUL carrier if the serving cell is configured with supplementary uplink and the RSRP of the downlink pathloss reference is less than rsrp-ThresholdSSB-SUL; else the NUL carrier.
PCMAX takes the PCMAX,f,c of the carrier selected. -/
abbrev carrierAtInitiation : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.carrier.isSome ∧ x.expectedCarrier.isSome
  demands x := x.carrier = x.expectedCarrier ∧ ∀ p ∈ x.pcmax, ∀ c ∈ x.carrier, ∀ v ∈ x.pcmaxOf.lookup c, p = v
  respected := goodInitiation
  broken := { goodInitiation with withSul := true, rsrp := some (-11000), sulThreshold := some (-10000) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def carrierAtInitiation.watch : Watch carrierAtInitiation where read := look initiationOf

/-- The entity performs the BWP operation of clause 5.15, except for a procedure initiated by a PDCCH order for an LTM candidate cell, where it does not. -/
abbrev bwpAtInitiation : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.bwp.isSome
  demands x := x.bwp = some (!x.ltmOrder)
  respected := goodInitiation
  broken := { goodInitiation with bwp := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bwpAtInitiation.watch : Watch bwpAtInitiation where read := look initiationOf

/-- RO_TYPE is set to 2nd-RO for a PDCCH order with a dedicated preamble and the RACH occasion indicator at 1; for SpCell beam failure recovery, or a reconfiguration with sync not for LTM recovery, with contention-free 4-step resources for the BWP and ra-OccasionType sbfd;
for contention-free resources of an LTM Cell Switch Command with the RO field at 1. Else, without contention-free nor SI request resources and with an sbfd configuration, it follows sbfd-RO-Type, or else the comparison of the RSRP with sbfd-RSRP-ThresholdRO-Type in the direction its usage gives;
with none of these configured, the UE chooses. In every other case it is 1st-RO. -/
abbrev roTypeAtInitiation : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ro.isSome ∧ x.expectedRo.isSome
  demands x := x.ro = x.expectedRo
  respected := goodInitiation
  broken := { goodInitiation with cfLtm := true, roField := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roTypeAtInitiation.watch : Watch roTypeAtInitiation where read := look initiationOf

/-- RA_TYPE is 4-stepRA for a PDCCH order with a dedicated preamble, an SI request with its resources provided, SpCell beam failure recovery with contention-free 4-step resources for the BWP, a reconfiguration with sync not for LTM recovery with contention-free 4-step resources in rach-ConfigDedicated,
contention-free resources of an LTM Cell Switch Command, RO_TYPE 2nd-RO, or an SIB1 request with its resources provided. Else it is 2-stepRA when the BWP has both types of resources in the selected set and the RSRP is above msgA-RSRP-Threshold, when it has only 2-step resources,
or for a reconfiguration with sync not for LTM recovery with contention-free 2-step resources in rach-ConfigDedicated. Else it is 4-stepRA. -/
abbrev raTypeAtInitiation : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ra.isSome ∧ x.expectedRa.isSome
  demands x := x.ra = x.expectedRa
  respected := goodInitiation
  broken := { goodInitiation with ra := some twoStep }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raTypeAtInitiation.watch : Watch raTypeAtInitiation where read := look initiationOf

/-- Then it selects the set of Random Access resources as clause 5.1.1b says, initializes the variables of its RA type as clause 5.1.1a says, and performs the resource selection of clause 5.1.2a for 2-stepRA, of clause 5.1.2 otherwise, not the other one. -/
abbrev stepsOfInitiation : Rule Initiation where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ra.isSome ∧ (x.setSelection.isSome ∨ x.typeInit.isSome ∨ x.selection4.isSome ∨ x.selection2.isSome)
  demands x := x.setSelection ≠ some false ∧ x.typeInit ≠ some false ∧ (if x.ra = some twoStep then x.selection2 ≠ some false ∧ x.selection4 ≠ some true else x.selection4 ≠ some false ∧ x.selection2 ≠ some true)
  respected := goodInitiation
  broken := { goodInitiation with selection2 := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stepsOfInitiation.watch : Watch stepsOfInitiation where read := look initiationOf

/-! ## One procedure at a time -/

/-- A Random Access procedure is triggered while one is ongoing. `initiates`: the entity initiates a new one; `keeps`: it keeps the ongoing one.
From: 38.321 5.1.1 -/
structure Retrigger where
  initiates : Bool
  keeps : Bool
deriving DecidableEq

def retriggers (s : Step) (r : List Step) : List Retrigger :=
  if s.saying == .cause && s.act == raTriggered && s.before.ongoing then [⟨didAfter r "initiates" raProcedure, didAfter r "keeps" raProcedure⟩] else []

/-- Only one Random Access procedure is ongoing at a time: when another is triggered, the entity either goes on with the ongoing one or starts the new one, which ends the old one, never both. -/
abbrev oneProcedureAtATime : Rule Retrigger where
  sources := [⟨"38.321", "5.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.initiates ∨ x.keeps
  demands x := ¬ (x.initiates ∧ x.keeps)
  respected := ⟨true, false⟩
  broken := ⟨true, true⟩
  respected_ok := by decide
  broken_ok := by decide
def oneProcedureAtATime.watch : Watch oneProcedureAtATime where read := look retriggers

/-! ## The parameters of the set of resources selected -/

/-- A parameter that the entity applies for the procedure, with the value configured by RRC for the set of Random Access resources selected.
From: 38.321 5.1.1 -/
structure SetParameter where
  parameter : String
  value : List Int
  ofSet : Option (List Int)
deriving DecidableEq

def setParameters (s : Step) (_ : List Step) : List SetParameter :=
  if !s.isDeed "applies" || s.act.about != "" then [] else match s.before.selected resourceSet with
  | some set => [⟨s.act.name, s.act.numbers, (s.before.config s.act.name set.value).map (·.numbers)⟩]
  | none => []

/-- The parameters of the procedure take the values that RRC configured for the set of Random Access resources selected: at the initialization, and again when a failed attempt makes the entity select another set (with sbfd-RACH-DualConfig on a change of RO type, and for a higher Msg1 repetition number, startPreambleForThisPartition, numberOfPreamblesPerSSB-ForThisPartition, numberOfRA-PreamblesGroupA and msg1-RepetitionTimeOffsetROGroup). -/
abbrev parametersOfSelectedSet : Rule SetParameter where
  sources := [⟨"38.321", "5.1.1"⟩, ⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ofSet.isSome
  demands x := x.ofSet = some x.value
  respected := ⟨"preambleTransMax", [10], some [10]⟩
  broken := ⟨"preambleTransMax", [10], some [7]⟩
  respected_ok := by decide
  broken_ok := by decide
def parametersOfSelectedSet.watch : Watch parametersOfSelectedSet where read := look setParameters

/-! ## Variables of the RA type (5.1.1a) -/

/-- A prioritization configured for the procedure: its powerRampingStepHighPriority and its scalingFactorBI, when they are there.
From: 38.321 5.1.1a, 38.331 RA-Prioritization -/
structure Prioritization where
  step : Option Int := none
  scaling : Option Int := none
deriving DecidableEq

/-- The names of the prioritizations, for 2-step and for 4-step RA type: of beamFailureRecoveryConfig or rach-ConfigDedicated, for slicing, for Access Identity. -/
def prioritizationName (two : Bool) (kind : String) : String := if two then kind ++ "TwoStep" else kind
/-- The facts that say a prioritization: `kind` is `ra-Prioritization`, `ra-PrioritizationForSlicing` or `ra-PrioritizationForAccessIdentity`, and `where_` is `beamFailureRecoveryConfig`, `rach-ConfigDedicated`, `NSAG-ID n` or empty. -/
def prioritization (two : Bool) (kind where_ : String) (step scaling : Option Int) : List Act :=
  let n := prioritizationName two kind; let at_ := if where_ == "" then n else n ++ " in " ++ where_
  configured n [] where_ :: (step.toList.map fun v => configured "powerRampingStepHighPriority" [v] at_) ++ scaling.toList.map fun v => configured "scalingFactorBI" [v] at_

def Memory.prioritization (m : Memory) (two : Bool) (kind where_ : String) : Option Prioritization :=
  let n := prioritizationName two kind; let at_ := if where_ == "" then n else n ++ " in " ++ where_
  if m.has n where_ then some ⟨m.param "powerRampingStepHighPriority" at_, m.param "scalingFactorBI" at_⟩ else none

/-- The initialization of the variables of the RA type, as 5.1.1a sees it. `two`: RA_TYPE is 2-stepRA; `switched`: it was switched from 2-stepRA to 4-stepRA in this procedure.
`spCellBfr`, `bfr`: initiated for SpCell beam failure recovery, for beam failure recovery of any cell; `reconfigOrScg`: for reconfiguration with sync not for recovery using an LTM candidate configuration, or for SCG activation.
`bfrConfig`, `dedicatedConfig`, `cfraTwoStep`: beamFailureRecoveryConfig for the active UL BWP of the selected carrier, rach-ConfigDedicated, cfra-TwoStep for the selected carrier, are configured.
`prioBfr`, `prioDedicated`: the prioritization of the RA type in beamFailureRecoveryConfig, in rach-ConfigDedicated; `prioSlicing`: the one for slicing for an NSAG-ID that upper layers provided; `prioAi`: the one for Access Identity;
`aiBit`: upper layers provided Access Identity 1 or 2 and the bit of one of them in ra-PrioritizationForAI is one; `enableSlicing`: enableRA-PrioritizationForSlicing, if configured.
`baseStep`: msgA-PreamblePowerRampingStep for 2-stepRA, powerRampingStep for 4-stepRA; `bfrStep`, `bfrTransMax`, `bfrTarget`: powerRampingStep, preambleTransMax, preambleReceivedTargetPower of beamFailureRecoveryConfig;
`transMax`: preambleTransMax of RACH-ConfigGenericTwoStepRA for 2-stepRA, of RACH-ConfigGeneric for 4-stepRA; `msgACfra`, `msgACommon`: msgA-TransMax in cfra-TwoStep, in RACH-ConfigCommonTwoStepRA; `bfrTimer`: beamFailureRecoveryTimer is configured.
`ramping`: PREAMBLE_POWER_RAMPING_COUNTER; `msgAStepBefore`: MSGA_PREAMBLE_POWER_RAMPING_STEP before.
What the entity did, `none` when not said: `step`, `scaling`, `msgAStep`, `offset2Step`: the values given to PREAMBLE_POWER_RAMPING_STEP, SCALING_FACTOR_BI, MSGA_PREAMBLE_POWER_RAMPING_STEP, POWER_OFFSET_2STEP_RA;
`transMaxApplied`: the preambleTransMax it applied; `msgAApplied`: the msgA-TransMax it applied, `some none` when it applied none; `timerStarted`: whether it started beamFailureRecoveryTimer; `targetApplied`: the preambleReceivedTargetPower it applied.
From: 38.321 5.1.1a -/
structure TypeInit where
  two : Bool := false
  switched : Bool := false
  spCellBfr : Bool := false
  bfr : Bool := false
  reconfigOrScg : Bool := false
  bfrConfig : Bool := false
  dedicatedConfig : Bool := false
  cfraTwoStep : Bool := false
  prioBfr : Option Prioritization := none
  prioDedicated : Option Prioritization := none
  prioSlicing : Option Prioritization := none
  prioAi : Option Prioritization := none
  aiBit : Bool := false
  enableSlicing : Option Bool := none
  baseStep : Option Int := none
  bfrStep : Option Int := none
  bfrTransMax : Option Int := none
  bfrTarget : Option Int := none
  transMax : Option Int := none
  msgACfra : Option Int := none
  msgACommon : Option Int := none
  bfrTimer : Bool := false
  ramping : Option Int := none
  msgAStepBefore : Option Int := none
  step : Option Int := none
  scaling : Option Int := none
  msgAStep : Option Int := none
  offset2Step : Option Int := none
  transMaxApplied : Option Int := none
  msgAApplied : Option (Option Int) := none
  timerStarted : Option Bool := none
  targetApplied : Option Int := none
deriving DecidableEq

/-- The prioritization whose values apply, and whether its powerRampingStepHighPriority is set without condition. `some none`: none applies. `none`: the UE chooses, when both the one for slicing and the one for Access Identity
would apply and enableRA-PrioritizationForSlicing is not configured. -/
def TypeInit.prio (x : TypeInit) : Option (Option (Prioritization × Bool)) :=
  match (if (if x.two then x.spCellBfr else x.bfr) && x.bfrConfig then x.prioBfr else none), (if x.reconfigOrScg && x.dedicatedConfig then x.prioDedicated else none) with
  | some p, _ => some (some (p, true))
  | none, some p => some (some (p, true))
  | none, none => match x.prioSlicing, x.prioAi with
    | some p, some q => if x.aiBit then (match x.enableSlicing with | some true => some (some (p, false)) | some false => some (some (q, false)) | none => none) else some (some (p, false))
    | some p, none => some (some (p, false))
    | none, some q => if x.aiBit then some (some (q, false)) else some none
    | none, none => some none

/-- The step before any prioritization: msgA-PreamblePowerRampingStep for 2-stepRA; for 4-stepRA powerRampingStep, the one of beamFailureRecoveryConfig for SpCell beam failure recovery when it is configured. -/
def TypeInit.base (x : TypeInit) : Option Int := if !x.two && x.spCellBfr && x.bfrConfig then x.bfrStep else x.baseStep

def TypeInit.expectedStep (x : TypeInit) : Option Int := match x.prio with
  | some none => x.base
  | some (some (p, true)) => p.step
  | some (some (p, false)) => p.step.or x.base
  | none => none

def TypeInit.expectedScaling (x : TypeInit) : Option Int := match x.prio with
  | some none => some 100
  | some (some (p, _)) => some (p.scaling.getD 100)
  | none => none

/-- The preambleTransMax to apply: that of beamFailureRecoveryConfig for 4-stepRA and SpCell beam failure recovery when it is configured, else that of the generic configuration of the RA type. -/
def TypeInit.expectedTransMax (x : TypeInit) : Option Int := if !x.two && x.spCellBfr && x.bfrConfig then x.bfrTransMax else x.transMax

/-- For 2-stepRA, the msgA-TransMax to apply: for reconfiguration with sync or SCG activation with cfra-TwoStep, the one of cfra-TwoStep if it has one, and then none at all if it has not; else the one of RACH-ConfigCommonTwoStepRA if there is one. -/
def TypeInit.expectedMsgA (x : TypeInit) : Option Int := if x.reconfigOrScg && x.cfraTwoStep then x.msgACfra else x.msgACommon

def typeInits (s : Step) (r : List Step) : List TypeInit :=
  if !s.isDeed "performs" "5.1.1a" then [] else
  let m := s.before; let r := r.takeWhile fun x => !x.isDeed "performs" "5.1.2" && !x.isDeed "performs" "5.1.2a" && !x.isDeed "instructs the physical layer"
  let two := m.word raType == some twoStep; let nsags := (m.facts.filter (·.name == "NSAG-ID")).filterMap (·.num)
  let ais : List Int := (m.facts.filter (·.name == "Access Identity")).filterMap (·.num); let bits : List Int := ((m.config "ra-PrioritizationForAI").map (·.numbers)).getD []
  let base := if two then m.param "msgA-PreamblePowerRampingStep" else m.param "powerRampingStep"
  [{ two, switched := !two && (m.took raType).any (·.value == twoStep), spCellBfr := m.isFor forSpCellBfr, bfr := m.isFor forBeamFailureRecovery || m.isFor forSpCellBfr,
     reconfigOrScg := (m.isFor forReconfigurationWithSync && !m.isFor forLtmRecovery) || m.isFor forScgActivation, bfrConfig := m.has "beamFailureRecoveryConfig", dedicatedConfig := m.has "rach-ConfigDedicated", cfraTwoStep := m.is cfraTwoStep,
     prioBfr := m.prioritization two "ra-Prioritization" "beamFailureRecoveryConfig", prioDedicated := m.prioritization two "ra-Prioritization" "rach-ConfigDedicated",
     prioSlicing := nsags.findSome? fun n => m.prioritization two "ra-PrioritizationForSlicing" ("NSAG-ID " ++ toString n), prioAi := m.prioritization two "ra-PrioritizationForAccessIdentity" "",
     aiBit := (ais.contains 1 && bits.getD 0 0 == 1) || (ais.contains 2 && bits.getD 1 0 == 1), enableSlicing := (m.param "enableRA-PrioritizationForSlicing").map (· == 1),
     baseStep := base, bfrStep := m.param "powerRampingStep" "beamFailureRecoveryConfig", bfrTransMax := m.param "preambleTransMax" "beamFailureRecoveryConfig", bfrTarget := m.param "preambleReceivedTargetPower" "beamFailureRecoveryConfig",
     transMax := m.param "preambleTransMax" (if two then "RACH-ConfigGenericTwoStepRA" else "RACH-ConfigGeneric"), msgACfra := m.param "msgA-TransMax" "cfra-TwoStep", msgACommon := m.param "msgA-TransMax" "RACH-ConfigCommonTwoStepRA",
     bfrTimer := m.has beamFailureRecoveryTimer, ramping := m.number rampingCounter, msgAStepBefore := m.number msgARampingStep,
     step := ((sameCause r).filterMap fun x => if x.isDeed "sets" rampingStep then x.act.num else none).getLast?, scaling := ((sameCause r).filterMap fun x => if x.isDeed "sets" scalingFactorBi then x.act.num else none).getLast?,
     msgAStep := numberAfter r msgARampingStep, offset2Step := numberAfter r powerOffset2Step,
     transMaxApplied := ((deedsAfter r).find? fun (a, d) => d && a.verb == "applies" && a.name == "preambleTransMax").bind (·.1.num),
     msgAApplied := (doneAfter r fun a => a.verb == "applies" && a.name == "msgA-TransMax").map fun d => if d then ((deedsAfter r).find? fun (a, _) => a.verb == "applies" && a.name == "msgA-TransMax").bind (·.1.num) else none,
     timerStarted := saidAfter r "starts" beamFailureRecoveryTimer, targetApplied := ((deedsAfter r).find? fun (a, d) => d && a.verb == "applies" && a.name == "preambleReceivedTargetPower").bind (·.1.num) }]

/-- A 2-stepRA initialization for SpCell beam failure recovery, with the prioritization of beamFailureRecoveryConfig and msgA-TransMax in the common configuration. -/
def goodTwoStepInit : TypeInit :=
  { two := true, spCellBfr := true, bfr := true, bfrConfig := true, prioBfr := some ⟨some 400, some 50⟩, baseStep := some 200, transMax := some 10, msgACommon := some 4,
    step := some 400, scaling := some 50, msgAStep := some 400, transMaxApplied := some 10, msgAApplied := some (some 4) }
/-- A 4-stepRA initialization for SpCell beam failure recovery after a switch from 2-stepRA, without prioritization. -/
def goodFourStepInit : TypeInit :=
  { switched := true, spCellBfr := true, bfr := true, bfrConfig := true, baseStep := some 200, bfrStep := some 400, bfrTransMax := some 8, bfrTarget := some (-10000), transMax := some 10, bfrTimer := true,
    ramping := some 3, msgAStepBefore := some 600, step := some 400, scaling := some 100, offset2Step := some 400, transMaxApplied := some 8, timerStarted := some true, targetApplied := some (-10000) }

/-- PREAMBLE_POWER_RAMPING_STEP: msgA-PreamblePowerRampingStep for 2-stepRA, powerRampingStep for 4-stepRA (that of beamFailureRecoveryConfig for SpCell beam failure recovery when configured), replaced by the powerRampingStepHighPriority of the first prioritization that applies:
that of beamFailureRecoveryConfig for beam failure recovery (of the SpCell for 2-stepRA), that of rach-ConfigDedicated for reconfiguration with sync or SCG activation, then those for slicing and for Access Identity, which replace it only when they have one.
When both of the last two apply and enableRA-PrioritizationForSlicing is not configured, the UE chooses. -/
abbrev typeRampingStep : Rule TypeInit where
  sources := [⟨"38.321", "5.1.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.step.isSome ∧ x.expectedStep.isSome
  demands x := x.step = x.expectedStep
  respected := goodTwoStepInit
  broken := { goodTwoStepInit with step := some 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeRampingStep.watch : Watch typeRampingStep where read := look typeInits

/-- SCALING_FACTOR_BI (in hundredths): 1, replaced by the scalingFactorBI of the prioritization that applies when it has one. -/
abbrev typeScalingFactor : Rule TypeInit where
  sources := [⟨"38.321", "5.1.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.scaling.isSome ∧ x.expectedScaling.isSome
  demands x := x.scaling = x.expectedScaling
  respected := goodTwoStepInit
  broken := { goodTwoStepInit with scaling := some 100 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeScalingFactor.watch : Watch typeScalingFactor where read := look typeInits

/-- preambleTransMax: that of RACH-ConfigGenericTwoStepRA for 2-stepRA, of RACH-ConfigGeneric for 4-stepRA, of beamFailureRecoveryConfig for 4-stepRA and SpCell beam failure recovery when it is configured. -/
abbrev typePreambleTransMax : Rule TypeInit where
  sources := [⟨"38.321", "5.1.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.transMaxApplied.isSome ∧ x.expectedTransMax.isSome
  demands x := x.transMaxApplied = x.expectedTransMax
  respected := goodTwoStepInit
  broken := { goodTwoStepInit with transMaxApplied := some 7 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typePreambleTransMax.watch : Watch typePreambleTransMax where read := look typeInits

/-- For 2-stepRA, the msgA-TransMax applied is the one of cfra-TwoStep for reconfiguration with sync or SCG activation when cfra-TwoStep is configured (none when it has none), else the one of RACH-ConfigCommonTwoStepRA (none when it has none). -/
abbrev typeMsgATransMax : Rule TypeInit where
  sources := [⟨"38.321", "5.1.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.two = true ∧ x.msgAApplied.isSome
  demands x := x.msgAApplied = some x.expectedMsgA
  respected := goodTwoStepInit
  broken := { goodTwoStepInit with msgAApplied := some none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeMsgATransMax.watch : Watch typeMsgATransMax where read := look typeInits

/-- For 2-stepRA, MSGA_PREAMBLE_POWER_RAMPING_STEP takes the value of PREAMBLE_POWER_RAMPING_STEP. -/
abbrev typeMsgAStep : Rule TypeInit where
  sources := [⟨"38.321", "5.1.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.two = true ∧ x.msgAStep.isSome ∧ (x.step.or x.expectedStep).isSome
  demands x := x.msgAStep = x.step.or x.expectedStep
  respected := goodTwoStepInit
  broken := { goodTwoStepInit with msgAStep := some 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeMsgAStep.watch : Watch typeMsgAStep where read := look typeInits

/-- For 4-stepRA and SpCell beam failure recovery with beamFailureRecoveryConfig: beamFailureRecoveryTimer is started if it is configured, and its preambleReceivedTargetPower is applied. -/
abbrev typeBfrParameters : Rule TypeInit where
  sources := [⟨"38.321", "5.1.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.two = false ∧ x.spCellBfr = true ∧ x.bfrConfig = true ∧ ((x.bfrTimer = true ∧ x.timerStarted.isSome) ∨ x.targetApplied.isSome)
  demands x := (x.bfrTimer = true → x.timerStarted ≠ some false) ∧ ∀ t ∈ x.targetApplied, x.bfrTarget = some t
  respected := goodFourStepInit
  broken := { goodFourStepInit with timerStarted := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeBfrParameters.watch : Watch typeBfrParameters where read := look typeInits

/-- When RA_TYPE was switched from 2-stepRA to 4-stepRA, POWER_OFFSET_2STEP_RA takes (PREAMBLE_POWER_RAMPING_COUNTER − 1) × (MSGA_PREAMBLE_POWER_RAMPING_STEP − PREAMBLE_POWER_RAMPING_STEP). -/
abbrev typeOffsetAfterSwitch : Rule TypeInit where
  sources := [⟨"38.321", "5.1.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.two = false ∧ x.switched = true ∧ x.offset2Step.isSome ∧ x.ramping.isSome ∧ x.msgAStepBefore.isSome ∧ (x.step.or x.expectedStep).isSome
  demands x := ∀ c ∈ x.ramping, ∀ a ∈ x.msgAStepBefore, ∀ s ∈ x.step.or x.expectedStep, x.offset2Step = some ((c - 1) * (a - s))
  respected := goodFourStepInit
  broken := { goodFourStepInit with offset2Step := some 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeOffsetAfterSwitch.watch : Watch typeOffsetAfterSwitch where read := look typeInits

end FiveG.Mac
