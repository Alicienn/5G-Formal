import FiveG.Mac.Selection

/-! The transmission of a Random Access Preamble (38.321 5.1.3) and of an MSGA (5.1.3a): power ramping, target power, RA-RNTI and MSGB-RNTI, the instruction to the physical layer, the content of the first MSGA. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A verdict on the procedure: completed, neither successfully nor unsuccessfully (a PDCCH order for an LTM candidate cell). -/
def completed := "completed"
/-- The value of DELTA_PREAMBLE that clause 7.3 gives for the preamble format and subcarrier spacing, when the course knows it: `known deltaOfTable v`. -/
def deltaOfTable := "DELTA_PREAMBLE of clause 7.3"
/-- The MAC CEs that the entity asks the Multiplexing and assembly entity to include: `indicates mux cRntiCe`. -/
def cRntiCe := "C-RNTI MAC CE"
def bfrCe := "BFR MAC CE or Truncated BFR MAC CE"
def enhancedBfrCe := "Enhanced BFR MAC CE or Truncated Enhanced BFR MAC CE"
/-- At least one Serving Cell of the entity is configured with two BFD-RS sets. -/
def twoBfdSets := fact "a Serving Cell with two BFD-RS sets"
/-- spCell-BFR-CBRA is configured with value true. -/
def bfrCbra := "spCell-BFR-CBRA"
/-- The PRACH occasion selected, with its place for the RNTIs: `occasionAt b i ro rep s t f` adds to `occasion` the first OFDM symbol, the first slot in the system frame and the frequency index of the occasion (of the last valid one of a set for Msg1 repetition). -/
def occasionAt (b i ro rep s t f : Int) : List Int := occasion b i ro rep ++ [s, t, f]

/-- RA-RNTI, and with `msgB` MSGB-RNTI, of an occasion on a carrier (0 for NUL, 1 for SUL). -/
def raRntiOf (s t f carrier : Int) (msgB : Bool) : Int := 1 + s + 14 * t + 14 * 80 * f + 14 * 80 * 8 * carrier + (if msgB then 14 * 80 * 8 * 2 else 0)

/-- One transmission, from the start of 5.1.3 (or 5.1.3a, with `two`) to the instruction to the physical layer.
`counter`: PREAMBLE_TRANSMISSION_COUNTER. `suspended`, `lbtBefore`: lower layers notified the suspension of the power ramping counter, or an LBT failure, for the last transmission. `beam`, `beamBefore`: the beam selected now and for the last transmission.
`ltmOrder`, `ltmRetx`, `ltmSame`: initiated by a PDCCH order for an LTM candidate cell, as re-transmission, for the same cell and SSB as the last preamble transmission. `rampBefore`, `ramp`: PREAMBLE_POWER_RAMPING_COUNTER at the start and at the instruction.
`delta`, `deltaTable`: DELTA_PREAMBLE as set, and as clause 7.3 gives it. `target`: PREAMBLE_RECEIVED_TARGET_POWER at the instruction; `secondOccasion`: the occasion is of the second PRACH occasions; `singleTarget`, `dual`, `dualTarget`, `baseTarget`, `msgATarget`: sbfd-RACH-SingleConfig-preambleReceivedTargetPower,
sbfd-RACH-DualConfig configured and its preambleReceivedTargetPower, preambleReceivedTargetPower, msgA-PreambleReceivedTargetPower; `step`, `offset2`, `offsetRo`: PREAMBLE_POWER_RAMPING_STEP, POWER_OFFSET_2STEP_RA, POWER_OFFSET_RO_TYPE.
`place`: s_id, t_id, f_id of the occasion; `carrierId`: 0 for NUL, 1 for SUL; `withoutRnti`: a contention-free preamble for beam failure recovery request or for a PDCCH order for an LTM candidate cell.
The instruction: `instructed` its numbers, `occasionSaid` the occasion selected, `index` PREAMBLE_INDEX, `valid` the PUSCH occasion of the MSGA is valid. `ltmDone`: the procedure was considered completed after it.
First MSGA: `firstMsgA`, `ccch`, `spCellBfr`, `cbra`, `bothSets`, `twoSets`; `cRntiCe`, `bfrCe`, `enhancedCe`: what it asked the Multiplexing and assembly entity to include; `stored`: it stored a MAC PDU from it in the MSGA buffer.
From: 38.321 5.1.3, 38.321 5.1.3a -/
structure Transmission where
  two : Bool := false
  counter : Option Int := none
  suspended : Bool := false
  lbtBefore : Bool := false
  beam : Option Act := none
  beamBefore : Option Act := none
  ltmOrder : Bool := false
  ltmRetx : Bool := false
  ltmSame : Bool := false
  rampBefore : Option Int := none
  ramp : Option Int := none
  delta : Option Int := none
  deltaTable : Option Int := none
  target : Option Int := none
  secondOccasion : Bool := false
  singleTarget : Option Int := none
  dual : Bool := false
  dualTarget : Option Int := none
  baseTarget : Option Int := none
  msgATarget : Option Int := none
  step : Option Int := none
  offset2 : Int := 0
  offsetRo : Int := 0
  place : Option (Int × Int × Int) := none
  carrierId : Int := 0
  withoutRnti : Bool := false
  instructed : Option (List Int) := none
  index : Option Int := none
  valid : Option Bool := none
  ltmDone : Option Bool := none
  firstMsgA : Bool := false
  ccch : Bool := false
  spCellBfr : Bool := false
  cbra : Bool := false
  bothSets : Bool := false
  twoSets : Bool := false
  cRntiCe : Option Bool := none
  bfrCe : Option Bool := none
  enhancedCe : Option Bool := none
  stored : Option Bool := none
deriving DecidableEq

/-- PREAMBLE_POWER_RAMPING_COUNTER goes up by one when PREAMBLE_TRANSMISSION_COUNTER is above one, no suspension nor LBT failure was notified for the last transmission, the beam is the same, and (4-step) not for a PDCCH order for an LTM candidate cell;
and (4-step) for such an order as re-transmission for the same cell and SSB as the last preamble transmission. -/
def Transmission.increments (x : Transmission) : Bool :=
  (x.counter.any (· > 1) && !x.suspended && !x.lbtBefore && x.beam == x.beamBefore && (x.two || !x.ltmOrder)) || (!x.two && x.ltmOrder && x.ltmRetx && x.ltmSame)

/-- The target power the text gives. -/
def Transmission.expectedTarget (x : Transmission) : Option Int :=
  let ramp := match x.ramp, x.step with | some c, some s => some ((c - 1) * s) | _, _ => none
  let base := if x.two then x.msgATarget else if x.secondOccasion && x.singleTarget.isSome then x.singleTarget else if x.secondOccasion && x.dual then x.dualTarget else x.baseTarget
  match base, x.delta, ramp with
  | some b, some d, some r => some (b + d + r + (if x.two then 0 else x.offset2 + x.offsetRo))
  | _, _, _ => none

/-- The RA-RNTI and MSGB-RNTI the text gives; −1 when there is none. -/
def Transmission.expectedRntis (x : Transmission) : Option (List Int) :=
  x.place.map fun (s, t, f) => if x.two then [raRntiOf s t f x.carrierId false, raRntiOf s t f x.carrierId true] else [if x.withoutRnti then -1 else raRntiOf s t f x.carrierId false]

/-- What the instruction to the physical layer must carry, `none` where the course does not let us know. -/
def Transmission.expectedInstruction (x : Transmission) : List (Option Int) :=
  let rntis : List (Option Int) := match x.expectedRntis with
    | some l => l.map some
    | none => if x.two then [none, none] else [none]
  let ramp := match x.ramp, x.step with | some c, some s => some ((c - 1) * s) | _, _ => none
  rntis ++ [x.index, x.target] ++ (if x.two then [x.msgATarget, ramp, x.valid.map fun v => if v then 1 else 0] else [])

def fitsAll : List (Option Int) → List Int → Bool
  | [], [] => true
  | e :: es, v :: vs => (e.all (· == v)) && fitsAll es vs
  | _, _ => false

def Transmission.instructionRight (x : Transmission) : Bool := x.instructed.all (fitsAll x.expectedInstruction)

def transmissionOf (m : Memory) (two : Bool) (r : List Step) : Transmission :=
  let upTo := r.takeWhile fun x => !(x.isDeed "instructs the physical layer" (if two then transmitMsgAName else transmitPreambleName))
  let at_ := (r.find? fun x => x.isDeed "instructs the physical layer" (if two then transmitMsgAName else transmitPreambleName))
  let after := match at_ with | some y => sameCause (r.dropWhile (·.number != y.number) |>.drop 1) | none => []
  let mi := (at_.map (·.before)).getD m
  let occ := mi.selected prachOccasion
  let place := occ.bind fun a => match a.numbers with | [_, _, _, _, s, t, f] => some (s, t, f) | _ => none
  let last := m.lastSent
  let cb := (mi.value preambleIndex).any (·.value == cbPreamble)
  let first := m.sent.all (!·.msgA)
  let said := fun (what : String) => some ((deedsAfter upTo).any fun (a, d) => d && a.verb == "indicates" && a.value == mux && a.name == what)
  { two, counter := m.number preambleTransmissionCounter, suspended := last.any (·.suspended), lbtBefore := last.any (·.lbtFailed), beam := mi.beam, beamBefore := last.bind (·.beam),
    ltmOrder := m.isFor forLtmCandidate, ltmRetx := m.ordered "initial transmission" == some 0, ltmSame := m.previous.any fun p => p.cell == m.raCell && p.beam == mi.beam,
    rampBefore := m.number rampingCounter, ramp := mi.number rampingCounter, delta := numberAfter upTo deltaPreamble, deltaTable := m.knows deltaOfTable,
    target := mi.number targetPower, secondOccasion := occ.any (·.numbers.getD 2 1 == 2), singleTarget := m.param "sbfd-RACH-SingleConfig-preambleReceivedTargetPower", dual := m.has "sbfd-RACH-DualConfig",
    dualTarget := m.param "preambleReceivedTargetPower" "sbfd-RACH-DualConfig", baseTarget := m.param "preambleReceivedTargetPower", msgATarget := m.param "msgA-PreambleReceivedTargetPower",
    step := mi.number rampingStep, offset2 := (mi.number powerOffset2Step).getD 0, offsetRo := (mi.number powerOffsetRoType).getD 0,
    place, carrierId := if (mi.selected carrier).any (·.value == sul) then 1 else 0,
    withoutRnti := !cb && ((m.isFor forSpCellBfr && m.is bfrResources) || m.isFor forLtmCandidate),
    instructed := at_.map (·.act.numbers), index := mi.number preambleIndex, valid := (mi.selected pusch).map (·.value == validOccasion),
    ltmDone := if at_.isSome then doneAfter after fun a => a.verb == "considers" && a.name == raProcedure && a.value == completed else none,
    firstMsgA := two && first, ccch := m.isFor forCcch, spCellBfr := m.isFor forSpCellBfr, cbra := (m.param bfrCbra) == some 1, bothSets := m.isFor forBothBfdSets, twoSets := m.is twoBfdSets,
    cRntiCe := said cRntiCe, bfrCe := said bfrCe, enhancedCe := said enhancedBfrCe, stored := doneAfter upTo fun a => a.verb == "stores" && a.name == msgABuffer && a.value == fromMux }

def transmissions (s : Step) (r : List Step) : List Transmission :=
  if s.isDeed "performs" "5.1.3" then [transmissionOf s.before false r]
  else if s.isDeed "performs" "5.1.3a" then [transmissionOf s.before true r]
  else []

/-- A second preamble transmission on the same SSB, right in every respect. -/
def goodTransmission : Transmission :=
  { counter := some 2, beam := some (selects ssb "" [0]), beamBefore := some (selects ssb "" [0]), rampBefore := some 1, ramp := some 2, delta := some 0, deltaTable := some 0, target := some (-10000),
    baseTarget := some (-10200), step := some 200, place := some (0, 1, 0), instructed := some [15, 5, -10000], index := some 5, ltmDone := some false }

/-- PREAMBLE_POWER_RAMPING_COUNTER is incremented by one in the cases where the text asks it, and is not changed otherwise. -/
abbrev rampingIncrement : Rule Transmission where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rampBefore.isSome ∧ x.ramp.isSome
  demands x := ∀ b ∈ x.rampBefore, x.ramp = some (if x.increments then b + 1 else b)
  respected := goodTransmission
  broken := { goodTransmission with ramp := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rampingIncrement.watch : Watch rampingIncrement where read := look transmissions

/-- DELTA_PREAMBLE is selected, with the value that clause 7.3 gives. -/
abbrev deltaPreambleSelected : Rule Transmission where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.instructed.isSome
  demands x := x.delta.isSome ∧ ∀ d ∈ x.deltaTable, x.delta = some d
  respected := goodTransmission
  broken := { goodTransmission with delta := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deltaPreambleSelected.watch : Watch deltaPreambleSelected where read := look transmissions

/-- PREAMBLE_RECEIVED_TARGET_POWER = the configured target + DELTA_PREAMBLE + (PREAMBLE_POWER_RAMPING_COUNTER − 1) × PREAMBLE_POWER_RAMPING_STEP, plus POWER_OFFSET_2STEP_RA and POWER_OFFSET_RO_TYPE for 4-step RA type. The configured target: msgA-PreambleReceivedTargetPower for 2-step;
for 4-step, on a second PRACH occasion, sbfd-RACH-SingleConfig-preambleReceivedTargetPower when configured, else the preambleReceivedTargetPower of sbfd-RACH-DualConfig when configured; else preambleReceivedTargetPower. -/
abbrev targetPowerFormula : Rule Transmission where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.target.isSome ∧ x.expectedTarget.isSome
  demands x := x.target = x.expectedTarget
  respected := goodTransmission
  broken := { goodTransmission with target := some (-10200) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetPowerFormula.watch : Watch targetPowerFormula where read := look transmissions

/-- The physical layer is told to transmit on the PRACH occasion selected with PREAMBLE_INDEX and PREAMBLE_RECEIVED_TARGET_POWER, and RA-RNTI = 1 + s_id + 14 × t_id + 14 × 80 × f_id + 14 × 80 × 8 × ul_carrier_id (none for a contention-free preamble for beam failure recovery request or for a PDCCH order for an LTM candidate cell);
for an MSGA also MSGB-RNTI, which adds 14 × 80 × 8 × 2, msgA-PreambleReceivedTargetPower, the ramping (PREAMBLE_POWER_RAMPING_COUNTER − 1) × PREAMBLE_POWER_RAMPING_STEP, and the PUSCH resource exactly when the PUSCH occasion is valid. -/
abbrev physicalInstruction : Rule Transmission where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.instructed.isSome
  demands x := x.instructionRight = true
  respected := goodTransmission
  broken := { goodTransmission with instructed := some [16, 5, -10000] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def physicalInstruction.watch : Watch physicalInstruction where read := look transmissions

/-- A procedure initiated by a PDCCH order for an LTM candidate cell is considered completed once the preamble transmission is instructed; another one is not. -/
abbrev ltmOrderCompletes : Rule Transmission where
  sources := [⟨"38.321", "5.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.two = false ∧ x.ltmDone.isSome
  demands x := x.ltmDone = some x.ltmOrder
  respected := goodTransmission
  broken := { goodTransmission with ltmOrder := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmOrderCompletes.watch : Watch ltmOrderCompletes where read := look transmissions

/-- For the first MSGA of the procedure: a C-RNTI MAC CE is asked exactly when the transmission is not for the CCCH logical channel; for SpCell beam failure recovery with spCell-BFR-CBRA true, an Enhanced BFR MAC CE (or its truncated form) when a Serving Cell has two BFD-RS sets and a BFR MAC CE (or its truncated form) otherwise;
for beam failure recovery of both BFD-RS sets of SpCell otherwise, an Enhanced one; and the MAC PDU from the Multiplexing and assembly entity is stored in the MSGA buffer. -/
abbrev firstMsgAContent : Rule Transmission where
  sources := [⟨"38.321", "5.1.3a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.two = true ∧ x.firstMsgA = true ∧ (x.cRntiCe.isSome ∨ x.bfrCe.isSome ∨ x.enhancedCe.isSome ∨ x.stored.isSome)
  demands x := (∀ c ∈ x.cRntiCe, c = !x.ccch) ∧ x.stored ≠ some false ∧
    (if x.spCellBfr ∧ x.cbra then (if x.twoSets then x.enhancedCe ≠ some false else x.bfrCe ≠ some false) else if x.bothSets then x.enhancedCe ≠ some false else True)
  respected := { goodTransmission with two := true, firstMsgA := true, cRntiCe := some true, stored := some true, instructed := none }
  broken := { goodTransmission with two := true, firstMsgA := true, cRntiCe := some true, ccch := true, stored := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstMsgAContent.watch : Watch firstMsgAContent where read := look transmissions

end FiveG.Mac
