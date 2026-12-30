import FiveG.Mac.Transmission

/-! What the entity does when an attempt fails: an LBT failure of a preamble (38.321 5.1.3) or of an MSGA (5.1.3a), a Random Access Response window that ends without a response (5.1.4), an MSGB window likewise (5.1.4a), a contention resolution not successful (5.1.5).
The five share one course: the counter, the problem, the end of the procedure, and the next attempt. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- What failed.
From: 38.321 5.1.3, 38.321 5.1.3a, 38.321 5.1.4, 38.321 5.1.4a, 38.321 5.1.5 -/
inductive Failed where
  | lbtPreamble
  | lbtMsgA
  | rarWindow
  | msgBWindow
  | contention
deriving DecidableEq

/-- The thing that the entity says of a Random Access problem: `indicates upper raProblem`. -/
def raProblem := "Random Access problem"
/-- The contention-free resources of 2-step RA type explicitly signalled: `discards cfTwoStep`. -/
def cfTwoStep := "explicitly signalled contention-free 2-step RA type Random Access Resources"
/-- The criteria of 5.1.2 or 5.1.2a for contention-free resources hold. -/
def cfCriteria := fact "criteria to select contention-free Random Access Resources met"
/-- The instruction to cancel the MSGA payload on its PUSCH resource. -/
def cancelPayload := "cancel the transmission of the MSGA payload"

/-- One failure. `kind`; `time`: when. `counter`: PREAMBLE_TRANSMISSION_COUNTER before, `counterAfter` after; `transMax`, `msgATransMax`, `roTransMax`, `repTransMax`: preambleTransMax, msgA-TransMax, preambleTransMaxRO-Type applied and preambleTransMax-Msg1-Repetition.
`spCell`, `sCell`: where the attempt was. `si`, `sib1`: for SI, SIB1 request. `two`: RA_TYPE is 2-stepRA. `lbtConfig`: lbt-FailureRecoveryConfig is configured.
What it did: `problem`, `unsuccessful`, `next4`, `next2` (5.1.2, 5.1.2a performed), `nextTime`: the time of the first of them; `delayed`; `cancelled`; `raTypeSet`; `typeInit` (5.1.1a performed); `msg3FromA`, `msg3Empty`; `flushedA`, `flushedMsg3`; `discarded2`; `notSuccessful`.
RO type: `cfAny`, `siProvided`, `ro` (RO_TYPE before, 2 for 2nd-RO), `otherSets`: the sets with the same features, and with a repetition number not lower when repeated, for the other PRACH occasions; `roSet`: RO_TYPE set; `setChosen`; `dual`; `prevStep`: PREVIOUS_RO_TYPE_PREAMBLE_POWER_RAMPING_STEP set; `stepBefore`, `stepAfter`; `offsetRo`; `ramp`.
Msg1 repetition: `repeated`, `current`: the set in use; `higher`: the sets with the same features and prach-ConfigurationIndex and a higher number. Backoff: `backoff` PREAMBLE_BACKOFF, `backoffTime` the time selected, `criteria` contention-free criteria met at the next selection, `noPusch`: an SCell whose carrier has no pusch-Config.
From: 38.321 5.1.3, 38.321 5.1.3a, 38.321 5.1.4, 38.321 5.1.4a, 38.321 5.1.5 -/
structure Failure where
  kind : Failed := .rarWindow
  time : Int := 0
  counter : Option Int := none
  counterAfter : Option Int := none
  transMax : Option Int := none
  msgATransMax : Option Int := none
  roTransMax : Option Int := none
  repTransMax : Option Int := none
  spCell : Bool := true
  sCell : Bool := false
  si : Bool := false
  sib1 : Bool := false
  two : Bool := false
  lbtConfig : Bool := false
  problem : Option Bool := none
  unsuccessful : Option Bool := none
  next4 : Option Bool := none
  next2 : Option Bool := none
  nextTime : Option Int := none
  delayed : Option Bool := none
  cancelled : Option Bool := none
  raTypeSet : Option String := none
  typeInit : Option Bool := none
  msg3FromA : Option Bool := none
  msg3Empty : Bool := true
  flushedA : Option Bool := none
  flushedMsg3 : Option Bool := none
  discarded2 : Option Bool := none
  notSuccessful : Option Bool := none
  cfAny : Bool := false
  siProvided : Bool := false
  ro : Int := 1
  otherSets : List RaSet := []
  roSet : Option String := none
  setChosen : Option String := none
  dual : Bool := false
  prevStep : Option Int := none
  stepBefore : Option Int := none
  stepAfter : Option Int := none
  offsetRo : Option Int := none
  ramp : Option Int := none
  repeated : Bool := false
  current : Option RaSet := none
  higher : List RaSet := []
  backoff : Option Int := none
  backoffTime : Option Int := none
  criteria : Bool := false
  noPusch : Bool := false
deriving DecidableEq

def Failure.isLbt (x : Failure) : Bool := x.kind == .lbtPreamble || x.kind == .lbtMsgA
/-- The counter after the increment. -/
def Failure.count (x : Failure) : Option Int := x.counterAfter.or (x.counter.map (· + 1))
def Failure.atMax (x : Failure) : Bool := match x.count, x.transMax with | some c, some t => c == t + 1 | _, _ => false
/-- The problem is indicated at the maximum: only on the SpCell after a preamble, always after an MSGA or a contention resolution. -/
def Failure.problemDue (x : Failure) : Bool := x.atMax && ((x.kind != .lbtPreamble && x.kind != .rarWindow) || x.spCell)
/-- The procedure ends unsuccessfully at the maximum: for SI request (and SIB1 request after a response window, on the SpCell), and on an SCell after a preamble. -/
def Failure.endsDue (x : Failure) : Bool :=
  x.atMax && (if x.kind == .lbtPreamble then (x.spCell && x.si) || x.sCell else if x.kind == .rarWindow then (x.spCell && (x.si || x.sib1)) || x.sCell else x.si)
/-- The switch to 4-step RA type: from an MSGA, an MSGB window or a contention resolution in 2-step RA type, when msgA-TransMax is applied and the counter reaches it plus one. -/
def Failure.switches (x : Failure) : Bool :=
  !x.endsDue && (x.kind == .lbtMsgA || x.kind == .msgBWindow || (x.kind == .contention && x.two)) && (match x.count, x.msgATransMax with | some c, some t => c == t + 1 | _, _ => false)
/-- The RO type changes: after a response window (without resources for SI request either) or a contention resolution in 4-step RA type, with preambleTransMaxRO-Type applied and reached plus one, without contention-free resources, when a set fits on the other occasions. -/
def Failure.switchesRo (x : Failure) : Bool :=
  !x.endsDue && (x.kind == .rarWindow || (x.kind == .contention && !x.two)) && !x.cfAny && (x.kind != .rarWindow || !x.siProvided)
    && (match x.count, x.roTransMax with | some c, some t => c == t + 1 | _, _ => false) && x.otherSets != []
/-- The set of the other RO type to select: the same repetition number, else the next higher. -/
def Failure.otherChoice (x : Failure) : List String :=
  let rep := (x.current.map (·.repetition)).getD 0
  match x.otherSets.filter (·.repetition == rep) with
  | [] => (match (x.otherSets.map (·.repetition)).min? with | some n => (x.otherSets.filter (·.repetition == n)).map (·.name) | none => [])
  | l => l.map (·.name)
/-- Msg1 repetition steps up: after a response window (without resources for SI request either) or a contention resolution in 4-step RA type, with repetitions and without contention-free resources, when the counter reaches once or twice preambleTransMax-Msg1-Repetition plus one and a higher set is available. -/
def Failure.stepsUp (x : Failure) : Bool :=
  !x.endsDue && (x.kind == .rarWindow || (x.kind == .contention && !x.two)) && x.repeated && !x.cfAny && (x.kind != .rarWindow || !x.siProvided)
    && (match x.count, x.repTransMax with | some c, some n => c == n + 1 || c == 2 * n + 1 | _, _ => false) && x.higher != []
def Failure.nextHigher (x : Failure) : List String :=
  match (x.higher.map (·.repetition)).min? with
  | some n => (x.higher.filter (·.repetition == n)).map (·.name)
  | none => []
/-- The next selection: 5.1.2a for 2-step RA type without switch, 5.1.2 otherwise. -/
def Failure.nextIsTwo (x : Failure) : Bool := (x.kind == .lbtMsgA || x.kind == .msgBWindow || (x.kind == .contention && x.two)) && !x.switches

def failureOf (s : Step) (kind : Failed) (r : List Step) : Failure :=
  let m := s.before; let r := sameCause r
  let firstNext := r.find? fun y => y.isDeed "performs" "5.1.2" || y.isDeed "performs" "5.1.2a"
  let cur := (m.selected resourceSet).bind fun a => m.sets.find? (·.name == a.value)
  let second : Bool := m.word roType == some secondRo
  let same := fun (t : RaSet) => cur.any fun c => t.features == c.features
  let repeated := cur.any (·.msg1)
  let applied := fun (p : String) => (m.chosen "applies" p).bind (·.num)
  { kind, time := s.time, counter := m.number preambleTransmissionCounter, counterAfter := numberAfter r preambleTransmissionCounter, transMax := applied "preambleTransMax",
    msgATransMax := applied "msgA-TransMax", roTransMax := applied "preambleTransMaxRO-Type", repTransMax := m.param "preambleTransMax-Msg1-Repetition",
    spCell := m.cellIs spCell m.raCell, sCell := m.cellIs sCell m.raCell, si := m.isFor forSiRequest, sib1 := m.isFor forSib1Request, two := m.word raType == some twoStep, lbtConfig := m.has "lbt-FailureRecoveryConfig",
    problem := some (didAfter r "indicates" raProblem), unsuccessful := doneAfter r fun a => a.verb == "considers" && a.name == raProcedure && a.value == unsuccessfully,
    next4 := saidAfter r "performs" "5.1.2", next2 := saidAfter r "performs" "5.1.2a", nextTime := firstNext.map fun y => (y.time : Int), delayed := saidAfter r delaysTransmission.verb delaysTransmission.name,
    cancelled := some (didAfter r "instructs the physical layer" cancelPayload), raTypeSet := wordAfter r raType, typeInit := saidAfter r "performs" "5.1.1a",
    msg3FromA := doneAfter r fun a => a.verb == "stores" && a.name == msg3Buffer && a.value == fromMsgABuffer, msg3Empty := !m.holds msg3Buffer,
    flushedA := saidAfter r "flushes" msgAHarq, flushedMsg3 := saidAfter r "flushes" msg3Harq, discarded2 := saidAfter r "discards" cfTwoStep,
    notSuccessful := doneAfter r fun a => a.verb == "considers" && a.name == rarReception && a.value == notSuccessful,
    cfAny := m.facts.any (·.name == "contention-free resources provided") || m.is cfreeTwoStep, siProvided := m.is siResources, ro := if second then 2 else 1,
    otherSets := m.sets.filter fun t => t.secondRo != second && same t && (!repeated || cur.any (t.repetition ≥ ·.repetition)),
    roSet := wordAfter r roType, setChosen := ((deedsAfter r).find? fun (a, d) => d && a.verb == "selects" && a.name == resourceSet).map (·.1.value), dual := m.has "sbfd-RACH-DualConfig",
    prevStep := numberAfter r previousRoTypeStep, stepBefore := m.number rampingStep, stepAfter := numberAfter r rampingStep, offsetRo := numberAfter r powerOffsetRoType, ramp := m.number rampingCounter,
    repeated, current := cur, higher := m.sets.filter fun t => same t && t.msg1 && cur.any (fun c => t.prachIndex == c.prachIndex && t.repetition > c.repetition && t.secondRo == c.secondRo),
    backoff := m.number preambleBackoff, backoffTime := ((deedsAfter r).find? fun (a, d) => d && a.verb == "selects" && a.name == backoffTime).bind (·.1.num),
    criteria := (firstNext.map (·.before.is cfCriteria)).getD false, noPusch := m.cellIs sCell m.raCell && !m.is (withPusch m.raCell ((m.selected carrier).map (·.value) |>.getD nul)) }

/-- A response window that ends unanswered, or a contention resolution that fails, or an LBT failure: the situations where the shared course applies. -/
def failures (s : Step) (r : List Step) : List Failure :=
  let m := s.before
  if !m.ongoing then [] else
  if s.saying == .cause && s.act == notified lbtFailure then
    match m.lastSent with
    | some l => [failureOf s (if l.msgA then .lbtMsgA else .lbtPreamble) r]
    | none => []
  else if s.saying == .cause && s.act.verb == "expires" && (s.act.name == raResponseWindow || s.act.name == msgBResponseWindow) then
    let answered := (m.procedure.takeWhile fun a => !(a.verb == "instructs the physical layer")).any fun a => a.verb == "considers" && a.name == rarReception && a.value == successful
    if answered then [] else [failureOf s (if s.act.name == raResponseWindow then .rarWindow else .msgBWindow) r]
  else if s.isDeed "considers" contentionResolution && s.act.value == notSuccessful then [failureOf s .contention r]
  else []

/-- A Random Access Response window that ends without answer in 4-step RA type, early in the procedure: the counter goes up, the next selection comes after the backoff. -/
def goodFailure : Failure :=
  { counter := some 1, counterAfter := some 2, transMax := some 10, problem := some false, unsuccessful := some false, next4 := some true, next2 := some false, nextTime := some 0, backoff := some 0, backoffTime := some 0, notSuccessful := some true }

/-- After an LBT failure, the MSGA payload is cancelled on its PUSCH resource; with lbt-FailureRecoveryConfig the entity selects resources again (5.1.2, or 5.1.2a for an MSGA) without counting the attempt. -/
abbrev lbtFailureHandling : Rule Failure where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.isLbt = true ∧ (x.kind = .lbtMsgA ∨ x.lbtConfig = true)
  demands x := (x.kind = .lbtMsgA → x.cancelled ≠ some false) ∧ (x.lbtConfig = true → (if x.kind = .lbtMsgA then x.next2 ≠ some false else x.next4 ≠ some false) ∧ ∀ c ∈ x.counter, ∀ d ∈ x.counterAfter, d = c)
  respected := { goodFailure with kind := .lbtMsgA, two := true, lbtConfig := true, counterAfter := none, cancelled := some true, next2 := some true, next4 := some false }
  broken := { goodFailure with kind := .lbtMsgA, two := true, lbtConfig := true, counterAfter := none, cancelled := some false, next2 := some true, next4 := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtFailureHandling.watch : Watch lbtFailureHandling where read := look failures

/-- PREAMBLE_TRANSMISSION_COUNTER goes up by one after each failure, except an LBT failure with lbt-FailureRecoveryConfig. -/
abbrev failureCounts : Rule Failure where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩, ⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ¬ (x.isLbt = true ∧ x.lbtConfig = true) ∧ x.counter.isSome
  demands x := ∀ c ∈ x.counter, x.counterAfter = some (c + 1)
  respected := goodFailure
  broken := { goodFailure with counterAfter := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureCounts.watch : Watch failureCounts where read := look failures

/-- A Random Access problem is indicated to upper layers when the counter reaches preambleTransMax + 1, after a preamble only when it was on the SpCell; it is not indicated otherwise. -/
abbrev problemAtMaximum : Rule Failure where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩, ⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ¬ (x.isLbt = true ∧ x.lbtConfig = true) ∧ x.problem.isSome ∧ x.count.isSome ∧ x.transMax.isSome
  demands x := x.problem = some x.problemDue
  respected := goodFailure
  broken := { goodFailure with problem := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemAtMaximum.watch : Watch problemAtMaximum where read := look failures

/-- At preambleTransMax + 1 the procedure ends unsuccessfully: for SI request; after a response window also for SIB1 request; in both cases on the SpCell after a preamble; and always on an SCell after a preamble. It does not end so otherwise. -/
abbrev unsuccessfulAtMaximum : Rule Failure where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩, ⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ¬ (x.isLbt = true ∧ x.lbtConfig = true) ∧ x.unsuccessful.isSome ∧ x.count.isSome ∧ x.transMax.isSome
  demands x := x.unsuccessful = some x.endsDue
  respected := goodFailure
  broken := { goodFailure with unsuccessful := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsuccessfulAtMaximum.watch : Watch unsuccessfulAtMaximum where read := look failures

/-- When the procedure goes on, the entity selects resources again: by 5.1.2a in 2-step RA type without switch, by 5.1.2 otherwise; but for an SCell whose carrier has no pusch-Config, after a response window without contention-free criteria met, it delays the next transmission until a PDCCH order instead. When the procedure ended, it selects nothing. -/
abbrev nextAttempt : Rule Failure where
  sources := [⟨"38.321", "5.1.3"⟩, ⟨"38.321", "5.1.3a"⟩, ⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ¬ (x.isLbt = true ∧ x.lbtConfig = true) ∧ x.count.isSome ∧ x.transMax.isSome ∧ (x.next4.isSome ∨ x.next2.isSome ∨ x.delayed.isSome)
  demands x := if x.endsDue then x.next4 ≠ some true ∧ x.next2 ≠ some true
    else if x.kind = .rarWindow ∧ x.noPusch = true ∧ x.criteria = false then x.delayed ≠ some false ∧ x.next4 ≠ some true
    else if x.nextIsTwo then x.next2 ≠ some false ∧ x.next4 ≠ some true
    else x.next4 ≠ some false ∧ x.next2 ≠ some true
  respected := goodFailure
  broken := { goodFailure with next4 := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextAttempt.watch : Watch nextAttempt where read := look failures

/-- The switch to 4-step RA type, when msgA-TransMax is applied and the counter reaches it plus one after an LBT failure of an MSGA, an MSGB window or a contention resolution in 2-step RA type: RA_TYPE becomes 4-stepRA, the variables of 5.1.1a are initialized again,
the HARQ buffer of the MSGA buffer is flushed, the explicitly signalled contention-free 2-step resources are discarded, and resources are selected by 5.1.2; after an MSGA or an MSGB window, the MAC PDU of the MSGA buffer goes to the Msg3 buffer when it is empty. Without those conditions RA_TYPE is not changed. -/
abbrev switchToFourStep : Rule Failure where
  sources := [⟨"38.321", "5.1.3a"⟩, ⟨"38.321", "5.1.4a"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.kind = .lbtMsgA ∨ x.kind = .msgBWindow ∨ (x.kind = .contention ∧ x.two = true)) ∧ ¬ (x.isLbt = true ∧ x.lbtConfig = true)
  demands x := if x.switches then x.raTypeSet ≠ none ∧ x.raTypeSet = some fourStep ∧ x.typeInit ≠ some false ∧ x.flushedA ≠ some false ∧ x.discarded2 ≠ some false ∧ x.next4 ≠ some false ∧
      (x.kind ≠ .contention ∧ x.msg3Empty = true → x.msg3FromA ≠ some false) else x.raTypeSet = none
  respected := { goodFailure with kind := .msgBWindow, two := true, msgATransMax := some 1, raTypeSet := some fourStep, typeInit := some true, flushedA := some true, discarded2 := some true, msg3FromA := some true }
  broken := { goodFailure with kind := .msgBWindow, two := true, msgATransMax := some 1, raTypeSet := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchToFourStep.watch : Watch switchToFourStep where read := look failures

/-- The change of RO type, when it is due: RO_TYPE becomes the other one, and the set selected is the one of the same features with the same repetition number, else the next higher; with sbfd-RACH-DualConfig, PREVIOUS_RO_TYPE_PREAMBLE_POWER_RAMPING_STEP takes the step before,
and POWER_OFFSET_RO_TYPE becomes (PREAMBLE_POWER_RAMPING_COUNTER − 1) × (previous step − new step). Without those conditions RO_TYPE is not changed. -/
abbrev roTypeChange : Rule Failure where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rarWindow ∨ (x.kind = .contention ∧ x.two = false)
  demands x := if x.switchesRo then x.roSet = some (if x.ro = 2 then firstRo else secondRo) ∧ (∀ c ∈ x.setChosen, c ∈ x.otherChoice) ∧
      (x.dual = true → (∀ p ∈ x.prevStep, x.stepBefore = some p) ∧ ∀ o ∈ x.offsetRo, ∀ c ∈ x.ramp, ∀ p ∈ x.stepBefore, ∀ n ∈ x.stepAfter, o = (c - 1) * (p - n))
    else x.roSet = none
  respected := { goodFailure with roTransMax := some 1, otherSets := [{ name := "second", combination := false, secondRo := true }], current := some plainSet, roSet := some secondRo, setChosen := some "second" }
  broken := { goodFailure with roTransMax := some 1, otherSets := [{ name := "second", combination := false, secondRo := true }], current := some plainSet, roSet := some firstRo, setChosen := some "second" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roTypeChange.watch : Watch roTypeChange where read := look failures

/-- With Msg1 repetition, at once or twice preambleTransMax-Msg1-Repetition plus one, the set with the next higher number, the same features and the same prach-ConfigurationIndex is selected when one is available. -/
abbrev msg1StepUp : Rule Failure where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.stepsUp = true ∧ x.switchesRo = false
  demands x := x.setChosen.isSome ∧ ∀ c ∈ x.setChosen, c ∈ x.nextHigher
  respected := { goodFailure with repeated := true, repTransMax := some 1, current := some (repSet 2), higher := [repSet 4, repSet 8], setChosen := some "rep4" }
  broken := { goodFailure with repeated := true, repTransMax := some 1, current := some (repSet 2), higher := [repSet 4, repSet 8], setChosen := some "rep8" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def msg1StepUp.watch : Watch msg1StepUp where read := look failures

/-- The backoff after a response window, an MSGB window or a contention resolution, when the procedure goes on without switch to 4-step RA type: a time between 0 and PREAMBLE_BACKOFF, and the next selection not before its end unless the criteria for contention-free resources are met. -/
abbrev backoffBeforeRetry : Rule Failure where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.isLbt = false ∧ x.endsDue = false ∧ x.switches = false ∧ (x.backoffTime.isSome ∨ x.nextTime.isSome)
  demands x := (∀ b ∈ x.backoffTime, 0 ≤ b ∧ ∀ p ∈ x.backoff, b ≤ p) ∧ (x.criteria = false → ∀ b ∈ x.backoffTime, ∀ t ∈ x.nextTime, x.time + b ≤ t)
  respected := goodFailure
  broken := { goodFailure with backoffTime := some 10 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backoffBeforeRetry.watch : Watch backoffBeforeRetry where read := look failures

/-- After a response window without matching response the reception is considered not successful; after a contention resolution not successful, the HARQ buffer of the Msg3 buffer is flushed. -/
abbrev failureMarks : Rule Failure where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.kind = .rarWindow ∧ x.notSuccessful.isSome) ∨ (x.kind = .contention ∧ x.flushedMsg3.isSome)
  demands x := x.notSuccessful ≠ some false ∧ (x.kind = .contention → x.flushedMsg3 ≠ some false)
  respected := goodFailure
  broken := { goodFailure with notSuccessful := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureMarks.watch : Watch failureMarks where read := look failures

end FiveG.Mac
