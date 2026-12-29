import FiveG.NrIdle.Reading

/-! When a UE has to measure, when it may relax or offload its measurements, and its mobility state (38.304 5.2.4.2, 5.2.4.3, 5.2.4.9, 5.2.4.12). -/
namespace FiveG.NrIdle
open FiveG.Nas

/-! ## Measurement rules -/

/-- The UE performs measurements of a kind (`of`), or does not. `srxlev`, `squal`: of the serving cell. `searchP`, `searchQ`: SIntraSearchP and SIntraSearchQ for intra-frequency measurements, SnonIntraSearchP and SnonIntraSearchQ for the others. `distance`: from the reference location of the serving cell, with distanceThresh, if the UE has to look at it. `tnSkipped`: it is about a TN frequency outside whose coverage the UE is, and the UE may skip it. `given`: the frequency is indicated in system information and the UE has a priority for it.
From: 38.304 5.2.4.2 -/
structure MeasurementOccasion where
  of : String
  srxlev : Int
  squal : Int
  searchP : Int
  searchQ : Int
  distance : Option (Nat × Nat) := none
  tnSkipped : Bool := false
  given : Bool := true
  done : Bool := true
deriving DecidableEq
/-- The serving cell is good enough, and near enough where this counts, to do without measurements. -/
def MeasurementOccasion.servingSuffices (x : MeasurementOccasion) : Bool := decide (x.srxlev > x.searchP) && decide (x.squal > x.searchQ) && x.distance.all fun d => d.1 < d.2
def measurementOccasions (es : List Event) : List (Nat × MeasurementOccasion) := observe (fun s => if !s.judged? "performs measurements of" then [] else
  let p := s.before
  match p.servingCell, p.serving.bind p.level with
  | some c, some l =>
    let intra := s.act.name == intraFrequency
    let located := p.is hasLocation && (c.parameters.has "distanceThresh") && ((p.is fixedReferenceBroadcast && p.is supportsFixedCellLocation) || (p.is movingReferenceBroadcast && p.is supportsMovingCellLocation))
    if located && p.numbers.distance.isNone then [] else
    [⟨s.act.name, l.srxlev, l.squal, if intra then c.parameters.get "SIntraSearchP" else c.parameters.get "SnonIntraSearchP" infinite, c.parameters.get (if intra then "SIntraSearchQ" else "SnonIntraSearchQ"),
      if located then p.numbers.distance.map (·, (c.parameters.get "distanceThresh").toNat) else none, !intra && p.is onNtnCell && p.is supportsTnSkipping && p.is hasLocation && p.is coverageListsBroadcast && p.is outsideTnCoverage,
      intra || (p.is inSystemInformation && p.is hasPriorityForIt), s.saying == .deed⟩]
  | _, _ => []) es

/-- The UE performs measurements of higher priority NR inter-frequency or inter-RAT frequencies always. It performs intra-frequency measurements unless the serving cell fulfils Srxlev > SIntraSearchP and Squal > SIntraSearchQ, and those of NR inter-frequency cells of equal or lower priority and inter-RAT frequency cells of lower priority unless it fulfils Srxlev > SnonIntraSearchP and Squal > SnonIntraSearchQ. If the location counts, it performs both also when it is not nearer to the reference location than distanceThresh. This is for frequencies that are given in system information and for which it has a priority; a TN frequency may be left out outside its coverage. -/
abbrev measuresWhenNeeded : Rule MeasurementOccasion where
  sources := [⟨"38.304", "5.2.4.2"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.given = true ∧ x.tnSkipped = false ∧ (x.of = higherFrequencies ∨ (x.of ∈ [intraFrequency, otherFrequencies] ∧ x.servingSuffices = false))
  demands x := x.done = true
  respected := { of := intraFrequency, srxlev := 1000, squal := 500, searchP := 1000, searchQ := 0 }
  broken := { of := higherFrequencies, srxlev := 9000, squal := 900, searchP := 1000, searchQ := 0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measuresWhenNeeded.watch : Watch measuresWhenNeeded where read := measurementOccasions

/-- The UE may choose not to perform intra-frequency measurements, or those of frequencies of equal or lower priority, when the serving cell is above both thresholds and, if the location counts, the UE is nearer to the reference location than distanceThresh. On an NTN cell, a UE that supports it and has its location may choose not to measure a TN frequency outside its coverage, whatever its priority, if coverageAreaInfoList and tn-AreaIdList are broadcast. -/
abbrev mayOmitMeasurements : Rule MeasurementOccasion where
  sources := [⟨"38.304", "5.2.4.2"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.tnSkipped = true ∨ (x.of ∈ [intraFrequency, otherFrequencies] ∧ x.servingSuffices = true)
  demands x := x.done = false
  respected := { of := intraFrequency, srxlev := 1001, squal := 500, searchP := 1000, searchQ := 0, distance := some (4999, 5000), done := false }
  broken := { of := intraFrequency, srxlev := 1001, squal := 500, searchP := 1000, searchQ := 0, distance := some (4999, 5000) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayOmitMeasurements.watch : Watch mayOmitMeasurements where read := measurementOccasions

/-! ## Mobility states -/

/-- The UE counts its cell reselections during TCRmax. `visits`: the cells on which it camped, the last one first. `sizes`: cellEquivalentSize of the cells that have it. `period`: TCRmax in seconds.
From: 38.304 5.2.4.3.0 -/
structure ReselectionCount where
  now : Nat
  period : Nat
  visits : List Visit
  hsdnCapable : Bool := false
  sizes : List (Nat × Nat) := []
  counted : Nat
deriving DecidableEq
/-- A reselection counts for one, or, for an HSDN capable UE, for the cellEquivalentSize of the cell. -/
def ReselectionCount.weight (x : ReselectionCount) (cell : Nat) : Nat := if x.hsdnCapable then (x.sizes.lookup cell).getD 1 else 1
/-- The number of reselections since a time. One that goes back to the cell left just before does not count; with `both`, nor does the one before it. `next`: the cell after the first one of the list. -/
def ReselectionCount.countFrom (x : ReselectionCount) (since : Nat) (both : Bool) : Option Nat → List Visit → Nat
  | next, a :: b :: r =>
    let returns := (r.head?).any fun c => c.cell == a.cell && b.reselected
    let undone := both && next == some b.cell
    (if a.reselected && decide (since < a.time) && !returns && !undone then x.weight a.cell else 0) + x.countFrom since both (some a.cell) (b :: r)
  | _, _ => 0
def ReselectionCount.number (x : ReselectionCount) (both : Bool) : Nat := x.countFrom (x.now - x.period * 1000000) both none x.visits

/-- For the mobility state, the UE counts its cell reselections during TCRmax, but not consecutive ones where a cell is reselected again right after one reselection. If it is HSDN capable, a cell with cellEquivalentSize counts for this number. The text does not say whether only the return is left out or also the reselection before it: both are accepted. -/
abbrev countsReselectionsInPeriod : Rule ReselectionCount where
  sources := [⟨"38.304", "5.2.4.3.0"⟩, ⟨"38.304", "5.2.4.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.number true ≤ x.counted ∧ x.counted ≤ x.number false
  respected := { now := 60000000, period := 60, visits := [⟨50000000, 3, true⟩, ⟨40000000, 2, true⟩, ⟨30000000, 1, false⟩], counted := 2 }
  broken := { now := 60000000, period := 60, visits := [⟨50000000, 1, true⟩, ⟨40000000, 2, true⟩, ⟨30000000, 1, false⟩], counted := 2 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsReselectionsInPeriod.watch : Watch countsReselectionsInPeriod where
  read := observe fun s => if !s.deed? "counts cell reselections" then [] else match s.before.servingCell with
    | none => []
    | some c => (c.parameters.lookup "TCRmax").toList.map fun d =>
      let inPeriod := s.before.visits.takeWhile fun v => decide (s.time - d.toNat * 1000000 < v.time)
      ⟨s.time, d.toNat, s.before.visits.take (inPeriod.length + 2), s.before.is hsdnCapable, inPeriod.filterMap fun v => ((s.before.cell v.cell).bind (·.parameters.lookup "cellEquivalentSize")).map fun n => (v.cell, n.toNat), Gtpu.unpack s.act.about⟩

/-- The UE takes a mobility state, being in `previous`. `counted`: the cell reselections during TCRmax. `ncrM`, `ncrH`: NCR_M and NCR_H. `calmLongEnough`: the criteria for Medium- and High-mobility have not been detected during TCRmaxHyst.
From: 38.304 5.2.4.3.0 -/
structure MobilityTaken where
  previous : String
  counted : Nat
  ncrM : Nat
  ncrH : Nat
  calmLongEnough : Bool := false
  state : String
deriving DecidableEq

/-- The UE enters High-mobility state if it counts more than NCR_H cell reselections during TCRmax; else Medium-mobility state if it counts at least NCR_M; else Normal-mobility state if neither criterion is detected during TCRmaxHyst; until then it stays in its state. -/
abbrev mobilityStateFollowsCount : Rule MobilityTaken where
  sources := [⟨"38.304", "5.2.4.3.0"⟩, ⟨"38.304", "5.2.4.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.state = if x.counted > x.ncrH then highMobility else if x.counted ≥ x.ncrM then mediumMobility else if x.calmLongEnough then normalMobility else x.previous
  respected := { previous := normalMobility, counted := 5, ncrM := 3, ncrH := 5, state := mediumMobility }
  broken := { previous := highMobility, counted := 0, ncrM := 3, ncrH := 5, state := normalMobility }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityStateFollowsCount.watch : Watch mobilityStateFollowsCount where
  read := observe fun s => if !s.deed? "takes the mobility state" then [] else match s.before.servingCell, s.before.counted with
    | some c, some n => match c.parameters.lookup "NCR_M", c.parameters.lookup "NCR_H", c.parameters.lookup "TCRmaxHyst" with
      | some m, some h, some d => [⟨s.before.mobility, n, m.toNat, h.toNat, s.before.calmSince.any fun since => since + d.toNat * 1000000 ≤ s.time, s.act.value⟩]
      | _, _, _ => []
    | _, _ => []

/-- The UE applies Qhyst, in hundredths of a dB, in a mobility state. `high`, `medium`: sf-High and sf-Medium of "Speed dependent ScalingFactor for Qhyst", if they are broadcast.
From: 38.304 5.2.4.3.1 -/
structure HysteresisApplied where
  state : String
  base : Int
  high : Option Int := none
  medium : Option Int := none
  applied : Int
deriving DecidableEq

/-- In High- or Medium-mobility state, the UE adds the sf-High, or the sf-Medium, of the scaling factor for Qhyst to Qhyst, if it is broadcast. In Normal-mobility state, no scaling is applied. -/
abbrev hysteresisIsScaled : Rule HysteresisApplied where
  sources := [⟨"38.304", "5.2.4.3.1"⟩, ⟨"38.304", "5.2.4.3.0"⟩, ⟨"38.304", "5.2.4.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.applied = x.base + (if x.state = highMobility then x.high.getD 0 else if x.state = mediumMobility then x.medium.getD 0 else 0)
  respected := { state := highMobility, base := 400, high := some (-600), medium := some (-200), applied := -200 }
  broken := { state := normalMobility, base := 400, high := some (-600), medium := some (-200), applied := 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hysteresisIsScaled.watch : Watch hysteresisIsScaled where
  read := observe fun s => if !s.deed? "applies Qhyst" then [] else s.before.servingCell.toList.map fun c =>
    ⟨s.before.mobility, c.parameters.get "Qhyst", c.parameters.lookup "sf-Qhyst-High", c.parameters.lookup "sf-Qhyst-Medium", Gtpu.unpack s.act.about⟩

/-- The UE applies Treselection, in seconds, for NR or E-UTRA cells in a mobility state. `high`, `medium`: the scaling factors for this RAT in hundredths, if they are broadcast.
From: 38.304 5.2.4.3.1 -/
structure TimerApplied where
  rat : Rat
  state : String
  base : Nat
  high : Option Int := none
  medium : Option Int := none
  applied : Nat
deriving DecidableEq

/-- In High- or Medium-mobility state, the UE multiplies TreselectionNR for NR cells and TreselectionEUTRA for E-UTRA cells by the sf-High, or the sf-Medium, of the scaling factor for it, if it is broadcast, and rounds the result up to the next second. In Normal-mobility state, no scaling is applied. TreselectionNR is the one set for the target NR frequency, if there is one. -/
abbrev timerIsScaled : Rule TimerApplied where
  sources := [⟨"38.304", "5.2.4.3.1"⟩, ⟨"38.304", "5.2.4.3.0"⟩, ⟨"38.304", "5.2.4.7.0"⟩, ⟨"38.304", "5.2.4.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.applied = scaledTimer x.state x.base x.high x.medium
  respected := { rat := .nr, state := mediumMobility, base := 3, high := some 25, medium := some 75, applied := 3 }
  broken := { rat := .nr, state := highMobility, base := 5, high := some 25, medium := some 75, applied := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerIsScaled.watch : Watch timerIsScaled where
  read := observe fun s => if !s.deed? "applies Treselection" then [] else
    let (rat, n, frequency) : Rat × Nat × Nat := Gtpu.unpack s.act.about
    let name := if rat == .nr then "NR" else "EUTRA"
    match s.before.servingCell with
    | some c => ((if rat == .nr then (c.saysOf frequency).lookup "TreselectionNR" else none).or (c.parameters.lookup ("Treselection" ++ name))).toList.map fun t => ⟨rat, s.before.mobility, t.toNat, c.parameters.lookup ("sf-" ++ name ++ "-High"), c.parameters.lookup ("sf-" ++ name ++ "-Medium"), n⟩
    | none => []

/-! ## Relaxed measurements -/

/-- A threshold that need not be configured: the value is above it, or there is none. -/
def aboveIfConfigured (value : Int) (threshold : Option Int) : Bool := threshold.all fun t => value > t
/-- The criterion of this name has been fulfilled for its period. -/
def Phone.lastedFor (p : Phone) (now : Nat) (which : String) : Bool := match p.references.lookup which, (p.servingCell).bind (·.parameters.lookup (periodNames which).2) with
  | some r, some d => r.since.any fun since => since + d.toNat * 1000000 ≤ now
  | _, _ => false

/-- The UE takes a relaxed measurement criterion as fulfilled, or as not fulfilled. `reference`: SrxlevRef, SrxlevRefStationary or Qrxlevmeas_lrRef; `level`: the current Srxlev, or Qrxlevmeas_lr for the criterion on LR. `delta`: SSearchDeltaP, SSearchDeltaP-Stationary or SSearchDeltaP-LPWUS. `thresholdP`, `thresholdQ`: SSearchThresholdP and SSearchThresholdQ, or SSearchThresholdP2 and SSearchThresholdQ2. `stationaryLasts`: the stationary criterion has been fulfilled for TSearchDeltaP-Stationary.
From: 38.304 5.2.4.9.1, 38.304 5.2.4.9.2, 38.304 5.2.4.9.3, 38.304 5.2.4.9.4, 38.304 5.2.4.12.5 -/
structure RelaxationCriterion where
  which : String
  level : Int
  squal : Int := 0
  reference : Int := 0
  delta : Int := 0
  thresholdP : Int := 0
  thresholdQ : Option Int := none
  stationaryLasts : Bool := false
  taken : Bool := true
deriving DecidableEq

/-- The criteria for low mobility, for a stationary (e)RedCap UE, and for low mobility for LP-WUS on MR or on LR are fulfilled when the reference value minus the current value is below SSearchDeltaP, SSearchDeltaP-Stationary or SSearchDeltaP-LPWUS. The criterion for a UE not at cell edge is fulfilled when Srxlev > SSearchThresholdP and, if it is configured, Squal > SSearchThresholdQ. The criterion for a stationary (e)RedCap UE not at cell edge is fulfilled when the stationary one is for TSearchDeltaP-Stationary, Srxlev > SSearchThresholdP2 and, if it is configured, Squal > SSearchThresholdQ2. -/
abbrev relaxationCriteria : Rule RelaxationCriterion where
  sources := [⟨"38.304", "5.2.4.9.1"⟩, ⟨"38.304", "5.2.4.9.2"⟩, ⟨"38.304", "5.2.4.9.3"⟩, ⟨"38.304", "5.2.4.9.4"⟩, ⟨"38.304", "5.2.4.12.5"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.which ∈ [lowMobility, stationary, lpwusMr, lpwusLr, notAtCellEdge, stationaryNotAtCellEdge]
  demands x := x.taken = if x.which = notAtCellEdge then decide (x.level > x.thresholdP) && aboveIfConfigured x.squal x.thresholdQ
    else if x.which = stationaryNotAtCellEdge then x.stationaryLasts && decide (x.level > x.thresholdP) && aboveIfConfigured x.squal x.thresholdQ
    else decide (x.reference - x.level < x.delta)
  respected := { which := lowMobility, level := 2000, reference := 2200, delta := 300 }
  broken := { which := notAtCellEdge, level := 2000, squal := 100, thresholdP := 1000, thresholdQ := some 100 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaxationCriteria.watch : Watch relaxationCriteria where
  read := observe fun s => if !s.judged? "takes the relaxed measurement criterion as fulfilled" then [] else match s.before.servingCell, s.before.serving.bind s.before.level with
    | some c, some l =>
      let taken := s.saying == .deed
      let which := s.act.name
      if which == notAtCellEdge then (c.parameters.lookup "SSearchThresholdP").toList.map fun t => { which, level := l.srxlev, squal := l.squal, thresholdP := t, thresholdQ := c.parameters.lookup "SSearchThresholdQ", taken }
      else if which == stationaryNotAtCellEdge then (c.parameters.lookup "SSearchThresholdP2").toList.map fun t =>
        { which, level := l.srxlev, squal := l.squal, thresholdP := t, thresholdQ := c.parameters.lookup "SSearchThresholdQ2", stationaryLasts := s.before.lastedFor s.time stationary, taken }
      else match s.before.references.lookup which, c.parameters.lookup (periodNames which).1, (if which == lpwusLr then s.before.lrLevel else some l.srxlev) with
        | some r, some delta, some level => [{ which, level, reference := r.value, delta, taken }]
        | _, _, _ => []
    | _, _ => []

/-- The UE sets a reference value, or does not. `reference`: the one that it had since it camps on this cell, if any. `current`: the current Srxlev, or Qrxlevmeas_lr for LR. `failedLongEnough`: the criterion has not been met for its period. `typeChanged`: for LP-WUS, the measurement type changed to the one of this reference.
From: 38.304 5.2.4.9.1, 38.304 5.2.4.9.3, 38.304 5.2.4.12.5 -/
structure ReferenceSetting where
  which : String
  reference : Option Int
  current : Int
  failedLongEnough : Bool := false
  typeChanged : Bool := false
  value : Int
  done : Bool := true
deriving DecidableEq

/-- The UE sets SrxlevRef, SrxlevRefStationary or Qrxlevmeas_lrRef to the current value of the serving cell after it selects or reselects a new cell, when the current value is above the reference, and when the criterion has not been met for TSearchDeltaP, TSearchDeltaP-Stationary or TSearchDeltaP-LPWUS; for LP-WUS, also when the measurement type changes from LR to MR for the one, from MR to LR for the other. At other times it does not set it. -/
abbrev referencesAreSet : Rule ReferenceSetting where
  sources := [⟨"38.304", "5.2.4.9.1"⟩, ⟨"38.304", "5.2.4.9.3"⟩, ⟨"38.304", "5.2.4.12.5"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.which ∈ [lowMobility, stationary, lpwusMr, lpwusLr]
  demands x := if x.reference.isNone ∨ (∃ r ∈ x.reference, x.current > r) ∨ x.failedLongEnough ∨ (x.typeChanged ∧ x.which ∈ [lpwusMr, lpwusLr]) then x.done = true ∧ x.value = x.current else x.done = false
  respected := { which := lowMobility, reference := none, current := 2000, value := 2000 }
  broken := { which := lowMobility, reference := some 2200, current := 2000, value := 2000 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referencesAreSet.watch : Watch referencesAreSet where
  read := observe fun s => if !s.judged? "sets the reference level" then [] else
    let which := s.act.name
    match s.before.servingCell, (if which == lpwusLr then s.before.lrLevel else (s.before.serving.bind s.before.level).map (·.srxlev)) with
    | some c, some current =>
      let r := s.before.references.lookup which
      let failed := match r.bind (·.failsSince), c.parameters.lookup (periodNames which).2 with
        | some since, some d => decide (since + d.toNat * 1000000 ≤ s.time)
        | _, _ => false
      [⟨which, r.map (·.value), current, failed, (which == lpwusMr && s.before.is fromLrToMr) || (which == lpwusLr && s.before.is fromMrToLr), Gtpu.unpack s.act.about, s.saying == .deed⟩]
    | _, _ => []

/-- The UE performs relaxed measurements, or does not. `scope`, `method`: which cells, and the clause of 38.133 with the relaxation method. The next fields say which criteria are configured. `normalFirst`: the UE has performed normal measurements for at least TSearchDeltaP after it selected or reselected the cell; `normalFirstStationary`: for TSearchDeltaP-Stationary. `lowMobilityLasts`: the criterion of 5.2.4.9.1 is fulfilled for TSearchDeltaP; `notAtEdge`: that of 5.2.4.9.2 is fulfilled; `stationaryLasts`: that of 5.2.4.9.3 is for TSearchDeltaP-Stationary; `stationaryNotAtEdge`: that of 5.2.4.9.4 is.
`belowNonIntraSearch`: the serving cell fulfils Srxlev ≤ SnonIntraSearchP or Squal ≤ SnonIntraSearchQ. `inIdleConfig`: the frequency is included in VarMeasIdleConfig, and the UE supports dual connectivity or carrier aggregation between it and the frequency of the serving cell.
From: 38.304 5.2.4.9.0 -/
structure RelaxedMeasurements where
  scope : String
  method : String
  lowMobilityConfigured : Bool := false
  cellEdgeConfigured : Bool := false
  combineConfigured : Bool := false
  redCap : Bool := false
  stationaryConfigured : Bool := false
  stationaryEdgeConfigured : Bool := false
  combine2Configured : Bool := false
  normalFirst : Bool := false
  normalFirstStationary : Bool := false
  lowMobilityLasts : Bool := false
  notAtEdge : Bool := false
  stationaryLasts : Bool := false
  stationaryNotAtEdge : Bool := false
  belowNonIntraSearch : Bool := false
  inIdleConfig : Bool := false
  done : Bool := true
deriving DecidableEq
/-- The methods for the cells of this scope: those for low mobility and not at cell edge, and those for a stationary (e)RedCap UE. -/
def ordinaryMethods (scope : String) : List String := if scope = intraFrequency then ["4.2.2.9", "4.2C.2.7"] else if scope = interScope then ["4.2.2.10", "4.2.2.11", "4.2C.2.8"] else []
def stationaryMethods (scope : String) : List String := if scope = intraFrequency then ["4.2B.2.9"] else if scope = interScope then ["4.2B.2.10", "4.2B.2.11"] else []
/-- The configuration and the criteria allow the ordinary methods for the cells of this scope. -/
def RelaxedMeasurements.ordinaryAllowed (x : RelaxedMeasurements) : Bool :=
  let low := x.normalFirst && x.lowMobilityLasts
  match x.lowMobilityConfigured, x.cellEdgeConfigured with
  | true, false => low
  | false, true => x.notAtEdge && (x.scope == intraFrequency || x.belowNonIntraSearch)
  | true, true => (low && x.notAtEdge) || (!x.combineConfigured && (low || x.notAtEdge))
  | false, false => false
/-- The configuration and the criteria allow the methods for a stationary (e)RedCap UE. -/
def RelaxedMeasurements.stationaryAllowed (x : RelaxedMeasurements) : Bool := x.redCap && x.stationaryConfigured && x.normalFirstStationary &&
  if x.stationaryEdgeConfigured then x.stationaryNotAtEdge || (!x.combine2Configured && x.stationaryLasts) else x.stationaryLasts
def RelaxedMeasurements.allowed (x : RelaxedMeasurements) : Bool := !x.inIdleConfig &&
  (((ordinaryMethods x.scope).contains x.method && x.ordinaryAllowed) || ((stationaryMethods x.scope).contains x.method && x.stationaryAllowed))
def relaxedMeasurements (es : List Event) : List (Nat × RelaxedMeasurements) := observe (fun s => if !s.judged? "performs relaxed measurements" then [] else
  let p := s.before
  let r : RelaxedUse := Gtpu.unpack s.act.about
  match p.servingCell, p.serving.bind p.level with
  | some c, some l =>
    let edge (a b : String) := (c.parameters.lookup a).any fun t => l.srxlev > t && aboveIfConfigured l.squal (c.parameters.lookup b)
    let stationaryLasts := p.lastedFor s.time stationary
    [{ scope := r.scope, method := r.method, lowMobilityConfigured := p.is lowMobilityConfigured, cellEdgeConfigured := p.is cellEdgeConfigured, combineConfigured := p.is combineConfigured, redCap := p.is redCapUe || p.is eRedCapUe,
       stationaryConfigured := p.is stationaryConfigured, stationaryEdgeConfigured := p.is stationaryEdgeConfigured, combine2Configured := p.is combine2Configured, normalFirst := p.is measuredNormally, normalFirstStationary := p.is measuredNormallyStationary,
       lowMobilityLasts := p.lastedFor s.time lowMobility, notAtEdge := edge "SSearchThresholdP" "SSearchThresholdQ", stationaryLasts, stationaryNotAtEdge := stationaryLasts && edge "SSearchThresholdP2" "SSearchThresholdQ2",
       belowNonIntraSearch := l.srxlev ≤ c.parameters.get "SnonIntraSearchP" infinite || l.squal ≤ c.parameters.get "SnonIntraSearchQ", inIdleConfig := p.is inIdleConfigWithCa, done := s.saying == .deed }]
  | _, _ => []) es

/-- The UE may choose to perform relaxed measurements in these cases, with the methods of 38.133 named for each. With lowMobilityEvaluation alone: after normal measurements for TSearchDeltaP on the new cell, when the low mobility criterion is fulfilled for TSearchDeltaP. With cellEdgeEvaluation alone: when the criterion for not at cell edge is fulfilled, for intra-frequency cells, and for the others only if the serving cell is not above both SnonIntraSearchP and SnonIntraSearchQ. With both: when both are fulfilled, or one of them if combineRelaxedMeasCondition is not configured. An (e)RedCap UE likewise with stationaryMobilityEvaluation, cellEdgeEvaluationWhileStationary and combineRelaxedMeasCondition2. Never for a frequency of VarMeasIdleConfig that the UE can use with the serving one for dual connectivity or carrier aggregation. -/
abbrev mayRelaxMeasurements : Rule RelaxedMeasurements where
  sources := [⟨"38.304", "5.2.4.9.0"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.allowed = true
  demands x := x.done = true
  respected := { scope := intraFrequency, method := "4.2.2.9", cellEdgeConfigured := true, notAtEdge := true }
  broken := { scope := intraFrequency, method := "4.2.2.9", cellEdgeConfigured := true, notAtEdge := true, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRelaxMeasurements.watch : Watch mayRelaxMeasurements where read := relaxedMeasurements

/-- The UE performs relaxed measurements in no other case. -/
abbrev relaxesOnlyThen : Rule RelaxedMeasurements where
  sources := [⟨"38.304", "5.2.4.9.0"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.inIdleConfig = false ∧ ((x.method ∈ ordinaryMethods x.scope ∧ x.ordinaryAllowed = true) ∨ (x.method ∈ stationaryMethods x.scope ∧ x.stationaryAllowed = true))
  respected := { scope := interScope, method := "4.2.2.10", lowMobilityConfigured := true, normalFirst := true, lowMobilityLasts := true }
  broken := { scope := interScope, method := "4.2.2.10", cellEdgeConfigured := true, notAtEdge := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaxesOnlyThen.watch : Watch relaxesOnlyThen where read := relaxedMeasurements

/-! ## LP-WUS -/

/-- A UE supporting LP-WUS relaxes its measurements on MR, offloads those of the serving cell to LR, or stops the offloading (`what`), or does not. `lowMobilityCounts`: lowMobilityEvaluationLPWUS is configured and the UE supports the low mobility criterion for LP-WUS. `lowMobilityLasts`: this criterion is fulfilled for TSearchDeltaP-LPWUS.
From: 38.304 5.2.4.12.1, 38.304 5.2.4.12.3 -/
structure LowPowerUse where
  what : String
  levels : LowPowerLevels
  lowMobilityCounts : Bool := false
  lowMobilityLasts : Bool := false
  done : Bool := true
deriving DecidableEq
/-- All of the levels are above their thresholds, as far as these are configured. For the offloading, it is the entry condition. -/
def LowPowerLevels.aboveAll (x : LowPowerLevels) : Bool := decide (x.srxlev > x.mrP) && aboveIfConfigured x.lrLevel x.lrP && aboveIfConfigured x.squal x.mrQ && aboveIfConfigured x.lrQuality x.lrQ
/-- The relaxed measurement criterion, or the entry condition of the offloading. -/
def LowPowerUse.criterion (x : LowPowerUse) : Bool := x.levels.aboveAll ||
  (x.what == relaxesOnMr && x.lowMobilityCounts && decide (x.levels.srxlev > x.levels.secondP) && aboveIfConfigured x.levels.lrLevel x.levels.secondLr && x.lowMobilityLasts)
def lowPowerUses (es : List Event) : List (Nat × LowPowerUse) := observe (fun s =>
  if s.judged? "handles measurements with LP-WUS" && s.before.is supportsLpWus then [⟨s.act.name, Gtpu.unpack s.act.about, s.before.is lowMobilityLpWusConfigured && s.before.is supportsLpWusLowMobility, s.before.is lowMobilityLasts, s.saying == .deed⟩] else []) es

/-- A UE supporting LP-WUS may relax its serving cell and neighbouring cell measurements on MR when Srxlev, Qrxlevmeas_lr, Squal and Qqualmeas_lr are above their relaxation thresholds, as far as these are configured; or, if lowMobilityEvaluationLPWUS is configured and it supports this criterion, when Srxlev and Qrxlevmeas_lr are above the second thresholds and the low mobility criterion for LP-WUS is fulfilled for TSearchDeltaP-LPWUS. It may offload the serving cell measurements to LR when the same levels are above the entry thresholds. -/
abbrev mayUseLowPower : Rule LowPowerUse where
  sources := [⟨"38.304", "5.2.4.12.1"⟩, ⟨"38.304", "5.2.4.12.2"⟩, ⟨"38.304", "5.2.4.12.3"⟩, ⟨"38.304", "5.2.4.12.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.what ∈ [relaxesOnMr, offloadsToLr] ∧ x.criterion = true
  demands x := x.done = true
  respected := { what := offloadsToLr, levels := { srxlev := 3000, squal := 1000, lrLevel := -9000, lrQuality := -1000, mrP := 2000, lrP := some (-10000) } }
  broken := { what := offloadsToLr, levels := { srxlev := 3000, squal := 1000, lrLevel := -9000, lrQuality := -1000, mrP := 2000, lrP := some (-10000) }, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseLowPower.watch : Watch mayUseLowPower where read := lowPowerUses

/-- The UE relaxes and offloads its measurements for LP-WUS only when this criterion, or this entry condition, is fulfilled. -/
abbrev lowPowerOnlyThen : Rule LowPowerUse where
  sources := [⟨"38.304", "5.2.4.12.1"⟩, ⟨"38.304", "5.2.4.12.2"⟩, ⟨"38.304", "5.2.4.12.3"⟩, ⟨"38.304", "5.2.4.12.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.what ∈ [relaxesOnMr, offloadsToLr] ∧ x.done = true
  demands x := x.criterion = true
  respected := { what := relaxesOnMr, levels := { srxlev := 1500, squal := 1000, lrLevel := -9000, lrQuality := -1000, mrP := 2000, secondP := 1000 }, lowMobilityCounts := true, lowMobilityLasts := true }
  broken := { what := relaxesOnMr, levels := { srxlev := 1500, squal := 1000, lrLevel := -9000, lrQuality := -1000, mrP := 2000, secondP := 1000 }, lowMobilityCounts := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowPowerOnlyThen.watch : Watch lowPowerOnlyThen where read := lowPowerUses

/-- A UE supporting LP-WUS stops the serving cell measurement offloading when Qrxlevmeas_lr is below its exit threshold, or Qqualmeas_lr below its own, if this one is configured. -/
abbrev offloadingStops : Rule LowPowerUse where
  sources := [⟨"38.304", "5.2.4.12.3"⟩, ⟨"38.304", "5.2.4.12.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.what = stopsOffloadToLr ∧ (x.levels.lrLevel < x.levels.exitP ∨ ∃ q ∈ x.levels.exitQ, x.levels.lrQuality < q)
  demands x := x.done = true
  respected := { what := stopsOffloadToLr, levels := { srxlev := 3000, squal := 1000, lrLevel := -11000, lrQuality := -1000, exitP := -10500 } }
  broken := { what := stopsOffloadToLr, levels := { srxlev := 3000, squal := 1000, lrLevel := -9000, lrQuality := -2100, exitP := -10500, exitQ := some (-2000) }, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingStops.watch : Watch offloadingStops where read := lowPowerUses

/-! ## At work -/

/-- A UE moves through three cells, takes Medium-mobility, then stays, takes the low mobility criterion as fulfilled and relaxes. -/
def measurementsScenario : List Event :=
  let cell (id : Nat) : Cell := {
    id, frequency := 10, parameters := [("q-RxLevMin", -12000), ("Qhyst", 400), ("sf-Qhyst-Medium", -200), ("TreselectionNR", 3), ("sf-NR-Medium", 50), ("SIntraSearchP", 1000), ("SnonIntraSearchP", 4000),
      ("TCRmax", 60), ("NCR_M", 2), ("NCR_H", 4), ("TCRmaxHyst", 30), ("SSearchDeltaP", 300), ("TSearchDeltaP", 5), ("SSearchThresholdP", 1000)] }
  let level (c : Nat) (r : Int) := measures { cell := c, rsrp := r, rsrq := -1000 }
  let at' (s : Saying) (n t : Nat) (a : Act) := say s n (t * 1000000) "ue" a
  let good : LowPowerLevels := { srxlev := 3000, squal := 1000, lrLevel := -9000, lrQuality := -1000, mrP := 2000, exitP := -8000 }
  story 1 "ue" [(.fact, isUe), (.fact, cellIs (cell 1)), (.fact, cellIs (cell 2)), (.fact, cellIs (cell 3)), (.fact, supportsLpWus), (.fact, lowMobilityConfigured), (.fact, inSystemInformation), (.fact, hasPriorityForIt), (.cause, level 1 (-9000)), (.cause, level 3 (-9000)), (.deed, campsOn 1 true)] ++
  [at' .deed 21 10 (campsOn 2 true), at' .deed 22 20 (campsOn 3 true), at' .deed 23 20 (setsReference lowMobility 3000), at' .deed 24 21 (countsReselections 2), at' .deed 25 21 (takesMobility mediumMobility), at' .deed 26 21 (appliesHysteresis 200), at' .deed 27 21 (appliesTimer .nr 2 10),
   at' .omission 28 22 (performsMeasurements intraFrequency), at' .deed 29 22 (performsMeasurements otherFrequencies), at' .deed 30 22 (performsMeasurements higherFrequencies), at' .deed 31 23 (takesCriterion lowMobility), at' .deed 32 23 (takesCriterion notAtCellEdge),
   at' .fact 33 26 measuredNormally, at' .deed 34 26 (relaxes ⟨intraFrequency, "4.2.2.9", 10⟩), at' .deed 35 26 (onLowPower offloadsToLr good), at' .deed 36 27 (onLowPower stopsOffloadToLr good)]

def measurementsSubject : Subject where
  title := "38.304: measurement rules, mobility states and relaxed measurements"
  members := [⟨measuresWhenNeeded.watch⟩, ⟨mayOmitMeasurements.watch⟩, ⟨countsReselectionsInPeriod.watch⟩, ⟨mobilityStateFollowsCount.watch⟩, ⟨hysteresisIsScaled.watch⟩, ⟨timerIsScaled.watch⟩, ⟨relaxationCriteria.watch⟩,
    ⟨referencesAreSet.watch⟩, ⟨mayRelaxMeasurements.watch⟩, ⟨relaxesOnlyThen.watch⟩, ⟨mayUseLowPower.watch⟩, ⟨lowPowerOnlyThen.watch⟩, ⟨offloadingStops.watch⟩]
  scenario := measurementsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
