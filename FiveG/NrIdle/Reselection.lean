import FiveG.NrIdle.Priorities

/-! The states of figure 5.2.2-1, and when a UE reselects to another cell, and to which one (38.304 5.2.2, 5.2.4.1, 5.2.4.4 to 5.2.4.6). -/
namespace FiveG.NrIdle
open FiveG.Nas

/-! ## States -/

/-- The UE leaves a state of figure 5.2.2-1 (`none`: it had none yet) for another one. `condition`: what it met, in the words beside the arrows.
From: 38.304 5.2.2 -/
structure CellStateChange where
  before : Option String
  condition : String
  after : String
deriving DecidableEq
/-- The arrows that leave each state: the state, the condition, and the states to which it leads. -/
def arrows : List (String × String × List String) :=
  [(storedSelection, suitableFound, [campedNormallyState]), (storedSelection, noSuitableFound, [initialSelection]),
   (initialSelection, suitableFound, [campedNormallyState]), (initialSelection, noSuitableFound, [anyCellSelection]),
   (campedNormallyState, reselectionTrigger, [reselectionFromNormal]), (campedNormallyState, leavesIdle, [connectedMode]), (campedNormallyState, registrationRejected, [anyCellSelection]),
   (reselectionFromNormal, suitableFound, [campedNormallyState]), (reselectionFromNormal, noSuitableFound, [anyCellSelection]),
   (connectedMode, returnsToIdle, [leavingConnected]), (leavingConnected, suitableFound, [campedNormallyState]), (leavingConnected, noSuitableFound, [storedSelection]),
   (anyCellSelection, suitableFound, [campedNormallyState]), (anyCellSelection, acceptableFound, [campedOnAnyCellState]), (anyCellSelection, noAcceptableFound, [anyCellSelection]), (anyCellSelection, usimInserted, [storedSelection, initialSelection]),
   (campedOnAnyCellState, suitableFound, [campedNormallyState]), (campedOnAnyCellState, reselectionTrigger, [reselectionFromAny]), (campedOnAnyCellState, leavesIdle, [connectedForEmergency]),
   (reselectionFromAny, acceptableFound, [campedOnAnyCellState]), (reselectionFromAny, noAcceptableFound, [anyCellSelection]),
   (connectedForEmergency, returnsToIdle, [leavingEmergency]), (leavingEmergency, acceptableFound, [campedOnAnyCellState]), (leavingEmergency, noAcceptableFound, [anyCellSelection])]
/-- Where the UE goes: from any state after the selection of a new PLMN or SNPN and without a USIM or SNPN subscription; else along the arrows. -/
def statesAfter (before : Option String) (condition : String) : Option (List String) :=
  if condition = networkWithInformation then some [storedSelection] else if condition = networkWithoutInformation then some [initialSelection] else if condition = noUsim then some [anyCellSelection]
  else (arrows.find? fun a => some a.1 == before && a.2.1 == condition).map (·.2.2)

/-- The UE goes from state to state as figure 5.2.2-1 shows. A new PLMN or SNPN selection leads to number 1 from any state: to cell selection with stored information, if there is any for the PLMN or SNPN, else to initial cell selection. -/
abbrev statesFollowFigure : Rule CellStateChange where
  sources := [⟨"38.304", "5.2.2"⟩, ⟨"38.304", "5.2.3.1"⟩, ⟨"38.304", "5.2.6"⟩, ⟨"38.304", "5.2.7"⟩, ⟨"38.304", "5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (statesAfter x.before x.condition).isSome
  demands x := ∃ l ∈ statesAfter x.before x.condition, x.after ∈ l
  respected := { before := some storedSelection, condition := noSuitableFound, after := initialSelection }
  broken := { before := some storedSelection, condition := noSuitableFound, after := anyCellSelection }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statesFollowFigure.watch : Watch statesFollowFigure where
  read := observe fun s => if s.deed? "enters the cell state" then (s.before.causes.filter (·.verb == "meets the condition")).map fun c => ⟨s.before.cellState, c.value, s.act.value⟩ else []

/-! ## Priorities -/

/-- The UE uses a reselection priority for a frequency. `broadcast`: the one of the system information of the current cell; `dedicated`: those of dedicated signalling. `current`: it is the frequency of the current cell. `campedNormally`: otherwise it is camped on any cell.
From: 38.304 5.2.4.1 -/
structure PriorityUsed where
  frequency : Nat
  value : Int
  broadcast : Option Int
  dedicated : List (Nat × Int) := []
  current : Bool := false
  campedNormally : Bool := true
deriving DecidableEq

/-- The priority of a frequency is cellReselectionPriority plus cellReselectionSubPriority. When the UE is camped normally and has dedicated priorities, it uses these, and not the broadcast ones; if it has none for the current frequency, this one is the lowest. Otherwise it uses those of the system information of the current cell. The highest and the lowest priority, for the other reasons that the text gives, are not judged here, nor are slices and OD-SIB1. -/
abbrev priorityOfFrequency : Rule PriorityUsed where
  sources := [⟨"38.304", "5.2.4.1"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.value ≠ highestPriority ∧ x.value ≠ lowestPriority
  demands x := if x.campedNormally ∧ x.dedicated ≠ [] then x.dedicated.lookup x.frequency = some x.value else x.broadcast = some x.value
  respected := { frequency := 10, value := 54, broadcast := some 30, dedicated := [(10, 54)] }
  broken := { frequency := 10, value := 30, broadcast := some 30, dedicated := [(20, 54)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityOfFrequency.watch : Watch priorityOfFrequency where
  read := observe fun s => if !s.deed? "uses the reselection priority" || (s.before.is supportsSliceReselection && s.before.is slicesReceived) || (s.before.is supportsOdSib1 && s.before.is odPrioritiesInSystemInformation) then [] else
    let x : Nat × Int := Gtpu.unpack s.act.about
    s.before.servingCell.toList.map fun c => ⟨x.1, x.2, (c.saysOf x.1).priority, s.before.dedicated, c.frequency == x.1, s.before.normally⟩

/-! ## Reselection criteria -/

/-- A neighbouring cell. `rank`: what enters its R value, but for the level. `levels`: its history. `highP`, `highQ`, `lowP`, `lowQ`: ThreshX,HighP, ThreshX,HighQ, ThreshX,LowP and ThreshX,LowQ of its frequency. `timer`: Treselection for it in seconds, after scaling.
From: 38.304 5.2.4.5, 38.304 5.2.4.6 -/
structure Neighbour where
  cell : Nat
  nr : Bool := true
  priority : Int
  rank : RankInputs
  levels : History
  highP : Option Int := none
  highQ : Option Int := none
  lowP : Option Int := none
  lowQ : Option Int := none
  timer : Nat
deriving DecidableEq

/-- The UE reselects to a neighbouring cell now (`taken`), or could. Times are in microseconds. `campedAt`: since when it camps on the serving cell. `servingLowP`, `servingLowQ`: ThreshServing,LowP and ThreshServing,LowQ. `range`: rangeToBestCell. `rivals`: the other neighbouring cells to which it may reselect.
From: 38.304 5.2.4.5, 38.304 5.2.4.6 -/
structure ReselectionCase where
  now : Nat
  campedAt : Nat
  serving : Neighbour
  servingLowP : Option Int := none
  servingLowQ : Option Int := none
  range : Option Int := none
  neighbour : Neighbour
  rivals : List Neighbour := []
  taken : Bool := true
deriving DecidableEq

/-- The rank of a cell at a time, if it then fulfils the cell selection criterion S. -/
def Neighbour.rankAt (n : Neighbour) (t : Nat) : Option RankedCell := (n.levels.at t).bind fun l => if l.srxlev > 0 && l.squal > 0 then some ⟨n.cell, { n.rank with measured := l.rsrp }.value, l.beams⟩ else none
def ReselectionCase.higher (x : ReselectionCase) : Bool := decide (x.neighbour.priority > x.serving.priority)
def ReselectionCase.lower (x : ReselectionCase) : Bool := decide (x.neighbour.priority < x.serving.priority)
def ReselectionCase.equal (x : ReselectionCase) : Bool := x.neighbour.priority == x.serving.priority
/-- The ranked cells at a time: the serving cell and the NR neighbours of equal priority. -/
def ReselectionCase.rankedAt (x : ReselectionCase) (t : Nat) : List RankedCell := ((x.serving :: x.neighbour :: x.rivals).filter fun n => n.nr && n.priority == x.serving.priority).filterMap (·.rankAt t)
/-- The neighbour is better than the serving cell at this time according to the ranking. -/
def ReselectionCase.betterAt (x : ReselectionCase) (t : Nat) : Bool := match x.neighbour.rankAt t, x.serving.rankAt t with
  | some n, some s => comesBefore x.range (highestR (x.rankedAt t)) n s
  | some _, none => true
  | none, _ => false
/-- The thresholds that the criteria need are known. -/
def ReselectionCase.known (x : ReselectionCase) : Bool :=
  if x.equal then x.neighbour.nr else if x.higher then (if x.servingLowQ.isSome then x.neighbour.highQ.isSome else x.neighbour.highP.isSome)
  else if x.servingLowQ.isSome then x.neighbour.lowQ.isSome else x.servingLowP.isSome && x.neighbour.lowP.isSome
/-- The criterion on the levels at this time. -/
def ReselectionCase.fulfilledAt (x : ReselectionCase) (t : Nat) : Bool :=
  if x.equal then x.betterAt t else match x.neighbour.levels.at t, x.serving.levels.at t with
    | some n, some s =>
      if x.higher then (if x.servingLowQ.isSome then x.neighbour.highQ.any fun q => n.squal > q else x.neighbour.highP.any fun p => n.srxlev > p)
      else match x.servingLowQ with
        | some q => s.squal < q && x.neighbour.lowQ.any fun l => n.squal > l
        | none => (x.servingLowP.any fun p => s.srxlev < p) && x.neighbour.lowP.any fun p => n.srxlev > p
    | _, _ => false
/-- The criterion has been fulfilled during Treselection. -/
def ReselectionCase.lasts (x : ReselectionCase) : Bool := lastsDuring x.now (x.neighbour.timer * 1000000) (x.serving.levels :: x.neighbour.levels :: if x.equal then x.rivals.map (·.levels) else []) x.fulfilledAt
def ReselectionCase.overOneSecond (x : ReselectionCase) : Bool := decide (x.now - x.campedAt > 1000000)
def ReselectionCase.met (x : ReselectionCase) : Bool := x.overOneSecond && x.lasts
def ReselectionCase.highestRanked (x : ReselectionCase) : Bool := isBest x.range (x.rankedAt x.now) x.neighbour.cell

/-- The facts open a priority other than the signalled one for some frequency, which they do not name: one that the UE has to use (T325 with deprioritisation, HSDN cells, the current frequency without a dedicated priority), or one that it may choose (sidelink, ranging, an Aerial UE, a mobile-IAB cell, MBS broadcast, shared spectrum with unsuitable best cells). -/
def Phone.otherPriorityOpen (p : Phone) : Bool :=
  let high : IdleDeed [considersFrequency highest] := { deed := considersFrequency highest, known := p.known }
  let low : IdleDeed [considersFrequency lowest] := { deed := considersFrequency lowest, known := p.known }
  p.is hsdnCapable || decide (mayBeHighest.applies high) || decide (mayBeLowest.applies low) || decide (mustBeLowest.applies low)
/-- The cell as a neighbour, with the parameters of the serving cell. When another priority is open, the priority of a frequency is known only if the UE said which one it uses: without it, the cell is left out and no reselection rule judges with it. -/
def Phone.neighbour (p : Phone) (s c : Cell) : Option Neighbour :=
  let q := s.saysOf c.frequency
  let priority := if p.otherPriorityOpen && (p.priorities.lookup c.frequency).isNone then none else p.priorityOf s c.frequency
  match priority, p.timerFor s c with
  | some v, some t => some ⟨c.id, c.rat == .nr, v, p.rankInputs s c 0, p.history c.id, q.lookup "ThreshX,HighP", q.lookup "ThreshX,HighQ", q.lookup "ThreshX,LowP", q.lookup "ThreshX,LowQ", t⟩
  | _, _ => none
/-- The reselections that are open to the UE now, each as if it was taken. -/
def Phone.reselections (p : Phone) (t : Nat) : List ReselectionCase := match p.servingCell with
  | none => []
  | some s => match p.neighbour s s with
    | none => []
    | some serving =>
      let open' := (p.cells.toList.filter fun (_, c) => c.id != s.id && !p.excludesNow t c && p.mayTake s c).filterMap fun (_, c) => p.neighbour s c
      open'.map fun n => { now := t, campedAt := p.campedAt, serving, servingLowP := s.parameters.lookup "threshServingLowP", servingLowQ := s.parameters.lookup "threshServingLowQ", range := s.parameters.lookup "rangeToBestCell", neighbour := n, rivals := open'.filter (·.cell != n.cell) }
/-- The cell to which the UE reselects by this event. -/
def IdleStep.reselectsTo (s : IdleStep) : Option Nat := match s.camps, s.before.serving with
  | some c, some old => if c.id == old then none else some c.id
  | _, _ => none
def reselectionCases (es : List Event) : List (Nat × ReselectionCase) := observe (fun s => match s.reselectsTo with
  | some c => (s.before.reselections s.time).filter (·.neighbour.cell == c)
  | none => []) es

/-- A level for the examples: this RSRP and Srxlev, and this Squal. -/
def levelOf (rsrp srxlev squal : Int) : Level := ⟨rsrp, -1000, srxlev, squal, 1⟩
def exampleServing : Neighbour := { cell := 1, priority := 40, rank := { serving := true, measured := 0, hysteresis := 200 }, levels := [(0, levelOf (-9000) 3000 1000)], timer := 2 }
def exampleNeighbour (priority : Int) : Neighbour := { cell := 2, priority, rank := { serving := false, measured := 0 }, levels := [(0, levelOf (-8000) 4000 1000)], highP := some 2000, lowP := some 2000, timer := 2 }

/-- The UE reselects to a new cell only if more than 1 second has elapsed since it camped on the serving cell, and during Treselection: for a higher priority, the cell has had Squal > ThreshX,HighQ if threshServingLowQ is broadcast, else Srxlev > ThreshX,HighP; for a lower priority, the serving cell has had Squal < ThreshServing,LowQ and the new one Squal > ThreshX,LowQ if threshServingLowQ is broadcast, else Srxlev < ThreshServing,LowP and Srxlev > ThreshX,LowP; for an equal priority or the same frequency, the cell has been better than the serving cell in the ranking. -/
abbrev reselectsOnlyWhenMet : Rule ReselectionCase where
  sources := [⟨"38.304", "5.2.4.5"⟩, ⟨"38.304", "5.2.4.6"⟩, ⟨"38.304", "5.2.4.7.0"⟩, ⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.taken = true ∧ x.known = true
  demands x := x.overOneSecond = true ∧ x.lasts = true
  respected := { now := 3000000, campedAt := 0, serving := exampleServing, neighbour := exampleNeighbour 50 }
  broken := { now := 3000000, campedAt := 2000000, serving := exampleServing, neighbour := exampleNeighbour 50 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectsOnlyWhenMet.watch : Watch reselectsOnlyWhenMet where read := reselectionCases

/-- A reselection that is open to the UE, `case`, and what the UE does: it reselects, to this cell or to another one, or it stays on its serving cell though it has had the time to leave it.
From: 38.304 5.2.4.5, 38.304 5.2.4.6 -/
structure ReselectionDue where
  case : ReselectionCase
  reselects : Bool := true
deriving DecidableEq
def reselectionsDue (es : List Event) : List (Nat × ReselectionDue) := observe (fun s =>
  if s.reselectsTo.isSome then (s.before.reselections s.time).map (⟨·, true⟩) else if s.saying == .settled then (s.before.reselections s.time).map (⟨·, false⟩) else []) es

/-- When these conditions are met for a cell to which the UE may reselect, and which, for an equal priority, is the one that the ranking designates, the UE does not stay on its serving cell: it reselects. To which cell, when several meet them, is in `reselectsToBestOffer` and `reselectsToHighestRanked`. -/
abbrev reselectsWhenMet : Rule ReselectionDue where
  sources := [⟨"38.304", "5.2.4.5"⟩, ⟨"38.304", "5.2.4.6"⟩, ⟨"38.304", "5.2.4.7.0"⟩, ⟨"38.304", "4.1"⟩, ⟨"38.304", "5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.case.known = true ∧ x.case.met = true ∧ (x.case.equal = false ∨ x.case.highestRanked = true)
  demands x := x.reselects = true
  respected := { case := { now := 3000000, campedAt := 0, serving := exampleServing, neighbour := exampleNeighbour 40 } }
  broken := { case := { now := 3000000, campedAt := 0, serving := exampleServing, neighbour := exampleNeighbour 40 }, reselects := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectsWhenMet.watch : Watch reselectsWhenMet where read := reselectionsDue

/-- For the same frequency or an equal priority, the UE reselects to the highest ranked cell. If rangeToBestCell is configured: among the cells whose R value is within this range of the highest one, to the one with the most beams above the threshold, and among several such cells to the highest ranked. -/
abbrev reselectsToHighestRanked : Rule ReselectionCase where
  sources := [⟨"38.304", "5.2.4.6"⟩, ⟨"38.304", "5.2.4.5"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.taken = true ∧ x.known = true ∧ x.equal = true
  demands x := x.highestRanked = true
  respected := { now := 3000000, campedAt := 0, serving := exampleServing, neighbour := exampleNeighbour 40 }
  broken := { now := 3000000, campedAt := 0, serving := exampleServing, neighbour := exampleNeighbour 40, rivals := [{ exampleNeighbour 40 with cell := 3, levels := [(0, levelOf (-7000) 5000 1000)] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectsToHighestRanked.watch : Watch reselectsToHighestRanked where read := reselectionCases

/-- A cell that meets the reselection criteria. `rsrp`: its level.
From: 38.304 5.2.4.5 -/
structure ReselectionOffer where
  cell : Nat
  nr : Bool := true
  priority : Int
  ranked : RankedCell
  rsrp : Int
deriving DecidableEq
/-- The UE reselects to `taken` while all these cells meet the criteria. `servingPriority`: that of the serving frequency.
From: 38.304 5.2.4.5 -/
structure ReselectionChoice where
  servingPriority : Int
  range : Option Int := none
  offers : List ReselectionOffer
  taken : ReselectionOffer
deriving DecidableEq
def reselectionChoices (es : List Event) : List (Nat × ReselectionChoice) := observe (fun s => match s.reselectsTo with
  | none => []
  | some c =>
    let offer (n : Neighbour) : Option ReselectionOffer := (n.levels.at s.time).map fun l => ⟨n.cell, n.nr, n.priority, ⟨n.cell, { n.rank with measured := l.rsrp }.value, l.beams⟩, l.rsrp⟩
    let met := (s.before.reselections s.time).filter fun x => x.known && x.met
    let offers := met.filterMap fun x => offer x.neighbour
    match met, offers.find? (·.cell == c) with
    | m :: _, some taken => [⟨m.serving.priority, m.range, offers, taken⟩]
    | _, _ => []) es

/-- If more than one cell meets the reselection criteria, a higher priority takes precedence over a lower one. On the highest priority frequencies, the UE reselects to the highest ranked cell among those that meet the criteria if they are NR frequencies, else to the strongest one. -/
abbrev reselectsToBestOffer : Rule ReselectionChoice where
  sources := [⟨"38.304", "5.2.4.5"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.offers.length > 1
  demands x := (∀ o ∈ x.offers, o.priority ≤ x.taken.priority) ∧ (x.taken.priority ≠ x.servingPriority →
    if x.taken.nr then isBest x.range ((x.offers.filter fun o => o.nr && o.priority == x.taken.priority).map (·.ranked)) x.taken.cell else ∀ o ∈ x.offers, o.nr = false → o.priority = x.taken.priority → o.rsrp ≤ x.taken.rsrp)
  respected := { servingPriority := 40, offers := [⟨2, true, 50, ⟨2, -8000, 1⟩, -8000⟩, ⟨3, true, 50, ⟨3, -9000, 1⟩, -9000⟩], taken := ⟨2, true, 50, ⟨2, -8000, 1⟩, -8000⟩ }
  broken := { servingPriority := 40, offers := [⟨2, true, 50, ⟨2, -8000, 1⟩, -8000⟩, ⟨3, true, 60, ⟨3, -9000, 1⟩, -9000⟩], taken := ⟨2, true, 50, ⟨2, -8000, 1⟩, -8000⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectsToBestOffer.watch : Watch reselectsToBestOffer where read := reselectionChoices

/-! ## Ranking -/

/-- The UE ranks a cell with this R value, or does not rank it. `fulfilsS`: the cell fulfils the cell selection criterion S.
From: 38.304 5.2.4.6 -/
structure CellRanking where
  inputs : RankInputs
  fulfilsS : Bool
  value : Int
  ranked : Bool := true
deriving DecidableEq
def cellRankings (es : List Event) : List (Nat × CellRanking) := observe (fun s => if !s.judged? "ranks the cell" then [] else
  let (c, r) : Nat × Int := Gtpu.unpack s.act.about
  match s.before.servingCell, s.before.cell c, s.before.level c with
  | some a, some b, some l => [⟨s.before.rankInputs a b l.rsrp, l.srxlev > 0 && l.squal > 0, r, s.saying == .deed⟩]
  | _, _, _ => []) es

/-- The UE ranks all cells that fulfil the cell selection criterion S, and no others. -/
abbrev ranksCellsFulfillingS : Rule CellRanking where
  sources := [⟨"38.304", "5.2.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.ranked = x.fulfilsS
  respected := { inputs := { serving := false, measured := -9000 }, fulfilsS := true, value := -9000 }
  broken := { inputs := { serving := false, measured := -13000 }, fulfilsS := false, value := -13000 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranksCellsFulfillingS.watch : Watch ranksCellsFulfillingS where read := cellRankings

/-- The R values are Rs = Qmeas,s + Qhyst – Qoffsettemp for the serving cell, with Qhyst after scaling, and Rn = Qmeas,n – Qoffset – Qoffsettemp for a neighbouring one. Qoffset is Qoffsets,n, or zero if this is not valid; for another frequency, Qoffsetfrequency is added to it. -/
abbrev rankingValues : Rule CellRanking where
  sources := [⟨"38.304", "5.2.4.6"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.ranked = true
  demands x := x.value = if x.inputs.serving then x.inputs.measured + x.inputs.hysteresis - x.inputs.offsetTemp
    else x.inputs.measured - (x.inputs.offsetCell.getD 0 + if x.inputs.inter then x.inputs.offsetFrequency else 0) - x.inputs.offsetTemp
  respected := { inputs := { serving := false, measured := -9000, inter := true, offsetCell := some 200, offsetFrequency := 100 }, fulfilsS := true, value := -9300 }
  broken := { inputs := { serving := true, measured := -9000, hysteresis := 200 }, fulfilsS := true, value := -9200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rankingValues.watch : Watch rankingValues where read := cellRankings

/-- The UE calculates the R values using averaged RSRP results. -/
abbrev ranksWithAverages : Rule (IdleDeed [ranksWithAveragedRsrp]) where
  sources := [⟨"38.304", "5.2.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := ranksWithAveragedRsrp }
  broken := { deed := ranksWithAveragedRsrp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranksWithAverages.watch : Watch ranksWithAverages where read := occasions [ranksWithAveragedRsrp]

/-! ## At work -/

/-- A UE selects a cell, then reselects: to the better of two cells on the same frequency, then to a cell of higher priority while another one of lower priority meets nothing. -/
def reselectionScenario : List Event :=
  let a := [0, 0xf1, 0x10]
  let cell (id frequency : Nat) (priority : Int) : Cell := {
    id, frequency, networks := [{ network := a, tac := some [0, 0, 1] }],
    parameters := [("q-RxLevMin", -12000), ("Qhyst", 200), ("cellReselectionPriority", priority), ("TreselectionNR", 1), ("threshServingLowP", 1000)],
    frequencies := [⟨10, [("q-RxLevMin", -12000), ("cellReselectionPriority", 4), ("ThreshX,HighP", 1000), ("ThreshX,LowP", 1000), ("TreselectionNR", 1)]⟩, ⟨20, [("q-RxLevMin", -12000), ("cellReselectionPriority", 5), ("ThreshX,HighP", 1000), ("ThreshX,LowP", 1000), ("TreselectionNR", 1)]⟩] }
  let level (c : Nat) (r : Int) := measures { cell := c, rsrp := r, rsrq := -1000 }
  let at' (s : Saying) (n t : Nat) (a : Act) := say s n (t * 1000000) "ue" a
  story 1 "ue" [(.fact, isUe), (.fact, rrcIdle), (.fact, cellIs (cell 1 10 4)), (.fact, cellIs (cell 2 10 4)), (.fact, cellIs (cell 3 10 4)), (.fact, cellIs (cell 4 20 5)), (.fact, cellIs (cell 5 20 5)), (.cause, nasGives { selected := some a }),
    (.cause, finds networkWithoutInformation), (.deed, entersCellState initialSelection), (.cause, level 1 (-10000)), (.cause, finds suitableFound), (.deed, entersCellState campedNormallyState), (.deed, campsOn 1 true), (.deed, takesPriority 20 50)] ++
  [at' .cause 21 5 (level 2 (-9000)), at' .cause 22 5 (level 3 (-9500)), at' .deed 23 5 (ranksCell 1 (-9800)), at' .deed 24 5 (ranksCell 2 (-9000)), at' .deed 25 7 (campsOn 2 true),
   at' .cause 26 10 (level 4 (-9000)), at' .cause 27 10 (level 5 (-9900)), at' .deed 28 12 (campsOn 4 true), settles 29 20000000 "ue", at' .deed 30 21 ranksWithAveragedRsrp]

def reselectionSubject : Subject where
  title := "38.304: states, ranking and reselection to another cell"
  members := [⟨statesFollowFigure.watch⟩, ⟨priorityOfFrequency.watch⟩, ⟨reselectsOnlyWhenMet.watch⟩, ⟨reselectsWhenMet.watch⟩, ⟨reselectsToHighestRanked.watch⟩, ⟨reselectsToBestOffer.watch⟩, ⟨ranksCellsFulfillingS.watch⟩, ⟨rankingValues.watch⟩, ⟨ranksWithAverages.watch⟩]
  scenario := reselectionScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
