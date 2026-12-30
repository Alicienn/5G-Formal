import Std.Data.TreeMap
import FiveG.NrIdle.Formulas

/-! How a course of events is read: what is known of a UE when something happens, and the situations that the watches of 38.304 find. No rule demands that a UE agrees with this file. -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (unpack)
open FiveG.Nas (Act Saying snpnMode iabNode isUe deletes)

/-- A reference level that the UE set. `since`: from when the criterion that uses it has been fulfilled; `failsSince`: from when it has not.
From: 38.304 5.2.4.9.1 -/
structure Reference where
  value : Int
  since : Option Nat := none
  failsSince : Option Nat := none

/-- The UE camped on this cell at this time. `reselected`: from another cell; otherwise by cell selection.
From: 38.304 5.2.4.3.0 -/
structure Visit where
  time : Nat
  cell : Nat
  reselected : Bool := true
deriving DecidableEq

/-- What is known of a UE. `facts`: what holds now. `causes`: the last one, without what it is about, or what the last camping is. `levels`: for each cell. `serving`: the cell on which it camps, since `campedAt`; `normally`: in the state Camped normally. `visits`: the cells on which it camped, the last one first, back to the switch on. `outCells`, `outFrequencies`: those that the UE excludes as candidates, each with the time until when.
`dedicated`: the priorities of the last RRCRelease. `priorities`: those that the UE says it uses. `mobility`: its mobility state; `counted`: the number of reselections that it counted last; `calmSince`: from when this number has been below NCR_M. `lrLevel`: the level on the LP-WUS receiver.
`searching`: a search for networks was started; `found`: the cells whose networks were read since, and whether a PLMN and an SNPN found there count, or a PLMN only; `reported`: the reports since.
From: none, it is the memory of the reader of a course of events -/
structure Phone where
  facts : List Act := []
  causes : List Act := []
  numbers : UeNumbers := {}
  lists : NasLists := {}
  cells : Std.TreeMap Nat Cell := ∅
  levels : Std.TreeMap Nat History := ∅
  serving : Option Nat := none
  campedAt : Nat := 0
  normally : Bool := true
  visits : List Visit := []
  outCells : List (Nat × Nat) := []
  outFrequencies : List (Nat × Nat) := []
  dedicated : List (Nat × Int) := []
  priorities : List (Nat × Int) := []
  mobility : String := normalMobility
  counted : Option Nat := none
  calmSince : Option Nat := none
  references : List (String × Reference) := []
  lrLevel : Option Int := none
  searching : Bool := false
  found : List (Nat × Bool) := []
  reported : List NetworkReport := []

def Phone.is (p : Phone) (a : Act) : Bool := p.facts.contains a
def Phone.known (p : Phone) : List Act := p.causes ++ (if p.mobility == highMobility then [highMobilityState] else []) ++ p.facts
def Phone.cell (p : Phone) (c : Nat) : Option Cell := p.cells.get? c
def Phone.servingCell (p : Phone) : Option Cell := p.serving.bind p.cell
def Phone.history (p : Phone) (c : Nat) : History := (p.levels.get? c).getD []
def Phone.level (p : Phone) (c : Nat) : Option Level := (p.history c).head?.map (·.2)
/-- A fact becomes true. There is one cell state and one RRC state at a time. -/
def Phone.put (p : Phone) (a : Act) : Phone :=
  let one := a.verb == rrcIdle.verb || a.verb == campedNormally.verb
  { p with facts := a :: p.facts.filter fun b => b != a && !(one && b.verb == a.verb) }

/-! ## Parameters -/

/-- What the cell says of the frequency of another one. For its own frequency, what it says of itself if nothing else is there. -/
def Cell.saysOf (s : Cell) (frequency : Nat) : Parameters := match s.frequencies.find? (·.about == frequency) with
  | some i => i.parameters
  | none => if s.frequency == frequency then s.parameters else []
def Cell.saysOfCell (s : Cell) (cell : Nat) : Parameters := ((s.neighbours.find? (·.about == cell)).map (·.parameters)).getD []

/-- What enters Srxlev and Squal of the cell `c` with the parameters broadcast by `s`. -/
def Phone.levelsWith (p : Phone) (s c : Cell) (rsrp rsrq : Int) : Option SelectionLevels :=
  let q := if s.id == c.id then s.parameters else s.saysOf c.frequency
  let n := s.saysOfCell c.id
  (q.lookup "q-RxLevMin").map fun m =>
    { rsrp, rsrq, qRxLevMin := m, qRxLevMinSul := q.lookup "q-RxLevMinSUL", qRxLevMinOffsetCell := n.get "Qrxlevminoffsetcell", qRxLevMinOffsetCellSul := n.get "QrxlevminoffsetcellSUL",
      qQualMin := q.lookup "q-QualMin", qQualMinOffsetCell := n.get "Qqualminoffsetcell", supportsSul := p.numbers.sul.contains c.id, periodicSearch := p.is periodicSearch,
      qRxLevMinOffset := q.get "Qrxlevminoffset", qQualMinOffset := q.get "Qqualminoffset", qOffsetTemp := c.parameters.get "Qoffsettemp", fr2 := c.fr2, iabMt := p.is iabNode, powerClass := p.numbers.powerClass,
      pMax := q.lookup "p-Max", pMaxSul := q.lookup "p-MaxSUL", supportsAdditionalPmax := p.is supportsAdditionalPmax, additionalPmax := q.lookup "additionalPmax", additionalPmaxSul := q.lookup "additionalPmaxSUL" }

/-- The timer Treselection for a cell, in seconds, after scaling. -/
def Phone.timerFor (p : Phone) (s c : Cell) : Option Nat :=
  let (name, high, medium) := if c.rat == .nr then ("TreselectionNR", "sf-NR-High", "sf-NR-Medium") else ("TreselectionEUTRA", "sf-EUTRA-High", "sf-EUTRA-Medium")
  (((s.saysOf c.frequency).lookup name).or (s.parameters.lookup name)).map fun t => scaledTimer p.mobility t.toNat (s.parameters.lookup high) (s.parameters.lookup medium)
/-- What enters the R value of a cell. -/
def Phone.rankInputs (p : Phone) (s c : Cell) (rsrp : Int) : RankInputs :=
  { serving := s.id == c.id, measured := rsrp, hysteresis := scaledHysteresis p.mobility (s.parameters.get "Qhyst") (s.parameters.lookup "sf-Qhyst-High") (s.parameters.lookup "sf-Qhyst-Medium"),
    inter := s.frequency != c.frequency, offsetCell := (s.saysOfCell c.id).lookup "Qoffsets,n", offsetFrequency := (s.saysOf c.frequency).get "Qoffsetfrequency", offsetTemp := c.parameters.get "Qoffsettemp" }
/-- The reselection priority of a frequency: what the UE says; else, when camped normally, the dedicated one if there are any, and the lowest for the current frequency if it has none; else the one of the system information. With slices or with the priorities of OD-SIB1, only what the UE says is known. -/
def Phone.priorityOf (p : Phone) (s : Cell) (frequency : Nat) : Option Int :=
  match p.priorities.lookup frequency with
  | some v => some v
  | none => if (p.is supportsSliceReselection && p.is slicesReceived) || (p.is supportsOdSib1 && p.is odPrioritiesInSystemInformation) then none
    else if p.normally && !p.dedicated.isEmpty then (match p.dedicated.lookup frequency with | some v => some v | none => if s.frequency == frequency then some lowestPriority else none)
    else (s.saysOf frequency).priority

/-! ## What a cell is for the UE -/

def Phone.status (p : Phone) (c : Cell) : CellStatus :=
  { fields := c.parameters, cags := c.networks.any (!·.cags.isEmpty), nids := c.networks.any fun n => isSnpn n.network, known := p.facts,
    reservedNetworks := (c.networks.filter fun n => n.reserved && (p.lists.selected == some n.network || p.lists.registered == some n.network)).map (·.network), home := p.lists.home, identities := p.numbers.identities,
    otherReason := c.parameters.lookup "barredFor38331" == some 1 }
/-- Whether the cell fulfils the criterion S, if its level is known. -/
def Phone.criterion (p : Phone) (c : Nat) : Option Bool := (p.level c).map fun l => decide (l.srxlev > 0) && decide (l.squal > 0)
def Phone.inLists (p : Phone) (c : Cell) : Option CellInLists := (p.criterion c.id).map fun s => { networks := c.networks, rat := c.rat, lists := p.lists, barred := (p.status c).barred, criterion := s }
/-- The UE may reselect to the cell: it is suitable, or on any cell acceptable, and the lists of the serving cell do not exclude it. -/
def Phone.mayTake (p : Phone) (s c : Cell) : Bool :=
  let n := s.saysOfCell c.id
  n.lookup "excludeListed" != some 1 && ((s.saysOf c.frequency).lookup "allowListed" != some 1 || n.lookup "allowListed" == some 1) &&
  (p.inLists c).any fun x => if p.normally then x.suitable (p.is snpnMode) else x.criterion && !x.barred

/-- The cell, or its frequency, is excluded as a candidate at this time. -/
def Phone.excludesNow (p : Phone) (t : Nat) (c : Cell) : Bool := p.outCells.any (fun x => x.1 == c.id && decide (t < x.2)) || p.outFrequencies.any fun x => x.1 == c.frequency && decide (t < x.2)
def Phone.exclude (p : Phone) (t cell own others : Nat) : Phone :=
  { p with outCells := if own > 0 then (cell, t + own * 1000000) :: p.outCells else p.outCells, outFrequencies := match others, p.cell cell with
    | n + 1, some c => (c.frequency, t + (n + 1) * 1000000) :: p.outFrequencies
    | _, _ => p.outFrequencies }
def Phone.cellState (p : Phone) : Option String := (p.facts.find? (·.verb == campedNormally.verb)).map (·.value)

/-! ## What an event changes -/

def Phone.camp (p : Phone) (t c : Nat) (normally : Bool) : Phone :=
  let p := p.put (if normally then campedNormally else campedOnAnyCell)
  let causes := (if p.serving.isSome then cellReselected else cellChosen) :: if p.serving.isSome && (p.servingCell.map (·.rat)) != (p.cell c).map (·.rat) then [ratReselected] else []
  if p.serving == some c then { p with normally } else { p with serving := some c, campedAt := t, normally, visits := ⟨t, c, p.serving.isSome⟩ :: p.visits, priorities := [], references := [], causes }
/-- The criterion of a reference level, for this level now: the reference minus the level is below the threshold. -/
def Reference.follow (r : Reference) (t : Nat) (level threshold : Int) : Reference :=
  if r.value - level < threshold then { r with since := r.since.or (some t), failsSince := none } else { r with since := none, failsSince := r.failsSince.or (some t) }
/-- The name of the parameters of a criterion: its threshold and its period. -/
def periodNames (which : String) : String × String :=
  if which = lowMobility then ("SSearchDeltaP", "TSearchDeltaP") else if which = stationary then ("SSearchDeltaP-Stationary", "TSearchDeltaP-Stationary") else ("SSearchDeltaP-LPWUS", "TSearchDeltaP-LPWUS")
def Phone.follow (p : Phone) (t : Nat) : Phone := match p.servingCell with
  | none => p
  | some s => { p with references := p.references.map fun (w, r) => (w, match (if w == lpwusLr then p.lrLevel else (p.level s.id).map (·.srxlev)), s.parameters.lookup (periodNames w).1 with
    | some v, some d => r.follow t v d
    | _, _ => r) }
def Phone.measure (p : Phone) (t : Nat) (m : Measurement) : Phone :=
  let level := match m.srxlev, m.squal with
    | some a, some b => some ⟨m.rsrp, m.rsrq, a, b, m.beams⟩
    | _, _ => (p.cell m.cell).bind fun c => (p.levelsWith (p.servingCell.getD c) c m.rsrp m.rsrq).map fun x => ⟨m.rsrp, m.rsrq, x.srxlev, x.squal, m.beams⟩
  match level with
  | some l => if p.level m.cell == some l then p.follow t else { p with levels := p.levels.insert m.cell ((t, l) :: p.history m.cell) }.follow t
  | none => { p with levels := p.levels.erase m.cell }
def Phone.count (p : Phone) (t n : Nat) : Phone := match p.servingCell.bind (·.parameters.lookup "NCR_M") with
  | some m => { p with counted := some n, calmSince := if (n : Int) < m then p.calmSince.or (some t) else none }
  | none => { p with counted := some n }

def Phone.afterCause (p : Phone) (t : Nat) (a : Act) : Phone :=
  let p := if ["measures", "measures on LR", "is given by NAS the lists"].contains a.verb then p else { p with causes := [kind a] }
  match a.verb with
  | "measures" => p.measure t (unpack a.about)
  | "measures on LR" => { p with lrLevel := some (unpack a.about) }.follow t
  | "is given by NAS the lists" => { p with lists := unpack a.about, priorities := [] }
  | "receives RRCRelease" => 
    let l := (unpack a.about : IdleRelease).priorities
    { p with dedicated := l, priorities := [], causes := kind a :: if l.isEmpty then [releaseWithoutPriorities] else [] }
  | "meets" => if a == switchedOn then { causes := [switchedOn] } else if a == networkSelectionAsked || a == t320Expires || a == rrcStateChanges || a == releaseWithoutPriorities then { p with dedicated := [] } else p
  | _ => p
def Phone.afterDeed (p : Phone) (t : Nat) (a : Act) : Phone := match a.verb with
  | "camps on the cell" => p.camp t (unpack a.about) (a.value == "normally")
  | "enters the cell state" =>
    let q := p.put (inCellState a.value)
    if a.value == campedNormallyState || a.value == reselectionFromNormal then { q with normally := true } else if a.value == campedOnAnyCellState || a.value == reselectionFromAny then { q with normally := false } else { q with serving := none }
  | "enters the RRC state" => p.put (inRrc a.value)
  | "uses the reselection priority" => { p with priorities := (unpack a.about : Nat × Int) :: p.priorities.filter (·.1 != (unpack a.about : Nat × Int).1) }
  | "considers the frequency to be of priority" => if a.about.isEmpty then p else { p with priorities := (unpack a.about, if a.value == highest then highestPriority else lowestPriority) :: p.priorities.filter (·.1 != (unpack a.about : Nat)) }
  | "sets the reference level" => { p with references := (a.name, { value := unpack a.about }) :: p.references.filter (·.1 != a.name) }.follow t
  | "counts cell reselections" => p.count t (unpack a.about)
  | "takes the mobility state" => { p with mobility := a.value }
  | "starts a search for available networks" => { p with searching := true, found := [], reported := [] }
  | "searches a carrier" =>
    let s : CarrierSearch := unpack a.about
    if s.forCell then p else { p with found := (s.read.filterMap fun c => if s.ranked.head? == some c then some (c, true) else if s.shared then some (c, false) else none) ++ p.found }
  | "reports to NAS the network" => { p with reported := unpack a.about :: p.reported }
  | "excludes from the candidates" => let e : Exclusion := unpack a.about; if e.whom == thisCell then p.exclude t e.cell e.seconds 0 else p.exclude t e.cell 0 e.seconds
  | "handles the barred cell" => let b : BarredHandling := unpack a.about; p.exclude t b.cell b.seconds b.others
  | "performs" => if a == removesAllLimitations || a == removesBestCellLimitation || a == removesFrequencyLimitation then { p with outCells := [], outFrequencies := [] } else p
  | "deletes" => if a.name == dedicatedPriorities then { p with dedicated := [] } else p
  | _ => p
def Phone.hear (p : Phone) (t : Nat) (s : Saying) (a : Act) : Phone := match s with
  | .cause => p.afterCause t a
  | .deed => p.afterDeed t a
  | .fact => if a.verb == "has the numbers" then { p with numbers := unpack a.about } else if a.verb == "is near the cell" then let c : Cell := unpack a.about; { p with cells := p.cells.insert c.id c } else p.put a
  | .noFact => { p with facts := p.facts.filter (· != a) }
  | .settled => { p with searching := false }
  | .omission => p

/-- One event about a UE. `before`, `after`: what is known of the UE.
From: none, it is one step in the reading of a course of events -/
structure IdleStep where
  number : Nat
  time : Nat
  saying : Saying
  act : Act
  before : Phone
  after : Phone

/-- What is known of each node that is a UE. -/
def replace (l : List (String × Phone)) (node : String) (p : Phone) : List (String × Phone) := match l with
  | [] => [(node, p)]
  | (n, q) :: r => if n == node then (n, p) :: r else (n, q) :: replace r node p
/-- The situations that `f` finds in each step, with the number of the event. All watches of 38.304 are written with it. The list of the results is built backwards. -/
def scan {α : Type} (f : IdleStep → List α) : List Event → List (String × Phone) → List (Nat × α) → List (Nat × α)
  | [], _, found => found.reverse
  | .packet _ :: es, l, found => scan f es l found
  | .inside n t node verb o :: es, l, found => match Act.read verb o with
    | none => scan f es l found
    | some (s, a) => match l.lookup node with
      | none => scan f es (if s == .fact && a == isUe then (node, {}) :: l else l) found
      | some p => if s == .fact && a == isUe then scan f es l found else
        let q := p.hear t s a
        scan f es (replace l node q) ((f ⟨n, t, s, a, p, q⟩).foldl (fun r x => (n, x) :: r) found)
def observe {α : Type} (f : IdleStep → List α) (es : List Event) : List (Nat × α) := scan f es [] []

/-! ## Occasions -/

/-- One of these deeds, that the UE did (`done`) or did not do when it had an occasion. `known`: the last cause, and the facts that hold.
From: none, it is what the events say of one deed -/
structure IdleDeed (deeds : List Act) where
  deed : Act
  done : Bool := true
  known : List Act := []
deriving DecidableEq
def IdleDeed.is {l : List Act} (x : IdleDeed l) (a : Act) : Bool := x.known.contains a

/-- Deeds that follow from others: a UE that camps on a barred cell selects it; one that reselects to a cell considers it as a candidate, and `excludedForNow` is known if an exclusion of this cell or its frequency still runs. -/
def implied (s : IdleStep) : List (Act × List Act) := if s.act.verb != "camps on the cell" || s.saying != .deed then [] else
  (match s.before.cell (unpack s.act.about) with
    | some c => let x := s.before.status c; if x.barred && !(x.exempt && s.act.value != "normally") then [(selectsBarredCell, [barredCellMet])] else []
    | none => []) ++ (if s.act.value == "normally" then [] else [(entersCellState campedOnAnyCellState, [])]) ++ match s.before.servingCell, s.before.cell (unpack s.act.about) with
  | some a, some c => if a.id == c.id then [] else
    let n := a.saysOfCell c.id
    let says (b : Bool) (f : Act) : List Act := if b then [f] else []
    [(considersCandidate, says (n.lookup "excludeListed" == some 1) excludeListed ++ says ((a.saysOf c.frequency).lookup "allowListed" == some 1) allowListConfigured ++ says (n.lookup "allowListed" == some 1) allowListed ++ says (s.before.excludesNow s.time c) excludedForNow)]
  | _, _ => []
def occasions (deeds : List Act) (es : List Event) : List (Nat × IdleDeed deeds) := observe (fun s =>
  (if s.saying == .deed || s.saying == .omission then let a := kind s.act; if deeds.contains a then [⟨a, s.saying == .deed, s.before.known⟩] else [] else [])
  ++ (implied s).filterMap fun (a, l) => if deeds.contains a then some ⟨a, true, l ++ s.before.known⟩ else none) es

/-- The cell on which the UE camps by this event. -/
def IdleStep.camps (s : IdleStep) : Option Cell := if s.saying == .deed && s.act.verb == "camps on the cell" then s.before.cell (unpack s.act.about) else none
/-- The content of a deed or of its omission, if it is this verb. -/
def IdleStep.deed? (s : IdleStep) (verb : String) : Bool := s.saying == .deed && s.act.verb == verb
def IdleStep.judged? (s : IdleStep) (verb : String) : Bool := (s.saying == .deed || s.saying == .omission) && s.act.verb == verb

end FiveG.NrIdle
