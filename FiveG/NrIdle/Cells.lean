import FiveG.NrIdle.Reading

/-! Acceptable, suitable, barred and reserved cells, the cell selection criterion S, and the services of a cell (38.304 4.3 to 4.5, 5.2.1, 5.2.3.2, 5.3.1). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-! ## Services -/

/-- A service that is provided to the UE. `level`: limited, normal or operator service. `known`: the facts of the UE.
From: 38.304 4.3, 38.304 4.4 -/
structure ServiceGiven where
  level : String
  service : String
  known : List Act
deriving DecidableEq
def ServiceGiven.is (x : ServiceGiven) (a : Act) : Bool := x.known.contains a

/-- Limited service is emergency calls, ETWS and CMAS, on an acceptable cell, in RRC_IDLE only; a suitable cell of a tracking area that is forbidden for regional provision of service provides only limited service. Normal service is on a suitable cell. Operator service is for operators only, on a reserved cell. -/
abbrev serviceFitsTheCell : Rule ServiceGiven where
  sources := [⟨"38.304", "4.3"⟩, ⟨"38.304", "4.4"⟩, ⟨"38.304", "4.5"⟩]
  strength := .must
  actors := ["any"]
  applies x := (x.is rrcIdle ∨ x.is inactive) ∧ x.level ∈ [limitedServiceLevel, normalServiceLevel, operatorServiceLevel]
  demands x := if x.level = limitedServiceLevel then x.service ∈ [emergencyCallService, etwsService, cmasService] ∧ ((x.is rrcIdle ∧ x.is onAcceptableCell) ∨ x.is inRegionallyForbiddenArea)
    else if x.level = normalServiceLevel then x.is onSuitableCell ∧ ¬ x.is inRegionallyForbiddenArea else x.is onReservedCell ∧ x.is operatorUser
  respected := { level := limitedServiceLevel, service := etwsService, known := [rrcIdle, onAcceptableCell] }
  broken := { level := normalServiceLevel, service := anyOtherService, known := [rrcIdle, onAcceptableCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceFitsTheCell.watch : Watch serviceFitsTheCell where
  read := observe fun s => if s.deed? "is provided with service" then [⟨s.act.name, s.act.value, s.before.known⟩] else []

/-! ## Suitable and acceptable cells -/

/-- The UE takes a cell as suitable, or as acceptable (`standing`), or as not so (`taken` is false). To camp normally on a cell is to take it as suitable, to camp on it as any cell is to take it as acceptable. `emergencyCall`: it has an ongoing emergency call.
From: 38.304 4.5 -/
structure StandingTaken where
  standing : String
  cell : CellInLists
  status : CellStatus
  snpnMode : Bool := false
  emergencyCall : Bool := false
  taken : Bool := true
deriving DecidableEq
/-- The minimum requirements for an acceptable cell. A cell exempted from barring for emergency calls fulfils them. -/
def StandingTaken.acceptable (x : StandingTaken) : Bool := x.cell.criterion && (!x.status.barred || x.status.exempt)
/-- During an emergency call, the acceptable cells of the PLMN or SNPN are treated as suitable. The PLMN or SNPN is the selected or the registered one. -/
def StandingTaken.suitableForEmergency (x : StandingTaken) : Bool := x.emergencyCall && x.acceptable && x.cell.networks.any fun n => x.cell.lists.selected == some n.network || x.cell.lists.registered == some n.network
/-- The rules on barring are those of an ordinary UE, in an NR cell, and the text says what they give. -/
def StandingTaken.judged (x : StandingTaken) : Bool := x.cell.rat == .nr && !x.status.is iabNode && !x.status.is ncrMt && !x.status.unsaid

def standingsTaken (es : List Event) : List (Nat × StandingTaken) := observe (fun s =>
  let of (standing : String) (c : Nat) (taken : Bool) : List StandingTaken := match s.before.cell c with
    | some c => (s.before.inLists c).toList.map fun x => ⟨standing, x, s.before.status c, s.before.is snpnMode, s.before.is ongoingEmergencyCall, taken⟩
    | none => []
  if s.judged? "takes the cell as" then of s.act.name (Gtpu.unpack s.act.about) (s.saying == .deed)
  else if s.deed? "camps on the cell" then of (if s.act.value == "normally" then suitable else acceptable) (Gtpu.unpack s.act.about) true else []) es

/-- The UE considers a cell as suitable if, and only if: it belongs to the selected, the registered or an equivalent PLMN, or in SNPN access mode SNPN, of which at least one tracking area is not in the "Forbidden Tracking Areas for Roaming"; for this PLMN, it broadcasts no CAG-ID and the UE has no CAG-only indication, or it broadcasts a CAG-ID of the Allowed CAG list, and its access technology is not restricted; it fulfils the cell selection criteria and is not barred. During an emergency call, an acceptable cell of the PLMN or SNPN is suitable. For normal service, the UE camps on a suitable cell. -/
abbrev suitableCells : Rule StandingTaken where
  sources := [⟨"38.304", "4.5"⟩, ⟨"38.304", "4.1"⟩, ⟨"38.304", "4.3"⟩, ⟨"38.304", "4.4"⟩, ⟨"38.304", "5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.judged ∧ x.standing = suitable
  demands x := x.taken = (x.cell.suitable x.snpnMode || x.suitableForEmergency)
  respected := { standing := suitable, cell := { networks := [{ network := [0, 0xf1, 0x10], tac := some [0, 0, 1], cags := [7] }], lists := { equivalents := [[0, 0xf1, 0x10]], allowedCags := [([0, 0xf1, 0x10], 7)], cagOnly := [[0, 0xf1, 0x10]] } }, status := { fields := [] } }
  broken := { standing := suitable, cell := { networks := [{ network := [0, 0xf1, 0x10], tac := some [0, 0, 1] }], lists := { registered := some [0, 0xf1, 0x10], forbiddenAreas := [[0, 0xf1, 0x10, 0, 0, 1]] } }, status := { fields := [] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suitableCells.watch : Watch suitableCells where read := standingsTaken

/-- An acceptable cell, on which the UE may camp for limited service, is not barred and fulfils the cell selection criteria. -/
abbrev acceptableCells : Rule StandingTaken where
  sources := [⟨"38.304", "4.5"⟩, ⟨"38.304", "4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.judged ∧ x.standing = acceptable ∧ x.taken = true
  demands x := x.cell.criterion = true ∧ (x.status.barred = false ∨ x.status.exempt = true)
  respected := { standing := acceptable, cell := { networks := [], lists := {} }, status := { fields := [("cellBarred", 0)] } }
  broken := { standing := acceptable, cell := { networks := [], lists := {} }, status := { fields := [("cellBarred", 1)] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptableCells.watch : Watch acceptableCells where read := standingsTaken

/-- A RedCap, eRedCap or 2Rx XR UE that supports the barring exemption for emergency calls treats as acceptable a cell that fulfils the cell selection criteria, broadcasts barringExemptEmergencyCall, and is barred for no other reason than the field for this kind of UE and its number of Rx branches. -/
abbrev exemptedForEmergencyCalls : Rule StandingTaken where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .must
  actors := ["UE", "RedCap UE", "eRedCap UE", "2Rx XR UE"]
  applies x := x.judged ∧ x.standing = acceptable ∧ x.cell.criterion = true ∧ x.status.exempt = true
  demands x := x.taken = true
  respected := { standing := acceptable, cell := { networks := [], lists := {} }, status := { fields := [("cellBarredRedCap1Rx", 1), ("intraFreqReselectionRedCap", 1), ("barringExemptEmergencyCall", 1)], known := [redCapUe, oneRxBranch, supportsBarringExemption] } }
  broken := { standing := acceptable, cell := { networks := [], lists := {} }, status := { fields := [("cellBarred2RxXR", 1), ("barringExemptEmergencyCall", 1)], known := [twoRxXrUe, supportsBarringExemption] }, taken := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exemptedForEmergencyCalls.watch : Watch exemptedForEmergencyCalls where read := standingsTaken

/-! ## Cell status -/

/-- The UE treats a cell as `barred` or as `candidate`, or does not.
From: 38.304 5.3.1 -/
structure StatusTaken where
  treatment : String
  done : Bool := true
  status : CellStatus
deriving DecidableEq

/-- The UE treats a cell as barred if the MIB or SIB1 indicates it for this UE, or if one of the other reasons holds; it treats any other cell as candidate during cell selection and reselection. -/
abbrev cellStatusFollowsFields : Rule StatusTaken where
  sources := [⟨"38.304", "5.3.1"⟩, ⟨"38.304", "4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.status.is iabNode ∧ ¬ x.status.is ncrMt ∧ ¬ x.status.unsaid ∧ ¬ x.status.exempt ∧ x.treatment ∈ [barred, candidate]
  demands x := x.done = true ↔ x.treatment = if x.status.barred then barred else candidate
  respected := { treatment := candidate, status := { fields := [("cellReservedForOtherUse", 1)], cags := true, known := [npnCapable] } }
  broken := { treatment := candidate, status := { fields := [("cellBarred", 0)], reservedNetworks := [[0, 0xf1, 0x10]], home := [[0, 0xf1, 0x10]], identities := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellStatusFollowsFields.watch : Watch cellStatusFollowsFields where
  read := observe fun s => if s.judged? "treats the cell as" then ((s.before.cell (Gtpu.unpack s.act.about)).map fun c => (⟨s.act.value, s.saying == .deed, s.before.status c⟩ : StatusTaken)).toList else []

/-- The UE takes a cell as reserved, or as not reserved. `operatorUse`: cellReservedForOperatorUse is "reserved" for the registered or the selected PLMN or SNPN: the field is one for each network of the cell, and 5.3.1 asks for that of these two. `otherUse`, `futureUse`: the field is "true".
From: 38.304 4.5, 38.304 5.3.1 -/
structure ReservedTaken where
  operatorUse : Bool := false
  otherUse : Bool := false
  futureUse : Bool := false
  taken : Bool := true
deriving DecidableEq

/-- A cell is reserved if, and only if, the system information indicates it; for operator use, for the registered or the selected PLMN or SNPN of the UE. -/
abbrev reservedAsIndicated : Rule ReservedTaken where
  sources := [⟨"38.304", "4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.taken = (x.operatorUse || x.otherUse || x.futureUse)
  respected := { operatorUse := true }
  broken := {}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservedAsIndicated.watch : Watch reservedAsIndicated where
  read := observe fun s => if s.judged? "takes the cell as" && s.act.name == reserved then ((s.before.cell (Gtpu.unpack s.act.about)).map fun c =>
    (⟨(s.before.inLists c).any fun x => x.networks.any fun n => n.reserved && (x.lists.selected == some n.network || x.lists.registered == some n.network), c.parameters.lookup "cellReservedForOtherUse" == some 1, c.parameters.lookup "cellReservedForFutureUse" == some 1, s.saying == .deed⟩ : ReservedTaken)).toList else []

/-! ## What a barred cell excludes -/

/-- What the UE does with a barred cell. `reason`, `sib1Missing`, `seconds`, `others`: as in `BarredHandling`. `mibAllows`: intraFreqReselection in MIB is "allowed". `ownField`: the field in SIB1 that replaces it for a RedCap, an eRedCap or a 2Rx XR UE, if it is available. `licensed`: the cell operates in licensed spectrum. `ofOwnNetworks`: it belongs to a PLMN equivalent to the registered or the selected PLMN, or to an SNPN that is, or is equivalent to, the registered or the selected SNPN.
From: 38.304 5.3.1 -/
structure BarredCellHandled where
  reason : String
  sib1Missing : Bool := false
  seconds : Nat
  others : Nat
  redCap : Bool := false
  eRedCap : Bool := false
  twoRxXr : Bool := false
  mibAllows : Bool
  ownField : Option Bool := none
  licensed : Bool := true
  ofOwnNetworks : Bool := false
deriving DecidableEq
/-- One of the three reasons of OD-SIB1, or no SIB1. -/
def BarredCellHandled.withoutSib1 (x : BarredCellHandled) : Bool := [noSib1Request, prachAttemptsReached, sib1WindowExpired, sib1NotAcquired].contains x.reason
/-- The case for a RedCap, eRedCap or 2Rx XR UE that is unable to acquire SIB1, which is the reason. -/
def BarredCellHandled.specialWithoutSib1 (x : BarredCellHandled) : Bool := (x.redCap || x.eRedCap || x.twoRxXr) && x.reason == sib1NotAcquired
/-- The case of these UEs when the MIB indicates "barred" and SIB1 is missing, and of a RedCap or eRedCap UE whose field is not available. -/
def BarredCellHandled.fieldMissing (x : BarredCellHandled) : Bool := ((x.redCap || x.eRedCap || x.twoRxXr) && x.reason == barredInMib && x.sib1Missing) || ((x.redCap || x.eRedCap) && x.ownField.isNone)
/-- intraFreqReselection, or the field that is considered instead. -/
def BarredCellHandled.allowsSameFrequency (x : BarredCellHandled) : Bool := x.ownField.getD x.mibAllows
/-- The cell may be excluded, for up to 300 seconds; otherwise it has to be, for 300 seconds. The cases are tried in the order of the text. -/
def BarredCellHandled.mayExclude (x : BarredCellHandled) : Bool := x.reason == mibNotAcquired || x.specialWithoutSib1 || (!x.fieldMissing && x.withoutSib1)
/-- The other cells on the frequency have to be excluded too; otherwise the UE may select one of them. -/
def BarredCellHandled.excludesFrequency (x : BarredCellHandled) : Bool :=
  x.reason != mibNotAcquired && !x.specialWithoutSib1 && !x.fieldMissing && !x.allowsSameFrequency && (x.licensed || (!x.withoutSib1 && x.ofOwnNetworks))

def barredCellsHandled (es : List Event) : List (Nat × BarredCellHandled) := observe (fun s => if !s.deed? "handles the barred cell" || s.before.is iabNode || s.before.is ncrMt then [] else
  let b : BarredHandling := Gtpu.unpack s.act.about
  let p := s.before
  match p.cell b.cell with
  | none => []
  | some c =>
    let field := if p.is redCapUe then "intraFreqReselectionRedCap" else if p.is eRedCapUe then "intraFreqReselection-eRedCap" else if p.is twoRxXrUe then "intraFreqReselection2RxXR" else ""
    let own (n : Octets) := p.lists.equivalents.contains n || (isSnpn n && (p.lists.registered == some n || p.lists.selected == some n))
    [⟨b.reason, b.sib1Missing, b.seconds, b.others, p.is redCapUe, p.is eRedCapUe, p.is twoRxXrUe, c.parameters.lookup "intraFreqReselection" == some 1,
      if b.sib1Missing || b.reason == sib1NotAcquired then none else (c.parameters.lookup field).map (· == 1), !c.shared, c.networks.any fun n => own n.network⟩]) es

/-- The UE excludes a barred cell as a candidate for cell selection and reselection for 300 seconds. If the cell is barred because MIB or SIB1 could not be acquired, or for one of the reasons of OD-SIB1, the exclusion lasts up to 300 seconds; but 300 seconds for a RedCap or eRedCap UE whose field for intra-frequency reselection is not available, unless it was unable to acquire MIB or SIB1. -/
abbrev barredCellExcluded : Rule BarredCellHandled where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := if x.mayExclude then x.seconds ≤ 300 else x.seconds = 300
  respected := { reason := otherBarring, seconds := 300, others := 0, mibAllows := true }
  broken := { reason := barredInMib, seconds := 120, others := 0, mibAllows := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredCellExcluded.watch : Watch barredCellExcluded where read := barredCellsHandled

/-- The UE may exclude a cell that is barred because MIB or SIB1 could not be acquired, or for one of the reasons of OD-SIB1. -/
abbrev mayExcludeBarredCell : Rule BarredCellHandled where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.mayExclude = true
  demands x := 0 < x.seconds ∧ x.seconds ≤ 300
  respected := { reason := mibNotAcquired, seconds := 60, others := 0, mibAllows := false }
  broken := { reason := mibNotAcquired, seconds := 0, others := 0, mibAllows := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayExcludeBarredCell.watch : Watch mayExcludeBarredCell where read := barredCellsHandled

/-- If the field for intra-frequency reselection that counts for the UE is "not allowed", the UE excludes for 300 seconds the other cells on the frequency of the barred cell and does not reselect to them: always in licensed spectrum; otherwise if the cell belongs to its networks or equivalent ones, unless the reason is that SIB1 could not be acquired or one of those of OD-SIB1. -/
abbrev barredFrequencyExcluded : Rule BarredCellHandled where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.excludesFrequency = true
  demands x := x.others = 300
  respected := { reason := barredInMib, seconds := 300, others := 300, mibAllows := false }
  broken := { reason := barredInMib, seconds := 300, others := 0, mibAllows := false, licensed := false, ofOwnNetworks := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredFrequencyExcluded.watch : Watch barredFrequencyExcluded where read := barredCellsHandled

/-- In all other cases, the UE may select another cell on the same frequency, if the criteria are fulfilled. -/
abbrev maySelectSameFrequency : Rule BarredCellHandled where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.excludesFrequency = false
  demands x := x.others = 0
  respected := { reason := mibNotAcquired, seconds := 60, others := 0, mibAllows := false }
  broken := { reason := mibNotAcquired, seconds := 60, others := 60, mibAllows := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySelectSameFrequency.watch : Watch maySelectSameFrequency where read := barredCellsHandled

/-! ## The criterion S and the quantity of a cell -/

/-- The UE takes the criterion S as fulfilled by a cell, or as not fulfilled. `source`: the cell whose parameters it used, which give `levels`. `serving`: its serving cell, if it has one. `final`: the final check on the target cell.
From: 38.304 5.2.3.2, 38.304 5.2.1 -/
structure CriterionTaken where
  cell : Nat
  source : Nat
  serving : Option Nat := none
  final : Bool := false
  levels : SelectionLevels
  taken : Bool := true
deriving DecidableEq
def criteriaTaken (es : List Event) : List (Nat × CriterionTaken) := observe (fun s => if !s.judged? "takes criterion S as fulfilled" then [] else
  match (Gtpu.unpack s.act.about : List Nat) with
  | [c, src] => match s.before.cell c, s.before.cell src, s.before.level c with
    | some cell, some source, some l => ((s.before.levelsWith source cell l.rsrp l.rsrq).map fun x => (⟨c, src, s.before.serving, s.act.value == "final check", x, s.saying == .deed⟩ : CriterionTaken)).toList
    | _, _, _ => []
  | _ => []) es

/-- The cell selection criterion S is fulfilled when Srxlev > 0 and Squal > 0, with Srxlev = Qrxlevmeas – (Qrxlevmin + Qrxlevminoffset) – Pcompensation – Qoffsettemp and Squal = Qqualmeas – (Qqualmin + Qqualminoffset) – Qoffsettemp. The offsets Qrxlevminoffset and Qqualminoffset are only applied in the periodic search for a higher priority PLMN while camped normally in a VPLMN. -/
abbrev criterionS : Rule CriterionTaken where
  sources := [⟨"38.304", "5.2.3.2"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.taken = (decide (x.levels.srxlev > 0) && decide (x.levels.squal > 0))
  respected := { cell := 1, source := 1, levels := { rsrp := -10000, rsrq := -1000, qRxLevMin := -10200, pMax := some 2400, qRxLevMinOffset := 500 } }
  broken := { cell := 1, source := 1, levels := { rsrp := -10000, rsrq := -1000, qRxLevMin := -10200, pMax := some 2500 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criterionS.watch : Watch criterionS where read := criteriaTaken

/-- When it evaluates Srxlev and Squal of a non-serving cell for reselection, the UE uses the parameters provided by the serving cell; for the final check on the cell selection criterion, those provided by the target cell. -/
abbrev parametersFromRightCell : Rule CriterionTaken where
  sources := [⟨"38.304", "5.2.1"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.serving.isSome ∧ x.serving ≠ some x.cell
  demands x := if x.final then x.source = x.cell else some x.source = x.serving
  respected := { cell := 2, source := 1, serving := some 1, levels := { rsrp := -10000, rsrq := -1000, qRxLevMin := -12000 } }
  broken := { cell := 2, source := 1, serving := some 1, final := true, levels := { rsrp := -10000, rsrq := -1000, qRxLevMin := -12000 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersFromRightCell.watch : Watch parametersFromRightCell where read := criteriaTaken

def highestLevel (l : List Beam) : Int := l.foldl (fun m b => max m b.level) (-infinite)
/-- The powers in decreasing order. -/
def insertPower (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: r => if n ≥ m then n :: m :: r else m :: insertPower n r
/-- The powers that are averaged: those of the highest beams above the threshold, up to this number. -/
def averagedPowers (beams : List Beam) (upTo : Nat) (threshold : Int) : List Nat := (((beams.filter fun b => b.level > threshold).map (·.power)).foldr insertPower []).take upTo

/-- The average, to less than one unit. -/
def isLinearAverage (average : Nat) (powers : List Nat) : Bool := decide (average * powers.length < powers.sum + powers.length) && decide (powers.sum < average * powers.length + powers.length)

/-- For cell reselection in multi-beam operations, the measurement quantity of a cell is the highest beam measurement quantity value, if nrofSS-BlocksToAverage or absThreshSS-BlocksConsolidation is not configured or the highest value is not above this threshold; otherwise the linear average of the power values of the highest beams above the threshold, up to nrofSS-BlocksToAverage of them. The average may be rounded to a whole unit. For cell selection, the quantity is up to the UE. -/
abbrev cellQuantityFromBeams : Rule CellQuantity where
  sources := [⟨"38.304", "5.2.1"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.forReselection = true ∧ x.beams ≠ []
  demands x := if x.average.isNone ∨ x.threshold.isNone ∨ ∃ t ∈ x.threshold, highestLevel x.beams ≤ t then x.result.level = highestLevel x.beams
    else ∀ n ∈ x.average, ∀ t ∈ x.threshold, isLinearAverage x.result.power (averagedPowers x.beams n t)
  respected := { beams := [⟨-9000, 100⟩, ⟨-9300, 50⟩, ⟨-11000, 1⟩], average := some 4, threshold := some (-10000), result := ⟨0, 75⟩ }
  broken := { beams := [⟨-9000, 100⟩, ⟨-9300, 50⟩, ⟨-11000, 1⟩], average := none, threshold := some (-10000), result := ⟨-9300, 75⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellQuantityFromBeams.watch : Watch cellQuantityFromBeams where read := observe fun s => if s.deed? "derives the cell quantity" then [Gtpu.unpack s.act.about] else []

/-! ## At work -/

/-- A UE that camps normally, meets a cell that is barred and one that it is unable to read, and then a RedCap UE that is exempted from barring. -/
def cellsScenario : List Event :=
  let a := [0, 0xf1, 0x10]
  story 1 "ue" [(.fact, isUe), (.fact, rrcIdle), (.fact, onAcceptableCell),
    (.fact, cellIs { id := 1, frequency := 10, networks := [{ network := a, tac := some [0, 0, 1] }], parameters := [("q-RxLevMin", -14000), ("cellBarred", 0), ("intraFreqReselection", 0)] }),
    (.fact, cellIs { id := 2, frequency := 10, networks := [{ network := a, tac := some [0, 0, 1], reserved := true }], parameters := [("q-RxLevMin", -14000), ("cellBarred", 1), ("intraFreqReselection", 0)] }),
    (.cause, nasGives { selected := some a }), (.cause, measures { cell := 1, rsrp := -9000, rsrq := -1000 }), (.cause, measures { cell := 2, rsrp := -9500, rsrq := -1000 }),
    (.deed, treatsAs candidate 1), (.deed, fulfilsS 1 1), (.deed, takesAs suitable 1), (.deed, takesAs acceptable 1), (.deed, campsOn 1 true), (.deed, isServed limitedServiceLevel emergencyCallService),
    (.deed, treatsAs barred 2), (.deed, takesAs reserved 2), (.omission, takesAs suitable 2), (.deed, handlesBarred { cell := 2, reason := barredInMib, seconds := 300, others := 300 }), (.deed, handlesBarred { cell := 2, reason := mibNotAcquired, seconds := 100, others := 0 }),
    (.deed, derivesQuantity { beams := [⟨-9000, 100⟩, ⟨-9300, 50⟩], average := some 2, threshold := some (-10000), result := ⟨0, 75⟩ })] ++
  story 41 "redcap" [(.fact, isUe), (.fact, redCapUe), (.fact, oneRxBranch), (.fact, supportsBarringExemption),
    (.fact, cellIs { id := 1, frequency := 10, networks := [{ network := a, tac := some [0, 0, 1] }], parameters := [("q-RxLevMin", -14000), ("cellBarredRedCap1Rx", 1), ("intraFreqReselectionRedCap", 1), ("barringExemptEmergencyCall", 1)], frequencies := [⟨10, [("q-RxLevMin", -14000)]⟩] }),
    (.fact, cellIs { id := 2, frequency := 10, parameters := [("q-RxLevMin", -8000)] }), (.cause, measures { cell := 1, rsrp := -9000, rsrq := -1000 }), (.cause, measures { cell := 2, rsrp := -9000, rsrq := -1000 }),
    (.deed, takesAs acceptable 1), (.deed, campsOn 1 false), (.deed, fulfilsS 2 1), (.omission, fulfilsS 2 2 true)]

def cellsSubject : Subject where
  title := "38.304: suitable, acceptable and barred cells"
  members := [⟨serviceFitsTheCell.watch⟩, ⟨suitableCells.watch⟩, ⟨acceptableCells.watch⟩, ⟨exemptedForEmergencyCalls.watch⟩, ⟨cellStatusFollowsFields.watch⟩, ⟨reservedAsIndicated.watch⟩, ⟨barredCellExcluded.watch⟩,
    ⟨mayExcludeBarredCell.watch⟩, ⟨barredFrequencyExcluded.watch⟩, ⟨maySelectSameFrequency.watch⟩, ⟨criterionS.watch⟩, ⟨parametersFromRightCell.watch⟩, ⟨cellQuantityFromBeams.watch⟩]
  scenario := cellsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
