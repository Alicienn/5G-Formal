import FiveG.NrIdle.Events

/-! The formulas and the lists of cases of 38.304: the levels Srxlev and Squal, the ranking of cells, the scaling, when a cell is barred, acceptable or suitable. Each is one definition, used by every rule that needs it. -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas (Act snpnMode iabNode)

/-! ## The cell selection criterion S (5.2.3.2) -/

/-- All that enters Srxlev and Squal for one cell. Levels in hundredths of a dB or dBm. `qQualMin`: `none` when it is absent, which 38.331 reads as minus infinity. `supportsSul`: the UE supports the SUL frequency for this cell. The parameters with `Sul` are those for SUL.
`periodicSearch`: while camped normally in a VPLMN, the cell is evaluated as a result of a periodic search for a higher priority PLMN.
From: 38.304 5.2.3.2 -/
structure SelectionLevels where
  rsrp : Int
  rsrq : Int
  qRxLevMin : Int
  qRxLevMinSul : Option Int := none
  qRxLevMinOffsetCell : Int := 0
  qRxLevMinOffsetCellSul : Int := 0
  qQualMin : Option Int := none
  qQualMinOffsetCell : Int := 0
  supportsSul : Bool := false
  periodicSearch : Bool := false
  qRxLevMinOffset : Int := 0
  qQualMinOffset : Int := 0
  qOffsetTemp : Int := 0
  fr2 : Bool := false
  iabMt : Bool := false
  powerClass : Int := 2300
  pMax : Option Int := none
  pMaxSul : Option Int := none
  supportsAdditionalPmax : Bool := false
  additionalPmax : Option Int := none
  additionalPmaxSul : Option Int := none
deriving DecidableEq

/-- Stands for infinity among levels. -/
def infinite : Int := 1000000
/-- Qrxlevmin, with the cell specific offset. Without q-RxLevMinSUL, the values for the normal uplink count. -/
def SelectionLevels.minimumLevel (x : SelectionLevels) : Int := match x.supportsSul, x.qRxLevMinSul with
  | true, some m => m + x.qRxLevMinOffsetCellSul
  | _, _ => x.qRxLevMin + x.qRxLevMinOffsetCell
/-- Qqualmin, with the cell specific offset. -/
def SelectionLevels.minimumQuality (x : SelectionLevels) : Int := match x.qQualMin with
  | some m => m + x.qQualMinOffsetCell
  | none => -infinite
/-- PEMAX1, from p-Max. Without p-Max, the power class limits alone. -/
def SelectionLevels.pEmax1 (x : SelectionLevels) : Int := (if x.supportsSul then x.pMaxSul else x.pMax).getD x.powerClass
/-- PEMAX2, from NR-NS-PmaxList, if it is there and the UE supports it. -/
def SelectionLevels.pEmax2 (x : SelectionLevels) : Option Int := if x.supportsAdditionalPmax then (if x.supportsSul then x.additionalPmaxSul else x.additionalPmax) else none
def SelectionLevels.pCompensation (x : SelectionLevels) : Int :=
  if x.fr2 || x.iabMt then 0 else match x.pEmax2 with
    | some p2 => max (x.pEmax1 - x.powerClass) 0 - (min p2 x.powerClass - min x.pEmax1 x.powerClass)
    | none => max (x.pEmax1 - x.powerClass) 0
/-- Srxlev = Qrxlevmeas – (Qrxlevmin + Qrxlevminoffset) – Pcompensation – Qoffsettemp. Qrxlevminoffset counts only in the periodic search. -/
def SelectionLevels.srxlev (x : SelectionLevels) : Int := x.rsrp - (x.minimumLevel + if x.periodicSearch then x.qRxLevMinOffset else 0) - x.pCompensation - x.qOffsetTemp
/-- Squal = Qqualmeas – (Qqualmin + Qqualminoffset) – Qoffsettemp. -/
def SelectionLevels.squal (x : SelectionLevels) : Int := x.rsrq - (x.minimumQuality + if x.periodicSearch then x.qQualMinOffset else 0) - x.qOffsetTemp
/-- Srxlev > 0 AND Squal > 0. -/
def SelectionLevels.criterionS (x : SelectionLevels) : Bool := decide (x.srxlev > 0) && decide (x.squal > 0)

/-- An absolute priority in tenths: cellReselectionPriority plus the fractional cellReselectionSubPriority. The same for those of an NSAG. -/
def priorityWithSub (priority subPriority : Int) : Int := 10 * priority + subPriority
def Parameters.priority (p : Parameters) : Option Int := (p.lookup "cellReselectionPriority").map fun v => priorityWithSub v (p.get "cellReselectionSubPriority")

/-! ## Mobility states and scaling (5.2.4.3) -/

/-- The scaling factor of this mobility state, if it is broadcast. -/
def scalingFactor (state : String) (high medium : Option Int) : Option Int := if state = highMobility then high else if state = mediumMobility then medium else none
/-- Qhyst with the scaling factor of the state added to it. -/
def scaledHysteresis (state : String) (base : Int) (high medium : Option Int) : Int := base + (scalingFactor state high medium).getD 0
/-- Treselection multiplied by the scaling factor of the state, in hundredths, and rounded up to the next second. -/
def scaledTimer (state : String) (base : Nat) (high medium : Option Int) : Nat := match scalingFactor state high medium with
  | some f => (base * f.toNat + 99) / 100
  | none => base

/-! ## Ranking (5.2.4.6) -/

/-- What enters the R value of a cell. `hysteresis`: Qhyst, after scaling. `offsetCell`: Qoffsets,n, if it is valid. `offsetFrequency`: Qoffsetfrequency. `inter`: the cell is on another frequency than the serving one.
From: 38.304 5.2.4.6
Also: Rs, Rn -/
structure RankInputs where
  serving : Bool
  measured : Int
  hysteresis : Int := 0
  inter : Bool := false
  offsetCell : Option Int := none
  offsetFrequency : Int := 0
  offsetTemp : Int := 0
deriving DecidableEq
def RankInputs.offset (x : RankInputs) : Int := if x.inter then x.offsetCell.getD 0 + x.offsetFrequency else x.offsetCell.getD 0
/-- Rs = Qmeas,s + Qhyst – Qoffsettemp, Rn = Qmeas,n – Qoffset – Qoffsettemp. -/
def RankInputs.value (x : RankInputs) : Int := if x.serving then x.measured + x.hysteresis - x.offsetTemp else x.measured - x.offset - x.offsetTemp

/-- A cell in the ranking. `beams`: how many of its beams are above absThreshSS-BlocksConsolidation.
From: 38.304 5.2.4.6 -/
structure RankedCell where
  cell : Nat
  r : Int
  beams : Nat := 1
deriving DecidableEq
def highestR (l : List RankedCell) : Int := l.foldl (fun m c => max m c.r) (-infinite)
/-- The cell `a` comes before `b`: without rangeToBestCell, it has the higher R value. With it, only cells whose R value is within this range of the highest one count, more beams come first, and then the higher R value. `top`: the highest R value of all. -/
def comesBefore (range : Option Int) (top : Int) (a b : RankedCell) : Bool := match range with
  | none => decide (a.r > b.r)
  | some d => decide (top - a.r ≤ d) && (decide (top - b.r > d) || decide (a.beams > b.beams) || (a.beams == b.beams && decide (a.r > b.r)))
/-- No cell of the list comes before this one, which is in it. With rangeToBestCell, it is within the range. -/
def isBest (range : Option Int) (l : List RankedCell) (cell : Nat) : Bool :=
  let top := highestR l
  l.any fun c => c.cell == cell && range.all (fun d => decide (top - c.r ≤ d)) && !l.any fun b => comesBefore range top b c

/-! ## Cell status (5.3.1) -/

/-- A cell whose status the UE considers. `fields`: those of its MIB and SIB1. `cags`, `nids`: it broadcasts CAG-IDs, NIDs. `known`: the facts of the UE.
`reservedNetworks`: the PLMNs and SNPNs, among those that the UE has selected or is registered in, for which the cell is reserved for operator use. `home`: the HPLMN and EHPLMNs. `identities`: the Access Identities of the UE. `otherReason`: 38.331 says for another reason to treat it as barred.
From: 38.304 5.3.1 -/
structure CellStatus where
  fields : Parameters
  cags : Bool := false
  nids : Bool := false
  known : List Act := []
  reservedNetworks : List Octets := []
  home : List Octets := []
  identities : List Nat := [0]
  otherReason : Bool := false
deriving DecidableEq
def CellStatus.is (x : CellStatus) (a : Act) : Bool := x.known.contains a
def CellStatus.set (x : CellStatus) (field : String) : Bool := x.fields.lookup field == some 1
def CellStatus.absent (x : CellStatus) (field : String) : Bool := (x.fields.lookup field).isNone

/-- Access Identity 11 or 15, where it is valid: in the HPLMN or an EHPLMN, or in an SNPN. -/
def CellStatus.privileged (x : CellStatus) (network : Octets) : Bool := x.identities.any [11, 15].contains && (isSnpn network || x.home.contains network)
/-- The UE behaves as if the cell was barred for operator use by this network: with Access Identity 0, 1, 2 or 12 to 14, or 3 for a PLMN. -/
def CellStatus.operatorBars (x : CellStatus) (network : Octets) : Bool := !x.privileged network && x.identities.any fun i => [0, 1, 2, 12, 13, 14].contains i || (i == 3 && !isSnpn network)
/-- With Access Identity 11 or 15 alone, outside the HPLMN, the EHPLMNs and an SNPN, nothing is said. -/
def CellStatus.unsaid (x : CellStatus) : Bool := x.reservedNetworks.any fun n => !x.privileged n && !x.operatorBars n

/-- All the reasons to treat a cell as barred, each with its name, and whether it holds for this cell and this UE. cellBarred is ignored for NTN and for ATG access; for a UE that indicates nes-CellDTX-DRX, it counts only when cellBarredNES is absent. -/
def CellStatus.reasons (x : CellStatus) : List (String × Bool) :=
  [("cellBarred", x.set "cellBarred" && !x.is ntnAccess && !x.is atgAccess && !(x.is supportsNesCellDtx && !x.absent "cellBarredNES")),
   ("cellBarredATG", x.is atgAccess && (x.set "cellBarredATG" || x.absent "cellBarredATG")),
   ("cellBarred2RxXR", x.is twoRxXrUe && !x.absent "cellBarred2RxXR"),
   ("cellBarred-eRedCap1Rx", x.is eRedCapUe && x.is oneRxBranch && x.set "cellBarred-eRedCap1Rx"),
   ("cellBarred-eRedCap2Rx", x.is eRedCapUe && x.is twoRxBranches && x.set "cellBarred-eRedCap2Rx"),
   ("cellBarredFixedVSAT", x.is ntnAccess && x.is fixedVsatUe && (x.set "cellBarredFixedVSAT" || x.absent "cellBarredFixedVSAT")),
   ("cellBarredMobileVSAT", x.is ntnAccess && x.is mobileVsatUe && (x.set "cellBarredMobileVSAT" || x.absent "cellBarredMobileVSAT")),
   ("cellBarredNTN", x.is ntnAccess && (x.set "cellBarredNTN" || x.absent "cellBarredNTN")),
   ("cellBarredRedCap1Rx", x.is redCapUe && x.is oneRxBranch && x.set "cellBarredRedCap1Rx"),
   ("cellBarredRedCap2Rx", x.is redCapUe && x.is twoRxBranches && x.set "cellBarredRedCap2Rx"),
   ("halfDuplexRedCapAllowed", x.is halfDuplexOnly && x.absent "halfDuplexRedCapAllowed"),
   ("intraFreqReselectionRedCap", x.is redCapUe && x.absent "intraFreqReselectionRedCap"),
   ("intraFreqReselection-eRedCap", x.is eRedCapUe && x.absent "intraFreqReselection-eRedCap"),
   ("cellReservedForOtherUse", x.set "cellReservedForOtherUse" && (!x.is npnCapable || (!x.cags && !x.nids) || (!x.cags && !x.is snpnMode))),
   ("cellReservedForFutureUse", x.set "cellReservedForFutureUse"),
   ("cellReservedForOperatorUse", x.reservedNetworks.any x.operatorBars),
   ("another reason of 38.331", x.otherReason)]
/-- The cell is barred for this UE, or to be treated as if it was. -/
def CellStatus.barred (x : CellStatus) : Bool := x.reasons.any (·.2)
/-- The fields for which an emergency call is exempted from barring, with the UE that each concerns. -/
def CellStatus.exemptFields (x : CellStatus) : List String :=
  (if x.is redCapUe then (if x.is oneRxBranch then ["cellBarredRedCap1Rx"] else []) ++ (if x.is twoRxBranches then ["cellBarredRedCap2Rx"] else []) else [])
  ++ (if x.is eRedCapUe then (if x.is oneRxBranch then ["cellBarred-eRedCap1Rx"] else []) ++ (if x.is twoRxBranches then ["cellBarred-eRedCap2Rx"] else []) else [])
  ++ (if x.is twoRxXrUe then ["cellBarred2RxXR"] else [])
/-- The UE supports the exemption, barringExemptEmergencyCall is there, one of these fields bars the cell, and nothing else does. -/
def CellStatus.exempt (x : CellStatus) : Bool := x.is supportsBarringExemption && x.set "barringExemptEmergencyCall" &&
  x.exemptFields.any fun f => x.reasons.any (fun r => r.1 == f && r.2) && x.reasons.all fun r => r.1 == f || !r.2

/-! ## Suitable cells (4.5) -/

/-- What decides whether a cell is suitable. `barred`: it is barred for the UE. `criterion`: it fulfils the cell selection criterion S.
From: 38.304 4.5 -/
structure CellInLists where
  networks : List CellNetwork
  rat : Rat := .nr
  lists : NasLists
  barred : Bool := false
  criterion : Bool := true
deriving DecidableEq
/-- The network is the selected one, the registered one, or of the list of equivalent ones. -/
def NasLists.has (l : NasLists) (network : Octets) : Bool := l.selected == some network || l.registered == some network || l.equivalents.contains network
/-- For a PLMN: broadcast with no CAG-ID, and the UE has no CAG-only indication for it; or with a CAG-ID that is in the Allowed CAG list for it. -/
def NasLists.allowsCags (l : NasLists) (n : CellNetwork) : Bool := (n.cags.isEmpty && !l.cagOnly.contains n.network) || n.cags.any fun c => l.allowedCags.contains (n.network, c)
/-- The tracking area is not one of the "Forbidden Tracking Areas for Roaming". -/
def NasLists.allowsArea (l : NasLists) (n : CellNetwork) : Bool := match n.tac with
  | some t => !l.forbiddenAreas.contains (n.network ++ t)
  | none => false
/-- The PLMNs, or in SNPN access mode the SNPNs, that make the cell suitable, as far as the lists of NAS decide. -/
def CellInLists.fitting (x : CellInLists) (snpn : Bool) : List CellNetwork := x.networks.filter fun n => isSnpn n.network == snpn && x.lists.has n.network && x.lists.allowsArea n &&
  (snpn || (x.lists.allowsCags n && !x.lists.restricted.contains (n.network, x.rat)))
def CellInLists.suitable (x : CellInLists) (snpn : Bool) : Bool := x.criterion && !x.barred && !(x.fitting snpn).isEmpty

/-! ## What lasts -/

/-- A level of a cell, RSRP and RSRQ, with its Srxlev and its Squal. `beams`: above absThreshSS-BlocksConsolidation.
From: 38.304 5.2.4.5 -/
structure Level where
  rsrp : Int
  rsrq : Int
  srxlev : Int
  squal : Int
  beams : Nat := 1
deriving DecidableEq
/-- The levels of a cell, each with the time in microseconds from which it counts, the last one first.
From: none, it is what the course of events says -/
abbrev History := List (Nat × Level)
def History.at (h : History) (time : Nat) : Option Level := (h.find? fun x => x.1 ≤ time).map (·.2)
/-- During the last `length` microseconds before `now`, at the beginning and at each change of one of these levels, this holds. -/
def lastsDuring (now length : Nat) (levels : List History) (holds : Nat → Bool) : Bool :=
  decide (length ≤ now) && holds (now - length) && (levels.all fun h => (h.takeWhile fun x => now - length < x.1).all fun x => holds x.1)

end FiveG.NrIdle
