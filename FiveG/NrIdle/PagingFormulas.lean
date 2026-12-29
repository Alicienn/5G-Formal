import FiveG.NrIdle.Measurements

/-! The formulas of paging (38.304 clause 7): the DRX cycle, the paging frame and occasion, the early occasions, the subgroups, the Paging Time Window and the Hashed ID. Each is one definition, used by every rule that needs it. -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (valueOf)

/-- What decides when a UE is paged, with what is known of it. `inactive`: it is in RRC_INACTIVE; otherwise in RRC_IDLE. `adapts`: it supports paging adaptation. `idlePo`: it supports inactiveStatePO-Determination.
From: 38.304 7.1 -/
structure PagingView where
  setup : PagingSetup
  inactive : Bool := false
  adapts : Bool := false
  idlePo : Bool := false
deriving DecidableEq

/-! ## The DRX cycle T (7.1) -/

/-- An eDRX cycle that is no longer than this number of radio frames needs no PTW. -/
def longestWithoutWindow : Nat := 1024
/-- The shortest of this value and of those that are given. -/
def shortest (value : Nat) (others : List (Option Nat)) : Nat := others.foldl (fun m o => min m (o.getD m)) value
/-- T of a UE in RRC_IDLE, or `none` when it is outside its PTW. -/
def PagingSetup.idleCycle (s : PagingSetup) : Option Nat := match s.edrxCn with
  | none => some (shortest s.defaultCycle [s.drxRrc, s.drxUpper])
  | some cn => if cn ≤ longestWithoutWindow then some cn else if s.inCnWindow then some (shortest s.defaultCycle [s.drxUpper]) else none
/-- T of a UE in RRC_INACTIVE, or `none` when it is outside all its PTWs, or when the text gives no value: with TeDRX,RAN but no TeDRX,CN, or with a TeDRX,RAN longer than 1024 radio frames and a TeDRX,CN that is not. -/
def PagingSetup.inactiveCycle (s : PagingSetup) : Option Nat := match s.edrxCn, s.edrxRan with
  | none, none => some (shortest s.defaultCycle [s.drxRrc, s.drxUpper])
  | none, some _ => none
  | some cn, none =>
    if cn ≤ longestWithoutWindow then s.drxRrc.map fun rrc => min rrc cn
    else s.drxRrc.map fun rrc => if s.inCnWindow then shortest s.defaultCycle [some rrc, s.drxUpper] else rrc
  | some cn, some ran =>
    if cn ≤ longestWithoutWindow then (if ran ≤ longestWithoutWindow then some (min ran cn) else none)
    else if ran ≤ longestWithoutWindow then some (if s.inCnWindow then shortest s.defaultCycle [some ran, s.drxUpper] else ran)
    else match s.inCnWindow, s.inRanWindow with
      | true, true => s.drxRrc.map fun rrc => shortest s.defaultCycle [some rrc, s.drxUpper]
      | true, false => some (shortest s.defaultCycle [s.drxUpper])
      | false, true => s.drxRrc
      | false, false => none
/-- T. For an L2 U2N Remote UE for which a relay UE monitors, it is the shortest of the value of PC5-RRC signalling and of the default one. -/
def PagingView.cycle (x : PagingView) : Option Nat :=
  if x.setup.remote then some (shortest x.setup.defaultCycle [x.setup.drxRemote]) else if x.inactive then x.setup.inactiveCycle else x.setup.idleCycle

/-! ## The paging frame and the paging occasion (7.1) -/

/-- The parameters of the cell that count: those for paging adaptation for a UE that supports it, if they are in SIB1. -/
def PagingView.frames (x : PagingView) : PagingFrames := if x.adapts then x.setup.adapted.getD x.setup.frames else x.setup.frames
/-- The UE operates in eDRX, for CN paging or for RAN paging. -/
def PagingView.inEdrx (x : PagingView) : Bool := !x.setup.remote && (x.setup.edrxCn.isSome || (x.inactive && x.setup.edrxRan.isSome))
/-- 5G-S-TMSI mod `m`; the leftmost bit of the 5G-S-TMSI is the most significant. -/
def identityModulo (tmsi : Octets) (m : Nat) : Nat := valueOf tmsi % m
/-- UE_ID: 0 without a 5G-S-TMSI. -/
def PagingView.identity (x : PagingView) : Nat := match x.setup.tmsi with
  | some t => identityModulo t (if x.inEdrx then 4096 else 1024)
  | none => 0
/-- N, the number of paging frames in T. -/
def PagingView.framesIn (x : PagingView) (cycle : Nat) : Nat := cycle / x.frames.share
/-- (SFN + PF_offset) mod T = (T div N)*(UE_ID mod N). -/
def PagingView.isPagingFrame (x : PagingView) (cycle sfn : Nat) : Bool :=
  let n := x.framesIn cycle
  (sfn + x.frames.offset) % cycle == (cycle / n) * (x.identity % n)
/-- i_s = floor (UE_ID/N) mod Ns, with the T of this UE. -/
def PagingView.ownIndex (x : PagingView) : Option Nat := x.cycle.map fun t => x.identity / x.framesIn t % x.frames.ns
/-- The same UE as it would be in RRC_IDLE. -/
def PagingView.asIdle (x : PagingView) : PagingView := { x with inactive := false, setup := { x.setup with drxRrc := none, edrxRan := none, inRanWindow := false } }
/-- The UE whose T and UE_ID give i_s: itself, or as it would be in RRC_IDLE. In RRC_INACTIVE this is so if TeDRX,CN is no longer than 1024 radio frames, during the CN PTW if it is longer, and, without eDRX by CN, if the UE supports inactiveStatePO-Determination and ranPagingInIdlePO is "true". `none`: outside the CN PTW when this last condition holds, the text asks for both. -/
def PagingView.forIndex (x : PagingView) : Option PagingView :=
  if x.setup.remote || !x.inactive then some x else
    let sameByCell := x.idlePo && x.setup.idlePoForRan
    match x.setup.edrxCn with
    | none => some (if sameByCell then x.asIdle else x)
    | some cn => if cn ≤ longestWithoutWindow || x.setup.inCnWindow then some x.asIdle else if sameByCell then none else some x
/-- i_s. -/
def PagingView.index (x : PagingView) : Option Nat := x.forIndex.bind PagingView.ownIndex
/-- The values are such that the formulas mean something: T is at least T/N, Ns is not 0, a 5G-S-TMSI has 48 bits. -/
def PagingView.sound (x : PagingView) : Bool := decide (0 < x.frames.share) && decide (0 < x.frames.ns) && x.setup.tmsi.all (·.length == 6) && x.cycle.all fun t => decide (x.frames.share ≤ t)

/-- The place of the occasion with this number, when those that overlap with UL symbols, given in increasing order, are not numbered. -/
def placeOfNumber (overlapping : List Nat) (number : Nat) : Nat := overlapping.foldl (fun p u => if u ≤ p then p + 1 else p) number
/-- The S*X consecutive monitoring occasions that begin with the one numbered `start`. The [x*S+K]th corresponds to the Kth transmitted SSB. -/
def consecutiveOccasions (overlapping : List Nat) (start : Nat) (s : PagingSetup) : List MonitoringOccasion :=
  (List.range (s.ssbs * s.perSsb.getD 1)).map fun i => ⟨placeOfNumber overlapping (start + i), i % s.ssbs + 1⟩
/-- The number of the first monitoring occasion of the (i_s + 1)th PO: the (i_s + 1)th value of firstPDCCH-MonitoringOccasionOfPO if it is present, else i_s * S*X. -/
def PagingView.firstOccasion (x : PagingView) (index : Nat) : Option Nat := match x.frames.first with
  | some l => l[index]?
  | none => some (index * (x.setup.ssbs * x.setup.perSsb.getD 1))

/-! ## The early occasions (7.2.1, 7.5.0) -/

/-- iPO = ((UE_ID mod N)*Ns + i_s) mod the number of POs of one PEI-O or LO (38.213 10.4A, 10.4C), with the T of this UE. -/
def PagingView.ownPoIndex (x : PagingView) (posPerOccasion : Nat) : Option Nat := match x.cycle, x.ownIndex with
  | some t, some i => some ((x.identity % x.framesIn t * x.frames.ns + i) % posPerOccasion)
  | _, _ => none
/-- iPO: the same as in RRC_IDLE where i_s is. -/
def PagingView.poIndex (x : PagingView) (posPerOccasion : Nat) : Option Nat := x.forIndex.bind (·.ownPoIndex posPerOccasion)
/-- An SFN, so many frames before this one. -/
def framesBefore (sfn frames : Nat) : Nat := (sfn + 1024 * frames - frames) % 1024
/-- The first PF of the PFs associated with the occasion: (SFN for PF) - floor (iPO/Ns)*T/N. -/
def PagingView.firstFrame (x : PagingView) (sfn poIndex cycle : Nat) : Nat := framesBefore sfn (poIndex / x.frames.ns * (cycle / x.framesIn cycle))

/-! ## Subgroups (7.3.2, 7.6.2) -/

/-- The T of RRC_IDLE that counts for the subgroup, inside and outside the PTW: the one inside. -/
def PagingView.subgroupCycle (x : PagingView) : Option Nat := { x.asIdle with setup := { x.asIdle.setup with inCnWindow := true } }.cycle
/-- The range of the UE_ID that gives the subgroup: 8192 for PEI, 32768 if eDRX is applied; 1048576 for LP-WUS. -/
def subgroupModulus (channel : String) (inEdrx : Bool) : Nat := if channel = wakeUpChannel then 1048576 else if inEdrx then 32768 else 8192
/-- (floor (UE_ID/(N*Ns*Np)) mod `byIdentity`) + (`total` - `byIdentity`). Np is 1 for PEI, and for LP-WUS unless the UE supports PEI and subgroupsNumForUEID is broadcast. -/
def PagingView.identitySubgroup (x : PagingView) (channel : String) (total byIdentity np : Nat) : Option Nat := match x.setup.tmsi, x.subgroupCycle with
  | some t, some cycle => some (identityModulo t (subgroupModulus channel x.inEdrx) / (x.framesIn cycle * x.frames.ns * np) % byIdentity + (total - byIdentity))
  | _, _ => none

/-! ## Extended DRX (7.4) -/

/-- The generator polynomial x32 + x26 + x23 + x22 + x16 + x12 + x11 + x10 + x8 + x7 + x5 + x4 + x2 + x + 1. -/
def generator : Nat := 0x104C11DB7
/-- The remainder of x32 times this polynomial of 32 bits, divided modulo 2 by the generator polynomial. -/
def remainderModulo2 (bits : Nat) : Nat := (List.range 32).foldl (fun r i => if r.testBit (63 - i) then r ^^^ (generator <<< (31 - i)) else r) (bits <<< 32)
/-- Hashed_ID: the ones complement of the sum modulo 2 of Y1, for 32 bits equal to 1, and Y2, for the bits b31 to b0 of the 5G-S-TMSI. -/
def hashedId (tmsi : Octets) : Nat := 0xFFFFFFFF ^^^ (remainderModulo2 0xFFFFFFFF ^^^ remainderModulo2 (identityModulo tmsi (2 ^ 32)))
/-- UE_ID_H: the 13 most significant bits of the Hashed ID. -/
def highBits (hashed : Nat) : Nat := hashed / 2 ^ 19
def identityH (tmsi : Octets) : Nat := highBits (hashedId tmsi)
/- The example of annex A. -/
example : remainderModulo2 0xFFFFFFFF = 0xC704DD7B ∧ remainderModulo2 0x12341234 = 0x1D66F1A6 ∧ hashedId [0, 0, 0x12, 0x34, 0x12, 0x34] = 0x259DD322 := by decide +kernel
/-- PTW_start: SFN = 128 * (floor (UE_ID_H / TeDRX,CN) mod 8), for the window of CN and, as the text says, of RAN. -/
def windowStart (tmsi : Octets) (cnCycle : Nat) : Nat := 128 * (identityH tmsi / cnCycle % 8)
/-- PTW_end: SFN = (PTW_start + L*100 - 1) mod 1024. -/
def windowEnd (start length : Nat) : Nat := (start + length - 1) % 1024
/-- The UE has paging occasions to monitor now: for CN paging, always unless TeDRX,CN is longer than 1024 radio frames, and then within the CN PTW; in RRC_INACTIVE, for RAN paging, the same with TeDRX,RAN and the RAN PTW. -/
def PagingView.due (x : PagingView) : Bool :=
  let duringWindow (cycle : Option Nat) (inside : Bool) := cycle.all fun c => decide (c ≤ longestWithoutWindow) || inside
  duringWindow x.setup.edrxCn x.setup.inCnWindow || (x.inactive && duringWindow x.setup.edrxRan x.setup.inRanWindow)

/-! ## LP-WUS (7.5) -/

/-- The exit condition: Qrxlevmeas_lr below its exit threshold, or Qqualmeas_lr below its own, if this one is configured. The entry condition is `LowPowerLevels.aboveAll`. -/
def LowPowerLevels.belowExit (x : LowPowerLevels) : Bool := decide (x.lrLevel < x.exitP) || x.exitQ.any fun q => decide (x.lrQuality < q)

/-! ## How a paging situation is read -/

/-- What is known of the UE for its paging. `none` when it is neither in RRC_IDLE nor in RRC_INACTIVE, unless it monitors for an L2 U2N Remote UE. -/
def Phone.pagingView (p : Phone) (s : PagingSetup) : Option PagingView :=
  if s.remote || p.is rrcIdle || p.is inactive then some { setup := s, inactive := p.is inactive && !s.remote, adapts := p.is supportsPagingAdaptation, idlePo := p.is supportsIdlePo } else none

end FiveG.NrIdle
