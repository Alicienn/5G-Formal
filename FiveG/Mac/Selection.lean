import FiveG.Mac.Sets
import FiveG.NrIdle.Events

/-! Random Access resource selection: the beam, the preamble, its group and the PRACH occasion, for 4-step RA type (38.321 5.1.2) and for 2-step RA type, with the PUSCH occasion of the MSGA (5.1.2a). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Facts about beams -/

/-- A beam: `ssb` or `csiRs`, and its index. -/
def beamKey (kind : String) (i : Int) : String := kind ++ " " ++ toString i
/-- The entity measured this SS-RSRP (for an SSB) or CSI-RSRP (for a CSI-RS), the latest unfiltered L1-RSRP, in hundredths of dBm. -/
def measured (kind : String) (i v : Int) : Act := { verb := "measures", name := kind, about := beamKey kind i, numbers := [i, v] }
/-- RRC explicitly provided this ra-PreambleIndex for this beam: `whereFor` is `forBfr`, `forDedicated` or `forTwoStep`. -/
def dedicated (whereFor kind : String) (i p : Int) : Act := { verb := "is configured with", name := "ra-PreambleIndex for " ++ kind, value := whereFor, about := whereFor ++ " " ++ beamKey kind i, numbers := [i, p] }
def forBfr := "beam failure recovery request"
def forDedicated := "rach-ConfigDedicated"
def forTwoStep := "2-step RA type in rach-ConfigDedicated"
/-- The SSB quasi-colocated with a CSI-RS, in candidateBeamRSList. -/
def qcl (csi ssbIndex : Int) : Act := configured "quasi-colocated SSB" [ssbIndex] (beamKey csiRs csi)
/-- The preambles among which the entity draws for a beam: `pool` is the group (`groupA`, `groupB`), with `twoStepPool` before it for 2-step RA type, or `siPool`, `sib1Pool`. -/
def preamblesOf (pool : String) (i : Int) (l : List Int) : Act := configured "Random Access Preambles" l (pool ++ " " ++ beamKey ssb i)
def groupA := "A"
def groupB := "B"
def twoStepPool (g : String) : String := "2-step " ++ g
def siPool := "SI"
def sib1Pool := FiveG.NrIdle.inSib1
/-- Group B is configured: `configured groupBConfigured`, and for 2-step RA type `configured groupBConfigured2`. -/
def groupBConfigured := "Random Access Preambles group B"
def groupBConfigured2 := "Random Access Preambles group B for 2-step RA type"
/-- The transport block size of the MSGA payload configured in rach-ConfigDedicated is that of group B. -/
def msgASizeOfB := fact "MSGA payload of rach-ConfigDedicated matching group B"
/-- A PRACH occasion as the entity selects it: `selects prachOccasion "" (occasion b i ro rep)`, for the SSB (`b` 0) or the CSI-RS (`b` 1) of index `i`, of RO type `ro` (1 or 2), a set of `rep` occasions for Msg1 repetition (1 when none). -/
def occasion (b i ro rep : Int) : List Int := [b, i, ro, rep]
/-- The PUSCH occasion of the MSGA as the entity selects it: `selects pusch validOccasion` when the preamble and PRACH occasion map to a valid PUSCH occasion, `invalidOccasion` when not. -/
def validOccasion := "valid"
def invalidOccasion := "invalid"

namespace Memory

def measures (m : Memory) (kind : String) : List (Int × Int) :=
  m.facts.filterMap fun f => if f.verb == "measures" && f.name == kind then (match f.numbers with | [i, v] => some (i, v) | _ => none) else none
def dedicatedFor (m : Memory) (whereFor kind : String) : List (Int × Int) :=
  m.facts.filterMap fun f => if f.verb == "is configured with" && f.name == "ra-PreambleIndex for " ++ kind && f.value == whereFor then (match f.numbers with | [i, p] => some (i, p) | _ => none) else none
def above (m : Memory) (kind : String) (threshold : Option Int) : List Int :=
  match threshold with
  | some t => ((m.measures kind).filter (·.2 > t)).map (·.1)
  | none => []

end Memory

/-- The branch of the selection in which the entity is, in the order of the text.
From: 38.321 5.1.2, 38.321 5.1.2a -/
inductive Branch where
  | bfr
  | pdcch
  | ltm
  | cfSsb
  | cfCsi
  | si
  | sib1
  | contentionBased
deriving DecidableEq

/-- A resource selection. `two`: for 2-step RA type. `branch`. `allowed`: the beams it may select (kind and index), `none` when any SSB will do. `chosen`: the beam selected.
`preamble`: PREAMBLE_INDEX set, `marked`: set as contention-based; `dedicatedIndex`: the index that the branch gives for the beam chosen, if it gives one; `pool`: the preambles it may draw from, when known.
Group: `groupSaid` the group selected, `groupExpected` the group the text gives (`none`: unknown or not asked). Occasion: `occasionSaid`, `occasionExpected` (beam kind, index, RO type, number of occasions).
PUSCH for 2-step: `pusch` what the entity found of the PUSCH occasion, `delivered` whether it delivered the UL grant to the HARQ entity. `next`: whether it performed 5.1.3 (4-step) or 5.1.3a (2-step), `wrongNext` the other one.
From: 38.321 5.1.2, 38.321 5.1.2a -/
structure ResourceChoice where
  two : Bool := false
  branch : Branch := .contentionBased
  allowed : Option (List (String × Int)) := none
  chosen : Option (String × Int) := none
  preamble : Option Int := none
  marked : Bool := false
  dedicatedIndex : Option Int := none
  pool : Option (List Int) := none
  groupSaid : Option String := none
  groupExpected : Option String := none
  occasionSaid : Option (List Int) := none
  occasionExpected : Option (List Int) := none
  pusch : Option String := none
  delivered : Option Bool := none
  next : Option Bool := none
  wrongNext : Option Bool := none
deriving DecidableEq

/-- Above the threshold, or any SSB when none is. -/
def ssbChoice (m : Memory) (threshold : Option Int) : Option (List (String × Int)) :=
  match threshold with
  | none => none
  | some _ => match m.above ssb threshold with
    | [] => none
    | l => some (l.map (ssb, ·))

def groupBy (m : Memory) (size sizeA target delta offset : Option Int) (ccch : Bool) (ccchSize : Option Int) : Option String :=
  let byPower := match size, sizeA, m.knows "pathloss", m.number pcmax, target, delta, offset with
    | some s, some a, some pl, some p, some t, some d, some o => some (s > a && pl < p - t - d - o)
    | _, _, _, _, _, _, _ => none
  let byCcch := match ccchSize, sizeA with | some c, some a => some (ccch && c > a) | _, _ => if ccch then none else some false
  match byPower, byCcch with
  | some true, _ => some groupB
  | _, some true => some groupB
  | some false, some false => some groupA
  | _, _ => none

def choiceOf (m : Memory) (two : Bool) (r : List Step) : ResourceChoice :=
  let thrSsb := m.param (if two then "msgA-RSRP-ThresholdSSB" else "rsrp-ThresholdSSB"); let thrCsi := m.param "rsrp-ThresholdCSI-RS"
  let candSsb := ((m.config "candidateBeamRSList" ssb).map (·.numbers)).getD []; let candCsi := ((m.config "candidateBeamRSList" csiRs).map (·.numbers)).getD []
  let bfrBeams := ((m.above ssb thrSsb).filter candSsb.contains).map (ssb, ·) ++ ((m.above csiRs thrCsi).filter candCsi.contains).map (csiRs, ·)
  let cfLtm := m.is (contentionFree inLtmSwitch); let rec_ := m.isFor forLtmRecovery
  let dedSsb := (m.dedicatedFor (if two then forTwoStep else forDedicated) ssb).filter fun (i, _) => (m.above ssb thrSsb).contains i
  let dedCsi := (m.dedicatedFor forDedicated csiRs).filter fun (i, _) => (m.above csiRs thrCsi).contains i
  let ltmSsb := m.ordered "SSB index in the LTM Cell Switch Command"
  let ltmAbove := match ltmSsb with | some i => (m.above ssb thrSsb).contains i | none => false
  let branch : Branch :=
    if two then (if !rec_ && m.is cfreeTwoStep && dedSsb != [] then .cfSsb else .contentionBased)
    else if m.isFor forSpCellBfr && (m.runs beamFailureRecoveryTimer || !m.has beamFailureRecoveryTimer) && m.is bfrResources && bfrBeams != [] then .bfr
    else if (m.ordered "ra-PreambleIndex").any (· != 0) then .pdcch
    else if cfLtm && ltmAbove then .ltm
    else if !cfLtm && !rec_ && m.is cfreeSsbs && dedSsb != [] then .cfSsb
    else if !cfLtm && !rec_ && m.is cfreeCsiRss && dedCsi != [] then .cfCsi
    else if m.isFor forSiRequest && m.is siResources then .si
    else if m.isFor forSib1Request && m.is sib1Resources then .sib1
    else .contentionBased
  let deeds := (deedsAfter r).filter (·.2)
  let beam := (deeds.find? fun (a, _) => a.verb == "selects" && (a.name == ssb || a.name == csiRs)).bind fun (a, _) => a.num.map (a.name, ·)
  let allowed : Option (List (String × Int)) := match branch with
    | .bfr => some bfrBeams
    | .pdcch => (m.ordered "SSB index").map fun i => [(ssb, i)]
    | .ltm => ltmSsb.map fun i => [(ssb, i)]
    | .cfSsb => some (dedSsb.map fun (i, _) => (ssb, i))
    | .cfCsi => some (dedCsi.map fun (i, _) => (csiRs, i))
    | .sib1 => ssbChoice m (m.param "sib1-RSRP-ThresholdSSB")
    | _ => ssbChoice m thrSsb
  let qclOf := fun (i : Int) => (m.param "quasi-colocated SSB" (beamKey csiRs i))
  let dedicatedIndex : Option Int := match branch, beam with
    | .bfr, some (k, i) => match ((m.dedicatedFor forBfr k).lookup i) with
      | some p => some p
      | none => if k == csiRs then (qclOf i).bind fun s => (m.dedicatedFor forBfr ssb).lookup s else none
    | .pdcch, _ => m.ordered "ra-PreambleIndex"
    | .ltm, _ => m.ordered "Random Access Preamble index in the LTM Cell Switch Command"
    | .cfSsb, some (_, i) => (m.dedicatedFor (if two then forTwoStep else forDedicated) ssb).lookup i
    | .cfCsi, some (_, i) => (m.dedicatedFor forDedicated csiRs).lookup i
    | _, _ => none
  let groupSaid := (deeds.find? fun (a, _) => a.verb == "selects" && a.name == preambleGroup).map (·.1.value)
  let pool := match branch, beam with
    | .si, some (_, i) => (m.config "Random Access Preambles" (siPool ++ " " ++ beamKey ssb i)).map (·.numbers)
    | .sib1, some (_, i) => (m.config "Random Access Preambles" (sib1Pool ++ " " ++ beamKey ssb i)).map (·.numbers)
    | .contentionBased, some (_, i) => groupSaid.bind fun g => (m.config "Random Access Preambles" ((if two then twoStepPool g else g) ++ " " ++ beamKey ssb i)).map (·.numbers)
    | _, _ => none
  let ccch := m.isFor forCcch; let ccchSize := m.knows "CCCH SDU size plus MAC subheader"
  let second := m.word roType == some secondRo
  let target4 := if second && m.has "sbfd-RACH-SingleConfig-preambleReceivedTargetPower" then m.param "sbfd-RACH-SingleConfig-preambleReceivedTargetPower"
    else if second && m.has "sbfd-RACH-DualConfig" then m.param "preambleReceivedTargetPower" "sbfd-RACH-DualConfig"
    else if second && !m.has "sbfd-RACH-SingleConfig" then none
    else m.param "preambleReceivedTargetPower"
  let groupExpected : Option String := if branch != .contentionBased then none else if two then
      (match m.group with
       | some g => some g
       | none => if !m.is cfreeTwoStep then
           (if m.has groupBConfigured2 then groupBy m (m.knows "potential MSGA payload size") (m.param "ra-MsgA-SizeGroupA") (m.param "msgA-PreambleReceivedTargetPower") (m.param "msgA-DeltaPreamble") (m.param "messagePowerOffsetGroupB" "2-step RA type") ccch ccchSize else some groupA)
         else some (if m.has groupBConfigured2 && m.is msgASizeOfB then groupB else groupA))
    else if (m.took raType).any (·.value == twoStep) then
      (match m.group with | some g => some g | none => some (if m.has groupBConfigured && m.is msgASizeOfB then groupB else groupA))
    else if !m.holds msg3Buffer then
      (if m.has groupBConfigured then groupBy m (m.knows "potential Msg3 size") (m.param "ra-Msg3SizeGroupA") target4 (m.param "msg3-DeltaPreamble") (m.param "messagePowerOffsetGroupB") ccch ccchSize else some groupA)
    else m.firstGroup
  let occasionSaid := (deeds.find? fun (a, _) => a.verb == "selects" && a.name == prachOccasion).map (·.1.numbers.take 4)
  let ro : Int := if second then 2 else 1
  let rep : Int := if !two && ((m.selected resourceSet).bind fun s => (m.sets.find? (·.name == s.value))).any (·.msg1) then (((m.procedure.find? fun a => a.verb == "considers" && a.name == featureMsg1).bind (·.numbers.head?)).getD 1) else 1
  let occasionExpected : Option (List Int) := match beam with
    | some (k, i) => if k == ssb then some (occasion 0 i (if two then 1 else ro) rep)
      else if (m.dedicatedFor forDedicated csiRs).lookup i == none && (m.dedicatedFor forBfr csiRs).lookup i == none then (qclOf i).map fun s => occasion 0 s ro 1
      else some (occasion 1 i ro 1)
    | none => none
  { two, branch, allowed, chosen := beam, preamble := ((deeds.find? fun (a, _) => a.verb == "sets" && a.name == preambleIndex).bind (·.1.num)),
    marked := deeds.any fun (a, _) => a.verb == "sets" && a.name == preambleIndex && a.value == cbPreamble,
    dedicatedIndex, pool, groupSaid, groupExpected, occasionSaid, occasionExpected,
    pusch := (deeds.find? fun (a, _) => a.verb == "selects" && a.name == pusch).map (·.1.value), delivered := saidAfter r deliversGrant.verb deliversGrant.name,
    next := saidAfter r "performs" (if two then "5.1.3a" else "5.1.3"), wrongNext := saidAfter r "performs" (if two then "5.1.3" else "5.1.3a") }

/-- The preamble is right for the branch. -/
def ResourceChoice.preambleRight (x : ResourceChoice) : Bool :=
  let inPool := match x.preamble, x.pool with | some p, some l => l.contains p | _, _ => true
  match x.branch with
  | .contentionBased => x.marked && inPool
  | .si | .sib1 => inPool
  | _ => !x.marked && (match x.dedicatedIndex with | some d => x.preamble == some d | none => true)

def resourceChoices (s : Step) (r : List Step) : List ResourceChoice :=
  if s.isDeed "performs" "5.1.2" then [choiceOf s.before false (r.takeWhile fun x => !x.isDeed "instructs the physical layer")]
  else if s.isDeed "performs" "5.1.2a" then [choiceOf s.before true (r.takeWhile fun x => !x.isDeed "instructs the physical layer")]
  else []

/-- A contention-based selection for 4-step RA type, right in every respect. -/
def goodChoice : ResourceChoice :=
  { allowed := some [(ssb, 0)], chosen := some (ssb, 0), preamble := some 5, marked := true, pool := some [4, 5, 6], groupSaid := some groupA, groupExpected := some groupA,
    occasionSaid := some (occasion 0 0 1 1), occasionExpected := some (occasion 0 0 1 1), next := some true, wrongNext := some false }

/-- The beam: for SpCell beam failure recovery (beamFailureRecoveryTimer running or not configured, contention-free resources for it, a beam of candidateBeamRSList above its threshold), such a beam; the SSB of a PDCCH order with a dedicated preamble;
the SSB of the LTM Cell Switch Command with contention-free resources when above rsrp-ThresholdSSB; without those and not for LTM recovery, an SSB, then a CSI-RS, of rach-ConfigDedicated above its threshold; else an SSB above rsrp-ThresholdSSB (sib1-RSRP-ThresholdSSB for SIB1 request), or any SSB when none is.
For 2-step RA type, an SSB of the contention-free 2-step resources above msgA-RSRP-ThresholdSSB, not for LTM recovery, else an SSB above msgA-RSRP-ThresholdSSB, or any when none is. -/
abbrev beamSelection : Rule ResourceChoice where
  sources := [⟨"38.321", "5.1.2"⟩, ⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.chosen.isSome ∧ x.allowed.isSome
  demands x := ∀ b ∈ x.chosen, ∀ l ∈ x.allowed, b ∈ l
  respected := goodChoice
  broken := { goodChoice with chosen := some (ssb, 3) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def beamSelection.watch : Watch beamSelection where read := look resourceChoices

/-- PREAMBLE_INDEX: in the contention-free branches, the index that the branch gives for the beam (for a CSI-RS of beam failure recovery without its own, the one of the SSB quasi-colocated with it), not marked contention-based;
for SI and SIB1 request, one of the preambles of the selected SSB for it; in the contention-based branch, one of the preambles of the selected SSB and group, marked contention-based. -/
abbrev preambleSelection : Rule ResourceChoice where
  sources := [⟨"38.321", "5.1.2"⟩, ⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.preamble.isSome
  demands x := x.preambleRight = true
  respected := goodChoice
  broken := { goodChoice with marked := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preambleSelection.watch : Watch preambleSelection where read := look resourceChoices

/-- The group, for a contention-based preamble. 4-step: after a switch from 2-step, the group of the 2-step attempts, else B if configured and the MSGA payload of rach-ConfigDedicated has the size of group B, else A; with the Msg3 buffer empty, B when configured and either the potential Msg3 is bigger than ra-Msg3SizeGroupA with a pathloss below PCMAX minus the target power of the RO type,
msg3-DeltaPreamble and messagePowerOffsetGroupB, or the CCCH SDU with its subheader is bigger than ra-Msg3SizeGroupA, else A; with Msg3 retransmitted, the group of the attempt that gave the first Msg3. 2-step: the group already selected in the procedure; else, without contention-free 2-step resources, B by the same comparison with the MSGA quantities, else A; with them, B if the MSGA payload of rach-ConfigDedicated has the size of group B, else A. -/
abbrev groupSelection : Rule ResourceChoice where
  sources := [⟨"38.321", "5.1.2"⟩, ⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.groupSaid.isSome ∧ x.groupExpected.isSome
  demands x := x.groupSaid = x.groupExpected
  respected := goodChoice
  broken := { goodChoice with groupSaid := some groupB }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupSelection.watch : Watch groupSelection where read := look resourceChoices

/-- The PRACH occasion: for the SSB selected and of the RO type selected (2-step: for the SSB), a set of as many occasions as the Msg1 repetition number when the set selected has Msg1 repetition; for a CSI-RS, for itself when it has contention-free resources, else for the SSB quasi-colocated with it. -/
abbrev occasionSelection : Rule ResourceChoice where
  sources := [⟨"38.321", "5.1.2"⟩, ⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.occasionSaid.isSome ∧ x.occasionExpected.isSome
  demands x := x.occasionSaid = x.occasionExpected
  respected := goodChoice
  broken := { goodChoice with occasionSaid := some (occasion 0 0 2 1) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def occasionSelection.watch : Watch occasionSelection where read := look resourceChoices

/-- For the MSGA: with a contention-free preamble the UL grant of the PUSCH occasion of msgA-CFRA-PUSCH is delivered to the HARQ entity; with a contention-based one it is delivered when the preamble and PRACH occasion map to a valid PUSCH occasion, and not otherwise. -/
abbrev msgAGrant : Rule ResourceChoice where
  sources := [⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.two = true ∧ x.delivered.isSome ∧ (x.branch = .cfSsb ∨ x.pusch.isSome)
  demands x := if x.branch = .cfSsb then x.delivered = some true else x.delivered = some (x.pusch == some validOccasion)
  respected := { goodChoice with two := true, pusch := some validOccasion, delivered := some true }
  broken := { goodChoice with two := true, pusch := some invalidOccasion, delivered := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def msgAGrant.watch : Watch msgAGrant where read := look resourceChoices

/-- After the selection the entity performs the Random Access Preamble transmission (5.1.3) for 4-step RA type, the MSGA transmission (5.1.3a) for 2-step RA type, and not the other one. -/
abbrev transmissionFollows : Rule ResourceChoice where
  sources := [⟨"38.321", "5.1.2"⟩, ⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.next.isSome ∨ x.wrongNext.isSome
  demands x := x.next ≠ some false ∧ x.wrongNext ≠ some true
  respected := goodChoice
  broken := { goodChoice with next := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionFollows.watch : Watch transmissionFollows where read := look resourceChoices

end FiveG.Mac
