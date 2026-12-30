import FiveG.Mac.Events

/-! The set of Random Access resources of a procedure: Msg3 and Msg1 repetition, rach-ConfigAdapt, the choice of the set (38.321 5.1.1b), its availability (5.1.1c), feature prioritization (5.1.1d), and Msg1 repetition for SI request (5.1.1e). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A set of Random Access resources configured for the BWP selected, as its FeatureCombination describes it. `name`: how the course calls it.
`redCap`, `eRedCap`, `smallData`, `msg3`, `msg1`: the indications of the set set to true; `combination`: it is configured with FeatureCombination; `repetition`: its Msg1 repetition number, 0 when none;
`prachIndex`: its prach-ConfigurationIndex; `secondRo`: it belongs to the 2nd-RO type (sbfd); `nsags`: its NSAG-List; `additionalPci`: it corresponds to the additionalPCI associated with active TCI states; `earlyUl`: it is the one of EarlyUL-SyncConfig for the carrier and the cell of the PDCCH order.
From: 38.321 5.1.1b, 38.321 5.1.1c, 38.331 FeatureCombination -/
structure RaSet where
  name : String
  redCap : Bool := false
  eRedCap : Bool := false
  smallData : Bool := false
  msg3 : Bool := false
  msg1 : Bool := false
  combination : Bool := true
  repetition : Int := 0
  prachIndex : Int := 0
  secondRo : Bool := false
  nsags : List Int := []
  additionalPci : Bool := false
  earlyUl : Bool := false
deriving DecidableEq

def flag (b : Bool) : Int := if b then 1 else 0

/-- The fact that the BWP selected has this set. -/
def raSet (s : RaSet) : Act :=
  configured resourceSet ([s.redCap, s.eRedCap, s.smallData, s.msg3, s.msg1, s.combination, s.secondRo, s.additionalPci, s.earlyUl].map flag ++ s.repetition :: s.prachIndex :: s.nsags) s.name

def RaSet.read (a : Act) : Option RaSet := match a.numbers with
  | r :: e :: d :: m3 :: m1 :: c :: ro :: pci :: ul :: rep :: pi :: ns =>
    some { name := a.about, redCap := r == 1, eRedCap := e == 1, smallData := d == 1, msg3 := m3 == 1, msg1 := m1 == 1, combination := c == 1, secondRo := ro == 1, additionalPci := pci == 1, earlyUl := ul == 1, repetition := rep, prachIndex := pi, nsags := ns }
  | _ => none

def Memory.sets (m : Memory) : List RaSet := m.facts.filterMap fun f => if f.verb == "is configured with" && f.name == resourceSet then RaSet.read f else none

def featureRedCap := redCap
def featureERedCap := eRedCap
def featureSdt := "SDT"
def featureSlicing := "Slicing"
def featureMsg3 := "Msg3 repetition"
def featureMsg1 := "Msg1 repetition"

/-- The features that a set indicates. Without FeatureCombination it is associated with none. -/
def RaSet.features (s : RaSet) : List String :=
  if !s.combination then [] else
  (if s.redCap then [featureRedCap] else []) ++ (if s.eRedCap then [featureERedCap] else []) ++ (if s.smallData then [featureSdt] else []) ++ (if s.nsags != [] then [featureSlicing] else [])
    ++ (if s.msg3 then [featureMsg3] else []) ++ (if s.msg1 then [featureMsg1] else [])


/-- What the entity assumes of a repetition: `considers "Msg3 repetition" "applicable"`, `considers "Msg1 repetition" "applicable" "" [8, 4]` with the numbers applicable, or "not applicable". -/
def assumes (repetition : String) (applies : Bool) (numbers : List Int := []) : Act := considers repetition (if applies then "applicable" else "not applicable") "" numbers

/-- What the course says of the procedure that decides the set: the features applicable, the RSRP, the parameters.
From: 38.321 5.1.1b, 38.321 5.1.1c, 38.321 5.1.1d -/
structure SetContext where
  sets : List RaSet := []
  rsrp : Option Int := none
  msg3Threshold : Option Int := none
  /-- contention-free resources: in an LTM Cell Switch Command with its Msg1 repetition number (0 when none), in rach-ConfigDedicated with its number, by PDCCH order, in BeamFailureRecoveryConfig, any of them. -/
  cfLtm : Option Int := none
  cfDedicated : Option (Option Int) := none
  cfPdcch : Bool := false
  cfBfr : Bool := false
  cfAny : Bool := false
  siProvided : Bool := false
  siRepetition : Option Int := none
  secondRo : Bool := false
  single : Bool := false
  dual : Bool := false
  /-- rsrp-ThresholdMsg1-RepetitionNumX and sbfd-RSRP-ThresholdMsg1-RepetitionNumX, for X = 8, 4, 2. -/
  rsrpThresholds : List (Int × Int) := []
  sbfdThresholds : List (Int × Int) := []
  redCap : Bool := false
  eRedCap : Bool := false
  nsags : List Int := []
  moSdt : Bool := false
  msg3 : Option Bool := none
  msg1 : Option (Bool × List Int) := none
  priorities : List (String × Int) := []
  additionalPciOrder : Bool := false
  ltmOrder : Bool := false
  redCapBwp : Bool := false
deriving DecidableEq

def SetContext.ofType (x : SetContext) : List RaSet := x.sets.filter (·.secondRo == x.secondRo)
def SetContext.repNumbers (x : SetContext) : List Int := ((x.ofType.filter (·.msg1)).map (·.repetition)).eraseDups

/-- Msg3 repetition: applicable when the BWP has only sets with msg3-Repetitions, or both kinds and the RSRP is below rsrp-ThresholdMsg3; else not applicable. `none` when what decides is unknown. -/
def SetContext.expectedMsg3 (x : SetContext) : Option Bool :=
  let with_ := x.sets.any (·.msg3); let without := x.sets.any (!·.msg3)
  if with_ && !without then some true
  else if with_ && without then (match x.rsrp, x.msg3Threshold with | some r, some t => some (r < t) | _, _ => none)
  else some false

/-- The threshold that counts for a repetition number: for 2nd-RO with sbfd-RACH-SingleConfig, the sbfd one if configured, else the other; with sbfd-RACH-DualConfig, the sbfd one only; otherwise the other one only. -/
def SetContext.threshold (x : SetContext) (n : Int) : Option Int :=
  if x.secondRo && x.single then (x.sbfdThresholds.lookup n).or (x.rsrpThresholds.lookup n)
  else if x.secondRo && x.dual then x.sbfdThresholds.lookup n
  else x.rsrpThresholds.lookup n

/-- Msg1 repetition: whether applicable, and the numbers applicable. `none`: the text says nothing, or what decides is unknown. -/
def SetContext.msg1Rest (x : SetContext) : Option (Bool × List Int) :=
    match x.cfDedicated with
    | some (some n) => some (true, [n])
    | _ =>
      if x.cfAny then none else
      match x.rsrp with
      | none => none
      | some r =>
        let below := fun (n : Int) => (x.threshold n).any (r < ·)
        let thresholds := [8, 4, 2].filterMap x.threshold
        let notBelow := thresholds.all (r ≥ ·)
        let withRep := x.ofType.any (·.msg1); let withoutRep := x.ofType.any (!·.msg1)
        if withRep && withoutRep then
          let incl := [8, 4, 2].filter fun n => x.repNumbers.contains n && below n
          if incl != [] then some (true, incl) else if notBelow then some (false, []) else none
        else if withRep then
          if thresholds != [] then
            let incl := [8, 4, 2].filter below
            if incl != [] then some (true, incl) else (x.repNumbers.min?).map fun n => (true, [n])
          else match x.repNumbers with
            | [n] => some (true, [n])
            | _ => none
        else none

def SetContext.expectedMsg1 (x : SetContext) : Option (Bool × List Int) :=
  match x.cfLtm with
  | some n => if n != 0 then some (true, [n]) else x.msg1Rest
  | none => x.msg1Rest

/-- 5.1.1c: a set is not available when one of its indications is for a feature that the procedure does not have, or when it is for Msg1 repetition with a number not applicable. -/
def SetContext.available (x : SetContext) (s : RaSet) : Bool :=
  (!s.eRedCap || x.eRedCap) && (!s.redCap || x.redCap) && (!s.smallData || x.moSdt) && (s.nsags == [] || s.nsags.any x.nsags.contains)
    && (!s.msg3 || x.msg3 == some true) && (!s.msg1 || (x.msg1.any fun (a, ns) => a && ns.contains s.repetition))

/-- The features applicable to the procedure. -/
def SetContext.features (x : SetContext) : List String :=
  (if x.redCap then [featureRedCap] else []) ++ (if x.eRedCap then [featureERedCap] else []) ++ (if x.moSdt then [featureSdt] else []) ++ (if x.nsags != [] then [featureSlicing] else [])
    ++ (if x.msg3 == some true then [featureMsg3] else []) ++ (if x.msg1.any (·.1) then [featureMsg1] else [])

def highestRepetition (l : List RaSet) : List String :=
  match (l.map (·.repetition)).max? with
  | some n => (l.filter (·.repetition == n)).map (·.name)
  | none => []

/-- 5.1.1d, with the features not yet considered, the most prioritized first (a lower value of featurePriorities is a higher priority). The sets allowed; `none` when the text gives no answer. -/
def prioritize (input : List RaSet) : List String → Option (List String)
  | [] => none
  | f :: rest =>
    let identified := input.filter (·.features.contains f)
    match identified with
    | [s] => some [s.name]
    | [] => prioritize input rest
    | s :: _ => if identified.all (fun t => t.msg1 && t.features == s.features) then some (highestRepetition identified) else prioritize identified rest

def SetContext.byPriority (x : SetContext) : List String :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List Int).flatMap fun p => x.features.filter fun f => x.priorities.lookup f == some p

def SetContext.noFeature (x : SetContext) : List String := (x.sets.filter (·.features == [])).map (·.name)

/-- The sets that the entity may select. `none` when the text gives no answer, or what decides is unknown. -/
def SetContext.expectedSet (x : SetContext) : Option (List String) :=
  let avail := x.sets.filter x.available
  let only := fun (fs : List String) => (avail.filter (·.features == fs)).map (·.name)
  let one := fun (l : List String) (rest : List String) => match l with | [n] => [n] | _ => rest
  let withRep := fun (fs : List String) (n : Int) => (x.sets.filter fun s => s.features == fs && s.repetition == n).map (·.name)
  if !x.cfAny && !x.siProvided && x.features != [] then none
  else if x.additionalPciOrder then some ((x.sets.filter (·.additionalPci)).map (·.name))
  else if x.ltmOrder then some ((x.sets.filter (·.earlyUl)).map (·.name))
  else if x.cfPdcch || x.cfBfr then
    some (if x.redCap then one (only [featureRedCap]) x.noFeature else if x.eRedCap then one (only [featureERedCap]) (one (only [featureRedCap]) x.noFeature) else x.noFeature)
  else match x.cfLtm.bind (fun n => if n != 0 then some n else none), x.cfLtm.isSome with
  | some n, _ => some (withRep (if x.redCap then [featureRedCap, featureMsg1] else if x.eRedCap then [featureERedCap, featureMsg1] else [featureMsg1]) n)
  | none, true => some (if x.redCap then one (only [featureRedCap]) x.noFeature else if x.eRedCap then one (only [featureERedCap]) (one (only [featureRedCap]) x.noFeature) else x.noFeature)
  | none, false => match x.cfDedicated with
    | some (some n) => some (withRep (if x.redCap then [featureRedCap, featureMsg1] else if x.eRedCap then [featureERedCap, featureMsg1] else [featureMsg1]) n)
    | some none => some (if x.redCap then one (only [featureRedCap]) x.noFeature else if x.eRedCap then one (only [featureERedCap]) (one (only [featureRedCap]) x.noFeature) else x.noFeature)
    | none =>
      if x.siProvided then match x.siRepetition with
        | some n => if x.redCapBwp then (if x.redCap then some (withRep [featureRedCap, featureMsg1] n) else if x.eRedCap then some (one ((avail.filter fun s => s.features == [featureRedCap, featureMsg1] && s.repetition == n).map (·.name)) (withRep [featureERedCap, featureMsg1] n)) else none)
          else some (withRep [featureMsg1] n)
        | none => some x.noFeature
      else some x.noFeature

/-- The sets that the entity may select when it selects by the features of the procedure. -/
def SetContext.expectedFeatureSet (x : SetContext) : Option (List String) :=
  let avail := x.sets.filter x.available
  let featured := avail.filter (·.features != [])
  let all := featured.filter fun s => x.features.all s.features.contains
  if featured == [] then some x.noFeature
  else match all with
    | [s] => some [s.name]
    | _ :: _ :: _ => if x.msg1.any (·.1) then some (highestRepetition all) else prioritize avail x.byPriority
    | [] => prioritize avail x.byPriority

/-- What the entity decided of its set of Random Access resources, at the selection: `msg3Said`, `msg1Said`: what it assumed of Msg3 and Msg1 repetition; `chosen`: the set it selected; `adapt`: what it considered of the PRACH occasions of rach-ConfigAdapt, with `adaptOfRep` whether it was about the sets with Msg1 repetition only.
`adaptOff`: initiated for SI request, SIB1 request, reconfiguration with sync, beam failure recovery, LTM cell switch, by a PDCCH order for an LTM candidate cell, or by a PDCCH order with the PRACH association indicator at 1.
From: 38.321 5.1.1b -/
structure SetChoice where
  context : SetContext
  msg3Said : Option Bool := none
  msg1Said : Option (Bool × List Int) := none
  chosen : Option String := none
  adapt : Option Bool := none
  adaptOfRep : Bool := false
  adaptOff : Bool := false
deriving DecidableEq

def thresholdsOf (m : Memory) (prefix_ : String) : List (Int × Int) := [8, 4, 2].filterMap fun n => (m.param (prefix_ ++ toString n)).map (n, ·)

def contextOf (m : Memory) (r : List Step) : SetContext :=
  let said := fun (thing : String) => ((sameCause r).find? fun x => x.isDeed "considers" thing).map fun x => (x.act.value == "applicable", x.act.numbers)
  let cfLtm := if m.is (contentionFree inLtmSwitch) then some ((m.ordered "Msg1 repetition number in the LTM Cell Switch Command").getD 0) else none
  let cfDed := if m.is (contentionFree inDedicated) then some (m.param "Msg1 repetition number" "rach-ConfigDedicated") else none
  let msg3 := ((said featureMsg3).map (·.1)).or ((m.considered featureMsg3).map (· == "applicable"))
  let msg1 := (said featureMsg1).or ((m.procedure.find? fun a => a.verb == "considers" && a.name == featureMsg1).map fun a => (a.value == "applicable", a.numbers))
  let prio := [featureRedCap, featureSlicing, featureMsg3, featureSdt, featureMsg1, eRedCap].zip (((m.config "featurePriorities").map (·.numbers)).getD [])
  { sets := m.sets, rsrp := m.knows "RSRP of the downlink pathloss reference", msg3Threshold := m.param "rsrp-ThresholdMsg3", cfLtm, cfDedicated := cfDed, cfPdcch := m.is (contentionFree byPdcch), cfBfr := m.is (contentionFree inBfrConfig),
    cfAny := m.facts.any (·.name == "contention-free resources provided") || m.is cfreeTwoStep, siProvided := m.is siResources, siRepetition := if m.is siRepetitionResources then m.param "Msg1 repetition number for SI request" else none,
    secondRo := m.word roType == some secondRo, single := m.has "sbfd-RACH-SingleConfig", dual := m.has "sbfd-RACH-DualConfig",
    rsrpThresholds := thresholdsOf m "rsrp-ThresholdMsg1-RepetitionNum", sbfdThresholds := thresholdsOf m "sbfd-RSRP-ThresholdMsg1-RepetitionNum",
    redCap := m.is (applicable redCap), eRedCap := m.is (applicable eRedCap), nsags := (m.facts.filter (·.name == "NSAG-ID")).filterMap (·.num), moSdt := m.isFor forMoSdt,
    msg3, msg1, priorities := prio, additionalPciOrder := m.isFor byPdcchOrder && m.ordered "PRACH association indicator" == some 1 && m.has "SSB-MTC-AdditionalPCI",
    ltmOrder := m.isFor forLtmCandidate, redCapBwp := m.has "initialUplinkBWP-RedCap" }

def setChoices (s : Step) (r : List Step) : List SetChoice :=
  if !s.isDeed "performs" "5.1.1b" then [] else
  let m := s.before; let r := r.takeWhile fun x => !x.isDeed "performs" "5.1.2" && !x.isDeed "performs" "5.1.2a" && !x.isDeed "instructs the physical layer"
  let said := fun (thing : String) => ((sameCause r).find? fun x => x.isDeed "considers" thing).map fun x => (x.act.value == "applicable", x.act.numbers)
  let adapt := (sameCause r).find? fun x => x.isDeed "considers" "PRACH occasions of rach-ConfigAdapt"
  [{ context := contextOf m r, msg3Said := (said featureMsg3).map (·.1), msg1Said := said featureMsg1, chosen := ((deedsAfter r).find? fun (a, d) => d && a.verb == "selects" && a.name == resourceSet).map (·.1.value),
     adapt := adapt.map (·.act.value == "applicable"), adaptOfRep := adapt.any (·.act.about == "with Msg1 repetition"),
     adaptOff := [forSiRequest, forSib1Request, forReconfigurationWithSync, forBeamFailureRecovery, forSpCellBfr, forLtmCellSwitch, forLtmCandidate].any m.isFor || (m.isFor byPdcchOrder && m.ordered "PRACH association indicator" == some 1) }]

def plainSet : RaSet := { name := "common", combination := false }
def redCapSet : RaSet := { name := "redcap", redCap := true }
def repSet (n : Int) : RaSet := { name := "rep" ++ toString n, msg1 := true, repetition := n }

/-- A selection without contention-free resources nor feature: the set without feature, nothing repeated. -/
def goodSetChoice : SetChoice :=
  { context := { sets := [plainSet], msg3 := some false }, msg3Said := some false, chosen := some "common", adapt := some true }

/-- Msg3 repetition is assumed applicable when the BWP has only sets with msg3-Repetitions, or both kinds of sets and an RSRP below rsrp-ThresholdMsg3; it is assumed not applicable otherwise. -/
abbrev msg3RepetitionApplicable : Rule SetChoice where
  sources := [⟨"38.321", "5.1.1b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.msg3Said.isSome ∧ x.context.expectedMsg3.isSome
  demands x := x.msg3Said = x.context.expectedMsg3
  respected := goodSetChoice
  broken := { goodSetChoice with msg3Said := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def msg3RepetitionApplicable.watch : Watch msg3RepetitionApplicable where read := look setChoices

/-- Msg1 repetition: with the number of an LTM Cell Switch Command that gave contention-free resources, if not zero; else with the number in rach-ConfigDedicated when contention-free resources were provided.
Without contention-free resources and with sets of both kinds for the RO type: the numbers of sets present whose threshold the RSRP is below, or not applicable when it is below none. With only sets with Msg1 repetition: applicable, with the numbers whose threshold the RSRP is below, or else the lowest number of the BWP, or, without any threshold, the number of the BWP.
The threshold of a number is the sbfd one for 2nd-RO with sbfd-RACH-DualConfig, the sbfd one if configured and else the other for 2nd-RO with sbfd-RACH-SingleConfig, and the other otherwise. -/
abbrev msg1RepetitionApplicable : Rule SetChoice where
  sources := [⟨"38.321", "5.1.1b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.msg1Said.isSome ∧ x.context.expectedMsg1.isSome
  demands x := x.msg1Said = x.context.expectedMsg1
  respected := { goodSetChoice with context := { sets := [repSet 4, repSet 8, plainSet], rsrp := some (-12000), rsrpThresholds := [(8, -12500), (4, -11000), (2, -10000)] }, msg1Said := some (true, [4]) }
  broken := { goodSetChoice with context := { sets := [repSet 4, repSet 8, plainSet], rsrp := some (-12000), rsrpThresholds := [(8, -12500), (4, -11000), (2, -10000)] }, msg1Said := some (true, [4, 2]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def msg1RepetitionApplicable.watch : Watch msg1RepetitionApplicable where read := look setChoices

/-- The PRACH occasions of rach-ConfigAdapt are not applicable for a procedure initiated for SI or SIB1 request, reconfiguration with sync, beam failure recovery, LTM cell switch, by a PDCCH order for an LTM candidate cell or with the PRACH association indicator at 1;
else, when Msg1 repetition is applicable, those of the sets with Msg1 repetition are not; else they are applicable when available. -/
abbrev configAdaptOccasions : Rule SetChoice where
  sources := [⟨"38.321", "5.1.1b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.adapt.isSome
  demands x := if x.adaptOff then x.adapt = some false ∧ x.adaptOfRep = false
    else if x.context.msg1.any (·.1) then x.adapt = some false → x.adaptOfRep = true
    else x.adapt = some true
  respected := goodSetChoice
  broken := { goodSetChoice with adaptOff := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configAdaptOccasions.watch : Watch configAdaptOccasions where read := look setChoices

/-- The set selected, when no contention-free resources nor resources for SI request were provided and no feature is applicable, or when they were: the one of the additionalPCI of the active TCI states for a PDCCH order with the PRACH association indicator at 1 and SSB-MTC-AdditionalPCI;
the one of EarlyUL-SyncConfig for the carrier and cell of a PDCCH order for an LTM candidate cell; for contention-free resources by PDCCH order or in BeamFailureRecoveryConfig, the one with only the RedCap (or eRedCap, then RedCap) indication if (e)RedCap applies and there is exactly one, else one without feature;
for those of an LTM Cell Switch Command with a non-zero number, or of rach-ConfigDedicated with a number, the one with (e)RedCap if it applies and Msg1 repetition with that number, else as for PDCCH order; for SI request with repetition resources, the one with Msg1 repetition and its number, with RedCap on a RedCap BWP
(for eRedCap, the RedCap one if available, else the eRedCap one); else one without feature. -/
abbrev setSelection : Rule SetChoice where
  sources := [⟨"38.321", "5.1.1b"⟩, ⟨"38.321", "5.1.1c"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.chosen.isSome ∧ (x.context.expectedSet.isSome)
  demands x := ∀ c ∈ x.chosen, ∀ l ∈ x.context.expectedSet, c ∈ l
  respected := goodSetChoice
  broken := { goodSetChoice with context := { sets := [plainSet, redCapSet], cfPdcch := true, cfAny := true, redCap := true }, chosen := some "common" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setSelection.watch : Watch setSelection where read := look setChoices

/-- Without contention-free resources nor resources for SI request, when a feature applies ((e)RedCap, slicing, SDT, Msg3 or Msg1 repetition): a set without feature if no available set has one; the one available set that indicates all features of the procedure;
of several such sets, when Msg1 repetition applies, the one with the highest repetition number; otherwise the set that feature prioritization gives. Prioritization keeps, among the available sets, those with the feature of the procedure whose featurePriorities value is the lowest,
takes it if it is alone, takes the highest repetition number when all are for Msg1 repetition with the same combination, and else goes on with the next feature, from those sets, or from the same sets when none was kept. -/
abbrev featureSetSelection : Rule SetChoice where
  sources := [⟨"38.321", "5.1.1b"⟩, ⟨"38.321", "5.1.1c"⟩, ⟨"38.321", "5.1.1d"⟩, ⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.chosen.isSome ∧ x.context.cfAny = false ∧ x.context.siProvided = false ∧ x.context.features ≠ [] ∧ x.context.expectedFeatureSet.isSome
  demands x := ∀ c ∈ x.chosen, ∀ l ∈ x.context.expectedFeatureSet, c ∈ l
  respected := { goodSetChoice with context := { sets := [plainSet, redCapSet], redCap := true, msg3 := some false }, chosen := some "redcap" }
  broken := { goodSetChoice with context := { sets := [plainSet, redCapSet], redCap := true, msg3 := some false }, chosen := some "common" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featureSetSelection.watch : Watch featureSetSelection where read := look setChoices

/-! ## Availability (5.1.1c) -/

/-- A set that the entity considers available, and the procedure.
From: 38.321 5.1.1c -/
structure SetAvailability where
  context : SetContext
  set : RaSet
  available : Bool
deriving DecidableEq

def availabilities (s : Step) (r : List Step) : List SetAvailability :=
  if !s.isDeed "considers" resourceSet then [] else
  match (s.before.sets.find? (·.name == s.act.about)) with
  | some set => [⟨contextOf s.before r, set, s.act.value == "available"⟩]
  | none => []

/-- A set is not available for a procedure without eRedCap when its eRedCap is true, without RedCap when its redCap is true, not for RA-SDT by MO-SDT when its smallData is true, not for one of the NSAG-IDs of its NSAG-List when it has one,
without Msg3 repetition when its msg3-Repetitions is true, and, when its msg1-Repetitions is true, without Msg1 repetition or without one of its numbers. -/
abbrev setAvailability : Rule SetAvailability where
  sources := [⟨"38.321", "5.1.1c"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.available = true
  demands x := x.context.available x.set = true
  respected := ⟨{ redCap := true }, redCapSet, true⟩
  broken := ⟨{}, redCapSet, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setAvailability.watch : Watch setAvailability where read := look availabilities

/-! ## Msg1 repetition for SI request (5.1.1e) -/

/-- The criteria for Msg1 repetition for SI request as the entity judged them: met with a number, or not met.
From: 38.321 5.1.1e -/
structure SiRepetition where
  resources : List Int
  rsrp : Option Int
  thresholds : List (Int × Int)
  met : Option Int
deriving DecidableEq

def SiRepetition.expected (x : SiRepetition) : Option (Option Int) :=
  x.rsrp.map fun r => [8, 4, 2].find? fun n => x.resources.contains n && (x.thresholds.lookup n).any (r < ·)

def siRepetitions (s : Step) (_ : List Step) : List SiRepetition :=
  if !s.isDeed "considers" "criteria for Msg1 repetition for SI request" then [] else
  let m := s.before
  [⟨[8, 4, 2].filter fun n => m.has ("si-RequestResourcesRepetitionNum" ++ toString n), m.knows "RSRP of the downlink pathloss reference", thresholdsOf m "rsrp-ThresholdMsg1-RepetitionNum",
    if s.act.value == "met" then s.act.num else none⟩]

/-- The criteria are met with number 8, 4 or 2, the first in that order whose si-RequestResourcesRepetitionNum is configured and whose rsrp-ThresholdMsg1-RepetitionNum the RSRP is below; they are not met when there is none. -/
abbrev siMsg1Repetition : Rule SiRepetition where
  sources := [⟨"38.321", "5.1.1e"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.expected.isSome
  demands x := x.expected = some x.met
  respected := ⟨[4, 2], some (-12000), [(4, -11000), (2, -10000)], some 4⟩
  broken := ⟨[4, 2], some (-12000), [(4, -11000), (2, -10000)], some 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMsg1Repetition.watch : Watch siMsg1Repetition where read := look siRepetitions

end FiveG.Mac
