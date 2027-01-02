import FiveG.NrRrc.MeasEvents

/-! From what the physical layer measures to the result that the UE uses (38.331 5.5.3.1 to 5.5.3.4): the beams of a cell, the layer 3 filter, the relay UEs.

Values are in hundredths of a dBm or of a dB, as in `MeasEvents.lean`. The quantity configuration of a cell group is a fact, `measQuantities "MCG" […]`, with its filter coefficients as numbers named after what they filter: "cell ssb RSRP of quantityConfigNR 1" for the first entry of quantityConfigNR-List, "E-UTRA RSRP", "UTRA-FDD RSCP" or "CLI SRS-RSRP" for the others. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc)
open FiveG.Gtpu (pack unpack)

/-! ## The layer 3 filter -/

def measQuantityKind := "quantityConfig"
def measQuantities (group : String) (coefficients : List (String × Nat)) : Act := measHolds measQuantityKind group [] coefficients
/-- Cause: the physical layer gives a new result for this measurement object. Its value is the fact `measTerm "Mn"`, and the filtered result before it `measTerm "Fn-1"`, absent when this is the first one. -/
def measNewResult (object : String) : Act := toldByLower "measurement result for a measurement object" object
/-- Fact: the results come every X ms, the rate that the filter coefficient assumes. -/
def measAtRate := fact "with a result of the physical layer every X ms, one intra-frequency measurement period of 38.133"
/-- Deed: the UE updates the filtered result of this quantity to this value, Fn. -/
def measFilters (quantity : String) (value : Int) : Act := { verb := "updates the filtered result", about := pack (quantity, value) }
def measFilteredTo {l : List Act} (x : RrcDeed l) : String × Int := unpack x.deed.about
/-- The filter coefficient k. An absent field has its default value, 4. -/
def measCoefficient {l : List Act} (x : RrcDeed l) : Nat :=
  let o := measHeld x measObjectKind x.cause.value
  ((measHeld x measQuantityKind (measGroup x.cause.value)).number (if o.says "measObject" "measObjectNR" then (measFilteredTo x).1 ++ " of quantityConfigNR " ++ toString ((o.number "quantityConfigIndex").getD 0) else (measFilteredTo x).1)).getD 4
/-- `new` is (1 – a) · old + a · latest, with a = 1 / 2^(k/4), to one hundredth. With d and e the distances of `new` and `latest` from `old`, this says that d is a · e, that is d⁴ · 2^k = e⁴, and that both lie on the same side. -/
def measFilterStep (k : Nat) (old latest new : Int) : Bool :=
  let d := (new - old).natAbs; let e := (latest - old).natAbs
  (d - 1) ^ 4 * 2 ^ k ≤ e ^ 4 && e ^ 4 ≤ (d + 1) ^ 4 * 2 ^ k && (d ≤ 1 || (new > old) == (latest > old))
/-- The UE filters each result of the physical layer by Fn = (1 – a) · Fn-1 + a · Mn, where Mn is this result, Fn-1 the filtered result before it, and a = 1 / 2^(k/4). With the first result, F0 is this result, and so is F1.
    For an NR measurement object, k is the filter coefficient of the quantity in the entry of quantityConfigNR-List that quantityConfigIndex of the object names; for the others, the one that quantityConfig gives for the quantity, for UTRA-FDD in quantityConfigUTRA-FDD. The rule holds the value to one hundredth of the unit, when the results come at the rate that k assumes. -/
abbrev measFilterFormula : Rule (RrcDeed [FiveG.NrIdle.kind (measFilters "" 0)]) where
  sources := [⟨"38.331", "5.5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measNewResult x.cause.value) ∧ x.done = true ∧ x.is measAtRate ∧ (measTermOf x "Mn").isSome = true
  demands x := (let latest := (measTermOf x "Mn").getD 0; measFilterStep (measCoefficient x) ((measTermOf x "Fn-1").getD latest) latest (measFilteredTo x).2) = true
  respected := siOn (measNewResult "MCG 2") (measFilters "cell ssb RSRP" (-9500)) [measAtRate, measTerm "Mn" (-9000), measTerm "Fn-1" (-10000), measObject "MCG 2" [("measObject", "measObjectNR")] [("quantityConfigIndex", 1)], measQuantities "MCG" [("cell ssb RSRP of quantityConfigNR 1", 4)]]
  broken := siOn (measNewResult "MCG 2") (measFilters "E-UTRA RSRP" (-9500)) [measAtRate, measTerm "Mn" (-9000), measTerm "Fn-1" (-10000), measObject "MCG 2" [("measObject", "measObjectEUTRA")], measQuantities "MCG" [("E-UTRA RSRP", 8)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measFilterFormula.watch : Watch measFilterFormula where read := rrcDeeds [FiveG.NrIdle.kind (measFilters "" 0)]

def measAdapts := carriesOut "adaptation of the layer 3 filter to the rate of its results"
/-- When the results of the physical layer come at another rate than one every X ms, which the filter coefficient assumes, the UE adapts the filter so that it keeps its behaviour in time. X is one intra-frequency measurement period of 38.133 without DRX, and depends on the frequency range. -/
abbrev measFilterRate : Rule (RrcDeed [measAdapts]) where
  sources := [⟨"38.331", "5.5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measNewResult x.cause.value) ∧ x.isNot measAtRate
  demands x := x.done = true
  respected := siOn (measNewResult "MCG 2") measAdapts
  broken := siOn (measNewResult "MCG 2") measAdapts [] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measFilterRate.watch : Watch measFilterRate where read := rrcDeeds [measAdapts]

/-! ## What is filtered, and what is not -/

/-- What the filter is for, each with the clause that uses the result. -/
def measFilteredKinds : List String :=
  ["cell", "beam", "CLI", "L2 U2N Relay UE, 5.5.3.4", "sidelink, 5.8.10", "NR sidelink U2N Relay UE selected or detected, 5.8.15.3", "SyncRef UE, 5.8.5 and 5.8.6", "threshold conditions of NR sidelink U2U Relay and Remote UE, 5.8.16.2 and 5.8.17.2",
   "selection and reselection of NR sidelink U2U Relay UE, 5.8.17.3", "NR sidelink U2U Relay UE detected, 5.8.17.4"]
def measUnfilteredKinds : List String := ["CBR", "Rx-Tx time difference", "altitude"]
/-- Cause: the UE has a result of this kind to use. -/
def measHasResult (kind : String) : Act := meetsInRrc "measurement result to use" kind
def measFiltersBy := actsAs "5.5.3.2" "layer 3 filtering of the result"
/-- The UE applies the layer 3 filtering of 5.5.3.2 to the results of the cells in RRC_CONNECTED, of the beams, of CLI and of relay UEs, and to those of the sidelink that `measFilteredKinds` lists. It does not apply it to the channel busy ratio, to the Rx-Tx time difference and to the altitude. The RSSI, which 5.5.3.1 exempts, and a cell measured outside RRC_CONNECTED are not judged. -/
abbrev measFilteredOrNot : Rule (RrcDeed [measFiltersBy]) where
  sources := [⟨"38.331", "5.5.3.1"⟩, ⟨"38.331", "5.5.3.2"⟩, ⟨"38.331", "5.5.3.3"⟩, ⟨"38.331", "5.5.3.3a"⟩, ⟨"38.331", "5.5.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measHasResult x.cause.value) ∧ (measFilteredKinds ++ measUnfilteredKinds).contains x.cause.value = true ∧ (x.cause.value ≠ "cell" ∨ x.inState connectedState)
  demands x := x.done = measFilteredKinds.contains x.cause.value
  respected := siOn (measHasResult "cell") measFiltersBy [inConnected]
  broken := siOn (measHasResult "CBR") measFiltersBy
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measFilteredOrNot.watch : Watch measFilteredOrNot where read := rrcDeeds [measFiltersBy]

def measUses : List String := ["evaluation of the reporting criteria", "measurement reporting", "criteria of a conditional reconfiguration", "evaluation for event-triggered CSI measurement logging", "selection and reselection of a relay UE", "evaluation of the SyncRef UE"]
def measUseRaw (use : String) : Act := applying ("result of the physical layer, not filtered, for the " ++ use)
/-- The UE does not use a result that it must filter as the physical layer gives it, before the layer 3 filtering: neither to evaluate reporting criteria, the criteria of a conditional reconfiguration, a relay UE or the SyncRef UE, nor to report, nor for event-triggered CSI logging. -/
abbrev measUsesFiltered : Rule (RrcDeed (measUses.map measUseRaw)) where
  sources := [⟨"38.331", "5.5.3.1"⟩, ⟨"38.331", "5.5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measHasResult x.cause.value) ∧ measFilteredKinds.contains x.cause.value = true ∧ (x.cause.value ≠ "cell" ∨ x.inState connectedState)
  demands x := x.done = false
  respected := siOn (measHasResult "beam") (measUseRaw "measurement reporting") [] (done := false)
  broken := siOn (measHasResult "cell") (measUseRaw "evaluation of the reporting criteria") [inConnected]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measUsesFiltered.watch : Watch measUsesFiltered where read := rrcDeeds (measUses.map measUseRaw)

/-! ## The beams of a cell -/

/-- Cause: the UE has beam results of this cell, on this reference signal. Fact: the results, one for each beam, on SS/PBCH blocks or on CSI-RS resources. -/
def measCellBeams (cell : String) : Act := meetsInRrc "beam results to derive the result of a cell" cell
def measBeams (rs : String) (values : List (String × Int)) : Act := { verb := "has beam results on", name := rs, about := pack values }
/-- Fact: this CSI-RS resource is in csi-rs-CellMobility with the physCellId of this cell. -/
def measCsiOfCell (cell resource : String) : Act := reconfOn (configuredWith "csi-rs-CellMobility of the cell" cell) resource
/-- The beams that count for the cell: on CSI-RS, only the applicable resources. -/
def measBeamsOf {l : List Act} (x : RrcDeed l) (rs : String) : List (String × Int) :=
  (((x.known.find? fun a => a.verb == (measBeams "" []).verb && a.name == rs).map fun a => (unpack a.about : List (String × Int))).getD []).filter fun b => rs == "ssb" || x.is (measCsiOfCell x.cause.value b.1)
/-- The two parameters, in this order the number of beams to average and the threshold, in a term named after its field and its place: the measurement object in RRC_CONNECTED, the entry of measIdleCarrierListNR otherwise. -/
def measPlaceOf {l : List Act} (x : RrcDeed l) : String := if x.inState idleState || x.inState inactiveState then " of measIdleCarrierListNR" else " of the measObject"
def measToAverage {l : List Act} (x : RrcDeed l) (rs : String) : Option Int := measTermOf x ((if rs == "ssb" then "nrofSS-BlocksToAverage" else "nrofCSI-RS-ResourcesToAverage") ++ measPlaceOf x)
def measConsolidation {l : List Act} (x : RrcDeed l) (rs : String) : Option Int := measTermOf x ((if rs == "ssb" then "absThreshSS-BlocksConsolidation" else "absThreshCSI-RS-Consolidation") ++ measPlaceOf x)
def measCellDerivation := "derivation of the result of a cell from its beams"
def measAverage := "average in the linear power scale"
/-- Deed: the UE derives the result of the cell on this signal, as the highest or as the average of these beams. -/
def measFromBeams (rs how : String) (beams : List String) : Act := rcfAct measCellDerivation rs (("as", how) :: beams.map (("beam", ·)))
def measBeamsRight {l : List Act} (x : RrcDeed l) : Bool :=
  let rs := (rcfEntry x).name; let all := measBeamsOf x rs; let named := (rcfEntry x).all "beam"
  let used := all.filter fun b => named.contains b.1; let left := all.filter fun b => !named.contains b.1
  let above : List (String × Int) := match measToAverage x rs, measConsolidation x rs with
    | some _, some t => all.filter (t < ·.2)
    | _, _ => []
  used.length == named.length && used != [] && used.all (fun u => left.all fun o => o.2 ≤ u.2) &&
  (if above == [] then (rcfEntry x).says "as" FiveG.NrIdle.highest && used.length == 1 else (rcfEntry x).says "as" measAverage && used.all above.contains && decide ((used.length : Int) ≤ (measToAverage x rs).getD 0))
/-- The UE derives each result of a cell, on SS/PBCH blocks or on CSI-RS, from its beams. It is the highest beam result when the number of beams to average or the consolidation threshold is not configured, or when the highest beam is not above this threshold. Otherwise it is the average, in the linear power scale, of the highest beam results above the threshold, of no more beams than the number configured.
    The number is nrofSS-BlocksToAverage or nrofCSI-RS-ResourcesToAverage, the threshold absThreshSS-BlocksConsolidation or absThreshCSI-RS-Consolidation: of the measurement object in RRC_CONNECTED, and, on SS/PBCH blocks, of the entry of measIdleCarrierListNR in RRC_IDLE and RRC_INACTIVE. On CSI-RS, only the resources of csi-rs-CellMobility with the physCellId of the cell count. How many beams below the number configured are averaged is not judged. -/
abbrev measCellFromBeams : Rule (RrcDeed [rcfKind measCellDerivation]) where
  sources := [⟨"38.331", "5.5.3.1"⟩, ⟨"38.331", "5.5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measCellBeams x.cause.value) ∧ x.done = true ∧ measBeamsOf x (rcfEntry x).name ≠ [] ∧ ((rcfEntry x).name = "ssb" ∨ ((rcfEntry x).name = "csi-rs" ∧ measPlaceOf x = " of the measObject"))
  demands x := measBeamsRight x = true
  respected := siOn (measCellBeams "17") (measFromBeams "ssb" measAverage ["0", "2"]) [inConnected, measBeams "ssb" [("0", -9000), ("1", -9900), ("2", -9200)], measTerm "nrofSS-BlocksToAverage of the measObject" 2, measTerm "absThreshSS-BlocksConsolidation of the measObject" (-10000)]
  broken := siOn (measCellBeams "17") (measFromBeams "csi-rs" FiveG.NrIdle.highest ["5"]) [inConnected, measBeams "csi-rs" [("4", -9500), ("5", -9000)], measCsiOfCell "17" "4"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measCellFromBeams.watch : Watch measCellFromBeams where read := rrcDeeds [rcfKind measCellDerivation]

/-- What each result without layer 3 filtering is derived from, by the definitions of 38.215. -/
def measBases : List (String × String) := [("beam on SS/PBCH block", "SS/PBCH block"), ("beam on CSI-RS", "CSI-RS"), ("serving L2 U2N Relay UE", "DMRS of PSSCH or PSCCH"), ("candidate L2 U2N Relay UE", "DMRS of PSSCH or PSCCH")]
def measBasis := "derivation of a quantity by 38.215"
def measDerivesFrom (what signal : String) : Act := rcfAct measBasis what [("from", signal)]
/-- The UE derives each beam quantity by its definition in 38.215, on the SS/PBCH block or on the CSI-RS that the measurement is for, and each quantity of a serving or a candidate L2 U2N Relay UE on the DMRS of PSSCH or PSCCH. It derives none of these from another signal. -/
abbrev measDerivedFrom : Rule (RrcDeed [rcfKind measBasis]) where
  sources := [⟨"38.331", "5.5.3.3"⟩, ⟨"38.331", "5.5.3.3a"⟩, ⟨"38.331", "5.5.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (measBases.any (·.1 == (rcfEntry x).name)) = true ∧ x.after (measHasResult x.cause.value)
  demands x := x.done = measBases.contains ((rcfEntry x).name, ((rcfEntry x).get "from").getD "")
  respected := siOn (measHasResult "L2 U2N Relay UE, 5.5.3.4") (measDerivesFrom "candidate L2 U2N Relay UE" "DMRS of PSSCH or PSCCH")
  broken := siOn (measHasResult "beam") (measDerivesFrom "beam on CSI-RS" "SS/PBCH block")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measDerivedFrom.watch : Watch measDerivedFrom where read := rrcDeeds [rcfKind measBasis]

/-- A UE gets a new result for an NR object and filters it; it derives the result of a cell from its beams; it filters the one of a relay UE and leaves its channel busy ratio as it is. -/
def measFilterScenario : List Event := siCourse
  [siPlain (measNewResult "MCG 2") [measAtRate, measTerm "Mn" (-9000), measTerm "Fn-1" (-10000), measObject "MCG 2" [("measObject", "measObjectNR")] [("quantityConfigIndex", 2)], measQuantities "MCG" [("cell ssb RSRP of quantityConfigNR 2", 8)]] [measFilters "cell ssb RSRP" (-9750)],
   siPlain (measNewResult "MCG 2") [] [measAdapts],
   siPlain (measCellBeams "17") [inConnected, measBeams "ssb" [("0", -9000), ("1", -9900)], measTerm "nrofSS-BlocksToAverage of the measObject" 2, measTerm "absThreshSS-BlocksConsolidation of the measObject" (-9500)] [measFromBeams "ssb" measAverage ["0"]],
   siPlain (measHasResult "L2 U2N Relay UE, 5.5.3.4") [] [measDerivesFrom "serving L2 U2N Relay UE" "DMRS of PSSCH or PSCCH", measFiltersBy] [measUseRaw "measurement reporting"], siPlain (measHasResult "CBR") [] [] [measFiltersBy]]
def measFilterSubject : Subject where
  title := "Deriving and filtering measurement results"
  members := [⟨measFilterFormula.watch⟩, ⟨measFilterRate.watch⟩, ⟨measFilteredOrNot.watch⟩, ⟨measUsesFiltered.watch⟩, ⟨measCellFromBeams.watch⟩, ⟨measDerivedFrom.watch⟩]
  scenario := measFilterScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
