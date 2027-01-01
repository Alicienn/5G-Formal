import FiveG.NrRrc.ReconfConditional

/-! The evaluation and the execution of a conditional reconfiguration (38.331 5.3.5.13.4, 5.3.5.13.4a, 5.3.5.13.5, and the last steps of 5.3.5.13.8).

* **The cause** is `condEvaluates group`: the UE evaluates the entries of the VarConditionalReconfig of this cell group, or, with `condOfEutra`, those of VarConditionalReconfiguration of 36.331 for a CPC that the SN initiates in EN-DC. The execution follows in the same turn, up to the deed `actsAs "5.3.5.3" "condRRCReconfig"`; the message that the UE then applies is the next cause, as `ReconfWords.lean` says.
* **The entries** are facts, `condStored`, each with the parts that matter. An event is the one of a measId in one of the lists of an entry, `condEventOf "condExecutionCond" "3" "2"`; what the UE measures of it is a fact too, `condSeen`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

def condEvaluates (group : String) : Act := meetsInRrc "evaluation of the conditional reconfigurations" group
def condOfEutra := "VarConditionalReconfiguration of 36.331"
/-- Fact: this entry is stored for this cell group. Its name is the condReconfigId; its fields: `condMcgCell` and `condScgCell`, the target cells of its message; the measIds of condExecutionCond, condExecutionCondSCG, condExecutionCondPSCell, and of triggerConditionSN for 36.331; `subsequentCondReconfig`, with the identities in its condExecutionCondToAddModList; `securityCellSetId`; `scpac-ConfigComplete`; `condOnlyPlace` if its only events are condEventD1, condEventD2 or condEventT1. -/
def condStored (group id : String) (fields : List (String × String)) : Act := { verb := "stores the conditional reconfiguration", name := group, about := pack ({ name := id, fields := fields } : RrcMessage) }
def condOnlyPlace := "only location or time events"
/-- The entries of the variable that the cause is about. -/
def condEntries {l : List Act} (x : RrcDeed l) : List RrcMessage := (x.known.filter fun a => a.verb == (condStored "" "" []).verb && a.name == x.cause.value).map fun a => unpack a.about
def condNow {l : List Act} (x : RrcDeed l) : Bool := x.after (condEvaluates x.cause.value)

/-! ## Applicable cells -/

/-- The stored value that is the PSCell. -/
def condPsCell := "the PSCell"
/-- This cell is an applicable cell of this entry. -/
def condApplies {l : List Act} (x : RrcDeed l) (e : RrcMessage) (cell : String) : Bool :=
  if e.has condMcgCell then e.says condMcgCell cell || (e.has "condExecutionCondPSCell" && e.says condScgCell cell)
  else
    let serving := (condEntries x).filter fun s => s.has "subsequentCondReconfig" && !s.has condMcgCell && (x.value condPsCell).any (s.says condScgCell)
    e.says condScgCell cell && x.value condPsCell != some cell && (!e.has "subsequentCondReconfig" || serving.isEmpty || serving.any fun s => s.says "condExecutionCondToAddModList" e.name)
def condApplicable (cell id : String) : Act := reconfOn (considering "the cell" "an applicable cell of the entry") (resumeEntryOf cell id)
/-- The entry and the cell that a deed on a cell of an entry names. -/
def condCellsOf {l : List Act} (x : RrcDeed l) (e : RrcMessage) : List String := (e.all condMcgCell ++ e.all condScgCell).filter fun c => resumeEntryOf c e.name == reconfItem x
/-- For each entry of VarConditionalReconfig, the UE takes these cells of the message in condRRCReconfig as applicable, and no others: when masterCellGroup has reconfigurationWithSync, the target cell of it, and, with condExecutionCondPSCell, also the target cell of the sync in the secondaryCellGroup of nr-SCG;
    otherwise, when secondaryCellGroup has reconfigurationWithSync, the target cell of it, if it is not the PSCell, and if moreover the entry has no subsequentCondReconfig, or the PSCell has none, or condExecutionCondToAddModList of the one of the PSCell has the condReconfigId of the entry. For a CHO whose only events are condEventD1, condEventD2 or condEventT1, the detection of the cell is up to the UE. -/
abbrev condFindsApplicable : Rule (RrcDeed [considering "the cell" "an applicable cell of the entry"]) where
  sources := [⟨"38.331", "5.3.5.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condNow x ∧ x.cause.value ≠ condOfEutra ∧ ((condEntries x).any fun e => !(condCellsOf x e).isEmpty && !e.has condOnlyPlace) = true
  demands x := x.done = ((condEntries x).any fun e => (condCellsOf x e).any (condApplies x e))
  respected := siWithValues (upon (condEvaluates "SCG") (condApplicable "b" "2") [condStored "SCG" "1" [(condScgCell, "a"), ("subsequentCondReconfig", present), ("condExecutionCondToAddModList", "2")], condStored "SCG" "2" [(condScgCell, "b"), ("subsequentCondReconfig", present)]]) [(condPsCell, "a")]
  broken := siWithValues (upon (condEvaluates "SCG") (condApplicable "b" "3") [condStored "SCG" "1" [(condScgCell, "a"), ("subsequentCondReconfig", present), ("condExecutionCondToAddModList", "2")], condStored "SCG" "3" [(condScgCell, "b"), ("subsequentCondReconfig", present)]]) [(condPsCell, "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condFindsApplicable.watch : Watch condFindsApplicable where read := rrcDeeds [considering "the cell" "an applicable cell of the entry"]

/-! ## The events -/

def condLists : List String := ["condExecutionCond", "condExecutionCondSCG", "condExecutionCondPSCell"]
/-- The name of the event of a measId in a list of an entry. -/
def condEventOf (list measId id : String) : String := list ++ " " ++ measId ++ " of " ++ id
/-- The measConfig of this cell group is the one that the measIds of the list belong to: the condExecutionCond of a variable of the SCG was configured on SRB3, in nr-SCG or in nr-SecondaryCellGroupConfig. -/
def condMeasGroup (list owner : String) : String := if list == "condExecutionCondSCG" then "SCG" else if list == "condExecutionCondPSCell" then "MCG" else owner
def condReadsIn (group : String) : Act := considering "the measId, for the evaluation, as one of the VarMeasConfig" ("of the measConfig of the " ++ group)
/-- In the evaluation, the UE reads each measId of condExecutionCondSCG in the VarMeasConfig of the measConfig of the SCG, each one of condExecutionCondPSCell in the one of the MCG, and each one of condExecutionCond in the one of the SCG if it was configured on SRB3, in nr-SCG or in nr-SecondaryCellGroupConfig on SRB1, otherwise in the one of the MCG; not in the other. -/
abbrev condReadsMeasIds : Rule (RrcDeed (["MCG", "SCG"].map condReadsIn)) where
  sources := [⟨"38.331", "5.3.5.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condNow x ∧ x.cause.value ≠ condOfEutra ∧ ((condEntries x).any fun e => condLists.any fun f => (e.all f).any fun m => condEventOf f m e.name == reconfItem x) = true
  demands x := x.done = ((condEntries x).any fun e => condLists.any fun f => (e.all f).any fun m => condEventOf f m e.name == reconfItem x && FiveG.NrIdle.kind x.deed == condReadsIn (condMeasGroup f x.cause.value))
  respected := upon (condEvaluates "MCG") (reconfOn (condReadsIn "SCG") (condEventOf "condExecutionCondSCG" "3" "2")) [condStored "MCG" "2" [("condExecutionCondSCG", "3")]]
  broken := upon (condEvaluates "SCG") (reconfOn (condReadsIn "MCG") (condEventOf "condExecutionCond" "3" "2")) [condStored "SCG" "2" [("condExecutionCond", "3")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condReadsMeasIds.watch : Watch condReadsMeasIds where read := rrcDeeds (["MCG", "SCG"].map condReadsIn)

/-- The entry has the three parts for which its condExecutionCond does not count. -/
def condSkips (e : RrcMessage) : Bool := e.has "condExecutionCond" && e.has "condExecutionCondSCG" && e.has "subsequentCondReconfig"
def condIgnores := considering "the measIds of condExecutionCond of the entry" "ignored"
/-- The UE ignores the measIds in the condExecutionCond of an entry that has condExecutionCond, condExecutionCondSCG and subsequentCondReconfig, and of no other entry. -/
abbrev condIgnoresMeasIds : Rule (RrcDeed [condIgnores]) where
  sources := [⟨"38.331", "5.3.5.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condNow x ∧ x.cause.value ≠ condOfEutra ∧ ((condEntries x).any fun e => e.name == reconfItem x) = true
  demands x := x.done = ((condEntries x).any fun e => e.name == reconfItem x && condSkips e)
  respected := upon (condEvaluates "MCG") (reconfOn condIgnores "2") [condStored "MCG" "2" [("condExecutionCond", "3"), ("condExecutionCondSCG", "4"), ("subsequentCondReconfig", present)]]
  broken := upon (condEvaluates "MCG") (reconfOn condIgnores "2") [condStored "MCG" "2" [("condExecutionCond", "3"), ("subsequentCondReconfig", present)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condIgnoresMeasIds.watch : Watch condIgnoresMeasIds where read := rrcDeeds [condIgnores]

/-- Fact: what is known of an event when the UE evaluates it. Fields: `condEventId`; `nesEvent` if condTriggerConfig is configured with it; `modified` if the measId was modified for this event. Numbers, in ms: `timeToTrigger`; `entry` and `leaving`, since when all measurements after layer 3 filtering, or the time or the location, meet the entry condition, or the leaving condition, for the applicable cells; absent when it is not met now. -/
def condSeen (event : String) (fields : List (String × String)) (numbers : List (String × Nat)) : Act := { verb := "sees of the event", about := pack ({ name := event, fields := fields, numbers := numbers } : RrcMessage) }
def condEvents {l : List Act} (x : RrcDeed l) : List RrcMessage := (x.known.filter fun a => a.verb == (condSeen "" [] []).verb).map fun a => unpack a.about
/-- Facts: lower layers have given the NES mode indication that the NES-specific execution condition of the PCell is enabled; disabled. -/
def condNesOn := fact "told by lower layers that the NES-specific CHO execution condition of the PCell is enabled"
def condNesOff := fact "told by lower layers that the NES-specific CHO execution condition of the PCell is disabled"
/-- The condition is met, for the time that the event needs: condEventT1 needs none. -/
def condMet (v : RrcMessage) (which : String) (ofEutra : Bool) : Bool := (v.number which).any fun t => (v.says "condEventId" "condEventT1" && !v.has "nesEvent" && !ofEutra) || t ≥ (v.number "timeToTrigger").getD 0
def condFulfils {l : List Act} (x : RrcDeed l) (v : RrcMessage) : Bool := condMet v "entry" (x.cause.value == condOfEutra) && (!v.has "nesEvent" || x.is condNesOn)
def condUnfulfils {l : List Act} (x : RrcDeed l) (v : RrcMessage) : Bool := v.has "modified" || condMet v "leaving" (x.cause.value == condOfEutra) || (v.has "nesEvent" && x.is condNesOff)
/-- Deed, about an event: the UE takes it as fulfilled; as not fulfilled. -/
def condTakes (how : String) : Act := considering "the event of the measId" how
def condYes := "fulfilled"
def condNo := "not fulfilled"
/-- The UE takes the event of a measId as fulfilled when its entry condition is met for the applicable cells: for condEventT1, at this moment; for condEventD1 and condEventD2, all along timeToTrigger; for condEventA3, condEventA4, condEventA5, condEventA3H1, condEventA3H2, condEventA5H1 and condEventA5H2, in all the measurements after layer 3 filtering taken during timeToTrigger. It takes it as not fulfilled when the measId was modified for the event, or when the leaving condition is met in the same way.
    With nesEvent in condTriggerConfig, the entry condition has to be met all along timeToTrigger and lower layers must have indicated that the NES-specific execution condition of the PCell is enabled; the indication that it is disabled also makes the event not fulfilled. For a CPC that the SN initiates in EN-DC, whose conditions are in triggerConditionSN, both conditions count all along timeToTrigger.
    It takes the event as one or the other only in these cases; when both hold, for a modified measId for instance, the last step leaves it not fulfilled, and the first one is not judged. -/
abbrev condJudgesEvents : Rule (RrcDeed [condTakes condYes, condTakes condNo]) where
  sources := [⟨"38.331", "5.3.5.13.4"⟩, ⟨"38.331", "5.3.5.13.4a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condNow x ∧ ((condEvents x).any fun v => v.name == reconfItem x && (x.deed.value == condNo || !(condFulfils x v && condUnfulfils x v))) = true
  demands x := x.done = ((condEvents x).any fun v => v.name == reconfItem x && if x.deed.value == condYes then condFulfils x v else condUnfulfils x v)
  respected := upon (condEvaluates "MCG") (reconfOn (condTakes condYes) "e") [condSeen "e" [("condEventId", "condEventA3")] [("timeToTrigger", 160), ("entry", 200)]]
  broken := upon (condEvaluates "MCG") (reconfOn (condTakes condYes) "e") [condNesOff, condSeen "e" [("condEventId", "condEventA4"), ("nesEvent", "true")] [("timeToTrigger", 160), ("entry", 200)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condJudgesEvents.watch : Watch condJudgesEvents where read := rrcDeeds [condTakes condYes, condTakes condNo]

/-! ## Triggered cells -/

/-- Kind for `reconfHas`: an event that the UE took as fulfilled before this evaluation. -/
def condWasFulfilled := "fulfilled event of a measId"
def condIsFulfilled {l : List Act} (x : RrcDeed l) (event : String) : Bool := (x.is (reconfHas condWasFulfilled event) || x.didEarlier (reconfOn (condTakes condYes) event)) && !x.didEarlier (reconfOn (condTakes condNo) event)
/-- The events that count for an entry. -/
def condCounts (e : RrcMessage) : List String := ((condLists ++ ["triggerConditionSN"]).filter fun f => !(f == "condExecutionCond" && condSkips e)).flatMap fun f => (e.all f).map fun m => condEventOf f m e.name
def condAllMet {l : List Act} (x : RrcDeed l) (e : RrcMessage) : Bool := !(condCounts e).isEmpty && (condCounts e).all (condIsFulfilled x)
/-- One event has nesEvent, the other has not, and one of them is fulfilled. -/
def condMixedMet {l : List Act} (x : RrcDeed l) (e : RrcMessage) : Bool :=
  let nes (v : String) := (condEvents x).any fun s => s.name == v && s.has "nesEvent"
  (condCounts e).any nes && (condCounts e).any (fun v => !nes v) && (condCounts e).any (condIsFulfilled x)
/-- Deed, about an entry: the UE takes its cell as triggered. -/
def condTriggers (what : String) : Act := considering "the target candidate of the entry" what
def condCell := "a triggered cell"
def condPCell := "a triggered PCell"
def condPSCell := "a triggered PSCell"
def condExecutes := actsAs "5.3.5.13.5"
def condExecutesEutra := actsAs "36.331 5.3.5.9.5"
def condTriggerCases : List (Act × (Bool → Bool → Bool → Bool → Bool)) :=
  [(condTriggers condCell, fun _ pair all mixed => (!pair && all) || mixed), (condTriggers condPCell, fun _ pair all _ => pair && all), (condTriggers condPSCell, fun _ pair all _ => pair && all), (condExecutes, fun eutra _ all mixed => !eutra && (all || mixed)), (condExecutesEutra, fun eutra _ all _ => eutra && all)]
/-- For each entry, and only then: when the events of all its measIds are fulfilled, those of an ignored condExecutionCond left aside, the UE takes the applicable cell as triggered and initiates the conditional reconfiguration execution of 5.3.5.13.5. With condExecutionCondPSCell, when the events of all measIds of this field and of condExecutionCond are fulfilled, it takes the target PCell of the entry as a triggered PCell and its target PSCell as a triggered PSCell instead, and initiates the same execution.
    When one of the two events of an entry is configured with nesEvent and the other is not, one fulfilled event is enough to take the applicable cell as triggered and to initiate the execution.
    For a CPC that the SN initiates in EN-DC, when the events of all measIds of triggerConditionSN are fulfilled, it takes the candidate cell as triggered and initiates the execution of 36.331 5.3.5.9.5 instead. -/
abbrev condTriggersCells : Rule (RrcDeed (condTriggerCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13.4"⟩, ⟨"38.331", "5.3.5.13.4a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condNow x ∧ ((condEntries x).any fun e => e.name == reconfItem x) = true
  demands x := x.done = ((condEntries x).any fun e => e.name == reconfItem x && condTriggerCases.any fun (d, due) => d == FiveG.NrIdle.kind x.deed && due (x.cause.value == condOfEutra) (e.has "condExecutionCondPSCell") (condAllMet x e) (x.cause.value != condOfEutra && condMixedMet x e))
  respected := siAfterDeeds (upon (condEvaluates "MCG") (reconfOn condExecutes "2") [condStored "MCG" "2" [("condExecutionCond", "3"), ("condExecutionCond", "4")], reconfHas condWasFulfilled (condEventOf "condExecutionCond" "4" "2")]) [reconfOn (condTakes condYes) (condEventOf "condExecutionCond" "3" "2")]
  broken := upon (condEvaluates "MCG") (reconfOn condExecutes "2") [condStored "MCG" "2" [("condExecutionCond", "3"), ("condExecutionCond", "4")], reconfHas condWasFulfilled (condEventOf "condExecutionCond" "4" "2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condTriggersCells.watch : Watch condTriggersCells where read := rrcDeeds (condTriggerCases.map (·.1))

/-! ## The execution -/

/-- The execution goes on in this turn. -/
def condExecuting {l : List Act} (x : RrcDeed l) : Bool := condNow x && x.earlier.any fun a => FiveG.NrIdle.kind a == condExecutes
/-- The entries among which the UE selects: those with a triggered PCell and PSCell, or, if there is none, those with a triggered cell. -/
def condChoices {l : List Act} (x : RrcDeed l) : List String :=
  let with_ (a : Act) := ((condEntries x).filter fun e => x.didEarlier (reconfOn a e.name)).map (·.name)
  let pairs := (with_ (condTriggers condPCell)).filter fun e => x.didEarlier (reconfOn (condTriggers condPSCell) e)
  if pairs.isEmpty then with_ (condTriggers condCell) else pairs
def condSelects := considering "the target candidate of the entry" "selected for the conditional reconfiguration execution"
def condSelected {l : List Act} (x : RrcDeed l) : List String := ((condEntries x).filter fun e => x.didEarlier (reconfOn condSelects e.name)).map (·.name)
/-- In the conditional reconfiguration execution, the UE selects one entry: one of those with a triggered PCell and its triggered PSCell, if there is any, otherwise one of those with a triggered cell; when there is only one, this one. It selects no other, and no second one. -/
abbrev condSelectsOne : Rule (RrcDeed [condSelects]) where
  sources := [⟨"38.331", "5.3.5.13.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condExecuting x
  demands x := if x.done then (condChoices x).contains (reconfItem x) = true ∧ condSelected x = [] else condChoices x ≠ [reconfItem x] ∨ condSelected x = [reconfItem x]
  respected := siAfterDeeds (upon (condEvaluates "MCG") (reconfOn condSelects "2") [condStored "MCG" "1" [], condStored "MCG" "2" []]) [reconfOn (condTriggers condCell) "1", reconfOn (condTriggers condCell) "2", reconfOn condExecutes "2"]
  broken := siAfterDeeds (upon (condEvaluates "MCG") (reconfOn condSelects "1") [condStored "MCG" "1" [], condStored "MCG" "2" []]) [reconfOn (condTriggers condCell) "1", reconfOn (condTriggers condPCell) "2", reconfOn (condTriggers condPSCell) "2", reconfOn condExecutes "2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condSelectsOne.watch : Watch condSelectsOne where read := rrcDeeds [condSelects]

def condAppliesStored := applying "stored condRRCReconfig of the selected cells"
def condCarries := actsAs "5.3.5.3" "condRRCReconfig"
def condCpac := actsAs "5.3.5.13.8"
/-- For the selected entry, the UE applies the stored condRRCReconfig and performs the actions of 5.3.5.3. If the entry has subsequentCondReconfig, and only then, it first performs the subsequent CPAC execution of 5.3.5.13.8, which ends with these two steps. It does none of this for an entry that is not selected. -/
abbrev condAppliesSelected : Rule (RrcDeed [condAppliesStored, condCarries, condCpac]) where
  sources := [⟨"38.331", "5.3.5.13.1"⟩, ⟨"38.331", "5.3.5.13.5"⟩, ⟨"38.331", "5.3.5.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condExecuting x ∧ ((condEntries x).any fun e => e.name == reconfItem x) = true
  demands x := let later := (condEntries x).any fun e => e.name == reconfItem x && e.has "subsequentCondReconfig"; x.done = ((condSelected x).contains (reconfItem x) && if FiveG.NrIdle.kind x.deed == condCpac then later else !later || x.didEarlier (reconfOn condCpac (reconfItem x)))
  respected := siAfterDeeds (upon (condEvaluates "MCG") (reconfOn condCpac "2") [condStored "MCG" "2" [("subsequentCondReconfig", present)]]) [reconfOn condExecutes "2", reconfOn condSelects "2"]
  broken := siAfterDeeds (upon (condEvaluates "MCG") (reconfOn condAppliesStored "2") [condStored "MCG" "2" [], condStored "MCG" "1" []]) [reconfOn condExecutes "2", reconfOn condSelects "1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condAppliesSelected.watch : Watch condAppliesSelected where read := rrcDeeds [condAppliesStored, condCarries, condCpac]

/-! ## The subjects -/

def condExample1 := condEventOf "condExecutionCond" "3" "1"
def condExample2 := condEventOf "condExecutionCondSCG" "4" "2"
/-- A UE evaluates a candidate PCell and, in another entry, a candidate PSCell that is its PSCell. -/
def condEventsScenario : List Event := siCourse
  [siPlain (condEvaluates "MCG") [condStored "MCG" "1" [(condMcgCell, "a"), ("condExecutionCond", "3")], condStored "MCG" "2" [(condScgCell, "b"), ("condExecutionCond", "5"), ("condExecutionCondSCG", "4"), ("subsequentCondReconfig", present)],
      condSeen condExample1 [("condEventId", "condEventT1")] [("entry", 0)], condSeen condExample2 [("condEventId", "condEventA3")] [("timeToTrigger", 100), ("leaving", 120)]]
     [condApplicable "a" "1", reconfOn (condReadsIn "MCG") condExample1, reconfOn (condReadsIn "SCG") condExample2, reconfOn condIgnores "2", reconfOn (condTakes condYes) condExample1, reconfOn (condTakes condNo) condExample2]
     [condApplicable "b" "2", reconfOn condIgnores "1", reconfOn (condTakes condNo) condExample1] [(condPsCell, "b")]]
def condEventsSubject : Subject where
  title := "Evaluation of the events and the cells"
  members := [⟨condFindsApplicable.watch⟩, ⟨condReadsMeasIds.watch⟩, ⟨condIgnoresMeasIds.watch⟩, ⟨condJudgesEvents.watch⟩]
  scenario := condEventsScenario
  together := Or.inr (by decide +kernel)

/-- Of two candidates of a UE one is triggered and executed; the CPC of another UE in EN-DC is executed as in 36.331. -/
def condExecutionScenario : List Event := siCourse
  [siPlain (condEvaluates "MCG") [condStored "MCG" "1" [("condExecutionCond", "3")], condStored "MCG" "2" [("condExecutionCond", "4")], condSeen condExample1 [("condEventId", "condEventA3")] [("timeToTrigger", 100), ("entry", 120)]]
     [reconfOn (condTakes condYes) condExample1, reconfOn (condTriggers condCell) "1", reconfOn condExecutes "1", reconfOn condSelects "1", reconfOn condAppliesStored "1", reconfOn condCarries "1"] [reconfOn (condTriggers condCell) "2", reconfOn condSelects "2", reconfOn condCpac "1"],
   siPlain (condEvaluates condOfEutra) [condStored condOfEutra "1" [("triggerConditionSN", "3")], reconfHas condWasFulfilled (condEventOf "triggerConditionSN" "3" "1")] [reconfOn (condTriggers condCell) "1", reconfOn condExecutesEutra "1"] [reconfOn condExecutes "1"]]
def condExecutionSubject : Subject where
  title := "Triggered cells and execution"
  members := [⟨condTriggersCells.watch⟩, ⟨condSelectsOne.watch⟩, ⟨condAppliesSelected.watch⟩]
  scenario := condExecutionScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
