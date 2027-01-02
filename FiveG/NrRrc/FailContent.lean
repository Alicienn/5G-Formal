import FiveG.NrRrc.FailReport
import FiveG.NrRrc.CapTransfer

/-! What the failure messages of 38.331 5.7.3 to 5.7.3b hold on measurements: the results of each measurement object, the lists of cells of each frequency, and what they say of the conditional reconfigurations of a candidate cell.

A field of an entry is named after it: `("measResultFreqList", "3")` for the entry of the measurement object 3, `("ssbFrequency of measResultFreqList of 3", "620000")` for a field of this entry, and one `("measResultNeighCellListNR of measResultFreqList of 3", cell)` for each cell of its list, in the order of the list. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

/-! ## The measurement objects -/

/-- Fact: a MeasObjectNR that this cell group configures. `fields`: ("results", "available"); ("measId", "configured"); ("ssbFrequency", f) and ("refFreqCSI-RS", f); ("rsType", "ssb") or ("rsType", "csi-rs") for each report configuration that a measId links to it; ("serving cell", c) when one is associated with it. -/
def failObjectKind (group : String) : String := "MeasObjectNR of the " ++ group
def failObject (group id : String) (fields : List (String × String)) : Act := measHolds (failObjectKind group) id fields []
def failObjects {l : List Act} (x : RrcDeed l) (group : String) : List RrcMessage := (x.known.filter fun a => a.verb == (measHolds "" "" [] []).verb && a.name == failObjectKind group).map fun a => unpack a.about
/-- Fact: the cell has further results that the optional fields of an entry can hold. -/
def failMoreOf (cell : String) : Act := { verb := "has results for the optional fields of the entry of the cell", name := cell }
def failMoreField (list cell : String) : String := "optional fields of the cell " ++ cell ++ " of " ++ list
/-- The list `said` of the message is in the right order, has only cells with results in `items`, and for each cell the optional fields that are available, and only these. -/
def failCellsRight {l : List Act} (x : RrcDeed l) (order : List (List String)) (list : String) (items : List RrcMessage) (said : List String) (m : RrcMessage) : Bool :=
  said.isEmpty == items.isEmpty && failOrdered order items said && said.all fun c => m.has (failMoreField list c) == x.is (failMoreOf c)
def failNeighbours := "measResultNeighCellListNR"
/-- The list of entries `place` of the message has one entry for each measurement object of the group that has results, with its fields. -/
def failObjectsRight {l : List Act} (x : RrcDeed l) (m : RrcMessage) (group place : String) : Bool :=
  let due := (failObjects x group).filter fun o => o.says "results" "available" && (group == "MCG" || o.says "measId" "configured")
  let said := m.all place
  said.length == due.length && due.all fun o =>
    let entry := resumeEntryOf place o.name
    let copied (field rs : String) : Bool := if o.says "rsType" rs then m.get (resumeEntryOf field entry) == o.get field else !m.has (resumeEntryOf field entry)
    let list := resumeEntryOf failNeighbours entry
    said.contains o.name && copied "ssbFrequency" "ssb" && copied "refFreqCSI-RS" "csi-rs" && m.get (resumeEntryOf "measResultServingCell" entry) == o.get "serving cell" &&
    failCellsRight x [failSsb, failCsi] list ((failItems x failNeighbours).filter fun c => c.says "object" (measOf group o.name)) (m.all list) m
def failScgPlace := "measResultPerMOList of measResultSCG-Failure"
def failMcgPlace := "measResultFreqList"

/-! ## The frequencies of other RATs -/

/-- The list of frequencies `field` of the message has each frequency for which there are results, with its cells in order. -/
def failFrequenciesRight {l : List Act} (x : RrcDeed l) (m : RrcMessage) (field : String) (order : List (List String)) : Bool :=
  let items := failItems x field
  let due := (items.filterMap (·.get "frequency")).eraseDups
  let said := m.all field
  said.length == due.length && due.all fun f => said.contains f && failCellsRight x order (resumeEntryOf field f) (items.filter (·.says "frequency" f)) (m.all (resumeEntryOf field f)) m

/-! ## The candidate cells of a conditional reconfiguration -/

/-- Facts, each about a neighbour cell: when the SCG fails, it is a candidate cell with reconfigurationWithSync in the secondaryCellGroup of this VarConditionalReconfig, "MCG" or "SCG"; it is one in the masterCellGroup of the MCG one, with both condExecutionCond and condExecutionCondPSCell. What is fulfilled is said with `failFirstMet`, `failSecondMet` and `failFirstSooner` of `FailReport.lean`. -/
def failPsCandidate (group cell : String) : Act := { verb := "has the candidate PSCell in the VarConditionalReconfig of", name := group, value := cell }
def failPcCandidate (cell : String) : Act := { verb := "has the candidate PCell with condExecutionCond and condExecutionCondPSCell", name := cell }
/-- Support of the SCG failure information for mobility robustness optimization: for conditional PSCell change; for conditional PSCell change or addition; for CHO with candidate SCGs. -/
def failCpcMro := supporting "SCG failure information for mobility robustness optimization for conditional PSCell change"
def failCpacMro := supporting "SCG failure information for mobility robustness optimization for conditional PSCell change or addition"
def failScgChoMro := supporting "SCG failure information for mobility robustness optimization for CHO with candidate SCG"
/-- The cells of a place whose entry says what triggered: in the results of the SCG, the candidate PSCells; in those of the MCG, these, and the candidate PCells of a CHO with candidate SCGs. -/
def failTellsEvent {l : List Act} (x : RrcDeed l) (place cell : String) : Bool :=
  let ps := x.is (failPsCandidate "MCG" cell) || x.is (failPsCandidate "SCG" cell)
  if place == failScgPlace then x.is failCpcMro && ps else ((x.is failCpacMro || x.is failScgChoMro) && ps) || (x.is failScgChoMro && x.is (failPcCandidate cell))
def failEventField (field place cell : String) : String := field ++ " of the cell " ++ cell ++ " of " ++ place
def failEventsRight {l : List Act} (x : RrcDeed l) (m : RrcMessage) (group place : String) : Bool :=
  let cells := (failObjects x group).flatMap fun o => m.all (resumeEntryOf failNeighbours (resumeEntryOf place o.name))
  cells.all fun c =>
    let first := x.is (failFirstMet.of (letters c))
    let second := x.is (failSecondMet.of (letters c))
    let tells := failTellsEvent x place c
    m.get (failEventField "firstTriggeredEvent" place c) == (if !tells || !(first || second) then none else some (if first && (!second || x.is (failFirstSooner.of (letters c))) then "condFirstEvent" else "condSecondEvent")) &&
    m.has (failEventField "timeBetweenEvents" place c) == (tells && first && second)

/-! ## The entries on CHO with candidate SCGs -/

/-- Without an entry of condReconfigList that has both conditions, the list is absent; otherwise it has one entry for each, whose fields follow what was fulfilled. -/
def failScgChoRight {l : List Act} (x : RrcDeed l) (m : RrcMessage) : Bool :=
  let due := (x.known.filter fun a => a.verb == failBothConditions.verb && a.name == failBothConditions.name).map fun a => word a.about
  let said := m.all failScgChoList
  said.length == due.length && due.all fun e =>
    let of (a : Act) : Bool := x.is (a.of (letters e))
    let cho := of failChoMet
    let cpac := of failCpacMet
    let says (field : String) (v : Option String) : Bool := m.get (resumeEntryOf field (resumeEntryOf failScgChoList e)) == v
    let has (field : String) (due : Bool) : Bool := m.has (resumeEntryOf field (resumeEntryOf failScgChoList e)) == due
    let named (field cell : String) : Bool := says field (if !(cho || cpac) then none else some (if of (failGlobalKnown cell) then failGlobalTac cell else failPhysical cell))
    said.contains e && says "firstFulfilledConfig" (if cho && (!cpac || of failChoSooner) then some "cho" else if cpac then some "cpac" else none) && has "timeBetweenFulfillment" (cho && cpac) &&
    has "timeBetweenLastFulfillmentAndFailure" (cho != cpac) && named "pCellId" "target candidate PCell of the entry" && named "psCellId" "target candidate PSCell of the entry"

/-! ## The evaluation of execution conditions -/

/-- Facts: the UE evaluates the execution conditions of this kind of conditional reconfiguration. -/
def failEvaluating (kind : String) : Act := { verb := "evaluates the execution conditions of", name := kind }
def failStopsEvaluating (kind : String) : Act := { verb := "stops the evaluation of the execution conditions of", name := kind }

/-! ## The type of a failure of the SCG -/

def failScgBeams := toldByLower "beam failure of the PSCell"
def failScgIntegrity := toldByLower integrityFailure (reestOnSrb 3)
def failScgConfigError := "SCG reconfiguration error"
/-- The failures of the SCG, each with its failureType in the message of NR, and its failureType-v1610 if it has one. -/
def failScgTypes : List (SiCase × String × Option String) :=
  [(failExpires t310 "SCG", "t310-Expiry", none), (failExpires t312 "SCG", "other", some "t312-Expiry"), (reconfScgFails, "synchReconfigFailureSCG", none), (fun x => x.cause == failRandomAccess "SCG" && x.is failForBeams, "other", some "beamFailureRecoveryFailure"),
   (fun x => x.cause == failRandomAccess "SCG" && x.isNot failForBeams, "randomAccessProblem", none), (fun x => x.cause == failMaxRetx "SCG", "rlc-MaxNumRetx", none), (fun x => x.cause == failScgIntegrity, "srb3-IntegrityFailure", none),
   (fun x => x.didEarlier (initiates "5.7.3" failScgConfigError), "scg-ReconfigFailure", none), (fun x => x.cause == failLbt "SCG", "other", some "scg-lbtFailure"), (fun x => x.cause == failBhRlf "SCG" && x.is iabMt, "other", some "bh-RLF"),
   (fun x => x.cause == failScgBeams && x.is reestScgDeactivated, "other", some "beamFailure")]
/-- In (NG)EN-DC the message of E-UTRA has no value "other": failureType is then any value, but randomAccessProblem for a beam failure recovery. -/
def failScgTypeRight {l : List Act} (x : RrcDeed l) (enDc : Bool) : Bool := failScgTypes.all fun (c, t, more) =>
  !c (x.retag []) || (x.sent.get "failureType-v1610" == more && x.sent.has "failureType-v1610" == more.isSome && if t == "other" && enDc then (if more == some "beamFailureRecoveryFailure" then x.sent.get "failureType" == some "randomAccessProblem" else x.sent.has "failureType") else x.sent.get "failureType" == some t)

end FiveG.NrRrc
