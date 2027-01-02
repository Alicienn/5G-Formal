import FiveG.NrRrc.MeasApplicable

/-! What starts and ends a measurement report (38.331 5.5.4.1).

**An evaluation**, the cause `measEvaluates id`, comes with a fact for each thing measured (see `MeasApplicable.lean`), whose numbers say for how many ms, up to now and without a break, all its filtered results have met the entering condition of the event, `entering`, and the leaving condition, `leaving`. The report configuration has `timeToTrigger` in ms. An event on the UE itself, D1, D2, H1 or H2, has one thing of the kind "the UE itself".
**The entry** of VarMeasReportList is `measEntry id`, with one field for each thing of its list, `("cellsTriggeredList", "17")`. It is the entry before the cause.
**The other causes** are `measFirst`, `measReady`, `measCgiOver`, `measScellActive`, and the expiry of a timer of the measId. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## The things that enter and leave -/

def measItself := "the UE itself"
def measOwnEvents : List String := ["eventD1", "eventD2", "eventH1", "eventH2"]
/-- The list of the entry where an event keeps what has triggered it; none for the events on the UE itself. -/
def measListOf (r : RrcMessage) : Option String :=
  if r.says "reportType" "cli-EventTriggered" then some "cli-TriggeredList" else if !r.says "reportType" "eventTriggered" then none
  else if measSays r "eventId" measOwnEvents then none else if measSays r "eventId" ["eventC1", "eventC2"] then some "poolsTriggeredList"
  else if measSays r "eventId" ["eventX2", "eventY1-Relay", "eventY2-Relay", "eventZ1-Relay"] then some "relaysTriggeredList" else some "cellsTriggeredList"
def measIsEvent (r : RrcMessage) : Bool := measSays r "reportType" ["eventTriggered", "cli-EventTriggered"]
/-- What an evaluation finds: the report configuration, the list and what it held, what enters it, what leaves it, what it holds in the end.
From: 38.331 5.5.4.1 -/
structure MeasTurn where
  report : RrcMessage
  entry : Bool
  list : String
  held : List String
  entering : List String
  leaving : List String
  after : List String
  deriving DecidableEq
def measTurn (x : RrcDeed []) : MeasTurn :=
  let id := x.cause.value
  let r := measReportOf x id
  let o := measObjectOf x id
  let entry := measHas x measEntryKind id
  let list := measListOf r
  let held := (list.map (measHeld x measEntryKind id).all).getD []
  let wait := (r.number "timeToTrigger").getD 0
  let lasts (t : RrcMessage) (f : String) : Bool := (t.number f).any (wait ≤ ·)
  let counts (t : RrcMessage) : Bool := if list.isNone then t.says "kind" measItself else measCounted r o t == some true
  let all := measThings x
  let enters := (all.filter fun t => counts t && lasts t "entering").map (·.name)
  let entering := if list.isNone then if entry then [] else enters else if r.has "numberOfTriggeringCells" then enters else enters.filter (!held.contains ·)
  let fresh := enters.filter (!held.contains ·)
  let gone := (all.filter fun t => lasts t "leaving" && (held.contains t.name || (list.isNone && entry && t.says "kind" measItself))).map (·.name)
  let leaving := if list == some "relaysTriggeredList" && fresh != [] then [] else gone
  { report := r, entry := entry, list := list.getD "", held := held, entering := entering, leaving := leaving, after := (held ++ fresh).filter (!leaving.contains ·) }
/-- The evaluation is one of a measId with an event, with AS security activated. -/
def measJudges {l : List Act} (x : RrcDeed l) : Bool := measEvaluating x && x.is asSecurityOn && measIsEvent (measReportOf x x.cause.value)
/-- numberOfTriggeringCells, 0 when it is not there. -/
def measNeeds (t : MeasTurn) : Nat := if t.report.has "numberOfTriggeringCells" then (t.report.number "numberOfTriggeringCells").getD 0 else 0
/-- The things that enter start a report: always without numberOfTriggeringCells; with it, when the list reaches this number and had not reached it. -/
def measStartsNow (t : MeasTurn) : Bool :=
  let cells := (t.held ++ t.entering).eraseDups.length
  t.entering != [] && (measNeeds t == 0 || (t.held.length < measNeeds t && measNeeds t ≤ cells))
/-- The entry goes: its list is empty once something has left; for an event on the UE itself, its condition is left. -/
def measEnds (t : MeasTurn) : Bool := t.leaving != [] && t.after == []
/-- Fact: a report was sent before for this cell, for this measId. -/
def measReportedBefore (cell : String) : Act := configuredWith "earlier measurement report for the cell" cell
def measOnLeaving (x : RrcDeed []) (t : MeasTurn) : Bool :=
  t.leaving != [] && t.list != "poolsTriggeredList" && t.report.says "reportOnLeave" "true" && (measNeeds t == 0 || t.leaving.any fun c => x.is (measReportedBefore c))

/-! ## The lists of the entry -/

/-- Deeds on VarMeasReportList for a thing: the UE puts it in the list of what triggered; takes it from there; puts it in cellsMetLeavingCond; takes it from there. -/
def measLists := carriesOut "inclusion in the list of what triggered the event"
def measUnlists := carriesOut "removal from the list of what triggered the event"
def measStoresLeaving := carriesOut "storage in cellsMetLeavingCond"
def measClearsLeaving := carriesOut "removal from cellsMetLeavingCond"
def measLeavesWith (x : RrcDeed []) : Bool := (measTurn x).list == "cellsTriggeredList" && (measTurn x).report.has "enteringLeavingReport" && (measTurn x).leaving.contains (reconfItem x)
def measListingCases : List (Act × SiCase) :=
  [(measLists, fun x => (measTurn x).list != "" && (measTurn x).entering.contains (reconfItem x)), (measUnlists, fun x => (measTurn x).list != "" && (measTurn x).leaving.contains (reconfItem x)), (measStoresLeaving, measLeavesWith), (measClearsLeaving, measLeavesWith)]
/-- A thing enters an event when it is applicable and its filtered results have met the entering condition during timeToTrigger; a resource pool, by results without filtering. The UE then includes it in cellsTriggeredList, relaysTriggeredList, poolsTriggeredList or cli-TriggeredList of the entry, if it is not there yet.
    It takes from the list each thing whose results have met the leaving condition during timeToTrigger. For relay UEs, it does so only when no new relay UE enters by the same evaluation.
    With enteringLeavingReport, a cell that leaves is stored in cellsMetLeavingCond, and taken from there at the end of the same steps. The UE changes these lists for no other thing. With numberOfTriggeringCells, a cell that is already in the list and is included again is not judged. -/
abbrev measKeepsTriggered : Rule (RrcDeed (measListingCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measJudges x = true ∧ (x.deed.name ≠ measLists.name ∨ (measTurn (x.retag [])).held.contains (reconfItem x) = false)
  demands x := x.done = siDue x measListingCases
  respected := measAt (measEvaluates "MCG 3") (reconfOn measLists "17") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3")] [("timeToTrigger", 160)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "17" [("kind", measNear), ("pci", "17")] [("entering", 160)]]
  broken := measAt (measEvaluates "MCG 3") (reconfOn measUnlists "17") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3")] [("timeToTrigger", 160)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "17" [("kind", measNear), ("pci", "17")] [("leaving", 80)], measEntry "MCG 3" [("cellsTriggeredList", "17")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measKeepsTriggered.watch : Watch measKeepsTriggered where read := rrcDeeds (measListingCases.map (·.1))

/-- With enteringLeavingReport, the UE stores a cell that leaves in cellsMetLeavingCond before it initiates the report, and takes it from there only after; it also takes it from cellsTriggeredList before the report. -/
abbrev measLeavingInOrder : Rule (RrcDeed [measClearsLeaving, measReporting]) where
  sources := [⟨"38.331", "5.5.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measJudges x = true ∧ x.done = true ∧ (measTurn (x.retag [])).list = "cellsTriggeredList" ∧ (measTurn (x.retag [])).leaving ≠ [] ∧ measOnLeaving (x.retag []) (measTurn (x.retag [])) = true ∧ measStartsNow (measTurn (x.retag [])) = false
  demands x := if x.deed.verb = measReporting.verb then (measTurn (x.retag [])).leaving.all (fun c => x.didEarlier (reconfOn measUnlists c) && (!(measTurn (x.retag [])).report.has "enteringLeavingReport" || x.didEarlier (reconfOn measStoresLeaving c))) = true else x.didEarlier (measReports x.cause.value) = true
  respected := measAt (measEvaluates "MCG 3") (measReports "MCG 3") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("reportOnLeave", "true")], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "17" [("kind", measNear), ("pci", "17")] [("leaving", 80)], measEntry "MCG 3" [("cellsTriggeredList", "17")]] (earlier := [reconfOn measUnlists "17"])
  broken := measAt (measEvaluates "MCG 3") (reconfOn measClearsLeaving "17") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("reportOnLeave", "true"), ("enteringLeavingReport", present)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "17" [("kind", measNear), ("pci", "17")] [("leaving", 80)], measEntry "MCG 3" [("cellsTriggeredList", "17")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measLeavingInOrder.watch : Watch measLeavingInOrder where read := rrcDeeds [measClearsLeaving, measReporting]

/-! ## The entry, the timers and the report -/

/-- The cell group of the measId, and its SpCell's T312. -/
def measT312Case (x : RrcDeed []) : Bool :=
  let g := measGroup x.cause.value
  reconfTimerGroup x == g && (measTurn x).list == "cellsTriggeredList" && measNeeds (measTurn x) == 0 && (measTurn x).entering != [] && (measTurn x).report.says "useT312" "true" && reconfRuns x t310 g && !reconfRuns x t312 g && (measObjectOf x x.cause.value).get "t312" == some x.deed.value
def measT312Values : List String := ["ms0", "ms50", "ms100", "ms200", "ms300", "ms400", "ms500", "ms1000"]
def measSame (test : RrcDeed [] → Bool) : SiCase := fun x => reconfItem x == x.cause.value && test x
def measEventCases : List (Act × SiCase) :=
  [(measAddsEntry, measSame fun x => !(measTurn x).entry && (measTurn x).entering != []), (measDropsEntry, measSame fun x => measEnds (measTurn x)), (stops measPeriodic, measSame fun x => measEnds (measTurn x) && measRuns x measPeriodic x.cause.value),
   (measReporting, measSame fun x => measStartsNow (measTurn x) || measOnLeaving x (measTurn x))] ++ measT312Values.map fun v => (reconfStarts t312 v, measT312Case)
/-- When something enters an event, by the rule on the lists, and the measId has no entry in VarMeasReportList, the UE adds the entry. It initiates the measurement reporting of 5.5.5, whether the first thing enters or another one; with numberOfTriggeringCells, only when cellsTriggeredList reaches this number of cells and had not reached it before.
    For an event on cells without numberOfTriggeringCells, with useT312 true, it also starts T312 of the SpCell of the cell group, with the value of T312 of the measurement object, if T310 of this SpCell runs and T312 does not.
    When something leaves, the UE initiates the measurement reporting if reportOnLeave is true, and, with numberOfTriggeringCells, if a report was sent before for one of the cells that leave; for resource pools it does not. When nothing is left in the list, it removes the entry and stops the periodical reporting timer of the measId if it runs.
    For D1, D2, H1 and H2, which have no list, the entry is added when the UE enters and there is none, and removed when it leaves. The UE does none of these for another measId or in another case. -/
abbrev measTriggers : Rule (RrcDeed (measEventCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measJudges x
  demands x := x.done = siDue x measEventCases
  respected := measAt (measEvaluates "MCG 3") (measReports "MCG 3") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA4")] [("timeToTrigger", 40)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "18" [("kind", measNear), ("pci", "18")] [("entering", 40)], measEntry "MCG 3" [("cellsTriggeredList", "17")]]
  broken := measAt (measEvaluates "MCG 3") (measReports "MCG 3") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA4"), ("numberOfTriggeringCells", "3")] [("timeToTrigger", 40), ("numberOfTriggeringCells", 3)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "18" [("kind", measNear), ("pci", "18")] [("entering", 40)], measEntry "MCG 3" [("cellsTriggeredList", "17")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measTriggers.watch : Watch measTriggers where read := rrcDeeds (measEventCases.map (·.1))

/-! ## The first results of a measurement without an event -/

/-- Cause: the first result is there for this measId. Cause: what this report waits for is there, for the first time. -/
def measFirst (id : String) : Act := meetsInRrc "first measurement result for a measId" id
def measReady (id what : String) : Act := reconfOn (meetsInRrc "first availability of what the report of a measId waits for" id) what
def measFirstKinds : List String := ["periodical", "cli-Periodical", "rxTxPeriodical"]
/-- What a report waits for. -/
def measOfRssi := "RSSI samples of the physical layer, after the first L1 measurement duration"
def measOfDelay := "first delay result of lower layers for the DRB"
def measOfExcess := "first excess delay result of lower layers for the DRBs, by their thresholds"
def measOfSp := "quantity to report for the NR SpCell, or for the serving relay UE of a remote UE"
def measOfBest := "quantity to report for the NR SpCell, or for the serving relay UE of a remote UE, and for the strongest applicable cell or relay UE"
def measOfCbr := "quantity to report for the NR SpCell, and CBR results"
def measOfCli := "quantity to report for a CLI resource"
def measOfSftd := "SFTD of each pair of cells asked for"
def measOfDelayMax := "end of the maximal reporting delay of 38.133 for the SFTD"
/-- More than one report is asked for. -/
def measRepeats (r : RrcMessage) : Bool := r.says "reportAmount" "infinity" || (r.number "reportAmount").any (1 < ·)
def measAwaits (r o : RrcMessage) : List String :=
  if r.says "reportType" "periodical" then
    if r.says "measured" "NR sidelink" then [measOfCbr] else if r.has "measRSSI-ReportConfig" then [measOfRssi] else if r.has "ul-DelayValueConfig" then [measOfDelay] else if r.has "ul-ExcessDelayConfig" then [measOfExcess] else [if measRepeats r then measOfSp else measOfBest]
  else if r.says "reportType" "cli-Periodical" then [measOfCli]
  else if r.says "reportType" "reportSFTD" then if o.says "measObject" "measObjectNR" && r.has "drx-SFTD-NeighMeas" then [measOfSftd] else [measOfSftd, measOfDelayMax]
  else []
/-- A report that an earlier availability of this turn has already started is not started again. -/
def measReadyNow (x : RrcDeed []) : Bool := x.after (reconfOn (meetsInRrc "first availability of what the report of a measId waits for" x.cause.value) (word x.cause.about)) && (measAwaits (measReportOf x x.cause.value) (measObjectOf x x.cause.value)).contains (word x.cause.about)
/-- Causes: the UE has read SIB1, or SystemInformationBlockType1, of the cell of reportCGI; it has found that this NR cell does not transmit SIB1. Cause: lower layers say that SCells are activated. Fact: these SCells meet the measurement requirement of 38.133. -/
def measCgiOver (how id : String) : Act := reconfOn (meetsInRrc "end of the reading of the cell of reportCGI" id) how
def measCgiRead := "SIB1 acquired"
def measCgiNone := "SIB1 not transmitted"
def measCgiEnds (x : RrcDeed []) : Bool := (x.after (measCgiOver measCgiRead x.cause.value) || x.after (measCgiOver measCgiNone x.cause.value)) && (measReportOf x x.cause.value).says "reportType" "reportCGI"
def measScellActive := toldByLower "activation of SCells"
def measScellMeets := fact "with activated SCells that meet the measurement requirement of 38.133"
/-- The timer of the measId expires. -/
def measExpired (x : RrcDeed []) (timer id : String) : Bool := x.after (reconfOn (expires timer) id)
def measFirstEntry (x : RrcDeed []) (id : String) : Bool :=
  (x.after (measFirst id) && measSays (measReportOf x id) "reportType" measFirstKinds) || (x.cause.value == id && measCgiEnds x) || measExpired x t321 id || (x.after measScellActive && x.is measScellMeets && (measReportOf x id).says "reportType" measScellReport)
/-- The best cells of cellsTriggeredList are the same as in the last report: the first one with n1, or when the list has one cell; the first two with n2 and more cells. `best measured` has the cells of the list in the order of the sorting quantity, as the entry would give them now. -/
def measSameBest (x : RrcDeed []) (id : String) : Bool :=
  let r := measReportOf x id; let e := measHeld x measEntryKind id
  let now := e.all "best measured"; let last := e.all "reportedBestNeighbourCell"
  r.says "reportType" "eventTriggered" && now != [] && ((r.says "reportOnBestCellChange" "n1" && now.head? == last.head?) ||
    (r.says "reportOnBestCellChange" "n2" && now.head? == last.head? && ((e.all "cellsTriggeredList").length == 1 || (2 ≤ now.length && now[1]? == last[1]?))))
def measSentSoFar (x : RrcDeed []) (id : String) : Nat := ((measHeld x measEntryKind id).number "numberOfReportsSent").getD 0
def measMoreDue (r : RrcMessage) (sent : Nat) : Bool := r.says "reportAmount" "infinity" || (r.number "reportAmount").any (sent < ·)
/-- Deed: the periodical reporting timer starts, or starts again, with this value of reportInterval. -/
def measRestarts (interval : String) : Act := reconfStarts measPeriodic interval
def measIntervals : List String := ["ms80", "ms120", "ms160", "ms240", "ms320", "ms480", "ms640", "ms1024", "ms1280", "ms2048", "ms2560", "ms5120", "ms10240", "ms20480", "ms40960", "min1", "min6", "min12", "min30"]
def measOtherCases : List (Act × SiCase) :=
  [(measAddsEntry, fun x => measFirstEntry x (reconfItem x)),
   (measReporting, fun x => let id := reconfItem x; (x.cause.value == id && measReadyNow x) || (x.after (measFirst id) && (measReportOf x id).says "reportType" "rxTxPeriodical") || (measFirstEntry x id && !x.after (measFirst id)) || measExpired x t322 id || (measExpired x measPeriodic id && !measSameBest x id)),
   (stops t321, fun x => reconfItem x == x.cause.value && measCgiEnds x), (stops t322, fun x => reconfItem x == x.cause.value && measReadyNow x && (measReportOf x x.cause.value).says "reportType" "reportSFTD" && (measReportOf x x.cause.value).has "drx-SFTD-NeighMeas" && (measObjectOf x x.cause.value).says "measObject" "measObjectNR")] ++ measIntervals.map fun v => (measRestarts v, fun x => measExpired x measPeriodic (reconfItem x) && measSameBest x (reconfItem x) && measMoreDue (measReportOf x (reconfItem x)) (measSentSoFar x (reconfItem x) + 1) && (measReportOf x (reconfItem x)).says "reportInterval" v)
/-- The turn begins with one of the causes of this part. -/
def measOtherCause {l : List Act} (x : RrcDeed l) : Bool :=
  [measFirst "", measReady "" "", measCgiOver "" "", measScellActive].any (fun a => a.verb == x.cause.verb && a.name == x.cause.name) || [t321, t322, measPeriodic].any fun t => FiveG.NrIdle.kind x.cause == expires t
/-- Once AS security is activated, for a measId of its list:
    with the reportType periodical, cli-Periodical or rxTxPeriodical, at the first measurement result, the UE adds the entry of the measId. It initiates the reporting, for rxTxPeriodical at once, for the others as soon as what the report waits for is there. This is: with measRSSI-ReportConfig, the RSSI samples after the first L1 measurement duration; with ul-DelayValueConfig or ul-ExcessDelayConfig, the first result of lower layers for the DRB; for the NR sidelink, the quantity of the NR SpCell and the CBR results; for CLI, the quantity of one resource; otherwise the quantity of the NR SpCell, or of the serving relay UE of a remote UE, and, when reportAmount is 1, also of the strongest applicable cell or relay UE;
    with reportSFTD, it initiates it when the SFTD of each pair asked for is there, or, except with drx-SFTD-NeighMeas on an object of NR, at the end of the maximal delay of 38.133; with this field it stops T322 then. When T322 expires it initiates it too;
    with reportCGI, when it has read SIB1 or SystemInformationBlockType1 of the cell, or found that the NR cell does not transmit SIB1, it stops T321, adds the entry and initiates the reporting; when T321 expires, it does the last two;
    with reportOnScellActivation, when lower layers say that SCells are activated and these meet the requirement of 38.133, it adds the entry and initiates the reporting;
    when the periodical reporting timer expires, it initiates the reporting, except for an event with reportOnBestCellChange when the best cells of cellsTriggeredList are those of reportedBestNeighbourCell, the first with n1 or with a list of one cell, the first two with n2 and a longer list: it then restarts the timer with reportInterval if numberOfReportsSent plus one is below reportAmount.
    After these causes it takes none of these steps in another case. -/
abbrev measOtherTriggers : Rule (RrcDeed (measOtherCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asSecurityOn ∧ measOtherCause x ∧ (measLink x (reconfItem x)).isSome = true ∧ (x.deed.verb ≠ (starts "").verb ∨ x.didEarlier (measReports (reconfItem x)) = false)
  demands x := x.done = siDue x measOtherCases
  respected := measAt (measReady "MCG 3" measOfSp) (measReports "MCG 3") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("reportAmount", "infinity")]]
  broken := measAt (reconfOn (expires measPeriodic) "MCG 3") (measReports "MCG 3") [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "eventTriggered"), ("reportOnBestCellChange", "n1")], measEntry "MCG 3" [("cellsTriggeredList", "17"), ("best measured", "17"), ("reportedBestNeighbourCell", "17")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measOtherTriggers.watch : Watch measOtherTriggers where read := rrcDeeds (measOtherCases.map (·.1))

/-! ## The counter of the reports -/

/-- What the counter becomes in the turn, by this clause. -/
def measCountNow (x : RrcDeed []) (id : String) : Option Nat :=
  if measJudges x then if x.cause.value == id && measStartsNow (measTurn x) then some 0 else none
  else if measFirstEntry x id then some 0 else if measExpired x measPeriodic id && measSameBest x id then some (measSentSoFar x id + 1) else none
/-- The UE sets numberOfReportsSent of the entry to 0 each time that it starts a report because something enters an event, the first time or later, and each time that it adds an entry by the rule on the other causes. When the periodical reporting timer expires and the best cells have not changed, so that no report is sent, it adds one to it. In these turns it gives it no other value; the addition of one that a report brings is in 5.5.5.1, and is not judged here. -/
abbrev measCountsReports : Rule (RrcDeed [rcfKind measCounting]) where
  sources := [⟨"38.331", "5.5.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asSecurityOn ∧ (measJudges x ∨ measOtherCause x) ∧ (measLink x (rcfEntry x).name).isSome = true ∧ x.didEarlier (measReports (rcfEntry x).name) = false
  demands x := x.done = ((measCountNow (x.retag []) (rcfEntry x).name).isSome && measCountNow (x.retag []) (rcfEntry x).name == (rcfEntry x).number "numberOfReportsSent")
  respected := measAt (reconfOn (expires t321) "MCG 3") (measCounts "MCG 3" 0) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportCGI")]]
  broken := measAt (measFirst "MCG 3") (measCounts "MCG 3" 1) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measCountsReports.watch : Watch measCountsReports where read := rrcDeeds [rcfKind measCounting]

/-- The UE acts on its measurements in this way only once AS security is activated: before, it adds no entry to VarMeasReportList, includes nothing in the lists of an entry and initiates no measurement reporting. -/
abbrev measNothingBeforeSecurity : Rule (RrcDeed [measAddsEntry, measLists, measReporting]) where
  sources := [⟨"38.331", "5.5.4.1"⟩, ⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot asSecurityOn
  demands x := x.done = false
  respected := measAt (measEvaluates "MCG 3") (measReports "MCG 3") [] (done := false)
  broken := measAt (measFirst "MCG 3") (reconfOn measAddsEntry "MCG 3") []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNothingBeforeSecurity.watch : Watch measNothingBeforeSecurity where read := rrcDeeds [measAddsEntry, measLists, measReporting]

/-! ## The subjects -/

/-- A UE has an event A3: a first cell enters it while T310 runs, then a second one, then both leave. -/
def measEventTurns : List Event :=
  let link := [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2"]
  let report := measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventA3"), ("useT312", "true"), ("reportOnLeave", "true"), ("enteringLeavingReport", present)] [("timeToTrigger", 160)]
  let cell (pci f : String) (ms : Nat) : Act := measThing pci [("kind", measNear), ("pci", pci)] [(f, ms)]
  siCourse [siPlain (measEvaluates "MCG 3") (link ++ [report, measObject "MCG 2" [("measObject", "measObjectNR"), ("t312", "ms100")], timerRuns t310, cell "17" "entering" 200, cell "18" "entering" 40])
      [reconfOn measAddsEntry "MCG 3", measCounts "MCG 3" 0, reconfOn measLists "17", reconfOn (reconfStarts t312 "ms100") "MCG", measReports "MCG 3"] [reconfOn measLists "18", reconfOn measDropsEntry "MCG 3"] ++
    siPlain (measEvaluates "MCG 3") [measEntry "MCG 3" [("cellsTriggeredList", "17")] [("numberOfReportsSent", 4)], cell "17" "leaving" 0, cell "18" "entering" 160] [measCounts "MCG 3" 0, reconfOn measLists "18", measReports "MCG 3"] [reconfOn measUnlists "17", reconfOn measAddsEntry "MCG 3"] ++
    siPlain (measEvaluates "MCG 3") [measEntry "MCG 3" [("cellsTriggeredList", "17"), ("cellsTriggeredList", "18")], cell "17" "leaving" 200, cell "18" "leaving" 160, reconfOn (timerRuns measPeriodic) "MCG 3"]
      [reconfOn measStoresLeaving "17", reconfOn measStoresLeaving "18", reconfOn measUnlists "17", reconfOn measUnlists "18", measReports "MCG 3", reconfOn measClearsLeaving "17", reconfOn measClearsLeaving "18", reconfOn measDropsEntry "MCG 3", reconfOn (stops measPeriodic) "MCG 3"] [measCounts "MCG 3" 0],
   siPlain (measEvaluates "MCG 3") [] [] [measReports "MCG 3"]]
def measEventTurnsSubject : Subject where
  title := "How an event starts and ends its reports"
  members := [⟨measKeepsTriggered.watch⟩, ⟨measLeavingInOrder.watch⟩, ⟨measTriggers.watch⟩, ⟨measCountsReports.watch⟩, ⟨measNothingBeforeSecurity.watch⟩]
  scenario := measEventTurns
  together := Or.inr (by decide +kernel)

/-- A UE starts a periodical report with its first results; another has its best cell unchanged when the timer expires; a third stops T321 when it has read SIB1, and a fourth has T322 expire. -/
def measOtherTurns : List Event :=
  let link := [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2"]
  siCourse
  [siPlain (measFirst "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "periodical")] [("reportAmount", 1)]]) [reconfOn measAddsEntry "MCG 3", measCounts "MCG 3" 0] [measReports "MCG 3"] ++ siPlain (measReady "MCG 3" measOfBest) [] [measReports "MCG 3"],
   siPlain (reconfOn (expires measPeriodic) "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "eventTriggered"), ("reportOnBestCellChange", "n2"), ("reportAmount", "infinity"), ("reportInterval", "ms480")], measEntry "MCG 3" [("cellsTriggeredList", "17"), ("best measured", "17"), ("reportedBestNeighbourCell", "17")] [("numberOfReportsSent", 2)]])
     [measCounts "MCG 3" 3, reconfOn (measRestarts "ms480") "MCG 3"] [measReports "MCG 3"],
   siPlain (measCgiOver measCgiRead "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "reportCGI")]]) [reconfOn (stops t321) "MCG 3", reconfOn measAddsEntry "MCG 3", measCounts "MCG 3" 0, measReports "MCG 3"],
   siPlain (reconfOn (expires t322) "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "reportSFTD")]]) [measReports "MCG 3"] [reconfOn measAddsEntry "MCG 3"],
   siPlain (measFirst "MCG 3") [] [] [reconfOn measAddsEntry "MCG 3"]]
def measOtherTurnsSubject : Subject where
  title := "What starts the other measurement reports"
  members := [⟨measOtherTriggers.watch⟩, ⟨measCountsReports.watch⟩, ⟨measNothingBeforeSecurity.watch⟩]
  scenario := measOtherTurns
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
