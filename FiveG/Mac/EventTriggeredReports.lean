import FiveG.Mac.SmallDataAndCellSleep

/-! L1 measurement and the event triggered L1 measurement report (38.321 5.35), and the conditional LTM (5.36).

## How a course says it

* Each ltm-CSI-ReportConfigId of the SpCell has a name, such as `"Report 1"`. Its event is the fact `eventOf id event`; its parameters are configured about it: `"hysteresis"`, `"threshold"`, `"threshold2"`, `"offset"`, `"servingSpecificOffsetS"`, and `"candidateSpecificOffset"` about the candidate cell.
* An RS has a number, its SSBRI or CRI. `rsOf cell rs`: it is configured in the LTM-CSI-ResourceConfig for this LTM candidate cell. `currentRs` is the RS of the indicated TCI state of the SpCell, `currentSsb` the SSB quasi co-located with it.
* A list of a report configuration is a set of facts `inList list id rs`; the deeds are `addsTo list id rs`, `removesFrom list id rs` and `clears list id`. The MR_LIST holds entries: `hasEntry id`.
* A condition is found fulfilled during the whole TTT for some applicable RSs: the cause `conditionHeld entering id rss`.
* `"TTT"` restarts with `resets tttWord id`. The periodical reporting timer is `reportTimer` about the report configuration. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def eventLtm2 := "eventLTM2"
def eventLtm3 := "eventLTM3"
def eventLtm4 := "eventLTM4"
def eventLtm5 := "eventLTM5"
def eventOf (id event : String) : Act := fact "configured with the event" event id
def eventIs (m : Memory) (id : String) : String := ((m.get "is" "configured with the event" id).map (·.value)).getD ""
def mrList := "MR_LIST"
def mrCounter := "MR_SENT_COUNTER"
def enteringList := "BEAM_ENTERING_LIST"
def leavingList := "BEAM_LEAVING_LIST"
def reportedList := "BEAM_REPORTED_LIST"
def tttWord := "TTT"
/-- The timer between two reports of an L1 measurement event.
Differs: FiveG.NrRrc.measPeriodic, the timer of the RRC measurement reports -/
def reportTimer := "periodical reporting timer"
def rsKey (id : String) (rs : Int) : String := id ++ " RS " ++ toString rs
def inList (list id : String) (rs : Int) : Act := { fact list id (rsKey id rs) with numbers := [rs] }
def listOf (m : Memory) (list id : String) : List Int := (m.facts.filter fun f => f.verb == "is" && f.name == list && f.value == id).flatMap (·.numbers)
def addsTo (list id : String) (rs : Int) : Act := { verb := "adds to the list", name := list, about := id, numbers := [rs] }
def removesFrom (list id : String) (rs : Int) : Act := { verb := "removes from the list", name := list, about := id, numbers := [rs] }
def hasEntry (id : String) : Act := fact "holding a measurement reporting entry in MR_LIST" "" id
def addsEntry (id : String) : Act := { verb := "adds to the list", name := mrList, about := id }
def removesEntry (id : String) : Act := { verb := "removes from the list", name := mrList, about := id }
def triggersL1 (id : String) : Act := triggersReport l1ReportWord id

/-! ## A change of the configuration (5.35.1, 5.36.1) -/

/-- Upper layers remove or modify an ltm-CSI-ReportConfig, or an ltm-CSI-ResourceConfig associated with it. -/
def reportConfigChanged (id : String) : Act := fromUpper "ltm-CSI-ReportConfig, or an ltm-CSI-ResourceConfig of it, removed or modified" id
/-- The report configuration is indicated in VarLTM-ExecutionConditionList. -/
def inExecutionConditions (id : String) : Act := fact "indicated in VarLTM-ExecutionConditionList" "" id
def eventTriggered (id : String) : Act := fact "configured for an event triggered L1 measurement report" "" id
def isConfigChange (s : Step) : Bool := s.saying == .cause && s.act == reportConfigChanged s.act.about

/-- When an ltm-CSI-ReportConfig, or an ltm-CSI-ResourceConfig associated with it, is removed or modified, the entity removes the measurement reporting entry of this configuration from MR_LIST, if included, stops its periodical reporting timer if it runs, resets its TTT and its variables (MR_SENT_COUNTER and the three beam lists), and cancels its triggered event triggered L1 measurement report, if any. -/
abbrev l1ReportConfigChanged : Rule (Answer "l1ReportConfigChanged") where
  sources := [⟨"38.321", "5.35.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (eventTriggered x.act.about) = true
  demands x := (!x.m.is (hasEntry x.act.about) || x.fulfils (removesEntry x.act.about)) = true ∧ (!x.m.runs reportTimer x.act.about || x.fulfils (stops reportTimer x.act.about)) = true
    ∧ x.meets ([tttWord, mrCounter, enteringList, leavingList, reportedList].map (resets · x.act.about)) = true ∧ (!x.m.is (pendingFact l1ReportWord x.act.about) || x.fulfils (cancelsReport l1ReportWord x.act.about)) = true
  respected := answer _ (reportConfigChanged "Report 1") [removesEntry "Report 1", stops reportTimer "Report 1", resets tttWord "Report 1", cancelsReport l1ReportWord "Report 1"] { facts := [eventTriggered "Report 1", hasEntry "Report 1", pendingFact l1ReportWord "Report 1"], timers := [(reportTimer, "Report 1")] }
  broken := answer _ (reportConfigChanged "Report 1") [removesEntry "Report 1", stops reportTimer "Report 1"] { facts := [eventTriggered "Report 1", hasEntry "Report 1", pendingFact l1ReportWord "Report 1"] } [cancelsReport l1ReportWord "Report 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ReportConfigChanged.watch : Watch l1ReportConfigChanged where read := look (answeringAll "l1ReportConfigChanged" (isConfigChange))

/-- When an ltm-CSI-ReportConfig indicated in VarLTM-ExecutionConditionList, or an ltm-CSI-ResourceConfig associated with it, is removed or modified, the entity resets the TTT of this configuration. -/
abbrev cltmConfigChanged : Rule (Answer "cltmConfigChanged") where
  sources := [⟨"38.321", "5.36.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (inExecutionConditions x.act.about) = true
  demands x := x.fulfils (resets tttWord x.act.about) = true
  respected := answer _ (reportConfigChanged "Report 7") [resets tttWord "Report 7"] { facts := [inExecutionConditions "Report 7"] }
  broken := answer _ (reportConfigChanged "Report 7") [] { facts := [inExecutionConditions "Report 7"] } [resets tttWord "Report 7"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmConfigChanged.watch : Watch cltmConfigChanged where read := look (answeringAll "cltmConfigChanged" (isConfigChange))

/-! ## The measurements (5.35.2) -/

def filteredL1 := "measured results after layer 1 filtering"
def bestBeam := "best beam of the serving cell"
def forReporting := "evaluation of the reporting criteria"
def forMeasurementReport := "measurement reporting"
def forExecution := "evaluation of the execution condition"
/-- It uses these results for a purpose; `about`: the beam of the serving cell that they come from, when they are of the serving cell. -/
def usesResults (results purpose : String) (beam : String := "") : Act := { verb := "uses the L1 measurement results", name := results, value := purpose, about := beam }
def twoTciStates := fact "with two indicated TCI states"

/-- For the evaluation of the reporting criteria and for the measurement report, and for the evaluation of the execution condition of conditional LTM, the results used are those after layer 1 filtering; and with two indicated TCI states, those of the serving cell are of its best beam, which the UE chooses. -/
abbrev l1ResultsUsed : Rule (Answer "l1ResultsUsed") where
  sources := [⟨"38.321", "5.35.2"⟩]
  strength := .must
  actors := ["MAC entity", "UE"]
  applies x := x.act.value ∈ [forReporting, forMeasurementReport, forExecution]
  demands x := x.act.name = filteredL1 ∧ (x.m.is twoTciStates = true → x.act.about ∈ ["", bestBeam])
  respected := { m := { facts := [twoTciStates] }, act := usesResults filteredL1 forReporting bestBeam, cause := { verb := "begins" } }
  broken := { m := { facts := [twoTciStates] }, act := usesResults "unfiltered results" forReporting bestBeam, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ResultsUsed.watch : Watch l1ResultsUsed where read := look (answeringAll "l1ResultsUsed" (fun s => s.isDeed "uses the L1 measurement results"))

/-! ## The events (5.35.3.2 to 5.35.3.5) -/

def enteringWord := "entering condition"
def leavingWord := "leaving condition"
def satisfied := "satisfied"
/-- The measured quantities of the serving beam (Ms) and of a beam of the LTM candidate cell `c` (Mn) are compared for the event of a report configuration. -/
def comparesBeams (id c : String) (ms mn : Int) : Act := { verb := "compares L1 measurements for the event", about := id, name := c, numbers := [ms, mn] }
/-- The entering and the leaving condition of each event; `none` when a parameter is not known. An offset that is not configured is 0. -/
def eventConditions (m : Memory) (a : Act) : Option (Bool × Bool) := match a.at 0, a.at 1, m.param "hysteresis" a.about, m.param "threshold" a.about, m.param "threshold2" a.about, m.param "offset" a.about with
  | some ms, some mn, some hys, t, t2, off =>
    let obn := (m.param "candidateSpecificOffset" (a.about ++ " " ++ a.name)).getD 0; let obs := (m.param "servingSpecificOffsetS" a.about).getD 0; let e := eventIs m a.about
    if e == eventLtm2 then t.map fun t => (ms + hys < t, ms - hys > t)
    else if e == eventLtm3 then off.map fun o => (mn + obn - hys > ms + obs + o, mn + obn + hys < ms + obs + o)
    else if e == eventLtm4 then t.map fun t => (mn + obn - hys > t, mn + obn + hys < t)
    else if e == eventLtm5 then t.bind fun t => t2.map fun t2 => (ms + hys < t && mn + obn - hys > t2, ms - hys > t || mn + obn + hys < t2)
    else none
  | _, _, _, _, _, _ => none

/-- The UE considers the entering and the leaving condition of an event satisfied exactly when their inequalities hold. Ms: the serving beam in use; Mn: a beam of the LTM candidate cell; Obn, Obs: candidateSpecificOffset and servingSpecificOffsetS; Hys: the hysteresis of the event.
LTM2: Ms + Hys < ltm2-Threshold; to leave, Ms − Hys > it. LTM3: Mn + Obn − Hys > Ms + Obs + ltm3-Offset; to leave, Mn + Obn + Hys < Ms + Obs + it. LTM4: Mn + Obn − Hys > the threshold; to leave, Mn + Obn + Hys < it.
LTM5: both Ms + Hys < ltm5-Threshold1 and Mn + Obn − Hys > ltm5-Threshold2; to leave, one at least of Ms − Hys > the first and Mn + Obn + Hys < the second. -/
abbrev ltmEventConditions : Rule (Answer "ltmEventConditions") where
  sources := [⟨"38.321", "5.35.3.2"⟩, ⟨"38.321", "5.35.3.3"⟩, ⟨"38.321", "5.35.3.4"⟩, ⟨"38.321", "5.35.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (eventConditions x.m x.act).isSome = true
  demands x := ∀ c ∈ eventConditions x.m x.act, tells x [(considers enteringWord satisfied x.act.about, c.1), (considers leavingWord satisfied x.act.about, c.2)] = true
  respected := answer _ (comparesBeams "Report 1" "Cand1" (-10000) (-9500)) [considers enteringWord satisfied "Report 1"] { facts := [eventOf "Report 1" eventLtm3, configured "hysteresis" [100] "Report 1", configured "offset" [300] "Report 1"] }
  broken := answer _ (comparesBeams "Report 1" "Cand1" (-10000) (-9700)) [considers enteringWord satisfied "Report 1"] { facts := [eventOf "Report 1" eventLtm3, configured "hysteresis" [100] "Report 1", configured "offset" [300] "Report 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmEventConditions.watch : Watch ltmEventConditions where read := look (answeringAll "ltmEventConditions" (causeIs "compares L1 measurements for the event"))

/-! ## What is measured (5.35.3.1) -/

/-- The entity goes through the report configurations of the SpCell for measurement and event triggered reports: this one. -/
def handlesReport (id : String) : Act := { verb := "handles the ltm-CSI-ReportConfigId", about := id }
/-- The associated LTM-CSI-ResourceConfig includes ltm-NZP-CSI-RS-ResourceSet. -/
def withCsiRsSet (id : String) : Act := fact "associated with an ltm-NZP-CSI-RS-ResourceSet" "" id
def currentRs (rs : Int) : Act := { fact "with this RS in the indicated TCI state of the SpCell" with numbers := [rs] }
def currentSsb (rs : Int) : Act := { fact "with this SSB quasi co-located with the RS of the indicated TCI state of the SpCell" with numbers := [rs] }
def rsOf (id c : String) (rs : Int) : Act := { fact "an RS of the LTM-CSI-ResourceConfig for the LTM candidate cell" c (rsKey id rs) with numbers := [rs] }
/-- ltm-CandidateReportConfigList is configured; the candidate cell is in it. -/
def withCandidateList (id : String) : Act := fact "configured with ltm-CandidateReportConfigList" "" id
def listedCandidate (id c : String) : Act := fact "listed in ltm-CandidateReportConfigList" id (id ++ " " ++ c)
def reportCurrentBeam (id : String) : Act := fact "configured with reportCurrentBeam" "" id
/-- The RS of the serving beam: the CSI-RS of the TCI state, or its SSB. -/
def servingRs (m : Memory) (id : String) : List Int :=
  ((m.facts.find? fun f => f.verb == "is" && f.name == (if m.is (withCsiRsSet id) then (currentRs 0).name else (currentSsb 0).name)).map (·.numbers)).getD []
/-- The RSs of the candidate cells of this report configuration, with the cell. -/
def candidateRss (m : Memory) (id : String) : List (Int × String) :=
  (m.facts.filter fun f => f.verb == "is" && f.name == (rsOf "" "" 0).name && f.about.startsWith (id ++ " RS ")).flatMap fun f => f.numbers.map (·, f.value)
def applicableRs (m : Memory) (id : String) : List Int :=
  if eventIs m id == eventLtm2 then servingRs m id
  else if [eventLtm3, eventLtm4, eventLtm5].contains (eventIs m id) then
    ((candidateRss m id).filter fun p => !m.cellIs spCell p.2 && (!m.is (withCandidateList id) || m.is (listedCandidate id p.2))).map (·.1) else []
def considersRs (id : String) (rs : Int) : Act := considers "RS" "applicable" id [rs]
def derivesL1 (id : String) (rs : Int) : Act := { verb := "derives L1 measurement results", about := id, numbers := [rs] }

/-- For each ltm-CSI-ReportConfigId of the SpCell configured for event triggered reports, the applicable RSs are: with eventLTM2, the RS of the indicated TCI state of the SpCell if the associated LTM-CSI-ResourceConfig includes ltm-NZP-CSI-RS-ResourceSet, else the SSB quasi co-located with it; with eventLTM3, eventLTM4 or eventLTM5, every RS that the LTM-CSI-ResourceConfig configures for an LTM candidate cell other than the SpCell, and, when ltm-CandidateReportConfigList is configured, listed in it. No other RS is. -/
abbrev l1ApplicableRs : Rule (Answer "l1ApplicableRs") where
  sources := [⟨"38.321", "5.35.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (eventTriggered x.act.about) = true ∧ eventIs x.m x.act.about ≠ ""
  demands x := ((applicableRs x.m x.act.about).all fun rs => !x.skips (considersRs x.act.about rs)) = true
    ∧ (x.did.all fun a => !(a.verb == "considers" && a.name == "RS" && a.about == x.act.about) || a.numbers.all (applicableRs x.m x.act.about).contains) = true
  respected := answer _ (handlesReport "Report 1") [considersRs "Report 1" 11, derivesL1 "Report 1" 11, derivesL1 "Report 1" 3] { facts := [eventTriggered "Report 1", eventOf "Report 1" eventLtm3, currentSsb 3, rsOf "Report 1" "Cand1" 11, rsOf "Report 1" "Cand2" 21, withCandidateList "Report 1", listedCandidate "Report 1" "Cand1"] }
  broken := answer _ (handlesReport "Report 1") [considersRs "Report 1" 11, considersRs "Report 1" 21] { facts := [eventTriggered "Report 1", eventOf "Report 1" eventLtm3, currentSsb 3, rsOf "Report 1" "Cand1" 11, rsOf "Report 1" "Cand2" 21, withCandidateList "Report 1", listedCandidate "Report 1" "Cand1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ApplicableRs.watch : Watch l1ApplicableRs where read := look (answeringAll "l1ApplicableRs" (causeIs "handles the ltm-CSI-ReportConfigId"))

/-- For each such report configuration, the entity derives L1 measurement results for its applicable RSs; and, with eventLTM3, eventLTM5, or eventLTM4 with reportCurrentBeam, also for the serving beam: the RS of the indicated TCI state of the SpCell when ltm-NZP-CSI-RS-ResourceSet is included, else the SSB quasi co-located with it. -/
abbrev l1ResultsDerived : Rule (Answer "l1ResultsDerived") where
  sources := [⟨"38.321", "5.35.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := eventIs x.m x.act.about ≠ ""
  demands x := x.meets ((applicableRs x.m x.act.about ++ (if [eventLtm3, eventLtm5].contains (eventIs x.m x.act.about) || (eventIs x.m x.act.about == eventLtm4 && x.m.is (reportCurrentBeam x.act.about)) then servingRs x.m x.act.about else [])).map (derivesL1 x.act.about)) = true
  respected := answer _ (handlesReport "Report 1") [derivesL1 "Report 1" 11, derivesL1 "Report 1" 3] { facts := [eventOf "Report 1" eventLtm5, currentSsb 3, rsOf "Report 1" "Cand1" 11] }
  broken := answer _ (handlesReport "Report 1") [derivesL1 "Report 1" 11] { facts := [eventOf "Report 1" eventLtm5, currentSsb 3, rsOf "Report 1" "Cand1" 11] } [derivesL1 "Report 1" 3]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ResultsDerived.watch : Watch l1ResultsDerived where read := look (answeringAll "l1ResultsDerived" (causeIs "handles the ltm-CSI-ReportConfigId"))

/-! ## The lists and the trigger (5.35.3.1) -/

def conditionHeld (which id : String) (rss : List Int) : Act := { verb := "finds a condition fulfilled during TTT", name := which, about := id, numbers := rss }
def isConditionHeld (s : Step) : Bool := causeIs "finds a condition fulfilled during TTT" s && s.before.is (eventTriggered s.act.about)
/-- The entering condition brings a new beam, in neither the entering nor the reported list; the leaving condition concerns a beam of one of them. -/
def entersAnew (m : Memory) (a : Act) : Bool := a.name == enteringWord && a.numbers.any fun rs => !(listOf m enteringList a.about).contains rs && !(listOf m reportedList a.about).contains rs
def leavesOne (m : Memory) (a : Act) : Bool := a.name == leavingWord && a.numbers.any fun rs => (listOf m enteringList a.about).contains rs || (listOf m reportedList a.about).contains rs
/-- The changes of the lists that the event asks for. -/
def listChanges (m : Memory) (a : Act) : List Act :=
  let id := a.about
  if entersAnew m a then (if m.is (hasEntry id) then [] else [addsEntry id]) ++ a.numbers.flatMap fun rs =>
    if (listOf m leavingList id).contains rs then [removesFrom leavingList id rs] ++ (if (listOf m reportedList id).contains rs then [] else [addsTo reportedList id rs])
    else if (listOf m enteringList id).contains rs then [] else [addsTo enteringList id rs]
  else if leavesOne m a then a.numbers.flatMap fun rs =>
    (if (listOf m enteringList id).contains rs then [removesFrom enteringList id rs] else []) ++ (if (listOf m reportedList id).contains rs then [removesFrom reportedList id rs, addsTo leavingList id rs] else [])
  else []
def isListChange (a : Act) : Bool := (a.verb == "adds to the list" || a.verb == "removes from the list") && [mrList, enteringList, leavingList, reportedList].contains a.name

/-- When the entering condition is fulfilled during TTT for an applicable RS that is in neither BEAM_ENTERING_LIST nor BEAM_REPORTED_LIST: an entry for the report configuration is added to MR_LIST if it has none; each RS fulfilling the condition that is not in BEAM_LEAVING_LIST is added to BEAM_ENTERING_LIST; each one that is there is removed from it and, having been removed from BEAM_REPORTED_LIST, added to it again.
Else, when the leaving condition is fulfilled during TTT for an RS of BEAM_ENTERING_LIST or BEAM_REPORTED_LIST: each such RS is removed from the first; or removed from the second and added to BEAM_LEAVING_LIST. The lists do not change otherwise. -/
abbrev l1ListsUpdated : Rule (Answer "l1ListsUpdated") where
  sources := [⟨"38.321", "5.35.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets (listChanges x.m x.act) = true ∧ (x.did.all fun a => !isListChange a || (listChanges x.m x.act).contains a || (entersAnew x.m x.act && a.name == enteringList && a.verb == "adds to the list" && x.act.numbers.any fun rs => a == addsTo enteringList x.act.about rs && !(listOf x.m leavingList x.act.about).contains rs)) = true
  respected := answer _ (conditionHeld enteringWord "Report 1" [11, 12]) [addsTo enteringList "Report 1" 11, removesFrom leavingList "Report 1" 12, addsTo reportedList "Report 1" 12, triggersL1 "Report 1"] { facts := [eventTriggered "Report 1", hasEntry "Report 1", inList leavingList "Report 1" 12] }
  broken := answer _ (conditionHeld leavingWord "Report 1" [11]) [removesFrom enteringList "Report 1" 11, addsTo leavingList "Report 1" 11] { facts := [eventTriggered "Report 1", hasEntry "Report 1", inList enteringList "Report 1" 11] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ListsUpdated.watch : Watch l1ListsUpdated where read := look (answeringAll "l1ListsUpdated" (isConditionHeld))

def reportOnLeave (id : String) : Act := fact "configured with reportOnLeave true" "" id
def l1TriggerDue (m : Memory) (a : Act) : Bool :=
  if a.verb == "expires" then a.name == reportTimer else a.verb == "finds a condition fulfilled during TTT" && m.is (eventTriggered a.about) && (entersAnew m a || (leavesOne m a && m.is (reportOnLeave a.about)))

/-- An event triggered L1 measurement report is triggered for a report configuration when the entering condition is fulfilled during TTT for an applicable RS in neither BEAM_ENTERING_LIST nor BEAM_REPORTED_LIST; when the leaving condition is, for an RS of one of them, if reportOnLeave is true; and when the periodical reporting timer of the configuration expires. It is not triggered by a condition fulfilled in other cases. -/
abbrev l1ReportTriggered : Rule (Answer "l1ReportTriggered") where
  sources := [⟨"38.321", "5.35.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.exactly (triggersL1 x.act.about) (l1TriggerDue x.m x.act) = true
  respected := answer _ (expires reportTimer "Report 1") [triggersL1 "Report 1"] { facts := [eventTriggered "Report 1"] }
  broken := answer _ (conditionHeld leavingWord "Report 1" [11]) [removesFrom enteringList "Report 1" 11, triggersL1 "Report 1"] { facts := [eventTriggered "Report 1", hasEntry "Report 1", inList enteringList "Report 1" 11] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ReportTriggered.watch : Watch l1ReportTriggered where read := look (answeringAll "l1ReportTriggered" (fun s => isConditionHeld s || (s.saying == .cause && s.act == expires reportTimer s.act.about)))

/-- Nothing else than a condition fulfilled during TTT, or the expiry of the periodical reporting timer, of the same report configuration, triggers an event triggered L1 measurement report. -/
abbrev l1ReportTriggeredOnlyThen : Rule (Answer "l1ReportTriggeredOnlyThen") where
  sources := [⟨"38.321", "5.35.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.cause.verb = "finds a condition fulfilled during TTT" ∨ x.cause = expires reportTimer x.act.about) ∧ x.cause.about = x.act.about
  respected := { m := {}, act := triggersL1 "Report 1", cause := expires reportTimer "Report 1" }
  broken := { m := {}, act := triggersL1 "Report 1", cause := noResources }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ReportTriggeredOnlyThen.watch : Watch l1ReportTriggeredOnlyThen where read := look (answeringAll "l1ReportTriggeredOnlyThen" (fun s => s.isDeed "triggers" l1ReportWord))

/-! ## The report (5.35.4) -/

def truncatedL1Report := "Truncated Event Triggered L1 Measurement Report MAC CE"
def pendingL1 (m : Memory) : List String := aboutsOf m ("pending " ++ l1ReportWord)
/-- The resources of this opportunity can take the (Truncated) report of this configuration. -/
def l1Fits (ce id : String) : Act := fitsFor ce id
def l1Room {k : String} (x : Answer k) (ce id : String) : Bool := x.act.verb != noResources.verb && x.m.is (l1Fits ce id)
/-- The MAC PDU contains the (truncated) report of this configuration, with these RSs in order. -/
def includesL1 (ce id : String) (rss : List Int := []) : Act := includesFor ce id rss
def srForL1 : Act := triggersSr l1ReportWord "" ""
/-- The grants of two reports compete: which ones go is left to the UE. -/
def oneL1 (m : Memory) : Bool := (pendingL1 m).length == 1

/-- While an L1 measurement report is triggered for a report configuration and not cancelled: its event triggered L1 measurement report MAC CE is generated if UL-SCH resources for a new transmission in the serving cell can take it with its subheader as a result of logical channel prioritization; else its truncated form, if they can take that one; else an SR for it is triggered and its periodical reporting timer stops if it runs. Only one of the three is done. With several reports pending, the UE chooses which MAC CEs go, and nothing is judged here. -/
abbrev l1ReportOrSr : Rule (Answer "l1ReportOrSr") where
  sources := [⟨"38.321", "5.35.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := oneL1 x.m = true
  demands x := ((pendingL1 x.m).all fun id => let full := l1Room x l1Report id; let short := !full && l1Room x truncatedL1Report id
    tells x [(includesL1 l1Report id, full), (includesL1 truncatedL1Report id, short), (srForL1, !full && !short)] && (full || short || !x.m.runs reportTimer id || x.fulfils (stops reportTimer id))) = true
  respected := answer _ (noResources) [srForL1, stops reportTimer "Report 1"] { facts := [pendingFact l1ReportWord "Report 1"], timers := [(reportTimer, "Report 1")] }
  broken := answer _ (newTxOn "PCell") [includesL1 truncatedL1Report "Report 1"] { facts := [pendingFact l1ReportWord "Report 1", l1Fits l1Report "Report 1", l1Fits truncatedL1Report "Report 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ReportOrSr.watch : Watch l1ReportOrSr where read := look (answeringAll "l1ReportOrSr" (isUlOpportunity))

/-- A report of this configuration was triggered by something else than the expiry of the periodical reporting timer or a leaving condition, and is not cancelled. -/
def triggeredByEntry (id : String) : Act := fact "with a pending L1 measurement report triggered by an entering condition" "" id
/-- What follows the generation of a full report: the count and the timer, when reportAmount is configured. -/
def l1CountAfter (m : Memory) (id : String) : Option Int := if m.is (triggeredByEntry id) then some 1 else (m.number mrCounter id).map (· + 1)
/-- The last value given to the counter. -/
def lastGiven {k : String} (x : Answer k) (var about : String) : Option Int := (x.did.reverse.find? fun a => a.verb == "sets" && a.name == var && a.about == about).bind (·.num)
def isL1Generated (s : Step) : Bool := s.isDeed "includes in the MAC PDU" l1Report

/-- When the (not truncated) report of a configuration is generated and reportAmount is configured: MR_SENT_COUNTER restarts from 0 if a pending report was triggered otherwise than by the expiry of the periodical reporting timer or by a leaving condition; it then grows by 1; the periodical reporting timer stops if it runs, and starts again with reportInterval if the counter is below reportAmount, and only then. -/
abbrev l1ReportCounted : Rule (Answer "l1ReportCounted") where
  sources := [⟨"38.321", "5.35.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.param "reportAmount" x.act.about).isSome = true ∧ (l1CountAfter x.m x.act.about).isSome = true
  demands x := ∀ n ∈ l1CountAfter x.m x.act.about, ∀ most ∈ x.m.param "reportAmount" x.act.about, (lastGiven x mrCounter x.act.about).all (· == n) = true ∧ x.skips { verb := "sets", name := mrCounter, about := x.act.about } = false
    ∧ (!x.m.runs reportTimer x.act.about || n < most || x.fulfils (stops reportTimer x.act.about)) = true ∧ x.exactly (starts reportTimer x.act.about) (n < most) = true
  respected := { m := { facts := [configured "reportAmount" [4] "Report 1", triggeredByEntry "Report 1", hasEntry "Report 1", inList enteringList "Report 1" 11] }, act := includesL1 l1Report "Report 1", cause := newTxOn "PCell", did := [sets mrCounter 0 "Report 1", sets mrCounter 1 "Report 1", starts reportTimer "Report 1", addsTo reportedList "Report 1" 11, clears enteringList "Report 1", clears leavingList "Report 1", cancelsReport l1ReportWord "Report 1"] }
  broken := { m := { facts := [configured "reportAmount" [4] "Report 1"], values := [sets mrCounter 3 "Report 1"] }, act := includesL1 l1Report "Report 1", cause := newTxOn "PCell", did := [sets mrCounter 4 "Report 1", starts reportTimer "Report 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ReportCounted.watch : Watch l1ReportCounted where read := look (answeringAll "l1ReportCounted" (isL1Generated))

/-- When the (not truncated) report of a configuration is generated, the SSBRIs or CRIs of its BEAM_ENTERING_LIST go to its BEAM_REPORTED_LIST, its BEAM_ENTERING_LIST and BEAM_LEAVING_LIST are cleared, and the triggered report is cancelled. If its BEAM_REPORTED_LIST is then empty, and only then, its entry is removed from MR_LIST and its periodical reporting timer stops if it runs. -/
abbrev l1ReportListsAfter : Rule (Answer "l1ReportListsAfter") where
  sources := [⟨"38.321", "5.35.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let id := x.act.about; let entering := listOf x.m enteringList id; let empty := (entering ++ listOf x.m reportedList id).isEmpty
    x.meets (entering.map (addsTo reportedList id) ++ [clears enteringList id, clears leavingList id, cancelsReport l1ReportWord id]) && x.exactly (removesEntry id) empty && (!empty || !x.m.runs reportTimer id || x.fulfils (stops reportTimer id))) = true
  respected := { m := { facts := [hasEntry "Report 1", inList leavingList "Report 1" 11], timers := [(reportTimer, "Report 1")] }, act := includesL1 l1Report "Report 1", cause := newTxOn "PCell", did := [clears enteringList "Report 1", clears leavingList "Report 1", removesEntry "Report 1", stops reportTimer "Report 1", cancelsReport l1ReportWord "Report 1"] }
  broken := { m := { facts := [hasEntry "Report 1", inList reportedList "Report 1" 11] }, act := includesL1 l1Report "Report 1", cause := newTxOn "PCell", did := [clears enteringList "Report 1", clears leavingList "Report 1", removesEntry "Report 1", cancelsReport l1ReportWord "Report 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ReportListsAfter.watch : Watch l1ReportListsAfter where read := look (answeringAll "l1ReportListsAfter" (isL1Generated))

/-- The class of an RS for a truncated report: in the entering, the leaving, the reported list, or in none. -/
def beamClass (m : Memory) (id : String) (rs : Int) : Nat := if (listOf m enteringList id).contains rs then 0 else if (listOf m leavingList id).contains rs then 1 else if (listOf m reportedList id).contains rs then 2 else 3
def risingClasses : List Nat → Bool
  | a :: b :: l => a ≤ b && risingClasses (b :: l)
  | _ => true

/-- The RSs of a truncated report are chosen by decreasing priority of their kind: those of BEAM_ENTERING_LIST, then of BEAM_LEAVING_LIST, then of BEAM_REPORTED_LIST, then the others. An RS of one kind is there only when all those of the kinds before it are. -/
abbrev l1TruncatedChoice : Rule (Answer "l1TruncatedChoice") where
  sources := [⟨"38.321", "5.35.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := risingClasses (x.act.numbers.map (beamClass x.m x.act.about)) = true ∧ ([enteringList, leavingList, reportedList].all fun l => (listOf x.m l x.act.about).all fun rs => x.act.numbers.contains rs || x.act.numbers.all fun r => beamClass x.m x.act.about r ≤ beamClass x.m x.act.about rs) = true
  respected := { m := { facts := [inList enteringList "Report 1" 11, inList enteringList "Report 1" 13, inList leavingList "Report 1" 12] }, act := includesL1 truncatedL1Report "Report 1" [11, 13], cause := newTxOn "PCell" }
  broken := { m := { facts := [inList enteringList "Report 1" 11, inList enteringList "Report 1" 13, inList leavingList "Report 1" 12] }, act := includesL1 truncatedL1Report "Report 1" [11, 12], cause := newTxOn "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1TruncatedChoice.watch : Watch l1TruncatedChoice where read := look (answeringAll "l1TruncatedChoice" (fun s => s.isDeed "includes in the MAC PDU" truncatedL1Report && s.act.numbers != []))

/-! ## Conditional LTM: evaluation (5.36.2) -/

/-- An entry of VarLTM-ExecutionConditionList with l1-Conditions: the candidate (its ltm-CandidateId) and the report configuration. -/
def l1ConditionEntry (candidate : Int) (id : String) : Act := { fact "an entry of VarLTM-ExecutionConditionList with l1-Conditions" id (toString candidate) with numbers := [candidate] }
def evaluateCltm : Act := fromUpper "evaluation of the LTM cell switch conditions based on L1 measurements"
def l1Entries (m : Memory) : List (Int × String) := (m.facts.filter fun f => f.verb == "is" && f.name == (l1ConditionEntry 0 "").name).flatMap fun f => f.numbers.map (·, f.value)
def candidateName (n : Int) : String := "LTM candidate " ++ toString n

/-- When upper layers ask for the evaluation of the LTM cell switch conditions based on L1 measurements, for each entry of VarLTM-ExecutionConditionList with l1-Conditions, the RSs of its LTM candidate cell in the LTM-CSI-ResourceConfig of its report configuration are applicable, and L1 measurement results are derived for them (5.35.2). -/
abbrev cltmEvaluated : Rule (Answer "cltmEvaluated") where
  sources := [⟨"38.321", "5.36.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := l1Entries x.m ≠ []
  demands x := ((l1Entries x.m).all fun e => (candidateRss x.m e.2).all fun p => p.2 != candidateName e.1 || x.meets [considersRs e.2 p.1, derivesL1 e.2 p.1]) = true
  respected := answer _ (evaluateCltm) [considersRs "Report 7" 11, derivesL1 "Report 7" 11] { facts := [l1ConditionEntry 2 "Report 7", rsOf "Report 7" "LTM candidate 2" 11] }
  broken := answer _ (evaluateCltm) [considersRs "Report 7" 11] { facts := [l1ConditionEntry 2 "Report 7", rsOf "Report 7" "LTM candidate 2" 11] } [derivesL1 "Report 7" 11]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmEvaluated.watch : Watch cltmEvaluated where read := look (answeringAll "cltmEvaluated" (fun s => s.saying == .cause && s.act == evaluateCltm))

def eventFulfilled := "event for conditional LTM"
def executesCltm (candidate : Int) : Act := { performs "5.36.3" with numbers := [candidate] }
/-- The entries whose entering condition is fulfilled at this event. -/
def fulfilledEntries (m : Memory) (a : Act) : List Int := if a.name == enteringWord && a.numbers != [] then ((l1Entries m).filter fun e => e.2 == a.about).map (·.1) else []

def cltmTriggeredWord := "LTM cell switch procedure triggered by a conditional LTM event"

/-- When the entering condition of the event of a report configuration in an entry of VarLTM-ExecutionConditionList with l1-Conditions is fulfilled for TTT for an applicable RS, the event is considered fulfilled for the ltm-CandidateId of the entry and the execution of 5.36.3 is performed for that LTM candidate configuration; for one only when several entries are fulfilled. It is not performed for a candidate whose event is not fulfilled. -/
abbrev cltmFulfilled : Rule (Answer "cltmFulfilled") where
  sources := [⟨"38.321", "5.36.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.is (inExecutionConditions x.act.about) || fulfilledEntries x.m x.act != []) = true
  demands x := (let l := fulfilledEntries x.m x.act; (l.isEmpty || l.any fun n => !x.skips (executesCltm n) && !x.skips (considers eventFulfilled "fulfilled" (candidateName n)))
    && (x.did.filter fun a => a.verb == "performs" && a.name == "5.36.3").length ≤ 1 && x.did.all fun a => !(a.verb == "performs" && a.name == "5.36.3") || a.numbers.all l.contains) = true
  respected := answer _ (conditionHeld enteringWord "Report 7" [11]) [considers eventFulfilled "fulfilled" "LTM candidate 2", executesCltm 2, indicates upper cltmTriggeredWord "" [1]] { facts := [inExecutionConditions "Report 7", l1ConditionEntry 2 "Report 7"] }
  broken := answer _ (conditionHeld leavingWord "Report 7" [11]) [executesCltm 2] { facts := [inExecutionConditions "Report 7", l1ConditionEntry 2 "Report 7"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmFulfilled.watch : Watch cltmFulfilled where read := look (answeringAll "cltmFulfilled" (causeIs "finds a condition fulfilled during TTT"))

/-! ## Conditional LTM: execution (5.36.3)

The event is satisfied by L1 measurements: `cltmByL1`; or upper layers indicate that L3 measurements satisfy it: `cltmByL3`. The reset of 5.12 that upper layers ask for the execution is the deed `performs "5.12"` while `cltmCommanded target` holds, `target` the CLTM target cell. What decides of the switch is a set of facts about the target. -/

def cltmByL1 := fact "moved to conditional LTM by L1 measurements"
def cltmByL3 := fact "moved to conditional LTM by L3 measurements"

/-- When the event for conditional LTM is satisfied by L1 measurements, the entity indicates to upper layers that the event is triggered, with the Target Configuration ID, which is the ltm-CandidateId minus 1. -/
abbrev cltmToldToUpper : Rule (Answer "cltmToldToUpper") where
  sources := [⟨"38.321", "5.36.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.num.isSome = true
  demands x := ∀ n ∈ x.act.num, x.does (indicates upper cltmTriggeredWord "" [n - 1]) = true
  respected := { m := { facts := [cltmByL1] }, act := executesCltm 2, cause := conditionHeld enteringWord "Report 7" [11], did := [indicates upper cltmTriggeredWord "" [1]] }
  broken := { m := { facts := [cltmByL1] }, act := executesCltm 2, cause := conditionHeld enteringWord "Report 7" [11], did := [indicates upper cltmTriggeredWord "" [2]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmToldToUpper.watch : Watch cltmToldToUpper where read := look (answeringAll "cltmToldToUpper" (fun s => s.isDeed "performs" "5.36.3"))

def cltmCommanded (target : String) : Act := fact "asked by upper layers to reset MAC for a conditional LTM cell switch" target
def cltmTarget (m : Memory) : String := ((m.get "is" "asked by upper layers to reset MAC for a conditional LTM cell switch").map (·.value)).getD ""
def cgLtmConfiguration := "cg-LTM-Configuration"
/-- The ltm-TimeAlignmentTimer of the target runs in the first available CG occasion that counts: for a target with two TAGs, the timer of the TAG of the TCI state of the SSB or CSI-RS. -/
def cltmTimerRuns (target : String) : Act := fact "with ltm-TimeAlignmentTimer running in the first CG occasion of the SSB or CSI-RS of the conditional LTM" "" target
/-- The measured Timing Advance is valid in that occasion. -/
def cltmMeasuredTaValid (target : String) : Act := fact "with a measured Timing Advance valid in the first CG occasion of the SSB or CSI-RS of the conditional LTM" "" target
/-- An SSB of the target associated with the configured grant has its SS-RSRP above cg-RRC-RSRP-ThresholdSSB. -/
def cltmSsbAbove (target : String) : Act := fact "with an SSB of the CG above cg-RRC-RSRP-ThresholdSSB" "" target
def rachLessCltm := "RACH-less CLTM cell switch"
/-- How the switch goes on: RACH-less with the stored or with the measured Timing Advance, RACH-based, and whether the text asks for a Random Access procedure then.
From: 38.321 5.36.3 -/
inductive CltmPath where
  | stored
  | measured
  | rachBased
  | randomAccess
deriving DecidableEq
def cltmPath (m : Memory) : CltmPath :=
  let t := cltmTarget m; let cg := m.has cgLtmConfiguration t; let measured := m.has measuresTa && m.is taMeasured
  if m.is cltmByL1 then (if cg && m.is (cltmTimerRuns t) then .stored else if cg && measured && m.is (cltmMeasuredTaValid t) then .measured else .randomAccess)
  else if cg && m.is (cltmSsbAbove t) then (if m.is (cltmTimerRuns t) then .stored else .rachBased)
  else if cg && measured then (if m.is (cltmMeasuredTaValid t) then .measured else .rachBased) else .randomAccess
def isCltmReset (s : Step) : Bool := deedIs "performs" "5.12" s && cltmTarget s.before != "" && (s.before.is cltmByL1 || s.before.is cltmByL3)
def cltmExecution (did : List Act) (facts : List Act) (omitted : List Act := []) : Answer "cltmExecuted" :=
  { m := { facts := [cell spCell "Cand1", cltmCommanded "Cand1"] ++ facts }, act := performs "5.12", cause := fromUpper "reset of the MAC entity", did, omitted }

/-- After the MAC reset that upper layers ask for the execution of a conditional LTM cell switch, when cg-LTM-Configuration is configured for the target cell:
with the event satisfied by L1 measurements, if ltm-TimeAlignmentTimer (for a target with two TAGs, the timer of the TAG of the TCI state associated with the SSB or CSI-RS) runs in the first available CG occasion of an SSB or CSI-RS that satisfied the event, this one is selected, the stored Timing Advance Command is processed and the RACH-less CLTM cell switch is ongoing; else, with UE-based measurement and a measured Timing Advance valid in that occasion, the same with the measured one.
With the event satisfied by L3 measurements, if an SSB associated with the CG is above cg-RRC-RSRP-ThresholdSSB, such SSBs are selected, and the switch is RACH-less with the stored command if the timer runs in the first available CG occasion of one of them, else RACH-based; otherwise, with a measured Timing Advance, it is RACH-less with this one if it is valid in such an occasion, else RACH-based.
In all other cases, a Random Access procedure is initiated on the SpCell and the RACH-based CLTM cell switch is ongoing. One kind of switch is ongoing, never both. -/
abbrev cltmExecuted : Rule (Answer "cltmExecuted") where
  sources := [⟨"38.321", "5.36.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := cltmPath x.m; let less := p == .stored || p == .measured
    tells x [(considers rachLessCltm ongoingVerdict, less), (considers rachBasedCltm ongoingVerdict, !less), (processesTa storedTa, p == .stored), (processesTa measuredTa, p == .measured)]
    && (!less || !x.omitted.any fun a => a.verb == "selects" && (a.name == ssb || a.name == csiRs)) && (p != .randomAccess || !x.skips (initiates (spCellName x.m))) && (!less || !x.does (initiates (spCellName x.m)))) = true
  respected := cltmExecution [selects ssb "" [3], processesTa storedTa, considers rachLessCltm ongoingVerdict] [cltmByL1, configured cgLtmConfiguration [] "Cand1", cltmTimerRuns "Cand1"]
  broken := cltmExecution [selects ssb "" [3], processesTa storedTa, considers rachLessCltm ongoingVerdict] [cltmByL1, configured cgLtmConfiguration [] "Cand1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmExecuted.watch : Watch cltmExecuted where read := look (answeringAll "cltmExecuted" (isCltmReset))


/-- After that MAC reset, the entity acquires from upper layers the Target Configuration ID of the events satisfied by L3 measurements, if any. -/
abbrev cltmTargetAcquired : Rule (Answer "cltmTargetAcquired") where
  sources := [⟨"38.321", "5.36.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is cltmByL3 = true
  demands x := x.fulfils (obtains upper ltmTarget) = true
  respected := { m := { facts := [cell spCell "Cand1", cltmCommanded "Cand1", cltmByL3] }, act := performs "5.12", cause := fromUpper "reset of the MAC entity", did := [obtains upper ltmTarget, initiates "Cand1", considers rachBasedCltm ongoingVerdict] }
  broken := { m := { facts := [cell spCell "Cand1", cltmCommanded "Cand1", cltmByL3] }, act := performs "5.12", cause := fromUpper "reset of the MAC entity", omitted := [obtains upper ltmTarget] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmTargetAcquired.watch : Watch cltmTargetAcquired where read := look (answeringAll "cltmTargetAcquired" (isCltmReset))

def validGrantSelected := "valid configured uplink grant for the RACH-less CLTM cell switch"

/-- When the RACH-less CLTM cell switch becomes ongoing, the entity attempts to select a configured uplink grant (5.8.2). -/
abbrev cltmRachLessTransmission : Rule (Answer "cltmRachLessTransmission") where
  sources := [⟨"38.321", "5.36.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils (performs "5.8.2") = true
  respected := { m := {}, act := considers rachLessCltm ongoingVerdict, cause := fromUpper "reset of the MAC entity", did := [performs "5.8.2"] }
  broken := { m := {}, act := considers rachLessCltm ongoingVerdict, cause := fromUpper "reset of the MAC entity", omitted := [performs "5.8.2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmRachLessTransmission.watch : Watch cltmRachLessTransmission where read := look (answeringAll "cltmRachLessTransmission" (fun s => s.isDeed "considers" rachLessCltm && s.act.value == ongoingVerdict))

/-- When a valid configured uplink grant is selected for the RACH-less CLTM cell switch, the entity performs the uplink transmission in the available CG occasion (5.8.2) and monitors the PDCCH as 5.7 and TS 38.213 say. -/
abbrev cltmGrantUsed : Rule (Answer "cltmGrantUsed") where
  sources := [⟨"38.321", "5.36.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.did.any fun a => a.verb == "transmits" && a.name == pusch) = true ∧ (x.did.any fun a => a.verb == "monitors" && a.name.startsWith "PDCCH") = true
  respected := { m := {}, act := selects validGrantSelected "CG0", cause := grantComes "CG0", did := [transmits pusch "Cand1", monitors forPdcch "Cand1"] }
  broken := { m := {}, act := selects validGrantSelected "CG0", cause := grantComes "CG0", did := [transmits pusch "Cand1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmGrantUsed.watch : Watch cltmGrantUsed where read := look (answeringAll "cltmGrantUsed" (fun s => s.isDeed "selects" validGrantSelected))

def l1MeasurementSubject : Subject where
  title := "L1 measurements, their events and the lists of beams"
  members := [⟨l1ReportConfigChanged.watch⟩, ⟨cltmConfigChanged.watch⟩, ⟨l1ResultsUsed.watch⟩, ⟨ltmEventConditions.watch⟩, ⟨l1ApplicableRs.watch⟩, ⟨l1ResultsDerived.watch⟩, ⟨l1ListsUpdated.watch⟩, ⟨l1ReportTriggered.watch⟩, ⟨l1ReportTriggeredOnlyThen.watch⟩]
  scenario := exhibit 1 l1ReportConfigChanged.respected ++ exhibit 2 cltmConfigChanged.respected ++ exhibit 3 l1ResultsUsed.respected .deed ++ exhibit 4 ltmEventConditions.respected ++ exhibit 5 l1ApplicableRs.respected ++ exhibit 6 l1ResultsDerived.respected ++ exhibit 7 l1ListsUpdated.respected ++ exhibit 8 l1ReportTriggered.respected ++ exhibit 9 l1ReportTriggeredOnlyThen.respected .deed
  together := Or.inr (by decide +kernel)

def l1ReportSubject : Subject where
  title := "The event triggered L1 measurement report"
  members := [⟨l1ReportOrSr.watch⟩, ⟨l1ReportCounted.watch⟩, ⟨l1ReportListsAfter.watch⟩, ⟨l1TruncatedChoice.watch⟩]
  scenario := exhibit 1 l1ReportOrSr.respected ++ exhibit 2 l1ReportCounted.respected .deed ++ exhibit 3 l1ReportListsAfter.respected .deed ++ exhibit 4 l1TruncatedChoice.respected .deed
  together := Or.inr (by decide +kernel)

def cltmExecutionSubject : Subject where
  title := "Conditional LTM"
  members := [⟨cltmEvaluated.watch⟩, ⟨cltmFulfilled.watch⟩, ⟨cltmToldToUpper.watch⟩, ⟨cltmExecuted.watch⟩, ⟨cltmTargetAcquired.watch⟩, ⟨cltmRachLessTransmission.watch⟩, ⟨cltmGrantUsed.watch⟩]
  scenario := exhibit 1 cltmEvaluated.respected ++ exhibit 2 cltmFulfilled.respected ++ exhibit 3 cltmToldToUpper.respected .deed ++ exhibit 4 cltmExecuted.respected .deed ++ exhibit 5 cltmTargetAcquired.respected .deed ++ exhibit 6 cltmRachLessTransmission.respected .deed ++ exhibit 7 cltmGrantUsed.respected .deed
  together := Or.inr (by decide +kernel)

end FiveG.Mac
