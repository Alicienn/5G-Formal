import FiveG.Mac.Harq
import FiveG.Mac.Alignment
import FiveG.Mac.AccessSubjects

/-! Demands of the Random Access procedure (38.321 5.1.2, 5.1.2a, 5.1.4, 5.1.5), of uplink time alignment (5.2, 5.2b) and of the uplink HARQ entity (5.4.2.1) that stand beside the rules of `Selection.lean`, `Response.lean`, `Resolution.lean`, `Alignment.lean` and `Harq.lean`:
the PRACH occasions that a mask index allows, the group of preambles for the second RO type without an SBFD configuration, the PUSCH occasion and the grant of a contention-based MSGA, what a response or a PDCCH that is not the awaited one must not cause, two TAGs for a report, conditional LTM asked by upper layers, and where the timers of a PUSCH start. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## The PRACH occasions that a mask allows (5.1.2, 5.1.2a) -/

/-- The PRACH occasion selected, by its index among those of the SSB selected, as the mask index counts them (38.321 7.4), and whether it is the next available one among those allowed, or one drawn among the consecutive ones that come next. Said beside `selects prachOccasion`. -/
def occasionIndex (i : Int) (next : Bool) : Act := selects "PRACH occasion index" "" [i, if next then 1 else 0]
/-- The mask index that the PDCCH order, or the (Enhanced) LTM Cell Switch Command, gives: `orderSays orderMask n`, `orderSays switchMask n`. -/
def orderMask := "PRACH mask index"
def switchMask := "PRACH mask index in the LTM Cell Switch Command"

/-- The occasions that a mask index allows: all with 0, one alone with 1 to 8, the even ones with 9, the odd ones with 10.
From: 38.321 7.4 -/
def maskAllows (mask i : Int) : Bool := mask == 0 || (1 ≤ mask && mask ≤ 8 && i == mask) || (mask == 9 && i % 2 == 0) || (mask == 10 && i % 2 == 1)

/-- A PRACH occasion selected. `masks`: the mask indexes in force for it, none when nothing restricts it. `index`: which occasion of the SSB it is. `next`: it is the next available one that they allow.
From: 38.321 5.1.2, 38.321 5.1.2a -/
structure MaskedOccasion where
  masks : List Int
  index : Int
  next : Bool
deriving DecidableEq

/-- The mask indexes in force. 2-step: msgA-SSB-SharedRO-MaskIndex, ra-ssb-OccasionMaskIndex, ssb-SharedRO-MaskIndex. 4-step: for an SI or SIB1 request with its association period, the one configured for it; with an SSB that the PDCCH or the LTM command signalled, the one that it gives; for another SSB, ra-ssb-OccasionMaskIndex and ssb-SharedRO-MaskIndex;
for a CSI-RS without contention-free resources, ra-ssb-OccasionMaskIndex. No mask is for a set of occasions with Msg1 repetition, nor for a CSI-RS that has its own list of occasions. A reserved value says nothing. -/
def masksInForce (m : Memory) (two : Bool) (c : ResourceChoice) : List Int :=
  let set (l : List String) : List Int := l.filterMap (m.param ·)
  let shared := ["ra-ssb-OccasionMaskIndex", "ssb-SharedRO-MaskIndex"]
  let l := if two then set ("msgA-SSB-SharedRO-MaskIndex" :: shared)
    else if m.isFor forSiRequest && m.has "ra-AssociationPeriodIndex" && m.has "si-RequestPeriod" then set ["ra-ssb-OccasionMaskIndex"]
    else if m.isFor forSib1Request && m.has "sib1-RA-AssociationPeriodIndex" && m.has "sib1-RequestPeriod" then set ["sib1-RA-SSB-OccasionMaskIndex"]
    else if c.chosen.any (·.1 == csiRs) then (if c.occasionExpected.any (·.head? == some 1) then [] else set ["ra-ssb-OccasionMaskIndex"])
    else if c.occasionExpected.any fun o => o.getD 3 1 > 1 then []
    else if c.branch = .pdcch && (m.ordered orderMask).isSome then (m.ordered orderMask).toList
    else if c.branch = .ltm && (m.ordered switchMask).isSome then (m.ordered switchMask).toList
    else set shared
  l.filter fun k => 0 ≤ k && k ≤ 10

/-- What a resource selection is about: whether it is for 2-step RA type, and the steps of it. -/
def selectionSteps (s : Step) (r : List Step) : Option (Bool × List Step) :=
  let r := r.takeWhile fun x => !x.isDeed "instructs the physical layer"
  if s.isDeed "performs" "5.1.2" then some (false, r) else if s.isDeed "performs" "5.1.2a" then some (true, r) else none
def maskedOccasions (s : Step) (r : List Step) : List MaskedOccasion := match selectionSteps s r with
  | some (two, r) => match (deedsAfter r).find? fun (a, d) => d && a.verb == "selects" && a.name == "PRACH occasion index" with
    | some ({ numbers := [i, n], .. }, _) => [⟨masksInForce s.before two (choiceOf s.before two r), i, n == 1⟩]
    | _ => []
  | none => []

/-- The PRACH occasion determined is the next available one among those of the SSB that the restrictions permit: the mask index that the PDCCH order or the (Enhanced) LTM Cell Switch Command gives with its SSB, or else the one that RRC configured (ra-ssb-OccasionMaskIndex, ssb-SharedRO-MaskIndex, and for 2-step RA type msgA-SSB-SharedRO-MaskIndex too).
Where RRC configured several, the text joins them by "or", and an occasion that one of them allows is accepted. -/
abbrev occasionIsPermitted : Rule MaskedOccasion where
  sources := [⟨"38.321", "5.1.2"⟩, ⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies _ := True
  demands x := x.next = true ∧ (x.masks = [] ∨ ∃ k ∈ x.masks, maskAllows k x.index = true)
  respected := ⟨[9], 2, true⟩
  broken := ⟨[9], 3, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def occasionIsPermitted.watch : Watch occasionIsPermitted where read := look maskedOccasions

/-! ## Group A for the second RO type without SBFD configuration (5.1.2) -/

/-- A contention-based selection of 4-step RA type with RO_TYPE 2nd-RO, group B configured, the Msg3 buffer empty and no switch from 2-step RA type, when neither sbfd-RACH-SingleConfig nor sbfd-RACH-DualConfig is configured. `ccchTooBig`: the procedure is for the CCCH logical channel and the CCCH SDU with its subheader is bigger than ra-Msg3SizeGroupA. `group`: the one selected.
From: 38.321 5.1.2 -/
structure SecondRoGroup where
  ccchTooBig : Bool
  group : String
deriving DecidableEq
def secondRoGroups (s : Step) (r : List Step) : List SecondRoGroup :=
  let m := s.before
  if !s.isDeed "performs" "5.1.2" || m.word roType != some secondRo || m.has "sbfd-RACH-SingleConfig" || m.has "sbfd-RACH-SingleConfig-preambleReceivedTargetPower" || m.has "sbfd-RACH-DualConfig" || !m.has groupBConfigured || m.holds msg3Buffer
    || (m.took raType).any (·.value == twoStep) then [] else
  let c := choiceOf m false (r.takeWhile fun x => !x.isDeed "instructs the physical layer")
  if c.branch != .contentionBased then [] else
  let big : Option Bool := if !m.isFor forCcch then some false else match m.knows "CCCH SDU size plus MAC subheader", m.param "ra-Msg3SizeGroupA" with | some a, some b => some (a > b) | _, _ => none
  match big, c.groupSaid with | some b, some g => [⟨b, g⟩] | _, _ => []

/-- The comparisons of the potential Msg3 size and of the pathloss are written for 1st-RO, and for 2nd-RO with an SBFD configuration. With 2nd-RO and none, only the size of a CCCH SDU can lead to group B: if it does not, group A is selected, whatever the Msg3 size. -/
abbrev groupAWithoutSbfd : Rule SecondRoGroup where
  sources := [⟨"38.321", "5.1.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ccchTooBig = false
  demands x := x.group = groupA
  respected := ⟨false, groupA⟩
  broken := ⟨false, groupB⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupAWithoutSbfd.watch : Watch groupAWithoutSbfd where read := look secondRoGroups

/-! ## The PUSCH occasion and the grant of a contention-based MSGA (5.1.2a) -/

/-- The PUSCH occasion to which a preamble, in the PRACH occasion with this index, is mapped, as 38.213 8.1A says: a fact. The entity says which one it selects with `selects pusch validOccasion [n]`. -/
def mappedPusch (preamble occasionI n : Int) : Act := { verb := "is", name := "PUSCH occasion mapped", about := "preamble " ++ toString preamble ++ ", PRACH occasion " ++ toString occasionI, numbers := [n] }
/-- The entity determines the UL grant for the MSGA payload from the PUSCH configuration associated with this group of preambles. -/
def determinesGrant (group : String) : Act := { verb := "determines", name := "UL grant for the MSGA payload", value := group }

/-- The PUSCH occasion selected for an MSGA with a contention-based preamble. `mapped`: the one to which the preamble and the PRACH occasion selected are mapped.
From: 38.321 5.1.2a -/
structure CbraPusch where
  selected : Int
  mapped : Int
deriving DecidableEq
/-- The deeds of a selection for 2-step RA type whose preamble was drawn among the contention-based ones. -/
def cbraMsgADeeds (s : Step) (r : List Step) : Option (List Act) := match selectionSteps s r with
  | some (true, r) => let l := ((deedsAfter r).filter (·.2)).map (·.1); if l.any fun a => a.verb == "sets" && a.name == preambleIndex && a.value == cbPreamble then some l else none
  | _ => none
def firstNumber (l : List Act) (verb name : String) : Option Int := (l.find? fun a => a.verb == verb && a.name == name && a.numbers != []).bind (·.num)
def cbraPuschs (s : Step) (r : List Step) : List CbraPusch := match cbraMsgADeeds s r with
  | some l => match firstNumber l "selects" pusch, firstNumber l "sets" preambleIndex, firstNumber l "selects" "PRACH occasion index" with
    | some n, some p, some o => ((s.before.get "is" "PUSCH occasion mapped" (mappedPusch p o 0).about).bind (·.num)).toList.map (⟨n, ·⟩)
    | _, _, _ => []
  | none => []

/-- With a contention-based preamble, the PUSCH occasion of the MSGA is the one that corresponds to the preamble and to the PRACH occasion selected, as 38.213 8.1A maps them. -/
abbrev cbraPuschOccasion : Rule CbraPusch where
  sources := [⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies _ := True
  demands x := x.selected = x.mapped
  respected := ⟨7, 7⟩
  broken := ⟨6, 7⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cbraPuschOccasion.watch : Watch cbraPuschOccasion where read := look cbraPuschs

/-- The UL grant determined for the payload of an MSGA with a contention-based preamble. `group`: the group of preambles selected; `configuration`: the group whose PUSCH configuration the grant follows.
From: 38.321 5.1.2a -/
structure MsgAGrantSource where
  group : String
  configuration : String
deriving DecidableEq
def msgAGrantSources (s : Step) (r : List Step) : List MsgAGrantSource := match cbraMsgADeeds s r with
  | some l => match ((l.find? fun a => a.verb == "selects" && a.name == preambleGroup).map (·.value)).or s.before.group, l.find? (·.verb == "determines") with
    | some g, some d => [⟨g, d.value⟩]
    | _, _ => []
  | none => []

/-- With a contention-based preamble, the UL grant for the MSGA payload follows the PUSCH configuration associated with the group of preambles selected, and not that of the other group. -/
abbrev msgAGrantOfTheGroup : Rule MsgAGrantSource where
  sources := [⟨"38.321", "5.1.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies _ := True
  demands x := x.configuration = x.group
  respected := ⟨groupA, groupA⟩
  broken := ⟨groupA, groupB⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def msgAGrantOfTheGroup.watch : Watch msgAGrantOfTheGroup where read := look msgAGrantSources

/-! ## Waiting for a Random Access Response (5.1.4) -/

/-- The PDCCH that the entity monitors after a preamble whose ra-ResponseWindow it started. `wanted`: what the text has it monitor: the search space of recoverySearchSpaceId after a contention-free preamble for a beam failure recovery request, else the SpCell for the RA-RNTI. `monitored`: what it monitors.
From: 38.321 5.1.4 -/
structure WindowMonitoring where
  wanted : List String
  monitored : List String
deriving DecidableEq
/-- It is found when the course speaks of the monitoring, and also when it says nothing of it but that the entity had all the time it needs (`settles`) before anything else came. -/
def windowMonitorings (s : Step) (r : List Step) : List WindowMonitoring :=
  let over := (sameCause r).any (·.saying == .settled)
  (windowStarts s r).filterMap fun x => if !x.two && !x.ltmOrder && x.started.isSome && (over || x.saidMonitors || x.monitors != []) then some ⟨x.toMonitor, x.monitors⟩ else none

/-- While ra-ResponseWindow runs, the entity monitors the PDCCH where the answer can come: silence about it, once the entity had its time, breaks the rule like an omission that was reported. -/
abbrev monitorsInTheWindow : Rule WindowMonitoring where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies _ := True
  demands x := ∀ w ∈ x.wanted, w ∈ x.monitored
  respected := ⟨[forRaRnti], [forRaRnti]⟩
  broken := ⟨[forRecovery], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitorsInTheWindow.watch : Watch monitorsInTheWindow where read := look windowMonitorings

/-- What an entity did after a Random Access Response without any subPDU for the preamble that it transmitted: it processed a Timing Advance Command, indicated or used a UL grant, set TEMPORARY_C-RNTI.
From: 38.321 5.1.4 -/
structure ForeignResponse where
  timing : Bool
  grant : Bool
  identity : Bool
deriving DecidableEq
def foreignResponses (s : Step) (r : List Step) : List ForeignResponse := (receptions s r).filterMap fun x =>
  if x.kind = .rar && (x.matching 1).isNone && (x.matching 2).isNone then some ⟨x.processed == some true, x.grantIndicated == some true, x.tcRnti.isSome⟩ else none

/-- The contents of a MAC RAR are for the UE only when its Random Access Preamble identifier is the PREAMBLE_INDEX transmitted: of a response with no such subPDU, the entity processes neither the Timing Advance Command nor the UL grant, and takes no TEMPORARY_C-RNTI. -/
abbrev foreignResponseIsNotUsed : Rule ForeignResponse where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies _ := True
  demands x := x.timing = false ∧ x.grant = false ∧ x.identity = false
  respected := ⟨false, false, false⟩
  broken := ⟨true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreignResponseIsNotUsed.watch : Watch foreignResponseIsNotUsed where read := look foreignResponses

/-! ## A PDCCH that does not resolve the contention (5.1.5) -/

/-- A PDCCH for the C-RNTI, after a Msg3 with a C-RNTI MAC CE, that is none of those that resolve the contention: the procedure is neither for beam failure recovery nor by a PDCCH order, and the PDCCH has no UL grant for a new transmission. `stopped`: ra-ContentionResolutionTimer was stopped upon it; `discarded`: TEMPORARY_C-RNTI was discarded.
From: 38.321 5.1.5 -/
structure UnresolvedPdcch where
  stopped : Bool
  discarded : Bool
deriving DecidableEq
def unresolvedPdcchs (s : Step) (r : List Step) : List UnresolvedPdcch := (crEvents s r).filterMap fun x =>
  if x.cause = .pdcchCRnti && !x.byCRnti then some ⟨x.stopped == some true, x.tcDiscarded == some true⟩ else none

/-- Upon such a PDCCH the contention goes on: the timer is not stopped and TEMPORARY_C-RNTI is kept. -/
abbrev contentionGoesOn : Rule UnresolvedPdcch where
  sources := [⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies _ := True
  demands x := x.stopped = false ∧ x.discarded = false
  respected := ⟨false, false⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentionGoesOn.watch : Watch contentionGoesOn where read := look unresolvedPdcchs

/-! ## Time alignment (5.2, 5.2b) -/

/-- A UE Initiated Report Indication transmitted on PUCCH for a mode-B report configured for a Serving Cell. `tags`: the TAGs to which the cell belongs, each with whether its timeAlignmentTimer runs.
From: 38.321 5.2
Differs: FiveG.Mac.SdmPusch, a report on PUCCH and all the TAGs of its cell, not a PUSCH and the TAGs of its TCI states -/
structure ReportIndicated where
  tags : List (String × Bool)
deriving DecidableEq
def reportsIndicated (s : Step) (_ : List Step) : List ReportIndicated :=
  if s.isDeed "transmits" reportIndication && s.act.value == pucch then [⟨(s.before.tagsOf s.act.about).map fun t => (t, s.before.runs timeAlignmentTimer t)⟩] else []

/-- No such indication goes out for a cell that belongs to a TAG whose timeAlignmentTimer does not run: for a cell with two TAGs, both timers have to run. -/
abbrev reportNeedsEveryTag : Rule ReportIndicated where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies _ := True
  demands x := ∀ t ∈ x.tags, t.2 = true
  respected := ⟨[("TAG0", true), ("TAG1", true)]⟩
  broken := ⟨[("TAG0", true), ("TAG1", false)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportNeedsEveryTag.watch : Watch reportNeedsEveryTag where read := look reportsIndicated

/-- Upper layers indicate a conditional LTM cell switch for this CLTM candidate cell, whose event the L3 measurements satisfied. `tag`: as in `cltmSwitch`. -/
def cltmFromUpper (c : String) (tag : String := "") : Act := { fromUpper "conditional LTM cell switch" c with value := tag }
/-- All execution conditions of the CLTM candidate configuration of this cell are released; the configuration itself is not. -/
def cltmConditionsReleased := "all execution conditions of the CLTM candidate configuration released"

/-- What upper layers indicated about a CLTM candidate cell, and what the entity did and had to do. `released`: the release of all execution conditions; otherwise the conditional LTM cell switch.
From: 38.321 5.2, 38.321 5.2b -/
structure CltmIndication where
  released : Bool
  case : TaCase
deriving DecidableEq
def cltmIndications (s : Step) (r : List Step) : List CltmIndication :=
  let m := s.before; let a := s.act; let c := a.about
  if s.saying != .cause || a.verb != "is told by upper layers" then [] else
  if a.name == "conditional LTM cell switch" then
    let p := ptagOf m; let timer := if m.is (cltmTwoTags c) && a.value == "tag2" then ltmTimerTag2 else ltmTimer
    if m.runs timer c then [⟨false, taCase .cltmSwitch r [appliesTa p [] storedTa, starts timeAlignmentTimer p remaining] []⟩]
    else if m.is taMeasured then [⟨false, taCase .cltmSwitch r [appliesTa p [] measuredTa, starts timeAlignmentTimer p] [appliesTa p [] storedTa]⟩]
    else []
  else if a.name == cltmConditionsReleased then
    [⟨true, taCase .cltmRelease r ((if m.runs ltmTimer c then [stops ltmTimer c] else []) ++ (if m.runs ltmTimerTag2 c then [stops ltmTimerTag2 c] else []) ++ [releasesTa c]) []⟩]
  else []

/-- When upper layers indicate the conditional LTM cell switch, as when the entity triggers it: if the ltm-TimeAlignmentTimer of the candidate cell runs (with two TAGs, the timer of the TAG of the SSB or CSI-RS selected), the stored TA value is applied for the PTAG and its timeAlignmentTimer starts with the remaining time;
else, if the UE measured the Timing Advance, the measured one is applied and the timeAlignmentTimer starts. -/
abbrev cltmByUpperLayers : Rule CltmIndication where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.released = false ∧ x.case.said = true
  demands x := x.case.fine = true
  respected := ⟨false, goodTa .cltmSwitch [appliesTa "TAG0" [] storedTa, starts timeAlignmentTimer "TAG0" remaining]⟩
  broken := ⟨false, badTa .cltmSwitch [appliesTa "TAG0" [] storedTa, starts timeAlignmentTimer "TAG0" remaining]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmByUpperLayers.watch : Watch cltmByUpperLayers where read := look cltmIndications

/-- The release of all execution conditions of a CLTM candidate configuration has the effect of the release of the configuration: the running ltm-TimeAlignmentTimer and ltm-TimeAlignmentTimerTag2 of the cell stop, and its stored TA value is released. -/
abbrev conditionsReleaseStopsTimers : Rule CltmIndication where
  sources := [⟨"38.321", "5.2b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.released = true ∧ x.case.said = true
  demands x := x.case.fine = true
  respected := ⟨true, goodTa .cltmRelease [stops ltmTimer "Cand1", releasesTa "Cand1"]⟩
  broken := ⟨true, badTa .cltmRelease [stops ltmTimer "Cand1", releasesTa "Cand1"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionsReleaseStopsTimers.watch : Watch conditionsReleaseStopsTimers where read := look cltmIndications

theorem cltmByUpperLayers_or_conditionsReleaseStopsTimers : Apart cltmByUpperLayers conditionsReleaseStopsTimers := ⟨fun x h k => by simp_all⟩

/-! ## Where the timers of a PUSCH start (5.4.2.1) -/

/-- The point of a PUSCH transmission where a timer starts, as `starts configuredGrantTimer p point`. -/
def atFirstSymbol := "beginning of the first symbol of the PUSCH"
def atLastSymbol := "end of the last symbol of the PUSCH"

/-- A timer that a PUSCH transmission starts or restarts, and the point of the transmission where it does.
From: 38.321 5.4.2.1 -/
structure TimerPoint where
  timer : String
  point : String
deriving DecidableEq
def timerPoints (s : Step) (r : List Step) : List TimerPoint := if !(s.saying == .cause && s.act.verb == "performs a PUSCH transmission") then [] else
  (deedsAfter r).filterMap fun (a, d) => if d && a.verb == "starts" && a.value != "" && [configuredGrantTimer, cgRetxTimer, cgSdtRetxTimer, cgRrcRetxTimer].contains a.name then some ⟨a.name, a.value⟩ else none

/-- configuredGrantTimer, cg-RetransmissionTimer, cg-SDT-RetransmissionTimer and cg-RRC-RetransmissionTimer, when a PUSCH transmission starts or restarts them, start where its first symbol begins, and not at its end. -/
abbrev timersStartAtFirstSymbol : Rule TimerPoint where
  sources := [⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["HARQ entity", "MAC entity"]
  applies _ := True
  demands x := x.point = atFirstSymbol
  respected := ⟨configuredGrantTimer, atFirstSymbol⟩
  broken := ⟨configuredGrantTimer, atLastSymbol⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersStartAtFirstSymbol.watch : Watch timersStartAtFirstSymbol where read := look timerPoints

/-! ## Together -/

/-- A 4-step selection in an occasion of the second RO type, with group B configured and a mask for the even occasions; then a 2-step one. -/
def maskCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, raFor bySelf), (.fact, configured groupBConfigured), (.fact, configured "ssb-SharedRO-MaskIndex" [9]), (.fact, mappedPusch 7 4 3),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, setsTo roType secondRo), (.deed, performs "5.1.2"), (.deed, selects ssb "" [0]), (.deed, selects preambleGroup groupA), (.deed, setsIndex 5 true),
  (.deed, selects prachOccasion "" (occasionAt 0 0 2 1 0 1 0)), (.deed, occasionIndex 2 true), (.deed, performs "5.1.3"), (.deed, transmitPreamble "RO" 15 5 (-10200)),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, performs "5.1.2a"), (.deed, selects ssb "" [0]), (.deed, selects preambleGroup groupA), (.deed, setsIndex 7 true),
  (.deed, selects prachOccasion "" (occasionAt 0 0 1 1 0 4 0)), (.deed, occasionIndex 4 true), (.deed, selects pusch validOccasion [3]), (.deed, determinesGrant groupA), (.deed, deliversGrant)]

def maskSubject : Subject where
  title := "PRACH occasions that a mask allows, and the grant of a contention-based MSGA"
  members := [⟨occasionIsPermitted.watch⟩, ⟨groupAWithoutSbfd.watch⟩, ⟨cbraPuschOccasion.watch⟩, ⟨msgAGrantOfTheGroup.watch⟩, ⟨msgAGrant.watch⟩]
  scenario := maskCourse
  together := Or.inr (by decide +kernel)

/-- A response for the preamble of another UE, then the right one; and, after a Msg3 with the C-RNTI, a PDCCH without UL grant. -/
def waitingCourse : List Event := story 1 "UE MAC" (fourStepStart 3 [] [] ++ [(.deed, monitors forRaRnti),
  (.cause, pdcch raRnti "PCell" false true), (.cause, receivesPdu [2, 6, 999, 8]), (.deed, considers rarReception notSuccessful),
  (.cause, pdcch raRnti "PCell" false true), (.cause, receivesPdu [2, 5, 4660, 12]), (.deed, considers rarReception successful), (.deed, processes 12), (.deed, sets temporaryCRnti 4660), (.deed, indicates mux cRntiCe),
  (.deed, starts contentionResolutionTimer "" afterMsg3),
  (.cause, pdcch cRnti "PCell" false true), (.omission, stops contentionResolutionTimer),
  (.cause, pdcch cRnti "PCell" true), (.deed, stops contentionResolutionTimer), (.deed, considers contentionResolution successful), (.deed, discards temporaryCRnti), (.deed, considers raProcedure successfully)])

def waitingSubject : Subject where
  title := "What is not for the UE during a Random Access procedure"
  members := [⟨monitorsInTheWindow.watch⟩, ⟨foreignResponseIsNotUsed.watch⟩, ⟨contentionGoesOn.watch⟩, ⟨rarMatches.watch⟩, ⟨resolvedByCRnti.watch⟩]
  scenario := waitingCourse
  together := Or.inr (by decide +kernel)

/-- A cell with two TAGs, both aligned, sends a report indication; upper layers ask for a conditional LTM cell switch to a candidate cell whose TA value is stored, and release the conditions of another one. -/
def cltmCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, inTag "PCell" "TAG1"), (.fact, ptag "TAG0"), (.fact, ntaMaintained "TAG0"), (.fact, ntaMaintained "TAG1"),
  (.cause, receivesCe taCommand [20] "TAG0"), (.deed, appliesTa "TAG0" [20]), (.deed, starts timeAlignmentTimer "TAG0"), (.cause, receivesCe taCommand [20] "TAG1"), (.deed, appliesTa "TAG1" [20]), (.deed, starts timeAlignmentTimer "TAG1"),
  (.deed, transmits reportIndication "PCell" pucch),
  (.cause, receivesCe ltmCandidateTa [40] "Cand1"), (.deed, storesTa "Cand1" 40), (.deed, starts ltmTimer "Cand1"), (.cause, receivesCe ltmCandidateTa [50] "Cand2"), (.deed, storesTa "Cand2" 50), (.deed, starts ltmTimer "Cand2"),
  (.cause, fromUpper cltmConditionsReleased "Cand2"), (.deed, stops ltmTimer "Cand2"), (.deed, releasesTa "Cand2"),
  (.cause, cltmFromUpper "Cand1"), (.deed, appliesTa "TAG0" [] storedTa), (.deed, starts timeAlignmentTimer "TAG0" remaining)]

def cltmSubject : Subject where
  title := "Time alignment: reports with two TAGs, conditional LTM asked by upper layers"
  members := [⟨reportNeedsEveryTag.watch⟩, ⟨cltmByUpperLayers.watch⟩, ⟨conditionsReleaseStopsTimers.watch⟩, ⟨candidateTaCommand.watch⟩, ⟨taCommandCe.watch⟩, ⟨uplinkNeedsAlignment.watch⟩]
  scenario := cltmCourse
  together := Or.inr (by decide +kernel)

/-- A configured grant with both timers is transmitted. -/
def firstSymbolCourse : List Event := story 1 "UE MAC" [(.fact, macEntity), (.fact, configured configuredGrantTimer [] "CG0"), (.fact, configured cgRetxTimer [] "CG0"),
  (.cause, performed "PCell HARQ 3" configuredGrant "CG0" [newTx]), (.deed, starts configuredGrantTimer "PCell HARQ 3" atFirstSymbol), (.deed, starts cgRetxTimer "PCell HARQ 3" atFirstSymbol)]

def firstSymbolSubject : Subject where
  title := "Start of the timers of a configured grant"
  members := [⟨timersStartAtFirstSymbol.watch⟩, ⟨transmissionTimers.watch⟩]
  scenario := firstSymbolCourse
  together := Or.inr (by decide +kernel)

-- the window runs, the entity had its time, and nothing says that it monitors
example : (monitorsInTheWindow.watch.judge (story 1 "UE MAC" (fourStepStart 3 [] [] ++ [(.settled, { verb := "settles" })]))).map (·.2) = [false] := by decide +kernel
/-- A part of a bundle of a configured grant that overlaps a grant on the PDCCH, on a BWP with sTx-2Panel: ignored when the two have the same coresetPoolIndex, retransmitted when they have not. -/
def overlapWith (other : Bool) (did : List Act) : Reaction .harqGrant :=
  let c := configuredUl "PCell" "CG0" 1 10 0 0 0 [overlapsPdcch, inBundleGrant, bundleObtained]
  { m := { facts := configured "sTx-2Panel" :: if other then [Reaction.otherPoolOnly "PCell HARQ 0"] else [] }, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := c, did }
example : harqRetransmission.demands (overlapWith true [toProcess grantAndRv "PCell HARQ 0", instructsProcess retx "PCell HARQ 0"]) := by decide +kernel
example : harqRetransmission.demands (overlapWith false [ignores uplinkGrant]) := by decide +kernel
example : ¬ harqRetransmission.demands (overlapWith true [ignores uplinkGrant]) := by decide +kernel

end FiveG.Mac
