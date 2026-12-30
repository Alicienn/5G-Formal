import FiveG.Mac.Resolution

/-! The maintenance of uplink time alignment (38.321 5.2), of UL synchronization (5.2a), and of UL synchronization for CLTM candidate cells (5.2b). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Names -/

/-- The entity applies a Timing Advance Command for a TAG: `appliesTa tag tac`; `appliesTa tag [] measuredTa` for the measured Timing Advance, `appliesTa tag [] storedTa` for the stored TA value of a CLTM candidate cell. -/
def appliesTa (tag : String) (values : List Int := []) (what : String := "") : Act := { verb := "applies the Timing Advance Command", about := tag, value := what, numbers := values }
def measuredTa := "measured Timing Advance"
def storedTa := "stored TA value"
/-- A timer started with the length of the remaining time of the ltm-TimeAlignmentTimer: `starts timeAlignmentTimer tag remaining`. -/
def remaining := "with the remaining time of the ltm-TimeAlignmentTimer"
/-- What the entity asks RRC, as `indicates rrc what cells`. -/
def releasePucch := "release PUCCH"
def releaseSrs := "release SRS"
def releasePosSrs := "release Positioning SRS for RRC_INACTIVE configurations"
/-- What it clears. -/
def assignmentsAndGrants := "configured downlink assignments and configured uplink grants"
def spCsiPusch := "PUSCH resource for semi-persistent CSI reporting"
def configuredUplinkGrants := "configured uplink grants"
def cgType1OfReport := "configured grant Type 1 of a CSI-ReportConfig for mode-B reporting"
def assignmentsOfTag := "configured downlink assignments whose PUCCH TCI states are of the TAG"
def grantsOfTag := "configured uplink grants whose TCI states are of the TAG"
def spCsiOfTag := "PUSCH resources for semi-persistent CSI reporting whose TCI states are of the TAG"
/-- Other words of 5.2 and 5.2a. -/
def allRunningTats := "all running timeAlignmentTimers"
def rachBasedCltm := "RACH-based CLTM cell switch"
def cgSdtProcedure := "CG-SDT procedure"
def terminated := "terminated"
def ongoingVerdict := "ongoing"
def cgSdtExpiry := "expiry of cg-SDT-TimeAlignmentTimer"
def differentialKoffset := "Differential Koffset"
/-- A PDCCH addressed to the C-RNTI came after the initial transmission of the CG-SDT with CCCH message. -/
def cgSdtAnswered := fact "PDCCH for the C-RNTI after the initial CG-SDT transmission"
/-- A CSI-ReportConfig for mode-B UE-initiated reporting of this SCell had its PUCCH resource released and indicates a configured grant Type 1 that no other one indicates. -/
def reportGrantAlone (c : String) : Act := fact "mode-B report with a configured grant Type 1 of its own" "" c

def Act.like (p a : Act) : Bool := p.verb == a.verb && p.name == a.name && p.about == a.about && (p.value == "" || p.value == a.value) && (p.numbers == [] || p.numbers == a.numbers)

/-! ## One situation of time alignment -/

/-- What the entity received or found, and what follows.
From: 38.321 5.2, 38.321 5.2a, 38.321 5.2b -/
inductive TaKind where
  | macCe
  | inResponseTwoTags
  | inResponseOneTag
  | afterContention
  | absolute
  | rachLess
  | upperTimer
  | ltmSwitch
  | cltmSwitch
  | ptagExpiry
  | sCellExpiry
  | tagExpiry
  | posSrsExpiry
  | cgSdtExpiry
  | timingDifference
  | ulSync
  | ulSyncLoss
  | candidateTa
  | cltmRelease
deriving DecidableEq

/-- One situation: its kind, what the entity did and omitted after it, and what the text asks there: `need` the deeds asked (outputs among them, `outputs`, must be written; the other ones must not be omitted), `forbid` the deeds it must not do.
From: 38.321 5.2, 38.321 5.2a, 38.321 5.2b -/
structure TaCase where
  kind : TaKind
  did : List Act := []
  omitted : List Act := []
  need : List Act := []
  outputs : List Act := []
  forbid : List Act := []
deriving DecidableEq

def TaCase.fine (x : TaCase) : Bool :=
  x.outputs.all (fun p => x.did.any p.like) && x.need.all (fun p => !x.omitted.any p.like) && x.forbid.all (fun p => !x.did.any p.like)
/-- Something was said of what the text asks. -/
def TaCase.said (x : TaCase) : Bool :=
  x.outputs != [] || (x.need ++ x.forbid).any fun p => x.did.any p.like || x.omitted.any p.like

def isOutput (a : Act) : Bool := a.verb == "indicates" || a.verb == "instructs the physical layer" || a.verb == "transmits"

def taCase (kind : TaKind) (r : List Step) (need forbid : List Act) : TaCase :=
  let r := sameCause r
  { kind, did := (r.filter (·.saying == .deed)).map (·.act), omitted := (r.filter (·.saying == .omission)).map (·.act), need := need.filter (!isOutput ·), outputs := need.filter isOutput, forbid }

/-- The timer that a Timing Advance Command restarts when positioning SRS runs in RRC_INACTIVE: inactivePosSRS-ValidityAreaTAT with an SRS positioning validity area, inactivePosSRS-TimeAlignmentTimer otherwise. -/
def posSrsTimerOf (m : Memory) : String := if m.is srsValidityArea then posSrsAreaTimer else posSrsTimer
/-- All the TAGs that the entity knows: those of its cells, its PTAGs, and this one. -/
def allTags (m : Memory) (tag : String) : List String :=
  (tag :: (m.facts.filterMap fun f => if f.verb == "is" && f.name == "in the TAG" then some f.value else if f.verb == "is" && f.name == "a PTAG" then some f.about else none)).eraseDups
def ptagOf (m : Memory) : String := ((m.facts.filter fun f => f.verb == "is" && f.name == "a PTAG").map (·.about)).headD ""

/-- The deeds asked by a Timing Advance Command for a TAG with NTA maintained: applying it, restarting the positioning SRS timer when that transmission runs, and the cg-SDT-TimeAlignmentTimer during CG-SDT or else the timeAlignmentTimer. -/
def commandDeeds (m : Memory) (tag : String) (tac : List Int) : List Act :=
  appliesTa tag tac :: (if m.is posSrsOngoing then [starts (posSrsTimerOf m) tag] else []) ++ [if m.is cgSdtOngoing then starts cgSdtTimer tag else starts timeAlignmentTimer tag]

def taCases (s : Step) (r : List Step) : List TaCase :=
  let m := s.before; let a := s.act
  if s.saying == .cause && a.verb == "receives the MAC CE" && a.name == taCommand then
    [if m.is (ntaMaintained a.about) then taCase .macCe r (commandDeeds m a.about a.numbers) [] else taCase .macCe r [] [appliesTa a.about]]
  else if s.isDeed "processes" then
    let pdus := subPdus (if s.cause.verb == "receives a MAC PDU" then s.cause.numbers else [])
    let cell := if m.lastSent.any (·.msgA) then (((m.facts.filter fun f => f.name == "a cell" && f.value == spCell).map (·.about)).headD m.raCell) else m.raCell
    let two := (m.tagsOf cell).length == 2
    if pdus.any (·.1 == 6) && m.lastSent.any (·.msgA) then
      let ptag := if two then a.about else ptagOf m
      [taCase .absolute r (if two then [appliesTa ptag, starts timeAlignmentTimer ptag] else commandDeeds m ptag []) []]
    else
      let tag := if two then a.about else (m.tagsOf cell).headD ""
      let cb := m.lastSent.any (·.contentionBased)
      let kind := if two then TaKind.inResponseTwoTags else .inResponseOneTag
      [if !cb then taCase kind r [appliesTa tag, starts timeAlignmentTimer tag] []
       else if !m.runs timeAlignmentTimer tag then taCase kind r [appliesTa tag, starts timeAlignmentTimer tag] [ignores "Timing Advance Command"]
       else taCase kind r [ignores "Timing Advance Command"] [appliesTa tag, starts timeAlignmentTimer tag]]
  else if s.isDeed "considers" contentionResolution && m.tatPending != [] then
    let ok := s.act.value == successful
    m.tatPending.map fun (tag, before) =>
      let two := (m.tagsOf m.raCell).length == 2
      if !ok then taCase .afterContention r (stops timeAlignmentTimer tag :: (if !two && (m.is cgSdtOngoing || m.is posSrsOngoing) then (before.map fun v => [sets nta v tag]).getD [] else [])) []
      else if two then taCase .afterContention r [] []
      else if m.isFor forSiRequest then taCase .afterContention r [stops timeAlignmentTimer tag] []
      else if m.is cgSdtOngoing then taCase .afterContention r ([stops timeAlignmentTimer tag, starts cgSdtTimer tag] ++ (if m.is posSrsOngoing then [starts (posSrsTimerOf m) tag] else [])) []
      else if m.is posSrsOngoing then taCase .afterContention r [starts (posSrsTimerOf m) tag] []
      else taCase .afterContention r [] []
  else if s.saying == .cause && a.verb == "is configured with rach-LessHO" then
    [taCase .rachLess r ((a.numbers.head?.map fun v => [sets nta v (ptagOf m)]).getD [] ++ [starts timeAlignmentTimer (ptagOf m)]) []]
  else if s.saying == .cause && a.verb == "is told by upper layers" && (a.name == startTimer posSrsTimer || a.name == stopTimer posSrsTimer || a.name == startTimer cgSdtTimer || a.name == stopTimer cgSdtTimer
      || a.name == startTimer posSrsAreaTimer || a.name == stopTimer posSrsAreaTimer || a.name == startTimer timeAlignmentTimer) then
    let d := if a.name == startTimer posSrsTimer then starts posSrsTimer else if a.name == stopTimer posSrsTimer then stops posSrsTimer
      else if a.name == startTimer cgSdtTimer then starts cgSdtTimer else if a.name == stopTimer cgSdtTimer then considersExpired cgSdtTimer
      else if a.name == startTimer posSrsAreaTimer then starts posSrsAreaTimer else if a.name == stopTimer posSrsAreaTimer then stops posSrsAreaTimer else starts timeAlignmentTimer a.about
    [taCase .upperTimer r [d] []]
  else if s.saying == .cause && a.verb == "receives the MAC CE" && a.name == ltmSwitch then
    let p := ptagOf m
    if a.numbers.head? != some 4095 then [taCase .ltmSwitch r [appliesTa p a.numbers, starts timeAlignmentTimer p] []]
    else if m.is taMeasured then [taCase .ltmSwitch r [appliesTa p [] measuredTa, starts timeAlignmentTimer p] []]
    else [taCase .ltmSwitch r [] [appliesTa p]]
  else if s.saying == .cause && a.verb == "is triggered" && a.name == "conditional LTM cell switch" then
    let p := ptagOf m; let c := a.about
    (if !m.is (cltmTwoTags c) && m.runs ltmTimer c then [taCase .cltmSwitch r [appliesTa p [] storedTa, starts timeAlignmentTimer p remaining] []] else []) ++
    (if m.is (cltmTwoTags c) && (m.runs (if a.value == "tag2" then ltmTimerTag2 else ltmTimer) c) then [taCase .cltmSwitch r [appliesTa p [] storedTa, starts timeAlignmentTimer p remaining] []]
    else []) ++
    (if !(m.is (cltmTwoTags c) && (m.runs (if a.value == "tag2" then ltmTimerTag2 else ltmTimer) c)) && m.is taMeasured then [taCase .cltmSwitch r [appliesTa p [] measuredTa, starts timeAlignmentTimer p] []] else [])
  else if s.saying == .cause && a.verb == "expires" && a.name == timeAlignmentTimer then
    let tag := a.about
    let cellsOf := (m.facts.filter fun f => f.name == "in the TAG" && f.value == tag).map (·.about)
    if m.isPtag tag && (!m.is twoPtags || !(m.timers.any fun (t, o) => t == timeAlignmentTimer && o != tag && m.isPtag o)) then
      if m.is rachLessCltmOngoing then
        let sp := ((m.facts.filter fun f => f.name == "a cell" && f.value == spCell).map (·.about)).headD ""
        [taCase .ptagExpiry r [initiates sp, considers rachBasedCltm ongoingVerdict] []]
      else [taCase .ptagExpiry r ([flushes allHarq, clears assignmentsAndGrants, clears spCsiPusch, considersExpired allRunningTats] ++ (allTags m tag).map maintainsNta
          ++ (if m.has "PUCCH" then [indicates rrc releasePucch] else []) ++ (if m.has "SRS" then [indicates rrc releaseSrs] else [])) []]
    else
      let sCells := cellsOf.filter fun c => m.cellIs sCell c && ((m.tagsOf c).length == 1 || !(m.timers.any fun (t, o) => t == timeAlignmentTimer && o != tag && (m.tagsOf c).contains o))
      let twoTag := cellsOf.filter fun c => (m.tagsOf c).length == 2 && (m.timers.any fun (t, o) => t == timeAlignmentTimer && o != tag && (m.tagsOf c).contains o)
      if sCells != [] then
        [taCase .sCellExpiry r (sCells.flatMap (fun c => [flushes allHarq c, clears assignmentsAndGrants c, clears spCsiPusch c] ++ (if m.has "PUCCH" c then [indicates rrc releasePucch c] else [])
          ++ (if m.has "SRS" c then [indicates rrc releaseSrs c] else []) ++ (if m.is (reportGrantAlone c) then [clears cgType1OfReport c] else [])) ++ [maintainsNta tag]) []]
      else if twoTag != [] then [taCase .tagExpiry r (twoTag.flatMap (fun c => [clears assignmentsOfTag c, clears grantsOfTag c, clears spCsiOfTag c]) ++ [maintainsNta tag]) []]
      else []
  else if s.saying == .cause && a.verb == "expires" && a.name == posSrsTimer then [taCase .posSrsExpiry r [indicates rrc releasePosSrs] []]
  else if s.saying == .cause && a.verb == "expires" && a.name == cgSdtTimer then
    [taCase .cgSdtExpiry r ([clears configuredUplinkGrants, flushes allHarq, maintainsNta a.about] ++ (if m.is cgSdtAnswered then [] else [considers cgSdtProcedure terminated, indicates upper cgSdtExpiry])) []]
  else if s.saying == .cause && a.verb == "stops uplink transmissions for timing difference" then
    let tag := if (m.tagsOf a.about).length == 2 then a.value else (m.tagsOf a.about).headD ""
    [taCase .timingDifference r [considersExpired timeAlignmentTimer tag] []]
  else if s.saying == .cause && a.verb == "is told by upper layers" && a.name == ulSync then
    [taCase .ulSync r ((if m.is lostBySatellite then [sets nta 0 (ptagOf m), indicates lower differentialKoffset "" [0]] else []) ++ [allowsUplink a.about]) []]
  else if s.saying == .cause && a.verb == "is told by upper layers" && (a.name == ulSyncLoss || a.name == ulSyncLossSatellite) then
    [taCase .ulSyncLoss r (if a.name == ulSyncLoss then [flushes allHarq] else []) []]
  else if s.saying == .cause && a.verb == "receives the MAC CE" && a.name == ltmCandidateTa then
    let c := a.about; let two := m.is (cltmTwoTags c)
    [taCase .candidateTa r [storesTa c (a.numbers.headD 0) (if two then a.value else ""), starts (if two && a.value == "tag2" then ltmTimerTag2 else ltmTimer) c] []]
  else if s.saying == .cause && a.verb == "is told by upper layers" && a.name == cltmReleased then
    let c := a.about
    [taCase .cltmRelease r ((if m.runs ltmTimer c then [stops ltmTimer c] else []) ++ (if m.runs ltmTimerTag2 c then [stops ltmTimerTag2 c] else []) ++ [releasesTa c]) []]
  else []

/-- A situation of a kind where the entity did what is asked. -/
def goodTa (k : TaKind) (asked : List Act) : TaCase := { kind := k, did := asked, need := asked.filter (!isOutput ·), outputs := asked.filter isOutput }
def badTa (k : TaKind) (asked : List Act) : TaCase := { kind := k, omitted := asked, need := asked.filter (!isOutput ·), outputs := asked.filter isOutput }

/-- When a Timing Advance Command MAC CE arrives for a TAG whose NTA is maintained, the command is applied for that TAG; while positioning SRS runs in RRC_INACTIVE, inactivePosSRS-ValidityAreaTAT (with an SRS positioning validity area) or inactivePosSRS-TimeAlignmentTimer of the TAG starts or restarts; during a CG-SDT procedure its cg-SDT-TimeAlignmentTimer starts or restarts, otherwise its timeAlignmentTimer. Without NTA maintained for the TAG, the command is not applied. -/
abbrev taCommandCe : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .macCe ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .macCe [appliesTa "TAG0" [31], starts timeAlignmentTimer "TAG0"]
  broken := badTa .macCe [appliesTa "TAG0" [31], starts timeAlignmentTimer "TAG0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taCommandCe.watch : Watch taCommandCe where read := look taCases

/-- A Timing Advance Command of a Random Access Response for a Serving Cell with two TAGs, or of an MSGB for an SpCell with two TAGs, is for the TAG it indicates: after a contention-free preamble it is applied and the timeAlignmentTimer of the TAG starts or restarts; after a contention-based one, when that timer does not run, it is applied and the timer started; when it runs, the command is ignored and not applied. -/
abbrev taInResponseTwoTags : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .inResponseTwoTags ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .inResponseTwoTags [appliesTa "TAG1", starts timeAlignmentTimer "TAG1"]
  broken := badTa .inResponseTwoTags [appliesTa "TAG1", starts timeAlignmentTimer "TAG1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taInResponseTwoTags.watch : Watch taInResponseTwoTags where read := look taCases

/-- A Timing Advance Command of a Random Access Response for a Serving Cell without two TAGs, or of an MSGB for an SpCell without two TAGs, is for its TAG: after a contention-free preamble it is applied and the timeAlignmentTimer starts or restarts; after a contention-based one, when that timer does not run, it is applied and the timer started; when it runs, the command is ignored and not applied. -/
abbrev taInResponseOneTag : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .inResponseOneTag ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .inResponseOneTag [appliesTa "TAG0", starts timeAlignmentTimer "TAG0"]
  broken := badTa .inResponseOneTag [appliesTa "TAG0", starts timeAlignmentTimer "TAG0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taInResponseOneTag.watch : Watch taInResponseOneTag where read := look taCases

/-- For a TAG whose timeAlignmentTimer a Random Access Response or an MSGB started after a contention-based preamble: when contention resolution fails, the timer stops, and for a cell without two TAGs during CG-SDT or positioning SRS in RRC_INACTIVE, NTA goes back to its value before the command; for a cell without two TAGs, when it succeeds for SI request (after the HARQ feedback of the PDU with the UE Contention Resolution Identity MAC CE) the timer stops, when it succeeds during CG-SDT the timer stops and cg-SDT-TimeAlignmentTimer starts or restarts, and when it succeeds during positioning SRS in RRC_INACTIVE the validity area timer or inactivePosSRS-TimeAlignmentTimer starts or restarts. -/
abbrev taAfterContention : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .afterContention ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .afterContention [stops timeAlignmentTimer "TAG0"]
  broken := badTa .afterContention [stops timeAlignmentTimer "TAG0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taAfterContention.watch : Watch taAfterContention where read := look taCases

/-- An Absolute Timing Advance Command answering an MSGA with a C-RNTI MAC CE is applied for the PTAG it indicates when the SpCell has two TAGs, and its timeAlignmentTimer starts or restarts; without two TAGs it is applied for the PTAG, the positioning SRS timer of the PTAG starts or restarts when that transmission runs in RRC_INACTIVE, and the cg-SDT-TimeAlignmentTimer of the PTAG during CG-SDT, its timeAlignmentTimer otherwise. -/
abbrev absoluteTaCommand : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .absolute ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .absolute [appliesTa "PTAG", starts timeAlignmentTimer "PTAG"]
  broken := badTa .absolute [appliesTa "PTAG", starts timeAlignmentTimer "PTAG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absoluteTaCommand.watch : Watch absoluteTaCommand where read := look taCases

/-- With rach-LessHO configured, NTA of the PTAG takes the value of its targetNTA and the timeAlignmentTimer of the PTAG starts. -/
abbrev rachLessHandover : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rachLess ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .rachLess [sets nta 12 "PTAG", starts timeAlignmentTimer "PTAG"]
  broken := badTa .rachLess [sets nta 12 "PTAG", starts timeAlignmentTimer "PTAG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachLessHandover.watch : Watch rachLessHandover where read := look taCases

/-- Upper layers tell the entity to start or stop timers: inactivePosSRS-TimeAlignmentTimer starts or restarts, or stops; cg-SDT-TimeAlignmentTimer starts, or is considered as expired when told to stop; inactivePosSRS-ValidityAreaTAT starts or restarts, or stops; the timeAlignmentTimer of the PTAG indicated starts. -/
abbrev upperLayerTimers : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .upperTimer ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .upperTimer [starts posSrsTimer]
  broken := badTa .upperTimer [starts posSrsTimer]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperLayerTimers.watch : Watch upperLayerTimers where read := look taCases

/-- With an (Enhanced) LTM Cell Switch Command MAC CE whose Timing Advance Command is not FFF, the command is applied for the PTAG and its timeAlignmentTimer starts or restarts; with FFF, when the Timing Advance was measured, the measured one is applied for the PTAG and the timer starts or restarts, and otherwise nothing is applied. -/
abbrev ltmSwitchTa : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .ltmSwitch ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .ltmSwitch [appliesTa "PTAG" [20], starts timeAlignmentTimer "PTAG"]
  broken := badTa .ltmSwitch [appliesTa "PTAG" [20], starts timeAlignmentTimer "PTAG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSwitchTa.watch : Watch ltmSwitchTa where read := look taCases

/-- When a conditional LTM cell switch is triggered or indicated for a CLTM candidate cell: without two TAGs and with its ltm-TimeAlignmentTimer running, its stored TA value is applied for the PTAG and the timeAlignmentTimer of the PTAG starts or restarts with the remaining time of that timer; with two TAGs and the timer of the TAG of the selected beam running, likewise with the TA value of that TAG.
The last alternative of the text answers only the second of these: unless the cell has two TAGs with the timer of the TAG of the selected beam running, when the Timing Advance was measured, the measured one is applied for the PTAG and the timer starts or restarts, whether the cell has two TAGs or not, and so also after the stored value of a cell without two TAGs. -/
abbrev cltmSwitchTa : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .cltmSwitch ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .cltmSwitch [appliesTa "PTAG" [] storedTa, starts timeAlignmentTimer "PTAG" remaining]
  broken := badTa .cltmSwitch [appliesTa "PTAG" [] storedTa, starts timeAlignmentTimer "PTAG" remaining]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmSwitchTa.watch : Watch cltmSwitchTa where read := look taCases

/-- When the timeAlignmentTimer of a PTAG expires, without two PTAGs or with the timer of the other PTAG not running: during a RACH-less CLTM cell switch, a Random Access procedure is initiated on the SpCell and the RACH-based CLTM cell switch is considered ongoing; otherwise all HARQ buffers are flushed, RRC is told to release PUCCH and SRS of all Serving Cells where configured, configured downlink assignments and uplink grants and the PUSCH resources for semi-persistent CSI reporting are cleared, all running timeAlignmentTimers are considered as expired, and NTA of every TAG of the entity is maintained, not only that of the PTAG. -/
abbrev ptagTimerExpiry : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .ptagExpiry ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .ptagExpiry [flushes allHarq, clears assignmentsAndGrants, clears spCsiPusch, considersExpired allRunningTats, maintainsNta "PTAG"]
  broken := badTa .ptagExpiry [flushes allHarq, clears assignmentsAndGrants, clears spCsiPusch, considersExpired allRunningTats, maintainsNta "PTAG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ptagTimerExpiry.watch : Watch ptagTimerExpiry where read := look taCases

/-- When the timeAlignmentTimer of a TAG of an SCell expires, and the SCell has only this TAG or the timer of its other TAG does not run, for all such SCells: their HARQ buffers are flushed, RRC is told to release their PUCCH and SRS where configured, the configured grant Type 1 of a mode-B CSI-ReportConfig whose PUCCH resource is so released is cleared when no other one indicates it, their configured downlink assignments and uplink grants and the PUSCH resources for semi-persistent CSI reporting are cleared, and NTA of the TAG is maintained. -/
abbrev sCellTimerExpiry : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .sCellExpiry ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .sCellExpiry [flushes allHarq "SCell1", clears assignmentsAndGrants "SCell1", clears spCsiPusch "SCell1", maintainsNta "STAG"]
  broken := badTa .sCellExpiry [flushes allHarq "SCell1", clears assignmentsAndGrants "SCell1", clears spCsiPusch "SCell1", maintainsNta "STAG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sCellTimerExpiry.watch : Watch sCellTimerExpiry where read := look taCases

/-- When the timeAlignmentTimer of a TAG of a Serving Cell with two TAGs expires while that of the other TAG runs, for all such cells: the configured downlink assignments, configured uplink grants and PUSCH resources for semi-persistent CSI reporting whose activated TCI states are associated with the TAG are cleared, and NTA of the TAG is maintained. -/
abbrev twoTagTimerExpiry : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .tagExpiry ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .tagExpiry [clears assignmentsOfTag "Cell2", clears grantsOfTag "Cell2", clears spCsiOfTag "Cell2", maintainsNta "TAG2"]
  broken := badTa .tagExpiry [clears assignmentsOfTag "Cell2", clears grantsOfTag "Cell2", clears spCsiOfTag "Cell2", maintainsNta "TAG2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoTagTimerExpiry.watch : Watch twoTagTimerExpiry where read := look taCases

/-- When inactivePosSRS-TimeAlignmentTimer expires, RRC is told to release the Positioning SRS configurations for RRC_INACTIVE. -/
abbrev posSrsTimerExpiry : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .posSrsExpiry ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .posSrsExpiry [indicates rrc releasePosSrs]
  broken := badTa .posSrsExpiry [indicates rrc releasePosSrs]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def posSrsTimerExpiry.watch : Watch posSrsTimerExpiry where read := look taCases

/-- When cg-SDT-TimeAlignmentTimer expires, the configured uplink grants are cleared; without a PDCCH for the C-RNTI after the initial CG-SDT transmission with CCCH message, the CG-SDT procedure is considered terminated and upper layers are told of the expiry; all HARQ buffers are flushed and NTA of the TAG is maintained. -/
abbrev cgSdtTimerExpiry : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .cgSdtExpiry ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .cgSdtExpiry [clears configuredUplinkGrants, flushes allHarq, maintainsNta "TAG0"]
  broken := badTa .cgSdtExpiry [clears configuredUplinkGrants, flushes allHarq, maintainsNta "TAG0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgSdtTimerExpiry.watch : Watch cgSdtTimerExpiry where read := look taCases

/-- When the entity stops the uplink of an SCell because the maximum uplink transmission timing difference is exceeded, it considers the timeAlignmentTimer of that SCell (without two TAGs), or of the STAG concerned (with two TAGs), as expired. -/
abbrev timingDifferenceStop : Rule TaCase where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .timingDifference ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .timingDifference [considersExpired timeAlignmentTimer "STAG"]
  broken := badTa .timingDifference [considersExpired timeAlignmentTimer "STAG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingDifferenceStop.watch : Watch timingDifferenceStop where read := look taCases

/-- With an indication of uplink synchronization from upper layers for a Serving Cell: after a loss by satellite switch with re-synchronization, NTA of the PTAG is set to zero and lower layers get a Differential Koffset of zero; uplink transmission is allowed on the cell. -/
abbrev uplinkSyncRegained : Rule TaCase where
  sources := [⟨"38.321", "5.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .ulSync ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .ulSync [allowsUplink "PCell"]
  broken := badTa .ulSync [allowsUplink "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkSyncRegained.watch : Watch uplinkSyncRegained where read := look taCases

/-- With an indication of uplink synchronization loss not due to a satellite switch with re-synchronization, all HARQ buffers are flushed. -/
abbrev uplinkSyncLost : Rule TaCase where
  sources := [⟨"38.321", "5.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .ulSyncLoss ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .ulSyncLoss [flushes allHarq]
  broken := badTa .ulSyncLoss [flushes allHarq]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkSyncLost.watch : Watch uplinkSyncLost where read := look taCases

/-- With an LTM Candidate Timing Advance Command MAC CE, its TA value is stored for the CLTM candidate cell it indicates, for the TAG it indicates when the cell has two TAGs, and the ltm-TimeAlignmentTimer (or ltm-TimeAlignmentTimerTag2 for the second TAG) of the cell starts or restarts. -/
abbrev candidateTaCommand : Rule TaCase where
  sources := [⟨"38.321", "5.2b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .candidateTa ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .candidateTa [storesTa "Cand1" 40, starts ltmTimer "Cand1"]
  broken := badTa .candidateTa [storesTa "Cand1" 40, starts ltmTimer "Cand1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidateTaCommand.watch : Watch candidateTaCommand where read := look taCases

/-- When CLTM candidate configurations, or all execution conditions of one, are released, the running ltm-TimeAlignmentTimers and ltm-TimeAlignmentTimerTag2s of the cells concerned stop and their stored TA values are released. -/
abbrev cltmRelease : Rule TaCase where
  sources := [⟨"38.321", "5.2b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .cltmRelease ∧ x.said = true
  demands x := x.fine = true
  respected := goodTa .cltmRelease [releasesTa "Cand1"]
  broken := badTa .cltmRelease [releasesTa "Cand1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cltmRelease.watch : Watch cltmRelease where read := look taCases
/-! ## Uplink transmissions -/

/-- An uplink transmission of the entity, `transmits what cell tag`: `tag` is the TAG of the TCI state used, when it uses one; a PUSCH of the multi-panel SDM scheme is written once for each TCI state, with its TAG.
`rach`: a Random Access Preamble or an MSGA. `report`: a UE Initiated Report Indication on PUCCH. `onSpCell`; `cellAligned`: a timeAlignmentTimer of a TAG of the cell runs; `ptagAligned`: that of a PTAG runs; `cgSdt`, `posSrs`: a CG-SDT procedure, a positioning SRS transmission in RRC_INACTIVE, is ongoing;
`cgAligned`: cg-SDT-TimeAlignmentTimer runs; `posAligned`: inactivePosSRS-TimeAlignmentTimer or inactivePosSRS-ValidityAreaTAT runs; `tagAligned`: the timer of the TAG of the TCI state runs, if there is one; `lost`: upper layers indicated a loss of uplink synchronization for the cell, and no synchronization since.
From: 38.321 5.2, 38.321 5.2a -/
structure Uplink where
  rach : Bool := false
  report : Bool := false
  onSpCell : Bool := true
  cellAligned : Bool := true
  ptagAligned : Bool := true
  cgSdt : Bool := false
  posSrs : Bool := false
  cgAligned : Bool := false
  posAligned : Bool := false
  tagAligned : Option Bool := none
  lost : Bool := false
deriving DecidableEq

def uplinks (s : Step) (_ : List Step) : List Uplink :=
  if !s.isDeed "transmits" then [] else
  let m := s.before; let c := s.act.about; let runs := fun (tag : String) => m.runs timeAlignmentTimer tag
  [{ rach := s.act.name == preambleTx || s.act.name == msgATx, report := s.act.name == reportIndication && s.act.value == pucch, onSpCell := m.cellIs spCell c, cellAligned := (m.tagsOf c).any runs,
     ptagAligned := m.timers.any (fun (t, o) => t == timeAlignmentTimer && m.isPtag o), cgSdt := m.is cgSdtOngoing, posSrs := m.is posSrsOngoing, cgAligned := m.runs cgSdtTimer,
     posAligned := m.timers.any (fun (t, _) => t == posSrsTimer || t == posSrsAreaTimer), tagAligned := if s.act.value == "" || s.act.value == pucch then none else some (runs s.act.value), lost := m.is (syncLost c) }]

/-- Without a running timeAlignmentTimer for a TAG of the cell, and outside CG-SDT and positioning SRS in RRC_INACTIVE, the only uplink transmissions on a Serving Cell are Random Access Preambles and MSGAs; without one for a PTAG, under the same conditions, only those on the SpCell; during CG-SDT without cg-SDT-TimeAlignmentTimer and without positioning SRS timer running, only those;
with a TCI state of a TAG whose timer does not run, only those (and no PUSCH of the multi-panel SDM scheme); and no UE Initiated Report Indication on PUCCH for a cell of a TAG whose timer does not run. -/
abbrev uplinkNeedsAlignment : Rule Uplink where
  sources := [⟨"38.321", "5.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.rach = false → (x.cellAligned = true ∨ x.cgSdt = true ∨ x.posSrs = true) ∧ (x.ptagAligned = true ∨ x.cgSdt = true ∨ x.posSrs = true) ∧ ¬ (x.cgSdt = true ∧ x.cgAligned = false ∧ x.posAligned = false) ∧ x.tagAligned ≠ some false) ∧
    (x.rach = true → x.ptagAligned = true ∨ x.cgSdt = true ∨ x.posSrs = true ∨ x.onSpCell = true) ∧ (x.report = true → x.cellAligned = true)
  respected := {}
  broken := { cellAligned := false, ptagAligned := false }
  respected_ok := by decide
  broken_ok := by decide
def uplinkNeedsAlignment.watch : Watch uplinkNeedsAlignment where read := look uplinks

/-- After an indication of uplink synchronization loss for a Serving Cell, with or without satellite switch, and until an indication of uplink synchronization, the entity performs no uplink transmission on it. -/
abbrev noUplinkWithoutSync : Rule Uplink where
  sources := [⟨"38.321", "5.2a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.lost = false
  respected := { lost := false }
  broken := { lost := true }
  respected_ok := by decide
  broken_ok := by decide
def noUplinkWithoutSync.watch : Watch noUplinkWithoutSync where read := look uplinks

end FiveG.Mac
