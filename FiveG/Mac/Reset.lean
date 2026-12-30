import FiveG.Mac.Activation
import FiveG.Mac.DrxMbs
import FiveG.Mac.CeHandlingIab
import FiveG.Mac.Configured

/-! The reconfiguration of a MAC entity (38.321 5.11) and its reset (5.12). The sidelink paragraphs of 5.12 come with the sidelink slice.

## How a course says it

* A reconfiguration that adds or removes an SCell is the cause `sCellAdded cell` or `sCellRemoved cell`.
* When the entity begins to use a configured value, it may say so with the deed `takesValue parameter n key governed`: `governed` is the timer that starts, or the counter that is initialised, with this value, said right after; it is empty for another parameter.
* A reset requested by upper layers is the cause `macReset reason`, the reason one of `resetUponResume`, `resetForScg`, `resetForSync` and `resetOther`. A cause named for the reset without a reason, as the LTM courses of `CeCourses.lean` write it, is not judged here.
* What the reset applies to many things at once is one deed: `flushes softBuffers nonBroadcastHarq` for all the DL HARQ processes that do not serve MBS broadcast, for example. Each counter that it puts back to zero is written, `sets bfiCounter 0 key`, when it was not zero. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Reconfiguration (5.11) -/

def sCellRemoved (c : String) : Act := fromUpper "removal of an SCell" c
def harqEntity := "HARQ entity"
def initialises (what : String) (about : String := "") : Act := { verb := "initialises", name := what, about }
def removes (what : String) (about : String := "") : Act := { verb := "removes", name := what, about }

/-- Upon the addition of an SCell by upper layers its HARQ entity is initialised, and upon its removal its HARQ entity is removed. -/
abbrev harqEntityOfScell : Rule (Answer "reconfigScell") where
  sources := [⟨"38.321", "5.11"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils (if x.act.name == "removal of an SCell" then removes harqEntity x.act.about else initialises harqEntity x.act.about) = true
  respected := answer _ (sCellRemoved "SCell1") []
  broken := answer _ (sCellRemoved "SCell1") [] {} [removes harqEntity "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def harqEntityOfScell.watch : Watch harqEntityOfScell where
  read := look (answering _ fun s => s.saying == .cause && s.act.about != "" && (s.act == sCellAdded s.act.about || s.act == sCellRemoved s.act.about))

/-- The entity begins to use the value `n` of a configured parameter for `key`; `governed`: the timer or the counter that this value is for, started or initialised right after. -/
def takesValue (parameter : String) (n : Int) (key : String := "") (governed : String := "") : Act := { verb := "takes the configured value", name := parameter, value := governed, about := key, numbers := [n] }

/-- A configured value that the entity begins to use, with the deeds that follow it under the same cause.
From: 38.321 5.11 -/
structure ValueInUse where
  m : Memory
  act : Act
  later : List Act

def valuesTaken (s : Step) (r : List Step) : List ValueInUse :=
  if s.saying == .deed && s.act.verb == "takes the configured value" then [⟨s.before, s.act, (deedsAfter r).filterMap fun (a, d) => if d then some a else none⟩] else []

/-- The value given to a timer or a counter, or used for another parameter, is the one that upper layers configured last: for a timer it is taken when the timer starts or restarts, for the maximum of a counter when the counter is initialised, and for other parameters at once.
A new value of a timer or of a maximum is not taken by a timer that runs or a counter that goes on, until that timer starts again or that counter is initialised again. -/
abbrev reconfiguredValues : Rule ValueInUse where
  sources := [⟨"38.321", "5.11"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.m.param x.act.name x.act.about = some (x.act.num.getD 0)
    ∧ (x.act.value = "" ∨ (x.later.any fun a => (a.verb == "starts" || a.verb == "sets") && a.name == x.act.value && a.about == x.act.about) = true)
  respected := ⟨{ facts := [configured "sr-ProhibitTimer" [8] "SR0"] }, takesValue "sr-ProhibitTimer" 8 "SR0" "sr-ProhibitTimer", [starts "sr-ProhibitTimer" "SR0"]⟩
  broken := ⟨{ facts := [configured "sr-ProhibitTimer" [8] "SR0"] }, takesValue "sr-ProhibitTimer" 8 "SR0" "sr-ProhibitTimer", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfiguredValues.watch : Watch reconfiguredValues where read := look valuesTaken

/-! ## Reset (5.12): words -/

def macReset (reason : String) : Act := { fromUpper "reset of the MAC entity" with value := reason }
def resetUponResume := "upon receiving RRCResume or RRCSetup"
def resetForScg := "due to SCG deactivation"
def resetForSync := "triggered by reconfiguration with sync"
def resetOther := "for another reason"
def isReset (s : Step) : Bool := s.saying == .cause && s.act.verb == "is told by upper layers" && s.act.name == "reset of the MAC entity" && s.act.value != ""
/-- The reset of the general list: every reason but RRCResume or RRCSetup. -/
def isGeneralReset (s : Step) : Bool := isReset s && s.act.value != resetUponResume

/-- The things that the reset handles all at once. -/
def softBuffers := "soft buffers"
def multicastHarq := "the DL HARQ processes used for MBS multicast"
def nonBroadcastHarq := "the DL HARQ processes not used for MBS broadcast"
def allUlHarq := "all uplink HARQ processes"
def nextTransmission := "the next received transmission for a TB"
def veryFirst := "the very first transmission"
def ltmCfResources := "contention-free Random Access Resources signalled in the LTM Cell Switch Command"
def releasesRnti (r : String) : Act := { verb := "releases", name := r }
def l1Ttts := "TTTs of the event triggered L1 measurement report and of the L1 measurement based conditional LTM"
def mrSentCounters := "all MR_SENT_COUNTERs"
def beamEnteringLists := "all BEAM_ENTERING_LISTs"
def beamLeavingLists := "all BEAM_LEAVING_LISTs"
def beamReportedLists := "all BEAM_REPORTED_LISTs"
def mrLists := "all MR_LISTs"

/-- A DRX timer of MBS: of multicast when its RNTI, or the HARQ process that it is for, serves multicast; of broadcast otherwise. -/
def ptmGroupTimer (t : String) : Bool := t == drxOnDurationPtm || t == drxInactivityPtm
def ptmProcessTimer (t : String) : Bool := t == drxRetxPtm || t == drxRttPtm || t == drxNtnMulticast
def multicastDrxTimer (m : Memory) (tk : String × String) : Bool :=
  (ptmGroupTimer tk.1 && drxMulticastRnti m tk.2) || ptmProcessTimer tk.1
def broadcastDrxTimer (m : Memory) (tk : String × String) : Bool := ptmGroupTimer tk.1 && !drxMulticastRnti m tk.2

/-- The value of a counter for each key where it is not zero. -/
def nonZero (m : Memory) (var : String) : List String :=
  (m.values.filter fun v => v.verb == "sets" && v.name == var && v.num != some 0).map (·.about)

/-! ## Reset upon RRCResume or RRCSetup -/

/-- When upper layers ask for the reset upon receiving RRCResume or RRCSetup: the DRX timers of MBS multicast that run stop; the soft buffers of all DL HARQ processes used for MBS multicast are flushed, and for each of these processes the next transmission received for a TB is taken as its very first transmission.
The general list of the reset is not applied: no other timer is stopped by it, and the soft buffers of the other DL HARQ processes are not flushed. -/
abbrev resetUponResumeOnly : Rule (Answer "resetResume") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.value = resetUponResume
  demands x := (x.m.timers.all fun tk => if multicastDrxTimer x.m tk then x.fulfils (stops tk.1 tk.2) else !x.does (stops tk.1 tk.2)) = true
    ∧ x.meets [flushes softBuffers multicastHarq, considers nextTransmission veryFirst multicastHarq] = true ∧ x.does (flushes softBuffers nonBroadcastHarq) = false
  respected := answer _ (macReset resetUponResume) [stops drxOnDurationPtm "G-CS-RNTI 1", flushes softBuffers multicastHarq] { timers := [(drxOnDurationPtm, "G-CS-RNTI 1")] }
  broken := answer _ (macReset resetUponResume) [stops drxOnDurationPtm "G-CS-RNTI 1", flushes softBuffers nonBroadcastHarq] { timers := [(drxOnDurationPtm, "G-CS-RNTI 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetUponResumeOnly.watch : Watch resetUponResumeOnly where read := look (answering _ isReset)

/-! ## The general reset -/

def readGeneral (kind : String) := look (answering kind isGeneralReset)

/-- In a reset that is not due to SCG deactivation (and not upon RRCResume or RRCSetup), Bj of each logical channel is set to zero; in a reset due to SCG deactivation, it is not. -/
abbrev resetBj : Rule (Answer "resetBj") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := ((x.m.facts.filter fun f => f.verb == "knows" && f.name == "Bj").all fun f =>
    if x.act.value == resetForScg then !x.did.any (fun a => a.verb == "sets" && a.name == "Bj" && a.about == f.about) else x.fulfils (sets "Bj" 0 f.about)) = true
  respected := answer _ (macReset resetOther) [sets "Bj" 0 "LCH1"] { facts := [bjOf "LCH1" 40] }
  broken := answer _ (macReset resetForScg) [sets "Bj" 0 "LCH1"] { facts := [bjOf "LCH1" 40] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetBj.watch : Watch resetBj where read := readGeneral "resetBj"

/-- Which branch of the timers applies: 0 for SCG deactivation with bfd-and-RLM true for the deactivated SCG, 1 for a reset triggered by reconfiguration with sync, 2 otherwise. -/
def timerBranch (m : Memory) (reason : String) : Nat :=
  if reason == resetForScg && m.param bfdAndRlm == some 1 then 0 else if reason == resetForSync then 1 else 2

/-- The timer kept by the branch: the beamFailureDetectionTimer of the PSCell and the timeAlignmentTimers in the first; the DRX timers of MBS broadcast and the ltm-TimeAlignmentTimers of both kinds in the second; the DRX timers of MBS broadcast in the third. -/
def keptTimer (m : Memory) (branch : Nat) (tk : String × String) : Bool :=
  let pscell := ((m.facts.filter fun f => f.verb == "is" && f.name == "a cell" && f.value == spCell).map (·.about))
  if branch == 0 then (tk.1 == beamFailureDetectionTimer && pscell.any fun c => tk.2 == c || tk.2.startsWith (c ++ " ")) || tk.1 == timeAlignmentTimer
  else if branch == 1 then broadcastDrxTimer m tk || tk.1 == ltmTimer || tk.1 == ltmTimerTag2
  else broadcastDrxTimer m tk

/-- The timers considered as expired in each branch, with the actions of 5.2: none in the first; the timeAlignmentTimers in the second; these and, if configured, inactivePosSRS-TimeAlignmentTimer and cg-SDT-TimeAlignmentTimer in the third. -/
def expiredByReset (m : Memory) (branch : Nat) : List Act :=
  let tats := ((allTags m "").filter (· != "")).map (considersExpired timeAlignmentTimer ·)
  if branch == 0 then [] else if branch == 1 then tats ++ [performs "5.2"]
  else tats ++ (if m.has posSrsTimer then [considersExpired posSrsTimer] else []) ++ (if m.has cgSdtTimer then [considersExpired cgSdtTimer] else []) ++ [performs "5.2"]

/-- The timers in a general reset. With SCG deactivation and bfd-and-RLM true configured for the deactivated SCG, all running timers stop except beamFailureDetectionTimer of the PSCell and the timeAlignmentTimers.
Otherwise, for a reset triggered by reconfiguration with sync, all running timers stop except the DRX timers of MBS broadcast and the configured ltm-TimeAlignmentTimer and ltm-TimeAlignmentTimerTag2, and all timeAlignmentTimers are considered as expired with the actions of 5.2.
Otherwise all running timers stop except the DRX timers of MBS broadcast, and all timeAlignmentTimers, and inactivePosSRS-TimeAlignmentTimer and cg-SDT-TimeAlignmentTimer if configured, are considered as expired with the actions of 5.2. A timer that the branch keeps is not stopped by the reset. -/
abbrev resetTimers : Rule (Answer "resetTimers") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.m.timers.all fun tk => if keptTimer x.m (timerBranch x.m x.act.value) tk then !x.does (stops tk.1 tk.2) else x.fulfils (stops tk.1 tk.2)) = true
    ∧ x.meets (expiredByReset x.m (timerBranch x.m x.act.value)) = true
    ∧ (timerBranch x.m x.act.value != 0 || !x.did.any fun a => a.verb == "considers as expired" && a.name == timeAlignmentTimer) = true
  respected := answer _ (macReset resetForSync) [stops "sr-ProhibitTimer" "SR0", considersExpired timeAlignmentTimer "TAG0", performs "5.2"] { facts := [inTag "PCell" "TAG0"], timers := [("sr-ProhibitTimer", "SR0"), (ltmTimer, "TAG0")] }
  broken := answer _ (macReset resetForSync) [stops "sr-ProhibitTimer" "SR0", stops ltmTimer "TAG0", considersExpired timeAlignmentTimer "TAG0", performs "5.2"] { facts := [inTag "PCell" "TAG0"], timers := [("sr-ProhibitTimer", "SR0"), (ltmTimer, "TAG0")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetTimers.watch : Watch resetTimers where read := readGeneral "resetTimers"

/-- The procedures whose trigger the general reset cancels, as their own rules name them: SR, BSR (Regular, Periodic, Padding), DSR, PHR, consistent LBT failure, BFR, Pre-emptive BSR, Timing Advance report, Recommended bit rate query, UL rate control,
configured uplink grant confirmation, Desired Guard Symbol query, Positioning Measurement Gap Activation/Deactivation Request, SDT, IAB-MT Recommended Beam Indication query, Desired DL TX Power Adjustment query, Desired IAB-MT PSD range query, Case-6 Timing Request query, event triggered L1 measurement report. -/
def cancelledByReset : List String :=
  [srWord, regularBsr, periodicBsrWord, paddingBsrWord, dsrWord, phrWord, consistentLbt, bfrWord, preemptiveWord, taReportWord, bitRateQuery, ulRateQuery, cgConfirmation] ++ iabQueries.map (·.1) ++ [posMgRequest, sdtProcedure, l1ReportWord]

/-- What every general reset asks besides Bj, the timers and the BFI_COUNTERs. -/
def commonReset (m : Memory) : List Act :=
  [sets ndi 0 allUlHarq] ++ (if m.ongoing then [stopsRa] else []) ++ [discards cfResources, flushes msg3Buffer, flushes msgABuffer]
  ++ cancelledByReset.map (cancelsReport ·)
  ++ [flushes softBuffers nonBroadcastHarq, considers nextTransmission veryFirst nonBroadcastHarq, releasesRnti temporaryCRnti, clears differentialKoffset]
  ++ (nonZero m lbtCounterVar).map (sets lbtCounterVar 0 ·)
  ++ [resets l1Ttts, resets mrSentCounters, clears beamEnteringLists, clears beamLeavingLists, clears beamReportedLists, clears mrLists]

/-- In every general reset: the NDIs of all uplink HARQ processes are set to 0; an ongoing Random Access procedure stops; the explicitly signalled contention-free Random Access Resources of both RA types are discarded, but not those that the LTM Cell Switch Command signalled; the Msg3 and MSGA buffers are flushed;
the triggers of SR, BSR, DSR, PHR, consistent LBT failure, BFR, Pre-emptive BSR, Timing Advance report, the bit rate queries, configured uplink grant confirmation, the five queries of the IAB-MT, the Positioning Measurement Gap request, SDT and the event triggered L1 measurement report are cancelled;
the soft buffers of the DL HARQ processes that do not serve MBS broadcast are flushed and for each of them the next transmission received for a TB is its very first; the Temporary C-RNTI is released and the Differential Koffset cleared; the LBT_COUNTERs, the TTTs of the L1 measurement evaluations and the MR_SENT_COUNTERs are reset,
and the BEAM_ENTERING_LISTs, BEAM_LEAVING_LISTs, BEAM_REPORTED_LISTs and MR_LISTs cleared. -/
abbrev resetCommon : Rule (Answer "resetCommon") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets (commonReset x.m) = true ∧ x.does (discards ltmCfResources) = false ∧ ((nonZero x.m lbtCounterVar).all fun k => x.does (sets lbtCounterVar 0 k)) = true
  respected := answer _ (macReset resetOther) []
  broken := answer _ (macReset resetOther) [] {} [flushes msg3Buffer]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetCommon.watch : Watch resetCommon where read := readGeneral "resetCommon"

/-- In a general reset all BFI_COUNTERs are reset, unless the reset is due to SCG deactivation with bfd-and-RLM true configured for the deactivated SCG: then they keep their values. -/
abbrev resetBfi : Rule (Answer "resetBfi") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := ((nonZero x.m bfiCounter).all fun k => if timerBranch x.m x.act.value == 0 then !x.does (sets bfiCounter 0 k) else x.does (sets bfiCounter 0 k)) = true
  respected := answer _ (macReset resetForScg) [sets bfiCounter 0 "PSCell"] { values := [sets bfiCounter 2 "PSCell"] }
  broken := answer _ (macReset resetForScg) [sets bfiCounter 0 "PSCell"] { facts := [configured bfdAndRlm [1]], values := [sets bfiCounter 2 "PSCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetBfi.watch : Watch resetBfi where read := readGeneral "resetBfi"

end FiveG.Mac
