import FiveG.Mac.Downlink

/-! The reception of uplink grants (38.321 5.4.1): grants on the PDCCH and in a Random Access Response, configured uplink grants and their HARQ Process ID, and the prioritization between overlapping grants and SRs when lch-basedPrioritization is configured.
An uplink grant for the CS-RNTI with NDI 0 counts as configured, with NDI 1 as dynamic. For a BWP with sTx-2Panel, two PUSCH durations overlap when they overlap in time with SRS resource sets of the same coresetPoolIndex: the flags of overlap are set with this meaning. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Causes -/

/-- The flags of an uplink grant: what the PDCCH contents indicate (`cgActivation`, `cgDeactivation`); `newData` the grant is for a new transmission; `completesBfr` the grant came in ra-ResponseWindow on a PDCCH addressed to the C-RNTI, a PDCCH that completed with success the Random Access procedure started for beam failure recovery;
`completesRa` the Random Access procedure was successfully completed upon receiving the grant; `msg3SizeDiffers` the grant size does not match the size of the MAC PDU of the Msg3 buffer; `inBundleGrant` part of a bundle, `bundleObtained` a MAC PDU was obtained for this bundle. -/
def cgActivation := "configured grant Type 2 activation"
def cgDeactivation := "configured grant Type 2 deactivation"
def newData := "for a new transmission"
def completesBfr := "completes the Random Access procedure for beam failure recovery"
def completesRa := "Random Access procedure completed upon the grant"
def msg3SizeDiffers := "size differs from the obtained MAC PDU"
def inBundleGrant := "part of a bundle"
def bundleObtained := "MAC PDU obtained for the bundle"
def grantFlags : List String := [cgActivation, cgDeactivation, newData, completesBfr, completesRa, msg3SizeDiffers, inBundleGrant, bundleObtained]
/-- An uplink grant for this Serving Cell and HARQ process, received on the PDCCH for an RNTI (`cRnti`, `tcRnti`, `csRnti`) or in a Random Access Response (`macRarGrant`, `fallbackRarGrant`), with its NDI (−1 when it has none). -/
def ulGrantOn (kind c p : String) (ndiValue : Int) (fl : List String := []) : Act :=
  { verb := "receives an uplink grant", name := kind, value := c, about := p, numbers := ndiValue :: flags grantFlags fl }

/-- The flags of a PUSCH duration of a configured uplink grant: what it overlaps for this cell (an uplink grant received on the PDCCH, in a Random Access Response, for the TEMPORARY_C-RNTI, a MSGA payload); what it is for (the initial CG-SDT transmission with CCCH message, the first PUSCH transmission of a RACH-less handover or LTM cell switch);
`inBundleGrant`, `bundleObtained`, `mayStartBundle` (it may be used for initial transmission as TS 38.214 6.1.2.3 says); for a configured grant with autonomousTx: `prevNotPrioritized` the previous configured grant of the BWP for the process was not prioritized, `sizeMatches` the grant size matches the MAC PDU obtained, `nonePerformed` none of the PUSCH transmissions of that PDU was completely performed. -/
def overlapsPdcch := "overlaps an uplink grant received on the PDCCH"
def overlapsRar := "overlaps an uplink grant of a Random Access Response"
def overlapsTc := "overlaps an uplink grant for the TEMPORARY_C-RNTI"
def overlapsMsgA := "overlaps a MSGA payload"
def initialSdt := "for the initial CG-SDT transmission with CCCH message"
def firstHo := "for the first PUSCH transmission of RACH-less handover"
def firstLtm := "for the first PUSCH transmission at RACH-less LTM cell switch"
def mayStartBundle := "may be used for initial transmission"
def prevNotPrioritized := "previous configured grant of the process not prioritized"
def sizeMatches := "size matches the obtained MAC PDU"
def nonePerformed := "no PUSCH transmission of the obtained MAC PDU performed"
def occasionFlags : List String := [overlapsPdcch, overlapsRar, overlapsTc, overlapsMsgA, initialSdt, firstHo, firstLtm, inBundleGrant, bundleObtained, mayStartBundle, prevNotPrioritized, sizeMatches, nonePerformed]
/-- A PUSCH duration of a configured uplink grant that is configured, activated and available for use (5.8.2), of this configuration on this cell, at this SFN, slot and symbol, with H-SFN, and K: the place of the grant among the valid ones of its period for a multi-PUSCH configured grant (0 for the first). -/
def configuredUl (c config : String) (sfn slot symbol hsfn k : Int) (fl : List String := []) : Act :=
  { verb := "reaches a PUSCH duration of a configured uplink grant", name := config, value := c, numbers := [sfn, slot, symbol, hsfn, k] ++ flags occasionFlags fl }

/-! ## Facts -/

/-- The MAC PDU in the HARQ buffer of the process multiplexes a logical channel of this DRB, configured with survivalTimeStateSupport. -/
def survivalIn (p drb : String) : Act := fact "carries a DRB with survivalTimeStateSupport" drb p
def duplicationActivation := "activation of PDCP duplication"
def cgConfirmation := "configured uplink grant confirmation"
def uplinkGrant := "uplink grant"
/-- A HARQ process available for the configured grant configuration, for the selection of a HARQ Process ID with cg-RetransmissionTimer: `retxOf` whether its MAC PDU waits for a retransmission, `prio` the priority value of the process (the highest priority of the logical channels multiplexed or that can be multiplexed in its MAC PDU,
taking for a logical channel with priorityAdjustmentThreshold the highest priority that can be or has been applied to it; `none` when no data of a logical channel is or can be in it). -/
def availableProcess (p : String) (retxOf : Bool) (prio : Option Int) : Act := { verb := "is", name := "HARQ process available for the configured grant", about := p, numbers := (if retxOf then 1 else 0) :: prio.toList }
def cgUciNdi := "NDI in the CG-UCI"

/-! ## Uplink grants on the PDCCH and in a Random Access Response -/

def readUl := look (reacting .ulGrant (causeIs "receives an uplink grant"))

namespace Reaction
def ulFlag (x : Reaction .ulGrant) (f : String) : Bool := x.act.flagged 1 grantFlags f
end Reaction

/-- The previous uplink grant of a HARQ process, if the course says it. -/
def prevUl (m : Memory) (p : String) : String := ((m.get "is" "previous uplink grant of the HARQ process" p).map (·.value)).getD ""
/-- A kind of grant that is a configured uplink grant. -/
def configuredKind (k : String) : Bool := k == configuredGrant || k == forInitialSdt || k == forFirstHo || k == forFirstLtm
/-- A cell belongs to a TAG whose timeAlignmentTimer or cg-SDT-TimeAlignmentTimer runs. -/
def cellTimed (m : Memory) (c : String) : Bool := (m.tagsOf c).any fun t => m.runs timeAlignmentTimer t || m.runs cgSdtTimer t
/-- The kinds of grant of the first branch of 5.4.1: on the PDCCH for the C-RNTI or the TEMPORARY_C-RNTI, or in a Random Access Response. -/
def firstBranch (k : String) : Bool := k == cRnti || k == tcRnti || k == macRarGrant || k == fallbackRarGrant

/-- The uplink grant about to be received for this cell tells the UE to switch to the supplementary uplink carrier (5.16); said before the grant, and ended with `ceases` after it. -/
def sulSwitch (c : String) : Act := fact "given an uplink grant that indicates an SUL switch" "" c

/-- An uplink grant is delivered with its HARQ information to the HARQ entity only for a Serving Cell of a TAG whose timeAlignmentTimer or cg-SDT-TimeAlignmentTimer runs; there, a grant on the PDCCH for the C-RNTI or the TEMPORARY_C-RNTI, a grant in a Random Access Response,
and a grant for the CS-RNTI with NDI 1 are delivered, and a grant for the CS-RNTI with NDI 0 is not. A grant that indicates an SUL switch while a Random Access procedure is ongoing is ignored, so never delivered. -/
abbrev ulDelivery : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.1"⟩, ⟨"38.321", "5.16"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rnti ≠ ""
  demands x := x.exactly (delivers ulInfo x.cellOf x.process) (cellTimed x.m x.cellOf && !(x.m.ongoing && x.m.is (sulSwitch x.cellOf)) && (firstBranch x.rnti || (x.rnti == csRnti && x.ndiOf == 1))) = true
  respected := { m := { facts := [inTag "PCell" "TAG0"], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 did := [delivers ulInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [inTag "PCell" "TAG0"] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], did := [delivers ulInfo "PCell" "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulDelivery.watch : Watch ulDelivery where read := readUl

/-- For an uplink grant for the C-RNTI whose HARQ process had as previous grant one for the CS-RNTI or a configured one, the NDI of the process is considered toggled, whatever its value. -/
abbrev ulForcedToggle : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rnti = cRnti ∧ (prevUl x.m x.process == csRnti || configuredKind (prevUl x.m x.process)) = true ∧ cellTimed x.m x.cellOf = true
  demands x := x.fulfils (considers ndi toggled x.process) = true ∧ x.does (considers ndi notToggled x.process) = false
  respected := { m := { facts := [inTag "PCell" "TAG0", previousUl "PCell HARQ 0" configuredGrant], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 0, cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 0,
                 did := [considers ndi toggled "PCell HARQ 0", delivers ulInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [inTag "PCell" "TAG0", previousUl "PCell HARQ 0" configuredGrant], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 0, cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 0,
              did := [delivers ulInfo "PCell" "PCell HARQ 0"], omitted := [considers ndi toggled "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulForcedToggle.watch : Watch ulForcedToggle where read := readUl

/-- Out of the case of `ulForcedToggle`, the NDI of a grant for the C-RNTI is considered toggled exactly when it differs from the NDI of the previous transmission of the TB of the process, where the grants for the TEMPORARY_C-RNTI are left out. -/
abbrev ulNdiComparison : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rnti = cRnti ∧ (prevUl x.m x.process == csRnti || configuredKind (prevUl x.m x.process)) = false ∧ (x.m.knows "NDI of the previous transmission" x.process).isSome
  demands x := ∀ v ∈ x.m.knows "NDI of the previous transmission" x.process,
    x.exactly (considers ndi toggled x.process) (x.ndiOf != v) = true ∧ x.exactly (considers ndi notToggled x.process) (x.ndiOf == v) = true
  respected := { m := { facts := [inTag "PCell" "TAG0", lastNdi "PCell HARQ 0" 0], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 did := [considers ndi toggled "PCell HARQ 0", delivers ulInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [inTag "PCell" "TAG0", lastNdi "PCell HARQ 0" 0], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 0, cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 0,
              did := [considers ndi toggled "PCell HARQ 0", delivers ulInfo "PCell" "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulNdiComparison.watch : Watch ulNdiComparison where read := readUl

/-- Some configuration has this parameter. -/
def hasAny (m : Memory) (parameter : String) : Bool := m.facts.any fun f => f.verb == "is configured with" && f.name == parameter
/-- The timers that an uplink grant starts or restarts (`true`) and stops when they run (`false`), for its HARQ process:
for the C-RNTI with a process configured for a configured uplink grant, configuredGrantTimer started if configured and cg-RetransmissionTimer stopped; for the C-RNTI, the TEMPORARY_C-RNTI and a Random Access Response, cg-SDT-RetransmissionTimer and cg-RRC-RetransmissionTimer stopped;
for the CS-RNTI with NDI 1, configuredGrantTimer started if configured and the three retransmission timers stopped; for the CS-RNTI with NDI 0 and an activation, configuredGrantTimer and cg-RetransmissionTimer stopped. -/
def grantTimerSteps (x : Reaction .ulGrant) : List (String × Bool) :=
  let p := x.process; let k := x.rnti
  let cs1 := k == csRnti && x.ndiOf == 1; let act := k == csRnti && x.ndiOf == 0 && !x.ulFlag cgDeactivation && x.ulFlag cgActivation
  (if (k == cRnti && x.m.is (cgProcess p)) || cs1 then (if hasAny x.m configuredGrantTimer then [(configuredGrantTimer, true)] else []) ++ [(cgRetxTimer, false)] else [])
  ++ (if firstBranch k || cs1 then [(cgSdtRetxTimer, false), (cgRrcRetxTimer, false)] else [])
  ++ (if act then [(configuredGrantTimer, false), (cgRetxTimer, false)] else [])

/-- An uplink grant for a Serving Cell of a TAG whose timer runs acts on the timers of its HARQ process: for the C-RNTI with a process configured for a configured uplink grant, configuredGrantTimer starts or restarts if configured and cg-RetransmissionTimer stops if running;
for the C-RNTI, the TEMPORARY_C-RNTI and a Random Access Response, cg-SDT-RetransmissionTimer and cg-RRC-RetransmissionTimer stop if running; for the CS-RNTI with NDI 1, configuredGrantTimer starts or restarts if configured and cg-RetransmissionTimer, cg-SDT-RetransmissionTimer and cg-RRC-RetransmissionTimer stop if running;
for the CS-RNTI with NDI 0 indicating configured grant Type 2 activation, configuredGrantTimer and cg-RetransmissionTimer stop if running. -/
abbrev grantTimers : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := cellTimed x.m x.cellOf = true ∧ grantTimerSteps x ≠ []
  demands x := (grantTimerSteps x).all (fun (t, on) => if on then x.fulfils (starts t x.process) else !x.m.runs t x.process || x.fulfils (stops t x.process)) = true
  respected := { m := { facts := [inTag "PCell" "TAG0"], timers := [(timeAlignmentTimer, "TAG0"), (cgSdtRetxTimer, "PCell HARQ 0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 did := [stops cgSdtRetxTimer "PCell HARQ 0", delivers ulInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [inTag "PCell" "TAG0"], timers := [(timeAlignmentTimer, "TAG0"), (cgSdtRetxTimer, "PCell HARQ 0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
              did := [delivers ulInfo "PCell" "PCell HARQ 0"], omitted := [stops cgSdtRetxTimer "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def grantTimers.watch : Watch grantTimers where read := readUl

/-- An uplink grant for the C-RNTI, after the first PUSCH transmission to the Serving Cell, for a new transmission on the HARQ process of that first transmission, completes an ongoing RACH-less handover, which is told to upper layers; else an ongoing RACH-less LTM cell switch, likewise.
No other uplink grant says either completion. -/
abbrev ulRachLessDone : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rnti ≠ ""
  demands x := (rachLessCompletion x.m (x.rnti == cRnti && cellTimed x.m x.cellOf && x.m.is (afterFirstPusch x.cellOf) && x.ulFlag newData && x.m.is (firstPuschProcess x.process))).all (fun (a, c) => x.exactly a c) = true
  respected := { m := { facts := [inTag "PCell" "TAG0", afterFirstPusch "PCell", firstPuschProcess "PCell HARQ 0", rachLessLtmOngoing], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], did := [considers ltmCellSwitch successfully, indicates upper (completedNote ltmCellSwitch), delivers ulInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [inTag "PCell" "TAG0", afterFirstPusch "PCell", firstPuschProcess "PCell HARQ 0", rachLessLtmOngoing], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
              cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], did := [delivers ulInfo "PCell" "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRachLessDone.watch : Watch ulRachLessDone where read := readUl

/-- For an uplink grant for the CS-RNTI with NDI 1, the NDI of the HARQ process is considered not toggled; and when the MAC PDU in the HARQ buffer of the process multiplexes a logical channel of a DRB configured with survivalTimeStateSupport,
activation of PDCP duplication is triggered for all configured RLC entities of that DRB. -/
abbrev csGrantNdi1 : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rnti = csRnti ∧ x.ndiOf = 1 ∧ cellTimed x.m x.cellOf = true
  demands x := x.fulfils (considers ndi notToggled x.process) = true ∧ x.does (considers ndi toggled x.process) = false
    ∧ ((x.m.facts.filter fun f => f.name == "carries a DRB with survivalTimeStateSupport" && f.about == x.process).all fun f => x.fulfils { verb := "triggers", name := duplicationActivation, about := f.value }) = true
  respected := { m := { facts := [inTag "PCell" "TAG0", survivalIn "PCell HARQ 0" "DRB1"], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1, cause := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1,
                 did := [considers ndi notToggled "PCell HARQ 0", delivers ulInfo "PCell" "PCell HARQ 0", { verb := "triggers", name := duplicationActivation, about := "DRB1" }] }
  broken := { m := { facts := [inTag "PCell" "TAG0", survivalIn "PCell HARQ 0" "DRB1"], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1, cause := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1,
              did := [considers ndi notToggled "PCell HARQ 0", delivers ulInfo "PCell" "PCell HARQ 0"], omitted := [{ verb := "triggers", name := duplicationActivation, about := "DRB1" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csGrantNdi1.watch : Watch csGrantNdi1 where read := readUl

/-- An uplink grant for the CS-RNTI with NDI 0 whose PDCCH contents indicate configured grant Type 2 deactivation or activation triggers configured uplink grant confirmation, and no other grant does; for an activation (and not a deactivation) the grant and its HARQ information
are stored as the configured uplink grant of the cell, which is initialised or re-initialised to start in its PUSCH duration and to recur as clause 5.8.2 says. -/
abbrev cgType2 : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.1"⟩, ⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rnti ≠ ""
  demands x :=
    let cs0 := x.rnti == csRnti && x.ndiOf == 0 && cellTimed x.m x.cellOf
    x.exactly { verb := "triggers", name := cgConfirmation } (cs0 && (x.ulFlag cgDeactivation || x.ulFlag cgActivation)) = true
    ∧ (!(cs0 && !x.ulFlag cgDeactivation && x.ulFlag cgActivation) || x.meets [keepsConfigured uplinkGrant x.cellOf, initialisesConfigured configuredGrant x.cellOf]) = true
  respected := { m := { facts := [inTag "PCell" "TAG0"], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn csRnti "PCell" "PCell HARQ 0" 0 [cgActivation], cause := ulGrantOn csRnti "PCell" "PCell HARQ 0" 0 [cgActivation],
                 did := [{ verb := "triggers", name := cgConfirmation }, keepsConfigured uplinkGrant "PCell", initialisesConfigured configuredGrant "PCell"] }
  broken := { m := { facts := [inTag "PCell" "TAG0"], timers := [(timeAlignmentTimer, "TAG0")] }, act := ulGrantOn csRnti "PCell" "PCell HARQ 0" 0 [cgActivation], cause := ulGrantOn csRnti "PCell" "PCell HARQ 0" 0 [cgActivation],
              did := [keepsConfigured uplinkGrant "PCell", initialisesConfigured configuredGrant "PCell"], omitted := [{ verb := "triggers", name := cgConfirmation }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgType2.watch : Watch cgType2 where read := readUl

/-! ## Configured uplink grants -/

def readUlConfigured := look (reacting .ulConfigured (causeIs "reaches a PUSCH duration of a configured uplink grant"))

namespace Reaction
def occFlag (x : Reaction .ulConfigured) (f : String) : Bool := x.act.flagged 5 occasionFlags f
def config (x : Reaction .ulConfigured) : String := x.act.name
end Reaction

/-- The HARQ Process ID of a configured uplink grant without cg-RetransmissionTimer: ⌊CURRENT_symbol / periodicity⌋, times nrofSlotsInCG-Period plus ID_OFFSET (= K) for a multi-PUSCH configured grant, modulo nrofHARQ-Processes, plus harq-ProcID-Offset2 when configured.
CURRENT_symbol = (SFN × numberOfSlotsPerFrame + slot) × numberOfSymbolsPerSlot + symbol; with cg-SDT-PeriodicityExt, the periodicity is that value and SFN is preceded by H-SFN × numberOfSFNperH-SFN. Periodicities are in symbols. -/
def cgHarqIdOf (m : Memory) (c config : String) (sfn slot symbol hsfn k : Int) : Option Int :=
  let ext := m.param "cg-SDT-PeriodicityExt" config
  match m.knows "numberOfSlotsPerFrame" c, m.knows "numberOfSymbolsPerSlot" c, ext <|> m.param "periodicity" config, m.param "nrofHARQ-Processes" config with
  | some n, some y, some per, some h =>
    let frames := if ext.isSome then hsfn * ((m.knows "numberOfSFNperH-SFN" c).getD 1024) + sfn else sfn
    let cur := (frames * n + slot) * y + symbol
    if per == 0 || h == 0 then none
    else some ((match m.param "nrofSlotsInCG-Period" config with | some s => s * (cur / per) + k | none => cur / per) % h + (m.param "harq-ProcID-Offset2" config).getD 0)
  | _, _, _, _ => none

namespace Reaction
def cgFormula (x : Reaction .ulConfigured) : Option Int :=
  cgHarqIdOf x.m x.cellOf x.config ((x.act.at 0).getD 0) ((x.act.at 1).getD 0) ((x.act.at 2).getD 0) ((x.act.at 3).getD 0) ((x.act.at 4).getD 0)
/-- The HARQ Process ID set for the duration, else that of the formula. -/
def cgId (x : Reaction .ulConfigured) : Option Int := ((x.did.find? fun a => a.verb == "sets" && a.name == harqProcessId).bind (·.num)) <|> x.cgFormula
def cgProc (x : Reaction .ulConfigured) : String := harqProcess x.cellOf ((x.cgId).getD (-1))

/-- What a PUSCH duration of a configured uplink grant asks: `none` the grant is not delivered; `some n` it is delivered to the HARQ entity, with the NDI considered toggled (`n = some true`), not toggled (`some false`), or nothing said of it (`none`). -/
def cgDecision (x : Reaction .ulConfigured) : Option (Option Bool) :=
  let m := x.m; let p := x.cgProc; let f := x.occFlag; let cf := x.config
  let lch := m.has "lch-basedPrioritization"
  let clear := if lch then !(f overlapsRar || f overlapsTc || f overlapsMsgA) else !(f overlapsPdcch || f overlapsRar || f overlapsMsgA)
  let cgt := m.runs configuredGrantTimer p; let answered := m.is cgSdtAnswered
  let sdt := m.is cgSdtOngoing; let ho := m.is rachLessHoOngoing; let ltm := m.is rachLessLtmOngoing
  if !clear then none
  else if !cgt && !m.has cgRetxTimer cf && !m.has cgSdtRetxTimer cf && !m.has cgRrcRetxTimer cf then
    (if f initialSdt || (sdt && answered) || f firstLtm || f firstHo || (!sdt && !ltm && !ho) then some (some true) else none)
  else if m.has cgRetxTimer cf && !m.runs cgRetxTimer p then
    (if !cgt && !m.is (pendingFact "HARQ process" p) then some (some true) else if configuredKind (prevUl m p) then some none else none)
  else if (m.has cgSdtRetxTimer cf && !m.runs cgSdtRetxTimer p) || (m.has cgRrcRetxTimer cf && !m.runs cgRrcRetxTimer p) then
    (if f firstLtm || f firstHo || f initialSdt || ((!cgt || !m.has configuredGrantTimer cf) && answered) then some (some true)
     else if (!answered && prevUl m p == forInitialSdt) || (ho && prevUl m p == forFirstHo) || (ltm && prevUl m p == forFirstLtm) then some (some false)
     else none)
  else none
end Reaction

/-- A PUSCH duration of a configured uplink grant is delivered to the HARQ entity only when it overlaps, for this cell, no grant of a Random Access Response, of the TEMPORARY_C-RNTI or MSGA payload with lch-basedPrioritization, and no grant on the PDCCH, of a Random Access Response or MSGA payload without it. Then, for its HARQ process:
with neither configuredGrantTimer running nor any of cg-RetransmissionTimer, cg-SDT-RetransmissionTimer and cg-RRC-RetransmissionTimer configured, it is delivered with the NDI considered toggled when it is for the initial CG-SDT transmission with CCCH message, when a PDCCH for the C-RNTI came during an ongoing CG-SDT,
when it is for the first PUSCH transmission of an ongoing RACH-less LTM cell switch or handover, or when none of these three procedures is ongoing; with cg-RetransmissionTimer configured and not running, with the NDI toggled when configuredGrantTimer does not run and the process is not pending, else without a word of the NDI when the previous grant of the process was configured;
with cg-SDT-RetransmissionTimer or cg-RRC-RetransmissionTimer configured and not running, with the NDI toggled for the first PUSCH transmission at RACH-less LTM cell switch or handover, for the initial CG-SDT transmission, or when configuredGrantTimer does not run or is not configured and a PDCCH for the C-RNTI came after the initial CG-SDT transmission;
else with the NDI not toggled when it retransmits the initial CG-SDT transmission and no such PDCCH came, the first PUSCH transmission of a RACH-less handover not yet completed, or that of an ongoing RACH-less LTM cell switch. In every other case it is not delivered. -/
abbrev cgDelivery : Rule (Reaction .ulConfigured) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.cgId.isSome
  demands x := x.exactly (delivers ulInfo x.cellOf x.cgProc) x.cgDecision.isSome = true
    ∧ (∀ d ∈ x.cgDecision, ∀ t ∈ d, x.fulfils (considers ndi (if t then toggled else notToggled) x.cgProc) = true ∧ x.does (considers ndi (if t then notToggled else toggled) x.cgProc) = false)
  respected := { m := {}, act := configuredUl "PCell" "CG0" 10 3 0 0 0, cause := configuredUl "PCell" "CG0" 10 3 0 0 0,
                 did := [sets harqProcessId 1 "PCell", considers ndi toggled "PCell HARQ 1", delivers ulInfo "PCell" "PCell HARQ 1"] }
  broken := { m := {}, act := configuredUl "PCell" "CG0" 10 3 0 0 0 [overlapsPdcch], cause := configuredUl "PCell" "CG0" 10 3 0 0 0 [overlapsPdcch],
              did := [sets harqProcessId 1 "PCell", considers ndi toggled "PCell HARQ 1", delivers ulInfo "PCell" "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgDelivery.watch : Watch cgDelivery where read := readUlConfigured

/-- For a configured uplink grant without cg-RetransmissionTimer, the HARQ Process ID set for the first symbol of a transmission is ⌊CURRENT_symbol / periodicity⌋ modulo nrofHARQ-Processes, plus harq-ProcID-Offset2 when configured; for a multi-PUSCH configured grant, nrofSlotsInCG-Period × ⌊CURRENT_symbol / periodicity⌋ + ID_OFFSET instead of the floor,
with ID_OFFSET 0 for the first configured grant of the period and K for the K-th valid one after it. CURRENT_symbol counts symbols from SFN 0, and with cg-SDT-PeriodicityExt configured also the H-SFN, the periodicity being then cg-SDT-PeriodicityExt. -/
abbrev cgProcessId : Rule (Reaction .ulConfigured) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has cgRetxTimer x.config = false ∧ x.cgFormula.isSome ∧ (x.did.any fun a => a.verb == "sets" && a.name == harqProcessId) = true
  demands x := ∀ a ∈ x.did, a.verb = "sets" → a.name = harqProcessId → a.num = x.cgFormula
  respected := { m := { facts := [known "numberOfSlotsPerFrame" 20 "PCell", known "numberOfSymbolsPerSlot" 14 "PCell", configured "periodicity" [140] "CG0", configured "nrofHARQ-Processes" [4] "CG0"] },
                 act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0, did := [sets harqProcessId 3 "PCell", considers ndi toggled "PCell HARQ 3", delivers ulInfo "PCell" "PCell HARQ 3"] }
  broken := { m := { facts := [known "numberOfSlotsPerFrame" 20 "PCell", known "numberOfSymbolsPerSlot" 14 "PCell", configured "periodicity" [140] "CG0", configured "nrofHARQ-Processes" [4] "CG0"] },
              act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0, did := [sets harqProcessId 2 "PCell", considers ndi toggled "PCell HARQ 2", delivers ulInfo "PCell" "PCell HARQ 2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgProcessId.watch : Watch cgProcessId where read := readUlConfigured

/-- The HARQ processes available for a configured grant: name, whether it waits for a retransmission, priority value (`none`: no data). -/
def availableOf (m : Memory) : List (String × Bool × Option Int) :=
  (m.facts.filter fun f => f.verb == "is" && f.name == "HARQ process available for the configured grant").map fun f => (f.about, f.numbers.head? == some 1, f.numbers[1]?)
/-- `a` has a strictly higher priority than `b`: a smaller value; a process without data has the lowest. -/
def higherPrio (a b : Option Int) : Bool := match a, b with
  | some u, some v => u < v
  | some _, none => true
  | none, _ => false

/-- The selection of a HARQ Process ID by the UE for a configured grant with cg-RetransmissionTimer is right: among the available processes, with intraCG-Prioritization, none has a higher priority than the one chosen, and at equal priority a retransmission comes before an initial transmission;
without it, a retransmission comes before an initial transmission. -/
def cgChoiceRight (m : Memory) (chosen : String) : Bool :=
  let av := availableOf m
  match av.find? (·.1 == chosen) with
  | none => false
  | some (_, r, pr) =>
    if m.has "intraCG-Prioritization" then av.all fun (_, r', pr') => !higherPrio pr' pr && !(pr' == pr && r' && !r)
    else r || av.all fun (_, r', _) => !r'

/-- For a configured grant with cg-RetransmissionTimer, the UE chooses the HARQ Process ID among those available for the configuration: with intraCG-Prioritization, one of the highest priority (that of the logical channels multiplexed or that can be multiplexed in its MAC PDU, a process without such data coming last),
and at equal priority a retransmission before an initial transmission; without intraCG-Prioritization, a retransmission before an initial transmission. -/
abbrev cgRetxSelection : Rule (Reaction .ulConfigured) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := x.m.has cgRetxTimer x.config = true ∧ availableOf x.m ≠ [] ∧ (x.did.any fun a => a.verb == "sets" && a.name == harqProcessId) = true
  demands x := cgChoiceRight x.m x.cgProc = true
  respected := { m := { facts := [configured cgRetxTimer [] "CG0", availableProcess "PCell HARQ 1" true (some 3), availableProcess "PCell HARQ 2" false (some 3)] }, act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0,
                 did := [sets harqProcessId 1 "PCell", considers ndi toggled "PCell HARQ 1", delivers ulInfo "PCell" "PCell HARQ 1", considers cgUciNdi toggled "PCell HARQ 1"] }
  broken := { m := { facts := [configured cgRetxTimer [] "CG0", availableProcess "PCell HARQ 1" true (some 3), availableProcess "PCell HARQ 2" false (some 3)] }, act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0,
              did := [sets harqProcessId 2 "PCell", considers ndi toggled "PCell HARQ 2", delivers ulInfo "PCell" "PCell HARQ 2", considers cgUciNdi toggled "PCell HARQ 2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgRetxSelection.watch : Watch cgRetxSelection where read := readUlConfigured

/-- For a configured grant with cg-RetransmissionTimer, the NDI in the CG-UCI is toggled for a new transmission and not toggled for a retransmission. -/
abbrev cgUciToggle : Rule (Reaction .ulConfigured) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := x.m.has cgRetxTimer x.config = true ∧ x.cgDecision.isSome ∧ x.cgId.isSome
  demands x := ∀ d ∈ x.cgDecision, x.exactly (considers cgUciNdi toggled x.cgProc) (d == some true) = true ∧ x.exactly (considers cgUciNdi notToggled x.cgProc) (d != some true) = true
  respected := { m := { facts := [configured cgRetxTimer [] "CG0", previousUl "PCell HARQ 1" configuredGrant], timers := [(configuredGrantTimer, "PCell HARQ 1")] }, act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0,
                 did := [sets harqProcessId 1 "PCell", delivers ulInfo "PCell" "PCell HARQ 1", considers cgUciNdi notToggled "PCell HARQ 1"] }
  broken := { m := { facts := [configured cgRetxTimer [] "CG0", previousUl "PCell HARQ 1" configuredGrant], timers := [(configuredGrantTimer, "PCell HARQ 1")] }, act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0,
              did := [sets harqProcessId 1 "PCell", delivers ulInfo "PCell" "PCell HARQ 1", considers cgUciNdi toggled "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgUciToggle.watch : Watch cgUciToggle where read := readUlConfigured

/-! ## Prioritization between overlapping grants (lch-basedPrioritization) -/

/-- The entity decides on an uplink grant delivered to the HARQ entity whose PUSCH lower layers can transmit: `kind` (`macRarGrant`, `fallbackRarGrant`, `tcRnti`, `msgAPayload`, `cRnti`, `csRnti` for NDI 1, `configuredGrant`), the HARQ process, and the priority of the grant
(the highest priority of the logical channels multiplexed or that can be multiplexed in its MAC PDU, as `availableProcess` says; `none` when there is no such data). For two grants of one PDCCH with spatial multiplexing, one decision serves both. -/
def decides (kind p : String) (prio : Option Int) : Act := { verb := "decides on an uplink grant", name := kind, about := p, numbers := prio.toList }
/-- Another uplink grant whose PUSCH duration overlaps: its kind, process, priority, whether it was already de-prioritized, whether it is in the same BWP, whether it is a configured grant with autonomousTx whose PUSCH has already started. -/
def overlapGrant (kind p : String) (prio : Option Int) (deprioritized sameBwp autoStarted : Bool) : Act :=
  { verb := "is", name := "overlapping uplink grant", value := kind, about := p, numbers := [if deprioritized then 1 else 0, if sameBwp then 1 else 0, if autoStarted then 1 else 0] ++ prio.toList }
/-- An SR transmission of an SR configuration whose PUCCH resource overlaps: whether it was already de-prioritized, whether its simultaneous transmission with the grant is allowed by simultaneousPUCCH-PUSCH or a like parameter, and the priority of the logical channel that triggered the SR. -/
def overlapSr (cfg : String) (deprioritized simultaneous : Bool) (prio : Int) : Act :=
  { verb := "is", name := "overlapping SR transmission", about := cfg, numbers := [if deprioritized then 1 else 0, if simultaneous then 1 else 0, prio] }
def prioritized := "prioritized"
def deprioritized := "de-prioritized"
def srTransmission := "SR transmission"

/-- The overlapping grants: kind, process, priority, de-prioritized, same BWP, autonomousTx started. -/
def overlapsOf (m : Memory) : List (String × String × Option Int × Bool × Bool × Bool) :=
  (m.facts.filter fun f => f.verb == "is" && f.name == "overlapping uplink grant").map fun f => (f.value, f.about, f.numbers[3]?, f.numbers[0]? == some 1, f.numbers[1]? == some 1, f.numbers[2]? == some 1)
def srOverlapsOf (m : Memory) : List (String × Bool × Bool × Int) :=
  (m.facts.filter fun f => f.verb == "is" && f.name == "overlapping SR transmission").map fun f => (f.about, f.numbers[0]? == some 1, f.numbers[1]? == some 1, (f.numbers[2]?).getD 0)

def readDecision := look (reacting .grantDecision (causeIs "decides on an uplink grant"))

/-- Whether the grant is to be prioritized: always for a grant of a Random Access Response, of the TEMPORARY_C-RNTI or of the MSGA payload; for the C-RNTI or the CS-RNTI, when no overlapping configured grant of the same BWP, not de-prioritized, has a higher priority;
for a configured grant, when no other overlapping configured grant of the BWP has a higher priority and no overlapping grant of the C-RNTI or the CS-RNTI has a higher or equal one; and in both last cases when no overlapping SR, not de-prioritized and not allowed together with the grant, was triggered by a logical channel of higher priority than the grant. -/
def grantWins (x : Reaction .grantDecision) : Bool :=
  let k := x.act.name; let pr := x.act.numbers.head?
  let live := (overlapsOf x.m).filter fun (_, _, _, dep, same, _) => !dep && same
  let srOk := (srOverlapsOf x.m).all fun (_, dep, sim, lp) => dep || sim || !higherPrio (some lp) pr
  if k == macRarGrant || k == fallbackRarGrant || k == tcRnti || k == msgAPayload then true
  else if k == cRnti || k == csRnti then srOk && live.all fun (k', _, pr', _, _, _) => !(k' == configuredGrant && higherPrio pr' pr)
  else if k == configuredGrant then srOk && live.all fun (k', _, pr', _, _, _) => !(k' == configuredGrant && higherPrio pr' pr) && !((k' == cRnti || k' == csRnti) && !higherPrio pr pr')
  else false

/-- What a prioritized grant asks: the other overlapping grants are de-prioritized, those configured with autonomousTx whose PUSCH has started have their configuredGrantTimer and cg-RetransmissionTimer stopped, and the overlapping SR transmissions are de-prioritized unless allowed together with the grant (for a grant of the C-RNTI, the CS-RNTI or a configured one). -/
def winnerDeeds (x : Reaction .grantDecision) : List Act :=
  ((overlapsOf x.m).flatMap fun (_, p, _, _, _, auto) => considers uplinkGrant deprioritized p :: (if auto then [stops configuredGrantTimer p, stops cgRetxTimer p] else []))
  ++ (if x.act.name == cRnti || x.act.name == csRnti || x.act.name == configuredGrant then (srOverlapsOf x.m).filterMap fun (c, _, sim, _) => if sim then none else some (considers srTransmission deprioritized c) else [])

/-- With lch-basedPrioritization, an uplink grant delivered to the HARQ entity whose PUSCH lower layers can transmit is considered prioritized exactly when: it comes from a Random Access Response, is for the TEMPORARY_C-RNTI or for the MSGA payload;
or it is for the C-RNTI or the CS-RNTI with NDI 1, no overlapping configured grant of the same BWP not already de-prioritized has a higher priority, and no overlapping SR not already de-prioritized and not allowed together with it was triggered by a logical channel of higher priority than the grant;
or it is a configured grant, no other overlapping configured grant of the same BWP so has a higher priority, no overlapping grant for the C-RNTI or the CS-RNTI with NDI 1 so has a higher or equal priority, and no SR as above.
A grant of the C-RNTI, the CS-RNTI or a configured one so prioritized makes the other overlapping grants de-prioritized, stops configuredGrantTimer and cg-RetransmissionTimer of a de-prioritized configured grant with autonomousTx whose PUSCH has started, and de-prioritizes the overlapping SR transmissions except those allowed together with it. -/
abbrev grantPrioritization : Rule (Reaction .grantDecision) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has "lch-basedPrioritization" = true
  demands x := x.exactly (considers uplinkGrant prioritized x.act.about) (grantWins x) = true
    ∧ (!grantWins x || x.act.name == macRarGrant || x.act.name == fallbackRarGrant || x.act.name == tcRnti || x.act.name == msgAPayload || x.meets (winnerDeeds x)) = true
    ∧ ((srOverlapsOf x.m).all fun (c, _, sim, _) => !sim || !x.does (considers srTransmission deprioritized c)) = true
  respected := { m := { facts := [configured "lch-basedPrioritization", overlapGrant configuredGrant "PCell HARQ 2" (some 5) false true true] }, act := decides cRnti "PCell HARQ 0" (some 3), cause := decides cRnti "PCell HARQ 0" (some 3),
                 did := [considers uplinkGrant prioritized "PCell HARQ 0", considers uplinkGrant deprioritized "PCell HARQ 2", stops configuredGrantTimer "PCell HARQ 2", stops cgRetxTimer "PCell HARQ 2"] }
  broken := { m := { facts := [configured "lch-basedPrioritization", overlapGrant configuredGrant "PCell HARQ 2" (some 1) false true true] }, act := decides cRnti "PCell HARQ 0" (some 3), cause := decides cRnti "PCell HARQ 0" (some 3),
              did := [considers uplinkGrant prioritized "PCell HARQ 0", considers uplinkGrant deprioritized "PCell HARQ 2", stops configuredGrantTimer "PCell HARQ 2", stops cgRetxTimer "PCell HARQ 2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def grantPrioritization.watch : Watch grantPrioritization where read := readDecision

/-- The PUSCH transmission of a configured uplink grant on this HARQ process is cancelled, `by CI-RNTI` or `by a high PHY-priority PUCCH transmission`. -/
def grantCancelled (p how : String) : Act := { verb := "has its PUSCH cancelled", name := how, about := p }
/-- The configured grant of the HARQ process is configured with autonomousTx. -/
def autonomousOf (p : String) : Act := fact "configured with autonomousTx" "" p

def readCancelled := look (reacting .grantCancelled (causeIs "has its PUSCH cancelled"))

/-- With lch-basedPrioritization, a configured uplink grant whose PUSCH transmission is cancelled by CI-RNTI or by a high PHY-priority PUCCH transmission is considered de-prioritized; when it is configured with autonomousTx, configuredGrantTimer and cg-RetransmissionTimer of its HARQ process stop if they run. -/
abbrev cancelledGrant : Rule (Reaction .grantCancelled) where
  sources := [⟨"38.321", "5.4.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has "lch-basedPrioritization" = true
  demands x := x.fulfils (considers uplinkGrant deprioritized x.act.about) = true
    ∧ (!x.m.is (autonomousOf x.act.about) || ([configuredGrantTimer, cgRetxTimer].all fun t => !x.m.runs t x.act.about || x.fulfils (stops t x.act.about))) = true
  respected := { m := { facts := [configured "lch-basedPrioritization", autonomousOf "PCell HARQ 2"], timers := [(configuredGrantTimer, "PCell HARQ 2")] }, act := grantCancelled "PCell HARQ 2" "by CI-RNTI", cause := grantCancelled "PCell HARQ 2" "by CI-RNTI",
                 did := [considers uplinkGrant deprioritized "PCell HARQ 2", stops configuredGrantTimer "PCell HARQ 2"] }
  broken := { m := { facts := [configured "lch-basedPrioritization", autonomousOf "PCell HARQ 2"], timers := [(configuredGrantTimer, "PCell HARQ 2")] }, act := grantCancelled "PCell HARQ 2" "by CI-RNTI", cause := grantCancelled "PCell HARQ 2" "by CI-RNTI",
              did := [considers uplinkGrant deprioritized "PCell HARQ 2"], omitted := [stops configuredGrantTimer "PCell HARQ 2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancelledGrant.watch : Watch cancelledGrant where read := readCancelled

end FiveG.Mac
