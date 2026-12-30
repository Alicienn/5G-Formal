import FiveG.NrRrc.ReleaseSuspend

/-! The actions upon going to RRC_IDLE (38.331 5.3.11), and the steps that they share with the suspension of 5.3.8.3.

## How the call is read

Other clauses call 5.3.11 with the deed `goesToIdle cause`; its steps follow in the same turn. The rules of this file judge the deeds of a turn written after that call (`idleTurn`). What triggered the call is the cause of the turn: an RRCRelease (`idleByRelease`), an inter-RAT cell reselection or selection (`idleExcepted`), an expiry, and so on.
A step that both clauses ask is one rule over the two cases (`releaseOrIdle`), citing both. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-- To write a situation shortly: this deed after the call of 5.3.11 with cause 'other', on the expiry of T346g. -/
def idleAfter {l : List Act} (deed : Act) (known : List Act := []) (done : Bool := true) (cause : Act := expires t346g) : RrcDeed l :=
  { deed := deed, done := done, cause := cause, known := known, earlier := [goesToIdle causeOther], sent := sentBy deed }

/-! ## Steps of both clauses -/

def releaseRemovesCondReconfig := discarding "entries of VarConditionalReconfig of the MCG and the SCG"
def releaseCommonDeeds : List Act := [ltmRelease, releaseRemovesCondReconfig, removesSecurityCellSet, removesCondTriggerMeasurements, discardsCsiLogs]

/-- On suspension and on going to RRC_IDLE, the UE releases the LTM configuration of the MCG and the SCG (5.3.5.18.7), empties VarConditionalReconfig of both, removes servingSecurityCellSetId, removes the measurements of condTriggerConfig reports from VarMeasConfig, and discards the logged entries of VarCSI-LogMeasReport. -/
abbrev releaseCommonSteps : Rule (RrcDeed releaseCommonDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseOrIdle x = true ∧ x.deed ∈ releaseCommonDeeds
  demands x := x.done = true
  respected := idleAfter ltmRelease
  broken := releaseSuspendAt [] discardsCsiLogs (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseCommonSteps.watch : Watch releaseCommonSteps where read := rrcDeeds releaseCommonDeeds

def releaseFwdConfig := configuredWith "ncr-FwdConfig"
def releasePeriodicFwd := configuredWith "periodic forwarding resources in ncr-FwdConfig"
def releaseFwdPeriodic := tellsFwd "continue forwarding only on the configured periodic forwarding resource sets"
def releaseFwdDeeds : List Act := [ceaseForwarding, releaseFwdPeriodic]
/-- What NCR-Fwd is told. On suspension, an NCR-MT with ncr-FwdConfig tells it to forward only on its periodic resources, if it has some, and else to cease. Going to RRC_IDLE, an NCR-MT tells it to cease. -/
def releaseFwdAsks {l : List Act} (x : RrcDeed l) : Bool :=
  (releaseSuspendTurn x && x.is ncrMt && x.is releaseFwdConfig && ((x.is releasePeriodicFwd && x.deed == releaseFwdPeriodic) || (x.isNot releasePeriodicFwd && x.deed == ceaseForwarding))) ||
    (idleTurn x && x.is ncrMt && x.deed == ceaseForwarding)

/-- On suspension, an NCR-MT with ncr-FwdConfig tells NCR-Fwd to go on forwarding only on the periodic forwarding resources, if ncr-FwdConfig has them, and else to cease forwarding; going to RRC_IDLE, an NCR-MT tells NCR-Fwd to cease forwarding. -/
abbrev releaseForwarding : Rule (RrcDeed releaseFwdDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseFwdAsks x = true
  demands x := x.done = true
  respected := idleAfter ceaseForwarding [ncrMt]
  broken := releaseSuspendAt [] releaseFwdPeriodic [ncrMt, releaseFwdConfig, releasePeriodicFwd] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseForwarding.watch : Watch releaseForwarding where read := rrcDeeds releaseFwdDeeds

/-- On suspension, the branch of ncr-FwdConfig that does not hold is left out. -/
abbrev releaseForwardingNotOther : Rule (RrcDeed releaseFwdDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseFwdAsks x = false ∧ releaseSuspendTurn x = true ∧ x.is ncrMt ∧ x.is releaseFwdConfig ∧ x.deed ∈ releaseFwdDeeds
  demands x := x.done = false
  respected := releaseSuspendAt [] ceaseForwarding [ncrMt, releaseFwdConfig, releasePeriodicFwd] (done := false)
  broken := releaseSuspendAt [] ceaseForwarding [ncrMt, releaseFwdConfig, releasePeriodicFwd]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseForwardingNotOther.watch : Watch releaseForwardingNotOther where read := rrcDeeds releaseFwdDeeds

def releaseRanVisibleDeeds : List Act := [ranVisibleForward, ranVisibleDiscard, ranVisibleProcedure]

/-- On suspension and on going to RRC_IDLE, for each application layer measurement configuration with appLayerIdleInactiveConfig, the UE forwards measConfigAppLayerId and tells upper layers that the RAN visible configuration is released, discards the RAN visible reports from upper layers, and initiates 5.5b.1.2. -/
abbrev releaseRanVisible : Rule (RrcDeed releaseRanVisibleDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseOrIdle x = true ∧ x.is appLayerWithIdle ∧ x.deed ∈ releaseRanVisibleDeeds
  demands x := x.done = true
  respected := idleAfter ranVisibleProcedure [appLayerWithIdle]
  broken := releaseSuspendAt [] ranVisibleDiscard [appLayerWithIdle] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseRanVisible.watch : Watch releaseRanVisible where read := rrcDeeds releaseRanVisibleDeeds

/-- Each step of the indirect paths, with the fact that asks it. -/
def releasePathSteps : List (Act × Act) :=
  [(slIndirectPath, releasesSlIndirectIds), (slIndirectPath, pc5ReleaseOfIndirectPath), (n3cIndirectPath, releasing "n3c-IndirectPathAddChange"), (n3cIndirectPath, nonGppUnused),
    (n3cRelay, releasing "n3c-IndirectPathConfigRelay"), (n3cRelay, nonGppUnused)]
def releasePathDeeds : List Act := [releasesSlIndirectIds, pc5ReleaseOfIndirectPath, releasing "n3c-IndirectPathAddChange", nonGppUnused, releasing "n3c-IndirectPathConfigRelay"]

/-- On suspension and on going to RRC_IDLE: with an SL indirect path, the UE releases the cell identity and relay UE ID of sl-IndirectPathAddChange and asks upper layers to release the PC5 unicast link of that path; with an N3C indirect path, it releases n3c-IndirectPathAddChange; as N3C relay UE, it releases n3c-IndirectPathConfigRelay; in both N3C cases it considers the non-3GPP connection unused. -/
abbrev releaseIndirectPaths : Rule (RrcDeed releasePathDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseOrIdle x = true ∧ releasePathSteps.any (fun (f, d) => x.is f && x.deed == d)
  demands x := x.done = true
  respected := idleAfter nonGppUnused [n3cRelay]
  broken := releaseSuspendAt [] pc5ReleaseOfIndirectPath [slIndirectPath] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIndirectPaths.watch : Watch releaseIndirectPaths where read := rrcDeeds releasePathDeeds

def releaseWaitDeeds : List Act := [starts t302, barringExceptZeroAndTwo]
/-- An RRCRelease with waitTime triggered the steps. -/
def releaseWaitAsks {l : List Act} (x : RrcDeed l) : Bool := idleByRelease x && (idleReleaseMsg x).has waitTime

/-- With waitTime in the RRCRelease, on suspension and on going to RRC_IDLE because of it, the UE starts T302 with waitTime and tells upper layers that access barring applies to all access categories but 0 and 2. -/
abbrev releaseWaitTime : Rule (RrcDeed releaseWaitDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseWaitAsks x = true ∧ releaseOrIdle x = true ∧ x.deed ∈ releaseWaitDeeds
  demands x := x.done = true
  respected := releaseSuspendAt [(waitTime, "10")] (starts t302)
  broken := { (releaseAt (releaseMsg [(waitTime, "10")]) barringExceptZeroAndTwo (done := false) : RrcDeed releaseWaitDeeds) with earlier := [goesToIdle causeOther] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseWaitTime.watch : Watch releaseWaitTime where read := rrcDeeds releaseWaitDeeds

/-- On suspension without waitTime, the UE neither starts T302 nor tells upper layers of that barring. -/
abbrev releaseNoWaitTime : Rule (RrcDeed releaseWaitDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseWaitAsks x = false ∧ releaseSuspendTurn x = true ∧ x.deed ∈ releaseWaitDeeds
  demands x := x.done = false
  respected := releaseSuspendAt [] (starts t302) (done := false)
  broken := releaseSuspendAt [] barringExceptZeroAndTwo
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseNoWaitTime.watch : Watch releaseNoWaitTime where read := rrcDeeds releaseWaitDeeds

def releaseBarringDeeds : List Act := [stops t390, alleviationActions]

/-- On suspension and on going to RRC_IDLE, a UE whose T390 runs stops it for all access categories and performs the actions of 5.3.14.4. -/
abbrev releaseStopsT390 : Rule (RrcDeed releaseBarringDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseOrIdle x = true ∧ x.runs t390 ∧ x.deed ∈ releaseBarringDeeds
  demands x := x.done = true
  respected := idleAfter (stops t390) [timerRuns t390]
  broken := releaseSuspendAt [] alleviationActions [timerRuns t390] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseStopsT390.watch : Watch releaseStopsT390 where read := rrcDeeds releaseBarringDeeds

/-- Going to RRC_IDLE for another reason than an RRCRelease with waitTime, a UE whose T302 runs performs the actions of 5.3.14.4 (it stops T302 too, by `idleStopsT302`). -/
abbrev idleAlleviatesT302 : Rule (RrcDeed releaseBarringDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleTurn x = true ∧ x.runs t302 ∧ (idleByRelease x && (idleReleaseMsg x).has waitTime) = false ∧ x.deed = alleviationActions
  demands x := x.done = true
  respected := idleAfter alleviationActions [timerRuns t302]
  broken := idleAfter alleviationActions [timerRuns t302] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleAlleviatesT302.watch : Watch idleAlleviatesT302 where read := rrcDeeds releaseBarringDeeds

/-! ## Timers -/

def idleTimers : List String := [t300, t301, t302, t304, t310, t311, t312, t316, t319, t319a, t320, t325, t330, t331, t342, t345, t346g, t348, t350, t380, t390, t400, t421, t430]
def idleStops : List Act := idleTimers.map (stops ·)
/-- The timers that the step "stop all timers" leaves running. -/
def idleExempt (t : String) : Bool := [t302, t320, t325, t330, t331, t400, t430].contains t
/-- Of those, the ones that no other step of 5.3.11 stops: T320 unless the UE leaves RRC_INACTIVE for another reason than RRCRelease. -/
def idleKeptName (t : String) (t320Asked : Bool) : Bool := [t325, t330, t331, t400].contains t || (t == t320 && !t320Asked)
/-- The UE leaves RRC_INACTIVE, and not because of an RRCRelease: T320 is to be stopped, the stored priorities discarded. -/
def idleLeavesOtherwise {l : List Act} (x : RrcDeed l) : Bool := x.inState inactiveState && !idleByRelease x
/-- The timer of the deed was stopped earlier in the turn. -/
def idleStoppedEarlier {l : List Act} (x : RrcDeed l) : Bool := x.earlier.any fun a => a.verb == (stops "").verb && a.name == x.deed.name

/-- Going to RRC_IDLE, the UE stops every timer that runs but T302, T320, T325, T330, T331, T400 and T430. -/
abbrev idleStopsTimers : Rule (RrcDeed idleStops) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleExempt x.deed.name = false ∧ idleTurn x = true ∧ x.deed ∈ idleStops ∧ x.runs x.deed.name ∧ idleStoppedEarlier x = false
  demands x := x.done = true
  respected := idleAfter (stops t310) [timerRuns t310]
  broken := idleAfter (stops t380) [timerRuns t380] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleStopsTimers.watch : Watch idleStopsTimers where read := rrcDeeds idleStops

/-- Going to RRC_IDLE, the UE does not stop T325, T330, T331 or T400, nor T320 unless it leaves RRC_INACTIVE for another reason than RRCRelease. T302 is stopped by its own step, and T430 at the choice of the UE. -/
abbrev idleKeepsTimers : Rule (RrcDeed idleStops) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleExempt x.deed.name = true ∧ idleKeptName x.deed.name (idleLeavesOtherwise x) = true ∧ idleTurn x = true ∧ x.deed ∈ idleStops
  demands x := x.done = false
  respected := idleAfter (stops t325) [timerRuns t325] (done := false)
  broken := idleAfter (stops t320) [timerRuns t320]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleKeepsTimers.watch : Watch idleKeepsTimers where read := rrcDeeds idleStops

/-- Going to RRC_IDLE, a UE whose T302 runs stops it, whatever triggered the call. -/
abbrev idleStopsT302 : Rule (RrcDeed idleStops) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = stops t302 ∧ idleTurn x = true ∧ x.runs t302
  demands x := x.done = true
  respected := idleAfter (stops t302) [timerRuns t302]
  broken := idleAfter (stops t302) [timerRuns t302] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleStopsT302.watch : Watch idleStopsT302 where read := rrcDeeds idleStops

/-- A UE that leaves RRC_INACTIVE for another reason than RRCRelease stops T320 if it runs. -/
abbrev idleStopsT320 : Rule (RrcDeed idleStops) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = stops t320 ∧ idleLeavesOtherwise x = true ∧ idleTurn x = true ∧ x.runs t320
  demands x := x.done = true
  respected := idleAfter (stops t320) [timerRuns t320, inRrc inactiveState]
  broken := idleAfter (stops t320) [timerRuns t320, inRrc inactiveState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleStopsT320.watch : Watch idleStopsT320 where read := rrcDeeds idleStops

/-- Stopping T430 when going to RRC_INACTIVE or to RRC_IDLE is left to the UE (NOTE 4 of 5.3.8.3, NOTE 2 of 5.3.11). -/
abbrev releaseMayStopT430 : Rule (RrcDeed idleStops) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.deed = stops t430 ∧ releaseOrIdle x = true
  demands x := x.done = true
  respected := idleAfter (stops t430) [timerRuns t430]
  broken := idleAfter (stops t430) [timerRuns t430] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseMayStopT430.watch : Watch releaseMayStopT430 where read := rrcDeeds idleStops

/-! ## Entering the state -/

def releaseEntryDeeds : List Act := [entersRrc idleState, entersRrc inactiveState, cellSelection, relaySelection]
/-- The cases where the UE selects a cell or a relay: on suspension, and going to RRC_IDLE outside the excepted inter-RAT cases. -/
def releaseSelects {l : List Act} (x : RrcDeed l) : Bool := releaseSuspendTurn x || (idleTurn x && !idleExcepted x)

/-- On suspension the UE enters RRC_INACTIVE. -/
abbrev releaseEntersInactive : Rule (RrcDeed releaseEntryDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSuspendTurn x = true ∧ x.deed = entersRrc inactiveState
  demands x := x.done = true
  respected := releaseSuspendAt [] (entersRrc inactiveState)
  broken := releaseSuspendAt [] (entersRrc inactiveState) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseEntersInactive.watch : Watch releaseEntersInactive where read := rrcDeeds releaseEntryDeeds

/-- Going to RRC_IDLE, the UE enters RRC_IDLE, unless the call comes from an inter-RAT cell reselection in RRC_INACTIVE or RRC_IDLE, from the selection of an inter-RAT cell while T311 ran, or from the selection of an E-UTRA cell for EPS fallback for IMS voice. -/
abbrev idleEntersIdle : Rule (RrcDeed releaseEntryDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleExcepted x = false ∧ idleTurn x = true ∧ x.deed = entersRrc idleState
  demands x := x.done = true
  respected := idleAfter (entersRrc idleState)
  broken := idleAfter (entersRrc idleState) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleEntersIdle.watch : Watch idleEntersIdle where read := rrcDeeds releaseEntryDeeds

/-- In those cases, a UE not capable of L2 U2N Remote UE performs cell selection as 38.304 says. -/
abbrev releaseSelectsCell : Rule (RrcDeed releaseEntryDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = cellSelection ∧ x.isNot remoteCapable ∧ releaseSelects x = true
  demands x := x.done = true
  respected := idleAfter cellSelection
  broken := releaseSuspendAt [] cellSelection (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSelectsCell.watch : Watch releaseSelectsCell where read := rrcDeeds releaseEntryDeeds

/-- A UE capable of L2 U2N Remote UE performs cell selection, relay selection as 5.8.15.3 says, or both. -/
abbrev releaseMaySelect : Rule (RrcDeed releaseEntryDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.deed ∈ [cellSelection, relaySelection] ∧ x.is remoteCapable ∧ releaseSelects x = true
  demands x := x.done = true
  respected := idleAfter relaySelection [remoteCapable]
  broken := idleAfter relaySelection [remoteCapable] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseMaySelect.watch : Watch releaseMaySelect where read := rrcDeeds releaseEntryDeeds

/-- A UE not capable of L2 U2N Remote UE does not perform relay selection. -/
abbrev releaseNoRelaySelection : Rule (RrcDeed releaseEntryDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = relaySelection ∧ x.isNot remoteCapable ∧ releaseSelects x = true
  demands x := x.done = false
  respected := idleAfter relaySelection (done := false)
  broken := releaseSuspendAt [] relaySelection
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseNoRelaySelection.watch : Watch releaseNoRelaySelection where read := rrcDeeds releaseEntryDeeds

/-- In the excepted inter-RAT cases, 5.3.11 neither enters RRC_IDLE nor selects a cell or a relay. -/
abbrev idleStaysWhenExcepted : Rule (RrcDeed releaseEntryDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleExcepted x = true ∧ idleTurn x = true ∧ x.deed ∈ [entersRrc idleState, cellSelection, relaySelection]
  demands x := x.done = false
  respected := idleAfter cellSelection (cause := idleEpsFallbackCell) (done := false)
  broken := idleAfter (entersRrc idleState) (cause := idleInterRatWhileT311)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleStaysWhenExcepted.watch : Watch idleStaysWhenExcepted where read := rrcDeeds releaseEntryDeeds

/-! ## The other steps of 5.3.11 -/

def idleRnaFalse := setsValue "pendingRNA-Update" "false"
def idleFirstDeeds : List Act := [macReset, idleRnaFalse]

/-- Going to RRC_IDLE, the UE resets MAC, and sets pendingRNA-Update to false if it is true. -/
abbrev idleFirstSteps : Rule (RrcDeed idleFirstDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleTurn x = true ∧ (x.deed = macReset ∨ (x.value "pendingRNA-Update" = some "true" ∧ x.deed = idleRnaFalse))
  demands x := x.done = true
  respected := idleAfter macReset
  broken := { (idleAfter idleRnaFalse (done := false) : RrcDeed idleFirstDeeds) with values := [("pendingRNA-Update", "true")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleFirstSteps.watch : Watch idleFirstSteps where read := rrcDeeds idleFirstDeeds

def idleDropsPriorities := discarding "cell reselection priority information of cellReselectionPriorities"
def idleInactiveDeeds : List Act := [idleDropsPriorities, sdtOver]

/-- A UE that leaves RRC_INACTIVE discards its stored priorities of cellReselectionPriorities, unless an RRCRelease triggered the call, and ends an ongoing SDT procedure. -/
abbrev idleLeavesInactive : Rule (RrcDeed idleInactiveDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleTurn x = true ∧
    ((idleLeavesOtherwise x = true ∧ x.is releaseDedicatedPriorities ∧ x.deed = idleDropsPriorities) ∨ (x.inState inactiveState ∧ x.is sdtOngoing ∧ x.deed = sdtOver))
  demands x := x.done = true
  respected := idleAfter sdtOver [inRrc inactiveState, sdtOngoing]
  broken := idleAfter idleDropsPriorities [inRrc inactiveState, releaseDedicatedPriorities] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleLeavesInactive.watch : Watch idleLeavesInactive where read := rrcDeeds idleInactiveDeeds

/-- A UE that does not leave RRC_INACTIVE, or leaves it because of an RRCRelease, keeps the priorities of cellReselectionPriorities. -/
abbrev idleKeepsPriorities : Rule (RrcDeed idleInactiveDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleLeavesOtherwise x = false ∧ idleTurn x = true ∧ x.deed = idleDropsPriorities
  demands x := x.done = false
  respected := idleAfter idleDropsPriorities [inConnected, releaseDedicatedPriorities] (done := false)
  broken := idleAfter idleDropsPriorities [inConnected, releaseDedicatedPriorities]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleKeepsPriorities.watch : Watch idleKeepsPriorities where read := rrcDeeds idleInactiveDeeds

/-- Each clearing step, with the fact it needs, if any. -/
def idleClearSteps : List (Option Act × Act) :=
  [(some (hasInfoIn "UE Inactive AS context"), discarding "UE Inactive AS context"), (some (configuredWith suspendConfig), releasing suspendConfig),
    (some (configuredWith "aerial-Config"), releasing "aerial-Config"), (none, discarding "KgNB, S-KgNB, S-KeNB, KRRCenc, KRRCint, KUPint and KUPenc keys"),
    (none, releasing "all radio resources: RLC, BAP, MAC configuration, PDCP and SDAP of the established RBs but broadcast MRBs, BH, Uu Relay and PC5 Relay RLC channels, SRAP entity"),
    (none, discarding "segments of segmented RRC messages stored by 5.7.6.3")]
def idleClearDeeds : List Act := idleClearSteps.map (·.2)

/-- Going to RRC_IDLE, the UE discards its UE Inactive AS context and releases suspendConfig and aerial-Config, those it has; discards its AS keys; releases all radio resources but those of broadcast MRBs; discards the stored segments of RRC messages. -/
abbrev idleClears : Rule (RrcDeed idleClearDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleTurn x = true ∧ idleClearSteps.any (fun (f, d) => (f.all x.is) && x.deed == d)
  demands x := x.done = true
  respected := idleAfter (discarding "UE Inactive AS context") [hasInfoIn "UE Inactive AS context"]
  broken := idleAfter (discarding "KgNB, S-KgNB, S-KeNB, KRRCenc, KRRCint, KUPint and KUPenc keys") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleClears.watch : Watch idleClears where read := rrcDeeds idleClearDeeds

def idleCauses : List String := [causeOther, causeFailure, "RRC Resume failure"]
def idleToUpper (c : String) := informsUpper "release of the RRC connection" c
def idleUpperDeeds : List Act := idleCauses.map idleToUpper

/-- Going to RRC_IDLE, the UE tells upper layers that the RRC connection is released, with the release cause of the call. -/
abbrev idleTellsUpper : Rule (RrcDeed idleUpperDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleTurn x = true ∧ x.deed ∈ idleUpperDeeds
  demands x := x.done = true ∧ x.didEarlier (goesToIdle x.deed.value)
  respected := idleAfter (idleToUpper causeOther)
  broken := idleAfter (idleToUpper causeFailure)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleTellsUpper.watch : Watch idleTellsUpper where read := rrcDeeds idleUpperDeeds

def idleAppLayerDeeds : List Act := [appLayerForward, appLayerRelease, appLayerDiscardReports, appLayerNotReporting]

/-- Going to RRC_IDLE, for each application layer measurement configuration without appLayerIdleInactiveConfig, the UE forwards measConfigAppLayerId and tells upper layers of its release, releases it, discards the reports not fully submitted to lower layers, and stops taking itself as configured to send reports for it. -/
abbrev idleAppLayer : Rule (RrcDeed idleAppLayerDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := idleTurn x = true ∧ x.is appLayerWithoutIdle ∧ x.deed ∈ idleAppLayerDeeds
  demands x := x.done = true
  respected := idleAfter appLayerRelease [appLayerWithoutIdle]
  broken := idleAfter appLayerNotReporting [appLayerWithoutIdle] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleAppLayer.watch : Watch idleAppLayer where read := rrcDeeds idleAppLayerDeeds

/-! ## Pairs -/

theorem releaseForwarding_apart_releaseForwardingNotOther : Apart releaseForwarding releaseForwardingNotOther := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k.1)⟩
def releaseStopsT390_with_idleAlleviatesT302 : Agree releaseStopsT390 idleAlleviatesT302 := ⟨idleAfter alleviationActions [timerRuns t302, timerRuns t390], by decide +kernel⟩

theorem idleStopsTimers_apart_idleKeepsTimers : Apart idleStopsTimers idleKeepsTimers := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem idleStopsTimers_apart_idleStopsT302 : Apart idleStopsTimers idleStopsT302 := ⟨fun _ h k => by have e := h.1; rw [k.1] at e; exact absurd e (by decide +kernel)⟩
theorem idleStopsTimers_apart_idleStopsT320 : Apart idleStopsTimers idleStopsT320 := ⟨fun _ h k => by have e := h.1; rw [k.1] at e; exact absurd e (by decide +kernel)⟩
theorem idleStopsTimers_apart_releaseMayStopT430 : Apart idleStopsTimers releaseMayStopT430 := ⟨fun _ h k => by have e := h.1; rw [k.1] at e; exact absurd e (by decide +kernel)⟩
theorem idleKeepsTimers_apart_idleStopsT302 : Apart idleKeepsTimers idleStopsT302 :=
  ⟨fun x h k => by have e := h.2.1; rw [k.1] at e; cases b : idleLeavesOtherwise x <;> rw [b] at e <;> exact absurd e (by decide +kernel)⟩
theorem idleKeepsTimers_apart_idleStopsT320 : Apart idleKeepsTimers idleStopsT320 :=
  ⟨fun _ h k => by have e := h.2.1; rw [k.1, k.2.1] at e; exact absurd e (by decide +kernel)⟩
theorem idleKeepsTimers_apart_releaseMayStopT430 : Apart idleKeepsTimers releaseMayStopT430 :=
  ⟨fun x h k => by have e := h.2.1; rw [k.1] at e; cases b : idleLeavesOtherwise x <;> rw [b] at e <;> exact absurd e (by decide +kernel)⟩
theorem idleStopsT302_apart_idleStopsT320 : Apart idleStopsT302 idleStopsT320 := ⟨fun x h k => releaseDeedsDiffer x h.1 k.1 (by decide +kernel)⟩
theorem idleStopsT302_apart_releaseMayStopT430 : Apart idleStopsT302 releaseMayStopT430 := ⟨fun x h k => releaseDeedsDiffer x h.1 k.1 (by decide +kernel)⟩
theorem idleStopsT320_apart_releaseMayStopT430 : Apart idleStopsT320 releaseMayStopT430 := ⟨fun x h k => releaseDeedsDiffer x h.1 k.1 (by decide +kernel)⟩

/-- The UE does not select in the excepted cases. -/
theorem releaseSelectsNotExcepted {l : List Act} (x : RrcDeed l) (h : idleExcepted x = true) (k : idleTurn x = true) : releaseSelects x = false := by
  simp [releaseSelects, releaseSuspendTurn, h, k]

theorem releaseEntersInactive_apart_idleEntersIdle : Apart releaseEntersInactive idleEntersIdle := ⟨fun x h k => releaseDeedsDiffer x h.2 k.2.2 (by decide +kernel)⟩
theorem releaseEntersInactive_apart_releaseSelectsCell : Apart releaseEntersInactive releaseSelectsCell := ⟨fun x h k => releaseDeedsDiffer x h.2 k.1 (by decide +kernel)⟩
theorem releaseEntersInactive_apart_releaseMaySelect : Apart releaseEntersInactive releaseMaySelect := ⟨fun _ h k => by have e := k.1; rw [h.2] at e; exact absurd e (by decide +kernel)⟩
theorem releaseEntersInactive_apart_idleStaysWhenExcepted : Apart releaseEntersInactive idleStaysWhenExcepted := ⟨fun _ h k => by have e := k.2.2; rw [h.2] at e; exact absurd e (by decide +kernel)⟩
theorem idleEntersIdle_apart_releaseSelectsCell : Apart idleEntersIdle releaseSelectsCell := ⟨fun x h k => releaseDeedsDiffer x h.2.2 k.1 (by decide +kernel)⟩
theorem idleEntersIdle_apart_releaseMaySelect : Apart idleEntersIdle releaseMaySelect := ⟨fun _ h k => by have e := k.1; rw [h.2.2] at e; exact absurd e (by decide +kernel)⟩
theorem idleEntersIdle_apart_idleStaysWhenExcepted : Apart idleEntersIdle idleStaysWhenExcepted := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseSelectsCell_apart_releaseMaySelect : Apart releaseSelectsCell releaseMaySelect := ⟨fun x h k => x.notBoth remoteCapable k.2.1 h.2.1⟩
theorem releaseSelectsCell_apart_idleStaysWhenExcepted : Apart releaseSelectsCell idleStaysWhenExcepted :=
  ⟨fun x h k => Bool.noConfusion (h.2.2.symm.trans (releaseSelectsNotExcepted x k.1 k.2.1))⟩
theorem releaseMaySelect_apart_idleStaysWhenExcepted : Apart releaseMaySelect idleStaysWhenExcepted :=
  ⟨fun x h k => Bool.noConfusion (h.2.2.symm.trans (releaseSelectsNotExcepted x k.1 k.2.1))⟩

theorem releaseWaitTime_apart_releaseNoWaitTime : Apart releaseWaitTime releaseNoWaitTime := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem idleLeavesInactive_apart_idleKeepsPriorities : Apart idleLeavesInactive idleKeepsPriorities :=
  ⟨fun x h k => by
    rcases h.2 with ⟨a, _, _⟩ | ⟨_, _, d⟩
    · exact Bool.noConfusion (a.symm.trans k.1)
    · exact releaseDeedsDiffer x d k.2.2 (by decide +kernel)⟩
theorem releaseEntersInactive_apart_releaseNoRelaySelection : Apart releaseEntersInactive releaseNoRelaySelection := ⟨fun x h k => releaseDeedsDiffer x h.2 k.1 (by decide +kernel)⟩
theorem idleEntersIdle_apart_releaseNoRelaySelection : Apart idleEntersIdle releaseNoRelaySelection := ⟨fun x h k => releaseDeedsDiffer x h.2.2 k.1 (by decide +kernel)⟩
theorem releaseSelectsCell_apart_releaseNoRelaySelection : Apart releaseSelectsCell releaseNoRelaySelection := ⟨fun x h k => releaseDeedsDiffer x h.1 k.1 (by decide +kernel)⟩
theorem releaseMaySelect_apart_releaseNoRelaySelection : Apart releaseMaySelect releaseNoRelaySelection := ⟨fun x h k => x.notBoth remoteCapable h.2.1 k.2.1⟩
theorem releaseNoRelaySelection_apart_idleStaysWhenExcepted : Apart releaseNoRelaySelection idleStaysWhenExcepted :=
  ⟨fun x h k => Bool.noConfusion (h.2.2.symm.trans (releaseSelectsNotExcepted x k.1 k.2.1))⟩

end FiveG.NrRrc
