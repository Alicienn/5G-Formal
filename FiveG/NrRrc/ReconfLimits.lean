import FiveG.NrRrc.ReconfPairs

/-! What an RRC reconfiguration does not do outside the cases of the text: the timers that it leaves alone, the steps of a reconfiguration with sync that a UE without AS security does not take, and two parts of RRCReconfigurationComplete that are not there without their condition (38.331 5.3.5.3, 5.3.5.4, 5.3.5.5.2, 5.3.5.5.6, 5.3.5.5.7). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act starts stops)

/-! ## Timers -/

/-- RRCReconfiguration makes the UE stop T312 of a cell group only in these cases: for the cell group that it configures, a reconfiguration with sync, rlf-TimersAndConstants set to setup without a DAPS bearer, and a new reference signal for radio link monitoring in spCellConfigDedicated; for the SCG, its release, and its deactivation while bfd-and-RLM is not configured to true. What fullConfig releases is left to 5.3.5.11. -/
abbrev reconfStopsT312OnlyThen : Rule (RrcDeed [stops t312]) where
  sources := [⟨"38.331", "5.3.5.5.2"⟩, ⟨"38.331", "5.3.5.5.6"⟩, ⟨"38.331", "5.3.5.5.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ reconfFull x = false ∧ reconfRlfTimerStops (x.retag []) = false
  demands x := x.done = false
  respected := reconfAt [("masterCellGroup", present), ("spCellConfig", present), (reconfRlf, setupValue), ("daps-Config", "DRB 1")] (stops t312) [timerRuns t312] (done := false)
  broken := reconfAt [("masterCellGroup", present), ("spCellConfig", present), ("spCellConfigDedicated", present)] (stops t312) [timerRuns t312]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfStopsT312OnlyThen.watch : Watch reconfStopsT312OnlyThen where read := rrcDeeds [stops t312]

/-- The other timers that a clause of the reconfiguration stops, each with what in a message may make it stop: T304, a new sync, which starts it again, or for the one of the SCG the release of the SCG; T316 and T390, a sync of the MCG; T420 and T430, a sync; T350, a field on requests of SIBs or a delivery of system information, or a sync; T421, sl-IndirectPathAddChange. -/
def reconfTimerStops : List (Act × SiCase) :=
  [(stops t304, fun x => x.message.has generalWithSync || (reconfTimerGroup x == "SCG" && reconfScgGoes x)), (stops t316, fun x => reconfHasSync x), (stops t390, fun x => reconfHasSync x), (stops t420, siField generalWithSync), (stops t430, siField generalWithSync),
   (stops t350, fun x => [generalWithSync, "onDemandSIB-Request", "dedicatedSIB1-Delivery", "dedicatedSystemInformationDelivery", "dedicatedPosSysInfoDelivery"].any x.message.has), (stops t421, siField "sl-IndirectPathAddChange")]
/-- RRCReconfiguration does not make the UE stop T304 without a new reconfiguration with sync, or, for T304 of the SCG, its release; T316 or T390 without one of the MCG; T420 or T430 without one; T350 without onDemandSIB-Request, a delivery of system information or a sync; T421 without sl-IndirectPathAddChange. When these do stop a timer is said by the rules on each of them; what fullConfig releases is left to 5.3.5.11. -/
abbrev reconfStopsTimersOnlyThen : Rule (RrcDeed (reconfTimerStops.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩, ⟨"38.331", "5.3.5.4"⟩, ⟨"38.331", "5.3.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ reconfFull x = false ∧ siInCases x reconfTimerStops ∧ siDue x reconfTimerStops = false
  demands x := x.done = false
  respected := reconfAt [("measConfig", present)] (stops t316) [timerRuns t316] (done := false)
  broken := reconfAt [("secondaryCellGroup", present), (generalWithSync, present)] (stops t316) [asSecurityOn, timerRuns t316] (way := reconfSrb3)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfStopsTimersOnlyThen.watch : Watch reconfStopsTimersOnlyThen where read := rrcDeeds (reconfTimerStops.map (·.1))

/-- A message without reconfigurationWithSync, be it RRCReconfiguration, RRCSetup or RRCResume, does not make the UE start T304 or T420. -/
abbrev reconfStartsSyncTimersOnlyThen : Rule (RrcDeed [starts t304, starts t420, reconfStarts t304 "t304 of reconfigurationWithSync", reconfStarts t420 "t420 of sl-PathSwitchConfig"]) where
  sources := [⟨"38.331", "5.3.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.gotOne [rrcReconfiguration, rrcSetup, rrcResume] ∧ x.message.has generalWithSync = false
  demands x := x.done = false
  respected := reconfAt [("masterCellGroup", present), ("spCellConfig", present)] (starts t304) (done := false)
  broken := reconfAt [("masterCellGroup", present), ("spCellConfig", present)] (reconfStarts t304 "t304 of reconfigurationWithSync")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfStartsSyncTimersOnlyThen.watch : Watch reconfStartsSyncTimersOnlyThen where read := rrcDeeds [starts t304, starts t420, reconfStarts t304 "t304 of reconfigurationWithSync", reconfStarts t420 "t420 of sl-PathSwitchConfig"]

/-! ## A reconfiguration with sync before security -/

/-- The steps of a reconfiguration with sync that going to RRC_IDLE, or the choice of a cell after it, may ask for too. -/
def reconfStepsOfIdle : List Act := stops t316 :: reconfSyncShared
/-- While AS security is not activated, a reconfiguration with sync makes the UE take none of its steps: it does not start T304 or T420, apply the new C-RNTI, synchronise to the DL of the target, acquire its MIB, reset MAC, or do any other of them. Once it has gone to RRC_IDLE, as this case asks, the steps that 5.3.11 also has, such as the reset of MAC and the stop of timers, are left to that clause. -/
abbrev reconfNoSyncStepWithoutSecurity : Rule (RrcDeed (reconfSyncCases.map fun c => c.1)) where
  sources := [⟨"38.331", "5.3.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReconfiguration ∧ x.isNot reconfUnable ∧ x.isNot reconfNasInvalid ∧ x.message.has generalWithSync ∧ x.isNot asSecurityOn ∧ siInCases x reconfSyncCases ∧
    (reconfStepsOfIdle.contains (FiveG.NrIdle.kind x.deed) && x.didEarlier (goesToIdle causeOther)) = false
  demands x := x.done = false
  respected := reconfAt [("masterCellGroup", present), (generalWithSync, present), ("newUE-Identity", "77")] (reconfOn reconfAppliesIdentity "77") (done := false) (earlier := [goesToIdle causeOther])
  broken := reconfAt [("masterCellGroup", present), (generalWithSync, present)] macReset
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfNoSyncStepWithoutSecurity.watch : Watch reconfNoSyncStepWithoutSecurity where read := rrcDeeds (reconfSyncCases.map fun c => c.1)

/-! ## RRCReconfigurationComplete -/

/-- RRCReconfigurationComplete has assisted-SSB-MTC-MG-Report only when this RRCReconfiguration configures the UE to provide the closest reference locations for assisted SMTC and measurement gaps, and location information is available. -/
abbrev reconfLocationsOnlyThen : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := x.sent.has "assisted-SSB-MTC-MG-Report" = false ∨ (x.message.says "assisted-SSB-MTC-MG-Config" setupValue ∧ x.is resumeLocationKnown)
  respected := reconfRich
  broken := reconfAnswer [("measConfig", present)] [("assisted-SSB-MTC-MG-Report", "2")] [resumeLocationKnown] [(resumeClosest, "2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfLocationsOnlyThen.watch : Watch reconfLocationsOnlyThen where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- In needForInterruptionInfoNR of RRCReconfigurationComplete, an entry has interruptionIndication only if the corresponding entry of the gap requirements is no-gap. -/
abbrev reconfInterruptionOnlyThen : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfCompletes x
  demands x := resumeInterruptionLists.all fun (own, gap) => (x.sent.all own).all fun e => !x.sent.has (resumeEntryOf own e) || x.sent.get (resumeEntryOf gap e) == some "no-gap"
  respected := reconfRich
  broken := reconfAnswer [("needForInterruptionConfigNR", "enabled")]
    [("NeedForGapsInfoNR", present), ("intraFreq-needForGap", "0"), ("intraFreq-needForGap of 0", "gap"), ("needForInterruptionInfoNR", present), ("intraFreq-needForInterruption", "0"), ("intraFreq-needForInterruption of 0", "no-interruption")] [configuredWith resumeGapsNr, resumeServes "0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfInterruptionOnlyThen.watch : Watch reconfInterruptionOnlyThen where read := rrcDeeds [submission rrcReconfigurationComplete]

/-! ## Pairs -/

theorem reconfLocationsOnlyThen_apart_generalSyncNeedsSecurity : Apart reconfLocationsOnlyThen generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfInterruptionOnlyThen_apart_generalSyncNeedsSecurity : Apart reconfInterruptionOnlyThen generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfLocationsOnlyThen_apart_reconfFailureUnanswered : Apart reconfLocationsOnlyThen reconfFailureUnanswered := ⟨fun x h k => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfInterruptionOnlyThen_apart_reconfFailureUnanswered : Apart reconfInterruptionOnlyThen reconfFailureUnanswered := ⟨fun x h k => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩

/-! ## The subject -/

/-- A UE gets a DAPS bearer and new timers while T310, T312 and T316 run; another gets a sync before security; a third answers a message with a report of its closest locations and its interruption requirements. -/
def reconfLimitsScenario : List Event := siCourse
  [siPlain (receivesRrc (reconfMsg [("masterCellGroup", present), ("spCellConfig", present), (reconfRlf, setupValue), ("daps-Config", "DRB 1")])) [asSecurityOn, timerRuns t312, timerRuns t316] [] [stops t312, stops t316, starts t304],
   siPlain (receivesRrc (reconfMsg [("masterCellGroup", present), (generalWithSync, present), ("newUE-Identity", "77")])) [] [goesToIdle causeOther, macReset] [reconfOn reconfAppliesIdentity "77"],
   reconfSaid reconfRich]
def reconfLimitsSubject : Subject where
  title := "What a reconfiguration leaves alone"
  members := [⟨reconfStopsT312OnlyThen.watch⟩, ⟨reconfStopsTimersOnlyThen.watch⟩, ⟨reconfStartsSyncTimersOnlyThen.watch⟩, ⟨reconfNoSyncStepWithoutSecurity.watch⟩, ⟨reconfLocationsOnlyThen.watch⟩, ⟨reconfInterruptionOnlyThen.watch⟩]
  scenario := reconfLimitsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
