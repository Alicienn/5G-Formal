import FiveG.NrIdle.PagingFormulas

/-! Extended DRX (38.304 7.4), and when a UE monitors LP-WUS (7.5). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas
open FiveG.Gtpu (unpack)

/-! ## Whether the UE operates in eDRX (7.4) -/

/-- Upper layers may configure the UE with an eDRX cycle TeDRX,CN, and RRC with an eDRX cycle TeDRX,RAN. -/
abbrev edrxMayBeConfigured : Rule (IdleDeed [configuresEdrxCn, configuresEdrxRan]) where
  sources := [⟨"38.304", "7.4"⟩]
  strength := .may
  actors := ["upper layers", "RRC"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := configuresEdrxCn }
  broken := { deed := configuresEdrxCn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def edrxMayBeConfigured.watch : Watch edrxMayBeConfigured where read := occasions [configuresEdrxCn, configuresEdrxRan]

/-- The UE operates in eDRX for CN paging or for RAN paging, or does not. `inactive`: it is in RRC_INACTIVE; otherwise in RRC_IDLE.
From: 38.304 7.4 -/
structure EdrxDecision where
  inactive : Bool := false
  use : EdrxUse
deriving DecidableEq
/-- The cycle with which the UE operates in eDRX, if it does. -/
def EdrxUse.cycle (x : EdrxUse) : Option Nat :=
  if x.forRan then (if x.r18.isSome && x.allowed18 then x.r18 else if x.r17.isSome && x.allowed17 then x.r17 else none)
  else if x.allowedIdle then x.upper else none

/-- For CN paging, the UE operates in eDRX in RRC_IDLE or RRC_INACTIVE if it is configured for it by upper layers and eDRX-AllowedIdle is in SIB1, otherwise not. For RAN paging in RRC_INACTIVE, it operates in eDRX with the extendedPagingCycle-r18 of ran-ExtendedPagingCycleConfig-r18 if this is configured and eDRX-AllowedInactive-r18 is in SIB1; else with ran-ExtendedPagingCycle-r17 if this is configured and eDRX-AllowedInactive-r17 is in SIB1; else not. -/
abbrev edrxAsConfigured : Rule EdrxDecision where
  sources := [⟨"38.304", "7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.use.forRan = false ∨ x.inactive = true
  demands x := x.use.used = x.use.cycle
  respected := { inactive := true, use := { forRan := true, r18 := some 2048, r17 := some 512, allowed17 := true, used := some 512 } }
  broken := { use := { forRan := false, upper := some 2048, used := some 2048 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def edrxAsConfigured.watch : Watch edrxAsConfigured where read := observe fun s => if s.deed? "decides about eDRX" && (s.before.is rrcIdle || s.before.is inactive) then [⟨s.before.is inactive, unpack s.act.about⟩] else []

/-! ## The Paging Time Window (7.4) -/

/-- An eDRX cycle in hyperframes with which upper layers or RRC configure the UE.
From: 38.304 7.4 -/
structure HyperframeCycle where
  hyperframes : Nat
deriving DecidableEq

/-- An eDRX cycle TeDRX,CN or TeDRX_RAN in hyperframes is from 2 to 1024. -/
abbrev hyperframesInRange : Rule HyperframeCycle where
  sources := [⟨"38.304", "7.4"⟩]
  strength := .must
  actors := ["upper layers", "RRC"]
  applies _ := True
  demands x := 2 ≤ x.hyperframes ∧ x.hyperframes ≤ 1024
  respected := ⟨2⟩
  broken := ⟨1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hyperframesInRange.watch : Watch hyperframesInRange where read := observe fun s => if s.deed? "is configured with the eDRX cycle in hyperframes" then [⟨unpack s.act.about⟩] else []

/-- UE_ID_H is 1203. With a TeDRX,CN of 4 hyperframes, the PH has H-SFN mod 4 = 3 and the PTW starts at 128 * 4. It lasts 2.56 s. -/
def windowExample : WindowUse := { forRan := false, tmsi := [0, 0, 0x12, 0x34, 0x12, 0x34], cnCycle := some 4, length := 256, hyperframe := 3, start := 512, last := 767 }
def windowsUsed (es : List Event) : List (Nat × WindowUse) := observe (fun s => if s.deed? "uses the Paging Time Window" then [unpack s.act.about] else []) es
/-- The cycle that decides the PH. -/
def WindowUse.cycle (x : WindowUse) : Option Nat := if x.forRan then x.ranCycle else x.cnCycle

/-- The PH for CN is the H-SFN with H-SFN mod TeDRX,CN = UE_ID_H mod TeDRX,CN, and the PH for RAN the H-SFN with H-SFN mod TeDRX_RAN = UE_ID_H mod TeDRX_RAN. -/
abbrev pagingHyperframe : Rule WindowUse where
  sources := [⟨"38.304", "7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.tmsi.length = 6 ∧ x.cycle.isSome
  demands x := ∃ t ∈ x.cycle, x.hyperframe % t = identityH x.tmsi % t
  respected := windowExample
  broken := { windowExample with hyperframe := 4 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingHyperframe.watch : Watch pagingHyperframe where read := windowsUsed

/-- For the PTW configured by CN and for the one configured by RAN, PTW_start is SFN = 128 * (floor (UE_ID_H/TeDRX,CN) mod 8), and PTW_end is SFN = (PTW_start + L*100 - 1) mod 1024, where L is the PTW length in seconds configured by upper layers, or by RRC. -/
abbrev windowBounds : Rule WindowUse where
  sources := [⟨"38.304", "7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.tmsi.length = 6 ∧ x.cnCycle.isSome
  demands x := ∃ t ∈ x.cnCycle, x.start = windowStart x.tmsi t ∧ x.last = windowEnd x.start x.length
  respected := windowExample
  broken := { windowExample with last := 768 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def windowBounds.watch : Watch windowBounds where read := windowsUsed

/-- The Hashed ID is the 32-bit FCS of the bits b31 to b0 of the 5G-S-TMSI: the ones complement of the sum modulo 2 of the remainders Y1 and Y2 of a division by the generator polynomial. UE_ID_H is its 13 most significant bits. -/
abbrev hashedIdentity : Rule HashedIdentity where
  sources := [⟨"38.304", "7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.tmsi.length = 6
  demands x := x.hashed = hashedId x.tmsi ∧ x.high = highBits x.hashed
  respected := { tmsi := [0, 0, 0x12, 0x34, 0x12, 0x34], hashed := 0x259DD322, high := 1203 }
  broken := { tmsi := [0, 0, 0x12, 0x34, 0x12, 0x34], hashed := 0xDA622CDD, high := 6988 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hashedIdentity.watch : Watch hashedIdentity where read := observe fun s => if s.deed? "derives the Hashed ID" then [unpack s.act.about] else []

/-! ## When the UE monitors LP-WUS (7.5.0, 7.5.1) -/

/-- The UE starts or stops LP-WUS monitoring (`what`), or does not. `levels`: with the entry and exit thresholds for LP-WUS monitoring. `known`: the last cause, and the facts that hold.
From: 38.304 7.5.0, 38.304 7.5.1 -/
structure WakeUpChange where
  what : String
  levels : LowPowerLevels
  known : List Act := []
  done : Bool := true
deriving DecidableEq
def WakeUpChange.is (x : WakeUpChange) (a : Act) : Bool := x.known.contains a
/-- The conditions to start. The entry condition: Srxlev, Qrxlevmeas_lr, Squal and Qqualmeas_lr are above their entry thresholds; the last three count only if their threshold is configured. -/
def WakeUpChange.mayStart (x : WakeUpChange) : Bool := (x.is rrcIdle || x.is inactive) && x.is supportsLpWus && x.is wakeUpConfigured && !x.is expectsGroupNotification && !x.is wakeUpDisabled && x.levels.aboveAll
def wakeUpChanges (es : List Event) : List (Nat × WakeUpChange) := observe (fun s => if s.judged? "changes LP-WUS monitoring" then [⟨s.act.name, unpack s.act.about, s.before.known, s.saying == .deed⟩] else []) es
def goodLevels : LowPowerLevels := { srxlev := 3000, squal := 1000, lrLevel := -9000, lrQuality := -1000, mrP := 2000, lrP := some (-10000), exitP := -10500, exitQ := some (-2000) }

/-- A UE in RRC_IDLE or RRC_INACTIVE that supports LP-WUS, and does not expect MBS group notification, may start LP-WUS monitoring if its configuration is provided in system information and the entry condition is fulfilled: Srxlev > SLP_WUS_EntryThresholdP_MR, and each of Qrxlevmeas_lr, Squal and Qqualmeas_lr above its own threshold if this is configured. LP-WUS monitoring is enabled unless NAS signalling has disabled it. -/
abbrev mayStartWakeUp : Rule WakeUpChange where
  sources := [⟨"38.304", "7.5.0"⟩, ⟨"38.304", "7.5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.what = startsWakeUp ∧ x.mayStart = true
  demands x := x.done = true
  respected := { what := startsWakeUp, levels := goodLevels, known := [supportsLpWus, wakeUpConfigured, rrcIdle] }
  broken := { what := startsWakeUp, levels := goodLevels, known := [supportsLpWus, wakeUpConfigured, rrcIdle], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartWakeUp.watch : Watch mayStartWakeUp where read := wakeUpChanges

/-- The UE starts LP-WUS monitoring only under these conditions, and not when it is disabled via NAS signalling. -/
abbrev wakeUpOnlyThen : Rule WakeUpChange where
  sources := [⟨"38.304", "7.5.0"⟩, ⟨"38.304", "7.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.what = startsWakeUp ∧ x.done = true
  demands x := x.mayStart = true
  respected := { what := startsWakeUp, levels := goodLevels, known := [supportsLpWus, wakeUpConfigured, rrcIdle] }
  broken := { what := startsWakeUp, levels := { goodLevels with srxlev := 2000 }, known := [supportsLpWus, wakeUpConfigured, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wakeUpOnlyThen.watch : Watch wakeUpOnlyThen where read := wakeUpChanges

/-- The UE may stop LP-WUS monitoring, and follow the paging monitoring of clause 7.1 or 7.2, if the exit condition is fulfilled: Qrxlevmeas_lr < QLP_WUS_ExitThresholdP_LR, or, if QLP_WUS_ExitThresholdQ_LR is configured, Qqualmeas_lr below it. -/
abbrev mayStopWakeUp : Rule WakeUpChange where
  sources := [⟨"38.304", "7.5.0"⟩, ⟨"38.304", "7.5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.what = stopsWakeUp ∧ x.levels.belowExit = true
  demands x := x.done = true
  respected := { what := stopsWakeUp, levels := { goodLevels with lrLevel := -11000 } }
  broken := { what := stopsWakeUp, levels := { goodLevels with lrQuality := -2100 }, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStopWakeUp.watch : Watch mayStopWakeUp where read := wakeUpChanges

/-- LP-WUS monitoring can be disabled in the UE via NAS signalling, as 23.501 says. -/
abbrev nasMayDisableWakeUp : Rule (IdleDeed [disablesWakeUp]) where
  sources := [⟨"38.304", "7.5.0"⟩]
  strength := .may
  actors := ["AMF"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := disablesWakeUp }
  broken := { deed := disablesWakeUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasMayDisableWakeUp.watch : Watch nasMayDisableWakeUp where read := occasions [disablesWakeUp]

/-- The thresholds can be configured separately for LR measurements based on LP-SS and for those based on SSB if the cell supports both types. -/
abbrev thresholdsMayDiffer : Rule (IdleDeed [separateThresholds]) where
  sources := [⟨"38.304", "7.5.1"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.is cellHasBothTypes
  demands x := x.done = true
  respected := { deed := separateThresholds, known := [cellHasBothTypes] }
  broken := { deed := separateThresholds, done := false, known := [cellHasBothTypes] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdsMayDiffer.watch : Watch thresholdsMayDiffer where read := occasions [separateThresholds]

/-- In multi-beam operations, the measured cell RX level and quality values of the serving cell based on LR are up to the UE. -/
abbrev lrLevelsAreItsChoice : Rule (IdleDeed [ownLrLevels]) where
  sources := [⟨"38.304", "7.5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is multiBeam
  demands x := x.done = true
  respected := { deed := ownLrLevels, known := [multiBeam] }
  broken := { deed := ownLrLevels, done := false, known := [multiBeam] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lrLevelsAreItsChoice.watch : Watch lrLevelsAreItsChoice where read := occasions [ownLrLevels]

/-- The UE takes a parameter of 38.331 as a threshold of 7.5.1.
From: 38.304 7.5.1 -/
structure ThresholdTaken where
  threshold : String
  parameter : String
deriving DecidableEq
/-- The parameters that are each threshold. -/
def thresholdParameters : List (String × List String) :=
  [("SLP_WUS_EntryThresholdP_MR", ["SThresholdP1", "SThresholdP2"]), ("SLP_WUS_EntryThresholdQ_MR", ["SThresholdQ1", "SThresholdQ2"]),
   ("QLP_WUS_EntryThresholdP_LR", ["SThresholdP1-LR", "SThresholdP3-LR"]), ("QLP_WUS_EntryThresholdQ_LR", ["SThresholdQ1-LR", "SThresholdQ3-LR"]),
   ("QLP_WUS_ExitThresholdP_LR", ["SThresholdP2-LR", "SThresholdP4-LR"]), ("QLP_WUS_ExitThresholdQ_LR", ["SThresholdQ2-LR", "SThresholdQ4-LR"])]

/-- Each threshold of the entry and exit conditions is one of two parameters of 38.331: SThresholdP1 or P2, SThresholdQ1 or Q2 for the entry thresholds on MR; SThresholdP1-LR or P3-LR, SThresholdQ1-LR or Q3-LR for those on LR; SThresholdP2-LR or P4-LR, SThresholdQ2-LR or Q4-LR for the exit thresholds. -/
abbrev thresholdsAreParameters : Rule ThresholdTaken where
  sources := [⟨"38.304", "7.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (thresholdParameters.lookup x.threshold).isSome
  demands x := ∃ l ∈ thresholdParameters.lookup x.threshold, x.parameter ∈ l
  respected := ⟨"QLP_WUS_ExitThresholdP_LR", "SThresholdP4-LR"⟩
  broken := ⟨"QLP_WUS_ExitThresholdP_LR", "SThresholdP3-LR"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdsAreParameters.watch : Watch thresholdsAreParameters where read := observe fun s => if s.deed? "takes as the threshold" then [⟨s.act.name, s.act.value⟩] else []

/-- The offset with which the UE monitors the LO: the shorter one if it is configured and its gap is no less than the wake-up delay that the UE reports, else the longer one under the same conditions, else none: it follows clause 7.1 or 7.2. -/
def LoChoice.due (x : LoChoice) : String :=
  let enough (gap : Option Int) : Bool := gap.any fun g => decide (x.delay ≤ g)
  if enough x.shorterGap then shorterOffset else if enough x.longerGap then longerOffset else pagingProcedure

/-- The UE monitors the LO of the offset that leaves, from the end of the last LP-WUS MO that it would monitor to the start of the PO, no less than the wake-up delay that it reports. When only one of offsetForLongerWakeUpDelay and offsetForShorterWakeUpDelay is configured, this one; when both are, the one for the shorter delay if its gap is enough, otherwise the one for the longer delay if its gap is. In all other cases it follows the paging monitoring procedure of clause 7.1 or 7.2. -/
abbrev occasionLeavesTimeToWakeUp : Rule LoChoice where
  sources := [⟨"38.304", "7.5.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.longerGap.isSome ∨ x.shorterGap.isSome
  demands x := x.chosen = x.due
  respected := { longerGap := some 800000, shorterGap := some 100000, delay := 400000, chosen := longerOffset }
  broken := { longerGap := some 800000, shorterGap := some 400000, delay := 400000, chosen := longerOffset }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def occasionLeavesTimeToWakeUp.watch : Watch occasionLeavesTimeToWakeUp where read := observe fun s => if s.deed? "chooses the LP-WUS occasion" then [unpack s.act.about] else []

/-- One UE for each situation that puts a rule above at work, in the order of the rules. -/
def powerSavingScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, configuresEdrxCn)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, rrcIdle), (.deed, operatesInEdrx { forRan := false, upper := some 512, allowedIdle := true, used := some 512 })] ++
  story 6 "ue 3" [(.fact, isUe), (.deed, isGivenCycle 1024)] ++
  story 8 "ue 4" [(.fact, isUe), (.deed, usesWindow windowExample)] ++
  story 10 "ue 5" [(.fact, isUe), (.deed, derivesHashedId { tmsi := [0, 0, 0x12, 0x34, 0x12, 0x34], hashed := 0x259DD322, high := 1203 })] ++
  story 12 "ue 6" [(.fact, isUe), (.fact, supportsLpWus), (.fact, wakeUpConfigured), (.fact, rrcIdle), (.deed, changesWakeUp startsWakeUp goodLevels), (.deed, changesWakeUp stopsWakeUp { goodLevels with lrLevel := -11000 })] ++
  story 18 "ue 7" [(.fact, isUe), (.deed, disablesWakeUp)] ++
  story 20 "ue 8" [(.fact, isUe), (.fact, cellHasBothTypes), (.deed, separateThresholds)] ++
  story 23 "ue 9" [(.fact, isUe), (.fact, multiBeam), (.deed, ownLrLevels)] ++
  story 26 "ue 10" [(.fact, isUe), (.deed, takesThreshold "SLP_WUS_EntryThresholdP_MR" "SThresholdP1")] ++
  story 28 "ue 11" [(.fact, isUe), (.deed, choosesLo { shorterGap := some 100000, delay := 400000, chosen := pagingProcedure })]

def powerSavingSubject : Subject where
  title := "38.304: extended DRX and LP-WUS monitoring"
  members := [⟨edrxMayBeConfigured.watch⟩, ⟨edrxAsConfigured.watch⟩, ⟨hyperframesInRange.watch⟩, ⟨pagingHyperframe.watch⟩,
    ⟨windowBounds.watch⟩, ⟨hashedIdentity.watch⟩, ⟨mayStartWakeUp.watch⟩, ⟨wakeUpOnlyThen.watch⟩,
    ⟨mayStopWakeUp.watch⟩, ⟨nasMayDisableWakeUp.watch⟩, ⟨thresholdsMayDiffer.watch⟩, ⟨lrLevelsAreItsChoice.watch⟩,
    ⟨thresholdsAreParameters.watch⟩, ⟨occasionLeavesTimeToWakeUp.watch⟩]
  scenario := powerSavingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
