import FiveG.Mac.Control

/-! Bandwidth parts of a Serving Cell (38.321 5.15.1), downlink and uplink.

## How a course says it

* A BWP is named by its bwp-Id, `"BWP 1"`: the DL BWP and the UL BWP with the same id have the same name. The initial BWP is `"BWP 0"`, that for RedCap `"BWP 0 RedCap"`.
* The active BWPs are facts, `activeBwp cell downlink "BWP 1"` and `activeBwp cell uplinkDir "BWP 1"`, said again after each deed `switchesBwp`. The UL BWPs of the SUL carrier are those of `ulOf cell sul`.
* What RRC configured about BWPs is `bwpRole parameter cell bwp`: the BWP that a parameter such as `dormantBwpId` indicates. It is said before the cause for which it matters.
* A deed `onBwp what cell bwp` says that the entity does this on, or for, a BWP. `omits` says that it does not do it at all while the BWP stays as it is, not that it lacked an occasion.
* The PSCell of a deactivated SCG is the SpCell of an entity with the fact `groupDeactivated`. An SCell that is not said to be activated (`activeCell`) is not judged here: 5.9 speaks of it.
* A cause about several cells, such as a PDCCH for a dormancy SCell group, is written once for each cell, followed by what the entity does for that cell. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

/-- The entity changes the active BWP of a cell in one direction (`downlink`, `uplinkDir`) to this one, which activates it and deactivates the one before. -/
def switchesBwp (c dir bwp : String) : Act := { verb := "switches the active BWP to", name := bwp, value := dir, about := c }
/-- The UL BWPs of a carrier of the cell. -/
def ulOf (c carrier : String) : String := if carrier == sul then c ++ " SUL" else c
/-- One BWP of one cell, for what is about it alone. -/
def bwpOf (c bwp : String) : String := c ++ " " ++ bwp
/-- This parameter of RRC indicates this BWP of the cell. -/
def bwpRole (parameter c bwp : String) : Act := fact ("the BWP of " ++ parameter) bwp c
def dormantBwpId := "dormantBWP-Id"
def defaultDlBwpId := "defaultDownlinkBWP-Id"
def initialDlBwp := "initialDownlinkBWP"
def initialDlBwpRedCap := "initialDownlinkBWP-RedCap"
def initialUlBwp := "initialUplinkBWP"
def initialUlBwpRedCap := "initialUplinkBWP-RedCap"
def firstActiveDlBwpId := "firstActiveDownlinkBWP-Id"
def firstActiveUlBwpId := "firstActiveUplinkBWP-Id"
def firstOutsideBwpId := "firstOutsideActiveTimeBWP-Id"
def firstWithinBwpId := "firstWithinActiveTimeBWP-Id"
/-- The UE is a RedCap UE, or an eRedCap UE (`redCap`, `eRedCap`). -/
def ueKind (k : String) : Act := fact "a UE of the kind" k
def inIdle := fact "in RRC_IDLE"
/-- The cell is in unpaired spectrum. -/
def unpairedSpectrum (c : String) : Act := fact "in unpaired spectrum" "" c
/-- PRACH occasions are configured for this UL BWP of the carrier `ulOf cell carrier`. -/
def prachOccasionsOn (ul bwp : String) : Act := fact "configured with PRACH occasions" "" (bwpOf ul bwp)
/-- A BWP for SRS for positioning with Tx frequency hopping. -/
def hoppingBwp (c bwp : String) : Act := fact "a BWP for SRS Tx frequency hopping" "" (bwpOf c bwp)
/-- A configured uplink grant Type 1 is suspended; `place`: a cell, or one BWP of it (`bwpOf`). -/
def suspendedType1 (place : String) : Act := fact "holding a suspended configured uplink grant Type 1" "" place
def cgType1Grants := "configured uplink grant Type 1"
def cgType2Grants := "configured uplink grant Type 2"
def lbtDetectionTimer := "lbt-FailureDetectionTimer"
def lbtCounterVar := "LBT_COUNTER"
def lbtIndications := "LBT failure indications"

/-- A PDCCH for BWP switching of the cell is received: the DL BWP and the UL BWP that it indicates, empty when it indicates none. `completesRaNow`: it is addressed to the C-RNTI and the ongoing Random Access procedure is successfully completed by its reception. -/
def pdcchSwitch (c dl ul : String) (completesRaNow : Bool := false) : Act := { verb := "receives a PDCCH for BWP switching", name := dl, value := ul, about := c, numbers := [if completesRaNow then 1 else 0] }
/-- A PDCCH tells the SCell to enter dormant BWP, or to leave it for the BWP within, or outside, the Active Time. -/
def pdcchDormancy (c how : String) : Act := { verb := "receives a PDCCH on dormancy", name := how, about := c }
def entersDormancy := "enter dormant BWP"
def leavesOutside := "leave dormant BWP outside Active Time"
def leavesWithin := "leave dormant BWP within Active Time"
/-- RRC (re-)configures the active BWPs of the cell (firstActiveDownlinkBWP-Id, firstActiveUplinkBWP-Id): the DL and the UL BWP, empty when it is not configured. -/
def rrcSwitch (c dl ul : String) : Act := { verb := "receives an RRC (re-)configuration for BWP switching", name := dl, value := ul, about := c }
def switchOrder := "PDCCH for BWP switching"
/-- It performs the Random Access procedure on this UL BWP of the carrier of the cell and this DL BWP of the SpCell. -/
def performsRaOn (c carrier ul dl : String) : Act := { verb := "performs the Random Access procedure on the BWPs", name := ul, value := dl, about := c, numbers := [if carrier == sul then 1 else 0] }

/-! ## What is known of the BWPs -/

def Memory.active (m : Memory) (c dir : String) : Option String := (m.get "is" ("the active " ++ dir ++ " BWP") c).map (·.value)
def Memory.bwpBy (m : Memory) (parameter c : String) : Option String := (m.get "is" ("the BWP of " ++ parameter) c).map (·.value)
/-- Both names carry the same bwp-Id. -/
def sameBwpId (a b : String) : Bool := a.startsWith b || b.startsWith a
def anyRedCap (m : Memory) : Bool := m.is (ueKind redCap) || m.is (ueKind eRedCap)
/-- The cell is the SpCell, or an activated SCell. -/
def inService (m : Memory) (c : String) : Bool := m.cellIs spCell c || m.is (activeCell c)
/-- The cell is the PSCell of a deactivated SCG. -/
def psCellOff (m : Memory) (c : String) : Bool := m.cellIs spCell c && m.is groupDeactivated
def spCellName (m : Memory) : String := ((m.facts.find? fun f => f.verb == "is" && f.name == "a cell" && f.value == spCell).map (·.about)).getD ""
/-- The ongoing Random Access procedure is associated with this cell: it runs on the cell, or on an SCell while the cell is the SpCell. -/
def raWith (m : Memory) (c : String) : Bool := m.ongoing && (m.raCell == c || (m.cellIs spCell c && m.cellIs sCell m.raCell))
/-- The active DL BWP of the cell is its dormant BWP. -/
def dormantNow (m : Memory) (c : String) : Bool := (m.active c downlink).isSome && m.active c downlink == m.bwpBy dormantBwpId c

/-- The steps that `starts` picks, each with all the deeds after it until the next cause. -/
def answeringAll (kind : String) (starts : Step → Bool) (s : Step) (r : List Step) : List (Answer kind) :=
  if starts s then
    let after := r.takeWhile (·.saying != .cause)
    [{ m := if s.saying == .cause then s.after else s.before, act := s.act, cause := s.cause,
       did := (after.filter (·.saying == .deed)).map (·.act), omitted := (after.filter (·.saying == .omission)).map (·.act) }]
  else []

namespace Answer
def isSwitch (c dir : String) (a : Act) : Bool := a.verb == "switches the active BWP to" && a.value == dir && a.about == c
/-- The BWP to which the entity first switched the cell in this direction. -/
def switched {k : String} (x : Answer k) (c dir : String) : Option String := (x.did.find? (isSwitch c dir)).map (·.name)
/-- The active BWP becomes `b`, as far as the course lets us know: the first switch goes there, and it is not omitted unless `b` is active already. -/
def goes {k : String} (x : Answer k) (c dir b : String) : Bool :=
  if (x.switched c dir).isSome then x.switched c dir == some b else x.m.active c dir == some b || !x.omitted.any (isSwitch c dir)
/-- The deeds after the first switch of the cell in this direction. -/
def afterSwitch {k : String} (x : Answer k) (c dir : String) : List Act := (x.did.dropWhile fun a => !isSwitch c dir a).drop 1
/-- The first value given to a variable is `v`, and giving it one is not omitted. -/
def gives {k : String} (x : Answer k) (var : String) (v : Int) (about : String) : Bool :=
  ((x.did.find? fun a => a.verb == "sets" && a.name == var && a.about == about).all fun a => a.num == some v) && !x.omitted.any fun a => a.verb == "sets" && a.name == var && a.about == about
end Answer

/-! ## Why the active BWP changes -/

/-- What `pdcchSwitch` and `pdcchDormancy` ask: directions with their BWP. -/
def switchTargets (m : Memory) (a : Act) : List (String × String) :=
  if a.verb == "receives a PDCCH on dormancy" then
    ((m.bwpBy (if a.name == entersDormancy then dormantBwpId else if a.name == leavesOutside then firstOutsideBwpId else firstWithinBwpId) a.about).map fun b => (downlink, b)).toList
  else (if a.name == "" then [] else [(downlink, a.name)]) ++ (if a.value == "" then [] else [(uplinkDir, a.value)])
def isSwitchPdcch (a : Act) : Bool := a.verb == "receives a PDCCH for BWP switching" || a.verb == "receives a PDCCH on dormancy"

def isBwpSwitch (s : Step) : Bool := s.saying == .deed && s.act.verb == "switches the active BWP to"
def readBwpReason := look (answeringAll "bwpReason" fun s => isBwpSwitch s && (s.before.active s.act.about s.act.value).any (· != s.act.name))

/-- What may change the active BWP of a cell: a PDCCH for BWP switching or on dormancy, RRC signalling, the expiry of its bwp-InactivityTimer, the start of a Random Access procedure (before its first transmission), a consistent LBT failure detected on the SpCell; and the activation of an SCell, which was not active before. -/
def bwpReasonHolds (x : Answer "bwpReason") : Bool :=
  let c := x.act.about; let m := x.m
  isSwitchPdcch x.cause || x.cause.verb == "receives an RRC (re-)configuration for BWP switching" || x.cause.verb == "is told by upper layers" || (x.cause.verb == "expires" && x.cause.name == bwpInactivityTimer && x.cause.about == c)
    || (m.ongoing && m.sent.isEmpty) || (m.is (pendingFact consistentLbt (spCellName m)) && (m.cellIs spCell c)) || (m.cellIs sCell c && !m.is (activeCell c))

/-- The active BWP of a Serving Cell changes only because of a PDCCH that indicates it, of bwp-InactivityTimer of the cell, of RRC, or by the entity itself when it initiates a Random Access procedure or detects consistent LBT failure on the SpCell. -/
abbrev bwpSwitchReasons : Rule (Answer "bwpReason") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = "switches the active BWP to"
  demands x := bwpReasonHolds x = true
  respected := { m := { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 1"] }, act := switchesBwp "PCell" downlink "BWP 2", cause := pdcchSwitch "PCell" "BWP 2" "" }
  broken := { m := { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 1"] }, act := switchesBwp "PCell" downlink "BWP 2", cause := expires sCellDeactivationTimer "SCell1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bwpSwitchReasons.watch : Watch bwpSwitchReasons where read := readBwpReason

def readFirstActive := look fun s r =>
  (answeringAll "bwpFirstActive" (fun s => s.saying == .cause && s.act.verb == "receives an RRC (re-)configuration for BWP switching" && s.after.cellIs spCell s.act.about) s r)
  ++ (answeringAll "bwpFirstActive" (fun s => s.isDeed "activates" sCell) s r).map fun x => { x with act := rrcSwitch x.act.about ((x.m.bwpBy firstActiveDlBwpId x.act.about).getD "") ((x.m.bwpBy firstActiveUlBwpId x.act.about).getD "") }

/-- When RRC (re-)configures firstActiveDownlinkBWP-Id or firstActiveUplinkBWP-Id for the SpCell, or when an SCell is activated, the DL BWP and the UL BWP that these parameters indicate become active, with no PDCCH for it.
For the PSCell of a deactivated SCG, the DL BWP is switched to the one of firstActiveDownlinkBWP-Id, and this rule asks nothing of the UL BWP. -/
abbrev bwpFirstActive : Rule (Answer "bwpFirstActive") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name ≠ "" ∨ (x.act.value ≠ "" ∧ psCellOff x.m x.act.about = false)
  demands x := (x.act.name = "" ∨ x.goes x.act.about downlink x.act.name = true) ∧ (x.act.value = "" ∨ psCellOff x.m x.act.about = true ∨ x.goes x.act.about uplinkDir x.act.value = true)
  respected := answer _ (rrcSwitch "PCell" "BWP 1" "BWP 1") [switchesBwp "PCell" downlink "BWP 1", switchesBwp "PCell" uplinkDir "BWP 1"] { facts := [cell spCell "PCell"] }
  broken := answer _ (rrcSwitch "PCell" "BWP 1" "BWP 1") [switchesBwp "PCell" downlink "BWP 2"] { facts := [cell spCell "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bwpFirstActive.watch : Watch bwpFirstActive where read := readFirstActive

def otherDir (dir : String) : String := if dir == downlink then uplinkDir else downlink
def readUnpaired := look (answeringAll "bwpUnpaired" fun s => isBwpSwitch s && s.before.is (unpairedSpectrum s.act.about))

/-- In unpaired spectrum the DL BWP and the UL BWP with the same bwp-Id form a pair, and a switch is common to both directions: when the cell switches in one, it does not stay, in the other, on a BWP that is not of the pair, nor go to one. -/
abbrev bwpSwitchCommon : Rule (Answer "bwpUnpaired") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = "switches the active BWP to"
  demands x := if (x.switched x.act.about (otherDir x.act.value)).isSome then (x.switched x.act.about (otherDir x.act.value)).any (sameBwpId x.act.name) = true
    else (x.m.active x.act.about (otherDir x.act.value)).any (sameBwpId x.act.name) = true ∨ x.omitted.any (Answer.isSwitch x.act.about (otherDir x.act.value)) = false
  respected := answer _ (switchesBwp "PCell" downlink "BWP 2") [switchesBwp "PCell" uplinkDir "BWP 2"] { facts := [activeBwp "PCell" uplinkDir "BWP 1"] }
  broken := answer _ (switchesBwp "PCell" downlink "BWP 2") [] { facts := [activeBwp "PCell" uplinkDir "BWP 1"] } [switchesBwp "PCell" uplinkDir "BWP 2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bwpSwitchCommon.watch : Watch bwpSwitchCommon where read := readUnpaired

/-! ## Dormant BWP and BWP for SRS hopping: what is configured -/

def readDormantConfig := look (answeringAll "bwpDormantConfig" fun s => s.saying == .fact && s.act.name == "the BWP of " ++ dormantBwpId)

/-- No dormant BWP is configured for the SpCell, nor for an SCell with PUCCH. -/
abbrev dormantOnlyOnSCells : Rule (Answer "bwpDormantConfig") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.act.value ≠ ""
  demands x := x.m.cellIs spCell x.act.about = false ∧ x.m.has "PUCCH" x.act.about = false
  respected := answer _ (bwpRole dormantBwpId "SCell1" "BWP 3") [] { facts := [cell sCell "SCell1"] }
  broken := answer _ (bwpRole dormantBwpId "PCell" "BWP 3") [] { facts := [cell spCell "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dormantOnlyOnSCells.watch : Watch dormantOnlyOnSCells where read := readDormantConfig

def readHopping := look fun s r =>
  answeringAll "bwpHopping" (fun s => s.saying == .fact && s.act.name == "a BWP for SRS Tx frequency hopping") s r
  ++ answeringAll "bwpHopping" (fun s => isBwpSwitch s && (s.before.is (hoppingBwp s.act.about s.act.name) || (s.before.active s.act.about s.act.value).any fun b => s.before.is (hoppingBwp s.act.about b))) s r

/-- A BWP for SRS Tx frequency hopping counts as activated as soon as it is configured, and BWP switching does not concern it: the entity never switches to it nor away from it. -/
abbrev hoppingBwpActive : Rule (Answer "bwpHopping") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity", "UE"]
  applies x := x.act.verb = "is" ∨ x.act.verb = "switches the active BWP to"
  demands x := x.act.verb = "is" ∧ x.fulfils (considers "BWP" "activated" x.act.about) = true
  respected := answer _ (hoppingBwp "PCell" "BWP 9") [considers "BWP" "activated" (bwpOf "PCell" "BWP 9")]
  broken := answer _ (switchesBwp "PCell" uplinkDir "BWP 9") [] { facts := [hoppingBwp "PCell" "BWP 9"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hoppingBwpActive.watch : Watch hoppingBwpActive where read := readHopping

/-! ## What is done on a BWP -/

def onUlSch := "UL-SCH transmission on the BWP"
def onRach := "RACH transmission on the BWP"
def onPdcch := "PDCCH monitoring on the BWP"
def pdcchForBwp := "PDCCH monitoring for the BWP"
def multiCellPdcch := "PDCCH monitoring for scheduling multiple cells, for a set with the cell"
def onPucch := "PUCCH transmission on the BWP"
def onSrs := "SRS transmission on the BWP"
def onDlSch := "DL-SCH reception on the BWP"
def csiOnBwp := "CSI report sent on the BWP"
def csiAperiodic := "aperiodic CSI report for the BWP"
def csiModeA := "mode-A UE-initiated CSI report for the BWP"
def csiOther := "CSI report for the BWP, neither aperiodic nor mode-A UE-initiated"
def csiLogging := "CSI logging for the BWP"
/-- Beam failure detection, and beam failure recovery when it is detected. -/
def beamFailureWork := "beam failure detection and recovery"

/-- The entity does this on, or for, this BWP of the cell. -/
def onBwp (what c bwp : String) : Act := { verb := "uses a BWP", name := what, value := bwp, about := c }
/-- This use is configured for the BWP: PUCCH, SRS, CSI logging, a kind of CSI report. For PRACH occasions, see `prachOccasionsOn`. -/
def useConfigured (what c bwp : String) : Act := fact ("configured for " ++ what) "" (bwpOf c bwp)
/-- The SCell is a scheduled cell of a set in MC-DCI-SetOfCells, and the search space of the DCI that schedules multiple cells has the same searchSpaceId on it as on the cell where the set is configured. -/
def inMultiCellSet (c : String) : Act := fact "scheduled by multi-cell DCI with the same searchSpaceId" "" c
/-- The SCell is configured for beam failure detection and recovery. -/
def beamFailureConfigured (c : String) : Act := fact "configured for beam failure detection and recovery" "" c

/-- What a BWP is at a moment: active with a DL BWP that is not dormant, on a cell whose active DL BWP is dormant, or not active (or of the PSCell of a deactivated SCG).
From: 38.321 5.15.1 -/
inductive BwpState where
  | active
  | dormant
  | off
deriving DecidableEq

/-- One use of a BWP of an activated Serving Cell, `done` or given up. `set`: it is configured, for what needs a configuration.
From: 38.321 5.15.1 -/
structure BwpUse where
  what : String
  state : BwpState
  done : Bool
  set : Bool := false
deriving DecidableEq

def uplinkUses : List String := [onUlSch, onRach, onPucch, onSrs, csiOnBwp]
def useOfTransmission (what : String) : Option String :=
  if what == pusch then some onUlSch else if what == preambleTx || what == msgATx then some onRach else if what == pucch then some onPucch else if what == srs then some onSrs else none

def bwpUses (s : Step) (_ : List Step) : List BwpUse :=
  let m := s.before; let c := s.act.about
  if !(s.saying == .deed || s.saying == .omission) || !(s.act.verb == "uses a BWP" || (s.saying == .deed && s.act.verb == "transmits")) then [] else
  if !inService m c then [] else
  let what := if s.act.verb == "uses a BWP" then some s.act.name else useOfTransmission s.act.name
  what.toList.flatMap fun w =>
    let dir := if uplinkUses.contains w then uplinkDir else downlink
    (m.active c dir).toList.flatMap fun now =>
      let b := if s.act.verb == "uses a BWP" then s.act.value else now
      if m.is (hoppingBwp c b) then [] else
      let live := b == now || (dir == uplinkDir && m.active (ulOf c sul) dir == some b)
      let set := if w == onRach then m.is (prachOccasionsOn c b) || m.is (prachOccasionsOn (ulOf c sul) b) else if w == multiCellPdcch then m.is (inMultiCellSet c)
        else if w == beamFailureWork then m.is (beamFailureConfigured c) else m.is (useConfigured w c b)
      [{ what := w, state := if !live || psCellOff m c then .off else if dormantNow m c then .dormant else .active, done := s.saying == .deed, set }]

/-- On an active BWP, when the active DL BWP is not dormant and the cell is not the PSCell of a deactivated SCG, the entity transmits on UL-SCH, monitors the PDCCH, reports CSI for the BWP and receives DL-SCH; it transmits on RACH when PRACH occasions are configured, and PUCCH and SRS, and logs CSI, when configured.
A kind of CSI report that needs its own configuration (aperiodic, mode-A) counts when it is configured. -/
abbrev activeBwpUse : Rule BwpUse where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.state = .active ∧ (x.what ∈ [onUlSch, onPdcch, csiOther, onDlSch] ∨ (x.what ∈ [onRach, onPucch, csiLogging, onSrs, csiAperiodic, csiModeA] ∧ x.set = true))
  demands x := x.done = true
  respected := { what := onPdcch, state := .active, done := true }
  broken := { what := onPdcch, state := .active, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activeBwpUse.watch : Watch activeBwpUse where read := look bwpUses

/-- What must not be done while the active DL BWP is dormant. -/
def dormantBans : List String := [onPdcch, pdcchForBwp, onDlSch, csiOnBwp, csiAperiodic, csiModeA, csiLogging, onSrs, onUlSch, onRach, onPucch]

/-- While the active DL BWP of the cell is the dormant BWP, the entity does not monitor the PDCCH on the BWP nor for it, receives no DL-SCH, sends no CSI report on it, makes for it no aperiodic nor mode-A UE-initiated CSI report, logs no CSI, and transmits neither SRS, UL-SCH, RACH nor PUCCH on it;
nor does it monitor the PDCCH that schedules multiple cells for a set with the SCell, when the SCell is scheduled this way with the same searchSpaceId. It does report the other CSI for the BWP, and performs beam failure detection and recovery for the SCell when configured. -/
abbrev dormantBwpUse : Rule BwpUse where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.state = .dormant ∧ (x.what ∈ dormantBans ∨ x.what = csiOther ∨ (x.what ∈ [multiCellPdcch, beamFailureWork] ∧ x.set = true))
  demands x := x.done = (x.what == csiOther || x.what == beamFailureWork)
  respected := { what := onPdcch, state := .dormant, done := false }
  broken := { what := onPdcch, state := .dormant, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dormantBwpUse.watch : Watch dormantBwpUse where read := look bwpUses

/-- On a BWP that is not active, and on the PSCell of a deactivated SCG, the entity transmits neither UL-SCH, RACH, PUCCH nor SRS, does not monitor the PDCCH, receives no DL-SCH, and neither reports nor logs CSI for the BWP. -/
abbrev inactiveBwpUse : Rule BwpUse where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.state = .off ∧ x.what ∈ [onUlSch, onRach, onPdcch, onPucch, csiAperiodic, csiModeA, csiOther, csiLogging, onSrs, onDlSch]
  demands x := x.done = false
  respected := { what := onSrs, state := .off, done := false }
  broken := { what := onSrs, state := .off, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveBwpUse.watch : Watch inactiveBwpUse where read := look bwpUses

/-! ## What a change of BWP brings -/

/-- The active DL BWP after the switch `x.act`. -/
def dlAfter {k : String} (x : Answer k) : Option String := if x.act.value == downlink then some x.act.name else x.m.active x.act.about downlink
def dormantAfter {k : String} (x : Answer k) : Bool := (dlAfter x).isSome && dlAfter x == x.m.bwpBy dormantBwpId x.act.about
def ulAfter {k : String} (x : Answer k) : Option String :=
  if x.act.value == uplinkDir then some x.act.name else (x.switched x.act.about uplinkDir) <|> x.m.active x.act.about uplinkDir
def grantsWaiting {k : String} (x : Answer k) : Bool :=
  x.m.is (suspendedType1 x.act.about) || (ulAfter x).any fun b => x.m.is (suspendedType1 (bwpOf x.act.about b))
def readActivated := look (answeringAll "bwpActivated" fun s => isBwpSwitch s && inService s.before s.act.about && !psCellOff s.before s.act.about)

/-- When a BWP becomes active and the active DL BWP is not dormant (the PSCell of a deactivated SCG set apart), the suspended configured uplink grants Type 1 of the active BWP are initialised again from the stored configuration, from the symbol that 5.8.2 gives;
with lbt-FailureRecoveryConfig, lbt-FailureDetectionTimer stops if it runs, LBT_COUNTER is set to 0, and the LBT failure indications of lower layers are monitored as in 5.21.2. -/
abbrev bwpActivated : Rule (Answer "bwpActivated") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (dlAfter x).isSome = true ∧ dormantAfter x = false ∧ (grantsWaiting x = true ∨ x.m.has lbtFailureRecoveryConfig = true)
  demands x := (grantsWaiting x = false ∨ x.skips (initialisesConfigured cgType1Grants x.act.about) = false) ∧ (x.m.has lbtFailureRecoveryConfig = false ∨
    ((x.m.runs lbtDetectionTimer x.act.about = false ∨ x.skips (stops lbtDetectionTimer x.act.about) = false) ∧ x.gives lbtCounterVar 0 x.act.about = true ∧ x.does (monitors lbtIndications x.act.about) = true))
  respected := answer _ (switchesBwp "SCell1" downlink "BWP 1") [initialisesConfigured cgType1Grants "SCell1"] { facts := [suspendedType1 "SCell1"] }
  broken := answer _ (switchesBwp "SCell1" downlink "BWP 1") [] { facts := [suspendedType1 "SCell1"] } [initialisesConfigured cgType1Grants "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bwpActivated.watch : Watch bwpActivated where read := readActivated

def readDormantEntered := look (answeringAll "bwpDormant" fun s => isBwpSwitch s && inService s.before s.act.about)

/-- When a BWP becomes active and the active DL BWP is the dormant one, bwp-InactivityTimer of the cell stops if it runs, the configured downlink assignments and configured uplink grants Type 2 of the SCell are cleared, and its configured uplink grants Type 1 are suspended: none is initialised again. -/
abbrev dormantEntered : Rule (Answer "bwpDormant") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := dormantAfter x = true
  demands x := (x.m.runs bwpInactivityTimer x.act.about = false ∨ x.skips (stops bwpInactivityTimer x.act.about) = false)
    ∧ x.meets [clears configuredAssignment x.act.about, clears cgType2Grants x.act.about, suspends cgType1Grants x.act.about] = true ∧ x.does (initialisesConfigured cgType1Grants x.act.about) = false
  respected := answer _ (switchesBwp "SCell1" downlink "BWP 3") [clears configuredAssignment "SCell1", clears cgType2Grants "SCell1", suspends cgType1Grants "SCell1"] { facts := [bwpRole dormantBwpId "SCell1" "BWP 3"] }
  broken := answer _ (switchesBwp "SCell1" downlink "BWP 3") [] { facts := [bwpRole dormantBwpId "SCell1" "BWP 3"] } [suspends cgType1Grants "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dormantEntered.watch : Watch dormantEntered where read := readDormantEntered

/-- What the end of a BWP asks: for a DL BWP its configured downlink assignments cleared; for an UL BWP its configured uplink grants Type 2 cleared, and those of Type 1 suspended. -/
def endOfBwp (c dir b : String) : List Act :=
  if dir == downlink then [clears configuredAssignment (bwpOf c b)] else [clears cgType2Grants (bwpOf c b), suspends cgType1Grants (bwpOf c b)]
/-- The BWPs that stop being used: the one that a switch leaves, or both of the PSCell when the SCG is deactivated. -/
def endedBwps (x : Answer "bwpEnded") : List Act :=
  if x.act.verb == "is" then let c := spCellName x.m; [downlink, uplinkDir].flatMap fun d => (x.m.active c d).toList.flatMap (endOfBwp c d)
  else ((x.m.active x.act.about x.act.value).filter (· != x.act.name)).toList.flatMap (endOfBwp x.act.about x.act.value)
def readEnded := look (answeringAll "bwpEnded" fun s => (isBwpSwitch s && inService s.before s.act.about) || (s.saying == .fact && s.act == groupDeactivated))

/-- When a BWP is deactivated, or when the SCG of the PSCell is, the configured downlink assignments and the configured uplink grants Type 2 on the BWP are cleared, and its configured uplink grants Type 1 are suspended. -/
abbrev bwpDeactivated : Rule (Answer "bwpEnded") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := endedBwps x ≠ []
  demands x := x.meets (endedBwps x) = true
  respected := answer _ (switchesBwp "PCell" uplinkDir "BWP 2") [clears cgType2Grants "PCell BWP 1", suspends cgType1Grants "PCell BWP 1"] { facts := [activeBwp "PCell" uplinkDir "BWP 1"] }
  broken := answer _ (switchesBwp "PCell" uplinkDir "BWP 2") [] { facts := [activeBwp "PCell" uplinkDir "BWP 1"] } [suspends cgType1Grants "PCell BWP 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bwpDeactivated.watch : Watch bwpDeactivated where read := readEnded

/-! ## Mode-B UE-initiated CSI reporting -/

/-- This configured grant Type 1, configured on this BWP of this cell, is indicated in the CSI-ReportConfig for mode-B UE-initiated reporting. -/
def grantOfReport (config grant c bwp : String) : Act := fact ("a configured grant Type 1 indicated in the CSI-ReportConfig " ++ config) (bwpOf c bwp) grant
/-- The CSI-ReportConfig of the UE Initiated Report Indication that the entity may send now. -/
def reportConfigNow (config : String) : Act := fact "the CSI-ReportConfig of the UE Initiated Report Indication" config
/-- The places (`bwpOf`) of the active UL BWPs, without the PSCell of a deactivated SCG. -/
def liveUplinkBwps (m : Memory) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == "the active UL BWP" && !psCellOff m f.about).map fun f => bwpOf f.about f.value
def grantsOfReport (m : Memory) : List String :=
  ((m.get "is" "the CSI-ReportConfig of the UE Initiated Report Indication").map (·.value)).toList.flatMap fun cfg => (m.facts.filter fun f => f.verb == "is" && f.name == "a configured grant Type 1 indicated in the CSI-ReportConfig " ++ cfg).map (·.value)
/-- A UE Initiated Report Indication on PUCCH, sent (`did`) or omitted (`omitted`). -/
def modeBSent (s : Step) (_ : List Step) : List (Answer "bwpModeB") :=
  if (s.saying == .deed || s.saying == .omission) && s.act.verb == "transmits" && s.act.name == reportIndication && s.act.value == pucch then
    [{ m := s.before, act := s.act, cause := s.cause, did := if s.saying == .deed then [s.act] else [], omitted := if s.saying == .omission then [s.act] else [] }] else []

/-- For mode-B UE-initiated CSI reporting, no UE Initiated Report Indication is sent on PUCCH for a CSI-ReportConfig when every configured grant Type 1 that it indicates is on a deactivated BWP or on the PSCell of the deactivated SCG. -/
abbrev noReportWithoutGrant : Rule (Answer "bwpModeB") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := grantsOfReport x.m ≠ [] ∧ (grantsOfReport x.m).all (fun g => !(liveUplinkBwps x.m).contains g) = true
  demands x := x.does (transmits reportIndication x.act.about pucch) = false
  respected := answer _ (transmits reportIndication "PCell" pucch) [] { facts := [reportConfigNow "R1", grantOfReport "R1" "CG1" "PCell" "BWP 2", activeBwp "PCell" uplinkDir "BWP 1"] }
  broken := answer _ (transmits reportIndication "PCell" pucch) [transmits reportIndication "PCell" pucch] { facts := [reportConfigNow "R1", grantOfReport "R1" "CG1" "PCell" "BWP 2", activeBwp "PCell" uplinkDir "BWP 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReportWithoutGrant.watch : Watch noReportWithoutGrant where read := look modeBSent

/-! ## BWPs of a Random Access procedure -/

/-- The carrier selected for the procedure; `none` when the course does not say it and the cell has two. -/
def carrierOf (x : Answer "bwpAtRa") : Option String :=
  match x.did.find? fun a => a.verb == "selects" && a.name == carrier with
  | some a => some a.value
  | none => if x.m.is (withSul x.act.about) then none else some nul
/-- The initial BWP that the text names: the one for RedCap for an (e)RedCap UE with it configured, otherwise the common one. -/
def initialFor (m : Memory) (redCapRole role c : String) : Option String := if anyRedCap m && (m.bwpBy redCapRole c).isSome then m.bwpBy redCapRole c else m.bwpBy role c

/-- The BWPs asked at the start of the procedure, each as the carrier or cell, the direction and the BWP. When PRACH occasions are missing on the active UL BWP: the initial UL BWP, and on the SpCell the initial DL BWP. Otherwise the UL BWP stays, and on the SpCell the DL BWP becomes the one with its bwp-Id. -/
def raBwps (x : Answer "bwpAtRa") : List (String × String × String) :=
  let c := x.act.about; let m := x.m
  (carrierOf x).toList.flatMap fun car => let u := ulOf c car
    (m.active u uplinkDir).toList.flatMap fun now =>
      if !m.is (prachOccasionsOn u now) then
        ((initialFor m initialUlBwpRedCap initialUlBwp u).map fun b => (u, uplinkDir, b)).toList
          ++ (if m.cellIs spCell c then ((initialFor m initialDlBwpRedCap initialDlBwp c).map fun b => (c, downlink, b)).toList else [])
      else (u, uplinkDir, now) :: (if m.cellIs spCell c then (m.active c downlink).toList.map fun d => (c, downlink, if sameBwpId d now then d else now) else [])
def readRaBwp := look (answeringAll "bwpAtRa" fun s => s.isDeed "initiates" raProcedure && (s.before.cellIs spCell s.act.about || s.before.cellIs sCell s.act.about))

/-- When a Random Access procedure starts on a Serving Cell, once the carrier is selected: without PRACH occasions on the active UL BWP of the carrier, this BWP becomes the one of initialUplinkBWP-RedCap for an (e)RedCap UE with it configured, else the one of initialUplinkBWP, and on the SpCell the active DL BWP becomes, by the same choice, the one of initialDownlinkBWP-RedCap or of initialDownlinkBWP;
with PRACH occasions, the UL BWP stays, and on the SpCell an active DL BWP with another bwp-Id than the active UL BWP is changed for the DL BWP with that bwp-Id, and kept when the ids agree. -/
abbrev raBwpSwitch : Rule (Answer "bwpAtRa") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := raBwps x ≠ []
  demands x := ((raBwps x).all fun (c, dir, b) => x.goes c dir b) = true
  respected := answer _ (initiates "PCell") [switchesBwp "PCell" uplinkDir "BWP 0", switchesBwp "PCell" downlink "BWP 0"]
    { facts := [cell spCell "PCell", activeBwp "PCell" uplinkDir "BWP 1", activeBwp "PCell" downlink "BWP 1", bwpRole initialUlBwp "PCell" "BWP 0", bwpRole initialDlBwp "PCell" "BWP 0"] }
  broken := answer _ (initiates "PCell") [switchesBwp "PCell" downlink "BWP 2"]
    { facts := [cell spCell "PCell", activeBwp "PCell" uplinkDir "BWP 1", activeBwp "PCell" downlink "BWP 2", prachOccasionsOn "PCell" "BWP 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raBwpSwitch.watch : Watch raBwpSwitch where read := readRaBwp

/-- The bwp-InactivityTimers that run and must stop: that of the cell and, for an SCell, that of the SpCell. -/
def raTimers (x : Answer "bwpAtRa") : List Act :=
  ([x.act.about] ++ (if x.m.cellIs sCell x.act.about then [spCellName x.m] else [])).filterMap fun c => if x.m.runs bwpInactivityTimer c then some (stops bwpInactivityTimer c) else none

/-- When a Random Access procedure starts on a Serving Cell, bwp-InactivityTimer of its active DL BWP stops if it runs, and for an SCell also that of the active DL BWP of the SpCell. -/
abbrev raStopsInactivity : Rule (Answer "bwpAtRa") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := raTimers x ≠ []
  demands x := x.meets (raTimers x) = true
  respected := answer _ (initiates "PCell") [stops bwpInactivityTimer "PCell"] { facts := [cell spCell "PCell"], timers := [(bwpInactivityTimer, "PCell")] }
  broken := answer _ (initiates "PCell") [] { facts := [cell spCell "PCell"], timers := [(bwpInactivityTimer, "PCell")] } [stops bwpInactivityTimer "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raStopsInactivity.watch : Watch raStopsInactivity where read := readRaBwp

def raCarrier {k : String} (x : Answer k) : String := if x.act.num == some 1 then sul else nul
/-- An (e)RedCap UE in RRC_IDLE or RRC_INACTIVE, with a procedure that is not for SIB1 request. -/
def redCapIdle (m : Memory) : Bool := anyRedCap m && (m.is inIdle || m.is rrcInactive) && !m.isFor forSib1Request
def isRaOn (s : Step) : Bool := s.isDeed "performs the Random Access procedure on the BWPs"

/-- The Random Access procedure runs on the active DL BWP of the SpCell and on the active UL BWP of the selected carrier of the Serving Cell. For an (e)RedCap UE in RRC_IDLE or RRC_INACTIVE the BWPs are those of its own rule, `redCapRaBwps`. -/
abbrev raOnActiveBwps : Rule (Answer "bwpRaOn") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := redCapIdle x.m = false ∧ (x.m.active (ulOf x.act.about (raCarrier x)) uplinkDir).isSome = true ∧ (x.m.active (spCellName x.m) downlink).isSome = true
  demands x := x.m.active (ulOf x.act.about (raCarrier x)) uplinkDir = some x.act.name ∧ x.m.active (spCellName x.m) downlink = some x.act.value
  respected := answer _ (performsRaOn "SCell1" nul "BWP 1" "BWP 2") [] { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 2", activeBwp "SCell1" uplinkDir "BWP 1"] }
  broken := answer _ (performsRaOn "SCell1" nul "BWP 1" "BWP 1") [] { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 2", activeBwp "SCell1" uplinkDir "BWP 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raOnActiveBwps.watch : Watch raOnActiveBwps where read := look (answeringAll "bwpRaOn" isRaOn)

/-- The UL BWP and the DL BWP for the procedure of an (e)RedCap UE in RRC_IDLE or RRC_INACTIVE. -/
def redCapUl (x : Answer "bwpRedCapRa") : Option String := initialFor x.m initialUlBwpRedCap initialUlBwp (ulOf x.act.about (raCarrier x))
def redCapDl (x : Answer "bwpRedCapRa") : Option String :=
  if x.m.isFor forSiRequest && x.m.is siResources && raCarrier x == sul then x.m.bwpBy initialDlBwp x.act.about else initialFor x.m initialDlBwpRedCap initialDlBwp x.act.about

/-- An (e)RedCap UE in RRC_IDLE or RRC_INACTIVE, for a procedure not initiated for SIB1 request, uses the UL BWP of initialUplinkBWP-RedCap when it is configured for the selected carrier, else that of initialUplinkBWP; it monitors the PDCCH on the BWP of initialDownlinkBWP-RedCap when it is configured, else on that of initialDownlinkBWP,
and on that of initialDownlinkBWP too when the procedure is for SI request with resources provided by RRC on the SUL carrier. -/
abbrev redCapRaBwps : Rule (Answer "bwpRedCapRa") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity", "UE"]
  applies x := redCapIdle x.m = true
  demands x := (redCapUl x).all (· == x.act.name) = true ∧ (redCapDl x).all (· == x.act.value) = true
  respected := answer _ (performsRaOn "PCell" nul "BWP 0 RedCap" "BWP 0") [] { facts := [ueKind redCap, inIdle, bwpRole initialUlBwpRedCap "PCell" "BWP 0 RedCap", bwpRole initialUlBwp "PCell" "BWP 0", bwpRole initialDlBwp "PCell" "BWP 0"] }
  broken := answer _ (performsRaOn "PCell" nul "BWP 0" "BWP 0") [] { facts := [ueKind redCap, inIdle, bwpRole initialUlBwpRedCap "PCell" "BWP 0 RedCap", bwpRole initialUlBwp "PCell" "BWP 0", bwpRole initialDlBwp "PCell" "BWP 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redCapRaBwps.watch : Watch redCapRaBwps where read := look (answeringAll "bwpRedCapRa" isRaOn)

/-! ## BWP switching asked by the PDCCH or by RRC -/

def raDoneBy {k : String} (x : Answer k) : Bool := x.act.verb == "receives a PDCCH for BWP switching" && x.act.num == some 1
/-- The procedure ongoing for the cell leaves the choice to the UE: the PDCCH does not complete it. -/
def switchIsFree {k : String} (x : Answer k) : Bool := raWith x.m x.act.about && !raDoneBy x
def readSwitchPdcch (kind : String) := look (answeringAll kind fun s => s.saying == .cause && isSwitchPdcch s.act)

/-- A PDCCH for BWP switching of a Serving Cell, or on dormancy of an SCell, is followed when no Random Access procedure is ongoing for the cell, or when its reception with the C-RNTI successfully completes that procedure: the entity switches to the BWP indicated, and cancels a triggered consistent LBT failure of the cell.
For dormancy, the DL BWP is that of dormantBWP-Id when entering, and that of firstOutsideActiveTimeBWP-Id or of firstWithinActiveTimeBWP-Id when leaving. -/
abbrev pdcchSwitchesBwp : Rule (Answer "bwpPdcch") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := switchTargets x.m x.act ≠ [] ∧ switchIsFree x = false
  demands x := ((switchTargets x.m x.act).all fun (dir, b) => x.goes x.act.about dir b) = true ∧ (x.m.is (pendingFact consistentLbt x.act.about) = false ∨ x.skips (cancelsReport consistentLbt x.act.about) = false)
  respected := answer _ (pdcchSwitch "PCell" "BWP 2" "") [switchesBwp "PCell" downlink "BWP 2"]
  broken := answer _ (pdcchSwitch "PCell" "BWP 2" "") [switchesBwp "PCell" downlink "BWP 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcchSwitchesBwp.watch : Watch pdcchSwitchesBwp where read := readSwitchPdcch "bwpPdcch"

def followsSwitch {k : String} (x : Answer k) : Bool := (switchTargets x.m x.act).any fun (dir, b) => x.switched x.act.about dir == some b

/-- While a Random Access procedure is ongoing for the cell, which the PDCCH does not successfully complete, the UE may switch the BWP as the PDCCH indicates, or ignore the PDCCH. -/
abbrev switchDuringRa : Rule (Answer "bwpChoice") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .may
  actors := ["UE", "MAC entity"]
  applies x := switchTargets x.m x.act ≠ [] ∧ switchIsFree x = true
  demands x := followsSwitch x = true ∨ x.does (ignores switchOrder) = true
  respected := answer _ (pdcchSwitch "PCell" "BWP 2" "") [ignores switchOrder] { facts := [cell spCell "PCell"], ongoing := true, raCell := "PCell" }
  broken := answer _ (pdcchSwitch "PCell" "BWP 2" "") [] { facts := [cell spCell "PCell"], ongoing := true, raCell := "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchDuringRa.watch : Watch switchDuringRa where read := readSwitchPdcch "bwpChoice"

/-- The ongoing procedure is stopped, and another one initiated, after the switch and not before. -/
def restartsRa {k : String} (x : Answer k) : Bool :=
  let isStart := fun (a : Act) => a.verb == "initiates" && a.name == raProcedure
  let isSwitch := fun (a : Act) => a.verb == "switches the active BWP to" && a.about == x.act.about
  !x.skips stopsRa && !x.omitted.any isStart && ((x.did.takeWhile fun a => !isStart a).any isSwitch || !x.did.any isStart)

/-- When the entity follows a PDCCH for BWP switching during a Random Access procedure ongoing for the cell, which the PDCCH does not successfully complete, it stops that procedure and initiates one after the switch. When it ignores the PDCCH, it goes on with the ongoing procedure: it neither stops it nor initiates another. -/
abbrev switchChoiceFollowed : Rule (Answer "bwpRaRestart") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := switchTargets x.m x.act ≠ [] ∧ switchIsFree x = true ∧ (followsSwitch x = true ∨ x.does (ignores switchOrder) = true)
  demands x := if followsSwitch x = true then restartsRa x = true else x.does stopsRa = false ∧ (x.did.any fun a => a.verb == "initiates" && a.name == raProcedure) = false
  respected := answer _ (pdcchSwitch "PCell" "BWP 2" "") [stopsRa, switchesBwp "PCell" downlink "BWP 2", initiates "PCell"] { facts := [cell spCell "PCell"], ongoing := true, raCell := "PCell" }
  broken := answer _ (pdcchSwitch "PCell" "BWP 2" "") [ignores switchOrder, stopsRa] { facts := [cell spCell "PCell"], ongoing := true, raCell := "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchChoiceFollowed.watch : Watch switchChoiceFollowed where read := readSwitchPdcch "bwpRaRestart"

/-- When RRC (re-)configures the BWPs of a Serving Cell for a switch, a consistent LBT failure triggered in the cell is cancelled; and when a Random Access procedure is ongoing for the cell, it is stopped and one is initiated after the switch. -/
abbrev rrcSwitchEffects : Rule (Answer "bwpRrc") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (pendingFact consistentLbt x.act.about) = true ∨ raWith x.m x.act.about = true
  demands x := (x.m.is (pendingFact consistentLbt x.act.about) = false ∨ x.skips (cancelsReport consistentLbt x.act.about) = false) ∧ (raWith x.m x.act.about = false ∨ restartsRa x = true)
  respected := answer _ (rrcSwitch "PCell" "BWP 2" "BWP 2") [stopsRa, switchesBwp "PCell" downlink "BWP 2", switchesBwp "PCell" uplinkDir "BWP 2", initiates "PCell"] { ongoing := true, raCell := "PCell" }
  broken := answer _ (rrcSwitch "PCell" "BWP 2" "BWP 2") [initiates "PCell", switchesBwp "PCell" downlink "BWP 2"] { ongoing := true, raCell := "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcSwitchEffects.watch : Watch rrcSwitchEffects where read := look (answeringAll "bwpRrc" (causeIs "receives an RRC (re-)configuration for BWP switching"))

/-! ## bwp-InactivityTimer -/

/-- The timer is of use on this DL BWP: not the BWP of defaultDownlinkBWP-Id when it is configured, nor the dormant one; without it, for a UE that is not (e)RedCap, neither the initial DL BWP nor the dormant one; for an (e)RedCap UE, not the one of initialDownlinkBWP-RedCap when it is configured, not the initial DL BWP when it is not. -/
def timerOfUse (m : Memory) (c b : String) : Bool :=
  if (m.bwpBy defaultDlBwpId c).isSome then m.bwpBy defaultDlBwpId c != some b && m.bwpBy dormantBwpId c != some b
  else if !anyRedCap m then m.bwpBy initialDlBwp c != some b && m.bwpBy dormantBwpId c != some b
  else initialFor m initialDlBwpRedCap initialDlBwp c != some b
/-- The BWP to which the entity falls back: that of defaultDownlinkBWP-Id, else the initial one. -/
def fallbackBwp (m : Memory) (c : String) : Option String := (m.bwpBy defaultDlBwpId c) <|> initialFor m initialDlBwpRedCap initialDlBwp c

/-- The cell is scheduled from this other cell: a PDCCH for it is received there. -/
def scheduledFrom (c other : String) : Act := fact "scheduled from the cell" other c
/-- Data on a cell, as the timer sees it. -/
def dataOnCell (kind c : String) (completesRaNow lbtFailedNow : Bool := false) : Act := { verb := "has data activity", name := kind, about := c, numbers := [if completesRaNow then 1 else 0, if lbtFailedNow then 1 else 0] }
def byUnicastPdcch := "PDCCH for the C-RNTI or CS-RNTI"
def byMulticastPdcch := "PDCCH for a multicast G-RNTI or G-CS-RNTI"
def byConfiguredTx := "MAC PDU sent in a configured uplink grant"
def byConfiguredRx := "MAC PDU received in a configured downlink assignment"

/-- The cells concerned by a cause, with what it is: a PDCCH for the C-RNTI or CS-RNTI concerns the cell where it is received and the cell that it schedules; one for multicast, the cell where it is received; a MAC PDU of a configured grant or assignment, its cell. -/
def activityOf (m : Memory) (a : Act) (did : List Act) : List Act :=
  let from_ := fun (c : String) => ((m.get "is" "scheduled from the cell" c).map (·.value)).getD c
  let raEnds := did.any fun d => d == considers raProcedure successfully
  if a.verb == "receives an uplink grant" then
    (if a.name == cRnti || a.name == csRnti then [from_ a.value, a.value].eraseDups.map fun c => dataOnCell byUnicastPdcch c (a.name == cRnti && (raEnds || a.flagged 1 grantFlags completesRa || a.flagged 1 grantFlags completesBfr)) else [])
  else if a.verb == "receives a downlink assignment" then
    (if a.name == cRnti || a.name == csRnti then [from_ a.value, a.value].eraseDups.map fun c => dataOnCell byUnicastPdcch c (a.name == cRnti && raEnds)
     else if (isGRnti a.name || isGCsRnti a.name) && m.is (multicastMtch a.name) then [dataOnCell byMulticastPdcch (from_ a.value)] else [])
  else if a.verb == "performs a PUSCH transmission" then
    (if configuredKind a.name then ((aboutsOf m "a cell").eraseDups.filter fun c => a.about.startsWith (c ++ " HARQ ")).map fun c => dataOnCell byConfiguredTx c false (a.flagged 0 performedFlags lbtFailed) else [])
  else if a.verb == "receives a transport block" && (a.name == configuredUnicast || a.name == configuredMulticast) && a.flagged 0 tbFlags decoded then [dataOnCell byConfiguredRx a.value]
  else []

def readActivity := look fun s r => if s.saying != .cause then [] else
  let r := (sameCause r); let did := (r.filter (·.saying == .deed)).map (·.act); let omitted := (r.filter (·.saying == .omission)).map (·.act)
  (activityOf s.after s.act did).map fun a => ({ m := s.after, act := a, cause := s.act, did, omitted } : Answer "bwpActivity")

/-- The activity restarts the timer: the timer is of use on the active DL BWP, the MAC PDU sent met no LBT failure, and no Random Access procedure is ongoing for the cell, or the PDCCH for the C-RNTI successfully completes it. -/
def restartsTimer (x : Answer "bwpActivity") : Bool :=
  (x.m.active x.act.about downlink).any (timerOfUse x.m x.act.about) && x.act.at 1 != some 1 && (!raWith x.m x.act.about || x.act.num == some 1)

/-- On an activated cell with bwp-InactivityTimer, the timer of the active DL BWP starts or restarts when a PDCCH for the C-RNTI or CS-RNTI with an assignment or a grant is received on the active BWP or for it, when a PDCCH for multicast with an assignment is received on it, when a MAC PDU is sent in a configured uplink grant without LBT failure indicated, or received in a configured downlink assignment.
It does not start so when the active DL BWP is the one to which the cell would fall back, or the dormant one for a UE that is not (e)RedCap or has a default BWP; nor while a Random Access procedure is ongoing for the cell, unless this PDCCH, for the C-RNTI, successfully completes it. -/
abbrev inactivityRestart : Rule (Answer "bwpActivity") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has bwpInactivityTimer x.act.about = true ∧ inService x.m x.act.about = true ∧ (x.m.active x.act.about downlink).isSome = true
  demands x := x.exactly (starts bwpInactivityTimer x.act.about) (restartsTimer x) = true
  respected := answer _ (dataOnCell byUnicastPdcch "PCell") [starts bwpInactivityTimer "PCell"] { facts := [cell spCell "PCell", configured bwpInactivityTimer [10] "PCell", activeBwp "PCell" downlink "BWP 1", bwpRole initialDlBwp "PCell" "BWP 0"] }
  broken := answer _ (dataOnCell byUnicastPdcch "PCell") [starts bwpInactivityTimer "PCell"] { facts := [cell spCell "PCell", configured bwpInactivityTimer [10] "PCell", activeBwp "PCell" downlink "BWP 0", bwpRole initialDlBwp "PCell" "BWP 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityRestart.watch : Watch inactivityRestart where read := readActivity

/-- When bwp-InactivityTimer of the active DL BWP expires, and this BWP is not one on which the timer is of no use, the cell switches to the DL BWP of defaultDownlinkBWP-Id when it is configured; otherwise to that of initialDownlinkBWP-RedCap for an (e)RedCap UE with it configured, and to that of initialDownlinkBWP in the other cases. -/
abbrev inactivityExpiry : Rule (Answer "bwpExpiry") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := inService x.m x.act.about = true ∧ (x.m.active x.act.about downlink).any (timerOfUse x.m x.act.about) = true ∧ (fallbackBwp x.m x.act.about).isSome = true
  demands x := (fallbackBwp x.m x.act.about).any (x.goes x.act.about downlink) = true
  respected := answer _ (expires bwpInactivityTimer "PCell") [switchesBwp "PCell" downlink "BWP 0"] { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 1", bwpRole initialDlBwp "PCell" "BWP 0"] }
  broken := answer _ (expires bwpInactivityTimer "PCell") [switchesBwp "PCell" downlink "BWP 2"] { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 1", bwpRole initialDlBwp "PCell" "BWP 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityExpiry.watch : Watch inactivityExpiry where read := look (answeringAll "bwpExpiry" fun s => s.saying == .cause && s.act.verb == "expires" && s.act.name == bwpInactivityTimer)

/-- When the entity changes the active DL BWP because of a PDCCH for BWP switching, on a cell with bwp-InactivityTimer, the timer of the new BWP starts or restarts, unless the new BWP is the one to which the cell would fall back, or the dormant one for a UE that is not (e)RedCap or has a default BWP: then it does not start after the switch. -/
abbrev inactivityAfterSwitch : Rule (Answer "bwpTimerAfterSwitch") where
  sources := [⟨"38.321", "5.15.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has bwpInactivityTimer x.act.about = true ∧ inService x.m x.act.about = true ∧ (x.switched x.act.about downlink).isSome = true
  demands x := if (x.switched x.act.about downlink).any (timerOfUse x.m x.act.about) = true then x.skips (starts bwpInactivityTimer x.act.about) = false
    else (x.afterSwitch x.act.about downlink).any (starts bwpInactivityTimer x.act.about).like = false
  respected := answer _ (pdcchSwitch "PCell" "BWP 1" "") [switchesBwp "PCell" downlink "BWP 1", starts bwpInactivityTimer "PCell"] { facts := [cell spCell "PCell", configured bwpInactivityTimer [10] "PCell", bwpRole initialDlBwp "PCell" "BWP 0"] }
  broken := answer _ (pdcchSwitch "PCell" "BWP 0" "") [switchesBwp "PCell" downlink "BWP 0", starts bwpInactivityTimer "PCell"] { facts := [cell spCell "PCell", configured bwpInactivityTimer [10] "PCell", bwpRole initialDlBwp "PCell" "BWP 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityAfterSwitch.watch : Watch inactivityAfterSwitch where read := readSwitchPdcch "bwpTimerAfterSwitch"

end FiveG.Mac
