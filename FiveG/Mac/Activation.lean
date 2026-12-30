import FiveG.Mac.BeamFailure

/-! The activation and deactivation of SCells (38.321 5.9) and of PDCP duplication (5.10).

## How a course says it

* An SCell is activated when the fact `activeCell` holds for it, said after the deed `activates sCell c` (or, for an SCell activated with a dormant first BWP, after the cause), and ended by `ceases` after its deactivation. An SCell without that fact is deactivated.
* An SCell Activation/Deactivation MAC CE, or the enhanced one, is written once for each configured SCell that it concerns: `sCellOrder enhanced cell activate trs`.
* The configuration of an SCell by upper layers is the cause `sCellAdded cell`, with `configured sCellStateWord [] cell` before it when sCellState is set to activated for it.
* The deactivation of the SCG is the fact `groupDeactivated` of the entity, as in `Bwp.lean`: what follows it, until the next cause, is what the entity does for its activated SCells.
* A Duplication Activation/Deactivation MAC CE, or a Duplication RLC one, is written once for each DRB, and for the RLC one once for the entities that it activates and once for those that it deactivates: `duplicationOrder rlc drb activate rlcs`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

def sCellCeName := "SCell Activation/Deactivation"
def enhancedSCellCeName := "Enhanced SCell Activation/Deactivation"
/-- An SCell Activation/Deactivation MAC CE (`enhanced`: the enhanced one) received, for this SCell: activating it or not, and indicating a TRS for it (only the enhanced one can). -/
def sCellOrder (enhanced : Bool) (c : String) (activate : Bool) (trs : Bool := false) : Act :=
  receivesCe (if enhanced then enhancedSCellCeName else sCellCeName) [if activate then 1 else 0, if trs then 1 else 0] c
/-- Upper layers configure an SCell. -/
def sCellAdded (c : String) : Act := fromUpper "configuration of an SCell" c
/-- sCellState set to activated for the SCell: `configured sCellStateWord [] c`. -/
def sCellStateWord := "sCellState"
/-- RRC configured the measurement reporting for fast unknown SCell activation. -/
def fastUnknownReporting := fact "configured with measurement reporting for fast unknown SCell activation"
/-- An interruption of the PCell, the PSCell or a PUCCH SCell due to the activation or deactivation of an SCell (38.133) holds now. -/
def sCellInterruption := fact "interrupted by the activation or deactivation of an SCell"
/-- What the entity indicates. -/
def trsInfo := "information regarding the TRS"
def sCellActivationIndication := "SCell activation indication"
/-- All active BWPs of the cell, as one thing that the entity deactivates. -/
def activeBwpsWord := "any active BWP"
/-- The SCell belongs, as a scheduled cell with the search space for multi-cell DCI of the same searchSpaceId, to this MC-DCI-SetOfCells. -/
def mcDciMember (c set : String) : Act := fact "a scheduled cell of the MC-DCI-SetOfCells" set c
/-- It monitors the PDCCH for scheduling multiple cells, for this set of cells: `monitors mcDciPdcch set`. -/
def mcDciPdcch := "PDCCH for scheduling multiple cells"

def duplicationCeName := "Duplication Activation/Deactivation"
def duplicationRlcCeName := "Duplication RLC Activation/Deactivation"
/-- A Duplication Activation/Deactivation MAC CE (`rlc`: the Duplication RLC one) received for this DRB, activating or deactivating, with the secondary RLC entities it indicates (for the RLC one). -/
def duplicationOrder (rlc : Bool) (drb : String) (activate : Bool) (rlcs : List Int := []) : Act :=
  receivesCe (if rlc then duplicationRlcCeName else duplicationCeName) ((if activate then 1 else 0) :: rlcs) drb
/-- The DRB is configured with PDCP duplication: `configured pdcpDuplication [] drb`. -/
def pdcpDuplication := "pdcp-Duplication"
/-- What the entity indicates to upper layers about the DRB (`about`), with the secondary RLC entities as numbers; the activation of PDCP duplication of the whole DRB is `duplicationActivation`. -/
def duplicationOff := "deactivation of PDCP duplication"
def duplicationOnRlc := "activation of PDCP duplication for the indicated secondary RLC entities"
def duplicationOffRlc := "deactivation of PDCP duplication for the indicated secondary RLC entities"
def duplicationOnAll := "activation of PDCP duplication for all configured RLC entities"

/-! ## Activation of an SCell -/

def isSCellOrder (a : Act) : Bool := a.verb == "receives the MAC CE" && (a.name == sCellCeName || a.name == enhancedSCellCeName)
def orderActivates (a : Act) : Bool := a.numbers.head? == some 1

/-- The BWP that a parameter gives the cell, if RRC gave one. -/
def firstDormant (m : Memory) (c : String) : Bool := (m.bwpBy firstActiveDlBwpId c).isSome && m.bwpBy firstActiveDlBwpId c == m.bwpBy dormantBwpId c

/-- What an activation asks, in the order of the text. `prior`: the SCell was deactivated before; `byConfig`: the activation comes with the configuration of the SCell. -/
def activationNeed (m : Memory) (a : Act) (did : List Act) : List Act :=
  let c := a.about; let prior := !m.is (activeCell c); let byConfig := a.verb == "is told by upper layers"
  let dlNow := (did.find? fun x => x.verb == "switches the active BWP to" && x.value == downlink && x.about == c).map (·.name) |>.or (m.active c downlink)
  let dormantAfter := dlNow.isSome && dlNow == m.bwpBy dormantBwpId c
  (if a.name == enhancedSCellCeName && prior && a.numbers.getD 1 0 == 1 then [indicates lower trsInfo c] else [])
  ++ (if prior || byConfig then
       (if !firstDormant m c then [activates sCell c] else if m.runs bwpInactivityTimer c then [stops bwpInactivityTimer c] else [])
       ++ ((m.bwpBy firstActiveDlBwpId c).toList.map fun b => switchesBwp c downlink b) ++ ((m.bwpBy firstActiveUlBwpId c).toList.map fun b => switchesBwp c uplinkDir b)
     else [])
  ++ (if m.has sCellDeactivationTimer c then [starts sCellDeactivationTimer c] else [])
  ++ (if !dormantAfter then (if m.is (suspendedType1 c) then [initialisesConfigured cgType1Grants c] else []) ++ [triggersReport phrWord] else [])
  ++ (if !byConfig && prior && m.is fastUnknownReporting then [indicates upper sCellActivationIndication c] else [])

/-- The starts of an activation: an SCell Activation/Deactivation MAC CE, or the enhanced one, activating the SCell; the configuration of an SCell with sCellState set to activated. -/
def readActivation := look (answering "scellActivation" fun s => s.saying == .cause && s.act.about != "" &&
  ((isSCellOrder s.act && orderActivates s.act) || (s.act == sCellAdded s.act.about && s.after.has sCellStateWord s.act.about)))

/-- When an SCell Activation/Deactivation MAC CE or the enhanced one activates an SCell, or upper layers configure an SCell with sCellState set to activated:
for the enhanced MAC CE with a TRS indicated for an SCell that was deactivated, lower layers get the information about the TRS; for an SCell that was deactivated, or one configured with sCellState activated,
the SCell is activated with its normal operation when firstActiveDownlinkBWP-Id is not the dormant BWP, and else its bwp-InactivityTimer stops if it runs (and normal operation is not applied), and the DL BWP and UL BWP of firstActiveDownlinkBWP-Id and firstActiveUplinkBWP-Id become active;
in every case sCellDeactivationTimer of the SCell, if configured, starts or restarts; when the active DL BWP is not the dormant BWP, the suspended configured uplink grants Type 1 of the SCell are initialised again and a PHR is triggered.
With the measurement reporting for fast unknown SCell activation configured, the MAC CE activating an SCell that was deactivated is told to upper layers. -/
abbrev sCellActivated : Rule (Answer "scellActivation") where
  sources := [⟨"38.321", "5.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets (activationNeed x.m x.act x.did) = true ∧ (firstDormant x.m x.act.about = false ∨ x.does (activates sCell x.act.about) = false)
  respected := answer _ (sCellOrder false "SCell1" true) [activates sCell "SCell1", starts sCellDeactivationTimer "SCell1", triggersReport phrWord] { facts := [configured sCellDeactivationTimer [] "SCell1"] }
  broken := answer _ (sCellOrder false "SCell1" true) [activates sCell "SCell1", triggersReport phrWord] { facts := [configured sCellDeactivationTimer [] "SCell1"] } [starts sCellDeactivationTimer "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sCellActivated.watch : Watch sCellActivated where read := readActivation

/-- Upon its configuration, an SCell without sCellState set to activated stays deactivated: it is not activated. -/
abbrev sCellStartsDeactivated : Rule (Answer "scellConfigured") where
  sources := [⟨"38.321", "5.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has sCellStateWord x.act.about = false
  demands x := x.does (activates sCell x.act.about) = false
  respected := answer _ (sCellAdded "SCell1") []
  broken := answer _ (sCellAdded "SCell1") [activates sCell "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sCellStartsDeactivated.watch : Watch sCellStartsDeactivated where read := look (answering _ fun s => s.saying == .cause && s.act.about != "" && s.act == sCellAdded s.act.about)

/-! ## Deactivation of an SCell -/

/-- What a deactivation asks for the SCell; with a Random Access procedure ongoing on it, that procedure is aborted. -/
def deactivationNeed (m : Memory) (c : String) : List Act :=
  [deactivates sCell c, stops sCellDeactivationTimer c, stops bwpInactivityTimer c, deactivates activeBwpsWord c, clears configuredAssignment c, clears cgType2Grants c, clears spCsiPusch c,
   suspends cgType1Grants c, flushes allHarq c, cancelsReport consistentLbt c] ++ (if m.ongoing && m.raCell == c then [stopsRa] else [])

/-- The deactivations: a MAC CE deactivating an SCell; the expiry of sCellDeactivationTimer of an activated SCell; the deactivation of the SCG, for each of its activated SCells. -/
def deactivations (s : Step) (r : List Step) : List (Answer "scellDeactivation") :=
  let after := r.takeWhile (·.saying != .cause)
  let mk := fun (m : Memory) (c : String) => ({ m, act := { s.act with about := c }, cause := s.cause, did := (after.filter (·.saying == .deed)).map (·.act), omitted := (after.filter (·.saying == .omission)).map (·.act) } : Answer "scellDeactivation")
  if s.saying == .cause && isSCellOrder s.act && !orderActivates s.act then [mk s.after s.act.about]
  else if s.saying == .cause && s.act.verb == "expires" && s.act.name == sCellDeactivationTimer && s.before.is (activeCell s.act.about) then [mk s.after s.act.about]
  else if s.saying == .fact && s.act == groupDeactivated && !s.before.is groupDeactivated then
    (s.before.facts.filter fun f => f.verb == "is" && f.name == "an activated Serving Cell" && s.before.cellIs sCell f.about).map fun f => mk s.before f.about
  else []

/-- When a MAC CE deactivates an SCell, when sCellDeactivationTimer of an activated SCell expires, or when the SCG of an activated SCell is deactivated: the SCell is deactivated, its sCellDeactivationTimer and bwp-InactivityTimer stop, its active BWPs are deactivated,
its configured downlink assignments and configured uplink grants Type 2 and its PUSCH resources for semi-persistent CSI reporting are cleared, its configured uplink grants Type 1 are suspended, its HARQ buffers are flushed, a consistent LBT failure triggered for it is cancelled;
and a Random Access procedure ongoing on it is aborted. -/
abbrev sCellDeactivation : Rule (Answer "scellDeactivation") where
  sources := [⟨"38.321", "5.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets (deactivationNeed x.m x.act.about) = true
  respected := answer _ (sCellOrder false "SCell1" false) (deactivationNeed {} "SCell1")
  broken := answer _ (sCellOrder false "SCell1" false) [deactivates sCell "SCell1"] {} [flushes allHarq "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sCellDeactivation.watch : Watch sCellDeactivation where read := look deactivations

/-! ## Restart of sCellDeactivationTimer -/

/-- The activated SCells with sCellDeactivationTimer whose timer the cause restarts: for a grant or an assignment on the PDCCH for a cell, the cell and the cell that schedules it; for a MAC PDU sent in a configured uplink grant without LBT failure, or received in a configured downlink assignment, its cell.
With `lbt`, the cells of a MAC PDU sent in a configured uplink grant with an LBT failure indicated. -/
def restartCells (m : Memory) (a : Act) (lbt : Bool) : List String :=
  let timed := fun (c : String) => m.cellIs sCell c && m.is (activeCell c) && m.has sCellDeactivationTimer c
  let cells := (m.facts.filter fun f => f.verb == "is" && f.name == "an activated Serving Cell").map (·.about)
  let ofProcess := fun (p : String) => cells.filter fun c => p.startsWith (c ++ " HARQ ")
  (if lbt then (if a.verb == "performs a PUSCH transmission" && a.name == configuredGrant && a.flagged 0 performedFlags lbtFailed then ofProcess a.about else [])
   else if (a.verb == "receives a downlink assignment" || a.verb == "receives an uplink grant") then
     a.value :: ((m.get "is" "scheduled from the cell" a.value).map (·.value)).toList
   else if a.verb == "performs a PUSCH transmission" && a.name == configuredGrant && !a.flagged 0 performedFlags lbtFailed then ofProcess a.about
   else if a.verb == "receives a transport block" && (a.name == configuredUnicast || a.name == configuredMulticast) then [a.value]
   else []).filter timed

def readRestart := look (answering "scellRestart" fun s => s.saying == .cause && (restartCells s.after s.act false != [] || restartCells s.after s.act true != []))

/-- sCellDeactivationTimer of an activated SCell restarts when a PDCCH on it gives an uplink grant or a downlink assignment, when a PDCCH on the cell that schedules it gives one for it, when a MAC PDU is transmitted in a configured uplink grant of it and lower layers indicate no LBT failure,
and when a MAC PDU is received in a configured downlink assignment of it; a MAC PDU transmitted in a configured uplink grant with an LBT failure indicated does not restart it. -/
abbrev sCellTimerRestart : Rule (Answer "scellRestart") where
  sources := [⟨"38.321", "5.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets ((restartCells x.m x.act false).map (starts sCellDeactivationTimer ·)) = true ∧ ((restartCells x.m x.act true).all fun c => !x.does (starts sCellDeactivationTimer c)) = true
  respected := answer _ (dlAssignment cRnti "SCell1" "SCell1 HARQ 0" 1) [starts sCellDeactivationTimer "SCell1"] { facts := [cell sCell "SCell1", activeCell "SCell1", configured sCellDeactivationTimer [] "SCell1"] }
  broken := answer _ (dlAssignment cRnti "SCell1" "SCell1 HARQ 0" 1) [] { facts := [cell sCell "SCell1", activeCell "SCell1", configured sCellDeactivationTimer [] "SCell1"] } [starts sCellDeactivationTimer "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sCellTimerRestart.watch : Watch sCellTimerRestart where read := readRestart

/-! ## A deactivated SCell -/

/-- An output of the entity on, or for, an SCell, or for a set of cells with an SCell. `what`: the act; `forbidden`: the SCell, or one of the set, is deactivated.
From: 38.321 5.9 -/
structure DeactivatedUse where
  what : Act
  forbidden : Bool
deriving DecidableEq

/-- The cell that an output concerns: the cell of a transmission, a report, a monitoring or a use of a BWP. -/
def outputCell (a : Act) : Option String :=
  if a.verb == "transmits" || a.verb == "reports" || a.verb == "monitors" || a.verb == "uses a BWP" then some a.about else none

def deactivatedUses (s : Step) (_ : List Step) : List DeactivatedUse :=
  if s.saying != .deed then [] else
  let m := s.before
  let off := fun (c : String) => m.cellIs sCell c && !m.is (activeCell c)
  match outputCell s.act with
  | some c =>
    if s.act.verb == "monitors" && s.act.name == mcDciPdcch then
      let members := (m.facts.filter fun f => f.verb == "is" && f.name == "a scheduled cell of the MC-DCI-SetOfCells" && f.value == c).map (·.about)
      if members.any (m.cellIs sCell) then [⟨s.act, members.any off⟩] else []
    else if m.cellIs sCell c then [⟨s.act, off c⟩] else []
  | none => []

/-- On a deactivated SCell the entity transmits no SRS, no UL-SCH, no RACH and no PUCCH, reports and logs no CSI for it, and monitors no PDCCH on it or for it; and when the SCell is a scheduled cell of an MC-DCI-SetOfCells with the multi-cell search space of the same searchSpaceId, it does not monitor the PDCCH for scheduling multiple cells for that set. -/
abbrev nothingOnDeactivated : Rule DeactivatedUse where
  sources := [⟨"38.321", "5.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.forbidden = false
  respected := ⟨transmits srs "SCell1", false⟩
  broken := ⟨transmits srs "SCell1", true⟩
  respected_ok := by decide
  broken_ok := by decide
def nothingOnDeactivated.watch : Watch nothingOnDeactivated where read := look deactivatedUses

/-- The HARQ feedback for a MAC PDU with an SCell Activation/Deactivation MAC CE, or the enhanced one, is not left out because of an interruption of the PCell, the PSCell or a PUCCH SCell due to the activation or deactivation of SCells. -/
abbrev feedbackDespiteInterruption : Rule (Answer "scellFeedback") where
  sources := [⟨"38.321", "5.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is sCellInterruption = true
  demands x := x.skips sendsHarqFeedback = false
  respected := answer _ (sCellOrder false "SCell1" true) [sendsHarqFeedback] { facts := [sCellInterruption] }
  broken := answer _ (sCellOrder false "SCell1" true) [] { facts := [sCellInterruption] } [sendsHarqFeedback]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedbackDespiteInterruption.watch : Watch feedbackDespiteInterruption where read := look (answering _ fun s => s.saying == .cause && isSCellOrder s.act)

/-- The network may activate and deactivate the SCells configured for the MAC entity: an SCell Activation/Deactivation MAC CE, or the enhanced one, concerns a configured SCell. -/
abbrev networkMayActivate : Rule (Answer "scellOrder") where
  sources := [⟨"38.321", "5.9"⟩]
  strength := .may
  actors := ["network", "gNB"]
  applies x := True
  demands x := x.m.cellIs sCell x.act.about = true
  respected := answer _ (sCellOrder false "SCell1" true) [] { facts := [cell sCell "SCell1"] }
  broken := answer _ (sCellOrder false "SCell1" true) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayActivate.watch : Watch networkMayActivate where read := look (answering _ fun s => s.saying == .cause && isSCellOrder s.act)

/-! ## PDCP duplication (5.10) -/

def isDuplicationOrder (a : Act) : Bool := a.verb == "receives the MAC CE" && (a.name == duplicationCeName || a.name == duplicationRlcCeName)

/-- What a duplication MAC CE asks for its DRB. -/
def duplicationNeed (a : Act) : Act :=
  let on := a.numbers.head? == some 1
  if a.name == duplicationCeName then indicates upper (if on then duplicationActivation else duplicationOff) a.about
  else indicates upper (if on then duplicationOnRlc else duplicationOffRlc) a.about (a.numbers.drop 1)

/-- For a DRB configured with PDCP duplication: a Duplication Activation/Deactivation MAC CE activating, or deactivating, its duplication is told to upper layers as the activation, or the deactivation, of the PDCP duplication of the DRB;
a Duplication RLC Activation/Deactivation MAC CE activating, or deactivating, duplication for RLC entities of the DRB is told to upper layers as the activation, or deactivation, for the secondary RLC entities that it indicates. -/
abbrev duplicationByCe : Rule (Answer "dupCe") where
  sources := [⟨"38.321", "5.10"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has pdcpDuplication x.act.about = true
  demands x := x.fulfils (duplicationNeed x.act) = true
  respected := answer _ (duplicationOrder true "DRB1" true [1, 2]) [indicates upper duplicationOnRlc "DRB1" [1, 2]] { facts := [configured pdcpDuplication [] "DRB1"] }
  broken := answer _ (duplicationOrder true "DRB1" true [1, 2]) [indicates upper duplicationOnRlc "DRB1" [1]] { facts := [configured pdcpDuplication [] "DRB1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationByCe.watch : Watch duplicationByCe where read := look (answering _ fun s => s.saying == .cause && isDuplicationOrder s.act)

/-- The network may activate and deactivate the PDCP duplication of the DRBs configured with it: a Duplication Activation/Deactivation MAC CE, or a Duplication RLC one, concerns a DRB configured with PDCP duplication. -/
abbrev networkMayDuplicate : Rule (Answer "dupOrder") where
  sources := [⟨"38.321", "5.10"⟩]
  strength := .may
  actors := ["network", "gNB"]
  applies x := True
  demands x := x.m.has pdcpDuplication x.act.about = true
  respected := answer _ (duplicationOrder false "DRB1" true) [] { facts := [configured pdcpDuplication [] "DRB1"] }
  broken := answer _ (duplicationOrder false "DRB1" true) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayDuplicate.watch : Watch networkMayDuplicate where read := look (answering _ fun s => s.saying == .cause && isDuplicationOrder s.act)

/-- When the activation of PDCP duplication for all configured RLC entities of a DRB configured with PDCP duplication is triggered as 5.4.1 says, it is told to upper layers. -/
abbrev duplicationForAll : Rule (Answer "dupTriggered") where
  sources := [⟨"38.321", "5.10"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has pdcpDuplication x.act.about = true
  demands x := x.fulfils (indicates upper duplicationOnAll x.act.about) = true
  respected := answer _ (triggersReport duplicationActivation "DRB1") [indicates upper duplicationOnAll "DRB1"] { facts := [configured pdcpDuplication [] "DRB1"] }
  broken := answer _ (triggersReport duplicationActivation "DRB1") [] { facts := [configured pdcpDuplication [] "DRB1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationForAll.watch : Watch duplicationForAll where read := look (answering _ fun s => s.isDeed "triggers" duplicationActivation)

end FiveG.Mac
