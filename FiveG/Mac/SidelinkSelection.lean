import FiveG.Mac.EventTriggeredReports
import FiveG.Mac.ListenBeforeTalk

/-! The sidelink grant that the MAC entity selects for itself (resource allocation mode 2, scheme 2): 38.321 5.22.1.1 from its third paragraph, 5.22.1.2, 5.22.1.2a, 5.22.1.2b, 5.22.1.2c and 5.22.1.11.

## How a course says it

* A Sidelink process has a name, such as `"SL 1"`. The entity decides to create a selected sidelink grant for it: the cause `createsSlGrant p several`, and the fact `slSeveral p` while the grant is for several MAC PDUs or SL-PRSs.
* What waits for this grant is a set of facts about the process: `slWaiting p what`, `what` one of `discoveryData`, `bridData`, `daaData`, `slData` (NR sidelink communication), `slPrs`, `slMacCe`; `slFeedbackOn p`: the logical channel has sl-HARQ-FeedbackEnabled enabled.
* A pool is described by facts `poolIs property pool`; the one selected by `slPool p pool`.
* A resource (time and frequency) has a number, in order of time. What the entity knows of it is a set of facts `resIs property n`: in the pool, indicated by the physical layer, in the preferred resource set received, within the remaining PDB, and so on. The demand of the text on a choice is then a list of properties that the chosen resources have, and a list of those they do not have.
* The choice is the deed `picks role p resources`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def createsSlGrant (p : String) (several : Bool) : Act := { verb := "decides to create a selected sidelink grant", about := p, numbers := [if several then 1 else 0] }
def slSeveral (p : String) : Act := fact "used for transmissions of multiple MAC PDUs or SL-PRSs" "" p
def slWaitingWord (what : String) : String := "the process of a pending sidelink transmission of " ++ what
def slWaiting (p what : String) : Act := fact (slWaitingWord what) "" p
def discoveryData := "NR sidelink discovery"
def bridData := "BRID for A2X communication"
def daaData := "DAA for A2X communication"
def slData := "NR sidelink communication"
def slPrs := "SL-PRS"
def slMacCe := "Sidelink MAC CEs"
def slFeedbackOn (p : String) : Act := fact "used for a logical channel with sl-HARQ-FeedbackEnabled enabled" "" p
def slPool (p pool : String) : Act := fact "the process with the selected pool of resources" pool p
def poolOf (m : Memory) (p : String) : String := ((m.get "is" "the process with the selected pool of resources" p).map (·.value)).getD ""
def poolIs (property pool : String) : Act := fact ("a pool of resources " ++ property) "" pool
def severalCarriers := fact "configured with multiple carrier frequencies for the sidelink"

/-- Properties of pools. -/
def dedicatedPrs := "that is a Dedicated SL-PRS resource pool"
def forDiscovery := "of sl-BWP-DiscPoolConfig or sl-BWP-DiscPoolConfigCommon"
def discSelected := "of sl-DiscTxPoolSelected"
def forA2x := "of sl-BWP-PoolConfigA2X or sl-BWP-PoolConfigCommonA2X"
def forBrid := "with sl-A2X-Service brid or bridAndDAA"
def forDaa := "with sl-A2X-Service daa or bridAndDAA"
def withPsfch := "configured with PSFCH resources"
def allowsPrs := "that allows SL-PRS transmission"
def allSetsFailed := "whose RB sets all have a detected and not cancelled Sidelink consistent LBT failure"
def someSetsFailed := "with some RB sets, not all, with a detected and not cancelled Sidelink consistent LBT failure"
def exceptional := "that is sl-TxPoolExceptional"
def Memory.pool (m : Memory) (property pool : String) : Bool := m.is (poolIs property pool)
def Memory.anyPool (m : Memory) (property : String) : Bool := m.facts.any fun f => f.verb == "is" && f.name == (poolIs property "").name
def Memory.waits (m : Memory) (p what : String) : Bool := m.is (slWaiting p what)

/-- A pool that is neither for discovery, nor for A2X communication, nor dedicated to SL-PRS. -/
def plainPool (m : Memory) (pool : String) : Bool := !m.pool forDiscovery pool && !m.pool forA2x pool && !m.pool dedicatedPrs pool
def a2xPool (m : Memory) (service pool : String) : Bool := if m.anyPool service then m.pool service pool && m.pool forA2x pool else plainPool m pool
/-- The pool is one that the text lets the entity select for what waits. -/
def poolFits (m : Memory) (p pool : String) : Bool :=
  let several := m.is (slSeveral p); let feedback := m.is (slFeedbackOn p)
  if m.waits p discoveryData then (if m.anyPool forDiscovery then m.pool discSelected pool else !m.pool dedicatedPrs pool)
  else if m.waits p bridData then a2xPool m forBrid pool
  else if m.waits p daaData then a2xPool m forDaa pool
  else if (several || m.waits p slData) && feedback then m.pool withPsfch pool && plainPool m pool
  else if !several && m.waits p slData then plainPool m pool
  else if m.waits p slPrs then m.pool allowsPrs pool
  else plainPool m pool

def choosesPool (p pool : String) : Act := { verb := "selects the pool of resources", about := p, name := pool }
def checksReselection (p : String) : Act := { performs "5.22.1.2" with about := p }
def reselectsCarrier (p : String) : Act := { performs "5.22.1.11" with about := p }
def isSlCreation (s : Step) : Bool := causeIs "decides to create a selected sidelink grant" s
/-- Something waits for which the text has the entity create a grant. -/
def someWaits (m : Memory) (p : String) : Bool := [discoveryData, bridData, daaData, slData, slPrs, slMacCe].any (m.waits p)
/-- No other pool was selected on account of an LBT failure: this deed is the selection of 5.22.1.1 for what waits. -/
def poolLost (m : Memory) (p : String) : Bool := poolOf m p != "" && m.pool allSetsFailed (poolOf m p)
/-- Pools of this kind for which a selection is possible are configured. -/
def needsPool (m : Memory) (p : String) : Bool := poolOf m p == "" || !m.is (slSeveral p)

def slSelectedGrant := "selected sidelink grant"

/-- The pool selected for a selected sidelink grant is one that the waiting transmission allows. Discovery: sl-DiscTxPoolSelected if a discovery pool configuration is there, or else a pool that is not dedicated to SL-PRS. BRID (or DAA) for A2X: a pool of the A2X configuration whose sl-A2X-Service says so, when there is one; or else a pool that is for neither A2X nor discovery nor dedicated to SL-PRS.
Feedback enabled for the logical channel: a pool with PSFCH among those that are for neither discovery nor A2X nor dedicated. SL-PRS: a pool that allows SL-PRS. Sidelink data without feedback and the Sidelink MAC CEs: a pool that is for neither discovery nor A2X nor dedicated. With several carriers, the pools of the selected carriers obey the same for data and for MAC CEs. -/
abbrev slPoolFits : Rule (Answer "slPoolFits") where
  sources := [⟨"38.321", "5.22.1.1"⟩, ⟨"38.321", "5.22.1.11"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := someWaits x.m x.act.about = true ∧ poolLost x.m x.act.about = false
  demands x := poolFits x.m x.act.about x.act.name = true
  respected := { m := { facts := [slWaiting "SL 1" slData, slFeedbackOn "SL 1", poolIs withPsfch "Pool 2"] }, act := choosesPool "SL 1" "Pool 2", cause := createsSlGrant "SL 1" false }
  broken := { m := { facts := [slWaiting "SL 1" bridData, poolIs forBrid "Pool 5", poolIs forA2x "Pool 5"] }, act := choosesPool "SL 1" "Pool 2", cause := createsSlGrant "SL 1" false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPoolFits.watch : Watch slPoolFits where read := look (answeringAll "slPoolFits" (fun s => s.isDeed "selects the pool of resources"))

/-- With a single carrier frequency, when Sidelink consistent LBT failure is detected in all the RB sets of the selected pool, the pool selected instead has PSFCH if feedback is enabled for the logical channel, and is neither for discovery nor one whose RB sets all have such a failure. -/
abbrev slPoolAfterLbt : Rule (Answer "slPoolAfterLbt") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := poolLost x.m x.act.about = true ∧ x.m.is severalCarriers = false
  demands x := (!x.m.is (slFeedbackOn x.act.about) || x.m.pool withPsfch x.act.name) = true ∧ x.m.pool forDiscovery x.act.name = false ∧ x.m.pool allSetsFailed x.act.name = false
  respected := { m := { facts := [slWaiting "SL 1" slData, slPool "SL 1" "Pool 1", poolIs allSetsFailed "Pool 1"] }, act := choosesPool "SL 1" "Pool 2", cause := createsSlGrant "SL 1" false }
  broken := { m := { facts := [slWaiting "SL 1" slData, slPool "SL 1" "Pool 1", poolIs allSetsFailed "Pool 1", poolIs allSetsFailed "Pool 2"] }, act := choosesPool "SL 1" "Pool 2", cause := createsSlGrant "SL 1" false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPoolAfterLbt.watch : Watch slPoolAfterLbt where read := look (answeringAll "slPoolAfterLbt" (fun s => s.isDeed "selects the pool of resources"))

/-- When the entity has decided to create a selected sidelink grant and data, an SL-PRS or a Sidelink MAC CE waits: with a single carrier frequency, it selects a pool of resources (for a grant of several transmissions, if it has none yet), and another one when all the RB sets of the selected pool have a Sidelink consistent LBT failure, clearing then a grant for a single transmission that it has on that pool; with several carriers, it starts the TX carrier (re-)selection of 5.22.1.11 instead. It then performs the TX resource (re-)selection check. -/
abbrev slGrantCreation : Rule (Answer "slGrantCreation") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := someWaits x.m x.act.about = true
  demands x := (let p := x.act.about; let need := needsPool x.m p || (poolLost x.m p && !x.m.is severalCarriers)
    (!need || (if x.m.is severalCarriers then !x.skips (reselectsCarrier p) else !x.omitted.any fun a => a.verb == "selects the pool of resources" && a.about == p))
    && (x.m.is severalCarriers || !x.does (reselectsCarrier p)) && (!(poolLost x.m p && !x.m.is severalCarriers && !x.m.is (slSeveral p)) || !x.skips (clears slSelectedGrant p))) = true ∧ x.fulfils (checksReselection x.act.about) = true
  respected := answer _ (createsSlGrant "SL 1" false) [choosesPool "SL 1" "Pool 1", checksReselection "SL 1"] { facts := [slWaiting "SL 1" slData] }
  broken := answer _ (createsSlGrant "SL 1" false) [choosesPool "SL 1" "Pool 1", reselectsCarrier "SL 1"] { facts := [slWaiting "SL 1" slData] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slGrantCreation.watch : Watch slGrantCreation where read := look (answeringAll "slGrantCreation" (isSlCreation))

/-! ## The TX resource (re-)selection check (5.22.1.2) -/

def slCounter := "SL_RESOURCE_RESELECTION_COUNTER"
def hasSlGrant (p : String) : Act := fact "in possession of a selected sidelink grant" "" p
/-- The draw in [0, 1], in hundredths, made when the counter was 1. -/
def keepDraw (p : String) (v : Int) : Act := known "value drawn between 0 and 1 when SL_RESOURCE_RESELECTION_COUNTER was 1" v p
def keepParam := "sl-ProbResourceKeep"
def drawOf (m : Memory) (p : String) : Option Int := m.knows "value drawn between 0 and 1 when SL_RESOURCE_RESELECTION_COUNTER was 1" p
def counterDone (m : Memory) (p : String) : Bool := m.number slCounter p == some 0
/-- The conditions of the check that are told by one fact about the process. The last three but one hold when the UE also chooses neither to segment nor to transmit. -/
def reselectionFacts : List String := ["with no transmission of a MAC PDU of its grants in the SL DRX Active time of the destination", "with a pool of resources configured or reconfigured by RRC", "without any transmission on its selected sidelink grant during the last second",
  "with a grant too small for an RLC SDU that the UE chooses not to segment", "with a grant too late for the remaining PDB or SL-PRS delay budget, which the UE chooses not to use", "with a MAC PDU sent in none of its consecutive slots because of Sidelink LBT failures"]
def unusedOpportunities (p : String) (n : Int) : Act := known "consecutive unused transmission opportunities" n p
def reselectionDue (m : Memory) (p : String) : Bool :=
  (reselectionFacts.any fun f => m.is (fact f "" p)) || (counterDone m p && (match drawOf m p, m.param keepParam with | some v, some k => k < v | _, _ => false)) || !m.is (hasSlGrant p)
  || (match m.param "sl-ReselectAfter", m.knows "consecutive unused transmission opportunities" p with | some a, some n => n == a | _, _ => false)
  || (!m.is severalCarriers && m.pool someSetsFailed (poolOf m p))
def triggersReselection (p : String) : Act := { verb := "triggers", name := "TX resource (re-)selection", about := p }
def isReselectionCheck (s : Step) : Bool := s.isDeed "performs" "5.22.1.2"

def carrierJustChosen (p : String) : Act := fact "just past a TX carrier (re-)selection" "" p

/-- The check triggers the TX resource (re-)selection of the Sidelink process, and clears its selected sidelink grant if it has one, exactly when one of these holds: no transmission of a MAC PDU of its grants has its PSCCH and 2nd stage SCI in the SL DRX Active time of the destination; SL_RESOURCE_RESELECTION_COUNTER is 0 and the value drawn when it was 1 is above sl-ProbResourceKeep; the pool is configured or reconfigured by RRC; there is no selected grant on the pool;
nothing was sent on its resources in the last second; the consecutive unused opportunities are as many as sl-ReselectAfter, if configured; an RLC SDU does not fit at the highest MCS allowed and the UE chooses not to segment it; the grant is too late for the remaining PDB or SL-PRS delay budget and the UE chooses not to use it; with one carrier, some RB sets of a pool of several have a Sidelink consistent LBT failure; Sidelink LBT failures prevented a MAC PDU from being sent in any of its consecutive slots.
With several carriers, the TX carrier (re-)selection is triggered too, unless it has just been performed. -/
abbrev slReselectionCheck : Rule (Answer "slReselectionCheck") where
  sources := [⟨"38.321", "5.22.1.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; let due := reselectionDue x.m p
    x.exactly (triggersReselection p) due && (!due || !x.m.is (hasSlGrant p) || !x.skips (clears slSelectedGrant p)) && (!due || !x.m.is severalCarriers || x.m.is (carrierJustChosen p) || !x.skips (reselectsCarrier p)) && (due || !x.does (reselectsCarrier p))) = true
  respected := { m := { facts := [hasSlGrant "SL 1", configured "sl-ReselectAfter" [3], unusedOpportunities "SL 1" 3] }, act := checksReselection "SL 1", cause := { verb := "begins" }, did := [clears slSelectedGrant "SL 1", triggersReselection "SL 1"] }
  broken := { m := { facts := [hasSlGrant "SL 1", configured "sl-ReselectAfter" [3], unusedOpportunities "SL 1" 2] }, act := checksReselection "SL 1", cause := { verb := "begins" }, did := [clears slSelectedGrant "SL 1", triggersReselection "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReselectionCheck.watch : Watch slReselectionCheck where read := look (answeringAll "slReselectionCheck" (isReselectionCheck))

def reservationInterval := "resource reservation interval"
def reservationOf (m : Memory) (p : String) : Option Int := m.number reservationInterval p
/-- The factor of the interval of the counter: 1 from 100 ms on, else 100 over max(20, interval). The rounding signs of the formula are lost in the text at hand: the quotient is rounded down for the least value and up for the greatest, so that nothing correct is refused. -/
def counterFactor (interval : Int) (up : Bool) : Int := if 100 ≤ interval then 1 else (100 + (if up then max 20 interval - 1 else 0)) / max 20 interval
def reusesGrant (p : String) : Act := { verb := "reuses the previously selected sidelink grant", about := p }

/-- The transmission made is the last one of its MAC PDU or SL-PRS. -/
def lastSlTransmission (p : String) : Act := fact "at the last transmission of its MAC PDU or SL-PRS" "" p

/-- SL_RESOURCE_RESELECTION_COUNTER is set to an integer drawn at random, all values being as likely: between 5 and 15 when the resource reservation interval is at least 100 ms; when it is lower, between 5 and 15 times the quotient of 100 by the greater of 20 and the interval. It counts only for a grant of several transmissions, and the last transmission of a MAC PDU or SL-PRS takes 1 from it. -/
abbrev slCounterDrawn : Rule (Answer "slCounterDrawn") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (reservationOf x.m x.act.about).isSome = true ∧ x.act.num.isSome = true ∧ x.m.is (lastSlTransmission x.act.about) = false
  demands x := ∀ i ∈ reservationOf x.m x.act.about, ∀ n ∈ x.act.num, 5 * counterFactor i false ≤ n ∧ n ≤ 15 * counterFactor i true
  respected := { m := { values := [sets reservationInterval 50 "SL 1"] }, act := sets slCounter 24 "SL 1", cause := { verb := "begins" } }
  broken := { m := { values := [sets reservationInterval 200 "SL 1"] }, act := sets slCounter 24 "SL 1", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCounterDrawn.watch : Watch slCounterDrawn where read := look (answeringAll "slCounterDrawn" (fun s => s.isDeed "sets" slCounter))

def sameGrantKept (m : Memory) (p : String) : Bool := !reselectionDue m p && m.is (slSeveral p) && counterDone m p && (match drawOf m p, m.param keepParam with | some v, some k => v ≤ k | _, _ => false)

/-- For a grant of several transmissions, when the check triggers no TX resource (re-)selection, SL_RESOURCE_RESELECTION_COUNTER is 0 and the value drawn when it was 1 is at most sl-ProbResourceKeep: the selected sidelink grant is cleared, the counter is set to a new drawn value, and the grant selected before is used again, with its resource reservation interval, to determine the PSCCH and PSSCH durations and the pending SL-PRS transmissions. In no other case is the former grant reused. -/
abbrev slGrantKept : Rule (Answer "slGrantKept") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; let keep := sameGrantKept x.m p; (!keep || (!x.skips (clears slSelectedGrant p) && !x.skips { verb := "sets", name := slCounter, about := p })) && x.exactly (reusesGrant p) keep) = true
  respected := { m := { facts := [hasSlGrant "SL 1", slSeveral "SL 1", configured keepParam [60], keepDraw "SL 1" 40, lastSlTransmission "SL 1"], values := [sets reservationInterval 100 "SL 1", sets slCounter 0 "SL 1"] }, act := checksReselection "SL 1", cause := { verb := "begins" }, did := [clears slSelectedGrant "SL 1", sets slCounter 9 "SL 1", reusesGrant "SL 1"] }
  broken := { m := { facts := [hasSlGrant "SL 1", slSeveral "SL 1", configured keepParam [60], keepDraw "SL 1" 80], values := [sets slCounter 0 "SL 1"] }, act := checksReselection "SL 1", cause := { verb := "begins" }, did := [clears slSelectedGrant "SL 1", reusesGrant "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slGrantKept.watch : Watch slGrantKept where read := look (answeringAll "slGrantKept" (isReselectionCheck))

/-! ## What the selection tells the physical layer, and its quantities -/

def isReselection (s : Step) : Bool := s.isDeed "triggers" "TX resource (re-)selection"
def rbSetInfo := "RB sets with a detected and not cancelled Sidelink consistent LBT failure"
def slActiveTime := "SL DRX Active time of the destination"
/-- SL DRX is configured in a destination that receives the SL-SCH data of this process. -/
def slDrxAtPeer (p : String) : Act := fact "with SL DRX configured in the destination UE" "" p

/-- When the TX resource (re-)selection is triggered, the entity indicates to the physical layer: the RB sets for which Sidelink consistent LBT failure was detected and not cancelled, if sl-lbt-FailureRecoveryConfig is configured in the SL BWP; and the SL DRX Active time (5.28.2) in the destination UEs that receive the SL-SCH data, if SL DRX is configured in them. -/
abbrev slSelectionTold : Rule (Answer "slSelectionTold") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (!x.m.has slLbtConfig || x.does (indicates lower rbSetInfo)) = true ∧ (!x.m.is (slDrxAtPeer x.act.about) || x.does (indicates lower slActiveTime x.act.about)) = true
  respected := { m := { facts := [slDrxAtPeer "SL 1"] }, act := triggersReselection "SL 1", cause := { verb := "begins" }, did := [indicates lower slActiveTime "SL 1"] }
  broken := { m := { facts := [slDrxAtPeer "SL 1", configured slLbtConfig []] }, act := triggersReselection "SL 1", cause := { verb := "begins" }, did := [indicates lower slActiveTime "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSelectionTold.watch : Watch slSelectionTold where read := look (answeringAll "slSelectionTold" (isReselection))

/-- The carriers chosen by the TX carrier (re-)selection are treated in this order: each number is the highest priority value among the logical channels allowed on the carrier. -/
def ordersCarriers (priorities : List Int) : Act := { verb := "performs the resource selection on the carriers in the order", numbers := priorities }
def rising : List Int → Bool
  | a :: b :: l => a ≤ b && rising (b :: l)
  | _ => true

/-- After a TX carrier (re-)selection that selected carriers, the resource selection is performed for each Sidelink process on each of them, in decreasing order of the highest priority of the logical channels allowed on the carrier: a lower value is a higher priority. -/
abbrev slCarriersInOrder : Rule (Answer "slCarriersInOrder") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := rising x.act.numbers = true
  respected := { m := {}, act := ordersCarriers [1, 3, 3], cause := { verb := "begins" } }
  broken := { m := {}, act := ordersCarriers [3, 1], cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCarriersInOrder.watch : Watch slCarriersInOrder where read := look (answeringAll "slCarriersInOrder" (fun s => s.isDeed "performs the resource selection on the carriers in the order"))

def reservePeriods := "sl-ResourceReservePeriodList"
def prsReservePeriods := "sl-PRS-ResourceReservePeriodList"
def listParam (m : Memory) (name about : String) : Option (List Int) := (m.get "is configured with" name about).map (·.numbers)
/-- The number of times that a MAC PDU or an SL-PRS is sent again, the number of sub-channels, and the MCS index, chosen for a process. -/
def slRetransmissions := "number of HARQ retransmissions"
def slPrsRetransmissions := "number of SL-PRS retransmissions"
def slSubchannels := "number of sub-channels"
def slMcs := "MCS of the sidelink transmission"

/-- The resource reservation interval of a grant for several transmissions is one of the values that RRC allows: in sl-PRS-ResourceReservePeriodList for a Dedicated SL-PRS resource pool, in sl-ResourceReservePeriodList for another pool. -/
abbrev slReservationAllowed : Rule (Answer "slReservationAllowed") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (slSeveral x.act.about) = true ∧ x.act.num ≠ some 0 ∧ (listParam x.m (if x.m.pool dedicatedPrs (poolOf x.m x.act.about) then prsReservePeriods else reservePeriods) (poolOf x.m x.act.about)).isSome = true
  demands x := ∀ l ∈ listParam x.m (if x.m.pool dedicatedPrs (poolOf x.m x.act.about) then prsReservePeriods else reservePeriods) (poolOf x.m x.act.about), x.act.numbers.all l.contains = true
  respected := { m := { facts := [slSeveral "SL 1", slPool "SL 1" "Pool 1", configured reservePeriods [0, 100, 200] "Pool 1"] }, act := sets reservationInterval 200 "SL 1", cause := { verb := "begins" } }
  broken := { m := { facts := [slSeveral "SL 1", slPool "SL 1" "Pool 1", configured reservePeriods [0, 100, 200] "Pool 1"] }, act := sets reservationInterval 300 "SL 1", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReservationAllowed.watch : Watch slReservationAllowed where read := look (answeringAll "slReservationAllowed" (fun s => s.isDeed "sets" reservationInterval))

/-- RRC gives this range for a quantity of the process, in a list: `fromTxConfig`, or the entry of sl-CBR-PriorityTxConfigList for the highest priority that waits and for the CBR. -/
def rangeIn (quantity list_ : String) (lo hi : Int) (p : String) : Act := configured (quantity ++ " in " ++ list_) [lo, hi] p
def fromTxConfig := "sl-PSSCH-TxConfigList"
def atMeasuredCbr := "sl-CBR-PriorityTxConfigList at the measured CBR"
def atDefaultIndex := "sl-CBR-PriorityTxConfigList at sl-DefaultTxConfigIndex"
def atPartialDefault := "sl-CBR-PriorityTxConfigList at sl-DefaultCBR-PartialSensing"
def atRandomDefault := "sl-CBR-PriorityTxConfigList at sl-DefaultCBR-RandomSelection"
def cbrMeasured := fact "in possession of CBR measurement results"
def slRandom (p : String) : Act := fact "configured for transmission based on random selection" "" p
def slPartial (p : String) : Act := fact "configured for transmission based on partial sensing" "" p
/-- The lists whose ranges bound the choice. -/
def rangeLists (m : Memory) (p : String) : List String :=
  [fromTxConfig] ++ (if m.is cbrMeasured then [atMeasuredCbr] else if m.pool exceptional (poolOf m p) then [] else [atDefaultIndex] ++ (if m.is (slPartial p) then [atPartialDefault] else []) ++ (if m.is (slRandom p) then [atRandomDefault] else []))
def inRanges (m : Memory) (quantity p : String) (n : Int) : Bool := (rangeLists m p).all fun l => (listParam m (quantity ++ " in " ++ l) p).all fun r => match r with | [lo, hi] => lo ≤ n && n ≤ hi | _ => true

/-- Outside a Dedicated SL-PRS resource pool, the number of HARQ retransmissions, the number of sub-channels, and in mode 2 or scheme 2 the MCS of each PSSCH duration, are within the range of sl-PSSCH-TxConfigList and, where they overlap, within that of sl-CBR-PriorityTxConfigList for the highest priority of the channels and pending SL-PRSs, if RRC configures them: at the measured CBR if there are results; if not, at sl-DefaultTxConfigIndex, at sl-DefaultCBR-PartialSensing for partial sensing, or at sl-DefaultCBR-RandomSelection for random selection, when configured and when sl-TxPoolExceptional is not used. -/
abbrev slQuantitiesInRange : Rule (Answer "slQuantitiesInRange") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name ∈ [slRetransmissions, slSubchannels, slMcs] ∧ x.m.pool dedicatedPrs (poolOf x.m x.act.about) = false ∧ x.m.is slModeOne = false
  demands x := x.act.numbers.all (inRanges x.m x.act.name x.act.about) = true
  respected := { m := { facts := [rangeIn slSubchannels fromTxConfig 1 10 "SL 1", rangeIn slSubchannels atMeasuredCbr 2 5 "SL 1", cbrMeasured] }, act := sets slSubchannels 4 "SL 1", cause := { verb := "begins" } }
  broken := { m := { facts := [rangeIn slSubchannels fromTxConfig 1 10 "SL 1", rangeIn slSubchannels atMeasuredCbr 2 5 "SL 1", cbrMeasured] }, act := sets slSubchannels 7 "SL 1", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slQuantitiesInRange.watch : Watch slQuantitiesInRange where read := look (answeringAll "slQuantitiesInRange" (fun s => s.isDeed "sets" slRetransmissions || s.isDeed "sets" slSubchannels || s.isDeed "sets" slMcs))

def prsMaxNum := "sl-PRS-MaxNum-Transmissions"

/-- On a Dedicated SL-PRS resource pool, the number of SL-PRS retransmissions is one of the numbers that sl-PRS-MaxNum-Transmissions of sl-CBR-SL-PRS-TxConfigList allows, if RRC configures it. -/
abbrev slPrsRetransmissionsAllowed : Rule (Answer "slPrsRetransmissionsAllowed") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.param prsMaxNum (poolOf x.m x.act.about)).isSome = true
  demands x := ∀ most ∈ x.m.param prsMaxNum (poolOf x.m x.act.about), x.act.num.any (fun n => 0 ≤ n && n ≤ most) = true
  respected := { m := { facts := [slPool "SL 1" "Pool 9", configured prsMaxNum [4] "Pool 9"] }, act := sets slPrsRetransmissions 3 "SL 1", cause := { verb := "begins" } }
  broken := { m := { facts := [slPool "SL 1" "Pool 9", configured prsMaxNum [4] "Pool 9"] }, act := sets slPrsRetransmissions 5 "SL 1", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPrsRetransmissionsAllowed.watch : Watch slPrsRetransmissionsAllowed where read := look (answeringAll "slPrsRetransmissionsAllowed" (fun s => s.isDeed "sets" slPrsRetransmissions))

/-! ## Which resources may be chosen -/

def slRes (n : Int) : String := "resource " ++ toString n
def resIs (property : String) (n : Int) : Act := fact ("a resource " ++ property) "" (slRes n)
def Memory.res (m : Memory) (property : String) (n : Int) : Bool := m.is (resIs property n)
/-- Properties of resources. -/
def inPool := "of the selected pool"
def fromPhysical := "indicated by the physical layer"
def preferred := "of the received preferred resource set"
def available := "still available"
def ofAmount := "with the selected amount of frequency resources"
def withinPdb := "within the remaining PDB of the data"
def withinPrsBudget := "within the remaining SL-PRS delay budget"
def withinCsiLatency := "within the latency requirement of the triggered SL-CSI reporting"
def withinIucLatency := "within the latency requirement of the Inter-UE Coordination Information"
def inActiveTime := "within the SL DRX Active time of the destination"
def inFailedPool := "of a pool whose RB sets all have a Sidelink consistent LBT failure"
def inFailedSets := "of an RB set with a Sidelink consistent LBT failure"
def guardBand := "whose lowest sub-channel includes intra-cell guard band PRBs"
def firstLteSlot := "in the first NR slot that overlaps an LTE sidelink subframe"
def secondLteSlot := "in the second NR slot that overlaps the LTE sidelink subframe of a chosen resource"
def apart := "at the minimum time gap from the other chosen resources"
def sciReaches := "that an SCI can indicate for a retransmission"
def signalled := "indicated by a prior SCI"
def laterThanLost := "later than the removed resource"
def conflicting := "indicated as a conflict by the physical layer"

def coexLte := "sl-NRPSSCH-EUTRA-ThresRSRP-List"
def slScs := "subcarrier spacing configuration of the NR sidelink"
def iucScheme1 := "sl-InterUE-CoordinationScheme1"
def iucScheme2 := "sl-InterUE-CoordinationScheme2"
def psschStructure := "sl-TransmissionStructureForPSCCHandPSSCH contiguousRB"
def preferredReceived (p : String) : Act := fact "past the reception of a preferred resource set from its destination" "" p
def ownSensing (p : String) : Act := fact "in possession of its own sensing result" "" p
/-- No resource that suits is left in the intersection of the preferred set and of what the physical layer indicates. -/
def intersectionEmpty (p : String) : Act := fact "without a suitable resource in the intersection of the preferred set and the sensing result" "" p
def forExplicitIuc (p : String) : Act := fact "choosing for an Inter-UE Coordination Information that a UE explicitly requested" "" p
def csiWaiting (p : String) : Act := fact "choosing while an SL-CSI reporting is triggered" "" p
/-- No resource can be found that an SCI can indicate: the choice is then left to the UE. -/
def sciCannotReach (p : String) : Act := fact "without a resource that an SCI can indicate for a retransmission" "" p
def initialRole := "initial transmission"

def when_ {α : Type} (c : Bool) (l : List α) : List α := if c then l else []
/-- What a choice follows of time: the PDB of the data, the delay budget of SL-PRS, the latency of a triggered CSI report (for a single transmission). -/
def timeNeeds (m : Memory) (p : String) : List (List String) :=
  when_ ([discoveryData, bridData, daaData, slData].any (m.waits p)) [[withinPdb]] ++ when_ (m.waits p slPrs) [[withinPrsBudget]] ++ when_ (!m.is (slSeveral p) && m.is (csiWaiting p)) [[withinCsiLatency]]
/-- `none`: the text says nothing of the case. -/
def choiceNeeds (m : Memory) (p role : String) : Option (List (List String) × List String) :=
  let pool := poolOf m p; let dedicated := m.pool dedicatedPrs pool; let random := m.is (slRandom p); let first := role == initialRole
  let coex := m.has coexLte; let fine := m.param slScs == some 1; let iuc := m.has iucScheme1; let got := m.is (preferredReceived p); let own := m.is (ownSensing p)
  let retx := when_ (!first) ((when_ (m.pool withPsfch pool) [[apart]]) ++ when_ (!m.is (sciCannotReach p)) [[sciReaches]])
  if dedicated then
    if iuc && (got || !m.is (slSeveral p)) && first then none
    else some ([[if first then (if random then inPool else fromPhysical) else available], [withinPrsBudget]] ++ retx.drop (if m.pool withPsfch pool && !first then 1 else 0), [])
  else
    let source := if m.is (forExplicitIuc p) then [[fromPhysical], [withinIucLatency]] else if iuc && got then (if own then [[fromPhysical]] ++ when_ (!m.is (intersectionEmpty p)) [[preferred]] else [[preferred]]) else [[if random then inPool else fromPhysical]]
    let slots := when_ (coex && fine) [if first then [firstLteSlot] else [secondLteSlot, firstLteSlot]]
    let drx := when_ (!iuc && m.is (slDrxAtPeer p)) [[inActiveTime]]
    let time := (timeNeeds m p).filter fun l => !(coex && !iuc && (l == [withinPrsBudget] || (first && random && l == [withinCsiLatency])))
    let barred := if coex && !iuc then [] else if iuc && !got && (random || !first) then [inFailedSets] ++ when_ (m.has psschStructure) [guardBand]
      else if !iuc && (random || !first) then [inFailedPool] ++ when_ (m.has psschStructure) [guardBand] else []
    some ([[ofAmount]] ++ source ++ slots ++ drx ++ time ++ retx, barred)
def suits (m : Memory) (n : List (List String) × List String) (r : Int) : Bool := (n.1.all fun alt => alt.any (m.res · r)) && n.2.all fun b => !m.res b r
def picks (role p : String) (resources : List Int) : Act := { verb := "randomly selects the time and frequency resources", name := role, about := p, numbers := resources }
def isPick (roles : List String) (s : Step) : Bool := s.saying == .deed && s.act.verb == (picks "" "" []).verb && roles.contains s.act.name
def goodRes (n : Int) : List Act := [inPool, fromPhysical, ofAmount, withinPdb].map (resIs · n)
def waitingData : List Act := [slWaiting "SL 1" slData, slPool "SL 1" "Pool 1"]

/-- The resources chosen at random for the first transmission opportunity are of the selected amount of frequency, in time for the remaining PDB of the data, the remaining SL-PRS delay budget of a pending SL-PRS and, for a single transmission, a triggered SL-CSI reporting; and they come:
without sl-InterUE-CoordinationScheme1, or without a preferred resource set received, from the pool for random selection, or else from those that the physical layer indicates; with such a set, from it if the UE has no sensing result of its own, or else from what is both in it and indicated by the physical layer, or, when nothing suits there, indicated by the physical layer; for an Inter-UE Coordination Information explicitly requested, from those indicated, in time for it.
Without that scheme, they lie in the SL DRX Active time of the destination, if configured. Random selection leaves out the pools, or with the scheme the RB sets, with Sidelink consistent LBT failure, and with contiguousRB the resources whose lowest sub-channel has guard band PRBs.
With sl-NRPSSCH-EUTRA-ThresRSRP-List and μ = 1, they are in the first NR slot that overlaps an LTE subframe. On a Dedicated SL-PRS pool, only the source and the SL-PRS delay budget count. -/
abbrev slInitialResources : Rule (Answer "slInitialResources") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (choiceNeeds x.m x.act.about initialRole).isSome = true
  demands x := ∀ n ∈ choiceNeeds x.m x.act.about initialRole, x.act.numbers.all (suits x.m n) = true
  respected := { m := { facts := waitingData ++ goodRes 4 }, act := picks initialRole "SL 1" [4], cause := { verb := "begins" } }
  broken := { m := { facts := waitingData ++ [slDrxAtPeer "SL 1"] ++ goodRes 4 }, act := picks initialRole "SL 1" [4], cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slInitialResources.watch : Watch slInitialResources where read := look (answeringAll "slInitialResources" (isPick [initialRole]))

/-- The resources chosen at random for the other transmission opportunities come from the available ones of the same sources under the same conditions of amount, time, SL DRX Active time and LBT failures (which count here for sensing too); each can be indicated by the time resource assignment of a prior SCI, unless none can, and when the pool has PSFCH any two chosen resources are separated by the minimum time gap.
With a preferred set and the UE's own sensing, they are in the intersection first, and outside it among those indicated by the physical layer once it has no more. With sl-NRPSSCH-EUTRA-ThresRSRP-List and μ = 1, they are in the second NR slot overlapping the LTE subframe of a chosen resource, or in the first slot of an LTE subframe. On a Dedicated SL-PRS pool, they are available, within the SL-PRS delay budget, and can be indicated by a prior SCI. There are no more of them than the selected number of retransmissions. -/
abbrev slRetxResources : Rule (Answer "slRetxResources") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (choiceNeeds x.m x.act.about retx).isSome = true
  demands x := (∀ n ∈ choiceNeeds x.m x.act.about retx, x.act.numbers.all (suits x.m n) = true) ∧ ((x.m.number (if x.m.pool dedicatedPrs (poolOf x.m x.act.about) then slPrsRetransmissions else slRetransmissions) x.act.about).all fun most => x.act.numbers.length ≤ most.toNat) = true
  respected := { m := { facts := waitingData ++ goodRes 9 ++ [resIs sciReaches 9] }, act := picks retx "SL 1" [9], cause := { verb := "begins" } }
  broken := { m := { facts := waitingData ++ goodRes 9 ++ [resIs sciReaches 9, poolIs withPsfch "Pool 1"] }, act := picks retx "SL 1" [9], cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slRetxResources.watch : Watch slRetxResources where read := look (answeringAll "slRetxResources" (isPick [retx]))

def pickedBy {k : String} (x : Answer k) (p : String) : List Int := x.did.flatMap fun a => if a.verb == (picks "" "" []).verb && a.about == p && (a.name == initialRole || a.name == retx) then a.numbers else []
def initialOpportunity := "initial transmission opportunity"
def considersGrant (p : String) (resources : List Int) : Act := considers slSelectedGrant "set of transmission opportunities" p resources
def spacesResources (p : String) (interval : Int) : Act := { verb := "selects periodic resources spaced by the resource reservation interval", about := p, numbers := [interval] }
def usesSlGrant (p : String) : Act := { verb := "determines the PSCCH durations, PSSCH durations and SL-PRS occasions of the sidelink grant", about := p }

/-- Once the TX resource (re-)selection is triggered, resources are chosen for a first transmission opportunity; for a grant of several transmissions, they are repeated at the resource reservation interval. The opportunity that comes first in time is considered as the initial transmission and the others as retransmissions, all the opportunities chosen are considered as the selected sidelink grant, and this grant determines the PSCCH durations, the PSSCH durations (outside a Dedicated SL-PRS pool) and the SL-PRS occasions. -/
abbrev slGrantFormed : Rule (Answer "slGrantFormed") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; let l := pickedBy x p
    (!x.omitted.any fun a => a.verb == (picks "" "" []).verb && a.about == p && a.name == initialRole)
    && (l.isEmpty || ((!x.m.is (slSeveral p) || (reservationOf x.m p).all fun i => !x.skips (spacesResources p i)) && (leastOf l).all fun n => !x.skips (considers initialOpportunity "first in time" p [n])
    && (x.did.all fun a => !(a.verb == "considers" && a.name == initialOpportunity && a.about == p) || a.num == leastOf l) && (x.did.all fun a => !(a.verb == "considers" && a.name == slSelectedGrant && a.about == p) || (l.all a.numbers.contains && a.numbers.all l.contains))
    && !x.skips (usesSlGrant p) && !x.skips { considersGrant p [] with numbers := [] }))) = true
  respected := { m := { facts := waitingData ++ goodRes 4 ++ goodRes 9 ++ [resIs sciReaches 9] }, act := triggersReselection "SL 1", cause := { verb := "begins" }, did := [picks initialRole "SL 1" [4], picks retx "SL 1" [9], considers initialOpportunity "first in time" "SL 1" [4], considersGrant "SL 1" [4, 9], usesSlGrant "SL 1"] }
  broken := { m := { facts := waitingData }, act := triggersReselection "SL 1", cause := { verb := "begins" }, did := [picks initialRole "SL 1" [9], picks retx "SL 1" [4], considers initialOpportunity "first in time" "SL 1" [9], considersGrant "SL 1" [4, 9]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slGrantFormed.watch : Watch slGrantFormed where read := look (answeringAll "slGrantFormed" (isReselection))

/-- The two resources are chosen for the same grant: the end of the PSSCH of the first, the start of its PSFCH (the last occasion with shared spectrum), the time that the UE needs to process it and prepare the retransmission, and the start of the second. -/
def spacesPair (p : String) (endOfFirst psfch processing second : Int) : Act := { verb := "places two resources of the selected sidelink grant", about := p, numbers := [endOfFirst, psfch, processing, second] }

/-- In a pool with PSFCH, two resources of a selected sidelink grant leave between them at least: the time from the end of the last PSSCH symbol of the first to the first symbol of its PSFCH reception (with shared spectrum channel access, of the last corresponding PSFCH occasion), which sl-MinTimeGapPSFCH, sl-PSFCH-Period and, with shared spectrum, sl-NumPSFCH-Occasions determine; and the time for the PSFCH reception and processing and the preparation of the retransmission. -/
abbrev slMinimumGap : Rule (Answer "slMinimumGap") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.pool withPsfch (poolOf x.m x.act.about) = true ∧ x.act.numbers.length = 4
  demands x := (match x.act.numbers with | [e, f, t, s] => (f - e) + t ≤ s - e | _ => true) = true
  respected := { m := { facts := [slPool "SL 1" "Pool 1", poolIs withPsfch "Pool 1"] }, act := spacesPair "SL 1" 100 150 30 180, cause := { verb := "begins" } }
  broken := { m := { facts := [slPool "SL 1" "Pool 1", poolIs withPsfch "Pool 1"] }, act := spacesPair "SL 1" 100 150 30 170, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slMinimumGap.watch : Watch slMinimumGap where read := look (answeringAll "slMinimumGap" (fun s => s.isDeed "places two resources of the selected sidelink grant"))

/-! ## Resources replaced (5.22.1.2a, 5.22.1.2b, 5.22.1.2c) -/

def reEvaluation := "re-evaluation"
def preEmption := "pre-emption"
def resourceConflict := "resource conflict"
def slLbtFailed := "SL LBT failure"
/-- Lower layers say that this resource of the grant of the process is concerned: for re-evaluation, for pre-emption, by a conflict, by an SL LBT failure. -/
def resourceLost (why p : String) (r : Int) : Act := { fromLower why p with numbers := [r] }
def isResourceLost (s : Step) : Bool := causeIs "is told by lower layers" s && [reEvaluation, preEmption, resourceConflict, slLbtFailed].contains s.act.name
def removesResource (p : String) (r : Int) : Act := { verb := "removes the resource from the selected sidelink grant", about := p, numbers := [r] }
def replacesResource (p : String) (old new : Int) : Act := { verb := "replaces the resource in the selected sidelink grant", about := p, numbers := [old, new] }
/-- Transmission in several consecutive slots with candidate resources of more than one slot. -/
def multiSlotCandidates (p : String) : Act := fact "choosing candidate resources of several consecutive slots" "" p
/-- The indication calls for another resource: for re-evaluation, one not yet signalled by an SCI; for pre-emption, one already signalled; for a conflict, the next one already signalled, with sl-InterUE-CoordinationScheme2 and no mere random selection; for an LBT failure, except with candidates of several slots. -/
def replaces (m : Memory) (a : Act) : Bool := a.num.any fun r =>
  if a.name == reEvaluation then !m.res signalled r else if a.name == preEmption then m.res signalled r
  else if a.name == resourceConflict then m.has iucScheme2 && !m.is (slRandom a.about) && m.res signalled r else !m.is (multiSlotCandidates a.about)
def replacementNeeds (m : Memory) (p why : String) : Option (List (List String) × List String) :=
  let pool := poolOf m p; let gap := when_ (m.pool withPsfch pool) [[apart]]; let sci := when_ (!m.is (sciCannotReach p)) [[sciReaches]]; let time := timeNeeds m p |>.filter (· != [withinCsiLatency]); let drx := m.is (slDrxAtPeer p)
  if why == slLbtFailed then some ([[if m.is (slRandom p) then inPool else fromPhysical], [ofAmount]] ++ time.filter (· != [withinPrsBudget]) ++ gap, when_ (m.is (slRandom p)) [inFailedSets])
  else if why == resourceConflict then some ([[fromPhysical], [ofAmount]] ++ time ++ gap ++ sci ++ when_ (m.has coexLte && m.param slScs == some 1) [[secondLteSlot, firstLteSlot]], [conflicting])
  else if m.pool dedicatedPrs pool then (if why == preEmption && drx then none else some ([[fromPhysical], [withinPrsBudget]] ++ sci, []))
  else some ([[fromPhysical], [ofAmount]] ++ time ++ gap ++ sci ++ when_ (why == preEmption && drx) [[laterThanLost], [inActiveTime]], [])

/-- In mode 2 or scheme 2, a resource of the selected sidelink grant is removed from it, another is chosen at random and takes its place, when the physical layer indicates it: for re-evaluation, if no prior SCI has identified it; for pre-emption, if a prior SCI has indicated it; as overlapped with a conflict resource, if it is the next one, indicated by a prior SCI, sl-InterUE-CoordinationScheme2 is configured and the transmission is based on sensing. For the resource of an SL LBT failure, another one is chosen, unless candidates of several consecutive slots are used, for which that procedure is not applied. -/
abbrev slResourceReplaced : Rule (Answer "slResourceReplaced") where
  sources := [⟨"38.321", "5.22.1.2a"⟩, ⟨"38.321", "5.22.1.2b"⟩, ⟨"38.321", "5.22.1.2c"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeOne = false
  demands x := (let p := x.act.about; let go := replaces x.m x.act
    (!go || ((x.act.name == slLbtFailed || x.act.num.all fun r => !x.skips (removesResource p r) && !x.omitted.any fun a => a.verb == (replacesResource p 0 0).verb && a.about == p) && !x.omitted.any fun a => a.verb == (picks "" "" []).verb && a.about == p && a.name == x.act.name))
    && (go || !x.did.any fun a => a.verb == (picks "" "" []).verb && a.about == p && a.name == x.act.name)) = true
  respected := answer _ (resourceLost reEvaluation "SL 1" 9) [removesResource "SL 1" 9, picks reEvaluation "SL 1" [12], replacesResource "SL 1" 9 12] { facts := waitingData ++ goodRes 12 ++ [resIs sciReaches 12] }
  broken := answer _ (resourceLost reEvaluation "SL 1" 9) [removesResource "SL 1" 9, picks reEvaluation "SL 1" [12]] { facts := waitingData ++ [resIs signalled 9] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slResourceReplaced.watch : Watch slResourceReplaced where read := look (answeringAll "slResourceReplaced" (isResourceLost))

/-- The resource chosen at random in place of another comes from those that the physical layer indicates, with the selected amount of frequency, within the remaining PDB of the data and the remaining SL-PRS delay budget, at the minimum time gap from the others when the pool has PSFCH, and such that an SCI can indicate it for a retransmission, unless none can. Moreover: for a pre-emption with SL DRX configured, it comes later than the removed one and in the SL DRX Active time of the destination;
for a conflict, it is not a conflict resource and, with sl-NRPSSCH-EUTRA-ThresRSRP-List and μ = 1, it is in the second NR slot overlapping the LTE subframe of the chosen resources or in the first slot of an LTE subframe. On a Dedicated SL-PRS pool, only the indication, the SL-PRS delay budget and the SCI count. After an SL LBT failure, with random selection, it comes from the pool, outside the RB sets with Sidelink consistent LBT failure, and neither the SCI nor the SL-PRS delay budget is asked for. -/
abbrev slReplacementFits : Rule (Answer "slReplacementFits") where
  sources := [⟨"38.321", "5.22.1.2a"⟩, ⟨"38.321", "5.22.1.2b"⟩, ⟨"38.321", "5.22.1.2c"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (replacementNeeds x.m x.act.about x.act.name).isSome = true
  demands x := ∀ n ∈ replacementNeeds x.m x.act.about x.act.name, x.act.numbers.all (suits x.m n) = true
  respected := { m := { facts := waitingData ++ goodRes 12 ++ [resIs sciReaches 12, resIs signalled 9, configured iucScheme2 []] }, act := picks resourceConflict "SL 1" [12], cause := resourceLost resourceConflict "SL 1" 9 }
  broken := { m := { facts := waitingData ++ goodRes 12 ++ [resIs sciReaches 12, resIs conflicting 12] }, act := picks resourceConflict "SL 1" [12], cause := resourceLost resourceConflict "SL 1" 9 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReplacementFits.watch : Watch slReplacementFits where read := look (answeringAll "slReplacementFits" (isPick [reEvaluation, preEmption, resourceConflict, slLbtFailed]))

/-! ## TX carrier (re-)selection (5.22.1.11)

A logical channel has the fact `carrierAllowed lc carrier`. The CBR of a carrier, measured by lower layers, is `carrierCbr carrier v`; without results, the value of sl-DefaultTxConfigIndex is `configured defaultCbr [v] carrier`. The thresholds are configured about the logical channel, for its priority. -/

def carrierAllowed (lc carrier : String) : Act := fact "the carrier and logical channel allowed together" carrier (lc ++ " on " ++ carrier)
def allowedCarriers (m : Memory) (lc : String) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == "the carrier and logical channel allowed together" && f.about == lc ++ " on " ++ f.value).map (·.value)
def carrierCbr (carrier : String) (v : Int) : Act := known "CBR of the carrier measured by lower layers" v carrier
def defaultCbr := "CBR of sl-DefaultTxConfigIndex"
def cbrOf (m : Memory) (carrier : String) : Option Int := (m.knows "CBR of the carrier measured by lower layers" carrier) <|> m.param defaultCbr carrier
def reselectionThreshold := "sl-threshCBR-FreqReselection"
def keepingThreshold := "sl-threshCBR-FreqKeeping"
def below (v t : Option Int) : Bool := match v, t with | some v, some t => v < t | _, _ => false
/-- The TX carrier (re-)selection of the process is performed for this logical channel, where data is available. -/
def reselectsFor (p lc : String) : Act := { verb := "performs the TX carrier (re-)selection for the logical channel", name := lc, about := p }
/-- The carrier for which the (re-)selection was triggered. -/
def triggeredOn (p carrier : String) : Act := fact "the process that triggered the TX carrier (re-)selection on the carrier" carrier (p ++ " on " ++ carrier)
def onSlCarrier (p carrier : String) : Act := fact "the process with a selected sidelink grant on the carrier" carrier (p ++ " on " ++ carrier)
def grantOnAllowed (m : Memory) (lc : String) : Bool := m.facts.any fun f => f.verb == "is" && f.name == "the process with a selected sidelink grant on the carrier" && (allowedCarriers m lc).contains f.value
def keptCarriers (m : Memory) (p lc : String) : List String := if !grantOnAllowed m lc then [] else
  (allowedCarriers m lc).filter fun c => m.is (triggeredOn p c) && below (cbrOf m c) (m.param keepingThreshold lc)
def candidateCarriers (m : Memory) (p lc : String) : List String := if (keptCarriers m p lc) != [] then [] else
  (allowedCarriers m lc).filter fun c => below (cbrOf m c) (m.param reselectionThreshold lc)
def considersCarrier (lc carrier : String) : Act := considers carrier "candidate carrier" lc
def choosesCarrier (lc carrier : String) : Act := { verb := "selects the carrier", name := carrier, about := lc }
def carriersChosen {k : String} (x : Answer k) (lc : String) : List String := (x.did.filter fun a => a.verb == "selects the carrier" && a.about == lc).map (·.name)

/-- In a TX carrier (re-)selection, for a logical channel with data: without any selected sidelink grant on a carrier allowed for it, each allowed carrier whose CBR is below sl-threshCBR-FreqReselection for its priority is a candidate carrier; with one, a carrier for which the (re-)selection was triggered is selected again, with its pool, if its CBR is below sl-threshCBR-FreqKeeping, and if none is, the allowed carriers below sl-threshCBR-FreqReselection are candidates. No other carrier is a candidate. The CBR is the one measured by lower layers or, without results, the one of sl-DefaultTxConfigIndex. -/
abbrev slCandidateCarriers : Rule (Answer "slCandidateCarriers") where
  sources := [⟨"38.321", "5.22.1.11"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let lc := x.act.name; let kept := keptCarriers x.m x.act.about lc; let l := candidateCarriers x.m x.act.about lc
    (kept.all fun c => !x.skips (choosesCarrier lc c)) && (l.all fun c => !x.skips (considersCarrier lc c)) && x.did.all fun a => !(a.verb == "considers" && a.value == "candidate carrier" && a.about == lc) || l.contains a.name) = true
  respected := answer _ (reselectsFor "SL 1" "SLCH 4") [considersCarrier "SLCH 4" "SL carrier 1", choosesCarrier "SLCH 4" "SL carrier 1"] { facts := [carrierAllowed "SLCH 4" "SL carrier 1", carrierAllowed "SLCH 4" "SL carrier 2", carrierCbr "SL carrier 1" 20, carrierCbr "SL carrier 2" 70, configured reselectionThreshold [50] "SLCH 4"] }
  broken := answer _ (reselectsFor "SL 1" "SLCH 4") [considersCarrier "SLCH 4" "SL carrier 2"] { facts := [carrierAllowed "SLCH 4" "SL carrier 2", carrierCbr "SL carrier 2" 70, configured reselectionThreshold [50] "SLCH 4"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCandidateCarriers.watch : Watch slCandidateCarriers where read := look (answeringAll "slCandidateCarriers" (causeIs "performs the TX carrier (re-)selection for the logical channel"))

/-- When there are candidate carriers for a logical channel with data, one or more of them are selected, in increasing order of CBR from the lowest: none is selected while a candidate with a lower CBR is not, and no carrier that is neither a candidate nor kept is selected. -/
abbrev slCarriersByCbr : Rule (Answer "slCarriersByCbr") where
  sources := [⟨"38.321", "5.22.1.11"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let lc := x.act.name; let l := candidateCarriers x.m x.act.about lc; let got := carriersChosen x lc
    (l.isEmpty || !(got.isEmpty && x.omitted.any fun a => a.verb == "selects the carrier" && a.about == lc)) && got.all fun c => (keptCarriers x.m x.act.about lc).contains c || (l.contains c && l.all fun d => got.contains d || !below (cbrOf x.m d) (cbrOf x.m c))) = true
  respected := answer _ (reselectsFor "SL 1" "SLCH 4") [considersCarrier "SLCH 4" "SL carrier 1", considersCarrier "SLCH 4" "SL carrier 2", choosesCarrier "SLCH 4" "SL carrier 1"] { facts := [carrierAllowed "SLCH 4" "SL carrier 1", carrierAllowed "SLCH 4" "SL carrier 2", carrierCbr "SL carrier 1" 20, carrierCbr "SL carrier 2" 40, configured reselectionThreshold [50] "SLCH 4"] }
  broken := answer _ (reselectsFor "SL 1" "SLCH 4") [considersCarrier "SLCH 4" "SL carrier 1", considersCarrier "SLCH 4" "SL carrier 2", choosesCarrier "SLCH 4" "SL carrier 2"] { facts := [carrierAllowed "SLCH 4" "SL carrier 1", carrierAllowed "SLCH 4" "SL carrier 2", carrierCbr "SL carrier 1" 20, carrierCbr "SL carrier 2" 40, configured reselectionThreshold [50] "SLCH 4"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCarriersByCbr.watch : Watch slCarriersByCbr where read := look (answeringAll "slCarriersByCbr" (causeIs "performs the TX carrier (re-)selection for the logical channel"))

/-- The carrier bound to a MAC CE: where the SL-CSI request or the coordination request was received, where the resource set of a coordination information triggered by a condition lies, where the set of a request is required. `ce` and its cause name the case. -/
def boundCarrier (ce carrier : String) : Act := fact "bound to the carrier" carrier ce
def sendsSlCeOn (ce carrier : String) : Act := { verb := "selects the carrier for the Sidelink MAC CE", name := ce, value := carrier }
def slCsiCe := "Sidelink CSI Reporting MAC CE"
def iucInfoAsked := "Sidelink Inter-UE Coordination Information MAC CE, requested"
def iucInfoByCondition := "Sidelink Inter-UE Coordination Information MAC CE, triggered by a condition"
def iucRequestCe := "Sidelink Inter-UE Coordination Request MAC CE"

/-- The carrier on which a Sidelink MAC CE goes is: for a Sidelink CSI Reporting, the one where the SL-CSI request was received, and no other; for an Inter-UE Coordination Information, the one where the request was received or, triggered by a condition, the one where its resource sets are located; for an Inter-UE Coordination Request, the one where the resource sets are required. -/
abbrev slCeCarrier : Rule (Answer "slCeCarrier") where
  sources := [⟨"38.321", "5.22.1.11"⟩, ⟨"38.321", "5.22.1.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name ∈ [slCsiCe, iucInfoAsked, iucInfoByCondition, iucRequestCe] ∧ (x.m.get "is" "bound to the carrier" x.act.name).isSome = true
  demands x := x.m.is (boundCarrier x.act.name x.act.value) = true
  respected := { m := { facts := [boundCarrier slCsiCe "SL carrier 1"] }, act := sendsSlCeOn slCsiCe "SL carrier 1", cause := { verb := "begins" } }
  broken := { m := { facts := [boundCarrier slCsiCe "SL carrier 1"] }, act := sendsSlCeOn slCsiCe "SL carrier 2", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCeCarrier.watch : Watch slCeCarrier where read := look (answeringAll "slCeCarrier" (fun s => s.isDeed "selects the carrier for the Sidelink MAC CE"))

def slPoolSubject : Subject where
  title := "Pool of resources and creation of a selected sidelink grant"
  members := [⟨slPoolFits.watch⟩, ⟨slPoolAfterLbt.watch⟩, ⟨slGrantCreation.watch⟩]
  scenario := exhibit 1 slPoolFits.respected .deed ++ exhibit 2 slPoolAfterLbt.respected .deed ++ exhibit 3 slGrantCreation.respected
  together := Or.inr (by decide +kernel)

def slCheckSubject : Subject where
  title := "The TX resource (re-)selection check and its quantities"
  members := [⟨slReselectionCheck.watch⟩, ⟨slCounterDrawn.watch⟩, ⟨slGrantKept.watch⟩, ⟨slCarriersInOrder.watch⟩, ⟨slReservationAllowed.watch⟩, ⟨slQuantitiesInRange.watch⟩, ⟨slPrsRetransmissionsAllowed.watch⟩]
  scenario := exhibit 1 slReselectionCheck.respected .deed ++ exhibit 2 slCounterDrawn.respected .deed ++ exhibit 3 slGrantKept.respected .deed ++ exhibit 4 slCarriersInOrder.respected .deed ++ exhibit 5 slReservationAllowed.respected .deed ++ exhibit 6 slQuantitiesInRange.respected .deed ++ exhibit 7 slPrsRetransmissionsAllowed.respected .deed
  together := Or.inr (by decide +kernel)

def slResourceSubject : Subject where
  title := "Resources of a selected sidelink grant"
  members := [⟨slSelectionTold.watch⟩, ⟨slInitialResources.watch⟩, ⟨slRetxResources.watch⟩, ⟨slGrantFormed.watch⟩, ⟨slMinimumGap.watch⟩, ⟨slResourceReplaced.watch⟩, ⟨slReplacementFits.watch⟩]
  scenario := exhibit 1 slSelectionTold.respected .deed ++ exhibit 2 slInitialResources.respected .deed ++ exhibit 3 slRetxResources.respected .deed ++ exhibit 4 slGrantFormed.respected .deed ++ exhibit 5 slMinimumGap.respected .deed ++ exhibit 6 slResourceReplaced.respected ++ exhibit 7 slReplacementFits.respected .deed
  together := Or.inr (by decide +kernel)

def slCarrierSubject : Subject where
  title := "TX carrier (re-)selection"
  members := [⟨slCandidateCarriers.watch⟩, ⟨slCarriersByCbr.watch⟩, ⟨slCeCarrier.watch⟩]
  scenario := exhibit 1 slCandidateCarriers.respected ++ exhibit 2 slCarriersByCbr.respected ++ exhibit 3 slCeCarrier.respected .deed
  together := Or.inr (by decide +kernel)

end FiveG.Mac
