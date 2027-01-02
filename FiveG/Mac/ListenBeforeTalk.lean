import FiveG.Mac.Exhibit

/-! LBT failures on the uplink (38.321 5.21) and on the sidelink (5.31), and the BWP of the sidelink (5.15.2).

## How a course says it

* Lower layers handle a transmission: the cause `handlesTx link lbt sent`, `link` one of `uplinkLbt` and `sidelinkLbt`; what they tell the MAC entity is the deed `indicates toMac link`.
* An LBT failure indication reaches the entity: the cause `lbtOn link key`. The key is the Serving Cell for the uplink, the RB set for the sidelink. An RB set of the configured pools of an SL BWP is the fact `rbSetOf set bwp`, the activated SL BWP is the fact `slBwpOn bwp`.
* A consistent LBT failure triggered and not cancelled is the fact `lbtPendingOn cell bwp` for an UL BWP, with `pendingFact consistentLbt cell`, and `pendingFact slLbtFailure set` for an RB set. The deed that triggers it on the uplink names the UL BWP as its `value`.
* A UL BWP with PRACH occasions on the carrier of the active UL BWP is the fact `prachOnCarrier cell bwp`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## What lower layers do -/

def uplinkLbt := "LBT failure indication"
def sidelinkLbt := "SL LBT failure indication"
def toMac := "the MAC entity"
def handlesTx (link : String) (lbt sent : Bool) : Act := { verb := "has lower layers handle a transmission", name := link, numbers := [if lbt then 1 else 0, if sent then 1 else 0] }
/-- What the clauses ask the entity to do for a transmission. -/
def actionsOfTx := "the actions specified for the transmission"
/-- A clause says something else for the actions of this transmission when LBT fails. -/
def otherwiseSpecified := fact "told otherwise by a clause for the actions of this transmission upon LBT failure"
def isTxHandled (s : Step) : Bool := causeIs "has lower layers handle a transmission" s

/-- Before an uplink or a sidelink transmission, lower layers may perform an LBT procedure. -/
abbrev lowerLayersMayLbt : Rule (Answer "lowerLayersMayLbt") where
  sources := [⟨"38.321", "5.21.1"⟩, ⟨"38.321", "5.31.1"⟩]
  strength := .may
  actors := ["lower layer", "lower layers"]
  applies x := True
  demands x := x.act.at 0 = some 1
  respected := answer _ (handlesTx uplinkLbt true true) []
  broken := answer _ (handlesTx uplinkLbt false true) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLayersMayLbt.watch : Watch lowerLayersMayLbt where read := look (answeringAll "lowerLayersMayLbt" (isTxHandled))

/-- When lower layers perform LBT before a transmission and the transmission is not performed, they send the MAC entity an LBT failure indication (an SL LBT failure indication on the sidelink). When they do not perform LBT, they send none; nor when the transmission is performed. -/
abbrev lbtFailureToldToMac : Rule (Answer "lbtFailureToldToMac") where
  sources := [⟨"38.321", "5.21.1"⟩, ⟨"38.321", "5.31.1"⟩]
  strength := .must
  actors := ["lower layer", "lower layers"]
  applies x := True
  demands x := x.exactly (indicates toMac x.act.name) (x.act.numbers == [1, 0]) = true
  respected := answer _ (handlesTx sidelinkLbt true false) [indicates toMac sidelinkLbt]
  broken := answer _ (handlesTx uplinkLbt false false) [indicates toMac uplinkLbt]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtFailureToldToMac.watch : Watch lbtFailureToldToMac where read := look (answeringAll "lbtFailureToldToMac" (isTxHandled))

/-- When LBT is performed for a transmission, the entity performs the actions that the specification gives for this transmission whether or not an LBT failure indication comes, unless a clause says otherwise. -/
abbrev actionsDespiteLbt : Rule (Answer "actionsDespiteLbt") where
  sources := [⟨"38.321", "5.21.1"⟩, ⟨"38.321", "5.31.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.at 0 = some 1 ∧ x.m.is otherwiseSpecified = false
  demands x := x.fulfils (performs actionsOfTx) = true
  respected := answer _ (handlesTx uplinkLbt true false) [indicates toMac uplinkLbt, performs actionsOfTx]
  broken := answer _ (handlesTx uplinkLbt true false) [indicates toMac uplinkLbt] {} [performs actionsOfTx]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actionsDespiteLbt.watch : Watch actionsDespiteLbt where read := look (answeringAll "actionsDespiteLbt" (isTxHandled))

/-! ## Counting the failures -/

def lbtOn (link key : String) : Act := fromLower link key
def slLbtConfig := "sl-LBT-FailureRecoveryConfig"
def slLbtDetectionTimer := "sl-LBT-FailureDetectionTimer"
def slLbtRecoveryTimer := "sl-LBT-RecoveryTimer"
def slLbtCounter := "SL_LBT_COUNTER"
def lbtMax := "lbt-FailureInstanceMaxCount"
def slLbtMax := "sl-LBT-FailureInstanceMaxCount"
def slBwpOn (bwp : String) : Act := fact "the activated SL BWP" "" bwp
def rbSetOf (set bwp : String) : Act := fact "an RB set of the configured pools of resources of the SL BWP" bwp set
def lbtPendingOn (c bwp : String) : Act := fact "consistent LBT failure triggered on the UL BWP" c (bwpOf c bwp)
def prachOnCarrier (c bwp : String) : Act := fact "a UL BWP with PRACH occasions on the carrier of the active UL BWP" c (bwpOf c bwp)
/-- The SL BWP of an RB set. -/
def bwpOfSet (m : Memory) (set : String) : String := ((m.get "is" (rbSetOf "" "").name set).map (·.value)).getD ""
/-- Where the recovery configuration of the key is found, when detection runs for it: an activated Serving Cell configured with lbt-FailureRecoveryConfig, or an RB set of the activated SL BWP configured with sl-LBT-FailureRecoveryConfig. -/
def lbtPlace (m : Memory) (link key : String) : Option String :=
  if link == uplinkLbt then (if inService m key && !psCellOff m key && m.has lbtFailureRecoveryConfig key then some key else none)
  else if link == sidelinkLbt then (let b := bwpOfSet m key; if m.is (slBwpOn b) && m.has slLbtConfig b then some b else none) else none
def lbtTimerOf (link : String) : String := if link == sidelinkLbt then slLbtDetectionTimer else lbtDetectionTimer
def lbtCounterOf (link : String) : String := if link == sidelinkLbt then slLbtCounter else lbtCounterVar
def lbtMaxOf (link : String) : String := if link == sidelinkLbt then slLbtMax else lbtMax
def lbtWordOf (link : String) : String := if link == sidelinkLbt then slLbtFailure else consistentLbt
def isLbtIndication (s : Step) : Bool := s.saying == .cause && (s.act == lbtOn uplinkLbt s.act.about || s.act == lbtOn sidelinkLbt s.act.about)
/-- The counter after the indication that the memory does not count yet, and whether it reaches the maximum. -/
def lbtCountAfter (m : Memory) (link key : String) : Int := (m.number (lbtCounterOf link) key).getD 0 + 1
def lbtReached (m : Memory) (link key : String) : Bool := (lbtPlace m link key).any fun p => (m.param (lbtMaxOf link) p).any (· ≤ lbtCountAfter m link key)
/-- It triggers a consistent LBT failure: for the active UL BWP of a cell, or for an RB set. -/
def triggersLbt (m : Memory) (link key : String) : Act :=
  { triggersReport (lbtWordOf link) key with value := if link == sidelinkLbt then "" else (m.active key uplinkDir).getD "" }

/-- At each LBT failure indication for an activated Serving Cell configured with lbt-FailureRecoveryConfig, lbt-FailureDetectionTimer is started or restarted, LBT_COUNTER (0 at first) grows by 1, and when it reaches lbt-FailureInstanceMaxCount, and only then, a consistent LBT failure is triggered for the active UL BWP of the cell.
At each SL LBT failure indication for an RB set of the configured pools of the activated SL BWP configured with sl-LBT-FailureRecoveryConfig, the same is done for the RB set with sl-LBT-FailureDetectionTimer, SL_LBT_COUNTER and sl-LBT-FailureInstanceMaxCount. -/
abbrev lbtFailureCounted : Rule (Answer "lbtFailureCounted") where
  sources := [⟨"38.321", "5.21.2"⟩, ⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (lbtPlace x.m x.act.name x.act.about).isSome = true
  demands x := x.fulfils (starts (lbtTimerOf x.act.name) x.act.about) = true ∧ x.gives (lbtCounterOf x.act.name) (lbtCountAfter x.m x.act.name x.act.about) x.act.about = true
    ∧ x.exactly (triggersLbt x.m x.act.name x.act.about) (lbtReached x.m x.act.name x.act.about) = true
  respected := answer _ (lbtOn sidelinkLbt "Set 1") [starts slLbtDetectionTimer "Set 1", sets slLbtCounter 2 "Set 1", triggersReport slLbtFailure "Set 1"] { facts := [slBwpOn "SL BWP", configured slLbtConfig [] "SL BWP", configured slLbtMax [2] "SL BWP", rbSetOf "Set 1" "SL BWP", rbSetOf "Set 2" "SL BWP"], values := [sets slLbtCounter 1 "Set 1"] }
  broken := answer _ (lbtOn uplinkLbt "SCell1") [starts lbtDetectionTimer "SCell1", sets lbtCounterVar 1 "SCell1", triggersReport consistentLbt "SCell1"] { facts := [cell sCell "SCell1", activeCell "SCell1", configured lbtFailureRecoveryConfig [] "SCell1", configured lbtMax [2] "SCell1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtFailureCounted.watch : Watch lbtFailureCounted where read := look (answeringAll "lbtFailureCounted" (isLbtIndication))

/-- The steps that only an LBT failure indication brings: the start of a detection timer, the trigger of a consistent LBT failure. -/
def isLbtStep (s : Step) : Bool := s.saying == .deed && ((s.act.verb == "starts" && (s.act.name == lbtDetectionTimer || s.act.name == slLbtDetectionTimer)) || (s.act.verb == "triggers" && (s.act.name == consistentLbt || s.act.name == slLbtFailure)))

/-- A consistent LBT failure is detected by counting the indications of lower layers: neither its detection timer is started nor the failure triggered, on the uplink or on the sidelink, but after an LBT failure indication for this cell or this RB set. -/
abbrev lbtDetectedByIndicationsOnly : Rule (Answer "lbtDetectedByIndicationsOnly") where
  sources := [⟨"38.321", "5.21.2"⟩, ⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.cause = lbtOn (if x.act.name == slLbtDetectionTimer || x.act.name == slLbtFailure then sidelinkLbt else uplinkLbt) x.act.about
  respected := { m := {}, act := starts lbtDetectionTimer "PCell", cause := lbtOn uplinkLbt "PCell" }
  broken := { m := {}, act := starts lbtDetectionTimer "PCell", cause := expires lbtDetectionTimer "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtDetectedByIndicationsOnly.watch : Watch lbtDetectedByIndicationsOnly where read := look (answeringAll "lbtDetectedByIndicationsOnly" (isLbtStep))

/-- The UL BWPs with PRACH occasions on the carrier in use, those where no consistent LBT failure is triggered once this one is, and whether there is none of them. -/
def prachBwps (m : Memory) (c : String) : List String := aboutsWith m (prachOnCarrier "" "").name c
def healthyBwps (m : Memory) (c : String) : List String := (prachBwps m c).filter fun b => !(aboutsWith m (lbtPendingOn "" "").name c).contains b && (m.active c uplinkDir).map (bwpOf c ·) != some b
/-- The SpCell moves to another UL BWP: it stops an ongoing Random Access procedure, switches to a healthy UL BWP, then initiates a Random Access procedure. -/
def movesAway (x : Answer "lbtSpCellRecovery") (c : String) : Bool :=
  (!x.m.ongoing || !x.skips stopsRa) && ((x.switched c uplinkDir).all fun b => (healthyBwps x.m c).contains (bwpOf c b)) && !(x.omitted.any (Answer.isSwitch c uplinkDir)) && !x.skips (initiates c)
  && !((x.did.dropWhile fun a => !(initiates c).like a).any (Answer.isSwitch c uplinkDir))

/-- When LBT_COUNTER of the SpCell reaches the maximum: if a consistent LBT failure is now triggered in every UL BWP with PRACH occasions on the same carrier, it is indicated to upper layers and the entity does not move; otherwise it is not indicated, and the entity stops any Random Access procedure ongoing in the cell, switches to a UL BWP of this carrier with PRACH occasions and no consistent LBT failure triggered, and initiates a Random Access procedure.
For an SCell, or below the maximum, it does none of this because of the LBT failure indication. -/
abbrev lbtSpCellRecovery : Rule (Answer "lbtSpCellRecovery") where
  sources := [⟨"38.321", "5.21.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (lbtPlace x.m x.act.name x.act.about).isSome = true ∧ x.act.name = uplinkLbt
  demands x := (if !(lbtReached x.m uplinkLbt x.act.about && x.m.cellIs spCell x.act.about) then x.avoids [indicates upper consistentLbt x.act.about, initiates x.act.about, stopsRa] && (x.switched x.act.about uplinkDir).isNone
    else if (healthyBwps x.m x.act.about).isEmpty then x.does (indicates upper consistentLbt x.act.about) && x.avoids [initiates x.act.about] && (x.switched x.act.about uplinkDir).isNone
    else !x.does (indicates upper consistentLbt x.act.about) && movesAway x x.act.about) = true
  respected := answer _ (lbtOn uplinkLbt "PCell") [starts lbtDetectionTimer "PCell", sets lbtCounterVar 1 "PCell", { triggersReport consistentLbt "PCell" with value := "BWP 1" }, switchesBwp "PCell" uplinkDir "BWP 2", initiates "PCell"] { facts := [cell spCell "PCell", activeBwp "PCell" uplinkDir "BWP 1", configured lbtFailureRecoveryConfig [] "PCell", configured lbtMax [1] "PCell", prachOnCarrier "PCell" "BWP 1", prachOnCarrier "PCell" "BWP 2"] }
  broken := answer _ (lbtOn uplinkLbt "PCell") [switchesBwp "PCell" uplinkDir "BWP 2", initiates "PCell"] { facts := [cell spCell "PCell", activeBwp "PCell" uplinkDir "BWP 1", configured lbtFailureRecoveryConfig [] "PCell", configured lbtMax [1] "PCell", prachOnCarrier "PCell" "BWP 1", prachOnCarrier "PCell" "BWP 2", lbtPendingOn "PCell" "BWP 2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtSpCellRecovery.watch : Watch lbtSpCellRecovery where read := look (answeringAll "lbtSpCellRecovery" (isLbtIndication))

/-- The destination is associated to unicast service. -/
def unicastDestination (d : String) : Act := fact "a destination of unicast service" "" d
def slRlfByLbt := "Sidelink consistent LBT failure based Sidelink RLF detection"
/-- The RB sets of the activated SL BWP. -/
def setsOfBwp (m : Memory) (bwp : String) : List String := aboutsWith m (rbSetOf "" "").name bwp

/-- When an SL LBT failure indication has the consistent LBT failure triggered in all the RB sets of the configured pools of the SL BWP, the entity indicates to upper layers the Sidelink RLF detection based on Sidelink consistent LBT failure, for every destination of unicast service. While an RB set remains without it, no such indication is given. -/
abbrev slLbtEverySet : Rule (Answer "slLbtEverySet") where
  sources := [⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = sidelinkLbt ∧ (lbtPlace x.m x.act.name x.act.about).isSome = true
  demands x := ((aboutsOf x.m (unicastDestination "").name).all fun d => x.exactly (indicates upper slRlfByLbt d)
    (lbtReached x.m sidelinkLbt x.act.about && (setsOfBwp x.m (bwpOfSet x.m x.act.about)).all fun s => s == x.act.about || x.m.is (pendingFact slLbtFailure s))) = true
  respected := answer _ (lbtOn sidelinkLbt "Set 1") [starts slLbtDetectionTimer "Set 1", sets slLbtCounter 1 "Set 1", triggersReport slLbtFailure "Set 1", indicates upper slRlfByLbt "UE2"] { facts := [slBwpOn "SL BWP", configured slLbtConfig [] "SL BWP", configured slLbtMax [1] "SL BWP", rbSetOf "Set 1" "SL BWP", unicastDestination "UE2"] }
  broken := answer _ (lbtOn sidelinkLbt "Set 1") [indicates upper slRlfByLbt "UE2"] { facts := [slBwpOn "SL BWP", configured slLbtConfig [] "SL BWP", configured slLbtMax [1] "SL BWP", rbSetOf "Set 1" "SL BWP", rbSetOf "Set 2" "SL BWP", unicastDestination "UE2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLbtEverySet.watch : Watch slLbtEverySet where read := look (answeringAll "slLbtEverySet" (isLbtIndication))

/-! ## The end of a failure -/

/-- The keys whose counter goes back to 0 at this step: the expiry of the detection timer for the key, the cancellation of the last consistent LBT failure of the cell or of the RB set, a reconfiguration of the timer or of the maximum count (for a cell; for all RB sets of the SL BWP). -/
def lbtCleared (m : Memory) (a : Act) : List (String × String) :=
  if a.verb == "expires" then (if a.name == lbtDetectionTimer then [(lbtCounterVar, a.about)] else if a.name == slLbtDetectionTimer then [(slLbtCounter, a.about)] else [])
  else if a.verb == "cancels" then
    (if a.name == slLbtFailure then [(slLbtCounter, a.about)]
     else if a.name == consistentLbt && (a.value == "" || (aboutsWith m (lbtPendingOn "" "").name a.about).all (· == bwpOf a.about a.value)) then [(lbtCounterVar, a.about)] else [])
  else if a == reconfigured lbtDetectionTimer a.about || a == reconfigured lbtMax a.about then [(lbtCounterVar, a.about)]
  else if a == reconfigured slLbtDetectionTimer a.about || a == reconfigured slLbtMax a.about then (setsOfBwp m a.about).map (slLbtCounter, ·)
  else []

/-- LBT_COUNTER of a cell is set to 0 once all its triggered consistent LBT failures are cancelled, when lbt-FailureDetectionTimer expires, and when upper layers reconfigure this timer or lbt-FailureInstanceMaxCount. SL_LBT_COUNTER of an RB set is set to 0 once its triggered consistent LBT failures are cancelled and when sl-LBT-FailureDetectionTimer expires for it, and that of all the RB sets when upper layers reconfigure this timer or sl-LBT-FailureInstanceMaxCount. -/
abbrev lbtCounterBackToZero : Rule (Answer "lbtCounterBackToZero") where
  sources := [⟨"38.321", "5.21.2"⟩, ⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := lbtCleared x.m x.act ≠ []
  demands x := ((lbtCleared x.m x.act).all fun p => x.gives p.1 0 p.2) = true
  respected := answer _ (expires lbtDetectionTimer "PCell") [sets lbtCounterVar 0 "PCell"] { values := [sets lbtCounterVar 2 "PCell"] }
  broken := answer _ (reconfigured slLbtMax "SL BWP") [sets slLbtCounter 0 "Set 1"] { facts := [rbSetOf "Set 1" "SL BWP", rbSetOf "Set 2" "SL BWP"] } [sets slLbtCounter 0 "Set 2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtCounterBackToZero.watch : Watch lbtCounterBackToZero where read := look (answeringAll "lbtCounterBackToZero" (fun s => s.saying == .cause || s.isDeed "cancels"))

/-- Lower layers indicated an LBT failure for the MAC PDU being transmitted: a fact of this transmission. -/
def pduHitByLbt := fact "told of an LBT failure for the MAC PDU transmitted"

/-- When a MAC PDU with an LBT failure MAC CE is transmitted and lower layers do not indicate an LBT failure for it, the consistent LBT failures of each SCell that the MAC CE indicates are cancelled; when they do indicate one, the sending cancels nothing, and in no case does it cancel those of the SpCell. -/
abbrev lbtCancelledBySending : Rule (Answer "lbtCancelledBySending") where
  sources := [⟨"38.321", "5.21.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := carries x.act lbtCe = true ∧ x.m.is (pendingFact consistentLbt x.act.about) = true
  demands x := x.exactly (cancelsReport consistentLbt x.act.about) (x.m.cellIs sCell x.act.about && !x.m.is pduHitByLbt) = true
  respected := answer _ (pduSent cRnti [lbtCe] "SCell1") [cancelsReport consistentLbt "SCell1", sets lbtCounterVar 0 "SCell1"] { facts := [cell sCell "SCell1", pendingFact consistentLbt "SCell1"] }
  broken := answer _ (pduSent cRnti [lbtCe] "SCell1") [cancelsReport consistentLbt "SCell1"] { facts := [cell sCell "SCell1", pendingFact consistentLbt "SCell1", pduHitByLbt] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtCancelledBySending.watch : Watch lbtCancelledBySending where read := look (answeringAll "lbtCancelledBySending" (causeIs "transmits a MAC PDU"))

/-- What ends consistent LBT failures at once: a Random Access procedure completed on the SpCell, a reconfiguration, the expiry of the recovery timer. -/
def lbtEnded (m : Memory) (a : Act) : List Act :=
  if a.verb == "considers" && a.name == raProcedure && a.value == successfully then (if m.cellIs spCell m.raCell && m.is (pendingFact consistentLbt m.raCell) then [cancelsReport consistentLbt m.raCell] else [])
  else if a == reconfigured lbtFailureRecoveryConfig a.about then (if m.is (pendingFact consistentLbt a.about) then [cancelsReport consistentLbt a.about] else [])
  else if a == expires slLbtRecoveryTimer a.about then (if m.is (pendingFact slLbtFailure a.about) then [cancelsReport slLbtFailure a.about] else [])
  else if a == reconfigured slLbtConfig a.about then ((setsOfBwp m a.about).filter fun s => m.is (pendingFact slLbtFailure s)).map (cancelsReport slLbtFailure ·)
  else []

/-- The consistent LBT failures triggered in the SpCell are cancelled when the Random Access procedure is considered successfully completed in the SpCell; those of a Serving Cell, when upper layers reconfigure its lbt-FailureRecoveryConfig; those of an RB set, when its sl-LBT-RecoveryTimer expires; those of all the RB sets of the SL BWP, when upper layers reconfigure sl-LBT-FailureRecoveryConfig for the BWP. -/
abbrev lbtCancelled : Rule (Answer "lbtCancelled") where
  sources := [⟨"38.321", "5.21.2"⟩, ⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := lbtEnded x.m x.act ≠ []
  demands x := x.meets (lbtEnded x.m x.act) = true
  respected := answer _ (reconfigured lbtFailureRecoveryConfig "SCell1") [cancelsReport consistentLbt "SCell1"] { facts := [pendingFact consistentLbt "SCell1"] }
  broken := answer _ (expires slLbtRecoveryTimer "Set 1") [] { facts := [pendingFact slLbtFailure "Set 1"] } [cancelsReport slLbtFailure "Set 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtCancelled.watch : Watch lbtCancelled where read := look (answeringAll "lbtCancelled" (fun s => s.saying == .cause || s.isDeed "considers" raProcedure))

/-! ## The MAC CE, or the SR -/

/-- The SCells with a consistent LBT failure, and whether the LBT failure MAC CE is due at this opportunity, whose cell is the `value` of the grant. -/
def lbtSCells (m : Memory) : List String := (cellNames m sCell).filter fun c => m.is (pendingFact consistentLbt c)
def lbtOnSpCell (m : Memory) : Bool := m.is (pendingFact consistentLbt (spCellName m))
def lbtCeDue (x : Answer "lbtCeOrSr") : Bool :=
  roomFor x lbtCe && ((lbtOnSpCell x.m && x.m.cellIs spCell x.act.value) || (!(lbtSCells x.m).isEmpty && !x.m.is (pendingFact consistentLbt x.act.value)))
def srForLbt (c : String) : Act := triggersSr consistentLbt c ""

/-- The LBT failure MAC CE is generated when UL-SCH resources for a new transmission can take it with its subheader as a result of logical channel prioritization, and either they are on the SpCell while a consistent LBT failure is triggered in the SpCell, or a consistent LBT failure is triggered in an SCell and they are on a Serving Cell without one. It is not generated otherwise.
When a consistent LBT failure is triggered in an SCell and no such resources are there, an SR for the LBT failure MAC CE is triggered; none is triggered when the MAC CE is generated, nor for the SpCell. -/
abbrev lbtCeOrSr : Rule (Answer "lbtCeOrSr") where
  sources := [⟨"38.321", "5.21.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := lbtOnSpCell x.m = true ∨ lbtSCells x.m ≠ []
  demands x := x.does (includes lbtCe) = lbtCeDue x ∧ (if lbtCeDue x || (lbtSCells x.m).isEmpty then (cellNames x.m sCell).all fun c => !x.does (srForLbt c) else (lbtSCells x.m).any fun c => !x.skips (srForLbt c)) = true ∧ x.does (srForLbt (spCellName x.m)) = false
  respected := answer _ (newTxOn "PCell") [includes lbtCe] { facts := [cell spCell "PCell", cell sCell "SCell1", pendingFact consistentLbt "SCell1", fits lbtCe] }
  broken := answer _ (newTxOn "SCell1") [includes lbtCe] { facts := [cell spCell "PCell", cell sCell "SCell1", pendingFact consistentLbt "SCell1", fits lbtCe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lbtCeOrSr.watch : Watch lbtCeOrSr where read := look (answeringAll "lbtCeOrSr" (isUlOpportunity))

def slLbtCe := "SL LBT failure MAC CE"
/-- The SL LBT failure MAC CE was generated for the failure of this RB set. -/
def slLbtReported (set : String) : Act := fact "reported in an SL LBT failure MAC CE generated" "" set
def slLbtWaiting (m : Memory) : List String := (aboutsOf m ("pending " ++ slLbtFailure)).filter fun s => !m.is (slLbtReported s)
/-- RRC configured sidelink resource allocation mode 2. -/
def slModeTwo := fact "configured by RRC with sidelink resource allocation mode 2"

/-- While a Sidelink consistent LBT failure is triggered in an RB set, not cancelled, and no SL LBT failure MAC CE was generated for it, this MAC CE is generated when UL-SCH resources for a new transmission can take it with its subheader as a result of logical channel prioritization; otherwise an SR for it is triggered. Only one of the two is done. -/
abbrev slLbtCeOrSr : Rule (Answer "slLbtCeOrSr") where
  sources := [⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := slLbtWaiting x.m ≠ []
  demands x := x.does (includes slLbtCe) = roomFor x slLbtCe ∧ x.exactly (triggersSrFor slLbtCe) (!roomFor x slLbtCe) = true
  respected := answer _ (noResources) [triggersSrFor slLbtCe] { facts := [pendingFact slLbtFailure "Set 1"] }
  broken := answer _ (newTxOn "PCell") [includes slLbtCe, triggersSrFor slLbtCe] { facts := [pendingFact slLbtFailure "Set 1", fits slLbtCe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLbtCeOrSr.watch : Watch slLbtCeOrSr where read := look (answeringAll "slLbtCeOrSr" (isUlOpportunity))

/-- With sidelink resource allocation mode 2, for which this timer serves, sl-LBT-RecoveryTimer is started when a Sidelink consistent LBT failure is triggered for an RB set and the timer does not run for it. -/
abbrev slLbtRecoveryTimerStarts : Rule (Answer "slLbtRecoveryTimerStarts") where
  sources := [⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeTwo = true ∧ x.m.runs slLbtRecoveryTimer x.act.about = false ∧ x.m.is (slLbtReported x.act.about) = false
  demands x := x.fulfils (starts slLbtRecoveryTimer x.act.about) = true
  respected := { m := { facts := [slModeTwo] }, act := triggersReport slLbtFailure "Set 1", cause := lbtOn sidelinkLbt "Set 1", did := [starts slLbtRecoveryTimer "Set 1"] }
  broken := { m := { facts := [slModeTwo] }, act := triggersReport slLbtFailure "Set 1", cause := lbtOn sidelinkLbt "Set 1", omitted := [starts slLbtRecoveryTimer "Set 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLbtRecoveryTimerStarts.watch : Watch slLbtRecoveryTimerStarts where read := look (answeringAll "slLbtRecoveryTimerStarts" (fun s => s.isDeed "triggers" slLbtFailure))

/-- sl-LBT-RecoveryTimer is started only if it does not run already, and only for an RB set with a triggered Sidelink consistent LBT failure. -/
abbrev slLbtRecoveryTimerKept : Rule (Answer "slLbtRecoveryTimerKept") where
  sources := [⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.m.runs slLbtRecoveryTimer x.act.about = false ∧ (x.m.is (pendingFact slLbtFailure x.act.about) = true ∨ x.cause = lbtOn sidelinkLbt x.act.about)
  respected := { m := {}, act := starts slLbtRecoveryTimer "Set 1", cause := lbtOn sidelinkLbt "Set 1" }
  broken := { m := { timers := [(slLbtRecoveryTimer, "Set 1")] }, act := starts slLbtRecoveryTimer "Set 1", cause := lbtOn sidelinkLbt "Set 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLbtRecoveryTimerKept.watch : Watch slLbtRecoveryTimerKept where read := look (answeringAll "slLbtRecoveryTimerKept" (fun s => s.isDeed "starts" slLbtRecoveryTimer))

/-- When a MAC PDU with an SL LBT failure MAC CE is transmitted, the Sidelink consistent LBT failure of each RB set that the MAC CE indicates is cancelled if the entity is configured with sidelink resource allocation mode 1, and only then: in mode 2 it is the expiry of sl-LBT-RecoveryTimer that cancels it. -/
abbrev slLbtCancelledBySending : Rule (Answer "slLbtCancelledBySending") where
  sources := [⟨"38.321", "5.31.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (pendingFact slLbtFailure x.act.about) = true
  demands x := x.exactly (cancelsReport slLbtFailure x.act.about) (x.m.is slModeOne) = true
  respected := answer _ (sendsCe slLbtCe "Set 1") [cancelsReport slLbtFailure "Set 1", sets slLbtCounter 0 "Set 1"] { facts := [slModeOne, pendingFact slLbtFailure "Set 1"] }
  broken := answer _ (sendsCe slLbtCe "Set 1") [cancelsReport slLbtFailure "Set 1"] { facts := [slModeTwo, pendingFact slLbtFailure "Set 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLbtCancelledBySending.watch : Watch slLbtCancelledBySending where read := look (answeringAll "slLbtCancelledBySending" (ceSent slLbtCe))

/-! ## The BWP of the sidelink (5.15.2)

The SL BWP is activated or deactivated by the cause `slBwpTurns on bwp`. What the entity does on it is the deed `usesSl what bwp`; what needs a configuration has the fact `slUseConfigured what bwp`. -/

def slBwpTurns (on : Bool) (bwp : String) : Act := { verb := "has its SL BWP", name := if on then activatedVerdict else deactivatedVerdict, about := bwp }
def usesSl (what bwp : String) : Act := { verb := "uses the SL BWP", name := what, about := bwp }
def slUseConfigured (what bwp : String) : Act := fact "configured on the SL BWP" what (what ++ " on " ++ bwp)
/-- What is done on the BWP when it is configured, and what is done without more. -/
def slUsesIfConfigured : List String := ["SL-BCH transmission", "S-PSS and S-SSS transmission", "PSFCH reception", "S-PSS and S-SSS reception", "SL-BCH reception", "PSFCH transmission"]
def slUsesAlways : List String := ["PSCCH transmission", "SL-PRS transmission", "SL-SCH transmission", "PSCCH reception", "SL-PRS reception", "SL-SCH reception"]

/-- On the activated SL BWP the entity transmits and receives PSCCH, SL-PRS and SL-SCH, and, when they are configured, SL-BCH, S-PSS and S-SSS, and PSFCH: what it has to send or receive this way is not left out. -/
abbrev slBwpUsed : Rule (Answer "slBwpUsed") where
  sources := [⟨"38.321", "5.15.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (slBwpOn x.act.about) = true ∧ (x.act.name ∈ slUsesAlways ∨ (x.act.name ∈ slUsesIfConfigured ∧ x.m.is (slUseConfigured x.act.name x.act.about) = true))
  demands x := x.did = [x.act]
  respected := { m := { facts := [slBwpOn "SL BWP"] }, act := usesSl "PSCCH reception" "SL BWP", cause := slBwpTurns true "SL BWP", did := [usesSl "PSCCH reception" "SL BWP"] }
  broken := { m := { facts := [slBwpOn "SL BWP"] }, act := usesSl "PSCCH reception" "SL BWP", cause := slBwpTurns true "SL BWP", omitted := [usesSl "PSCCH reception" "SL BWP"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBwpUsed.watch : Watch slBwpUsed where read := look (saidOrNot "slBwpUsed" (·.verb == "uses the SL BWP"))

/-- On a deactivated SL BWP the entity neither transmits nor receives SL-BCH, S-PSS and S-SSS, PSCCH, SL-PRS, SL-SCH or PSFCH. -/
abbrev slBwpUnused : Rule (Answer "slBwpUnused") where
  sources := [⟨"38.321", "5.15.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (slBwpOn x.act.about) = false ∧ x.act.name ∈ slUsesAlways ++ slUsesIfConfigured
  demands x := x.did = []
  respected := { m := {}, act := usesSl "SL-SCH transmission" "SL BWP", cause := slBwpTurns false "SL BWP", omitted := [usesSl "SL-SCH transmission" "SL BWP"] }
  broken := { m := {}, act := usesSl "SL-SCH transmission" "SL BWP", cause := slBwpTurns false "SL BWP", did := [usesSl "SL-SCH transmission" "SL BWP"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBwpUnused.watch : Watch slBwpUnused where read := look (saidOrNot "slBwpUnused" (·.verb == "uses the SL BWP"))

def slGrantType1 := "configured sidelink grant of configured grant Type 1"
def slGrantType2 := "configured sidelink grant of configured grant Type 2"
def suspendedSlGrant (bwp : String) : Act := fact "holding a suspended configured sidelink grant Type 1" "" bwp
def slLbtIndications := "SL LBT failure indications"

/-- When the SL BWP is activated, a suspended configured sidelink grant Type 1 is initialised again; and if sl-LBT-FailureRecoveryConfig is configured, SL_LBT_COUNTER is set to 0 for all the RB sets of the BWP and the SL LBT failure indications of lower layers are monitored, as 5.31.2 says. -/
abbrev slBwpActivatedSteps : Rule (Answer "slBwpActivatedSteps") where
  sources := [⟨"38.321", "5.15.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = activatedVerdict ∧ (x.m.is (suspendedSlGrant x.act.about) = true ∨ x.m.has slLbtConfig x.act.about = true)
  demands x := (!x.m.is (suspendedSlGrant x.act.about) || x.fulfils (initialisesConfigured slGrantType1 x.act.about)) = true ∧ (!x.m.has slLbtConfig x.act.about || (((setsOfBwp x.m x.act.about).all fun s => x.gives slLbtCounter 0 s) && x.does (monitors slLbtIndications x.act.about))) = true
  respected := answer _ (slBwpTurns true "SL BWP") [sets slLbtCounter 0 "Set 1", monitors slLbtIndications "SL BWP"] { facts := [configured slLbtConfig [] "SL BWP", rbSetOf "Set 1" "SL BWP"] }
  broken := answer _ (slBwpTurns true "SL BWP") [] { facts := [suspendedSlGrant "SL BWP"] } [initialisesConfigured slGrantType1 "SL BWP"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBwpActivatedSteps.watch : Watch slBwpActivatedSteps where read := look (answeringAll "slBwpActivatedSteps" (causeIs "has its SL BWP"))

/-- The procedures of the sidelink that end with the BWP, when they are triggered. -/
def slTriggersEnded : List String := [srWord, slBsrWord, slCsiReporting, slDrxIndication, iucRequest, iucReporting, slLbtFailure]

/-- When the SL BWP is deactivated, its configured sidelink grants Type 1 are suspended and those of Type 2 cleared, and what is triggered for the sidelink is cancelled: SR, Buffer Status Reporting, CSI Reporting, the Sidelink DRX Command MAC CE, the IUC-Request transmission, the IUC-Information Reporting and the consistent LBT failure. -/
abbrev slBwpDeactivatedSteps : Rule (Answer "slBwpDeactivatedSteps") where
  sources := [⟨"38.321", "5.15.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = deactivatedVerdict
  demands x := x.meets ([suspends slGrantType1 x.act.about, clears slGrantType2 x.act.about] ++ slTriggersEnded.map (cancelsReport · x.act.about)) = true
  respected := answer _ (slBwpTurns false "SL BWP") [suspends slGrantType1 "SL BWP", clears slGrantType2 "SL BWP", cancelsReport slBsrWord "SL BWP"]
  broken := answer _ (slBwpTurns false "SL BWP") [suspends slGrantType1 "SL BWP"] {} [clears slGrantType2 "SL BWP"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBwpDeactivatedSteps.watch : Watch slBwpDeactivatedSteps where read := look (answeringAll "slBwpDeactivatedSteps" (causeIs "has its SL BWP"))

/-- RRC configures this many SL BWPs on a sidelink carrier. -/
def slBwpsConfigured (carrier : String) (n : Int) : Act := { verb := "is configured with SL BWPs", about := carrier, numbers := [n] }

/-- A sidelink carrier has at most one SL BWP configured. -/
abbrev oneSlBwpPerCarrier : Rule (Answer "oneSlBwpPerCarrier") where
  sources := [⟨"38.321", "5.15.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := True
  demands x := (x.act.num.all (· ≤ 1)) = true
  respected := answer _ (slBwpsConfigured "SL carrier 1" 1) []
  broken := answer _ (slBwpsConfigured "SL carrier 1" 2) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSlBwpPerCarrier.watch : Watch oneSlBwpPerCarrier where read := look (answeringAll "oneSlBwpPerCarrier" (causeIs "is configured with SL BWPs"))

def uplinkLbtSubject : Subject where
  title := "LBT failures of a UE, detected and recovered from"
  members := [⟨lowerLayersMayLbt.watch⟩, ⟨lbtFailureToldToMac.watch⟩, ⟨actionsDespiteLbt.watch⟩, ⟨lbtFailureCounted.watch⟩, ⟨lbtDetectedByIndicationsOnly.watch⟩, ⟨lbtSpCellRecovery.watch⟩, ⟨lbtCounterBackToZero.watch⟩, ⟨lbtCancelledBySending.watch⟩, ⟨lbtCancelled.watch⟩, ⟨lbtCeOrSr.watch⟩]
  scenario := exhibit 1 lowerLayersMayLbt.respected ++ exhibit 2 lbtFailureToldToMac.respected ++ exhibit 3 actionsDespiteLbt.respected ++ exhibit 4 lbtFailureCounted.respected ++ exhibit 5 lbtDetectedByIndicationsOnly.respected .deed ++ exhibit 6 lbtSpCellRecovery.respected ++ exhibit 7 lbtCounterBackToZero.respected ++ exhibit 8 lbtCancelledBySending.respected ++ exhibit 9 lbtCancelled.respected ++ exhibit 10 lbtCeOrSr.respected
  together := Or.inr (by decide +kernel)

def sidelinkLbtSubject : Subject where
  title := "LBT failures on the sidelink and the SL BWP"
  members := [⟨slLbtEverySet.watch⟩, ⟨slLbtCeOrSr.watch⟩, ⟨slLbtRecoveryTimerStarts.watch⟩, ⟨slLbtRecoveryTimerKept.watch⟩, ⟨slLbtCancelledBySending.watch⟩, ⟨slBwpUsed.watch⟩, ⟨slBwpActivatedSteps.watch⟩, ⟨slBwpDeactivatedSteps.watch⟩, ⟨oneSlBwpPerCarrier.watch⟩]
  scenario := exhibit 1 slLbtEverySet.respected ++ exhibit 2 slLbtCeOrSr.respected ++ exhibit 3 slLbtRecoveryTimerStarts.respected .deed ++ exhibit 4 slLbtRecoveryTimerKept.respected .deed ++ exhibit 5 slLbtCancelledBySending.respected ++ exhibit 6 slBwpUsed.respected .deed ++ exhibit 7 slBwpActivatedSteps.respected ++ exhibit 8 slBwpDeactivatedSteps.respected ++ exhibit 9 oneSlBwpPerCarrier.respected
  together := Or.inr (by decide +kernel)

def slBwpUnusedSubject : Subject where
  title := "A deactivated SL BWP"
  members := [⟨slBwpUnused.watch⟩]
  scenario := story 1 "UE 1" [(.fact, macEntity), (.cause, slBwpTurns false "SL BWP"), (.omission, usesSl "SL-SCH transmission" "SL BWP"), (.omission, usesSl "PSFCH transmission" "SL BWP")]
  together := Or.inr (by decide +kernel)

end FiveG.Mac
