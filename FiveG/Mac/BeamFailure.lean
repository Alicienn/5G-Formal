import FiveG.Mac.Bwp

/-! Beam failure detection and recovery (38.321 5.17). The content of the Random Access procedure is in 5.1, that of the SR in 5.4.4.

## How a course says it

* What is detected is named by its key: a cell without two BFD-RS sets by the cell, `"SCell1"`; a BFD-RS set by `bfdSet cell n`, `"SCell1 set 1"`, as `srFor "BFD-RS set BFR"` does in `Request.lean`.
* A cell has two BFD-RS sets if and only if failureDetectionSet1 and failureDetectionSet2 are configured for its active DL BWP: `configured failureSet1 [] (bwpOf cell bwp)`, and the same with `failureSet2`. No other fact says it.
* `configured instanceMax [n] key` says that beam failure detection is configured for the key.
* BFI_COUNTER is 0 at first, and each change of it is written with `sets bfiCounter n key`, also at a MAC reset: it is counted from what is written.
* A BFR triggered and not cancelled is `pendingFact bfrWord key`, said after the deed `triggersReport bfrWord key`, and ended with `ceases` once cancelled.
* The MAC CEs for BFR at a new transmission are said as the reports of `Reports.lean`: `fits ce`, `includes ce`, `noResources`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

def bfdSet (c : String) (n : Int) : String := c ++ " set " ++ toString n
def bfiCounter := "BFI_COUNTER"
def bfrWord := "BFR"
def instanceMax := "beamFailureInstanceMaxCount"
def failureSet1 := "failureDetectionSet1"
def failureSet2 := "failureDetectionSet2"
def bfdAndRlm := "bfd-and-RLM"
def bfrProcedure := "Beam Failure Recovery procedure"
/-- Lower layers indicate a beam failure instance for a cell, or for one of its two BFD-RS sets (1 or 2; 0 for none). -/
def beamFailureInstance (c : String) (set : Int := 0) : Act := { verb := "is told by lower layers", name := "beam failure instance", about := c, numbers := [set] }
/-- What beam failure detection rests on changes for a cell or a BFD-RS set (its key as value): `by_` says what and by whom. -/
def detectionChanged (by_ c : String) (key : String) : Act := { verb := "has its beam failure detection changed", name := by_, about := c, value := key }
def timerReconfigured := "beamFailureDetectionTimer reconfigured by upper layers"
def countReconfigured := "beamFailureInstanceMaxCount reconfigured by upper layers"
def signalReconfigured := "reference signal for the detection reconfigured by upper layers"
def signalIndicated := "reference signal for the detection reconfigured by the BFD-RS Indication MAC CE"
def signalChanged := "reference signal for the detection changed"
/-- Upper layers reconfigure beamFailureRecoveryConfig of the SpCell. -/
def recoveryReconfigured (c : String) : Act := { verb := "is told by upper layers", name := "beamFailureRecoveryConfig reconfigured", about := c }
/-- Upper layers already know of the beam failure of the PSCell: nothing since that indication was a deactivation of the SCG, or new BFD-RS for the deactivated SCG. -/
def psCellFailureTold := fact "beam failure of the PSCell indicated since the last deactivation or reconfiguration"
def psCellFailure := "beam failure of the PSCell"
/-- The entity is that of an NCR-MT, which speaks to its NCR-Fwd. -/
def ncrMt := fact "the MAC entity of an NCR-MT"
def ceaseForwarding := "cease forwarding"
def resumeForwarding := "resume forwarding with the last configuration before beam failure detection"
/-- The HARQ process was used to send the MAC CE for BFR (an Enhanced or Truncated Enhanced one for a BFD-RS set) with recovery information of this key. -/
def bfrSentOn (key p : String) : Act := fact ("used for the MAC CE with beam failure recovery information of " ++ key) "" p
/-- The evaluation of the candidate beams of the key, with the requirements of TS 38.133, is completed. -/
def candidatesEvaluated (key : String) : Act := fact "done with the evaluation of the candidate beams" "" key
/-- The entity performs beam failure detection on the cell. -/
def detectsFailure (c : String) : Act := { verb := "performs", name := "beam failure detection", about := c }

/-! ## What is known -/

/-- The cell has two BFD-RS sets: both are configured for its active DL BWP. -/
def twoSetsOn (m : Memory) (c : String) : Bool := (m.active c downlink).any fun b => m.has failureSet1 (bwpOf c b) && m.has failureSet2 (bwpOf c b)
/-- The keys of a cell: itself, or its two BFD-RS sets. -/
def keysOf (m : Memory) (c : String) : List String := if twoSetsOn m c then [bfdSet c 1, bfdSet c 2] else [c]
def bfrPending (m : Memory) (key : String) : Bool := m.is (pendingFact bfrWord key)
def cellNames (m : Memory) (kind : String) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == "a cell" && f.value == kind).map (·.about)
/-- The PSCell of a deactivated SCG for which bfd-and-RLM is not true: no detection there. -/
def detectionOff (m : Memory) (c : String) : Bool := psCellOff m c && m.param bfdAndRlm != some 1
def isInstance (s : Step) : Bool := s.saying == .cause && s.act.verb == "is told by lower layers" && s.act.name == "beam failure instance"
/-- The key that an indication is about, when it fits the sets of the cell and detection is configured for it. -/
def instanceKey {k : String} (x : Answer k) : Option String :=
  let c := x.act.about; let n := x.act.num.getD 0; let key := if n == 0 then c else bfdSet c n
  if (keysOf x.m c).contains key && x.m.has instanceMax key && !detectionOff x.m c then some key else none
/-- BFI_COUNTER of the key once the indication is counted. -/
def countAfter {k : String} (x : Answer k) (key : String) : Int := (x.m.number bfiCounter key).getD 0 + 1
def reachesMax {k : String} (x : Answer k) (key : String) : Bool := (x.m.param instanceMax key).any (· ≤ countAfter x key)

/-! ## Detection -/

/-- With each beam failure instance that lower layers indicate for a Serving Cell, or for a BFD-RS set of a cell with two, beamFailureDetectionTimer of the cell or of the set starts or restarts, and its BFI_COUNTER, 0 at first, goes up by one. -/
abbrev bfdCounts : Rule (Answer "bfdCount") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (instanceKey x).isSome = true
  demands x := ∀ key ∈ instanceKey x, x.skips (starts beamFailureDetectionTimer key) = false ∧ x.gives bfiCounter (countAfter x key) key = true
  respected := answer _ (beamFailureInstance "SCell1") [starts beamFailureDetectionTimer "SCell1", sets bfiCounter 1 "SCell1"] { facts := [configured instanceMax [2] "SCell1"] }
  broken := answer _ (beamFailureInstance "SCell1") [starts beamFailureDetectionTimer "SCell1", sets bfiCounter 2 "SCell1"] { facts := [configured instanceMax [2] "SCell1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfdCounts.watch : Watch bfdCounts where read := look (answeringAll "bfdCount" isInstance)

/-- It starts a Random Access procedure on the SpCell, or keeps the one that is ongoing, as 5.1.1 lets it. -/
def startsRecovery {k : String} (x : Answer k) (c : String) : Bool := !x.skips (initiates c) || x.does keepsOngoing
/-- `c` decides whether the deed is done: an output is then written and never otherwise; another deed is not omitted, and never done otherwise. -/
def tells {k : String} (x : Answer k) (l : List (Act × Bool)) : Bool := l.all fun (a, c) => x.exactly a c

/-- For a cell without two BFD-RS sets, once BFI_COUNTER has counted the instance: when it reaches beamFailureInstanceMaxCount, a BFR is triggered for an SCell; for the PSCell of a deactivated SCG, its beam failure is indicated to upper layers, once after each deactivation of the SCG or each new configuration of its BFD-RS;
for any other SpCell, a Random Access procedure is initiated on it, and an NCR-MT tells NCR-Fwd to cease forwarding. Below that count, and for the cells for which the text asks something else, none of these is done. -/
abbrev bfdMaxOneSet : Rule (Answer "bfdMaxOne") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := instanceKey x = some x.act.about ∧ (x.m.param instanceMax x.act.about).isSome = true ∧ (x.m.cellIs sCell x.act.about = true ∨ x.m.cellIs spCell x.act.about = true)
  demands x :=
    let max := reachesMax x x.act.about; let sp := x.m.cellIs spCell x.act.about; let off := psCellOff x.m x.act.about
    tells x [(triggersReport bfrWord x.act.about, max && !sp), (indicates upper psCellFailure, max && off && !x.m.is psCellFailureTold), (indicates "NCR-Fwd" ceaseForwarding, max && sp && !off && x.m.is ncrMt)] = true
      ∧ if (max && sp && !off) = true then startsRecovery x x.act.about = true else (x.did.any fun a => a.verb == "initiates" && a.name == raProcedure) = false
  respected := answer _ (beamFailureInstance "PCell") [sets bfiCounter 1 "PCell", initiates "PCell"] { facts := [cell spCell "PCell", configured instanceMax [1] "PCell"] }
  broken := answer _ (beamFailureInstance "PCell") [sets bfiCounter 1 "PCell", initiates "PCell"] { facts := [cell spCell "PCell", configured instanceMax [2] "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfdMaxOneSet.watch : Watch bfdMaxOneSet where read := look (answeringAll "bfdMaxOne" isInstance)

/-- The BFRs of both BFD-RS sets of the SpCell are triggered and none is completed, once this indication is dealt with. -/
def bothSetsFailed (x : Answer "bfdMaxTwo") (key : String) : Bool :=
  x.m.cellIs spCell x.act.about && (keysOf x.m x.act.about).all fun k => bfrPending x.m k || (k == key && reachesMax x key)

/-- For a cell with two BFD-RS sets, once BFI_COUNTER of a set has counted the instance: when it reaches beamFailureInstanceMaxCount, a BFR is triggered for the set, and not below. With a BFR triggered for both sets of the SpCell and recovery completed for neither, a Random Access procedure is initiated on the SpCell; for a single set, or on an SCell, none is. -/
abbrev bfdMaxTwoSets : Rule (Answer "bfdMaxTwo") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := twoSetsOn x.m x.act.about = true ∧ (instanceKey x).any (fun key => (x.m.param instanceMax key).isSome) = true
  demands x := ∀ key ∈ instanceKey x, x.exactly (triggersReport bfrWord key) (reachesMax x key) = true
    ∧ if bothSetsFailed x key = true then startsRecovery x x.act.about = true else (x.did.any fun a => a.verb == "initiates" && a.name == raProcedure) = false
  respected := answer _ (beamFailureInstance "PCell" 1) [triggersReport bfrWord "PCell set 1"]
    { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 1", configured failureSet1 [] "PCell BWP 1", configured failureSet2 [] "PCell BWP 1", configured instanceMax [1] "PCell set 1"] }
  broken := answer _ (beamFailureInstance "PCell" 1) [triggersReport bfrWord "PCell set 1", initiates "PCell"]
    { facts := [cell spCell "PCell", activeBwp "PCell" downlink "BWP 1", configured failureSet1 [] "PCell BWP 1", configured failureSet2 [] "PCell BWP 1", configured instanceMax [1] "PCell set 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfdMaxTwoSets.watch : Watch bfdMaxTwoSets where read := look (answeringAll "bfdMaxTwo" isInstance)

def isDetectionChange (s : Step) : Bool := s.saying == .cause && ((s.act.verb == "expires" && s.act.name == beamFailureDetectionTimer) || s.act.verb == "has its beam failure detection changed")
/-- The key concerned: that of the timer, or that of the change. -/
def changeKey (a : Act) : String := if a.verb == "expires" then a.about else a.value

/-- BFI_COUNTER of a Serving Cell, or of a BFD-RS set, is set to 0 when its beamFailureDetectionTimer expires; when this timer, beamFailureInstanceMaxCount or a reference signal of the detection is reconfigured by upper layers, or, for a BFD-RS set, by the BFD-RS Indication MAC CE; and when a reference signal used for the detection changes. -/
abbrev bfdCounterReset : Rule (Answer "bfdReset") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := changeKey x.act ≠ "" ∧ ¬ (x.act.name = signalIndicated ∧ x.act.value = x.act.about)
  demands x := x.gives bfiCounter 0 (changeKey x.act) = true
  respected := answer _ (expires beamFailureDetectionTimer "SCell1") [sets bfiCounter 0 "SCell1"]
  broken := answer _ (expires beamFailureDetectionTimer "SCell1") [] {} [sets bfiCounter 0 "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfdCounterReset.watch : Watch bfdCounterReset where read := look (answeringAll "bfdReset" isDetectionChange)

/-- A deed is `done`, or omitted, in this memory. -/
def saidOrNot (kind : String) (p : Act → Bool) (s : Step) (_ : List Step) : List (Answer kind) :=
  if (s.saying == .deed || s.saying == .omission) && p s.act then [{ m := s.before, act := s.act, cause := s.cause, did := if s.saying == .deed then [s.act] else [], omitted := if s.saying == .omission then [s.act] else [] }] else []

/-- While the SCG is deactivated, the UE performs beam failure detection on the PSCell when bfd-and-RLM is true, and not when it is not. -/
abbrev bfdOnDeactivatedScg : Rule (Answer "bfdScg") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := psCellOff x.m x.act.about = true
  demands x := x.does (detectsFailure x.act.about) = !detectionOff x.m x.act.about
  respected := answer _ (detectsFailure "PSCell") [detectsFailure "PSCell"] { facts := [cell spCell "PSCell", groupDeactivated, configured bfdAndRlm [1]] }
  broken := answer _ (detectsFailure "PSCell") [detectsFailure "PSCell"] { facts := [cell spCell "PSCell", groupDeactivated, configured bfdAndRlm [0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfdOnDeactivatedScg.watch : Watch bfdOnDeactivatedScg where read := look (saidOrNot "bfdScg" fun a => a.verb == "performs" && a.name == "beam failure detection")

/-! ## Recovery -/

/-- When upper layers reconfigure beamFailureRecoveryConfig during a Random Access procedure for beam failure recovery of the SpCell, the entity stops this procedure and initiates one, with the new configuration. -/
abbrev bfrConfigRestart : Rule (Answer "bfrReconfig") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.ongoing = true ∧ (x.m.isFor forSpCellBfr = true ∨ x.m.isFor forBothBfdSets = true)
  demands x := x.meets [stopsRa, initiates x.m.raCell] = true
  respected := answer _ (recoveryReconfigured "PCell") [stopsRa, initiates "PCell"] { facts := [raFor forSpCellBfr], ongoing := true, raCell := "PCell" }
  broken := answer _ (recoveryReconfigured "PCell") [] { facts := [raFor forSpCellBfr], ongoing := true, raCell := "PCell" } [stopsRa]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfrConfigRestart.watch : Watch bfrConfigRestart where read := look (answeringAll "bfrReconfig" fun s => s.saying == .cause && s.act.verb == "is told by upper layers" && s.act.name == "beamFailureRecoveryConfig reconfigured")

/-- The Random Access procedure is the one for beam failure recovery that the text means: of both BFD-RS sets for an SpCell with two, of the SpCell otherwise. -/
def raForRecovery (m : Memory) : Bool := m.cellIs spCell m.raCell && (if twoSetsOn m m.raCell then m.isFor forBothBfdSets else m.isFor forSpCellBfr)
def oneSetNeeds (m : Memory) : List (Act × Bool) :=
  if twoSetsOn m m.raCell then [] else [(stops beamFailureRecoveryTimer, m.runs beamFailureRecoveryTimer), (indicates "NCR-Fwd" resumeForwarding, m.is ncrMt)]

/-- When the Random Access procedure for beam failure recovery of the SpCell, or of both its BFD-RS sets, is successfully completed: BFI_COUNTER of the SpCell, or of each set, is set to 0, and the Beam Failure Recovery procedure is considered successfully completed. For an SpCell without two sets, beamFailureRecoveryTimer also stops if it runs, and an NCR-MT tells NCR-Fwd to resume forwarding with the last configuration received before beam failure detection.
When the Random Access procedure is not successful, the Beam Failure Recovery procedure is not considered successfully completed, nor is NCR-Fwd told to resume. -/
abbrev bfrDoneByRa : Rule (Answer "bfrRaEnd") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := raForRecovery x.m = true
  demands x := if x.act.value = successfully then ((keysOf x.m x.m.raCell).all fun key => x.gives bfiCounter 0 key) = true ∧ x.skips (considers bfrProcedure successfully x.m.raCell) = false
      ∧ ((oneSetNeeds x.m).all fun (a, c) => !c || x.fulfils a) = true
    else x.avoids [considers bfrProcedure successfully x.m.raCell, indicates "NCR-Fwd" resumeForwarding] = true
  respected := answer _ (considers raProcedure successfully) [sets bfiCounter 0 "PCell", considers bfrProcedure successfully "PCell"] { facts := [cell spCell "PCell", raFor forSpCellBfr], raCell := "PCell" }
  broken := answer _ (considers raProcedure successfully) [] { facts := [cell spCell "PCell", raFor forSpCellBfr], raCell := "PCell" } [sets bfiCounter 0 "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfrDoneByRa.watch : Watch bfrDoneByRa where read := look (answeringAll "bfrRaEnd" fun s => s.isDeed "considers" raProcedure && (s.act.value == successfully || s.act.value == unsuccessfully))

/-- What ends a recovery: BFI_COUNTER of the key 0, the procedure considered successfully completed, its triggered BFRs cancelled. -/
def recoveryEnds {k : String} (x : Answer k) (key : String) : Bool :=
  x.gives bfiCounter 0 key && !x.skips (considers bfrProcedure successfully key) && (!bfrPending x.m key || !x.skips (cancelsReport bfrWord key))
/-- The keys whose MAC CE for BFR was sent on this HARQ process: BFD-RS sets, and SCells without two sets. -/
def answeredKeys (m : Memory) (p : String) : List String :=
  ((cellNames m sCell).flatMap (keysOf m) ++ ((cellNames m spCell).filter (twoSetsOn m)).flatMap (keysOf m)).eraseDups.filter fun key => m.is (bfrSentOn key p)
/-- A PDCCH for the C-RNTI with an uplink grant for a new transmission. -/
def newGrant (a : Act) : Bool := a.name == cRnti && a.flagged 1 grantFlags newData

/-- When a PDCCH for the C-RNTI gives an uplink grant for a new transmission on the HARQ process that sent the MAC CE with beam failure recovery information of an SCell, or of a BFD-RS set (then an Enhanced or Truncated Enhanced BFR MAC CE), BFI_COUNTER of the SCell or of the set is set to 0,
its Beam Failure Recovery procedure is considered successfully completed, and all its triggered BFRs are cancelled. A grant for a retransmission, or for another RNTI, does not complete it. -/
abbrev bfrDoneByGrant : Rule (Answer "bfrGrant") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := answeredKeys x.m x.act.about ≠ []
  demands x := ((answeredKeys x.m x.act.about).all fun key => if newGrant x.act then recoveryEnds x key else !x.does (considers bfrProcedure successfully key)) = true
  respected := answer _ (ulGrantOn cRnti "PCell" "PCell HARQ 1" 1 [newData]) [sets bfiCounter 0 "SCell1", considers bfrProcedure successfully "SCell1", cancelsReport bfrWord "SCell1"] { facts := [cell sCell "SCell1", bfrSentOn "SCell1" "PCell HARQ 1", pendingFact bfrWord "SCell1"] }
  broken := answer _ (ulGrantOn cRnti "PCell" "PCell HARQ 1" 1) [considers bfrProcedure successfully "SCell1"] { facts := [cell sCell "SCell1", bfrSentOn "SCell1" "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfrDoneByGrant.watch : Watch bfrDoneByGrant where read := look (answeringAll "bfrGrant" (causeIs "receives an uplink grant"))

/-- When an SCell is deactivated, BFI_COUNTER of the SCell, or of each of its BFD-RS sets, is set to 0, its Beam Failure Recovery procedure is considered successfully completed, and all its triggered BFRs, of both sets if it has two, are cancelled. -/
abbrev bfrDoneByDeactivation : Rule (Answer "bfrSCellOff") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ((keysOf x.m x.act.about).any fun key => x.m.has instanceMax key) = true
  demands x := ((keysOf x.m x.act.about).all fun key => x.gives bfiCounter 0 key && (!bfrPending x.m key || !x.skips (cancelsReport bfrWord key)) && !x.skips (considers bfrProcedure successfully key)) = true
    ∧ x.skips (considers bfrProcedure successfully x.act.about) = false
  respected := answer _ (sCellDeactivated "SCell1") [sets bfiCounter 0 "SCell1", considers bfrProcedure successfully "SCell1", cancelsReport bfrWord "SCell1"] { facts := [configured instanceMax [2] "SCell1", pendingFact bfrWord "SCell1"] }
  broken := answer _ (sCellDeactivated "SCell1") [sets bfiCounter 0 "SCell1"] { facts := [configured instanceMax [2] "SCell1", pendingFact bfrWord "SCell1"] } [cancelsReport bfrWord "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfrDoneByDeactivation.watch : Watch bfrDoneByDeactivation where read := look (answeringAll "bfrSCellOff" fun s => causeIs "deactivates the SCell" s || s.isDeed "deactivates" sCell)

/-! ## The MAC CE for BFR, or the SR -/

def truncatedBfrCe := "Truncated BFR MAC CE"
def truncatedEnhancedBfrCe := "Truncated Enhanced BFR MAC CE"

/-- The BFRs triggered, not cancelled, whose candidate beams are evaluated. -/
def readyBfr (m : Memory) (key : String) : Bool := bfrPending m key && m.is (candidatesEvaluated key)
def anyTwoSets (m : Memory) : Bool := (cellNames m sCell ++ cellNames m spCell).any (twoSetsOn m)
/-- SCells without two BFD-RS sets, and BFD-RS sets of any cell, with such a BFR. -/
def readySCells (m : Memory) : List String := (cellNames m sCell).filter fun c => !twoSetsOn m c && readyBfr m c
def readySets (m : Memory) : List String := (cellNames m sCell ++ cellNames m spCell).flatMap fun c => if twoSetsOn m c then (keysOf m c).filter (readyBfr m) else []
/-- The family of MAC CEs to use: `some false` the BFR MAC CEs, for an SCell when no Serving Cell has two BFD-RS sets; `some true` the enhanced ones, for a BFD-RS set of an SCell, for the SpCell with a BFR for only one of its sets, or for an SCell when some Serving Cell has two sets; `none` when no BFR asks for one. -/
def bfrFamily (m : Memory) : Option Bool :=
  let sets := (cellNames m sCell).any fun c => twoSetsOn m c && (keysOf m c).any (readyBfr m)
  let sp := (cellNames m spCell).any fun c => twoSetsOn m c && ((keysOf m c).filter (bfrPending m)).length == 1 && (keysOf m c).any (readyBfr m)
  if sets || sp || (readySCells m != [] && anyTwoSets m) then some true else if readySCells m != [] then some false else none
/-- The MAC CE to generate: the full one when the UL-SCH resources can accommodate it with its subheader, else the truncated one when they can; `none` when an SR is due. -/
def bfrCeDue (m : Memory) (enhanced resources : Bool) : Option String :=
  let l := if enhanced then [enhancedBfrInfoCe, truncatedEnhancedBfrCe] else [bfrInfoCe, truncatedBfrCe]
  if resources then l.find? fun ce => m.is (fits ce) else none
def srsDue (m : Memory) (enhanced : Bool) : List Act :=
  (readySCells m).map (fun c => triggersSr "SCell BFR" c "") ++ (if enhanced then (readySets m).map fun k => triggersSr "BFD-RS set BFR" k "" else [])

/-- When a BFR is triggered and not cancelled, with the evaluation of the candidate beams completed, for an SCell while no Serving Cell has two BFD-RS sets, the Multiplexing and Assembly procedure generates the BFR MAC CE if UL-SCH resources for a new transmission can accommodate it plus its subheader as a result of LCP; else the Truncated BFR MAC CE if they can accommodate that one; else an SR for SCell beam failure recovery is triggered for each such SCell.
The same holds with the Enhanced and the Truncated Enhanced BFR MAC CE when such a BFR is for a BFD-RS set of an SCell, for only one of the two sets of the SpCell, or for an SCell while some Serving Cell has two sets; without room, an SR is triggered for each such BFD-RS set and for each such SCell.
No other of these MAC CEs is generated then, and no SR is triggered for this when one is. -/
abbrev bfrCeOrSr : Rule (Answer "bfrCe") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (bfrFamily x.m).isSome = true
  demands x := ∀ enhanced ∈ bfrFamily x.m, let due := bfrCeDue x.m enhanced (x.act.verb != noResources.verb)
    ([bfrInfoCe, truncatedBfrCe, enhancedBfrInfoCe, truncatedEnhancedBfrCe].all fun ce => x.does (includes ce) == (due == some ce)) = true
      ∧ ((srsDue x.m enhanced).all fun sr => if due.isSome then !x.does sr else !x.skips sr) = true
  respected := answer _ noResources [triggersSr "SCell BFR" "SCell1" "SR2"] { facts := [cell sCell "SCell1", pendingFact bfrWord "SCell1", candidatesEvaluated "SCell1"] }
  broken := answer _ noResources [] { facts := [cell sCell "SCell1", pendingFact bfrWord "SCell1", candidatesEvaluated "SCell1"] } [triggersSr "SCell BFR" "SCell1" ""]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfrCeOrSr.watch : Watch bfrCeOrSr where read := look (answeringAll "bfrCe" fun s => causeIs "receives uplink transmission information for a new transmission" s || causeIs "has no UL-SCH resource available for a new transmission" s)

/-- When a MAC PDU is transmitted with a MAC CE for BFR that contains beam failure information of an SCell, or with an Enhanced or Truncated Enhanced BFR MAC CE that contains recovery information of a BFD-RS set, all BFRs triggered for this SCell, or for this set, are cancelled. -/
abbrev bfrCancelledBySending : Rule (Answer "bfrSent") where
  sources := [⟨"38.321", "5.17"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := bfrPending x.m x.act.about = true ∧ (carries x.act enhancedBfrInfoCe = true ∨ (carries x.act bfrInfoCe = true ∧ x.m.cellIs sCell x.act.about = true))
  demands x := x.skips (cancelsReport bfrWord x.act.about) = false
  respected := answer _ (pduSent cRnti [bfrInfoCe] "SCell1") [cancelsReport bfrWord "SCell1"] { facts := [cell sCell "SCell1", pendingFact bfrWord "SCell1"] }
  broken := answer _ (pduSent cRnti [bfrInfoCe] "SCell1") [] { facts := [cell sCell "SCell1", pendingFact bfrWord "SCell1"] } [cancelsReport bfrWord "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfrCancelledBySending.watch : Watch bfrCancelledBySending where read := look (answeringAll "bfrSent" (causeIs "transmits a MAC PDU"))

end FiveG.Mac
