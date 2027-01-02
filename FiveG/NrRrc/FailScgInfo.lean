import FiveG.NrRrc.FailContent
import FiveG.NrRrc.ReconfSubmission

/-! The SCG failure information: for an SCG of NR (38.331 5.7.3) and for one of E-UTRA (5.7.3a). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc)

/-! ## When the procedure starts -/

def failBeamCause := "beam failure of the PSCell while the SCG is deactivated"
def failIntegrityCause := "integrity check failure on SRB3"
def failScgCauses := [reestRlfScg, "SCG reconfiguration with sync failure", failScgConfigError, failBeamCause, failIntegrityCause]
def failBothUp : SiCase := siNone [reestMcgSuspended, reestScgSuspended]
def failStartScgCases : List (Act × SiCase) :=
  [(initiates "5.7.3" failBeamCause, fun x => failBothUp x && x.cause == failScgBeams && x.is reestScgDeactivated), (initiates "5.7.3" failIntegrityCause, fun x => failBothUp x && x.cause == failScgIntegrity)]
/-- While neither the MCG nor the SCG transmission is suspended, the UE starts the SCG failure information when lower layers indicate a beam failure of the PSCell and the SCG is deactivated, and when those of the SCG indicate an integrity check failure on SRB3; for these two reasons, in no other case. The failures of the link, of a reconfiguration with sync and of a configuration have their rules under their own clauses. -/
abbrev failStartsScg : Rule (RrcDeed (failStartScgCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.3.1"⟩, ⟨"38.331", "5.7.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siInCases x failStartScgCases
  demands x := x.done = siDue x failStartScgCases
  respected := siOn failScgBeams (initiates "5.7.3" failBeamCause) [generalNrScg, reestScgDeactivated]
  broken := siOn failScgBeams (initiates "5.7.3" failBeamCause) [generalNrScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failStartsScg.watch : Watch failStartsScg where read := rrcDeeds (failStartScgCases.map (·.1))

/-- It starts the procedure for none of its reasons while the MCG or the SCG transmission is suspended. -/
abbrev failNotWhileSuspended : Rule (RrcDeed ((failScgCauses.map fun c => initiates "5.7.3" c))) where
  sources := [⟨"38.331", "5.7.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failBothUp (x.retag []) = false
  demands x := x.done = false
  respected := siOn (failMaxRetx "SCG") (initiates "5.7.3" reestRlfScg) [generalNrScg, reestScgSuspended] false
  broken := siOn (failMaxRetx "SCG") (initiates "5.7.3" reestRlfScg) [generalNrScg, reestScgSuspended]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failNotWhileSuspended.watch : Watch failNotWhileSuspended where read := rrcDeeds ((failScgCauses.map fun c => initiates "5.7.3" c))

/-! ## What the UE does first -/

def failScgStarted : SiCase := fun x => failScgCauses.any fun c => x.didEarlier (initiates "5.7.3" c)
def failByBeams : SiCase := fun x => x.didEarlier (initiates "5.7.3" failBeamCause)
def failForPsCell := "CPC, CPA and subsequent CPAC"
def failForChoScg := "each CHO configuration that includes condExecutionCondPSCell"
def failNrMessage := actsAs "36.331 5.6.13a"
def failScgStartCases : List (Act × SiCase) :=
  [(suspending "SCG transmission for all SRBs, DRBs and BH RLC channels", fun x => !failByBeams x), (carriesOut "reset of the SCG MAC", fun x => !failByBeams x), (stops t304, fun x => failAbout x.deed "SCG" && reconfRuns x t304 "SCG"),
   (failStopsEvaluating failForPsCell, siAll [failEvaluating failForPsCell]), (failStopsEvaluating failForChoScg, siAll [failEvaluating failForChoScg]), (failNrMessage, fun x => reconfInEnDc x), (submission scgFailureInformation, fun x => !reconfInEnDc x),
   (reconfDropsPsCellConfig "source PSCell", fun x => !reconfInEnDc x && x.is (reconfPsCellConfigOf "source PSCell"))]
/-- Having started the SCG failure information, the UE does each of these in its case, and not otherwise. Except after a beam failure of the PSCell of a deactivated SCG, it suspends the SCG transmission for all SRBs, DRBs and BH RLC channels, and resets the SCG MAC. It stops T304 of the SCG, and that of no other cell group, if it runs, and the evaluation of the execution conditions for CPC, CPA and subsequent CPAC, and for each CHO configuration that includes condExecutionCondPSCell, if configured.
    In (NG)EN-DC it starts the transmission of SCGFailureInformationNR as 36.331 5.6.13a says; otherwise it submits SCGFailureInformation to lower layers, and releases the successPSCell-Config that the source PSCell configured, if any. -/
abbrev failScgFirst : Rule (RrcDeed (failScgStartCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.3.2"⟩, ⟨"38.331", "5.7.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ siInCases x failScgStartCases
  demands x := x.done = siDue x failScgStartCases
  respected := siAfterDeeds (siOn (failMaxRetx "SCG") (submitsNamed scgFailureInformation) [generalNrScg]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failMaxRetx "SCG") (submitsNamed scgFailureInformation) [generalNrScgOfLte]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failScgFirst.watch : Watch failScgFirst where read := rrcDeeds (failScgStartCases.map (·.1))

/-! ## The message -/

def scgFailureInformationNr := "SCGFailureInformationNR"
/-- The type of the failure in SCGFailureInformation: t310-Expiry; synchReconfigFailureSCG for a reconfiguration with sync failure; randomAccessProblem for a random access problem; rlc-MaxNumRetx; srb3-IntegrityFailure; scg-ReconfigFailure for a configuration that the UE cannot comply with. Where failureType has no value of its own, it is other and failureType-v1610 says it: t312-Expiry; beamFailureRecoveryFailure, for a random access initiated for beam failure recovery; scg-lbtFailure; bh-RLF, for an IAB-node; beamFailure, with the SCG deactivated. In the other cases failureType-v1610 is absent. -/
abbrev failScgType : Rule (RrcDeed [submission scgFailureInformation]) where
  sources := [⟨"38.331", "5.7.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := failScgTypeRight x false = true
  respected := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("measResultSCG-Failure", present), ("failureType", "other"), ("failureType-v1610", "scg-lbtFailure")] }) [generalNrScg]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("failureType", "randomAccessProblem")] }) [generalNrScg]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failScgType.watch : Watch failScgType where read := rrcDeeds [submission scgFailureInformation]

/-- SCGFailureInformationNR, a message of 36.331, spells the value for a reconfiguration failure its own way: scg-reconfigFailure, where NR has scg-ReconfigFailure. -/
def failScgTypeNrRight {l : List Act} (x : RrcDeed l) : Bool := if x.didEarlier (initiates "5.7.3" failScgConfigError) then x.sent.says "failureType" "scg-reconfigFailure" && !x.sent.has "failureType-v1610" else failScgTypeRight x true
/-- The type of the failure in SCGFailureInformationNR, in (NG)EN-DC: t310-Expiry; synchReconfigFailureSCG for a reconfiguration with sync failure; randomAccessProblem for a random access problem, and then also beamFailureRecoveryFailure in failureType-v1610 if the random access was initiated for beam failure recovery; rlc-MaxNumRetx; srb3-IntegrityFailure; scg-reconfigFailure for a configuration that the UE cannot comply with.
    For four failures failureType has any value, and failureType-v1610 tells the failure: t312-Expiry; scg-lbtFailure; bh-RLF, for an IAB-node; beamFailure, with the SCG deactivated. In the other cases failureType-v1610 is absent. -/
abbrev failScgTypeNr : Rule (RrcDeed [submission scgFailureInformationNr]) where
  sources := [⟨"38.331", "5.7.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := failScgTypeNrRight x = true
  respected := siAfterDeeds (siOn (failRandomAccess "SCG") (submitsRrc { name := scgFailureInformationNr, fields := [("failureType", "randomAccessProblem"), ("failureType-v1610", "beamFailureRecoveryFailure")] }) [generalNrScgOfLte, failForBeams]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failRandomAccess "SCG") (submitsRrc { name := scgFailureInformationNr, fields := [("failureType", "randomAccessProblem")] }) [generalNrScgOfLte, failForBeams]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failScgTypeNr.watch : Watch failScgTypeNr where read := rrcDeeds [submission scgFailureInformationNr]

def failNrMessages := [scgFailureInformation, scgFailureInformationNr]
/-- Fact: location information is available, as the otherConfig of this cell group lets the UE report it. -/
def failLocation (group : String) : Act := { verb := "has location information to report as in 5.3.3.7, by the otherConfig of the", name := group }
/-- MeasResultSCG-Failure has in measResultPerMOList one entry for each MeasObjectNR of the SCG for which a measId is configured and results are available, and no other. The entry has ssbFrequency if a linked report configuration has the rsType ssb, and refFreqCSI-RS if one has csi-rs, with the values of the object; measResultServingCell if a serving cell is associated with the object; and measResultNeighCellListNR with the best cells measured until the failure.
    The best cell comes first: those with SS/PBCH block results, in the order of RSRP if there are RSRP results, otherwise of RSRQ, otherwise of SINR, then those that only have CSI-RS results, in the same way. Each cell has the optional fields that are available.
    locationInfo is there if location information is available by the otherConfig of the SCG. -/
abbrev failScgResults : Rule (RrcDeed (failNrMessages.map submission)) where
  sources := [⟨"38.331", "5.7.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := failObjectsRight x x.sent "SCG" failScgPlace = true ∧ x.sent.has "locationInfo of measResultSCG-Failure" = x.is (failLocation "SCG")
  respected := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [(failScgPlace, "1"), ("ssbFrequency of measResultPerMOList of measResultSCG-Failure of 1", "620000"), ("measResultNeighCellListNR of measResultPerMOList of measResultSCG-Failure of 1", "7"), ("measResultNeighCellListNR of measResultPerMOList of measResultSCG-Failure of 1", "5")] }) [generalNrScg, failObject "SCG" "1" [("results", "available"), ("measId", "configured"), ("ssbFrequency", "620000"), ("rsType", "ssb")], failItem failNeighbours "5" [("SS/PBCH block RSRP", 40)] [("object", "SCG 1")], failItem failNeighbours "7" [("SS/PBCH block RSRP", 60)] [("object", "SCG 1")]]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation }) [generalNrScg, failObject "SCG" "1" [("results", "available"), ("measId", "configured"), ("ssbFrequency", "620000"), ("rsType", "ssb")]]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failScgResults.watch : Watch failScgResults where read := rrcDeeds (failNrMessages.map submission)

/-- In MeasResultSCG-Failure, a UE that supports the SCG failure information for mobility robustness optimization for conditional PSCell change gives, for each neighbour cell that is a candidate PSCell in the VarConditionalReconfig of the MCG or of the SCG when the SCG fails, firstTriggeredEvent if one of its execution conditions is then fulfilled: condFirstEvent or condSecondEvent, the one fulfilled first; and timeBetweenEvents if both are. It gives them for no other cell. -/
abbrev failScgEvents : Rule (RrcDeed (failNrMessages.map submission)) where
  sources := [⟨"38.331", "5.7.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := failEventsRight x x.sent "SCG" failScgPlace = true
  respected := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [(failScgPlace, "1"), ("measResultNeighCellListNR of measResultPerMOList of measResultSCG-Failure of 1", "7"), (failEventField "firstTriggeredEvent" failScgPlace "7", "condSecondEvent")] }) [generalNrScg, failCpcMro, failObject "SCG" "1" [("results", "available"), ("measId", "configured")], failItem failNeighbours "7" [("SS/PBCH block RSRP", 60)] [("object", "SCG 1")], failPsCandidate "SCG" "7", failSecondMet.of (letters "7")]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [(failScgPlace, "1"), ("measResultNeighCellListNR of measResultPerMOList of measResultSCG-Failure of 1", "7"), (failEventField "firstTriggeredEvent" failScgPlace "7", "condSecondEvent")] }) [generalNrScg, failObject "SCG" "1" [("results", "available"), ("measId", "configured")], failPsCandidate "SCG" "7", failSecondMet.of (letters "7")]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failScgEvents.watch : Watch failScgEvents where read := rrcDeeds (failNrMessages.map submission)

def failScgResults_with_failScgEvents : Agree failScgResults failScgEvents := ⟨failScgEvents.respected, by decide +kernel⟩

/-- SCGFailureInformation has measResultSCG-Failure, set as 5.7.3.4 says, and in measResultFreqList the results of the measurement objects of the MCG, one entry for each MeasObjectNR with available results and no other, with the same fields and the same order of the cells as there: ssbFrequency, refFreqCSI-RS, measResultServingCell, measResultNeighCellListNR and the optional fields available. locationInfo is there if location information is available by the otherConfig of the MCG. -/
abbrev failMcgResults : Rule (RrcDeed [submission scgFailureInformation]) where
  sources := [⟨"38.331", "5.7.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := x.sent.has "measResultSCG-Failure" = true ∧ failObjectsRight x x.sent "MCG" failMcgPlace = true ∧ x.sent.has "locationInfo" = x.is (failLocation "MCG")
  respected := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("failureType", "other"), ("failureType-v1610", "scg-lbtFailure"), ("measResultSCG-Failure", present), (failMcgPlace, "3"), ("measResultServingCell of measResultFreqList of 3", "PCell")] }) [generalNrScg, failObject "MCG" "3" [("results", "available"), ("serving cell", "PCell")]]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("measResultSCG-Failure", present), (failMcgPlace, "3")] }) [generalNrScg, failObject "MCG" "3" [("results", "available"), ("serving cell", "PCell")]]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgResults.watch : Watch failMcgResults where read := rrcDeeds [submission scgFailureInformation]

/-- In measResultFreqList, firstTriggeredEvent and timeBetweenEvents are there as in MeasResultSCG-Failure, for a neighbour cell that is a candidate PSCell in the VarConditionalReconfig of the MCG or of the SCG, if the UE supports the SCG failure information for mobility robustness optimization for conditional PSCell change or addition, or for CHO with candidate SCGs; and, with this last support, for one that is a candidate PCell with both condExecutionCond and condExecutionCondPSCell in that of the MCG, by the conditions of condExecutionCond. They are there for no other cell. -/
abbrev failMcgEvents : Rule (RrcDeed [submission scgFailureInformation]) where
  sources := [⟨"38.331", "5.7.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := failEventsRight x x.sent "MCG" failMcgPlace = true
  respected := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("failureType", "other"), ("failureType-v1610", "scg-lbtFailure"), ("measResultSCG-Failure", present), (failMcgPlace, "3"), ("measResultNeighCellListNR of measResultFreqList of 3", "7"), (failEventField "firstTriggeredEvent" failMcgPlace "7", "condFirstEvent")] }) [generalNrScg, failScgChoMro, failObject "MCG" "3" [("results", "available")], failItem failNeighbours "7" [("SS/PBCH block RSRP", 60)] [("object", "MCG 3")], failPcCandidate "7", failFirstMet.of (letters "7")]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [(failMcgPlace, "3"), ("measResultNeighCellListNR of measResultFreqList of 3", "7"), (failEventField "firstTriggeredEvent" failMcgPlace "7", "condFirstEvent")] }) [generalNrScg, failCpacMro, failObject "MCG" "3" [("results", "available")], failItem failNeighbours "7" [("SS/PBCH block RSRP", 60)] [("object", "MCG 3")], failPcCandidate "7", failFirstMet.of (letters "7")]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgEvents.watch : Watch failMcgEvents where read := rrcDeeds [submission scgFailureInformation]

/-- cho-WithCandidateSCGInfoList has one entry for each entry of condReconfigList in the MCG VarConditionalReconfig that has both condExecutionCond and condExecutionCondPSCell, and no other. If all the events of both are fulfilled, firstFulfilledConfig is cho or cpac, the one fulfilled first, and timeBetweenFulfillment is there; if those of one only are, firstFulfilledConfig is this one and timeBetweenLastFulfillmentAndFailure is there. If one at least is fulfilled, pCellId and psCellId name the candidate PCell and PSCell of the entry, by the global cell identity and tracking area code if available, otherwise by the physical cell identity and carrier frequency. -/
abbrev failScgChoEntries : Rule (RrcDeed [submission scgFailureInformation]) where
  sources := [⟨"38.331", "5.7.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := failScgChoRight x x.sent = true
  respected := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("failureType", "other"), ("failureType-v1610", "scg-lbtFailure"), ("measResultSCG-Failure", present), (failScgChoList, "1")] }) [generalNrScg, failBothConditions.of (letters "1")]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [(failScgChoList, "1")] }) [generalNrScg, failBothConditions.of (letters "1"), failCpacMet.of (letters "1")]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failScgChoEntries.watch : Watch failScgChoEntries where read := rrcDeeds [submission scgFailureInformation]

/-! ## The PSCells of the failure -/

/-- Support of the SCG failure report for mobility robustness optimization, of the one for CPAC, of the one for subsequent CPAC. -/
def failMro := supporting "SCG failure report for mobility robustness optimization"
def failCpacReport := supporting "SCG failure report for CPAC"
def failSubsequentMro := supporting "SCG failure for mobility robustness optimization for subsequent CPAC"
def failReportsPsCells : SiCase := siAny [failMro, failCpacReport, failSubsequentMro]
/-- The access to the target PSCell failed: a reconfiguration with sync failure, or a random access problem while T304 ran. -/
def failAtAccess : SiCase := fun x => reconfScgFails x || (x.cause == failRandomAccess "SCG" && x.isNot failForBeams && reconfRuns x t304 "SCG")
/-- Facts: the last reconfiguration with sync for a PSCell change was received to enter the PSCell where the SCG failed; the failure came during, or after, a subsequent CPC execution. -/
def failEnteredPsCell := fact "having received its last PSCell change to enter the PSCell where the SCG failed"
def failDuringCpc := fact "with the SCG failure during a subsequent CPC execution"
def failAfterCpc := fact "with the SCG failure after a subsequent CPC execution"
def failByExecution : SiCase := fun x => if failAtAccess x then x.is failDuringCpc else x.is failAfterCpc && x.is failSubsequentMro
def failPsCellFields : List FailField :=
  [("perRAInfoList", fun x => failReportsPsCells x && failAtAccess x, failAny), ("failedPSCellId", failReportsPsCells, fun x => some (if failAtAccess x then "target PSCell of the failed change or addition" else "PSCell where the SCG failure was declared")), ("timeSCGFailure", failReportsPsCells, failAny),
   ("previousPSCellId", fun x => failReportsPsCells x && x.is failEnteredPsCell, fun x => some (if failByExecution x then "source PSCell of the last executed reconfiguration with sync" else "source PSCell of the last received reconfiguration with sync"))]
/-- A UE that supports the SCG failure report for mobility robustness optimization, for CPAC or for subsequent CPAC puts these fields in SCGFailureInformation, each only in its case; another UE puts none.
    If failureType is synchReconfigFailureSCG, or randomAccessProblem while T304 ran: perRAInfoList, as 5.7.10.5 says, and in failedPSCellId the target PSCell of the failed change or addition. Otherwise failedPSCellId is the PSCell where the failure was declared. In both cases, timeSCGFailure is the time from the last execution of a reconfiguration with sync of the SCG to the failure.
    previousPSCellId is there if the last PSCell change was received to enter the PSCell where the SCG failed: the source PSCell of the last executed reconfiguration with sync, if the failure came during a subsequent CPC execution in the first case, after one in the second with support of the report for subsequent CPAC; otherwise the source PSCell of the last one received. A PSCell is named by its physical cell identity and carrier frequency. -/
abbrev failPsCells : Rule (RrcDeed [submission scgFailureInformation]) where
  sources := [⟨"38.331", "5.7.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failScgStarted (x.retag []) = true ∧ x.done = true
  demands x := failHolds x failPsCellFields = true
  respected := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("failureType", "other"), ("failureType-v1610", "scg-lbtFailure"), ("measResultSCG-Failure", present), ("failedPSCellId", "PSCell where the SCG failure was declared"), ("timeSCGFailure", "12")] }) [generalNrScg, failMro]) [initiates "5.7.3" reestRlfScg]
  broken := siAfterDeeds (siOn (failLbt "SCG") (submitsRrc { name := scgFailureInformation, fields := [("failedPSCellId", "PSCell where the SCG failure was declared"), ("timeSCGFailure", "12"), ("perRAInfoList", present)] }) [generalNrScg, failMro]) [initiates "5.7.3" reestRlfScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failPsCells.watch : Watch failPsCells where read := rrcDeeds [submission scgFailureInformation]

/-! ## The SCG of E-UTRA -/

def scgFailureInformationEutra := "SCGFailureInformationEUTRA"
def failStartEutra := initiates "5.7.3a"
/-- The UE reports a failure of an SCG of E-UTRA, in the cases of 36.331 5.6.13.2, by SCGFailureInformationEUTRA, which it submits to lower layers, and only while neither the NR MCG nor the E-UTRA SCG transmission is suspended. -/
abbrev failEutraStarts : Rule (RrcDeed [failStartEutra, submission scgFailureInformationEutra]) where
  sources := [⟨"38.331", "5.7.3a.1"⟩, ⟨"38.331", "5.7.3a.2"⟩, ⟨"38.331", "5.7.3a.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = meetsInRrc "SCG failure of 36.331 5.6.13.2"
  demands x := x.done = failBothUp (x.retag [])
  respected := siOn (meetsInRrc "SCG failure of 36.331 5.6.13.2") failStartEutra [generalEutraScg]
  broken := siOn (meetsInRrc "SCG failure of 36.331 5.6.13.2") failStartEutra [generalEutraScg, reestMcgSuspended]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failEutraStarts.watch : Watch failEutraStarts where read := rrcDeeds [failStartEutra, submission scgFailureInformationEutra]

def failMrdcList := "measResultFreqListMRDC"
def failByLevel := [["RSRP", "RSRQ", "SINR"]]
/-- SCGFailureInformationEUTRA has in failureReportSCG-EUTRA the failureType of 36.331 5.6.13.4, and measResultSCG-FailureMRDC as 36.331 5.6.13.5 says; in measResultFreqListMRDC each E-UTRA frequency that measConfig has the UE measure and that has results, with the best cells measured until the failure, the best first, by RSRP if there are RSRP results on this frequency, otherwise by RSRQ, otherwise by SINR, each with the optional fields available; and locationInfo if location information is available. -/
abbrev failEutraContent : Rule (RrcDeed [submission scgFailureInformationEutra]) where
  sources := [⟨"38.331", "5.7.3a.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.sent.has "failureType of failureReportSCG-EUTRA" = true ∧ x.sent.has "measResultSCG-FailureMRDC" = true ∧ failFrequenciesRight x x.sent failMrdcList failByLevel = true ∧ x.sent.has "locationInfo" = x.is failDetailedLocation
  respected := siOn (meetsInRrc "SCG failure of 36.331 5.6.13.2") (submitsRrc { name := scgFailureInformationEutra, fields := [("failureType of failureReportSCG-EUTRA", "t313-Expiry"), ("measResultSCG-FailureMRDC", present), (failMrdcList, "1300"), ("measResultFreqListMRDC of 1300", "9")] }) [failItem failMrdcList "9" [("RSRQ", 12)] [("frequency", "1300")]]
  broken := siOn (meetsInRrc "SCG failure of 36.331 5.6.13.2") (submitsRrc { name := scgFailureInformationEutra, fields := [("failureType of failureReportSCG-EUTRA", "t313-Expiry"), ("measResultSCG-FailureMRDC", present)] }) [failItem failMrdcList "9" [("RSRQ", 12)] [("frequency", "1300")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failEutraContent.watch : Watch failEutraContent where read := rrcDeeds [submission scgFailureInformationEutra]

/-! ## The pairs -/

def failScgExample (deed : Act) : RrcDeed [submission scgFailureInformation] := siAfterDeeds (siOn (failLbt "SCG") deed [generalNrScg, failMro]) [initiates "5.7.3" reestRlfScg]
def failScgWhole : Act := submitsRrc { name := scgFailureInformation, fields := [("failureType", "other"), ("failureType-v1610", "scg-lbtFailure"), ("measResultSCG-Failure", present), ("failedPSCellId", "PSCell where the SCG failure was declared"), ("timeSCGFailure", "12")] }
def failScgType_with_failMcgResults : Agree failScgType failMcgResults := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failScgType_with_failMcgEvents : Agree failScgType failMcgEvents := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failScgType_with_failScgChoEntries : Agree failScgType failScgChoEntries := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failScgType_with_failPsCells : Agree failScgType failPsCells := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failMcgResults_with_failMcgEvents : Agree failMcgResults failMcgEvents := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failMcgResults_with_failScgChoEntries : Agree failMcgResults failScgChoEntries := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failMcgResults_with_failPsCells : Agree failMcgResults failPsCells := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failMcgEvents_with_failScgChoEntries : Agree failMcgEvents failScgChoEntries := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failMcgEvents_with_failPsCells : Agree failMcgEvents failPsCells := ⟨failScgExample failScgWhole, by decide +kernel⟩
def failScgChoEntries_with_failPsCells : Agree failScgChoEntries failPsCells := ⟨failScgExample failScgWhole, by decide +kernel⟩

/-! ## The subjects -/

/-- An SCG fails on LBT; a deactivated one by its beams, in (NG)EN-DC; one while it is suspended. -/
def failScgInfoScenario : List Event := siCourse
  [siPlain (failLbt "SCG") [inRrc connectedState, asSecurityOn, generalNrScg, failMro] [initiates "5.7.3" reestRlfScg, suspending "SCG transmission for all SRBs, DRBs and BH RLC channels", carriesOut "reset of the SCG MAC", failScgWhole] [failNrMessage],
   siPlain failScgBeams [inRrc connectedState, asSecurityOn, generalNrScgOfLte, reestScgDeactivated] [initiates "5.7.3" failBeamCause, failNrMessage, submitsRrc { name := scgFailureInformationNr, fields := [("failureType", "t310-Expiry"), ("failureType-v1610", "beamFailure")] }] [carriesOut "reset of the SCG MAC"],
   siPlain failScgIntegrity [inRrc connectedState, asSecurityOn, generalNrScg, reestMcgSuspended] [] [initiates "5.7.3" failIntegrityCause]]
def failScgInfoSubject : Subject where
  title := "SCG failure information"
  members := [⟨failStartsScg.watch⟩, ⟨failNotWhileSuspended.watch⟩, ⟨failScgFirst.watch⟩, ⟨failScgType.watch⟩, ⟨failScgTypeNr.watch⟩, ⟨failMcgResults.watch⟩, ⟨failPsCells.watch⟩]
  scenario := failScgInfoScenario
  together := Or.inr (by decide +kernel)

/-- What the messages on a failed SCG say of the measurements. -/
def failScgContentScenario : List Event := siCourse
  [siPlain (failLbt "SCG") [inRrc connectedState, asSecurityOn, generalNrScg] [initiates "5.7.3" reestRlfScg, failScgWhole],
   siPlain (meetsInRrc "SCG failure of 36.331 5.6.13.2") [inRrc connectedState, asSecurityOn, generalEutraScg] [failStartEutra, submitsRrc { name := scgFailureInformationEutra, fields := [("failureType of failureReportSCG-EUTRA", "t313-Expiry"), ("measResultSCG-FailureMRDC", present)] }]]
def failScgContentSubject : Subject where
  title := "Measurements in the SCG failure information"
  members := [⟨failScgResults.watch⟩, ⟨failScgEvents.watch⟩, ⟨failMcgEvents.watch⟩, ⟨failScgChoEntries.watch⟩, ⟨failEutraStarts.watch⟩, ⟨failEutraContent.watch⟩]
  scenario := failScgContentScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
