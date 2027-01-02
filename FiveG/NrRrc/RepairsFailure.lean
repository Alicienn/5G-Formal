import FiveG.NrRrc.FailReport
import FiveG.NrRrc.FailScgInfo
import FiveG.NrRrc.FailMcgInfo

/-! What the first readings found missing on the failures of a link (38.331 5.3.10.3 to 5.3.10.5, 5.7.3a.3, 5.7.5.2): the failures of the MCG whose trigger does not depend on T304 while T304 runs for the SCG, those of a UE that has T316 but no way to report, the report of a DAPS handover whose source failed too, the type of a failure of an SCG of E-UTRA, and the start of the failure information. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc inSib1)
open FiveG.Gtpu (pack unpack)

/-! ## The MCG fails while T304 runs for the SCG -/

/-- T304 runs, but for the SCG only, outside a DAPS handover, and the trigger is one that the text lists without a word on T304: the expiry of T310 or T312 in the PCell, or a BH RLF indication. The maximum number of retransmissions is such a trigger too; `failMcg` has it. -/
def failFreeOf304 {l : List Act} (x : RrcDeed l) : Bool := failOther304 x "MCG" && x.isNot reconfDapsBearer && (failExpires t310 "MCG" (x.retag []) || failExpires t312 "MCG" (x.retag []) || x.cause == failBhRlf "MCG")

/-- While T304 runs for the SCG only, the expiry of T310 or T312 in the PCell and, for an IAB-node, a BH RLF indication from the MCG are failures of the MCG as at any other time: each deed of the table `failMcgCases` is due in its case, and only then. The UE considers that the radio link of the MCG has failed, discards the stored segments of RRC messages, goes to RRC_IDLE before AS security, and after it stores the failure information; then it goes to RRC_IDLE if its bearers are not set up, and otherwise reports the failure by 5.7.3b or re-establishes the connection.
    A UE with T316 that has no way to report is in `failMcgWithoutWay`. -/
abbrev failMcgBesideScgSync : Rule (RrcDeed (failMcgCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failNoWay (x.retag []) = false ∧ failFreeOf304 x = true ∧ siInCases x failMcgCases
  demands x := x.done = siDue x failMcgCases
  respected := siOn (expires t310) (actsAs "5.3.7") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, generalNrScg, reestPscellChanging, reconfOn (timerRuns t304) "SCG"]
  broken := siOn (expires t312) (failRlfOf "MCG") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, generalNrScg, reestPscellChanging, reconfOn (timerRuns t304) "SCG"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgBesideScgSync.watch : Watch failMcgBesideScgSync where read := rrcDeeds (failMcgCases.map (·.1))

/-! ## A UE with T316 that cannot report the failure of the MCG -/

/-- The rows of `failMcgCases` but the choice between the report of 5.7.3b and the re-establishment. -/
def failMcgBeforeChoice : List (Act × SiCase) := failMcgCases.filter fun c => c.1 != failInitiatesMcg && c.1 != actsAs "5.3.7"
/-- The trigger is judged: T304 does not run for the SCG only, or the trigger does not depend on it. -/
def failJudged {l : List Act} (x : RrcDeed l) : Bool := !failOther304 x "MCG" || x.cause == failMaxRetx "MCG" || failFreeOf304 x

/-- With T316 configured, but running already, or without split SRB1 and SRB3, a failure of the MCG has all that comes before the choice of a recovery as for any other UE, each in its case and only then: the failure of the RLC bearer reported by 5.7.5 where only that failed; otherwise the radio link of the MCG considered failed, the stored segments of RRC messages discarded, RRC_IDLE before AS security; after it, the failure information stored, and RRC_IDLE if the bearers are not set up; and what the UE puts in the report on a deactivated or suspended SCG. -/
abbrev failMcgWithoutWay : Rule (RrcDeed (failMcgBeforeChoice.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failNoWay (x.retag []) = true ∧ failMcgLost (x.retag []) = true ∧ failJudged x = true ∧ siInCases x failMcgBeforeChoice
  demands x := x.done = siDue x failMcgBeforeChoice
  respected := siOn (expires t310) failRlfInformation [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316]
  broken := siOn (expires t310) failRlfInformation [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgWithoutWay.watch : Watch failMcgWithoutWay where read := rrcDeeds (failMcgBeforeChoice.map (·.1))

/-- Such a UE, with AS security, SRB2 and a DRB or a multicast MRB set up, still tries to recover: it starts the MCG failure information of 5.7.3b or, if it does not, the re-establishment of 5.3.7. Which of the two is open, since 5.7.3b.2 has a word on it; the rule objects when it did neither. -/
abbrev failMcgStillRecovers : Rule (RrcDeed [actsAs "5.3.7"]) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failNoWay (x.retag []) = true ∧ failMcgUp (x.retag []) = true ∧ failJudged x = true
  demands x := x.done = true ∨ x.didEarlier failInitiatesMcg = true
  respected := siOn (expires t310) (actsAs "5.3.7") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316]
  broken := siOn (expires t310) (actsAs "5.3.7") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgStillRecovers.watch : Watch failMcgStillRecovers where read := rrcDeeds [actsAs "5.3.7"]

/-! ## What the report says -/

/-- When the radio link of the MCG fails after AS security is activated, while T304 runs for the SCG only, rlf-Cause in VarRLF-Report says what made it fail, as at any other time, and nothing else: t310-Expiry, t312-Expiry, rlc-MaxNumRetx or, for an IAB-MT, bh-rlfRecoveryFailure. -/
abbrev failCauseBesideScgSync : Rule (RrcDeed (failCauseCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgRlf (x.retag []) = true ∧ failOther304 x "MCG" = true ∧ x.isNot reconfDapsBearer = true ∧ siInCases x failCauseCases
  demands x := x.done = siDue x failCauseCases
  respected := siOn (expires t310) (setsValue failRlfCauseField "t310-Expiry") [asSecurityOn, generalNrScg, reconfOn (timerRuns t304) "SCG"]
  broken := siOn (expires t310) (setsValue failRlfCauseField "t310-Expiry") [asSecurityOn, generalNrScg, reconfOn (timerRuns t304) "SCG"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failCauseBesideScgSync.watch : Watch failCauseBesideScgSync where read := rrcDeeds (failCauseCases.map (·.1))

/-- After the failure of a DAPS handover whose source PCell had failed too: the information on the random access of the handover, and that on the monitoring of the last serving cell if the failure of the source came from T310 or T312. -/
def failLostSourceCases : List (Act × SiCase) :=
  [(failPut "ra-InformationCommon" "random access information of 5.7.10.5", fun x => x.is failSyncAccess),
   (failPut "ssbRLMConfigBitmap and csi-rsRLMConfigBitmap in measResultLastServCell" "radio link monitoring configuration of the last serving cell", fun x => (x.value failSourceTrigger).any ["t310-Expiry", "t312-Expiry"].contains && x.is failRlmBitmaps)]

/-- When a DAPS handover fails after a radio link failure in the source PCell, and the UE supports the RLF-Report for DAPS, VarRLF-Report has ra-InformationCommon, with what 5.7.10.5 says, if a random access was triggered for the failed reconfiguration with sync. As rlf-Cause is then the trigger of the failure of the source, the report also has the bitmaps of the radio link monitoring configuration of the last serving cell, if available, when this cause is t310-Expiry or t312-Expiry. Each is there only in its case. -/
abbrev failReportOfLostSource : Rule (RrcDeed (failLostSourceCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failHofDaps (x.retag []) = true ∧ x.is reconfSourceFailed = true ∧ siInCases x failLostSourceCases
  demands x := x.done = siDue x failLostSourceCases
  respected := siAfterDeeds (siOn (expires t304) (failPut "ra-InformationCommon" "random access information of 5.7.10.5") [failDapsReport, reconfDapsBearer, reconfSourceFailed, failSyncAccess]) [failHofInformation]
  broken := siAfterDeeds (siWithValues (siOn (expires t304) (failPut "ssbRLMConfigBitmap and csi-rsRLMConfigBitmap in measResultLastServCell" "radio link monitoring configuration of the last serving cell") [failDapsReport, reconfDapsBearer, reconfSourceFailed, failRlmBitmaps] false) [(failSourceTrigger, "t310-Expiry")]) [failHofInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportOfLostSource.watch : Watch failReportOfLostSource where read := rrcDeeds (failLostSourceCases.map (·.1))

/-! ## The type of a failure of an SCG of E-UTRA -/

/-- Fact: the SCG of E-UTRA failed because of this. -/
def failLteBecause (what : String) : Act := { verb := "has an SCG of E-UTRA that failed because of", name := what }
/-- The causes, in the order in which the text looks for them, each with its failureType.
From: 36.331 5.6.13.4 -/
def failLteTypes : List (String × String) :=
  [("expiry of T313", "t313-Expiry"), ("random access problem in the SCG MAC", "randomAccessProblem"), ("maximum number of retransmissions in the SCG RLC", "rlc-MaxNumRetx"), ("SCG change failure", "scg-ChangeFailure")]
def failLteType {l : List Act} (x : RrcDeed l) : Option String := (failLteTypes.find? fun r => x.is (failLteBecause r.1)).map (·.2)

/-- In SCGFailureInformationEUTRA, failureType says why the SCG failed, as 36.331 5.6.13.4 has it: t313-Expiry on the expiry of T313; randomAccessProblem when the SCG MAC indicated such a problem; rlc-MaxNumRetx when the SCG RLC reached its maximum number of retransmissions; scg-ChangeFailure when the change of the SCG failed. -/
abbrev failEutraTypeTold : Rule (RrcDeed [submission scgFailureInformationEutra]) where
  sources := [⟨"38.331", "5.7.3a.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ (failLteType x).isSome = true
  demands x := x.sent.get "failureType of failureReportSCG-EUTRA" = failLteType x
  respected := siOn (meetsInRrc "SCG failure of 36.331 5.6.13.2") (submitsRrc { name := scgFailureInformationEutra, fields := [("failureType of failureReportSCG-EUTRA", "rlc-MaxNumRetx"), ("measResultSCG-FailureMRDC", present)] }) [generalEutraScg, failLteBecause "maximum number of retransmissions in the SCG RLC"]
  broken := siOn (meetsInRrc "SCG failure of 36.331 5.6.13.2") (submitsRrc { name := scgFailureInformationEutra, fields := [("failureType of failureReportSCG-EUTRA", "t313-Expiry"), ("measResultSCG-FailureMRDC", present)] }) [generalEutraScg, failLteBecause "SCG change failure"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failEutraTypeTold.watch : Watch failEutraTypeTold where read := rrcDeeds [submission scgFailureInformationEutra]

/-! ## The start of the failure information -/

/-- The two failures that the UE reports by 5.7.5: of an RLC bearer that only serves SCells with duplicates, in either cell group; of a DAPS handover whose source PCell still works. -/
def failInformationStarts : List (Act × SiCase) :=
  [(initiates "5.7.5" "RLC failure", fun x => (failMcgLost x && failOnlyRlc "MCG" x) || (failScgLost x && failOnlyRlc "SCG" x)), (initiates "5.7.5" "DAPS handover failure", fun x => reconfFallsBack x && x.isNot reconfFromOtherRat)]

/-- The UE starts the failure information procedure when it detects the failure of an RLC bearer in the sense of 5.3.10.3, in the MCG or in the SCG, and when it detects the failure of a DAPS handover in the sense of 5.3.5.8.3. -/
abbrev failInformationBegins : Rule (RrcDeed (failInformationStarts.map (·.1))) where
  sources := [⟨"38.331", "5.7.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siDue x failInformationStarts = true
  demands x := x.done = true
  respected := siOn (failMaxRetx "SCG") (initiates "5.7.5" "RLC failure") [inRrc connectedState, generalNrScg, failDuplicated "SCG"]
  broken := siOn (expires t304) (initiates "5.7.5" "DAPS handover failure") [inRrc connectedState, reconfDapsBearer] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failInformationBegins.watch : Watch failInformationBegins where read := rrcDeeds (failInformationStarts.map (·.1))

/-- The MCG of one UE fails while its PSCell changes; that of another, with T316 but without SRB3; the DAPS handover of a third fails after its source. -/
def failRepairScenario : List Event := siCourse
  [siPlay (expires t310) [inRrc connectedState, asSecurityOn, srb2Up, drbUp, generalNrScg, reestPscellChanging, reconfOn (timerRuns t304) "SCG"] (failMcgCases ++ failCauseCases),
   siPlay (expires t310) [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316] (failMcgBeforeChoice ++ [(actsAs "5.3.7", siAlways)]),
   siPlay (expires t304) [inRrc connectedState, asSecurityOn, srb2Up, drbUp, failDapsReport, reconfDapsBearer, reconfSourceFailed, failSyncAccess, failRlmBitmaps] failLostSourceCases [(failSourceTrigger, "t310-Expiry")] [failHofInformation]]
def failRepairSubject : Subject where
  title := "Failures of the MCG beside an SCG in change, and without a way to report"
  members := [⟨failMcgBesideScgSync.watch⟩, ⟨failMcgWithoutWay.watch⟩, ⟨failMcgStillRecovers.watch⟩, ⟨failCauseBesideScgSync.watch⟩, ⟨failReportOfLostSource.watch⟩]
  scenario := failRepairScenario
  together := Or.inr (by decide +kernel)

/-- The SCG of E-UTRA of one UE fails; an RLC bearer of another; the DAPS handover of a third. -/
def failRepairInformationScenario : List Event := siCourse
  [siPlain (meetsInRrc "SCG failure of 36.331 5.6.13.2") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, generalEutraScg, failLteBecause "expiry of T313"] [submitsRrc { name := scgFailureInformationEutra, fields := [("failureType of failureReportSCG-EUTRA", "t313-Expiry"), ("measResultSCG-FailureMRDC", present)] }],
   siPlay (failMaxRetx "SCG") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, generalNrScg, failDuplicated "SCG"] failInformationStarts,
   siPlay (expires t304) [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reconfDapsBearer] failInformationStarts]
def failRepairInformationSubject : Subject where
  title := "Type of a failure of an SCG of E-UTRA, and start of the failure information"
  members := [⟨failEutraTypeTold.watch⟩, ⟨failInformationBegins.watch⟩]
  scenario := failRepairInformationScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
