import FiveG.NrRrc.FailWords
import FiveG.NrRrc.Release

/-! Radio link failure (38.331 5.3.10.1 to 5.3.10.4): the supervision of the physical layer, the detection of a failure of the MCG, of the source MCG of a DAPS handover and of the SCG, and its cause. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters starts stops expires)
open FiveG.NrIdle (inRrc)

/-! ## The supervision of the link -/

/-- T304 runs, but not for the cell group of this link: where the text only says T304, whether it means this one is not clear, and the rules leave the case open. -/
def failOther304 {l : List Act} (x : RrcDeed l) (link : String) : Bool := x.runs t304 && !reconfRuns x t304 (if link == "SCG" then "SCG" else "MCG")
/-- The link is the SpCell of the indication, and the timer of the deed is its timer. -/
def failHears (indication : String → Act) (link : String) : SiCase := fun x => x.cause == indication link && failAbout x.deed link
def failDapsRunning : SiCase := fun x => x.is reconfDapsBearer && x.runs t304
def failSyncCases : List (Act × SiCase) :=
  [(starts t310, fun x => (failHears failOutOfSync failSource x && failDapsRunning x) || (["MCG", "SCG"].any (failHears failOutOfSync · x) && ![t300, t301, t304, t311, t316, t319].any x.runs)),
   (stops t310, fun x => ["MCG", "SCG", failSource].any fun c => failHears failInSync c x && reconfRuns x t310 c),
   (stops t312, fun x => ["MCG", "SCG", failSource].any fun c => failHears failInSync c x && reconfRuns x t310 c && reconfRuns x t312 c)]
/-- After N310 consecutive "out-of-sync" indications for its SpCell, the UE starts T310 for this cell, if none of T300, T301, T304, T311, T316 and T319 runs; with a DAPS bearer configured and while T304 runs, those of the source SpCell start the T310 of the source SpCell. Nothing else starts T310.
    After N311 consecutive "in-sync" indications for a SpCell whose T310 runs, it stops this T310, and the T312 of the same cell if it runs; the indications about one cell stop no timer of another. -/
abbrev failSupervision : Rule (RrcDeed (failSyncCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.1"⟩, ⟨"38.331", "5.3.10.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause.value = "SCG" ∨ x.cause.value = "MCG" → failOther304 x x.cause.value = false) ∧ (x.isDeed (starts t310) ∨ x.after (failInSync x.cause.value)) ∧ siInCases x failSyncCases
  demands x := x.done = siDue x failSyncCases
  respected := siOn (failOutOfSync "MCG") (starts t310) [inRrc connectedState]
  broken := siOn (failOutOfSync "MCG") (starts t310) [inRrc connectedState, timerRuns t316]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failSupervision.watch : Watch failSupervision where read := rrcDeeds (failSyncCases.map (·.1))

/-! ## The failure of the MCG -/

def failRlfOf (link : String) : Act := considering "radio link failure detected" link
/-- While a DAPS bearer is configured and T304 runs, only the source MCG is watched, for these failures. -/
def failSourceLost : SiCase := fun x => failDapsRunning x && (failExpires t310 failSource x || [failRandomAccess, failMaxRetx, failLbt].any fun c => x.cause == c failSource)
def failSourceCases : List (Act × SiCase) :=
  [failRlfOf failSource, suspending "transmission and reception of all DRBs and multicast MRBs in the source MCG", carriesOut "reset of MAC for the source MCG", releasing "source connection"].map fun d => (d, failSourceLost)
/-- With a DAPS bearer configured and while T304 runs, the expiry of T310 in the source SpCell, a random access problem or a consistent uplink LBT failure of the source MCG MAC, or the maximum number of retransmissions in the source MCG RLC is a radio link failure of the source MCG, and nothing else is: the UE then suspends the transmission and reception of all DRBs and multicast MRBs in the source MCG, resets MAC for it and releases the source connection. -/
abbrev failSourceRlf : Rule (RrcDeed (failSourceCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isDeed (failRlfOf failSource) ∨ x.cause.value = failSource ∨ x.cause.about = letters failSource) ∧ siInCases x failSourceCases
  demands x := x.done = siDue x failSourceCases
  respected := siOn (failMaxRetx failSource) (releasing "source connection") [inRrc connectedState, reconfDapsBearer, timerRuns t304]
  broken := siOn (failMaxRetx failSource) (releasing "source connection") [inRrc connectedState, reconfDapsBearer]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failSourceRlf.watch : Watch failSourceRlf where read := rrcDeeds (failSourceCases.map (·.1))

/-- What the UE takes for a failure of the MCG, outside a DAPS handover whose T304 runs: T310 or T312 expires in the PCell; a random access problem, while none of T300, T301, T304, T311 and T319 runs and outside SDT; the maximum number of retransmissions in RLC, outside SDT; for an IAB-node, a BH RLF indication; a consistent uplink LBT failure, while T304 does not run. -/
def failMcgLost : SiCase := fun x => !failDapsRunning x &&
  (failExpires t310 "MCG" x || failExpires t312 "MCG" x || (x.cause == failRandomAccess "MCG" && ![t300, t301, t304, t311, t319].any x.runs && x.isNot sdtOngoing) || (x.cause == failMaxRetx "MCG" && x.isNot sdtOngoing) ||
   (x.cause == failBhRlf "MCG" && x.is iabMt) || (x.cause == failLbt "MCG" && !x.runs t304))
/-- The failed RLC entity serves duplicates on SCells only: this is reported as a failure of this entity, and is no radio link failure. -/
def failOnlyRlc (link : String) : SiCase := fun x => x.cause == failMaxRetx link && x.is (failDuplicated link)
def failMcgRlf : SiCase := fun x => failMcgLost x && !failOnlyRlc "MCG" x
def failMcgUp : SiCase := fun x => failMcgRlf x && reestReady x
/-- The UE can report the failure through the SCG; through the indirect path when MP is configured. -/
def failFastRecovery : SiCase := fun x => if x.is mpConfigured then failIndirectUsable x else x.is reestT316 && x.isNot reestScgSuspended && x.isNot reestScgDeactivated && x.isNot reestPscellChanging
/-- Fact: SRB1 is configured as a split SRB. -/
def failSplitSrb1 := configuredWith "split SRB1"
/-- T316 is configured, but 5.7.3b.2 does not let the UE start the MCG failure information: T316 runs, or there is neither split SRB1 nor SRB3. What the UE then does is not clear, and the rule leaves it open. -/
def failNoWay : SiCase := fun x => x.is reestT316 && (x.runs t316 || !(x.is failSplitSrb1 || (x.isNot mpConfigured && x.is (established "SRB3"))))
def failMcgReported : SiCase := fun x => failMcgUp x && x.isNot mpConfigured && x.is releaseFastRecoveryReport && x.is reestT316
def failReports := "5.3.10.5"
def failRlfInformation := actsAs failReports "radio link failure information"
def failInitiatesMcg := initiates "5.7.3b" reestRlfMcg
def failElapsed := "elapsedTimeSCG-Failure of VarRLF-Report"
def failMcgCases : List (Act × SiCase) :=
  [(initiates "5.7.5" "RLC failure", fun x => failMcgLost x && failOnlyRlc "MCG" x), (failRlfOf "MCG", failMcgRlf), (discarding "stored segments of segmented RRC messages (5.7.6.3)", failMcgRlf),
   (goesToIdle causeOther, fun x => failMcgRlf x && x.isNot asSecurityOn), (failRlfInformation, fun x => failMcgRlf x && x.is asSecurityOn), (goesToIdle causeFailure, fun x => failMcgRlf x && x.is asSecurityOn && !reestBearersReady x),
   (failInitiatesMcg, fun x => failMcgUp x && failFastRecovery x), (actsAs "5.3.7", fun x => failMcgUp x && !failFastRecovery x),
   (setsValue "mcg-RecoveryFailureCause of VarRLF-Report" "scg-Deactivated", fun x => failMcgReported x && x.is reestScgDeactivated),
   (setsValue failElapsed "time between the SCG failure and the MCG failure", fun x => failMcgReported x && x.isNot reestScgDeactivated && x.is reestScgSuspended)]
/-- A failure of the MCG is what `failMcgLost` lists, and the UE does each of these in its case, and only then.
    The maximum number of retransmissions for a logical channel whose allowedServingCells has only SCells, while CA duplication is configured and activated for the MCG, is no radio link failure: the UE initiates 5.7.5 to report an RLC failure.
    Otherwise it considers that the radio link of the MCG has failed and discards the stored segments of RRC messages. Before AS security it goes to RRC_IDLE with the release cause 'other'. After, it stores the failure information as in 5.3.10.5; if SRB2 with a DRB or a multicast MRB, or SRB2 alone for IAB and NCR, is not set up, it goes to RRC_IDLE with 'RRC connection failure'.
    With all this set up, it initiates the MCG failure information of 5.7.3b if T316 is configured and the other way is usable: with MP, the indirect path is not suspended, and neither being added nor changed; without MP, the SCG is neither suspended nor deactivated and no PSCell is being added or changed. In any other case it initiates the re-establishment of 5.3.7.
    Without MP, with T316 configured, a UE that supports the RLF-Report for fast MCG recovery sets in this report mcg-RecoveryFailureCause to scg-Deactivated if the SCG is deactivated, and if not, but if the SCG is suspended, elapsedTimeSCG-Failure. -/
abbrev failMcg : Rule (RrcDeed (failMcgCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failNoWay (x.retag []) = false ∧ (failOther304 x "MCG" = false ∨ x.after (failMaxRetx "MCG")) ∧ (x.isDeed (failRlfOf "MCG") ∨ x.cause.value = "MCG" ∨ (x.cause.verb = (expires "").verb ∧ (x.cause.name = t310 ∨ x.cause.name = t312) ∧ failAbout x.cause "MCG")) ∧ siInCases x failMcgCases
  demands x := x.done = siDue x failMcgCases
  respected := siOn (expires t310) failInitiatesMcg [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316, failSplitSrb1]
  broken := siOn (expires t310) failInitiatesMcg [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316, failSplitSrb1, reestScgSuspended]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcg.watch : Watch failMcg where read := rrcDeeds (failMcgCases.map (·.1))

/-! ## The failure of the SCG -/

def failScgLost : SiCase := fun x => failExpires t310 "SCG" x || failExpires t312 "SCG" x || [failRandomAccess, failMaxRetx, failLbt].any (fun c => x.cause == c "SCG") || (x.cause == failBhRlf "SCG" && x.is iabMt)
def failScgRlf : SiCase := fun x => failScgLost x && !failOnlyRlc "SCG" x
/-- The SCG fails while the MCG is suspended, and T316 runs, in a UE that reports on fast MCG recovery. -/
def failScgAfterMcg : SiCase := fun x => failScgRlf x && x.is reestMcgSuspended && reconfInNrDc x && x.is releaseFastRecoveryReport && x.runs t316
def failInitiatesScg := initiates "5.7.3" reestRlfScg
def failScgCases : List (Act × SiCase) :=
  [(initiates "5.7.5" "RLC failure", fun x => failScgLost x && failOnlyRlc "SCG" x), (failRlfOf "SCG", failScgRlf), (carriesOut "end of radio link monitoring on the SCG", fun x => failScgRlf x && x.is reestScgDeactivated),
   (asksLower "stop beam failure detection on the PSCell", fun x => failScgRlf x && x.is reestScgDeactivated), (failInitiatesScg, fun x => failScgRlf x && x.isNot reestMcgSuspended),
   (setsValue failElapsed "time between the MCG failure and the SCG failure", failScgAfterMcg), (setsValue "scg-FailedAfterMCG of VarRLF-Report" "true", failScgAfterMcg),
   (actsAs "5.3.7", fun x => failScgRlf x && x.is reestMcgSuspended && reconfInNrDc x), (actsAs "36.331 5.3.7", fun x => failScgRlf x && x.is reestMcgSuspended && !reconfInNrDc x)]
/-- A failure of the SCG is the expiry of T310 or T312 in the PSCell, a random access problem or a consistent uplink LBT failure of the SCG MAC, the maximum number of retransmissions in the SCG RLC or, for an IAB-node, a BH RLF indication from the SCG. The UE then does each of these in its case, and only then.
    For a logical channel whose allowedServingCells has only SCells, while CA duplication is configured and activated for the SCG, it only initiates 5.7.5 to report an RLC failure.
    Otherwise it considers that the radio link of the SCG has failed; if the SCG is deactivated, it stops monitoring this link and has lower layers stop the beam failure detection on the PSCell. While the MCG transmission is not suspended, it initiates the SCG failure information of 5.7.3.
    While it is suspended, it initiates the re-establishment, of 5.3.7 in NR-DC and of 36.331 5.3.7 in (NG)EN-DC; in NR-DC, if it supports the RLF-Report for fast MCG recovery and T316 ran at the failure, it first sets elapsedTimeSCG-Failure and includes scg-FailedAfterMCG. -/
abbrev failScg : Rule (RrcDeed (failScgCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isDeed (failRlfOf "SCG") ∨ x.cause.value = "SCG" ∨ (x.cause.verb = (expires "").verb ∧ (x.cause.name = t310 ∨ x.cause.name = t312) ∧ failAbout x.cause "SCG")) ∧ siInCases x failScgCases
  demands x := x.done = siDue x failScgCases
  respected := siOn (failMaxRetx "SCG") failInitiatesScg [inRrc connectedState, generalNrScg]
  broken := siOn (failMaxRetx "SCG") failInitiatesScg [inRrc connectedState, generalNrScg, failDuplicated "SCG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failScg.watch : Watch failScg where read := rrcDeeds (failScgCases.map (·.1))

/-! ## What the two failures put in the report of the other -/

/-- The occasions on which the detection names the PSCell and its failure in VarRLF-Report: without MP, a failure of the MCG while the SCG is deactivated or suspended; a failure of the SCG while T316 runs. -/
def failNamesPsCell : SiCase := fun x => (failMcgReported x && (x.is reestScgDeactivated || x.is reestScgSuspended)) || failScgAfterMcg x
def failNamesScgFailure : SiCase := fun x => (failMcgReported x && x.isNot reestScgDeactivated && x.is reestScgSuspended) || failScgAfterMcg x
/-- Facts: the UE supports the RLF-Report for CHO with candidate SCGs; it was configured with condExecutionCond and condExecutionCondPSCell. 5.3.10.5 then has its own word on pSCellId. -/
def failScgChoReport := supporting "RLF-Report for CHO with candidate SCG"
def failScgChoConfigured := configuredWith "condExecutionCond and condExecutionCondPSCell"
def failScgTypeStored := "failureType of the SCG failure, as 5.7.3.5 determines it"
def failPsCellCases : List (Act × SiCase) := failNames "pSCellId of VarRLF-Report" "PSCell" failNamesPsCell ++ [(setsValue "scg-FailureCause of VarRLF-Report" failScgTypeStored, failNamesScgFailure)]
/-- A UE that supports the RLF-Report for fast MCG recovery sets in this report pSCellId to the global cell identity of the PSCell, or else to its physical cell identity and carrier frequency: when the MCG fails with T316 configured and without MP while the SCG is deactivated or suspended, and when the SCG fails in NR-DC while the MCG is suspended and T316 runs. Except with the SCG deactivated, it also sets scg-FailureCause, as 5.7.3.5 determines it. The failures of both links do so in no other case. -/
abbrev failPsCell : Rule (RrcDeed (failPsCellCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failMcgLost (x.retag []) = true ∨ failScgLost (x.retag []) = true) ∧ (x.is failScgChoReport && x.is failScgChoConfigured && !(x.is releaseFastRecoveryReport && x.is reestT316)) = false ∧ failOther304 x "MCG" = false ∧ siInCases x failPsCellCases
  demands x := x.done = siDue x failPsCellCases
  respected := siOn (failMaxRetx "MCG") (setsValue "pSCellId of VarRLF-Report" (failGlobal "PSCell")) [asSecurityOn, srb2Up, drbUp, reestT316, releaseFastRecoveryReport, reestScgSuspended, failGlobalKnown "PSCell"]
  broken := siOn (failMaxRetx "MCG") (setsValue "pSCellId of VarRLF-Report" (failGlobal "PSCell")) [asSecurityOn, srb2Up, drbUp, reestT316, releaseFastRecoveryReport, failGlobalKnown "PSCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failPsCell.watch : Watch failPsCell where read := rrcDeeds (failPsCellCases.map (·.1))

/-! ## The relays -/

/-- Fact: the UE is an L3 U2N Relay UE. -/
def failL3Relay := fact "an L3 U2N Relay UE"
def failTellsRemotes := informsUpper "trigger of PC5 unicast link release with the connected L2 U2N Remote UEs or child UEs"
/-- An L3 U2N Relay UE, an L2 U2N Relay UE in single hop or an L2 Last U2N Relay UE that detects a radio link failure either has upper layers release the PC5 links with its remote or child UEs, or sends them NotificationMessageSidelink as in 5.8.9.10. The rule objects when it did neither. -/
abbrev failRelayTells : Rule (RrcDeed [failTellsRemotes]) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgRlf (x.retag []) = true ∧ (x.is relayUe ∨ x.is failL3Relay) ∧ failOther304 x "MCG" = false ∧ x.deed = failTellsRemotes
  demands x := x.done = true ∨ x.earlier.any (·.name == notificationMessageSidelink) = true
  respected := siAfterDeeds (siOn (expires t310) failTellsRemotes [relayUe] false) [submitsNamed notificationMessageSidelink]
  broken := siOn (expires t310) failTellsRemotes [relayUe] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failRelayTells.watch : Watch failRelayTells where read := rrcDeeds [failTellsRemotes]

/-- An N3C relay UE that detects a radio link failure indicates it to the N3C remote UE over the non-3GPP connection; how is left to it. -/
abbrev failN3cRelayTells : Rule (RrcDeed [carriesOut "indication of the radio link failure to the N3C remote UE over the non-3GPP connection"]) where
  sources := [⟨"38.331", "5.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgRlf (x.retag []) = true ∧ x.is n3cRelay ∧ failOther304 x "MCG" = false
  demands x := x.done = true
  respected := siOn (expires t310) (carriesOut "indication of the radio link failure to the N3C remote UE over the non-3GPP connection") [n3cRelay]
  broken := siOn (expires t310) (carriesOut "indication of the radio link failure to the N3C remote UE over the non-3GPP connection") [n3cRelay] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failN3cRelayTells.watch : Watch failN3cRelayTells where read := rrcDeeds [carriesOut "indication of the radio link failure to the N3C remote UE over the non-3GPP connection"]

/-! ## The cause in the report -/

/-- Fact: the random access procedure under way was initiated for beam failure recovery. -/
def failForBeams := fact "in a random access procedure initiated for beam failure recovery"
/-- The value of rlf-Cause for a failure of this link, the MCG or the source MCG. -/
def failRlfCause (link : String) : List (String × SiCase) :=
  [("t310-Expiry", failExpires t310 link), ("beamFailureRecoveryFailure", fun x => x.cause == failRandomAccess link && x.is failForBeams), ("randomAccessProblem", fun x => x.cause == failRandomAccess link && x.isNot failForBeams),
   ("rlc-MaxNumRetx", fun x => x.cause == failMaxRetx link), ("lbtFailure", fun x => x.cause == failLbt link), ("bh-rlfRecoveryFailure", fun x => x.cause == failBhRlf link && x.is iabMt), ("t312-Expiry", failExpires t312 link)]
def failRlfCauseField := "rlf-Cause of VarRLF-Report"
def failCauseCases : List (Act × SiCase) := (failRlfCause "MCG").map fun (v, c) => (setsValue failRlfCauseField v, fun x => c x && x.is asSecurityOn)
/-- When the radio link of the MCG fails after AS security is activated, rlf-Cause in VarRLF-Report says what made it fail, and nothing else: t310-Expiry; for a random access problem, beamFailureRecoveryFailure if the random access was initiated for beam failure recovery, otherwise randomAccessProblem; rlc-MaxNumRetx; lbtFailure; for an IAB-MT, bh-rlfRecoveryFailure on a BH RLF indication; t312-Expiry. -/
abbrev failCause : Rule (RrcDeed (failCauseCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.4"⟩, ⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgRlf (x.retag []) = true ∧ failOther304 x "MCG" = false ∧ siInCases x failCauseCases
  demands x := x.done = siDue x failCauseCases
  respected := siOn (failRandomAccess "MCG") (setsValue failRlfCauseField "beamFailureRecoveryFailure") [asSecurityOn, failForBeams]
  broken := siOn (failRandomAccess "MCG") (setsValue failRlfCauseField "randomAccessProblem") [asSecurityOn, failForBeams]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failCause.watch : Watch failCause where read := rrcDeeds (failCauseCases.map (·.1))

/-! ## The subjects -/

/-- The MCG of one UE is supervised and recovers, that of another during a DAPS handover. -/
def failSupervisionScenario : List Event := siCourse
  [siPlay (failOutOfSync "MCG") [inRrc connectedState] [(starts t310, siAlways)] ++ siTurn (failInSync "MCG") [timerRuns t310] failSyncCases,
   siPlay (failOutOfSync failSource) [inRrc connectedState, reconfDapsBearer, timerRuns t304] [] ++ [(.deed, reconfOn (starts t310) failSource)], siPlay (failOutOfSync "MCG") [inRrc connectedState, timerRuns t316] failSyncCases]
def failSupervisionSubject : Subject where
  title := "Supervision of the physical layer"
  members := [⟨failSupervision.watch⟩]
  scenario := failSupervisionScenario
  together := Or.inr (by decide +kernel)

/-- A relay UE loses its MCG after the SCG, one without AS security and one during a DAPS handover; an N3C relay UE has its failure on duplicates only, then a real one. -/
def failMcgScenario : List Event := siCourse
  [siPlay (expires t310) [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316, failSplitSrb1, releaseFastRecoveryReport, reestScgSuspended, failGlobalKnown "PSCell", relayUe] (failMcgCases ++ failPsCellCases ++ failCauseCases ++ [(failTellsRemotes, siAlways)]),
   siPlay (failRandomAccess "MCG") [inRrc connectedState] failMcgCases, siPlay (failLbt failSource) [inRrc connectedState, asSecurityOn, reconfDapsBearer, timerRuns t304] (failSourceCases ++ failMcgCases),
   siPlay (failMaxRetx "MCG") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, mpConfigured, reestT316, failSplitSrb1, failDuplicated "MCG", n3cRelay] failMcgCases ++ siPlay (failBhRlf "MCG") [iabMt] [(carriesOut "indication of the radio link failure to the N3C remote UE over the non-3GPP connection", siAlways)]]
def failMcgSubject : Subject where
  title := "Radio link failure of the MCG"
  members := [⟨failSourceRlf.watch⟩, ⟨failMcg.watch⟩, ⟨failPsCell.watch⟩, ⟨failRelayTells.watch⟩, ⟨failN3cRelayTells.watch⟩, ⟨failCause.watch⟩]
  scenario := failMcgScenario
  together := Or.inr (by decide +kernel)

/-- The SCG of one UE fails while deactivated, that of another after its MCG; in EN-DC, an entity on SCells only. -/
def failScgScenario : List Event := siCourse
  [siPlay (reconfOn (expires t310) "SCG") [inRrc connectedState, asSecurityOn, generalNrScg, reestScgDeactivated] failScgCases, siPlay (failLbt "SCG") [inRrc connectedState, asSecurityOn, generalNrScg, reestMcgSuspended, releaseFastRecoveryReport, timerRuns t316] failScgCases,
   siPlay (failMaxRetx "SCG") [inRrc connectedState, asSecurityOn, generalNrScgOfLte, failDuplicated "SCG"] failScgCases]
def failScgSubject : Subject where
  title := "Radio link failure of the SCG"
  members := [⟨failScg.watch⟩]
  scenario := failScgScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
