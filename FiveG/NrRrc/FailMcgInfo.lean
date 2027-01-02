import FiveG.NrRrc.FailContent
import FiveG.NrRrc.InfoTransfer
import FiveG.NrRrc.ReconfPaths
import FiveG.NrRrc.ReconfLtm

/-! The MCG failure information (38.331 5.7.3b), the indirect path failure information (5.7.3c) and the failure information (5.7.5). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc)

/-! ## MCG failure information: the start -/

/-- The network can still be reached when the MCG fails: with MP, through split SRB1 and an indirect path that is not suspended; otherwise, through split SRB1 or SRB3 and an SCG that is neither suspended nor deactivated. -/
def failMcgWay : SiCase := fun x => if x.is mpConfigured then x.is failSplitSrb1 && x.isNot reestIndirectSuspended else (x.is failSplitSrb1 || x.is (established "SRB3")) && x.isNot reestScgSuspended && x.isNot reestScgDeactivated
/-- The UE starts the MCG failure information only on a radio link failure of the MCG, in RRC_CONNECTED, with AS security activated and SRB2 with a DRB or a multicast MRB set up, or SRB2 alone for IAB, with t316 configured and while T316 does not run and the MCG transmission is not suspended. In MR-DC it also needs split SRB1 or SRB3, and an SCG that is neither suspended nor deactivated; an MP remote UE needs split SRB1, and an indirect path that is not suspended. -/
abbrev failStartsMcg : Rule (RrcDeed [failInitiatesMcg]) where
  sources := [⟨"38.331", "5.7.3b.1"⟩, ⟨"38.331", "5.7.3b.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := failMcgLost (x.retag []) = true ∧ x.inState connectedState = true ∧ reestReady x = true ∧ x.is reestT316 = true ∧ x.runs t316 = false ∧ x.isNot reestMcgSuspended = true ∧ failMcgWay (x.retag []) = true
  respected := siOn (expires t310) failInitiatesMcg [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316, established "SRB3"]
  broken := siOn (expires t310) failInitiatesMcg [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failStartsMcg.watch : Watch failStartsMcg where read := rrcDeeds [failInitiatesMcg]

def failMcgStarted : SiCase := fun x => x.didEarlier failInitiatesMcg
def failForChoMcg := "CHO and CHO with candidate SCGs"
def failForCpcMcg := "CPC and subsequent CPAC"
def failForLtmL3 := "LTM cell switch based on L3 measurements, for the candidates of the MCG"
/-- Facts: PDCP duplication is configured for SRB1; its primaryPath is the direct path, or the MCG. -/
def failSrb1Duplicated := configuredWith "pdcp-Duplication for SRB1"
def failPrimary := fact "with primaryPath of SRB1 on the direct path, or on the MCG"
def failMovesPrimary : SiCase := siAll [failSplitSrb1, failPrimary]
def failSetsPrimary (path : String) : Act := { verb := "sets primaryPath of the PDCP entity of SRB1", name := path }
def failMcgStartCases : List (Act × SiCase) :=
  [(stops t310, fun x => failAbout x.deed "MCG" && reconfRuns x t310 "MCG"), (stops t312, fun x => failAbout x.deed "MCG" && reconfRuns x t312 "MCG"), (suspending "MCG transmission for all SRBs except SRB0, DRBs, multicast MRBs and BH RLC channels", siAlways), (carriesOut "reset of the MCG MAC", siAlways)] ++
  [failForChoMcg, failForCpcMcg, failForLtmL3].map (fun k => (failStopsEvaluating k, siAll [failEvaluating k])) ++ [(ltmStopsL1, siAll [ltmEvaluating "L1"]),
   (failSetsPrimary "indirect path", fun x => failMovesPrimary x && x.isNot failSrb1Duplicated && x.is mpConfigured), (failSetsPrimary "SCG", fun x => failMovesPrimary x && x.isNot failSrb1Duplicated && x.isNot mpConfigured),
   (starts t316, siAlways), (submission mcgFailureInformation, siAll [failSplitSrb1]), (submission ulInformationTransferMrdc, siNone [failSplitSrb1])]
/-- Having started the MCG failure information, the UE does each of these in its case, and not otherwise. It stops T310 and T312 of the PCell, if they run, and no timer of the SCG; suspends the MCG transmission for all SRBs except SRB0, DRBs, multicast MRBs and BH RLC channels; and resets the MCG MAC. It stops evaluating the conditions of CHO and CHO with candidate SCGs, of CPC and subsequent CPAC, and of the LTM cell switch by L3 measurements for the candidates of the MCG, if configured; if those of LTM are evaluated by L1 measurements, it asks lower layers to stop that for all candidates.
    If SRB1 is split without pdcp-Duplication, it moves the primaryPath of SRB1 from the direct path to the indirect path when MP is configured, otherwise from the MCG to the SCG. It starts T316, and submits MCGFailureInformation through SRB1 if SRB1 is split; otherwise through SRB3, in a ULInformationTransferMRDC. -/
abbrev failMcgFirst : Rule (RrcDeed (failMcgStartCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.3b.2"⟩, ⟨"38.331", "5.7.3b.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgStarted (x.retag []) = true ∧ siInCases x failMcgStartCases
  demands x := x.done = siDue x failMcgStartCases
  respected := siAfterDeeds (siOn (expires t312) (submitsNamed mcgFailureInformation) [failSplitSrb1]) [failInitiatesMcg]
  broken := siAfterDeeds (siOn (expires t312) (submitsNamed mcgFailureInformation) [established "SRB3"]) [failInitiatesMcg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgFirst.watch : Watch failMcgFirst where read := rrcDeeds (failMcgStartCases.map (·.1))

/-- The ULInformationTransferMRDC that the UE then sends has MCGFailureInformation in ul-DCCH-MessageNR. -/
abbrev failMcgEmbedded : Rule (RrcDeed [submission ulInformationTransferMrdc]) where
  sources := [⟨"38.331", "5.7.3b.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgStarted (x.retag []) = true ∧ x.done = true
  demands x := x.sent.get "ul-DCCH-MessageNR" = some mcgFailureInformation
  respected := siAfterDeeds (siOn (expires t312) (submitsRrc { name := ulInformationTransferMrdc, fields := [("ul-DCCH-MessageNR", mcgFailureInformation)] }) [established "SRB3"]) [failInitiatesMcg]
  broken := siAfterDeeds (siOn (expires t312) (submitsRrc { name := ulInformationTransferMrdc, fields := [("ul-DCCH-MessageNR", failureInformation)] }) [established "SRB3"]) [failInitiatesMcg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgEmbedded.watch : Watch failMcgEmbedded where read := rrcDeeds [submission ulInformationTransferMrdc]

/-! ## MCG failure information: the message -/

/-- The type of the failure of the MCG, by what made it fail. -/
def failMcgTypes : List (String × SiCase) := (failRlfCause "MCG").map fun (v, c) => (if v == "lbtFailure" then "lbt-Failure" else if v == "bh-rlfRecoveryFailure" then "bh-RLF" else v, c)
def failMcgMessages : List Act := [FiveG.NrIdle.kind (capCompiles { name := mcgFailureInformation }), submission mcgFailureInformation]
/-- failureType of MCGFailureInformation says what made the MCG fail: t310-Expiry; t312-Expiry; for a random access problem, beamFailureRecoveryFailure if the random access was initiated for beam failure recovery, otherwise randomAccessProblem; rlc-MaxNumRetx; lbt-Failure for a consistent uplink LBT failure; bh-RLF, for an IAB-node, for a BH RLF indication. -/
abbrev failMcgType : Rule (RrcDeed failMcgMessages) where
  sources := [⟨"38.331", "5.7.3b.3"⟩, ⟨"38.331", "5.7.3b.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgStarted (x.retag []) = true ∧ x.done = true
  demands x := failMcgTypes.all (fun (v, c) => !c (x.retag []) || (generalContent x).get "failureType" == some v) = true
  respected := siAfterDeeds (siOn (failLbt "MCG") (submitsRrc { name := mcgFailureInformation, fields := [("failureType", "lbt-Failure")] }) [failSplitSrb1]) [failInitiatesMcg]
  broken := siAfterDeeds (siOn (failLbt "MCG") (submitsRrc { name := mcgFailureInformation, fields := [("failureType", "randomAccessProblem")] }) [failSplitSrb1]) [failInitiatesMcg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgType.watch : Watch failMcgType where read := rrcDeeds failMcgMessages

def failInNeDc := generalEutraScg
/-- MCGFailureInformation has the results that are available when the MCG fails.
    In measResultFreqList, one entry for each MeasObjectNR of the MCG with results, and no other, with ssbFrequency if a linked report configuration has the rsType ssb, refFreqCSI-RS if one has csi-rs, measResultServingCell if a serving cell is associated with the object, and in measResultNeighCellListNR the best cells, the best first: those with SS/PBCH block results in the order of RSRP, otherwise of RSRQ, otherwise of SINR, then those with CSI-RS results only, in the same way.
    In measResultFreqListEUTRA and measResultFreqListUTRA-FDD, each frequency of this RAT that measConfig has the UE measure and that has results, with its best cells, the best first: for E-UTRA by RSRP, otherwise RSRQ, otherwise SINR; for UTRA-FDD by RSCP, otherwise EcN0. Each cell has the optional fields that are available.
    measResultSCG is there in NR-DC, as 5.7.3.4 says, and measResultSCG-EUTRA in NE-DC, as 36.331 5.6.13.5 says; neither in another case. -/
abbrev failMcgContent : Rule (RrcDeed failMcgMessages) where
  sources := [⟨"38.331", "5.7.3b.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgStarted (x.retag []) = true ∧ x.done = true
  demands x := failObjectsRight x (generalContent x) "MCG" failMcgPlace = true ∧ failFrequenciesRight x (generalContent x) "measResultFreqListEUTRA" [["RSRP", "RSRQ", "SINR"]] = true ∧ failFrequenciesRight x (generalContent x) "measResultFreqListUTRA-FDD" [["RSCP", "EcN0"]] = true ∧ (generalContent x).has "measResultSCG" = reconfInNrDc x ∧ (generalContent x).has "measResultSCG-EUTRA" = x.is failInNeDc ∧ (reconfInNrDc x = true → failObjectsRight x (generalContent x) "SCG" "measResultPerMOList of measResultSCG" = true)
  respected := siAfterDeeds (siOn (failLbt "MCG") (submitsRrc { name := mcgFailureInformation, fields := [("failureType", "lbt-Failure"), ("measResultSCG", present), ("measResultFreqListUTRA-FDD", "10600"), ("measResultFreqListUTRA-FDD of 10600", "4")] }) [failSplitSrb1, generalNrScg, failItem "measResultFreqListUTRA-FDD" "4" [("EcN0", 20)] [("frequency", "10600")]]) [failInitiatesMcg]
  broken := siAfterDeeds (siOn (failLbt "MCG") (submitsRrc { name := mcgFailureInformation, fields := [("measResultSCG", present)] }) [failSplitSrb1, failInNeDc]) [failInitiatesMcg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failMcgContent.watch : Watch failMcgContent where read := rrcDeeds failMcgMessages

def failMcgEmbedded_with_infoUplinkMrdc : Agree failMcgEmbedded infoUplinkMrdc := ⟨siAfterDeeds (siOn (infoMrdcToSend "NR") (submitsRrc { name := ulInformationTransferMrdc, fields := [("ul-DCCH-MessageNR", mcgFailureInformation)] }) [inRrc connectedState, established "SRB3"]) [failInitiatesMcg], by decide +kernel⟩
def failMcgType_with_failMcgContent : Agree failMcgType failMcgContent := ⟨siAfterDeeds (siOn (failLbt "MCG") (submitsRrc { name := mcgFailureInformation, fields := [("failureType", "lbt-Failure")] }) [failSplitSrb1]) [failInitiatesMcg], by decide +kernel⟩

def failT316Cases : List (Act × SiCase) := [(releaseSetsPsCellId, siAll [releaseFastRecoveryReport]), (setsValue "mcg-RecoveryFailureCause of VarRLF-Report" "t316-Expiry", siAll [releaseFastRecoveryReport]), (actsAs "5.3.7", siAlways)]
/-- When T316 expires, the UE initiates the re-establishment of 5.3.7. If it supports the RLF-Report for fast MCG recovery, and only then, it first sets in VarRLF-Report pSCellId to the global cell identity of the PSCell, or else to its physical cell identity and carrier frequency, and mcg-RecoveryFailureCause to t316-Expiry. -/
abbrev failT316Expires : Rule (RrcDeed (failT316Cases.map (·.1))) where
  sources := [⟨"38.331", "5.7.3b.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t316) = true ∧ siInCases x failT316Cases
  demands x := x.done = siDue x failT316Cases
  respected := siOn (expires t316) (setsValue "mcg-RecoveryFailureCause of VarRLF-Report" "t316-Expiry") [asSecurityOn, releaseFastRecoveryReport]
  broken := siOn (expires t316) (setsValue "mcg-RecoveryFailureCause of VarRLF-Report" "t316-Expiry") [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failT316Expires.watch : Watch failT316Expires where read := rrcDeeds (failT316Cases.map (·.1))

/-! ## Indirect path failure information -/

/-- Causes, for an MP remote UE: the PC5 link of its SL indirect path fails; upper layers ask for the release of this PC5-RRC connection; the N3C connection fails; the N3C relay UE has a radio link failure on Uu. -/
def failSlLink := meetsInRrc reestSidelinkRlf
def failSlReleased := meetsInRrc reestPc5Released
def failN3cLink := meetsInRrc "failure of the N3C connection"
def failN3cUu := meetsInRrc "Uu radio link failure of the N3C relay UE"
def failSlTold : SiCase := fun x => x.got notificationMessageSidelink && x.message.has "indicationType" && !x.message.says "indicationType" "relayUE-HO"
def failPathStarts : List (Act × SiCase) :=
  [(initiates "5.7.3c" "SL indirect path failure", fun x => x.is slIndirectPath && (x.cause == failSlLink || failSlTold x || x.cause == failSlReleased)), (initiates "5.7.3c" "N3C indirect path failure", fun x => x.is n3cIndirectPath && (x.cause == failN3cLink || x.cause == failN3cUu)),
   (pathSlFailure, pathSlFails), (pathN3cFailure, fun x => x.cause == pathN3cFails)]
def failPathUp : SiCase := siNone [reestMcgSuspended, reestIndirectSuspended]
def failPathCases : List (Act × SiCase) := failPathStarts.map fun (d, c) => (d, fun x => c x && x.is mpConfigured && failPathUp x)
/-- With MP configured, and while neither the MCG nor the indirect path transmission is suspended, the MP remote UE starts the indirect path failure information, and only then: on a failure of the SL indirect path, that is a sidelink radio link failure on the PC5 link, a NotificationMessageSidelink from the relay UE with an indicationType other than relayUE-HO, the release of the PC5-RRC connection asked by upper layers, or the failure of 5.3.5.17.2.3 to add or change this path; on a failure of the N3C indirect path, that is a failure of the N3C connection or of the Uu link of the N3C relay UE, or the failure of 5.3.5.17.3.2a to add or change this path. -/
abbrev failStartsPath : Rule (RrcDeed (failPathCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.3c.1"⟩, ⟨"38.331", "5.7.3c.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siInCases x failPathCases
  demands x := x.done = siDue x failPathCases
  respected := siOn failSlLink (initiates "5.7.3c" "SL indirect path failure") [mpConfigured, slIndirectPath]
  broken := siOn failSlLink (initiates "5.7.3c" "SL indirect path failure") [mpConfigured, slIndirectPath, reestMcgSuspended]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failStartsPath.watch : Watch failStartsPath where read := rrcDeeds (failPathCases.map (·.1))

def indirectPathFailureInformation := "IndirectPathFailureInformation"
def failSlStarted : SiCase := fun x => x.didEarlier (initiates "5.7.3c" "SL indirect path failure") || x.didEarlier pathSlFailure
def failN3cStarted : SiCase := fun x => x.didEarlier (initiates "5.7.3c" "N3C indirect path failure") || x.didEarlier pathN3cFailure
def failPathFirst : List (Act × SiCase) :=
  [(carriesOut "reset of the sidelink specific MAC of the L2 U2N relay UE", failSlStarted), (stops t421, fun x => failSlStarted x && x.runs t421), (suspending "indirect path transmission for all SRBs and DRBs", siAlways), (submission indirectPathFailureInformation, siAlways)]
/-- Having started the indirect path failure information, the UE suspends the indirect path transmission for all SRBs and DRBs and submits IndirectPathFailureInformation to lower layers. For a failure of the SL indirect path, and not for one of the N3C path, it also resets the sidelink specific MAC of the relay UE and stops T421 if it runs. -/
abbrev failPathActs : Rule (RrcDeed (failPathFirst.map (·.1))) where
  sources := [⟨"38.331", "5.7.3c.2"⟩, ⟨"38.331", "5.7.3c.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failSlStarted (x.retag []) = true ∨ failN3cStarted (x.retag []) = true) ∧ siInCases x failPathFirst
  demands x := x.done = siDue x failPathFirst
  respected := siAfterDeeds (siOn failSlLink (stops t421) [mpConfigured, slIndirectPath, timerRuns t421]) [initiates "5.7.3c" "SL indirect path failure"]
  broken := siAfterDeeds (siOn failN3cLink (stops t421) [mpConfigured, n3cIndirectPath, timerRuns t421]) [initiates "5.7.3c" "N3C indirect path failure"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failPathActs.watch : Watch failPathActs where read := rrcDeeds (failPathFirst.map (·.1))

/-- The value of failureTypeIndirectPath, by what made the path fail. The one of a NotificationMessageSidelink is that of its indicationType. -/
def failPathTypes : List (SiCase × (RrcDeed [] → Option String)) :=
  [(fun x => x.after (expires t421), failSays "t421-Expiry"), (fun x => failSlTold x && !x.message.says "indicationType" "relayUE-CellReselection", fun x => x.message.get "indicationType"), (fun x => x.cause == failSlLink, failSays "sl-Failure"), (fun x => x.cause == failSlReleased, failSays "sl-PC5-Release"),
   (fun x => x.after (pathRelayMoves x.cause.value), failSays "indirectPathAddChangeFailure"), (fun x => x.cause == failN3cLink, failSays "n3c-Failure"), (fun x => x.cause == failN3cUu, failSays "relayUE-Uu-RLF"), (fun x => x.cause == pathN3cFails, failSays "indirectPathAddChangeFailure")]
/-- Facts: the UE has a measurement result of the serving L2 U2N relay UE; has results for this measObjectRelay of MeasConfig; has information on relay UEs with a non-3GPP connection. -/
def failServingRelay := fact "with a measurement result of the serving L2 U2N Relay UE available"
def failRelayObject (id : String) : Act := { verb := "has measurement results for the measObjectRelay", name := id }
def failN3cRelays := fact "with information on N3C relay UEs available"
def failRelaysDue {l : List Act} (x : RrcDeed l) : List String := if failSlStarted (x.retag []) then (x.known.filter (·.verb == (failRelayObject "").verb)).map (·.name) else []
/-- failureTypeIndirectPath says why the path failed. For the SL path: t421-Expiry; the value of indicationType in the NotificationMessageSidelink received; sl-Failure for a sidelink radio link failure; sl-PC5-Release for a release of the PC5-RRC connection that upper layers asked; indirectPathAddChangeFailure when the relay UE of sl-IndirectPathRelayUE-Identity changed to another cell than the one of sl-IndirectPathCellIdentity during the addition or change. For the N3C path: n3c-Failure for a failure of the connection, relayUE-Uu-RLF for one of the Uu link of the relay UE, indirectPathAddChangeFailure for the failure to add or change the path. What the type is for an indicationType set to relayUE-CellReselection, the text does not say, and the rule leaves it open.
    For the SL path, and only then, the message also has sl-MeasResultServingRelay if a result of the serving relay UE is available, and in sl-MeasResultsCandRelay one entry for each measObjectRelay of MeasConfig that has results. For the N3C path, and only then, it has n3c-RelayUE-InfoList, if this information is available. -/
abbrev failPathContent : Rule (RrcDeed [submission indirectPathFailureInformation]) where
  sources := [⟨"38.331", "5.7.3c.3"⟩, ⟨"38.331", "5.7.3c.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failSlStarted (x.retag []) = true ∨ failN3cStarted (x.retag []) = true) ∧ x.done = true
  demands x := failPathTypes.all (fun (c, v) => !c (x.retag []) || x.sent.get "failureTypeIndirectPath" == v (x.retag [])) = true ∧ x.sent.has "sl-MeasResultServingRelay" = (failSlStarted (x.retag []) && x.is failServingRelay) ∧ (x.sent.all "sl-MeasResultsCandRelay").length = (failRelaysDue x).length ∧ (failRelaysDue x).all (x.sent.all "sl-MeasResultsCandRelay").contains = true ∧ x.sent.has "n3c-RelayUE-InfoList" = (!failSlStarted (x.retag []) && x.is failN3cRelays)
  respected := siAfterDeeds (siOn failSlLink (submitsRrc { name := indirectPathFailureInformation, fields := [("failureTypeIndirectPath", "sl-Failure"), ("sl-MeasResultsCandRelay", "2")] }) [mpConfigured, slIndirectPath, failRelayObject "2"]) [initiates "5.7.3c" "SL indirect path failure"]
  broken := siAfterDeeds (siOn failN3cUu (submitsRrc { name := indirectPathFailureInformation, fields := [("failureTypeIndirectPath", "n3c-Failure")] }) [mpConfigured, n3cIndirectPath]) [initiates "5.7.3c" "N3C indirect path failure"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failPathContent.watch : Watch failPathContent where read := rrcDeeds [submission indirectPathFailureInformation]

/-! ## Failure information -/

def failRlcStarted : SiCase := fun x => x.didEarlier (initiates "5.7.5" "RLC failure")
def failDapsStarted : SiCase := fun x => x.didEarlier (initiates "5.7.5" "DAPS handover failure")
def failInfoStarted : SiCase := fun x => failRlcStarted x || failDapsStarted x
/-- The RLC bearer that failed is one of the SCG. -/
def failOfScg : SiCase := fun x => failRlcStarted x && x.cause.value == "SCG"
def failInformationMessages : List Act := [FiveG.NrIdle.kind (capCompiles { name := failureInformation }), submission failureInformation]
def failRlcField (f : String) : String := f ++ " of failureInfoRLC-Bearer"
/-- Values: the identities of the RLC bearer that failed. -/
def failLcid := "logicalChannelIdentity of the failing RLC bearer"
def failGroupId := "cellGroupId of the failing RLC bearer"
def failInformationFields : List FailField := [(failRlcField "logicalChannelIdentity", failRlcStarted, failFrom failLcid), (failRlcField "cellGroupId", failRlcStarted, failFrom failGroupId), (failRlcField "failureType", failRlcStarted, failSays "rlc-failure"), ("failureType of failureInfoDAPS", failDapsStarted, failSays "daps-failure")]
def failToldHolds {l : List Act} (x : RrcDeed l) (fields : List FailField) : Bool := failHolds ({ x with sent := generalContent x } : RrcDeed l) fields
/-- FailureInformation has failureInfoRLC-Bearer if the UE reports the failure of an RLC bearer, with its logical channel identity, its cell group identity and the failureType rlc-failure; and failureInfoDAPS with the failureType daps-failure if it reports the failure of a DAPS handover. It has neither without this failure. -/
abbrev failInformationContent : Rule (RrcDeed failInformationMessages) where
  sources := [⟨"38.331", "5.7.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failInfoStarted (x.retag []) = true ∧ x.done = true
  demands x := failToldHolds x failInformationFields = true
  respected := siAfterDeeds (siWithValues (siOn (failMaxRetx "MCG") (submitsRrc { name := failureInformation, fields := [(failRlcField "logicalChannelIdentity", "4"), (failRlcField "cellGroupId", "0"), (failRlcField "failureType", "rlc-failure")] }) []) [(failLcid, "4"), (failGroupId, "0")]) [initiates "5.7.5" "RLC failure"]
  broken := siAfterDeeds (siOn (expires t304) (submitsRrc { name := failureInformation, fields := [(failRlcField "failureType", "rlc-failure")] }) [reconfDapsBearer]) [initiates "5.7.5" "DAPS handover failure"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failInformationContent.watch : Watch failInformationContent where read := rrcDeeds failInformationMessages

def failVia (way : String) : Act := { verb := "submits FailureInformation via", name := way }
def failHasSrb3 : SiCase := siAll [established "SRB3"]
def failWayCases : List (Act × SiCase) :=
  [(failVia "SRB1", fun x => !failOfScg x), (failVia "SRB3", fun x => failOfScg x && failHasSrb3 x), (failVia "E-UTRA SRB1, in a ULInformationTransferMRDC of 36.331", fun x => failOfScg x && !failHasSrb3 x && reconfInEnDc x),
   (failVia "SRB1, in a ULInformationTransferMRDC", fun x => failOfScg x && !failHasSrb3 x && !reconfInEnDc x), (submission failureInformation, fun x => !failOfScg x || failHasSrb3 x)]
/-- Having started the failure information, the UE submits FailureInformation to lower layers, by this way and by no other: SRB1, for a failure of a DAPS handover or of an RLC bearer of the MCG; for an RLC bearer of the SCG, SRB3 if it is configured, otherwise inside a ULInformationTransferMRDC: of E-UTRA, by the SRB1 of E-UTRA, in (NG)EN-DC; of NR, by SRB1, in NR-DC. -/
abbrev failInformationWay : Rule (RrcDeed (failWayCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.5.1"⟩, ⟨"38.331", "5.7.5.2"⟩, ⟨"38.331", "5.7.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failInfoStarted (x.retag []) = true ∧ siInCases x failWayCases
  demands x := x.done = siDue x failWayCases
  respected := siAfterDeeds (siOn (failMaxRetx "SCG") (failVia "SRB3") [generalNrScg, established "SRB3"]) [initiates "5.7.5" "RLC failure"]
  broken := siAfterDeeds (siOn (failMaxRetx "MCG") (failVia "SRB3") [generalNrScg, established "SRB3"]) [initiates "5.7.5" "RLC failure"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failInformationWay.watch : Watch failInformationWay where read := rrcDeeds (failWayCases.map (·.1))

/-! ## The subjects -/

/-- The MCG of a UE with split SRB1 fails, then T316 expires; that of another, with SRB3 only. -/
def failMcgInfoScenario : List Event := siCourse
  [siPlain (failLbt "MCG") [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316, failSplitSrb1, failPrimary, generalNrScg] [failInitiatesMcg, failSetsPrimary "SCG", starts t316, submitsRrc { name := mcgFailureInformation, fields := [("failureType", "lbt-Failure"), ("measResultSCG", present)] }] [stops t310] ++ siTurn (expires t316) [] failT316Cases,
   siPlain (expires t310) [inRrc connectedState, asSecurityOn, srb2Up, drbUp, reestT316, established "SRB3"] [failInitiatesMcg, starts t316, submitsRrc { name := ulInformationTransferMrdc, fields := [("ul-DCCH-MessageNR", mcgFailureInformation)] }] [failSetsPrimary "SCG"]]
def failMcgInfoSubject : Subject where
  title := "MCG failure information"
  members := [⟨failStartsMcg.watch⟩, ⟨failMcgFirst.watch⟩, ⟨failMcgEmbedded.watch⟩, ⟨failMcgType.watch⟩, ⟨failMcgContent.watch⟩, ⟨failT316Expires.watch⟩]
  scenario := failMcgInfoScenario
  together := Or.inr (by decide +kernel)

/-- The SL indirect path of an MP remote UE fails; an RLC bearer of the SCG of another UE. -/
def failPathInfoScenario : List Event := siCourse
  [siPlain failSlReleased [inRrc connectedState, asSecurityOn, mpConfigured, slIndirectPath] [initiates "5.7.3c" "SL indirect path failure", carriesOut "reset of the sidelink specific MAC of the L2 U2N relay UE", suspending "indirect path transmission for all SRBs and DRBs", submitsRrc { name := indirectPathFailureInformation, fields := [("failureTypeIndirectPath", "sl-PC5-Release")] }],
   siPlain (failMaxRetx "SCG") [inRrc connectedState, asSecurityOn, generalNrScg, established "SRB3"] [initiates "5.7.5" "RLC failure", failVia "SRB3", submitsRrc { name := failureInformation, fields := [(failRlcField "logicalChannelIdentity", "4"), (failRlcField "cellGroupId", "1"), (failRlcField "failureType", "rlc-failure")] }]]
def failPathInfoSubject : Subject where
  title := "Indirect path failure information, and failure information"
  members := [⟨failStartsPath.watch⟩, ⟨failPathActs.watch⟩, ⟨failPathContent.watch⟩, ⟨failInformationContent.watch⟩, ⟨failInformationWay.watch⟩]
  scenario := failPathInfoScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
