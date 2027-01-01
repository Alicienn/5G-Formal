import FiveG.NrRrc.ReconfBearers

/-! The update of the keys (38.331 5.3.5.7), and the failures of a reconfiguration: a configuration that the UE cannot comply with, and the expiry of T304 or T420 (5.3.5.8). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters starts stops expires)

/-! ## The keys -/

/-- Fact: the MCG of the UE is one of E-UTRA, connected to EPC or to 5GC. -/
def reconfEutraMcg := fact "connected to E-UTRA, with EPC or with 5GC"
/-- Deed: the UE derives this key, or these two, from this. -/
def reconfDerives (key source : String) : Act := { derives key with value := source }
def reconfCipheringKeys := "KRRCenc and KUPenc"
def reconfIntegrityKeys := "KRRCint and KUPint"
def reconfScgKey := "S-KgNB"
def reconfSecondaryKey := "S-KgNB or S-KeNB"
/-- The message brings sk-Counter to a UE that uses it: in an LTM cell switch, only to one that needs a new master key. Or the execution has selected a value. -/
def reconfSkHere : SiCase := fun x => (x.message.has generalSkCounter && (x.isNot reconfByLtm || x.is reconfLtmNewKey)) || ((x.is reconfByCond || x.is reconfByLtm) && x.is reconfNewSkCounter)
def reconfByEutra : SiCase := fun x => x.is reconfEutraMcg && x.message.has generalSkCounter
def reconfByMasterField : SiCase := fun x => x.isNot reconfEutraMcg && x.message.has generalMasterKeyUpdate
def reconfByLtmKey : SiCase := fun x => x.isNot reconfEutraMcg && !x.message.has generalMasterKeyUpdate && x.is reconfByLtm && x.is reconfLtmNewKey
def reconfBySk : SiCase := fun x => x.isNot reconfEutraMcg && reconfSkHere x
def reconfWithAlgorithms : SiCase := fun x => reconfByMasterField x && x.message.has "securityAlgorithmConfig"
/-- The keys of KgNB with the algorithms in use: no algorithms received, or an LTM cell switch. -/
def reconfWithCurrent : SiCase := fun x => (reconfByMasterField x && !x.message.has "securityAlgorithmConfig") || reconfByLtmKey x
def reconfKeyUpdateCases : List (Act × SiCase) :=
  [(reconfDerives reconfScgKey "KeNB and the sk-Counter received", reconfByEutra), (reconfDerives reconfCipheringKeys "S-KgNB, as 33.401 for EN-DC or 33.501 for NGEN-DC", reconfByEutra), (reconfDerives reconfIntegrityKeys "S-KgNB, as 33.401 for EN-DC or 33.501 for NGEN-DC", reconfByEutra),
   (forwardsUpper "nas-Container", fun x => reconfByMasterField x && x.message.has "nas-Container"), (reconfDerives kgnb "KAMF", fun x => reconfByMasterField x && x.message.says "keySetChangeIndicator" "true"),
   (reconfDerives kgnb "the current KgNB or the NH, with the nextHopChainingCount received", fun x => reconfByMasterField x && !x.message.says "keySetChangeIndicator" "true"), (storing "nextHopChainingCount of masterKeyUpdate", reconfByMasterField),
   (reconfDerives reconfCipheringKeys "KgNB, for the cipheringAlgorithm of securityAlgorithmConfig", reconfWithAlgorithms), (reconfDerives reconfIntegrityKeys "KgNB, for the integrityProtAlgorithm of securityAlgorithmConfig", reconfWithAlgorithms),
   (reconfDerives reconfCipheringKeys "KgNB, for the current cipheringAlgorithm", reconfWithCurrent), (reconfDerives reconfIntegrityKeys "KgNB, for the current integrityProtAlgorithm", reconfWithCurrent),
   (reconfDerives kgnb "the current KgNB or the NH, with the NCC that lower layers indicate", reconfByLtmKey), (storing "NCC that lower layers indicate, as nextHopChainingCount", reconfByLtmKey),
   (reconfDerives reconfSecondaryKey "KgNB and the sk-Counter received or selected", reconfBySk), (reconfDerives reconfCipheringKeys "the secondary key, for the ciphering algorithms of its RadioBearerConfig", reconfBySk), (reconfDerives reconfIntegrityKeys "the secondary key, for the integrity protection algorithms of its RadioBearerConfig", reconfBySk)]
/-- When keys are updated, each only in its case, the UE derives them as 33.501 says, or 33.401 for EN-DC.
    Connected to E-UTRA, on the reception of sk-Counter: S-KgNB from KeNB and this value, and from it KRRCenc, KUPenc, KRRCint and KUPint.
    Otherwise, on masterKeyUpdate: it forwards nas-Container, if it is there, to upper layers; derives KgNB from KAMF if keySetChangeIndicator is true, else from the current KgNB or the NH with the nextHopChainingCount received; stores this count; and derives from KgNB the same four keys, for the algorithms of securityAlgorithmConfig if it is there, else for the current ones.
    Otherwise, in an LTM cell switch that requires a new master key: KgNB from the current KgNB or the NH with the NCC that lower layers indicate, which replaces nextHopChainingCount, and the four keys for the current algorithms.
    Not connected to E-UTRA, on the reception of sk-Counter, or when an execution has selected one: the secondary key from KgNB and this value, and from it the four keys, for the algorithms of the RadioBearerConfig that keyToUse associates with the secondary key. -/
abbrev reconfUpdatesKeys : Rule (RrcDeed (reconfKeyUpdateCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (reconfHeeds x = true ∨ resumeHeeds x = true ∨ x.got rrcConnectionReconfiguration) ∧ siInCases x reconfKeyUpdateCases
  demands x := x.done = siDue x reconfKeyUpdateCases
  respected := reconfAt [("masterKeyUpdate", present), ("keySetChangeIndicator", "true")] (reconfDerives kgnb "KAMF")
  broken := reconfAt [("masterKeyUpdate", present), ("keySetChangeIndicator", "true")] (reconfDerives kgnb "the current KgNB or the NH, with the nextHopChainingCount received")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfUpdatesKeys.watch : Watch reconfUpdatesKeys where read := rrcDeeds (reconfKeyUpdateCases.map (·.1))

/-! ## A configuration that the UE cannot comply with -/

/-- Facts: the UE checks a message that it received as part of ConditionalReconfiguration; or of an LTM configuration. Such a message may also be checked when it is applied. -/
def reconfAsCondPart := fact "checking an RRCReconfiguration received as part of ConditionalReconfiguration"
def reconfAsLtmPart := fact "checking an RRCReconfiguration received as part of ltm-Config or ltm-ConfigNRDC"
def reconfEnDcWay : SiCase := fun x => reconfEutraMaster x
/-- The LTM configuration counts only outside (NG)EN-DC. -/
def reconfWasPart : SiCase := fun x => x.is reconfAsCondPart || x.is reconfByCond || (!reconfEnDcWay x && (x.is reconfAsLtmPart || x.is reconfByLtm))
def reconfOnSrb3Way : SiCase := reconfWayIn [reconfSrb3, reconfInTransfer, reconfScgInTransfer, reconfEutraInTransfer]
def reconfFromOther : SiCase := reconfWayIn [reconfOtherRat]
/-- The UE cannot comply with the message; or, where the text has this case, upper layers find nas-Container invalid. What it cannot apply only because of its temporary MUSIM restriction is left out. -/
def reconfFails {l : List Act} (x : RrcDeed l) : Bool :=
  x.got rrcReconfiguration && x.isNot reconfMusim && (x.is reconfUnable || (x.is reconfNasInvalid && !reconfEnDcWay (x.retag []) && !reconfOnSrb3Way (x.retag [])))
/-- A failure on SRB1 of NR ends by the state of the security and of the bearers. -/
def reconfFailsOnSrb1 : SiCase := fun x => !reconfFromOther x && !reconfEnDcWay x && !reconfOnSrb3Way x
def reconfFailureCases : List (Act × SiCase) :=
  [(applying "again the configuration from before the detection of the failure", fun x => !reconfFromOther x && reconfWasPart x), (applying "again the configuration from before the reception of RRCReconfiguration", fun x => !reconfFromOther x && !reconfWasPart x),
   (initiates "5.7.3" "SCG reconfiguration error", fun x => reconfOnSrb3Way x && x.isNot reestMcgSuspended), (actsAs "36.331 5.3.7", fun x => reconfEnDcWay x && !(reconfOnSrb3Way x && x.isNot reestMcgSuspended)),
   (goesToIdle causeOther, fun x => reconfFailsOnSrb1 x && x.isNot asSecurityOn), (goesToIdle causeFailure, fun x => reconfFailsOnSrb1 x && x.is asSecurityOn && !reestBearersReady x),
   (actsAs "5.3.7", fun x => !reconfFromOther x && !reconfEnDcWay x && if reconfOnSrb3Way x then x.is reestMcgSuspended else reestReady x),
   (carriesOut "actions that the specification of the other RAT defines for this failure", reconfFromOther)]
/-- When a UE cannot comply with RRCReconfiguration, or with a part of it, or, for a message on SRB1 of NR or from another RAT, when upper layers find nas-Container invalid, it does each of these in its case, and only then.
    It goes on with the configuration from before the message, or, for a message that was part of ConditionalReconfiguration or, outside (NG)EN-DC, of an LTM configuration, from before it found the failure. For a message on SRB3: it initiates the SCG failure information of 5.7.3 with the SCG reconfiguration error, if the MCG transmission is not suspended, else the re-establishment, of 36.331 5.3.7 in (NG)EN-DC and of 5.3.7 in NR-DC. For a message on SRB1 in (NG)EN-DC: the re-establishment of 36.331 5.3.7.
    For another message on SRB1: it goes to RRC_IDLE with the release cause 'other' before AS security is activated; with 'RRC connection failure' when it is activated but SRB2 with a DRB or multicast MRB, or for IAB and NCR SRB2 alone, is not set up; otherwise it initiates the re-establishment of 5.3.7. For a message from another RAT: the actions that the specification of that RAT defines.
    Two cases are left open: what the UE cannot apply only because of its temporary MUSIM restriction, and, while the MCG transmission is not suspended, a message that came on SRB3 inside a DLInformationTransferMRDC. -/
abbrev reconfEndsInFailure : Rule (RrcDeed (reconfFailureCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfFails x ∧ (reconfWayIn [reconfInTransfer, reconfScgInTransfer, reconfEutraInTransfer] (x.retag []) && x.isNot reestMcgSuspended) = false ∧ siInCases x reconfFailureCases
  demands x := x.done = siDue x reconfFailureCases
  respected := reconfAt [("measConfig", present)] (actsAs "5.3.7") [asSecurityOn, srb2Up, drbUp, reconfUnable]
  broken := reconfAt [("measConfig", present)] (actsAs "5.3.7") [generalNrScg, asSecurityOn, srb2Up, drbUp, reconfUnable] (way := reconfSrb3)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfEndsInFailure.watch : Watch reconfEndsInFailure where read := rrcDeeds (reconfFailureCases.map (·.1))

/-- A UE that cannot comply with an RRCReconfiguration does not submit RRCReconfigurationComplete for it: the procedure ends with the failure. -/
abbrev reconfFailureUnanswered : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfFails x ∧ x.submits rrcReconfigurationComplete
  demands x := x.done = false
  respected := reconfAt [(generalWithSync, present)] (submitsNamed rrcReconfigurationComplete) [reconfUnable] (done := false)
  broken := reconfAt [("measConfig", present)] (submitsNamed rrcReconfigurationComplete) [asSecurityOn, reconfUnable]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfFailureUnanswered.watch : Watch reconfFailureUnanswered where read := rrcDeeds [submission rrcReconfigurationComplete]

theorem reconfFailsNotHeeds {l : List Act} (x : RrcDeed l) (h : reconfHeeds x = true) (k : reconfFails x = true) : False := by
  simp only [reconfHeeds, reconfFails, Bool.and_eq_true, Bool.or_eq_true] at h k
  cases k.2 with
  | inl u => exact x.notBoth reconfUnable u h.1.1.2
  | inr n => exact x.notBoth reconfNasInvalid n.1.1 h.1.2
theorem reconfFailureUnanswered_apart_reconfCompleteTxDc : Apart reconfFailureUnanswered reconfCompleteTxDc := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteScg : Apart reconfFailureUnanswered reconfCompleteScg := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteExecution : Apart reconfFailureUnanswered reconfCompleteExecution := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteLogs : Apart reconfFailureUnanswered reconfCompleteLogs := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h.1) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteReports : Apart reconfFailureUnanswered reconfCompleteReports := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteLogsOnlyOnSync : Apart reconfFailureUnanswered reconfCompleteLogsOnlyOnSync := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h.1) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteAppLayer : Apart reconfFailureUnanswered reconfCompleteAppLayer := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteGaps : Apart reconfFailureUnanswered reconfCompleteGaps := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteInterruption : Apart reconfFailureUnanswered reconfCompleteInterruption := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteFlightPath : Apart reconfFailureUnanswered reconfCompleteFlightPath := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h.1) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteLocations : Apart reconfFailureUnanswered reconfCompleteLocations := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h.1) k.1⟩
theorem reconfFailureUnanswered_apart_reconfCompleteApplicability : Apart reconfFailureUnanswered reconfCompleteApplicability := ⟨fun x k h => reconfFailsNotHeeds x (reconfCompletesHeeds x h) k.1⟩
theorem reconfFailureUnanswered_apart_reconfSubmitsComplete : Apart reconfFailureUnanswered reconfSubmitsComplete := ⟨fun x k h => reconfFailsNotHeeds x h.1 k.1⟩

/-! ## The expiry of T304 or T420 -/

/-- Cause: the relay of targetRelayUE-Identity changes its serving PCell before the path switch. -/
def reconfRelayMoved := meetsInRrc "change of the serving PCell of the target L2 U2N Relay UE before the path switch"
/-- Facts, when T304 or T420 expires: the UE has detected a radio link failure in the source PCell; T304 was started in a handover from another RAT; upon a cell selection made while T311 ran; in an LTM cell switch that lower layers or its execution conditions triggered. -/
def reconfSourceFailed := fact "having detected a radio link failure in the source PCell"
def reconfFromOtherRat := fact "in a handover to NR from another RAT"
def reconfT304AfterT311 := fact "with T304 started upon a cell selection made while T311 ran"
def reconfLtmTriggered := fact "in an LTM cell switch triggered by lower layers or by its execution conditions"
def reconfT304Ends (group : String) : SiCase := fun x => x.cause.verb == (expires "").verb && x.cause.name == t304 && (if group == "SCG" then x.cause.about == letters "SCG" else x.cause.about != letters "SCG")
/-- The reconfiguration with sync of the MCG, or the path switch, fails; the same while a DAPS bearer still has its source; that of the SCG fails. -/
def reconfMcgFails : SiCase := fun x => reconfT304Ends "MCG" x || x.after (expires t420) || x.after reconfRelayMoved
def reconfFallsBack : SiCase := fun x => reconfMcgFails x && x.is reconfDapsBearer && x.isNot reconfSourceFailed
def reconfLosesSource : SiCase := fun x => reconfMcgFails x && !(x.is reconfDapsBearer && x.isNot reconfSourceFailed)
def reconfScgFails : SiCase := reconfT304Ends "SCG"
def reconfDiscardsKeys := discarding "KgNB, KRRCenc, KRRCint, KUPint and KUPenc used in the target PCell"
/-- What the UE does to go on with the source PCell. -/
def reconfFallbackDeeds : List Act :=
  [carriesOut "reset of MAC and release of the MAC configuration for the target PCell", releasing "RLC entities and logical channel of each DAPS bearer for the target PCell, as 38.322 5.1.3", carriesOut "reconfiguration of the PDCP entity of each DAPS bearer, after the failure, to release DAPS, as 38.323",
   releasing "PDCP entity of each SRB for the target PCell", releasing "RLC entity and logical channel of each SRB for the target PCell, as 38.322 5.1.3", carriesOut "trigger of SDU discard in the PDCP entity of each SRB for the source PCell, as 38.323", reestablishing "RLC entity of each SRB for the source PCell",
   releasing "physical channel configuration for the target PCell", reconfDiscardsKeys, resuming "suspended SRBs in the source PCell",
   applying "again, for each bearer without DAPS, the configuration of the source PCell, with PDCP and RLC state variables, security and buffered data", applying "again the measurement configuration of the source PCell", initiates "5.7.5" "DAPS handover failure"]
/-- attemptLTM-Switch is configured and an LTM cell switch triggered by lower layers or its conditions has failed: the state variables of the SRBs stay. -/
def reconfKeepsCounts : SiCase := fun x => x.is (configuredWith "attemptLTM-Switch") && reconfT304Ends "MCG" x && x.is reconfLtmTriggered
def reconfExpiryCases : List (Act × SiCase) :=
  [reconfPreambles, reconfMsgA].map (fun c => (releasing c, fun x => (reconfMcgFails x || (reconfScgFails x && x.isNot reestMcgSuspended)) && x.is (configuredWith c))) ++ reconfFallbackDeeds.map (fun d => (d, reconfFallsBack)) ++
  [(carriesOut "configuration of the PDCP entity of each SRB for the source PCell with state variables continuation, as 38.323", fun x => reconfFallsBack x && !x.pending.has generalMasterKeyUpdate),
   (applying "again the configuration of the source PCell, except the PDCP state variables of the SRBs of the MCG", fun x => reconfLosesSource x && reconfKeepsCounts x), (applying "again the configuration of the source PCell, with the state variables and parameters of each radio bearer", fun x => reconfLosesSource x && !reconfKeepsCounts x),
   (actsAs "5.3.10.5" "handover failure information", fun x => reconfFallsBack x || (reconfLosesSource x && x.isNot reconfT304AfterT311)), (actsAs "5.3.7", fun x => reconfLosesSource x || (reconfScgFails x && x.is reestMcgSuspended && !reconfInEnDc x)),
   (initiates "5.7.3" "SCG reconfiguration with sync failure", fun x => reconfScgFails x && x.isNot reestMcgSuspended), (actsAs "36.331 5.3.7", fun x => reconfScgFails x && x.is reestMcgSuspended && reconfInEnDc x)]
/-- When T304 of the MCG or T420 expires, or the target L2 U2N Relay UE changes its serving PCell before the path switch, or when T304 of the SCG expires, the UE does each of these in its case, and only then; the expiry after a handover from another RAT has its own rule.
    For the MCG it releases the dedicated preambles and msgA PUSCH resources of rach-ConfigDedicated, if configured. If a DAPS bearer is configured and no radio link failure was detected in the source PCell, it goes on there: it resets and releases MAC for the target PCell; for each DAPS bearer releases RLC and the logical channel for the target and reconfigures PDCP to release DAPS; for each SRB, if there was no masterKeyUpdate, configures PDCP for the source with state variables continuation, and in any case releases PDCP, RLC and the logical channel for the target, has the PDCP entity for the source discard its SDUs and re-establishes RLC for the source; releases the physical channel configuration and discards the keys of the target, which the rule checks only after a masterKeyUpdate, since otherwise the target has none of its own; resumes the suspended SRBs of the source; goes back, for each other bearer, to its configuration, state, security and data of the source, and to the measurement configuration of the source; stores the handover failure information as in 5.3.10.5; and reports the DAPS handover failure as in 5.7.5.
    Otherwise it goes back to the configuration of the source PCell, but, with attemptLTM-Switch configured, after an LTM cell switch triggered by lower layers or its conditions, not for the PDCP state variables of the SRBs of the MCG; stores the handover failure information as in 5.3.10.5, unless T304 was started upon a cell selection made while T311 ran; and initiates the re-establishment of 5.3.7.
    For the SCG: while the MCG transmission is not suspended, it releases the same dedicated resources and initiates the SCG failure information of 5.7.3 with the SCG reconfiguration with sync failure; while it is suspended, it initiates the re-establishment, of 5.3.7 in NR-DC and of 36.331 5.3.7 in (NG)EN-DC. -/
abbrev reconfLosesSync : Rule (RrcDeed (reconfExpiryCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (reconfMcgFails (x.retag []) = true ∨ reconfScgFails (x.retag []) = true) ∧ x.isNot reconfFromOtherRat ∧ (FiveG.NrIdle.kind x.deed == reconfDiscardsKeys && !x.pending.has generalMasterKeyUpdate) = false ∧ siInCases x reconfExpiryCases
  demands x := x.done = siDue x reconfExpiryCases
  respected := upon (expires t304) (actsAs "5.3.7")
  broken := upon (expires t304) (actsAs "5.3.7") [reconfDapsBearer]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfLosesSync.watch : Watch reconfLosesSync where read := rrcDeeds (reconfExpiryCases.map (·.1))

/-- When T304 expires in a handover to NR from another RAT, the UE resets MAC and performs the actions that the specification of that RAT defines for this failure. -/
abbrev reconfFailsFromOtherRat : Rule (RrcDeed [macReset, carriesOut "actions that the specification of the other RAT defines for this failure"]) where
  sources := [⟨"38.331", "5.3.5.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfT304Ends "MCG" (x.retag []) = true ∧ x.is reconfFromOtherRat
  demands x := x.done = true
  respected := upon (expires t304) macReset [reconfFromOtherRat]
  broken := upon (expires t304) macReset [reconfFromOtherRat] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfFailsFromOtherRat.watch : Watch reconfFailsFromOtherRat where read := rrcDeeds [macReset, carriesOut "actions that the specification of the other RAT defines for this failure"]

/-! ## The subjects -/

/-- A UE gets a new KgNB and a new secondary key; another has an LTM cell switch with a new key; one cannot comply with a message on SRB3 in NR-DC, one with a message before security, one with a message on SRB1. -/
def reconfFailureScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("masterKeyUpdate", present), ("nas-Container", "n"), (generalSkCounter, "2")])) [asSecurityOn] [reconfKeyUpdateCases],
   reconfTurn (receivesRrc (reconfMsg [("masterCellGroup", present)])) [asSecurityOn, reconfByLtm, reconfLtmNewKey] [reconfKeyUpdateCases],
   reconfTurn (receivesRrc (reconfMsg [("secondaryCellGroup", present)]) reconfSrb3) [asSecurityOn, generalNrScg, reconfUnable] [reconfFailureCases],
   reconfTurn (receivesRrc (reconfMsg [("measConfig", present)])) [reconfUnable] [reconfFailureCases], reconfTurn (receivesRrc (reconfMsg [("masterKeyUpdate", present)])) [asSecurityOn, srb2Up, drbUp, reconfNasInvalid] [reconfFailureCases]]
def reconfFailureSubject : Subject where
  title := "Key update, and a configuration that the UE cannot comply with"
  members := [⟨reconfUpdatesKeys.watch⟩, ⟨reconfEndsInFailure.watch⟩, ⟨reconfFailureUnanswered.watch⟩]
  scenario := reconfFailureScenario
  together := Or.inr (by decide +kernel)

/-- T304 expires in a DAPS handover, in an LTM cell switch, for an SCG, and in a handover from another RAT; T420 expires in a path switch. -/
def reconfExpiryScenario : List Event := siCourse
  [reconfTurn (expires t304) [asSecurityOn, timerRuns t304, reconfDapsBearer, configuredWith reconfPreambles] [reconfExpiryCases], reconfTurn (expires t304) [asSecurityOn, timerRuns t304, configuredWith "attemptLTM-Switch", reconfLtmTriggered] [reconfExpiryCases],
   reconfTurn (reconfOn (expires t304) "SCG") [asSecurityOn, generalNrScg, reconfOn (timerRuns t304) "SCG"] [reconfExpiryCases], reconfTurn (expires t420) [asSecurityOn, timerRuns t420, remoteUe] [reconfExpiryCases],
   siPlain (expires t304) [timerRuns t304, reconfFromOtherRat] [macReset, carriesOut "actions that the specification of the other RAT defines for this failure"]]
def reconfExpirySubject : Subject where
  title := "Expiry of T304 or T420"
  members := [⟨reconfLosesSync.watch⟩, ⟨reconfFailsFromOtherRat.watch⟩]
  scenario := reconfExpiryScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
