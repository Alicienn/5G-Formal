import FiveG.NrRrc.ReconfSubmission

/-! What the UE does once a reconfiguration with sync is completed (38.331 5.3.5.3). The cause names the cell group; the facts of the execution, `reconfByCond` and the like, still hold. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.NrIdle (inSib1)

def reconfMcg : SiCase := fun x => x.cause.value == "MCG"
/-- The RACH-less handover or the LTM cell switch is completed. -/
def reconfWithoutAccess : SiCase := fun x => x.after reconfRachLessDone || x.after (reconfSwitchDone x.cause.value)

/-! ## Timers, resources and configuration -/

def reconfPreambles := "dedicated preambles of rach-ConfigDedicated in reconfigurationWithSync"
def reconfMsgA := "dedicated msgA PUSCH resources of rach-ConfigDedicated in reconfigurationWithSync"
def reconfLtmScheduling := "scheduling request configuration and resources of ltm-SchedulingRequestInfo in reconfigurationWithSync"
def reconfCgRrc := configuredWith "cg-RRC-Configuration"
def reconfDropsSource := releasing "all radio resources of the source, with the RLC entities and the MAC configuration"
def reconfDropsDirect := releasing "radio resources of the direct path, with the RLC entities and the MAC configuration"
def reconfResetsSourceMac := carriesOut "reset of the MAC used in the source cell"
/-- Facts: the configuration received has parts that the UE can apply without knowing the SFN of the target SpCell; it has parts that it cannot; the UE knows that SFN. Cause: after the completion, the UE acquires the SFN of the target SpCell of this cell group. -/
def reconfHasEarlyParts := fact "with CSI reporting, scheduling request or SRS configuration that does not require the SFN of the target SpCell"
def reconfHasSfnParts := fact "with measurement or radio resource configuration that requires the SFN of the target SpCell"
def reconfSfnKnown := fact "knowing the SFN of the target SpCell"
def reconfSfnAcquired (group : String) : Act := toldByLower "acquisition of the SFN of the target SpCell, after the completion of the reconfiguration with sync" group
def reconfAppliesEarlyParts := applying "parts of the CSI reporting, scheduling request and SRS configuration that do not require the SFN of the target SpCell"
def reconfAppliesSfnParts := applying "parts of the measurement and radio resource configuration that require the SFN of the target SpCell"
def reconfSwitchesUplink := carriesOut "request to the PDCP entity of uplink data switching for each DAPS bearer, as 38.323"
/-- Fact: the active downlink BWP of the target SpCell of the MCG, which firstActiveDownlinkBWP-Id gives, has the common search space of searchSpaceSIB1. -/
def reconfSib1Space := fact "with searchSpaceSIB1 in the first active downlink BWP of the target SpCell of the MCG"
def reconfDoneCases : List (Act × SiCase) :=
  [(stops t304, fun x => reconfTimerGroup x == x.cause.value && reconfRuns x t304 x.cause.value), (stops t310, fun x => reconfTimerGroup x == x.cause.value && reconfRuns x t310 x.cause.value)] ++
  [reconfPreambles, reconfMsgA, reconfLtmScheduling].map (fun c => (releasing c, fun x => reconfWithoutAccess x && x.is (configuredWith c))) ++
  [(stops t420, fun x => x.pending.has reconfPathSwitch && !x.pending.has reconfMaintain && x.runs t420), (reconfDropsSource, fun x => x.pending.has reconfPathSwitch && !x.pending.has reconfMaintain),
   (reconfDropsDirect, fun x => x.pending.has reconfPathSwitch && x.pending.has reconfMaintain), (reconfResetsSourceMac, fun x => x.pending.has reconfPathSwitch), (releasing "uplink grant configured for the RACH-less handover", fun x => x.pending.has reconfRachLess && x.is reconfCgRrc),
   (reconfAppliesEarlyParts, siAll [reconfHasEarlyParts]), (reconfSwitchesUplink, siAll [reconfDapsBearer]), (stops t390, fun x => reconfMcg x && x.runs t390), (alleviationActions, fun x => reconfMcg x && x.runs t390), (stops t350, fun x => reconfMcg x && x.runs t350),
   (siAcquires inSib1, fun x => reconfMcg x && !x.pending.has "dedicatedSIB1-Delivery" && x.is reconfSib1Space)]

/-- A reconfiguration with sync is completed for a cell group when MAC completes its Random Access, when lower layers say that its LTM cell switch is executed, for the MCG also when they say so of a handover with rach-LessHO, or when PC5 RLC acknowledges RRCReconfigurationComplete after a message with sl-PathSwitchConfig. The UE then does each of these in its case, and only then.
    It stops T304 of this cell group, and T310 of its source SpCell, if they run, but not those of the other cell group. After a RACH-less handover or an LTM cell switch it releases what reconfigurationWithSync gave of dedicated preambles, dedicated msgA PUSCH resources and ltm-SchedulingRequestInfo.
    With sl-PathSwitchConfig it resets the MAC of the source cell, and, without sl-IndirectPathMaintain, stops T420 and releases all radio resources of the source, or, with that field, releases those of the direct path. With rach-LessHO and cg-RRC-Configuration it releases the uplink grant of that handover. It applies the parts of the CSI reporting, scheduling request and SRS configuration that do not need the SFN of the target SpCell, and requests the switching of uplink data for each DAPS bearer.
    For the MCG: if T390 runs, it stops T390 for all access categories and performs the alleviation of 5.3.14.4; if T350 runs, it stops T350; if the message had no dedicatedSIB1-Delivery and the first active downlink BWP of the target SpCell has searchSpaceSIB1, it acquires SIB1; a UE that cannot do so without disrupting its unicast or multicast reception is free. -/
abbrev reconfCompletesSync : Rule (RrcDeed (reconfDoneCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfSynced x ∧ (x.deed ≠ siAcquires inSib1 ∨ x.isNot siWouldDisturb) ∧ siInCases x reconfDoneCases
  demands x := x.done = siDue x reconfDoneCases
  respected := reconfDoneAt (reconfAccessDone "MCG") [(generalWithSync, present)] (stops t304) [timerRuns t304]
  broken := reconfDoneAt (reconfAccessDone "SCG") [] (reconfOn (stops t304) "SCG") [reconfOn (timerRuns t304) "SCG"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCompletesSync.watch : Watch reconfCompletesSync where read := rrcDeeds (reconfDoneCases.map (·.1))

/-- The UE applies the parts of the measurement and radio resource configuration that need the SFN of the target SpCell, such as measurement gaps or periodic CQI reporting, once the reconfiguration with sync is completed and it knows this SFN: on the completion if it knows it already, else when it acquires it, and not before. -/
abbrev reconfWaitsForSfn : Rule (RrcDeed [reconfAppliesSfnParts]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is reconfHasSfnParts ∧ (reconfSynced x = true ∨ x.after (reconfSfnAcquired x.cause.value))
  demands x := x.done = (x.is reconfSfnKnown || x.after (reconfSfnAcquired x.cause.value))
  respected := reconfDoneAt (reconfSfnAcquired "MCG") [] reconfAppliesSfnParts [reconfHasSfnParts]
  broken := reconfDoneAt (reconfAccessDone "MCG") [] reconfAppliesSfnParts [reconfHasSfnParts]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfWaitsForSfn.watch : Watch reconfWaitsForSfn where read := rrcDeeds [reconfAppliesSfnParts]

/-- Fact: the UE is acquiring SIB1 of the target SpCell of the MCG because a reconfiguration with sync is completed. -/
def reconfTakesSib1 := fact "acquiring SIB1 of the target SpCell after a reconfiguration with sync"
/-- When it has acquired SIB1 of the target SpCell after a reconfiguration with sync, the UE performs the actions of 5.2.2.4.2. -/
abbrev reconfUsesSib1 : Rule (RrcDeed [actsAs "5.2.2.4.2"]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ x.is reconfTakesSib1
  demands x := x.done = true
  respected := siOn (siAcquired inSib1) (actsAs "5.2.2.4.2") [reconfTakesSib1]
  broken := siOn (siAcquired inSib1) (actsAs "5.2.2.4.2") [reconfTakesSib1] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfUsesSib1.watch : Watch reconfUsesSib1 where read := rrcDeeds [actsAs "5.2.2.4.2"]

/-! ## Conditional configurations and their measurements

A `measId` is named with its cell group, as in "MCG 3", and so are the objects and report configurations that it links. -/

/-- Facts: the message applied is in an entry, with subsequentCondReconfig, of the VarConditionalReconfig of this cell group; the condReconfigList of this cell group has this condReconfigId, and condExecutionCondToAddModList of that subsequentCondReconfig has an entry for it, with the execution condition. -/
def reconfSubsequentEntry (group : String) : Act := { verb := "applies a message of an entry with subsequentCondReconfig in VarConditionalReconfig", name := group }
def reconfSubsequentCond (group id : String) : Act := { verb := "has in condExecutionCondToAddModList a condition for the entry of condReconfigList", name := group, value := id }
/-- Deeds: in the entry of condReconfigList, the UE stores the condition of the entry that matches it: for the MCG, subsequentCondExecutionCondSCG in condExecutionCondSCG; for the SCG, subsequentCondExecutionCond in condExecutionCond. -/
def reconfStoresCond (group : String) : Act := storing (if group == "MCG" then "subsequentCondExecutionCondSCG as condExecutionCondSCG of the entry of condReconfigList" else "subsequentCondExecutionCond as condExecutionCond of the entry of condReconfigList")
def reconfDropsEutraEntries := discarding "entries of VarConditionalReconfiguration of 36.331"
/-- Facts: VarMeasConfig has this measId, which links this report configuration and this measurement object; the report configuration has the reportType condTriggerConfig; the measId is still needed, because condExecutionCond or condExecutionCondSCG of an entry with subsequentCondReconfig, or LTM-ExecutionCondition of an entry of VarLTM-ExecutionConditionList, has it. -/
def reconfMeasId (id report object : String) : Act := ({ verb := "has in VarMeasConfig the measId", name := id, value := report } : Act).of (letters object)
def reconfCondReport (report : String) : Act := { verb := "has with reportType condTriggerConfig the reportConfig", name := report }
def reconfStillNeeded (id : String) : Act := { verb := "has in an execution condition that it keeps the measId", name := id }
def reconfMeasIds {l : List Act} (x : RrcDeed l) : List Act := x.known.filter fun a => a.verb == (reconfMeasId "" "" "").verb
/-- Some measId of these links a report configuration of the type condTriggerConfig, and none is still needed. -/
def reconfUnneeded {l : List Act} (x : RrcDeed l) (ids : List Act) : Bool := ids.any (fun a => x.is (reconfCondReport a.value)) && ids.all fun a => x.isNot (reconfStillNeeded a.name)
def reconfDropsReport := discarding "entry of reportConfigList in VarMeasConfig"
def reconfDropsObject := discarding "entry of measObjectList in VarMeasConfig"
def reconfDropsMeasId := discarding "entry of measIdList in VarMeasConfig"
def reconfCondConfigured := fact "configured with CPA, CPC or subsequent CPAC"
/-- The completion after which the UE cleans its conditional configurations. -/
def reconfCleans : SiCase := fun x => reconfMcg x || x.is reconfCondConfigured
def reconfCondCases : List (Act × SiCase) :=
  ["MCG", "SCG"].map (fun g => (reconfStoresCond g, fun x => x.is reconfByCond && x.is (reconfSubsequentEntry g) && x.is (reconfSubsequentCond g (reconfItem x)))) ++
  [(reconfDropsCondEntries, reconfCleans), (reconfDropsEutraEntries, fun x => reconfCleans x && x.is (hasInfoIn "VarConditionalReconfiguration of 36.331")),
   (reconfDropsReport, fun x => reconfCleans x && reconfUnneeded x ((reconfMeasIds x).filter (·.value == reconfItem x))), (reconfDropsMeasId, fun x => reconfCleans x && reconfUnneeded x ((reconfMeasIds x).filter (·.name == reconfItem x))),
   (reconfDropsObject, fun x => reconfCleans x && let ids := (reconfMeasIds x).filter (·.about == x.deed.about); reconfUnneeded x ids && ids.all fun a => x.is (reconfCondReport a.value))]

/-- When a reconfiguration with sync is completed and the message was applied because a conditional reconfiguration was executed, from an entry with subsequentCondReconfig, the UE stores in each entry of condReconfigList the execution condition that condExecutionCondToAddModList has for its condReconfigId: subsequentCondExecutionCondSCG as condExecutionCondSCG for an entry of the MCG, subsequentCondExecutionCond as condExecutionCond for one of the SCG.
    When the sync was of the MCG, or of the SCG with CPA, CPC or subsequent CPAC configured, and only then, it removes the entries of both condReconfigList but those with subsequentCondReconfig, and all those of VarConditionalReconfiguration of 36.331. For the measIds of both cell groups whose reportConfig has the reportType condTriggerConfig, it removes the measId, the reportConfig, and the measurement object if it goes only with such report configurations; but it keeps each of them that belongs to a measId which the conditions of an entry with subsequentCondReconfig, or of an entry of VarLTM-ExecutionConditionList, still use. -/
abbrev reconfCleansConditions : Rule (RrcDeed (reconfCondCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfSynced x ∧ siInCases x reconfCondCases
  demands x := x.done = siDue x reconfCondCases
  respected := reconfDoneAt (reconfAccessDone "MCG") [] (reconfOn reconfDropsMeasId "MCG 3") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfCondReport "MCG 1"]
  broken := reconfDoneAt (reconfAccessDone "MCG") [] (reconfOn reconfDropsObject "MCG 2") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfCondReport "MCG 1", reconfMeasId "MCG 4" "MCG 5" "MCG 2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCleansConditions.watch : Watch reconfCleansConditions where read := rrcDeeds (reconfCondCases.map (·.1))

/-! ## What the UE sends again -/

/-- Facts on UE assistance information, for a cell group: the UE initiated its transmission during the last second; it has done so since it was configured to; it is still, or is, configured to provide it. -/
def reconfAssistLately (group : String) : Act := { verb := "initiated UEAssistanceInformation during the last second", name := group }
def reconfAssistSince (group : String) : Act := { verb := "initiated UEAssistanceInformation since it was configured to", name := group }
def reconfAssists (group : String) : Act := { verb := "is configured to provide the UE assistance information concerned", name := group }
def reconfProhibitTimer := "prohibit timer of the UE assistance information concerned"
def reconfLeaveTimer := "leave without response timer"
def reconfWaitTimer := "wait timer of musim-CapabilityRestrictionConfig"
/-- The timers that start again, each with the source of its value. -/
def reconfAssistTimers : List (String × String) := [(reconfProhibitTimer, "value in the corresponding configuration"), (reconfLeaveTimer, "value in musim-LeaveAssistanceConfig"), (reconfWaitTimer, "value in musim-CapabilityRestrictionConfig")]
def reconfAssistCase : SiCase := fun x =>
  let g := x.cause.value
  x.is (reconfAssists g) && (x.is (reconfAssistLately g) || ((x.is reconfByCond || x.is reconfByLtm) && x.is (reconfAssistSince g)))
/-- Facts on SidelinkUEInformationNR: the UE, in the last second before the message, initiated one that said a change relevant in the target PCell; it has initiated one since it was configured to; it is capable of NR sidelink communication or discovery. -/
def reconfSlLately := fact "having initiated, during the second before the RRCReconfiguration, a SidelinkUEInformationNR on a change relevant in the target PCell"
def reconfSlSince := fact "having initiated a SidelinkUEInformationNR since it was configured to"
def reconfSlCapable := fact "capable of NR sidelink communication or discovery"
def reconfTargetSib (sib : String) : Act := { verb := "has its target PCell provide", name := sib }
/-- Facts on application layer reports: one for this SRB is not confirmed by lower layers as transmitted, not even one of its segments; RRC segmentation was used for it; the field for the reporting SRB allows segmentation. -/
def reconfUnconfirmed (srb : String) : Act := { verb := "has an unconfirmed application layer measurement report", name := srb }
def reconfSegmented := fact "having used RRC segmentation for MeasurementReportAppLayer"
def reconfMaySegment := fact "allowed RRC segmentation by rrc-SegAllowedSRB4 or rrc-SegAllowedSRB5 for the reporting SRB"
def reconfUnconfirmedCase : SiCase := fun x => x.is (reconfUnconfirmed (if x.cause.value == "MCG" then "SRB4" else "SRB5"))
/-- Facts on an application layer measurement configuration: transmissionOfSessionStartStop is true for it; its session status has changed since the conditional reconfiguration was configured. -/
def reconfSessionAsked (id : String) : Act := { verb := "has transmissionOfSessionStartStop true for", name := id }
def reconfSessionChanged (id : String) : Act := { verb := "has a changed session status since the conditional reconfiguration for", name := id }
/-- Facts: the UE initiated MBSInterestIndication in the last second before the message; it has done so since it received this stored message. -/
def reconfMbsLately := fact "having initiated an MBSInterestIndication in the last second before the RRCReconfiguration"
def reconfMbsSince := fact "having initiated an MBSInterestIndication after having received this RRCReconfiguration"
def reconfSendsSession := initiates "5.7.16.2" "appLayerSessionStatus on SRB4"
def reconfAgainCases : List (Act × SiCase) :=
  [(initiates "5.7.4.3", reconfAssistCase)] ++ reconfAssistTimers.map (fun (t, v) => (reconfStarts t v, fun x => reconfAssistCase x && x.is (configuredWith t))) ++
  [(initiates "5.8.3.3", fun x => x.is (reconfTargetSib "SIB12") && ((reconfMcg x && x.is reconfSlLately) || (x.is reconfByCond && x.is reconfSlCapable && x.is reconfSlSince))),
   (carriesOut "submission again of all segments of MeasurementReportAppLayer on the reporting SRB, or else SRB4", fun x => reconfUnconfirmedCase x && x.is reconfSegmented && x.is reconfMaySegment),
   (discarding "all segments of MeasurementReportAppLayer", fun x => reconfUnconfirmedCase x && x.is reconfSegmented && x.isNot reconfMaySegment),
   (carriesOut "submission again of MeasurementReportAppLayer on the reporting SRB, or else SRB4", fun x => reconfUnconfirmedCase x && x.isNot reconfSegmented),
   (reconfSendsSession, fun x => reconfMcg x && x.is (configuredWith "SRB4") && x.is reconfByCond && x.is (reconfSessionAsked (reconfItem x)) && x.is (reconfSessionChanged (reconfItem x))),
   (actsAs "5.9.4", fun x => reconfMcg x && (x.is (reconfTargetSib "SIB21") || x.is (reconfTargetSib "nonServingCellMII in SIB1")) && (x.is reconfMbsLately || (x.is reconfByCond && x.is reconfMbsSince)))]

/-- When a reconfiguration with sync is completed, the UE sends again, each only in its case:
    UEAssistanceInformation for that cell group, as 5.7.4.3 says, if it is configured to provide the information concerned and initiated it during the last second, or, when a conditional reconfiguration or an LTM cell switch is executed, at any time since it was configured to; it then starts again the prohibit timer of this information, the leave without response timer and the wait timer, where they exist, with their configured values;
    SidelinkUEInformationNR, as 5.8.3.3 says, if the target PCell provides SIB12 and, for a sync of the MCG, the UE initiated one on a change relevant there in the last second before the message, or, when a conditional reconfiguration is executed, a UE capable of NR sidelink has initiated one since it was configured to; for a sync of the SCG alone, this last case is left open;
    an application layer measurement report whose transmission, on SRB4 for the MCG or SRB5 for the SCG, lower layers have not confirmed: the whole message, or, if it was segmented, all segments where segmentation is allowed for the reporting SRB; where it is not, the UE discards the segments;
    for the MCG with SRB4 in the target cell, when a conditional reconfiguration is executed, the session status of each application layer measurement configuration with transmissionOfSessionStartStop true whose status has changed since that reconfiguration was configured;
    for the MCG, if the target cell provides SIB21, or nonServingCellMII in SIB1, MBSInterestIndication, as 5.9.4 says, if the UE initiated one in the last second before the message, or, when a conditional reconfiguration is executed, after it received this message. -/
abbrev reconfSendsAgain : Rule (RrcDeed (reconfAgainCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfSynced x ∧ (x.deed ≠ initiates "5.8.3.3" ∨ reconfMcg (x.retag []) = true ∨ x.isNot reconfByCond) ∧ siInCases x reconfAgainCases
  demands x := x.done = siDue x reconfAgainCases
  respected := reconfDoneAt (reconfAccessDone "MCG") [] (initiates "5.7.4.3") [reconfAssists "MCG", reconfAssistLately "MCG"]
  broken := reconfDoneAt (reconfAccessDone "SCG") [] (initiates "5.7.4.3") [reconfAssists "SCG", reconfAssistLately "MCG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSendsAgain.watch : Watch reconfSendsAgain where read := rrcDeeds (reconfAgainCases.map (·.1))

/-! ## The subjects -/

/-- A handover completes while T304, T310, T350 and T390 run, and the SFN comes later, then SIB1; a path switch to a relay is acknowledged; a RACH-less handover succeeds. -/
def reconfSyncScenario : List Event :=
  let m (f : List (String × String)) := receivesRrc (reconfMsg f)
  siCourse
  [siPlain (m [("masterCellGroup", present), (generalWithSync, present)]) [asSecurityOn, timerRuns t304, timerRuns t310, timerRuns t350, timerRuns t390, reconfHasEarlyParts, reconfHasSfnParts, reconfSib1Space] [] ++
     reconfTurn (reconfAccessDone "MCG") [timerRuns t304, timerRuns t310, timerRuns t350, timerRuns t390, reconfHasEarlyParts, reconfHasSfnParts, reconfSib1Space] [reconfDoneCases, [(reconfAppliesSfnParts, fun _ => false)]] ++
     siPlain (reconfSfnAcquired "MCG") [reconfTakesSib1] [reconfAppliesSfnParts] ++ siPlain (siAcquired inSib1) [] [actsAs "5.2.2.4.2"],
   siPlain (m [("masterCellGroup", present), (generalWithSync, present), (reconfPathSwitch, present)]) [asSecurityOn, timerRuns t420] [] ++
     reconfTurn reconfAcknowledged [timerRuns t420] [reconfDoneCases] (pending := reconfMsg [("masterCellGroup", present), (generalWithSync, present), (reconfPathSwitch, present)]),
   siPlain (m [("masterCellGroup", present), (generalWithSync, present), (reconfRachLess, present)]) [asSecurityOn, reconfCgRrc, configuredWith reconfPreambles] [] ++
     reconfTurn reconfRachLessDone [reconfCgRrc, configuredWith reconfPreambles] [reconfDoneCases] (pending := reconfMsg [("masterCellGroup", present), (generalWithSync, present), (reconfRachLess, present)])]
def reconfSyncSubject : Subject where
  title := "Completion of a reconfiguration with sync"
  members := [⟨reconfCompletesSync.watch⟩, ⟨reconfWaitsForSfn.watch⟩, ⟨reconfUsesSib1.watch⟩]
  scenario := reconfSyncScenario
  together := Or.inr (by decide +kernel)

/-- A conditional handover completes: the UE cleans its measurements, keeps the one of a subsequent CPAC, and sends again its assistance, its sidelink information and a session status. -/
def reconfAgainScenario : List Event :=
  let known := [asSecurityOn, reconfByCond, reconfSubsequentEntry "SCG", reconfSubsequentCond "SCG" "2", reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfCondReport "MCG 1", reconfMeasId "SCG 4" "SCG 5" "SCG 6", reconfCondReport "SCG 5", reconfStillNeeded "SCG 4",
    reconfAssists "MCG", reconfAssistSince "MCG", configuredWith reconfProhibitTimer, reconfTargetSib "SIB12", reconfSlCapable, reconfSlSince, reconfUnconfirmed "SRB4", configuredWith "SRB4", reconfSessionAsked "1", reconfSessionChanged "1", reconfTargetSib "SIB21", reconfMbsSince]
  siCourse [siPlain (receivesRrc (reconfMsg [("masterCellGroup", present), (generalWithSync, present)])) known [] ++ reconfTurn (reconfAccessDone "MCG") known [reconfCondCases, reconfAgainCases] ["1", "2", "MCG 1", "MCG 2", "MCG 3", "SCG 4", "SCG 5", "SCG 6"]]
def reconfAgainSubject : Subject where
  title := "What the UE cleans and sends again after a reconfiguration with sync"
  members := [⟨reconfCleansConditions.watch⟩, ⟨reconfSendsAgain.watch⟩]
  scenario := reconfAgainScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
