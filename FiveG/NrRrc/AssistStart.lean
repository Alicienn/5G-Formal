import FiveG.NrRrc.AssistWords

/-! When a UE starts the UE assistance information procedure (38.331 5.7.4.2, its first part). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact word)

/-- Fact: the UE is capable of providing this kind of assistance information. -/
def assistAble (kind : String) : Act := supporting ("assistance information of the kind " ++ kind)
/-- The cell group that the cause is about. -/
def assistCauseGroup {l : List Act} (x : RrcDeed l) : String := if x.cause.about.isEmpty then "MCG" else word x.cause.about
/-- Fact: the capability that lets the UE tell when its logged data reach a threshold of memory. -/
def assistThresholdAble := supporting "indication of the availability of logged data based on a memory threshold"

/-! ### What happens about each kind -/

def assistHot := "internal overheating detected"
def assistCool := "overheating over"
def assistIdcFirst := "IDC problem detected, none told since configured to"
def assistHaving := "a preference on it"
def assistWantsOut := "preference to leave RRC_CONNECTED"
def assistWantsOtherState := "change of the preferred RRC state"
def assistPatterns := "change of traffic patterns"
def assistGapNeed := "need to activate or deactivate the FR2 UL gap"
def assistNeedsGaps := "need of MUSIM gaps"
def assistHasPriority := "a preference on the priority of MUSIM gaps, or to keep those that collide"
def assistNeedsToLeave := "need to leave RRC_CONNECTED for MUSIM"
def assistRestricted := "temporary capability restriction"
def assistUnrestricted := "end of the temporary capability restriction"
def assistNoMore := "no more preference on it"
def assistPathThere := "initial or updated flight path information available"
def assistLost := "applicable configuration now inapplicable"
def assistGained := "inapplicable configuration now applicable"
def assistWantsCollection := "preference to perform UE-side data collection"
def assistListsWanted := "list of preferred radio resource configurations for UE-side data collection"
def assistListsUnwanted := "list of radio resource configurations whose UE-side data collection is to stop"
def assistLowPower := "entry into a low power state"
def assistFull := "memory for the logging full"
def assistThreshold := "logged data at the memory threshold"
def assistUplink := "uplink data for a DRB without MCG RLC bearer while the SCG is deactivated"
def assistSdtData := "data or signalling for radio bearers not configured for SDT, during SDT"
def assistMoved := "service link propagation delay difference changed by more than threshPropDelayDiff for a neighbour cell"

/-- The UE has been configured with configurations subject to the applicability determination procedure. A CSI-ReportConfig that is there only for configurationForBM-PredictionAndDataCollection does not count while disableApplicabilityCSI-ReportConfig is configured. -/
def assistPredicts {l : List Act} (x : RrcDeed l) : Bool :=
  x.known.any fun a => a.verb == (reconfHasSet "" "").verb || (a.verb == (resumePredicts "" "").verb && x.isNot (reconfNoPrediction a.name a.value) && !(x.is (configuredWith reconfBmDisabled) && x.is (reconfBmOnly a.name a.value)))
/-- The UE is configured with what the kind needs: nothing to check where the table names no field. -/
def assistReady {l : List Act} (x : RrcDeed l) (kind config : String) (ofGroup : Bool) : Bool :=
  if kind == "applicabilityReportList" then assistPredicts x else config == "" || x.is (assistSet config (if ofGroup then assistCauseGroup x else ""))

/-! ## When it has to start -/

/-- For each kind, what happens, the field that configures the kind if it has to be there before, whether it is of a cell group, and what else has to hold. -/
def assistMustTable : List (String × String × String × Bool × SiCase) :=
  [("rlm-MeasRelaxationState", assistConfigured, "", true, siAlways), ("rlm-MeasRelaxationState", assistChange, "rlm-RelaxationReportingConfig", true, siAlways),
   ("bfd-MeasRelaxationState", assistConfigured, "", true, siAlways), ("bfd-MeasRelaxationState", assistChange, "bfd-RelaxationReportingConfig", true, siAlways),
   ("propagationDelayDifference", assistConfigured, "", false, siAlways), ("propagationDelayDifference", assistMoved, "propDelayDiffReportConfig", false, siAlways),
   ("ul-TrafficInfo", assistConfigured, "", false, fun x => x.is (assistPrefers "UL traffic information available")), ("ul-TrafficInfo", assistChange, "ul-TrafficInfoReportingConfig", false, siAlways),
   ("assisted-SSB-MTC-MG-Report", assistConfigured, "", false, siAlways), ("assisted-SSB-MTC-MG-Report", assistChange, "assisted-SSB-MTC-MG-Config", false, siAlways),
   ("applicabilityReportList", assistLost, "", false, siAlways),
   ("loggedDataCollectionAssistance", assistLowPower, "loggedDataCollectionAssistanceConfig", false, siAlways), ("loggedDataCollectionAssistance", assistFull, "loggedDataCollectionAssistanceConfig", false, siAlways),
   ("loggedDataCollectionAssistance", assistThreshold, "loggedDataCollectionAssistanceConfig", false, fun x => x.is assistThresholdAble && x.is (assistSet "loggedDataCollectionMemoryThreshold")),
   ("nonSDT-DataIndication", assistSdtData, "", false, fun x => x.is sdtOngoing), ("n3c-RelayUE-InfoList", assistConfigured, "", false, siAlways), ("n3c-RelayUE-InfoList", assistChange, "n3c-RelayUE-InfoReportConfig", false, siAlways),
   ("gapOccasionCancelRatio", assistConfigured, "", false, fun x => x.is (assistPrefers "gapOccasionCancelRatio")), ("gapOccasionCancelRatio", assistChange, "gapOccasionCancelRatioReportConfig", false, siAlways)]
def assistMustKinds : List Act := (assistMustTable.map (·.1)).eraseDups.map assistBegins
def assistMustCase {l : List Act} (x : RrcDeed l) : Bool := assistMustTable.any fun (kind, what, config, ofGroup, more) =>
  x.isDeed (assistBegins kind) && x.after (assistMeets kind what) && x.is (assistAble kind) && assistReady x kind config ofGroup && more (x.retag [])

/-- A UE capable of the kind of information concerned starts the procedure for it:
    when it is configured to provide it, and when it changes: its relaxation state for RLM, and for BFD, measurements of a cell group; its UL traffic information, at the configuration only if it is available; its closest reference locations for assisted SMTC and measurement gaps; the relay UEs that it reaches over a non-3GPP connection, for a UE capable of N3C remote UE operation; its preference for the gap occasion cancellation ratio, at the configuration only if it has one;
    when it is configured to provide the service link propagation delay differences, and when that of a neighbour cell has changed by more than threshPropDelayDiff since it was last reported;
    when a configuration subject to the applicability determination procedure, which it has, turns from applicable to inapplicable;
    when it is configured to assist the logging for network-side data collection and enters a low power state, or fills the memory reserved for the logging, or, if it can indicate data by a memory threshold, reaches the one configured;
    when, during SDT, data or signalling comes for a radio bearer that is not configured for SDT. -/
abbrev assistMustBegin : Rule (RrcDeed assistMustKinds) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistMustCase x
  demands x := x.done = true
  respected := upon (assistMeets "rlm-MeasRelaxationState" assistChange) (assistBegins "rlm-MeasRelaxationState") [assistAble "rlm-MeasRelaxationState", assistSet "rlm-RelaxationReportingConfig" "MCG"]
  broken := upon (assistMeets "loggedDataCollectionAssistance" assistFull) (assistBegins "loggedDataCollectionAssistance") [assistAble "loggedDataCollectionAssistance", assistSet "loggedDataCollectionAssistanceConfig"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistMustBegin.watch : Watch assistMustBegin where read := rrcDeeds assistMustKinds

/-- A UE starts the procedure when it has uplink data for a DRB that has no MCG RLC bearer while the SCG is deactivated. -/
abbrev assistUplinkBegins : Rule (RrcDeed [assistBegins "uplinkData"]) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (assistMeets "uplinkData" assistUplink)
  demands x := x.done = true
  respected := upon (assistMeets "uplinkData" assistUplink) (assistBegins "uplinkData")
  broken := upon (assistMeets "uplinkData" assistUplink) (assistBegins "uplinkData") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistUplinkBegins.watch : Watch assistUplinkBegins where read := rrcDeeds [assistBegins "uplinkData"]

/-! ## When it may start -/

def assistIdcConfigs : List (String × String) := [("idc-Assistance", "idc-AssistanceConfig"), ("idc-FDM-Assistance", "idc-AssistanceConfig"), ("idc-TDM-Assistance", "idc-AssistanceConfig")]
def assistPowerConfigs : List (String × String) :=
  [("drx-Preference", "drx-PreferenceConfig"), ("maxBW-Preference", "maxBW-PreferenceConfig"), ("maxCC-Preference", "maxCC-PreferenceConfig"), ("maxMIMO-LayerPreference", "maxMIMO-LayerPreferenceConfig"), ("minSchedulingOffsetPreference", "minSchedulingOffsetPreferenceConfig")]
/-- For each kind, what happens, the field that has to configure the kind before, and whether it is of a cell group. -/
def assistMayTable : List (String × List String × String × Bool) :=
  [("overheatingAssistance", [assistHot, assistCool], "overheatingAssistanceConfig", false)] ++ assistIdcConfigs.map (fun (k, c) => (k, [assistIdcFirst, assistChange], c, true)) ++ assistPowerConfigs.map (fun (k, c) => (k, [assistHaving, assistChange], c, true)) ++
  [("releasePreference", [assistWantsOut, assistWantsOtherState], "releasePreferenceConfig", false), ("referenceTimeInfoPreference", [assistChange], "referenceTimePreferenceReporting", false), ("ul-GapFR2-Preference", [assistGapNeed], "ul-GapFR2-PreferenceConfig", false),
   ("musim-GapPreferenceList", [assistNeedsGaps, assistChange], "musim-GapAssistanceConfig", false), ("musim-GapPriorityPreferenceList", [assistHasPriority], "musim-GapPriorityAssistanceConfig", false),
   ("musim-PreferredRRC-State", [assistNeedsToLeave], "musim-LeaveAssistanceConfig", false), ("musim-CapRestriction", [assistRestricted, assistUnrestricted], "musim-CapabilityRestrictionConfig", false),
   ("scg-DeactivationPreference", [assistHaving, assistNoMore], "scg-DeactivationPreferenceConfig", false), ("rrm-MeasRelaxationFulfilment", [assistChange], "rrm-MeasRelaxationReportingConfig", false),
   ("multiRx-PreferenceFR2", [assistHaving, assistChange], "multiRx-PreferenceReportingConfigFR2", false), ("flightPathInfoAvailable", [assistPathThere], "aerial-FlightPathAvailabilityConfig", false),
   ("applicabilityReportList", [assistGained], "", false), ("dataCollectionPreference", [assistWantsCollection, assistListsWanted, assistListsUnwanted], "dataCollectionPreferenceConfig", false),
   ("fbs-Preference", [assistHaving, assistChange], "fbs-PreferenceReportingConfig", false)]
/-- The kinds for which the text names cases without asking for a configuration first. -/
def assistMayFreely : List (String × List String) :=
  [("delayBudgetReport", [assistConfigured, assistChange]), ("sl-UE-AssistanceInformationNR", [assistConfigured, assistPatterns]), ("referenceTimeInfoPreference", [assistConfigured]), ("lpwus-OffsetPreference", [assistConfigured, assistChange]), ("sl-PRS-UE-AssistanceInformationNR", [assistConfigured, assistChange])]
def assistMayKinds : List Act := (assistMayTable.map (·.1) ++ assistMayFreely.map (·.1)).eraseDups.map assistBegins
def assistMayCase {l : List Act} (x : RrcDeed l) : Bool :=
  (assistMayTable.any fun (kind, whats, config, ofGroup) => x.isDeed (assistBegins kind) && whats.any (fun w => x.after (assistMeets kind w)) && x.is (assistAble kind) && assistReady x kind config ofGroup) ||
  assistMayFreely.any fun (kind, whats) => x.isDeed (assistBegins kind) && whats.any (fun w => x.after (assistMeets kind w)) && x.is (assistAble kind)

/-- A UE capable of the kind of information concerned, and configured to provide it, may start the procedure for it in these cases:
    overheating assistance, when it detects internal overheating or is no longer overheated; IDC assistance, when it detects an IDC problem and has told none since it was configured to, or when its IDC problem changes;
    its preferences for power saving on DRX or cell DTX/DRX, aggregated bandwidth, secondary component carriers, MIMO layers and minimum scheduling offset of a cell group, when it has one or changes it; its preference to leave RRC_CONNECTED, when it has it, or when the state that it prefers changes;
    its preference on reference time information, when it changes; the FR2 UL gap, when it needs to have it activated or deactivated; MUSIM gaps, when it needs them or changes its preference; their priority, or the keeping of those that collide, when it has such a preference; MUSIM leave, when it needs to leave RRC_CONNECTED; the temporary capability restriction, when it has one or has none any more;
    the deactivation of the SCG, when it prefers it or no longer does; the criterion for relaxing RRM measurements, when it becomes fulfilled or stops being so; multi-Rx operation for FR2 and L3 fast beam sweeping, when it has a preference or changes it; flight path information, when a first or an updated one is available; a configuration subject to the applicability determination procedure, when it turns from inapplicable to applicable;
    UE-side data collection, when it prefers to perform it, or has found a list of configurations that it prefers, or one of those that it prefers to stop.
    A UE capable of them may also start it, among other cases, when it is configured to provide, or changes, its delay budget, its traffic patterns of NR sidelink communication, or its time offset for LP-WUS monitoring; when it is configured to provide its preference on reference time information; and for its grant assistance information for NR sidelink positioning. -/
abbrev assistMayBegin : Rule (RrcDeed assistMayKinds) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := assistMayCase x
  demands x := x.done = true
  respected := upon (assistMeets "overheatingAssistance" assistHot) (assistBegins "overheatingAssistance") [assistAble "overheatingAssistance", assistSet "overheatingAssistanceConfig"]
  broken := upon (assistMeets "delayBudgetReport" assistChange) (assistBegins "delayBudgetReport") [assistAble "delayBudgetReport"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistMayBegin.watch : Watch assistMayBegin where read := rrcDeeds assistMayKinds

/-- The kinds for which the text lets the procedure start only if the UE was configured for it: those of the table of permissions, without the one that may start at the configuration itself, and the assistance to the logging. -/
def assistNeedsConfig : List (String × String × Bool) := ((assistMayTable.filter fun (k, _) => k != "referenceTimeInfoPreference").map fun (k, _, c, g) => (k, c, g)) ++ [("loggedDataCollectionAssistance", "loggedDataCollectionAssistanceConfig", false)]
/-- A UE that is not configured for it does not start the procedure for overheating, IDC, its preferences for power saving on DRX, bandwidth, component carriers, MIMO layers and scheduling offset of that cell group, its preference to leave RRC_CONNECTED, the FR2 UL gap, MUSIM gaps, their priority, MUSIM leave and capability restriction, the deactivation of the SCG, the criterion for relaxing RRM measurements, multi-Rx operation for FR2, flight path information, UE-side data collection, L3 fast beam sweeping and the logging for network-side data collection; nor for applicability, without a configuration subject to the applicability determination procedure. -/
abbrev assistNotUnconfigured : Rule (RrcDeed (assistNeedsConfig.map fun r => assistBegins r.1)) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistNeedsConfig.any fun (kind, config, ofGroup) => x.isDeed (assistBegins kind) && x.cause.name == kind && x.cause.value != assistConfigured && !assistReady x kind config ofGroup
  demands x := x.done = false
  respected := upon (assistMeets "drx-Preference" assistChange) (assistBegins "drx-Preference") [assistAble "drx-Preference", assistSet "drx-PreferenceConfig" "SCG"] (done := false)
  broken := upon (assistMeets "fbs-Preference" assistHaving) (assistBegins "fbs-Preference") [assistAble "fbs-Preference"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistNotUnconfigured.watch : Watch assistNotUnconfigured where read := rrcDeeds (assistNeedsConfig.map fun r => assistBegins r.1)

/-! ## The subject -/

/-- A UE changes its relaxation state for RLM, has uplink data with a deactivated SCG, and is overheated; one that is not configured for it keeps its preference on fast beam sweeping for itself. -/
def assistStartScenario : List Event := siCourse
  [siPlain (assistMeets "rlm-MeasRelaxationState" assistChange) [assistAble "rlm-MeasRelaxationState", assistSet "rlm-RelaxationReportingConfig" "MCG", assistAble "overheatingAssistance", assistSet "overheatingAssistanceConfig", assistAble "fbs-Preference"] [assistBegins "rlm-MeasRelaxationState"] ++
   uponCause (assistMeets "uplinkData" assistUplink) [assistBegins "uplinkData"] ++ uponCause (assistMeets "overheatingAssistance" assistHot) [assistBegins "overheatingAssistance"] ++
   uponCause (assistMeets "fbs-Preference" assistHaving) [] [assistBegins "fbs-Preference"]]
def assistStartSubject : Subject where
  title := "When a UE starts the UE assistance information procedure"
  members := [⟨assistMustBegin.watch⟩, ⟨assistUplinkBegins.watch⟩, ⟨assistMayBegin.watch⟩, ⟨assistNotUnconfigured.watch⟩]
  scenario := assistStartScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
