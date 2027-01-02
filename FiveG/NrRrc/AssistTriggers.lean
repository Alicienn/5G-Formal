import FiveG.NrRrc.AssistWords

/-! The steps upon starting the UE assistance information procedure (38.331 5.7.4.2, its second part): which kinds of information the UE sends, which timers it starts.

Each table gives the deeds `assistProvides kind` and the starts of the timers of the kind, each with the condition of the text. A rule on a table says that the deeds are done when the condition holds, and are not done when it does not. The timers of a cell group run for the cell group that the deed names. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)

/-- The transmission for this kind and the start of its timer with this value, both due in this case. -/
def assistRow (kind : String) (timers : List (String × String)) (due : SiCase) : List (Act × SiCase) := (assistProvides kind, due) :: timers.map fun (t, v) => (reconfStarts t v, due)
/-- The same for a kind that is of no cell group: the deed names none. -/
def assistPlainRow (kind : String) (timers : List (String × String)) (due : SiCase) : List (Act × SiCase) := assistRow kind timers fun x => x.deed.about.isEmpty && due x
/-- The steps of the procedure, for a deed of this table. -/
def assistJudged {l : List Act} (x : RrcDeed l) (cases : List (Act × SiCase)) : Bool := assistActs x && siInCases x cases
/-- To write a situation shortly: the steps of the procedure, with these facts. -/
def assistStep {l : List Act} (deed : Act) (known : List Act) (done : Bool := true) : RrcDeed l := upon assistTurn deed known done

/-! ## Preferences of a cell group for power saving -/

/-- Each preference of a cell group, with the other field that counts as it, the field that configures it, its timer and the field that gives its value. -/
def assistPowerTable : List (String × Option String × String × String × String) :=
  [("drx-Preference", none, "drx-PreferenceConfig", "T346a", "drx-PreferenceProhibitTimer"), ("maxBW-Preference", some "maxBW-PreferenceFR2-2", "maxBW-PreferenceConfig", "T346b", "maxBW-PreferenceProhibitTimer"),
   ("maxCC-Preference", none, "maxCC-PreferenceConfig", "T346c", "maxCC-PreferenceProhibitTimer"), ("maxMIMO-LayerPreference", some "maxMIMO-LayerPreferenceFR2-2", "maxMIMO-LayerPreferenceConfig", "T346d", "maxMIMO-LayerPreferenceProhibitTimer"),
   ("minSchedulingOffsetPreference", some "minSchedulingOffsetPreferenceExt", "minSchedulingOffsetPreferenceConfig", "T346e", "minSchedulingOffsetPreferenceProhibitTimer"), ("lpwus-OffsetPreference", none, "lpwus-OffsetPreferenceConfig", "T346p", "lpwus-OffsetPreferenceProhibitTimer")]
def assistPowerDue (field : String) (twin : Option String) (config timer : String) : SiCase := fun x =>
  let g := reconfTimerGroup x; let fields := field :: twin.toList
  x.is (assistSet config g) && ((x.is (assistPrefers field g) && fields.all fun f => x.isNot (assistSaid f g)) || (fields.any (fun f => x.is (assistOther f g)) && !reconfRuns x timer g))
def assistPowerCases : List (Act × SiCase) := assistPowerTable.flatMap fun (f, twin, config, timer, value) => assistRow f [(timer, value)] (assistPowerDue f twin config timer)
/-- For each of its preferences for a cell group, a UE configured to provide it for that cell group starts the transmission of UEAssistanceInformation with it, and starts its timer for that cell group with the value configured for it, if it has such a preference and has sent none for that cell group since it was configured to, or if the preference is not the one last sent for that cell group and the timer does not run for it. In no other case does it do either.
    The preferences, with their timers and the fields of their values: drx-Preference, on DRX or cell DTX/DRX, T346a, drx-PreferenceProhibitTimer; maxBW-Preference or maxBW-PreferenceFR2-2, T346b, maxBW-PreferenceProhibitTimer; maxCC-Preference, T346c, maxCC-PreferenceProhibitTimer; maxMIMO-LayerPreference or maxMIMO-LayerPreferenceFR2-2, T346d, maxMIMO-LayerPreferenceProhibitTimer;
    minSchedulingOffsetPreference or minSchedulingOffsetPreferenceExt, T346e, minSchedulingOffsetPreferenceProhibitTimer; lpwus-OffsetPreference, T346p, lpwus-OffsetPreferenceProhibitTimer. -/
abbrev assistPowerSteps : Rule (RrcDeed (assistPowerCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistJudged x assistPowerCases
  demands x := x.done = siDue x assistPowerCases
  respected := assistStep (reconfOn (assistProvides "drx-Preference") "SCG") [assistSet "drx-PreferenceConfig" "SCG", assistPrefers "drx-Preference" "SCG", timerRuns "T346a"]
  broken := assistStep (assistProvides "maxCC-Preference") [assistSet "maxCC-PreferenceConfig" "MCG", assistPrefers "maxCC-Preference" "MCG", assistSaid "maxCC-Preference" "MCG", assistOther "maxCC-Preference" "MCG", timerRuns "T346c"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistPowerSteps.watch : Watch assistPowerSteps where read := rrcDeeds (assistPowerCases.map (·.1))

/-! ## IDC problems -/

def assistFreqs := "candidateServingFreqListNR"
def assistRanges := "candidateServingFreqRangeListNR"
/-- Facts: on an entry of this list, or on a supported UL CA or NR-DC combination made of entries of it, the UE has IDC problems that it cannot solve by itself. -/
def assistIdcOn (list : String) (group : String := "MCG") : Act := { verb := "has IDC problems that it cannot solve by itself on an entry of", name := list, value := group }
def assistIdcAcross (list : String) (group : String := "MCG") : Act := { verb := "has IDC problems that it cannot solve by itself on a supported UL CA or NR-DC combination made of entries of", name := list, value := group }
def assistIdcProblem (lists : List String) (group : String) : SiCase := fun x => lists.any fun l => x.is (assistIdcOn l group) || x.is (assistIdcAcross l group)
/-- Each kind of IDC information, with the part of idc-AssistanceConfig that asks for it and the lists on which problems count. -/
def assistIdcTable : List (String × String × List String) :=
  [("idc-Assistance", "candidateServingFreqListNR of idc-AssistanceConfig", [assistFreqs]), ("idc-FDM-Assistance", "idc-FDM-AssistanceConfig of idc-AssistanceConfig", [assistRanges]), ("idc-TDM-Assistance", "idc-TDM-AssistanceConfig of idc-AssistanceConfig", [assistFreqs, assistRanges])]
def assistIdcCases : List (Act × SiCase) := assistIdcTable.flatMap fun (f, config, lists) => assistRow f [] fun x =>
  let g := reconfTimerGroup x
  x.is (assistSet config g) && if x.is (assistSaid f g) then x.is (assistOther f g) else assistIdcProblem lists g x
/-- A UE configured to provide IDC information starts the transmission of UEAssistanceInformation with it in these cases and no other: if it has sent none of that kind since it was configured to, when it has IDC problems that it cannot solve by itself on an entry of the candidate list of the kind, or on a supported UL CA or NR-DC combination made of such entries; if it has sent some, when the information of that kind for the cell group is not the one last sent.
    The kinds, each asked for in idc-AssistanceConfig of a cell group: FDM information, asked for by candidateServingFreqListNR, on its carrier frequencies; enhanced FDM information, by idc-FDM-AssistanceConfig, on the frequency ranges of candidateServingFreqRangeListNR; TDM information, by idc-TDM-AssistanceConfig, on either list. -/
abbrev assistIdcSteps : Rule (RrcDeed (assistIdcCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistJudged x assistIdcCases
  demands x := x.done = siDue x assistIdcCases
  respected := assistStep (assistProvides "idc-TDM-Assistance") [assistSet "idc-TDM-AssistanceConfig of idc-AssistanceConfig" "MCG", assistIdcAcross assistRanges]
  broken := assistStep (assistProvides "idc-Assistance") [assistSet "candidateServingFreqListNR of idc-AssistanceConfig" "MCG", assistSaid "idc-Assistance" "MCG", assistIdcOn assistFreqs]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistIdcSteps.watch : Watch assistIdcSteps where read := rrcDeeds (assistIdcCases.map (·.1))

/-! ## MUSIM -/

def assistGapList := "musim-GapPreferenceList"
def assistGapFields : List String := [assistGapList, "musim-GapPriorityPreferenceList", "musim-GapKeepPreference"]
def assistBandFields : List String := ["musim-AffectedBandsList", "musim-AvoidedBandsList", "musim-MaxCC"]
/-- The three things that a restriction of capabilities may tell, each a kind of its own; and that there is none any more. -/
def assistOnCells := "musim-CapRestriction, on serving cells and the SCG"
def assistOnBands := "musim-CapRestriction, on bands and the number of carriers"
def assistNoRestriction := "musim-CapRestriction, no restriction"
/-- Facts: the UE has a temporary capability restriction on the current configuration; on a combination of bands made of bands of musim-CandidateBandList; on the maximum number of component carriers. -/
def assistCellsLimited := fact "with a temporary capability restriction on the current configuration"
def assistBandsLimited := fact "with a temporary capability restriction on combinations of bands of musim-CandidateBandList"
def assistCarriersLimited := fact "with a temporary capability restriction on the maximum number of component carriers"
/-- Facts: the UE put musim-CapRestrictionInd in the RRCSetupComplete, RRCResumeComplete or RRCReestablishmentComplete message; the restriction that it announced does not hold. -/
def assistAnnounced := fact "having put musim-CapRestrictionInd in its RRCSetupComplete, RRCResumeComplete or RRCReestablishmentComplete"
def assistNotLimited := fact "without the temporary capability restriction that it announced"
/-- Fact: the gaps that the UE prefers differ from those last told only because an aperiodic gap that has ended is gone. -/
def assistOnlyEnded := fact "with a change of its MUSIM gaps that is only the removal of an ended aperiodic gap"
def assistGapsDue : SiCase := fun x =>
  let free := !x.runs "T346h"
  x.is (assistSet "musim-GapAssistanceConfig") && if x.is (assistSet "musim-GapPriorityAssistanceConfig") then free && ((x.is (assistPrefers assistGapList) && assistGapFields.all fun f => x.isNot (assistSaid f)) || assistGapFields.any fun f => x.is (assistOther f))
    else (x.is (assistPrefers assistGapList) && x.isNot (assistSaid assistGapList)) || (x.is (assistOther assistGapList) && free)
def assistRestrictionSet : SiCase := fun x => x.is (assistSet "musim-CapabilityRestrictionConfig")
def assistMusimCases : List (Act × SiCase) :=
  assistPlainRow "musim-PreferredRRC-State" [(t346g, "musim-LeaveWithoutResponseTimer")] (fun x => x.is (assistSet "musim-LeaveAssistanceConfig") && x.is (assistPrefers "musim-PreferredRRC-State") && !x.runs t346g) ++
  assistPlainRow assistGapList [("T346h", "musim-GapProhibitTimer")] assistGapsDue ++
  assistPlainRow assistOnCells [(t348, "musim-WaitTimer")] (fun x => assistRestrictionSet x && x.is assistCellsLimited && !x.runs t348) ++
  assistPlainRow assistOnBands [("T346n", "musim-ProhibitTimer")] (fun x => assistRestrictionSet x && !x.runs "T346n" && (((x.is assistBandsLimited || x.is assistCarriersLimited) && assistBandFields.all fun f => x.isNot (assistSaid f)) || assistBandFields.any fun f => x.is (assistOther f))) ++
  assistPlainRow "musim-NeedForGapsInfoNR" [] (fun x => assistRestrictionSet x && x.is (configuredWith resumeGapsNr) && x.is (assistOther "musim-NeedForGapsInfoNR")) ++
  assistPlainRow assistNoRestriction [] (fun x => assistRestrictionSet x && x.is assistAnnounced && x.is assistNotLimited)
/-- For MUSIM, a UE starts the transmission of UEAssistanceInformation, and the timer named with it, in these cases and no other:
    to leave RRC_CONNECTED, with T346g at musim-LeaveWithoutResponseTimer: configured with musim-LeaveAssistanceConfig, it needs to leave, and T346g does not run;
    for its gaps, with T346h at musim-GapProhibitTimer: configured with musim-GapAssistanceConfig and musim-GapPriorityAssistanceConfig, T346h does not run, and it prefers gaps and has sent none of musim-GapPreferenceList, musim-GapPriorityPreferenceList and musim-GapKeepPreference since it was configured to, or one of them is not what it last sent; without musim-GapPriorityAssistanceConfig, it prefers gaps and has sent no musim-GapPreferenceList since it was configured to, or this list is not the one last sent and T346h does not run. A UE whose only change is that an ended aperiodic gap is gone is left free to send nothing;
    for its temporary capability restriction, configured with musim-CapabilityRestrictionConfig: for serving cells and the SCG, with T348 at musim-WaitTimer, if the current configuration exceeds its restricted capabilities and T348 does not run; for bands and numbers of carriers, with T346n at musim-ProhibitTimer, if T346n does not run and either it has such a restriction, on combinations of bands of musim-CandidateBandList or on the maximum number of carriers, and has sent none of musim-AffectedBandsList, musim-AvoidedBandsList and musim-MaxCC since it was configured to, or one of them is not what it last sent;
    for its gap requirements on NR target bands, if it is configured to provide these too, when they are not those of the last message with them, be it UEAssistanceInformation, RRCReconfigurationComplete or RRCResumeComplete; and to tell that there is no restriction, if it had put musim-CapRestrictionInd in RRCSetupComplete, RRCResumeComplete or RRCReestablishmentComplete and the restriction does not hold. -/
abbrev assistMusimSteps : Rule (RrcDeed (assistMusimCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistJudged x assistMusimCases ∧ (x.done ∨ x.isNot assistOnlyEnded)
  demands x := x.done = siDue x assistMusimCases
  respected := assistStep (reconfStarts t346g "musim-LeaveWithoutResponseTimer") [assistSet "musim-LeaveAssistanceConfig", assistPrefers "musim-PreferredRRC-State"]
  broken := assistStep (assistProvides assistGapList) [assistSet "musim-GapAssistanceConfig", assistSet "musim-GapPriorityAssistanceConfig", assistPrefers assistGapList, timerRuns "T346h"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistMusimSteps.watch : Watch assistMusimSteps where read := rrcDeeds (assistMusimCases.map (·.1))

/-! ## Other preferences of the UE -/

def assistRevert := "reverting an earlier indication to leave RRC_CONNECTED"
/-- Fact: the UE detects that it is overheated. -/
def assistOverheated := fact "with internal overheating detected"
/-- Facts: for at least one measurement gap configuration, the UE has a preference for the cancellation ratio and has sent none for this configuration since it was configured to; its preference has changed since the last message with gapOccasionCancelRatio. -/
def assistRatioUnsaid := fact "with a preference for the gap occasion cancellation ratio of a measurement gap configuration for which it has sent none since it was configured to"
def assistRatioChanged := fact "with a preference for the gap occasion cancellation ratio of a measurement gap configuration that has changed since it last sent one"
/-- The UE has the preference and has not told it since it was configured to, or it has another one than it last told. -/
def assistFirstOrOther (field : String) : SiCase := fun x => (x.is (assistPrefers field) && x.isNot (assistSaid field)) || x.is (assistOther field)
def assistPreferenceCases : List (Act × SiCase) :=
  assistPlainRow "delayBudgetReport" [(t342, "delayBudgetReportingProhibitTimer")] (fun x => x.is (assistSet "delayBudgetReportingConfig") && (x.isNot (assistSaid "delayBudgetReport") || (x.is (assistOther "delayBudgetReport") && !x.runs t342))) ++
  assistPlainRow "overheatingAssistance" [(t345, "overheatingIndicationProhibitTimer")] (fun x => x.is (assistSet "overheatingAssistanceConfig") && !x.runs t345 && (x.is assistOverheated || x.is (assistOther "overheatingAssistance"))) ++
  assistPlainRow "releasePreference" [("T346f", "releasePreferenceProhibitTimer")] (fun x => x.is (assistSet "releasePreferenceConfig") && !x.runs "T346f" && (x.is (assistPrefers "releasePreference") || (x.is (configuredWith "connectedReporting") && x.is (assistPrefers assistRevert)))) ++
  assistPlainRow "referenceTimeInfoPreference" [] (fun x => x.is (assistSet "referenceTimePreferenceReporting") && (x.isNot (assistSaid "referenceTimeInfoPreference") || x.is (assistOther "referenceTimeInfoPreference"))) ++
  assistPlainRow "ul-GapFR2-Preference" [] (fun x => x.is (assistSet "ul-GapFR2-PreferenceConfig") && if x.is (assistSaid "ul-GapFR2-Preference") then x.is (assistOther "ul-GapFR2-Preference") else x.is (assistPrefers "ul-GapFR2-Preference")) ++
  assistPlainRow "scg-DeactivationPreference" [("T346i", "scg-DeactivationPreferenceProhibitTimer")] (fun x => x.is (assistSet "scg-DeactivationPreferenceConfig") && !x.runs "T346i" && assistFirstOrOther "scg-DeactivationPreference" x) ++
  assistPlainRow "multiRx-PreferenceFR2" [("T346m", "multiRx-PreferenceReportingConfigFR2ProhibitTimer")] (fun x => x.is (assistSet "multiRx-PreferenceReportingConfigFR2") && !x.runs "T346m" && assistFirstOrOther "multiRx-PreferenceFR2" x) ++
  assistPlainRow "fbs-Preference" [("T346q", "fbs-PreferenceReportingConfigProhibitTimer")] (fun x => x.is (assistSet "fbs-PreferenceReportingConfig") && !x.runs "T346q" && assistFirstOrOther "fbs-Preference" x) ++
  assistPlainRow "gapOccasionCancelRatio" [("T346o", "gapOccasionCancelRatioProhibitTimer")] (fun x => x.is (assistSet "gapOccasionCancelRatioReportConfig") && (x.is assistRatioUnsaid || (x.is assistRatioChanged && !x.runs "T346o"))) ++
  assistPlainRow "dataCollectionPreference" [] (fun x => x.is (assistSet "dataCollectionPreferenceConfig") && assistFirstOrOther "dataCollectionPreference" x)
/-- A UE configured to provide one of these starts the transmission of UEAssistanceInformation with it, and the timer named with it, in these cases and no other:
    delay budget, T342 at delayBudgetReportingProhibitTimer, started again if it runs: no report sent since it was configured to, or a delay budget other than the one last sent and T342 not running;
    overheating, T345 at overheatingIndicationProhibitTimer: T345 not running, and overheating detected or information other than the one last sent;
    release, T346f at releasePreferenceProhibitTimer: T346f not running, and a preference to leave RRC_CONNECTED, or, if configured with connectedReporting, to revert an earlier one;
    reference time information: no preference sent since it was configured to, or another one than last sent; FR2 UL gap: a preference and none sent since it was configured to, or, once one was sent, another one than that;
    deactivation of the SCG, T346i at scg-DeactivationPreferenceProhibitTimer, multi-Rx operation for FR2, T346m at multiRx-PreferenceReportingConfigFR2ProhibitTimer, and L3 fast beam sweeping, T346q at fbs-PreferenceReportingConfigProhibitTimer: the timer not running, and either none sent since it was configured to while the UE prefers the SCG deactivated, or has a preference on multi-Rx operation, or prefers not to operate fast beam sweeping, or a preference other than the last one told;
    gap occasion cancellation ratio, T346o at gapOccasionCancelRatioProhibitTimer, started again if it runs: a preference for a measurement gap configuration for which none was sent since it was configured to, or one that has changed for a measurement gap configuration since the last message with it, T346o not running;
    UE-side data collection: a preference to have radio resources for it or to stop what is configured, none sent since it was configured to, or one that has changed since. -/
abbrev assistPreferenceSteps : Rule (RrcDeed (assistPreferenceCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistJudged x assistPreferenceCases
  demands x := x.done = siDue x assistPreferenceCases
  respected := assistStep (reconfStarts t342 "delayBudgetReportingProhibitTimer") [assistSet "delayBudgetReportingConfig", timerRuns t342]
  broken := assistStep (assistProvides "releasePreference") [assistSet "releasePreferenceConfig", assistPrefers assistRevert]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistPreferenceSteps.watch : Watch assistPreferenceSteps where read := rrcDeeds (assistPreferenceCases.map (·.1))

/-! ## States and measurements -/

/-- Facts: RLM, or BFD, measurement of this cell group is stopped. -/
def assistStopped (what group : String) : Act := { verb := "has stopped the measurements of", name := what, value := group }
def assistRelaxDue (what field config timer : String) : SiCase := fun x =>
  let g := reconfTimerGroup x
  x.is (assistSet config g) && x.isNot (assistStopped what g) && (x.isNot (assistSaid field g) || (x.is (assistOther field g) && !reconfRuns x timer g))
/-- Facts: the criterion of 5.7.4.4 has been met for TSearchDeltaP-StationaryConnected; since it was configured to, the UE has sent rrm-MeasRelaxationFulfilment as true; the last one that it sent was true; it was false. -/
def assistStationary := fact "with the criterion of 5.7.4.4 met for TSearchDeltaP-StationaryConnected"
def assistSaidFulfilled := fact "having sent rrm-MeasRelaxationFulfilment as true since it was configured to provide it"
def assistLastFulfilled := fact "having last sent rrm-MeasRelaxationFulfilment as true"
def assistLastUnfulfilled := fact "having last sent rrm-MeasRelaxationFulfilment as false"
/-- Facts: data or signalling for radio bearers not configured for SDT has become available during SDT; the UE has sent nonSDT-DataIndication since the current resume procedure for SDT began; it has uplink data for an SCG RLC entity, where it had none for any before. -/
def assistNonSdtData := fact "with data or signalling for radio bearers not configured for SDT become available during the SDT procedure"
def assistSaidNonSdt := fact "having sent nonSDT-DataIndication since the current resume procedure for SDT began"
def assistFreshUplink := fact "with uplink data for an SCG RLC entity, having had none before for any SCG RLC entity"
/-- Fact: the delay difference to a cell of neighCellInfoList has changed by more than threshPropDelayDiff since the last message with propagationDelayDifference. -/
def assistDelayMoved := fact "with a service link propagation delay difference changed by more than threshPropDelayDiff for a cell of neighCellInfoList since it last sent propagationDelayDifference"
def assistStateCases : List (Act × SiCase) :=
  assistRow "rlm-MeasRelaxationState" [("T346j", "rlm-RelaxtionReportingProhibitTimer")] (assistRelaxDue "RLM" "rlm-MeasRelaxationState" "rlm-RelaxationReportingConfig" "T346j") ++
  assistRow "bfd-MeasRelaxationState" [("T346k", "bfd-RelaxtionReportingProhibitTimer")] (assistRelaxDue "BFD" "bfd-MeasRelaxationState" "bfd-RelaxationReportingConfig" "T346k") ++
  assistPlainRow "nonSDT-DataIndication" [] (fun x => x.is sdtOngoing && x.is assistNonSdtData && x.isNot assistSaidNonSdt) ++
  assistPlainRow "uplinkData" [] (fun x => x.is reconfScgDeactivated && x.is assistFreshUplink) ++
  assistPlainRow "rrm-MeasRelaxationFulfilment" [] (fun x => x.is (assistSet "rrm-MeasRelaxationReportingConfig") && if x.is assistStationary then x.isNot assistSaidFulfilled || x.is assistLastUnfulfilled else x.is assistLastFulfilled) ++
  assistPlainRow "propagationDelayDifference" [] (fun x => x.is (assistSet "propDelayDiffReportConfig") && (x.isNot (assistSaid "propagationDelayDifference") || x.is assistDelayMoved))
/-- A UE starts the transmission of UEAssistanceInformation with one of these, and the timer named with it, in these cases and no other:
    the relaxation state of the RLM measurements of a cell group, T346j at rlm-RelaxtionReportingProhibitTimer, and that of the BFD measurements of its serving cells, T346k at bfd-RelaxtionReportingProhibitTimer: configured to report it, these measurements not stopped there, and none sent since it was configured to, or a state, in any serving cell for BFD, other than the one last reported and the timer of the cell group not running;
    that data or signalling for radio bearers not configured for SDT has come while the SDT procedure is ongoing: no nonSDT-DataIndication sent since the current resume procedure for SDT began;
    that it has uplink data on a DRB without an RLC bearer in the MCG: the SCG deactivated, and data for an SCG RLC entity where it had none before for any;
    the criterion for relaxing RRM measurements, if configured to send it: met for TSearchDeltaP-StationaryConnected, and not sent as true since it was configured to or last sent as false; not so met, and last sent as true;
    the service link propagation delay differences, if configured to: none sent since it was configured to, or the difference to a cell of neighCellInfoList changed by more than threshPropDelayDiff since the last message with them. -/
abbrev assistStateSteps : Rule (RrcDeed (assistStateCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistJudged x assistStateCases
  demands x := x.done = siDue x assistStateCases
  respected := assistStep (reconfOn (reconfStarts "T346j" "rlm-RelaxtionReportingProhibitTimer") "SCG") [assistSet "rlm-RelaxationReportingConfig" "SCG", assistSaid "rlm-MeasRelaxationState" "SCG", assistOther "rlm-MeasRelaxationState" "SCG", timerRuns "T346j"]
  broken := assistStep (assistProvides "nonSDT-DataIndication") [sdtOngoing, assistNonSdtData, assistSaidNonSdt]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistStateSteps.watch : Watch assistStateSteps where read := rrcDeeds (assistStateCases.map (·.1))

/-! ## Traffic, paths, relays, data collection, reference locations -/

/-- Fact: the UL traffic information of this QoS flow that the UE last sent has changed since. -/
def assistFlowChanged (flow : String) : Act := { verb := "has changed UL traffic information since it last sent it for the QoS flow", value := flow }
def assistTrafficMoved : SiCase := fun x => x.known.any fun a => a.verb == (assistFlowChanged "").verb && x.isNot (reconfOn (timerRuns "T346l") a.value)
/-- Facts: the UE has an available non-3GPP connection that it has not reported; that with a relay UE that it reported is not available. -/
def assistNewRelay := fact "with a new available non-3GPP connection"
def assistLostRelay := fact "with a non-3GPP connection to a relay UE that it reported and that is not available"
/-- Facts on the logging for network-side data collection: the memory reserved for it is full; the UE is in a low power state, which it has entered; the amount of logged data has reached loggedDataCollectionMemoryThreshold. -/
def assistMemoryFull := fact "with the memory reserved for the logging for network-side data collection full"
def assistPowerLow := fact "having entered a low power state"
def assistMemoryHigh := fact "with logged data for network-side data collection at or above loggedDataCollectionMemoryThreshold"
def assistThresholdSet := assistSet "loggedDataCollectionMemoryThreshold"
/-- The flight path may be told, whatever has changed in it: a new path after one was provided, and no threshold is configured. -/
def assistPathFree : SiCase := fun x => x.is setupFlightPath && x.isNot reconfFlightDistance && x.isNot reconfFlightTime && !reconfFlightDue x
def assistOtherCases : List (Act × SiCase) :=
  assistPlainRow "sl-UE-AssistanceInformationNR" [] (fun x => x.is (assistSet "sl-AssistanceConfigNR")) ++ assistPlainRow "sl-PRS-UE-AssistanceInformationNR" [] (fun x => x.is (assistSet "sl-PRS-AssistanceConfigNR")) ++
  assistPlainRow "flightPathInfoAvailable" [] (fun x => x.is (assistSet "aerial-FlightPathAvailabilityConfig") && reconfFlightDue x) ++
  assistPlainRow "ul-TrafficInfo" [] (fun x => x.is (assistSet "ul-TrafficInfoReportingConfig") && (x.isNot (assistSaid "ul-TrafficInfo") || assistTrafficMoved x)) ++
  assistPlainRow "n3c-RelayUE-InfoList" [] (fun x => x.is (assistSet "n3c-RelayUE-InfoReportConfig") && (x.isNot (assistSaid "n3c-RelayUE-InfoList") || x.is assistNewRelay || x.is assistLostRelay)) ++
  assistPlainRow "applicabilityReportList" [] (fun x => reconfApplicable x != []) ++
  assistPlainRow "loggedDataCollectionAssistance" [] (fun x => x.is (assistSet "loggedDataCollectionAssistanceConfig") && (x.is assistMemoryFull || x.is assistPowerLow || (x.is assistThresholdSet && x.is assistMemoryHigh))) ++
  assistPlainRow "assisted-SSB-MTC-MG-Report" [] (fun x => x.is (assistSet "assisted-SSB-MTC-MG-Config") && (x.isNot (assistSaid "assisted-SSB-MTC-MG-Report") || x.is (assistOther "assisted-SSB-MTC-MG-Report")))
/-- A UE starts the transmission of UEAssistanceInformation with one of these in these cases and no other:
    grant assistance information for NR sidelink communication, and that for NR sidelink positioning: whenever it is configured to provide it;
    the availability of flight path information, if configured to indicate it and if it has some: since it entered RRC_CONNECTED it has neither provided nor indicated any, or has a waypoint or a time of one that it has not provided, or has to remove one that it has provided, or has a waypoint moved by more than flightPathUpdateDistanceThr or a time changed by more than flightPathUpdateTimeThr, where that threshold is configured. Where neither is configured, the UE is free to tell of an updated path outside these cases;
    UL traffic information, if configured to: none sent since then, or a change since the last message with it for a QoS flow for which T346l does not run; the relay UEs reached over non-3GPP connections, if configured to: none sent since then, a new connection available, or that of a reported relay UE no longer available;
    applicability: the status of a configuration subject to the applicability determination procedure has changed since the last message with applicabilityReportList; a CSI-ReportConfig that has only configurationForBM-PredictionAndDataCollection, with a predicted reportQuantity-r19, does not count while disableApplicabilityCSI-ReportConfig is configured;
    the logging for network-side data collection, if configured with loggedDataCollectionAssistanceConfig: the memory for it has become full, or the UE has entered a low power state, or loggedDataCollectionMemoryThreshold is configured and the logged data has reached it;
    the closest reference locations, if configured to: none sent since then, in UEAssistanceInformation, RRCReconfigurationComplete or RRCResumeComplete, or other ones than those last sent. -/
abbrev assistOtherSteps : Rule (RrcDeed (assistOtherCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistJudged x assistOtherCases ∧ (x.isDeed (assistProvides "flightPathInfoAvailable") && x.is (assistSet "aerial-FlightPathAvailabilityConfig") && assistPathFree (x.retag [])) = false
  demands x := x.done = siDue x assistOtherCases
  respected := assistStep (assistProvides "ul-TrafficInfo") [assistSet "ul-TrafficInfoReportingConfig", assistSaid "ul-TrafficInfo", assistFlowChanged "1 5", assistFlowChanged "1 6", reconfOn (timerRuns "T346l") "1 5"]
  broken := assistStep (assistProvides "loggedDataCollectionAssistance") [assistSet "loggedDataCollectionAssistanceConfig", assistMemoryHigh]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistOtherSteps.watch : Watch assistOtherSteps where read := rrcDeeds (assistOtherCases.map (·.1))

/-! ## The subject -/

/-- Six UEs: one with a preference on DRX, one with IDC problems, one with two subscriptions, one that is overheated, one with data that SDT does not carry; each does what its table asks for. -/
def assistStepsScenario : List Event := siCourse
  [siPlay assistTurn [assistSet "drx-PreferenceConfig" "MCG", assistPrefers "drx-Preference" "MCG"] assistPowerCases,
   siPlay assistTurn [assistSet "candidateServingFreqListNR of idc-AssistanceConfig" "MCG", assistIdcOn assistFreqs] assistIdcCases,
   siPlay assistTurn [assistSet "musim-GapAssistanceConfig", assistPrefers assistGapList, assistSet "musim-CapabilityRestrictionConfig", assistCellsLimited] assistMusimCases,
   siPlay assistTurn [assistSet "overheatingAssistanceConfig", assistOverheated, assistSet "fbs-PreferenceReportingConfig", assistPrefers "fbs-Preference", timerRuns "T346q"] assistPreferenceCases,
   siPlay assistTurn [sdtOngoing, assistNonSdtData] assistStateCases,
   siPlay assistTurn [assistSet "sl-AssistanceConfigNR", assistSet "loggedDataCollectionAssistanceConfig", assistPowerLow] assistOtherCases]
def assistStepsSubject : Subject where
  title := "Which UE assistance information a UE sends, and with which timers"
  members := [⟨assistPowerSteps.watch⟩, ⟨assistIdcSteps.watch⟩, ⟨assistMusimSteps.watch⟩, ⟨assistPreferenceSteps.watch⟩, ⟨assistStateSteps.watch⟩, ⟨assistOtherSteps.watch⟩]
  scenario := assistStepsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
