import FiveG.NrRrc.ReconfMore

/-! The other configuration, the MUSIM gaps, the FR2 uplink gap, and the expiry of T348 (38.331 5.3.5.9, 5.3.5.9a, 5.3.5.13c, 5.3.5.19).

The fields of otherConfig stand beside those of the message, which has `otherConfig` too. An MUSIM gap is named by its musim-GapId: `("musim-GapToAddModList", "1")`, with the numbers `musim-GapRepetition of 1` and `Offset of 1`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## What the UE takes itself as configured to provide -/

/-- The fields of otherConfig that are set to setup or to release: what the UE is then to provide, the timers that the release stops, and whether both are of the cell group that the message configures. -/
def otherSwitches : List (String × String × List String × Bool) :=
  [("delayBudgetReportingConfig", "delay budget reports, to send", [t342], false), ("overheatingAssistanceConfig", "overheating assistance information, to provide", [t345], false),
   ("idc-AssistanceConfig", "IDC assistance information, to provide", [], false), ("drx-PreferenceConfig", "preference on DRX parameters for power saving and, if cell DTX/DRX is configured, on those of cell DTX/DRX for the PCell, to provide", ["T346a"], true),
   ("maxBW-PreferenceConfig", "preference on the maximum aggregated bandwidth for power saving, to provide", ["T346b"], true),
   ("maxCC-PreferenceConfig", "preference on the maximum number of secondary component carriers for power saving, to provide", ["T346c"], true),
   ("maxMIMO-LayerPreferenceConfig", "preference on the maximum number of MIMO layers for power saving, to provide", ["T346d"], true),
   ("minSchedulingOffsetPreferenceConfig", "preference on the minimum scheduling offset for cross-slot scheduling for power saving, to provide", ["T346e"], true),
   ("releasePreferenceConfig", "assistance information to leave RRC_CONNECTED, to provide", ["T346f"], false), ("lpwus-OffsetPreferenceConfig", "preference on the time offset for LP-WUS monitoring, to provide", ["T346p"], true),
   ("assisted-SSB-MTC-MG-Config", resumeLocations, [], false), ("musim-GapAssistanceConfig", "MUSIM assistance information for gap preference, to provide", ["T346h"], false),
   ("musim-LeaveAssistanceConfig", "MUSIM assistance information for leaving RRC_CONNECTED, to provide", [t346g], false),
   ("musim-CapabilityRestrictionConfig", "MUSIM assistance information for capability restriction, to provide", [t348, "T346n"], false),
   ("rlm-RelaxationReportingConfig", "relaxation state of RLM measurements, to report", ["T346j"], true), ("bfd-RelaxationReportingConfig", "relaxation state of BFD measurements, to report", ["T346k"], true),
   ("scg-DeactivationPreferenceConfig", "SCG deactivation preference, to provide", ["T346i"], false), ("propDelayDiffReportConfig", "service link propagation delay difference between the serving cell and neighbour cells, to provide", [], false),
   ("rrm-MeasRelaxationReportingConfig", "fulfilment of the criterion for relaxing RRM measurements, to report", [], false), ("multiRx-PreferenceReportingConfigFR2", "preference on multi-Rx operation for FR2, to provide", ["T346m"], false),
   ("ul-TrafficInfoReportingConfig", "UL traffic information, to provide", ["T346l"], false), ("gapOccasionCancelRatioReportConfig", "preference for the gap occasion cancellation ratio, to provide", ["T346o"], false),
   ("dataCollectionPreferenceConfig", "preference on radio measurement resources for UE-side data collection, to provide", [], false),
   ("loggedDataCollectionAssistanceConfig", "assistance information on the logging of radio measurements for network-side data collection, to report", [], false),
   ("fbs-PreferenceReportingConfig", "preference on L3 fast beam sweeping operation, to provide", ["T346q"], false)]
/-- The deed names the right cell group: the one that the message configures, or none for what is not of a cell group. -/
def otherOnRight (ofGroup : Bool) : SiCase := fun x => if ofGroup then rcfOnGroup x else x.deed.about.isEmpty
def otherSwitchCases : List (Act × SiCase) := otherSwitches.flatMap fun (f, what, _, g) =>
  [(resumeToProvide what, fun x => otherOnRight g x && resumeSetTo f setupValue x), (resumeNotToProvide what, fun x => otherOnRight g x && resumeSetOtherwise f setupValue x)]
/-- For each of these fields of otherConfig, the UE takes itself as configured to provide or report what the field is about when it is set to setup, and as not configured to do so when it is set to release; without the field it changes neither: delayBudgetReportingConfig, overheatingAssistanceConfig, idc-AssistanceConfig, releasePreferenceConfig (leaving RRC_CONNECTED), assisted-SSB-MTC-MG-Config (closest reference location), musim-GapAssistanceConfig, musim-LeaveAssistanceConfig, musim-CapabilityRestrictionConfig, scg-DeactivationPreferenceConfig, propDelayDiffReportConfig, rrm-MeasRelaxationReportingConfig, multiRx-PreferenceReportingConfigFR2, ul-TrafficInfoReportingConfig, gapOccasionCancelRatioReportConfig, dataCollectionPreferenceConfig, loggedDataCollectionAssistanceConfig and fbs-PreferenceReportingConfig;
    for the cell group that the message configures only: drx-PreferenceConfig, maxBW-PreferenceConfig, maxCC-PreferenceConfig, maxMIMO-LayerPreferenceConfig, minSchedulingOffsetPreferenceConfig, lpwus-OffsetPreferenceConfig, rlm-RelaxationReportingConfig and bfd-RelaxationReportingConfig.
    With fullConfig, which releases what the UE had, only what the message asks for is judged. -/
abbrev otherTakesSetup : Rule (RrcDeed (otherSwitchCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x otherSwitchCases []
  demands x := x.done = siDue x otherSwitchCases
  respected := reconfAt [("otherConfig", present), ("idc-AssistanceConfig", setupValue)] (resumeToProvide "IDC assistance information, to provide")
  broken := reconfAt [("otherConfig", present), ("drx-PreferenceConfig", releaseValue)] (resumeToProvide "preference on DRX parameters for power saving and, if cell DTX/DRX is configured, on those of cell DTX/DRX for the PCell, to provide")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTakesSetup.watch : Watch otherTakesSetup where read := rrcDeeds (otherSwitchCases.map (·.1))

/-- The timer runs, of the cell group that the deed names when it is one of a cell group. -/
def otherRuns (timer : String) (ofGroup : Bool) : SiCase := fun x => if ofGroup then reconfRuns x timer (reconfTimerGroup x) else x.runs timer
def otherTimerCases : List (Act × SiCase) := otherSwitches.flatMap fun (f, _, timers, g) => timers.map fun t => (stops t, fun x => otherOnRight g x && resumeSetOtherwise f setupValue x && otherRuns t g x)
/-- When one of these fields of otherConfig is set to release, and only then, the UE stops its timer, if it runs: delayBudgetReportingConfig T342, overheatingAssistanceConfig T345, releasePreferenceConfig T346f, musim-GapAssistanceConfig T346h, musim-LeaveAssistanceConfig T346g, musim-CapabilityRestrictionConfig T348 and T346n, scg-DeactivationPreferenceConfig T346i, multiRx-PreferenceReportingConfigFR2 T346m, ul-TrafficInfoReportingConfig all instances of T346l, gapOccasionCancelRatioReportConfig T346o, fbs-PreferenceReportingConfig T346q;
    for the cell group that the message configures: drx-PreferenceConfig T346a, maxBW-PreferenceConfig T346b, maxCC-PreferenceConfig T346c, maxMIMO-LayerPreferenceConfig T346d, minSchedulingOffsetPreferenceConfig T346e, lpwus-OffsetPreferenceConfig T346p, rlm-RelaxationReportingConfig T346j, bfd-RelaxationReportingConfig T346k.
    Another stop of T348, which 5.3.5.3 may ask for, and those of an MR-DC release in the same turn are not judged. -/
abbrev otherStopsTimers : Rule (RrcDeed (otherTimerCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ (!siDue x otherTimerCases && x.didEarlier (actsAs "5.3.5.10")) = false ∧ rcfJudged x otherTimerCases [stops t348]
  demands x := x.done = siDue x otherTimerCases
  respected := reconfAt [("otherConfig", present), ("maxCC-PreferenceConfig", releaseValue)] (reconfOn (stops "T346c") "SCG") [reconfOn (timerRuns "T346c") "SCG"] (way := reconfSrb3)
  broken := reconfAt [("otherConfig", present), ("overheatingAssistanceConfig", setupValue)] (stops t345) [timerRuns t345]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherStopsTimers.watch : Watch otherStopsTimers where read := rrcDeeds (otherTimerCases.map (·.1))

/-- The fields that are only there or not. With a fourth part `true`, the absence of the field from otherConfig takes the configuration away; the third part is the field that has to be set to setup for the first to count. -/
def otherMarks : List (String × String × String × Bool) :=
  [("maxBW-PreferenceConfigFR2-2", "preference on the maximum aggregated bandwidth for FR2-2 for power saving, to provide", "maxBW-PreferenceConfig", false),
   ("maxMIMO-LayerPreferenceConfigFR2-2", "preference on the maximum number of MIMO layers for FR2-2 for power saving, to provide", "maxMIMO-LayerPreferenceConfig", false),
   ("minSchedulingOffsetPreferenceConfigExt", "preference on the minimum scheduling offset for 480 and 960 kHz SCS for cross-slot scheduling for power saving, to provide", "minSchedulingOffsetPreferenceConfig", false),
   ("sl-AssistanceConfigNR", "configured grant assistance information for NR sidelink communication, to provide", "", false), ("aerial-FlightPathAvailabilityConfig", "availability of flight path information, to indicate", "", false),
   ("n3c-RelayUE-InfoReportConfig", "relay UE information with non-3GPP connections, to report", "", false),
   ("referenceTimePreferenceReporting", "preference in being provisioned with reference time information, to provide", "", true), ("ul-GapFR2-PreferenceConfig", "preference on FR2 UL gap, to provide", "", true),
   ("musim-GapPriorityAssistanceConfig", "MUSIM assistance information for gap priority, to provide", "", true)]
def otherMarkCases : List (Act × SiCase) := otherMarks.flatMap fun (f, what, outer, ends) =>
  (resumeToProvide what, fun x => otherOnRight (outer != "") x && x.message.has f && (outer == "" || x.message.says outer setupValue)) ::
  if ends then [(resumeNotToProvide what, fun x => otherOnRight false x && x.message.has "otherConfig" && !x.message.has f)] else []
/-- When otherConfig has one of these fields, and only then, the UE takes itself as configured to provide or report what it is about: sl-AssistanceConfigNR, aerial-FlightPathAvailabilityConfig, n3c-RelayUE-InfoReportConfig, referenceTimePreferenceReporting, ul-GapFR2-PreferenceConfig and musim-GapPriorityAssistanceConfig; for the cell group that the message configures, and only if the field named after it is set to setup in the same message: maxBW-PreferenceConfigFR2-2 (maxBW-PreferenceConfig), maxMIMO-LayerPreferenceConfigFR2-2 (maxMIMO-LayerPreferenceConfig) and minSchedulingOffsetPreferenceConfigExt (minSchedulingOffsetPreferenceConfig).
    When an otherConfig comes without referenceTimePreferenceReporting, ul-GapFR2-PreferenceConfig or musim-GapPriorityAssistanceConfig, and only then, it takes itself as not configured to provide what that one is about. -/
abbrev otherTakesPresence : Rule (RrcDeed (otherMarkCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x otherMarkCases []
  demands x := x.done = siDue x otherMarkCases
  respected := reconfAt [("otherConfig", present)] (resumeNotToProvide "preference on FR2 UL gap, to provide")
  broken := reconfAt [("otherConfig", present), ("maxBW-PreferenceConfigFR2-2", "true"), ("maxBW-PreferenceConfig", releaseValue)] (resumeToProvide "preference on the maximum aggregated bandwidth for FR2-2 for power saving, to provide")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTakesPresence.watch : Watch otherTakesPresence where read := rrcDeeds (otherMarkCases.map (·.1))

/-! ## Reports on successful handovers and PSCell changes -/

def otherHoReport := "successful handover information, to provide"
def otherBySn := "sn-InitiatedPSCellChange"
def otherT304Scg := "thresholdPercentageT304-SCG"
/-- Who configures the UE to give the information on a successful PSCell change or addition: the cell group of the otherConfig, the source PSCell, the target PSCell. -/
def otherPsCellReport (who : String) : String := "successful PSCell change or addition information, asked for by the " ++ who
/-- Fact: successPSCell-Config is already configured for the SCG. -/
def otherHasPsCellConfig := configuredWith "successPSCell-Config" "SCG"
def otherPsCellSet : SiCase := resumeSetTo "successPSCell-Config" setupValue
def otherSuccessCases : List (Act × SiCase) :=
  [(resumeToProvide otherHoReport, resumeSetTo "successHO-Config" setupValue), (resumeNotToProvide otherHoReport, resumeSetOtherwise "successHO-Config" setupValue),
   (resumeToProvide (otherPsCellReport "cell group"), fun x => otherPsCellSet x && !x.message.has otherBySn),
   (resumeToProvide (otherPsCellReport "source PSCell"), fun x => x.message.has otherBySn && ((otherPsCellSet x && !x.message.has otherT304Scg) || x.is otherHasPsCellConfig)),
   (resumeToProvide (otherPsCellReport "target PSCell"), fun x => otherPsCellSet x && x.message.has otherT304Scg),
   (resumeNotToProvide (otherPsCellReport "cell group"), resumeSetOtherwise "successPSCell-Config" setupValue)]
/-- An otherConfig without successHO-Config: see the comment of the rule. -/
def otherHoUnsaid {l : List Act} (x : RrcDeed l) : Bool := x.deed == resumeNotToProvide otherHoReport && x.message.has "otherConfig" && !x.message.has "successHO-Config"
/-- The UE takes itself as configured to provide the successful handover information when successHO-Config is set to setup, and as not configured to do so when it is set to release. When otherConfig leaves the field out, the words of the clause take the configuration away and the "Need M" of the field keeps it: neither is judged.
    With successPSCell-Config set to setup, it takes itself as configured to provide the information on a successful PSCell change or addition: by the cell group of the otherConfig if this has no sn-InitiatedPSCellChange; by the source PSCell if it has it and no thresholdPercentageT304-SCG; by the target PSCell if it has thresholdPercentageT304-SCG. It is also configured by the source PSCell when otherConfig has sn-InitiatedPSCellChange and successPSCell-Config is already configured for the SCG. With successPSCell-Config set to release, it is not configured by the cell group of the otherConfig any more. Each of these only in its case. -/
abbrev otherTakesSuccess : Rule (RrcDeed (otherSuccessCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ otherHoUnsaid x = false ∧ rcfJudged x otherSuccessCases []
  demands x := x.done = siDue x otherSuccessCases
  respected := reconfAt [("otherConfig", present), ("successPSCell-Config", setupValue), (otherT304Scg, "p40"), (otherBySn, "true")] (resumeToProvide (otherPsCellReport "target PSCell"))
  broken := reconfAt [("otherConfig", present), ("successPSCell-Config", setupValue), (otherT304Scg, "p40"), (otherBySn, "true")] (resumeToProvide (otherPsCellReport "source PSCell"))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTakesSuccess.watch : Watch otherTakesSuccess where read := rrcDeeds (otherSuccessCases.map (·.1))

/-! ## Location and radio measurements in later reports -/

/-- Fact: this field of otherConfig, for the cell group that the report belongs to, asks for these measurements. -/
def otherAsks (f : String) : Act := configuredWith f "for the cell group of the report"
/-- Fact: the configuration of the measurement report that the UE sends asks it to include what this field is about. -/
def otherReportAsks (f : String) : Act := configuredWith "measurement report that includes what an otherConfig field asks for" f
/-- The fields, each with the fact that there is something to include when the report is made, and the field of the report. -/
def otherLocations : List (String × Act × String) :=
  [("obtainCommonLocation", fact "with detailed location information available", "commonLocationInfo"), ("btNameList", fact "with Bluetooth measurement results available", "bt-LocationInfo"),
   ("wlanNameList", fact "with WLAN measurement results available", "wlan-LocationInfo"), ("sensorNameList", fact "with sensor measurement results available", "sensor-LocationInfo")]
/-- The report is one that this field is about. -/
def otherReports {l : List Act} (x : RrcDeed l) (f : String) : Bool :=
  (x.submits measurementReport && x.is (otherReportAsks f)) || x.submits scgFailureInformation ||
  (x.submits ueInformationResponse && (x.sent.has "rlf-Report" || (f == "obtainCommonLocation" && (x.sent.has "successHO-Report" || x.sent.has "successPSCell-Report"))))
def otherLocationDue {l : List Act} (x : RrcDeed l) : List String := (otherLocations.filter fun (f, there, _) => x.is (otherAsks f) && x.is there && otherReports x f).map (·.2.2)
def otherReportDeeds : List Act := [submission measurementReport, submission scgFailureInformation, submission ueInformationResponse]
/-- Once otherConfig has obtainCommonLocation, or btNameList, wlanNameList or sensorNameList set to setup, each later report of the associated cell group has the detailed location information, the Bluetooth, the WLAN or the sensor measurement results that are available when it is made. The reports are an RLF report, SCGFailureInformation, and a measurement report that is configured to include them; for the detailed location information, also a successful handover report and a report on a successful PSCell change or addition. What is not available is not asked for. -/
abbrev otherReportsCarryLocation : Rule (RrcDeed otherReportDeeds) where
  sources := [⟨"38.331", "5.3.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ otherLocationDue x ≠ []
  demands x := (otherLocationDue x).all x.sent.has = true
  respected := upon (meetsInRrc reestRlfScg) (submitsRrc { name := scgFailureInformation, fields := [("bt-LocationInfo", present)] }) [otherAsks "btNameList", fact "with Bluetooth measurement results available"]
  broken := gets { name := "UEInformationRequest" } (submitsRrc { name := ueInformationResponse, fields := [("rlf-Report", present)] }) [otherAsks "obtainCommonLocation", fact "with detailed location information available"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherReportsCarryLocation.watch : Watch otherReportsCarryLocation where read := rrcDeeds otherReportDeeds

/-! ## MUSIM gaps -/

def gapList := "musim-GapToAddModList"
def gapPriorities := "musim-GapToAddModListExt"
/-- Deeds: the UE sets up this gap pattern, a gap of which begins at this SFN and subframe, counted on the NR PCell for a MUSIM gap and as 5.3.5.13c says for the FR2 uplink gap; it sets the priority of a periodic MUSIM gap. -/
def gapSetup (what id : String) (sfn subframe : Nat) : Act := rcfAct ("setup of the " ++ what) id [] [("SFN", sfn), ("subframe", subframe)]
def gapPeriodic := "periodic MUSIM gap"
def gapAperiodic := "aperiodic MUSIM gap"
def gapFr2 := "FR2 UL gap"
def gapPriority (id value : String) : Act := rcfAct "setting of the priority of the periodic MUSIM gap" id [("gapPriority", value)]
/-- A number of the message, 0 when it is not there. -/
def gapNumber {l : List Act} (x : RrcDeed l) (f : String) : Nat := (x.message.number f).getD 0
/-- A gap that begins there follows the repetition in ms, by frames of 10 ms, and the offset. -/
def gapAligned (frames offset sfn subframe : Nat) : Bool := frames != 0 && sfn % frames == offset / 10 && subframe == offset % 10
def gapMusimSetup : SiCase := resumeSetTo "musim-GapConfig" setupValue
/-- With musim-GapConfig set to setup, the UE sets up the periodic MUSIM gap of each entry of musim-GapToAddModList, and no other. Each of its gaps begins at an SFN and a subframe of the NR PCell such that SFN mod T is Offset divided by 10 and rounded down, and the subframe is Offset mod 10, with T = musim-GapRepetition divided by 10. -/
abbrev gapMusimPeriodic : Rule (RrcDeed [rcfKind ("setup of the " ++ gapPeriodic)]) where
  sources := [⟨"38.331", "5.3.5.9a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := let id := (rcfEntry x).name; if gapMusimSetup (x.retag []) && (x.message.all gapList).contains id then x.done = true ∧ gapAligned (gapNumber x ("musim-GapRepetition of " ++ id) / 10) (gapNumber x ("Offset of " ++ id)) (((rcfEntry x).number "SFN").getD 0) (((rcfEntry x).number "subframe").getD 0) = true else x.done = false
  respected := gets { name := rrcReconfiguration, fields := [("musim-GapConfig", setupValue), (gapList, "1")], numbers := [("musim-GapRepetition of 1", 1280), ("Offset of 1", 73)] } (gapSetup gapPeriodic "1" 135 3)
  broken := gets { name := rrcReconfiguration, fields := [("musim-GapConfig", setupValue), (gapList, "1")], numbers := [("musim-GapRepetition of 1", 1280), ("Offset of 1", 73)] } (gapSetup gapPeriodic "1" 73 7)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapMusimPeriodic.watch : Watch gapMusimPeriodic where read := rrcDeeds [rcfKind ("setup of the " ++ gapPeriodic)]

/-- With musim-GapConfig set to setup and musim-AperiodicGap in it, and only then, the UE sets up the aperiodic MUSIM gap, which begins at the SFN and the subframe of the NR PCell that starting-SFN and startingSubframe of musim-Starting-SFN-AndSubframe give. -/
abbrev gapMusimAperiodic : Rule (RrcDeed [rcfKind ("setup of the " ++ gapAperiodic)]) where
  sources := [⟨"38.331", "5.3.5.9a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := if gapMusimSetup (x.retag []) && x.message.has "musim-AperiodicGap" then x.done = true ∧ (rcfEntry x).number "SFN" = x.message.number "starting-SFN" ∧ (rcfEntry x).number "subframe" = x.message.number "startingSubframe" else x.done = false
  respected := gets { name := rrcReconfiguration, fields := [("musim-GapConfig", setupValue), ("musim-AperiodicGap", present)], numbers := [("starting-SFN", 200), ("startingSubframe", 4)] } (gapSetup gapAperiodic "" 200 4)
  broken := gets { name := rrcReconfiguration, fields := [("musim-GapConfig", setupValue), ("musim-AperiodicGap", present)], numbers := [("starting-SFN", 200), ("startingSubframe", 4)] } (gapSetup gapAperiodic "" 201 4)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapMusimAperiodic.watch : Watch gapMusimAperiodic where read := rrcDeeds [rcfKind ("setup of the " ++ gapAperiodic)]

/-- With musim-GapConfig set to setup and musim-GapToAddModListExt in it, the UE gives each periodic MUSIM gap of musim-GapToAddModList the priority at the same place of that list; it gives no other priority. -/
abbrev gapMusimPriority : Rule (RrcDeed [rcfKind "setting of the priority of the periodic MUSIM gap"]) where
  sources := [⟨"38.331", "5.3.5.9a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := (x.done && (gapMusimSetup (x.retag []) == false || ((x.message.all gapList).zip ((x.message.all gapPriorities).map some)).contains ((rcfEntry x).name, (rcfEntry x).get "gapPriority") == false)) = false ∧ (x.done = false → ((gapMusimSetup (x.retag []) && ((x.message.all gapList).zip ((x.message.all gapPriorities).map some)).contains ((rcfEntry x).name, (rcfEntry x).get "gapPriority")) = false))
  respected := reconfAt [("musim-GapConfig", setupValue), (gapList, "2"), (gapList, "1"), (gapPriorities, "5"), (gapPriorities, "9")] (gapPriority "1" "9")
  broken := reconfAt [("musim-GapConfig", setupValue), (gapList, "2"), (gapList, "1"), (gapPriorities, "5"), (gapPriorities, "9")] (gapPriority "1" "5")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapMusimPriority.watch : Watch gapMusimPriority where read := rrcDeeds [rcfKind "setting of the priority of the periodic MUSIM gap"]

def gapMusimCases : List (Act × SiCase) :=
  [(releasing "periodic MUSIM gap configuration of a musim-GapId", fun x => gapMusimSetup x && (x.message.all "musim-GapToReleaseList").contains (reconfItem x)),
   (carriesOut "keeping of all colliding MUSIM gaps as in 38.133", fun x => gapMusimSetup x && x.message.has "musim-GapKeep"), (releasing "MUSIM gap configuration", resumeSetTo "musim-GapConfig" releaseValue)]
/-- With musim-GapConfig set to setup, the UE releases the periodic MUSIM gap of each musim-GapId of musim-GapToReleaseList and, if musim-GapKeep is there, keeps all colliding MUSIM gaps as 38.133 says; with musim-GapConfig set to release, it releases the whole MUSIM gap configuration. Each of these only in its case. -/
abbrev gapMusimReleases : Rule (RrcDeed (gapMusimCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.9a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x gapMusimCases []
  demands x := x.done = siDue x gapMusimCases
  respected := reconfAt [("musim-GapConfig", setupValue), ("musim-GapToReleaseList", "3")] (reconfOn (releasing "periodic MUSIM gap configuration of a musim-GapId") "3")
  broken := reconfAt [("musim-GapConfig", setupValue), ("musim-GapToReleaseList", "3")] (reconfOn (releasing "periodic MUSIM gap configuration of a musim-GapId") "2")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapMusimReleases.watch : Watch gapMusimReleases where read := rrcDeeds (gapMusimCases.map (·.1))

/-! ## The FR2 uplink gap -/

/-- Fact: an FR2 uplink gap configuration is set up. -/
def gapHasFr2 := configuredWith "FR2 UL gap configuration"
def gapFr2Release := releasing "FR2 UL gap configuration"
def gapFr2Cases : List (Act × SiCase) := [(gapFr2Release, fun x => resumeSetTo "ul-GapFR2-Config" releaseValue x || (resumeSetTo "ul-GapFR2-Config" setupValue x && x.is gapHasFr2))]
/-- The UE releases its FR2 uplink gap configuration when ul-GapFR2-Config is set to release, and when it is set to setup while the UE has one; not otherwise. -/
abbrev gapFr2Releases : Rule (RrcDeed (gapFr2Cases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13c"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x gapFr2Cases []
  demands x := x.done = siDue x gapFr2Cases
  respected := reconfAt [("ul-GapFR2-Config", setupValue)] gapFr2Release [gapHasFr2]
  broken := reconfAt [("ul-GapFR2-Config", releaseValue)] gapFr2Release [gapHasFr2] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapFr2Releases.watch : Watch gapFr2Releases where read := rrcDeeds (gapFr2Cases.map (·.1))

/-- The subframe of a gap of this repetition (`ugrp`, in ms) and offset: with 5 ms, there are two in each frame. -/
def gapFr2Aligned (ugrp offset sfn subframe : Nat) : Bool :=
  let t := (ugrp + 9) / 10
  t != 0 && sfn % t == offset / 10 && (if ugrp > 5 then subframe == offset % 10 else subframe == offset || subframe == offset + 5)
/-- With ul-GapFR2-Config set to setup, and only then, the UE sets up the FR2 uplink gap, after it has released the one that it had. Each gap begins at an SFN and a subframe such that SFN mod T is gapOffset divided by 10 and rounded down, with T = UGRP divided by 10 and rounded up, and the subframe is gapOffset mod 10 if the UGRP is larger than 5 ms, otherwise gapOffset or gapOffset + 5. -/
abbrev gapFr2SetsUp : Rule (RrcDeed [rcfKind ("setup of the " ++ gapFr2)]) where
  sources := [⟨"38.331", "5.3.5.13c"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := if resumeSetTo "ul-GapFR2-Config" setupValue (x.retag []) then x.done = true ∧ (x.is gapHasFr2 = true → x.didEarlier gapFr2Release = true) ∧ gapFr2Aligned (gapNumber x "ugrp") (gapNumber x "gapOffset") (((rcfEntry x).number "SFN").getD 0) (((rcfEntry x).number "subframe").getD 0) = true else x.done = false
  respected := gets { name := rrcReconfiguration, fields := [("ul-GapFR2-Config", setupValue)], numbers := [("ugrp", 5), ("gapOffset", 2)] } (gapSetup gapFr2 "" 11 7)
  broken := gets { name := rrcReconfiguration, fields := [("ul-GapFR2-Config", setupValue)], numbers := [("ugrp", 20), ("gapOffset", 12)] } (gapSetup gapFr2 "" 12 2)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapFr2SetsUp.watch : Watch gapFr2SetsUp where read := rrcDeeds [rcfKind ("setup of the " ++ gapFr2)]

/-! ## The expiry of T348 -/

/-- The stored value that says which restriction the last UEAssistanceInformation with musim-CapRestriction gave. -/
def otherLastRestriction := "musim-CapRestriction of the last UEAssistanceInformation that had it"
def otherRestricts (r : String) : Act := reconfOn (applying "temporary UE capability restriction") r
/-- When T348 expires, the UE may apply the temporary capability restriction that its last UEAssistanceInformation with musim-CapRestriction indicated. -/
abbrev otherMayRestrict : Rule (RrcDeed [applying "temporary UE capability restriction"]) where
  sources := [⟨"38.331", "5.3.5.19"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.after (expires t348) ∧ x.value otherLastRestriction = some (reconfItem x)
  demands x := x.done = true
  respected := siWithValues (upon (expires t348) (otherRestricts "a")) [(otherLastRestriction, "a")]
  broken := siWithValues (upon (expires t348) (otherRestricts "a") (done := false)) [(otherLastRestriction, "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherMayRestrict.watch : Watch otherMayRestrict where read := rrcDeeds [applying "temporary UE capability restriction"]

/-- The temporary capability restriction that the UE applies when T348 expires is the one that its last UEAssistanceInformation with musim-CapRestriction indicated, and not another. -/
abbrev otherRestrictsAsSaid : Rule (RrcDeed [applying "temporary UE capability restriction"]) where
  sources := [⟨"38.331", "5.3.5.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t348) ∧ x.value otherLastRestriction ≠ some (reconfItem x)
  demands x := x.done = false
  respected := siWithValues (upon (expires t348) (otherRestricts "b") (done := false)) [(otherLastRestriction, "a")]
  broken := siWithValues (upon (expires t348) (otherRestricts "b")) [(otherLastRestriction, "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRestrictsAsSaid.watch : Watch otherRestrictsAsSaid where read := rrcDeeds [applying "temporary UE capability restriction"]

theorem otherMayRestrict_apart_otherRestrictsAsSaid : Apart otherMayRestrict otherRestrictsAsSaid := ⟨fun _ h k => k.2 h.2⟩

/-! ## The subjects -/

/-- A UE gets setups and releases on SRB1; another gets, on SRB3, the release of the preferences of its SCG; a third gets the configuration of reports on PSCell changes. -/
def otherConfigScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("otherConfig", present), ("maxBW-PreferenceConfig", setupValue), ("maxBW-PreferenceConfigFR2-2", "true"), ("overheatingAssistanceConfig", releaseValue), ("musim-CapabilityRestrictionConfig", releaseValue)])) [asSecurityOn, timerRuns t345, timerRuns t348] [otherSwitchCases, otherTimerCases, otherMarkCases],
   reconfTurn (receivesRrc (reconfMsg [("otherConfig", present), ("drx-PreferenceConfig", releaseValue)]) reconfSrb3) [asSecurityOn, timerRuns "T346a", reconfOn (timerRuns "T346a") "SCG"] [otherTimerCases] ["SCG"],
   reconfTurn (receivesRrc (reconfMsg [("otherConfig", present), ("successHO-Config", setupValue), ("successPSCell-Config", setupValue), (otherBySn, "true")])) [asSecurityOn] [otherSuccessCases]]
def otherConfigSubject : Subject where
  title := "What the other configuration makes the UE provide"
  members := [⟨otherTakesSetup.watch⟩, ⟨otherStopsTimers.watch⟩, ⟨otherTakesPresence.watch⟩, ⟨otherTakesSuccess.watch⟩]
  scenario := otherConfigScenario
  together := Or.inr (by decide +kernel)

/-- A UE reports a failure of its SCG with what it has; then its T348 expires. -/
def otherReportScenario : List Event := siCourse
  [rcfTurn (meetsInRrc reestRlfScg) [otherAsks "obtainCommonLocation", otherAsks "wlanNameList", fact "with detailed location information available", timerRuns t348] [submitsRrc { name := scgFailureInformation, fields := [("commonLocationInfo", present)] }] ++
   rcfTurn (expires t348) [] [otherRestricts "a"] [otherRestricts "b"] [(otherLastRestriction, "a")]]
def otherReportSubject : Subject where
  title := "Location in later reports, and the capability restriction after T348"
  members := [⟨otherReportsCarryLocation.watch⟩, ⟨otherMayRestrict.watch⟩, ⟨otherRestrictsAsSaid.watch⟩]
  scenario := otherReportScenario
  together := Or.inr (by decide +kernel)

/-- A UE gets a periodic and an aperiodic gap, with a priority; another gets a new FR2 uplink gap instead of the one it has; a third loses all its MUSIM gaps. -/
def gapMusimScenario : List Event := siCourse
  [rcfTurn (receivesRrc { name := rrcReconfiguration, fields := [("musim-GapConfig", setupValue), (gapList, "1"), (gapPriorities, "4"), ("musim-GapToReleaseList", "2"), ("musim-AperiodicGap", present)], numbers := [("musim-GapRepetition of 1", 640), ("Offset of 1", 25), ("starting-SFN", 8), ("startingSubframe", 0)] }) []
     [reconfOn (releasing "periodic MUSIM gap configuration of a musim-GapId") "2", gapSetup gapPeriodic "1" 66 5, gapPriority "1" "4", gapSetup gapAperiodic "" 8 0] [gapFr2Release],
   rcfTurn (receivesRrc { name := rrcReconfiguration, fields := [("ul-GapFR2-Config", setupValue)], numbers := [("ugrp", 160), ("gapOffset", 31)] }) [gapHasFr2] [gapFr2Release, gapSetup gapFr2 "" 19 1],
   reconfTurn (receivesRrc (reconfMsg [("musim-GapConfig", releaseValue)])) [asSecurityOn] [gapMusimCases]]
def gapMusimSubject : Subject where
  title := "MUSIM gaps and FR2 uplink gap"
  members := [⟨gapMusimPeriodic.watch⟩, ⟨gapMusimAperiodic.watch⟩, ⟨gapMusimPriority.watch⟩, ⟨gapMusimReleases.watch⟩, ⟨gapFr2Releases.watch⟩, ⟨gapFr2SetsUp.watch⟩]
  scenario := gapMusimScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
