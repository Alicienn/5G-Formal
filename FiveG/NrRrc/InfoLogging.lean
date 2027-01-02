import FiveG.NrRrc.FailContent
import FiveG.NrRrc.ResumeComplete
import FiveG.NrRrc.FailReport

/-! Logged measurements (38.331 5.5a): their configuration, its release, and the logging in RRC_IDLE and RRC_INACTIVE. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires isOff)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc campedNormally inAnyCellSelection)

def loggedMeasurementConfiguration := "LoggedMeasurementConfiguration"
def logConfig := "VarLogMeasConfig"
def logReport := "VarLogMeasReport"

/-! ## The configuration -/

/-- The network configures the logging of measurements only for a UE in RRC_CONNECTED that is capable of it. -/
abbrev logConfiguredInConnected : Rule (RrcDeed [submission loggedMeasurementConfiguration]) where
  sources := [⟨"38.331", "5.5a.1.1"⟩, ⟨"38.331", "5.5a.1.2"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.done = true
  demands x := x.inState connectedState = true ∧ x.is (networkSees "UE capable of logged measurements") = true
  respected := siOn (meetsInRrc "need for logged measurements") (submitsRrc { name := loggedMeasurementConfiguration }) [inRrc connectedState, networkSees "UE capable of logged measurements"]
  broken := siOn (meetsInRrc "need for logged measurements") (submitsRrc { name := loggedMeasurementConfiguration }) [inRrc inactiveState, networkSees "UE capable of logged measurements"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logConfiguredInConnected.watch : Watch logConfiguredInConnected where read := rrcDeeds [submission loggedMeasurementConfiguration]

/-- Deeds: the UE stores this field of the message in this variable; sets the list of identities of VarLogMeasReport to this. -/
def logStores (field var : String) : Act := { storing field with value := var }
def logSnpnList := "snpn-ConfigID-List of VarLogMeasReport"
def logPlmnList := "plmn-IdentityList of VarLogMeasReport"
def logInSnpn : SiCase := siAll [establishmentSnpnMode]
def logStoreCases : List (Act × SiCase) :=
  [(actsAs "5.5a.2", siAlways)] ++ ["loggingDuration", "reportType"].map (fun f => (logStores f logConfig, siAlways)) ++
  ["areaConfiguration", "bt-NameList", "wlan-NameList", "sensor-NameList", "earlyMeasIndication", "areaConfigurationNTN-List"].map (fun f => (logStores f logConfig, siField f)) ++
  ["absoluteTimeInfo", "traceReference", "traceRecordingSessionRef", "tce-Id"].map (fun f => (logStores f logReport, siAlways)) ++ [(logStores "sigLoggedMeasType" logReport, siField "sigLoggedMeasType"),
   (setsValue logSnpnList "current registered SNPN and those of snpn-ConfigList", fun x => logInSnpn x && x.message.has "snpn-ConfigList"), (setsValue logSnpnList "current registered SNPN", fun x => logInSnpn x && !x.message.has "snpn-ConfigList"),
   (setsValue logPlmnList "RPLMN and the PLMNs of plmn-IdentityList", fun x => !logInSnpn x && x.message.has "plmn-IdentityList"), (setsValue logPlmnList "RPLMN", fun x => !logInSnpn x && !x.message.has "plmn-IdentityList"),
   (starts t330, siAlways), (carriesOut "setting of the duration of T330 to loggingDuration", siAlways)]
/-- On LoggedMeasurementConfiguration, the UE discards the configuration and the information that it has, as 5.5a.2 says, and stores what it received. In VarLogMeasConfig: loggingDuration and reportType, and, each if included, areaConfiguration, bt-NameList, wlan-NameList, sensor-NameList, earlyMeasIndication and areaConfigurationNTN-List. In VarLogMeasReport: absoluteTimeInfo, traceReference, traceRecordingSessionRef and tce-Id, and sigLoggedMeasType if included.
    In SNPN access mode it sets snpn-ConfigID-List of VarLogMeasReport to the registered SNPN, with those of snpn-ConfigList if the message has it. Otherwise it sets plmn-IdentityList to the RPLMN, with the PLMNs of plmn-IdentityList if the message has it. It starts T330 with the value of loggingDuration. None of these fields is stored when it is absent, and no other list is set. -/
abbrev logStoresConfiguration : Rule (RrcDeed (logStoreCases.map (·.1))) where
  sources := [⟨"38.331", "5.5a.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got loggedMeasurementConfiguration = true ∧ siInCases x logStoreCases
  demands x := x.done = siDue x logStoreCases
  respected := gets { name := loggedMeasurementConfiguration, fields := [("plmn-IdentityList", "00102")] } (setsValue logPlmnList "RPLMN and the PLMNs of plmn-IdentityList")
  broken := gets { name := loggedMeasurementConfiguration, fields := [("plmn-IdentityList", "00102")] } (setsValue logPlmnList "RPLMN and the PLMNs of plmn-IdentityList") [establishmentSnpnMode]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logStoresConfiguration.watch : Watch logStoresConfiguration where read := rrcDeeds (logStoreCases.map (·.1))

/-- The old configuration and information go before anything of the new message is stored. -/
abbrev logDiscardsFirst : Rule (RrcDeed [actsAs "5.5a.2"]) where
  sources := [⟨"38.331", "5.5a.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got loggedMeasurementConfiguration = true ∧ x.done = true
  demands x := x.earlier.all (fun a => a.verb != (storing "").verb && a.verb != (setsValue "" "").verb && a != starts t330) = true
  respected := siOn (receivesRrc { name := loggedMeasurementConfiguration }) (actsAs "5.5a.2")
  broken := siAfterDeeds (siOn (receivesRrc { name := loggedMeasurementConfiguration }) (actsAs "5.5a.2")) [logStores "reportType" logConfig]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logDiscardsFirst.watch : Watch logDiscardsFirst where read := rrcDeeds [actsAs "5.5a.2"]

/-! ## The end of the configuration -/

/-- Causes: the UE receives a logged measurement configuration in another RAT; it is switched off; it is deregistered; the memory for the logged information is full; 48 hours have passed since T330 expired. -/
def logOtherRat := meetsInRrc "logged measurement configuration received in another RAT"
def logPowerOff := meetsInRrc "power off"
def logDeregistered := meetsInRrc "deregistration"
def logFull := meetsInRrc "memory reserved for the logged measurement information full"
def logOld := meetsInRrc "48 hours since the expiry of T330"
def logReleases : SiCase := fun x => x.got loggedMeasurementConfiguration || [logOtherRat, logPowerOff, logDeregistered].contains x.cause
def logEndCases : List (Act × SiCase) :=
  [(stops t330, fun x => x.runs t330 && (logReleases x || x.cause == logFull)), (releasing logConfig, fun x => x.is (hasInfoIn logConfig) && (logReleases x || x.cause == logFull || x.after (expires t330))), (releasing logReport, fun x => x.is (hasInfoIn logReport) && logReleases x)]
/-- The UE releases the logged measurement configuration when it receives another one, in NR or in another RAT, when it is switched off and when it is deregistered: it stops T330 if it runs, and releases VarLogMeasConfig and VarLogMeasReport, if stored. When T330 expires it releases VarLogMeasConfig, and keeps VarLogMeasReport. When the memory for the logged information is full, it stops T330 and does as at its expiry. It does none of this on another cause, except that it may discard the report after 48 hours. -/
abbrev logEnds : Rule (RrcDeed (logEndCases.map (·.1))) where
  sources := [⟨"38.331", "5.5a.2.1"⟩, ⟨"38.331", "5.5a.2.2"⟩, ⟨"38.331", "5.5a.1.4"⟩, ⟨"38.331", "5.5a.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = logOld ∧ x.isDeed (releasing logReport)) = false ∧ siInCases x logEndCases
  demands x := x.done = siDue x logEndCases
  respected := siOn (expires t330) (releasing logConfig) [hasInfoIn logConfig, hasInfoIn logReport]
  broken := siOn (expires t330) (releasing logReport) [hasInfoIn logConfig, hasInfoIn logReport]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logEnds.watch : Watch logEnds where read := rrcDeeds (logEndCases.map (·.1))

/-- From 48 hours after the expiry of T330, the UE may release VarLogMeasReport. -/
abbrev logMayDiscard : Rule (RrcDeed [releasing logReport]) where
  sources := [⟨"38.331", "5.5a.1.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.cause = logOld
  demands x := x.done = true
  respected := siOn logOld (releasing logReport) [hasInfoIn logReport]
  broken := siOn logOld (releasing logReport) [hasInfoIn logReport] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logMayDiscard.watch : Watch logMayDiscard where read := rrcDeeds [releasing logReport]

/-! ## When the UE logs -/

/-- Causes: a logging interval of loggingInterval ends; the UE passes from the any cell selection state to camped normally in NR. Deed: the UE logs the measurements. -/
def logTick := meetsInRrc "end of a logging interval"
def logBack := meetsInRrc "transition from any cell selection state to camped normally state in NR"
def logLogs := carriesOut "logging of the available measurements"
/-- What VarLogMeasConfig has. -/
def logHas (field : String) : Act := hasInfoIn logConfig field
def logReportType := "reportType of VarLogMeasConfig"
def logEventType := "eventType of VarLogMeasConfig"
def logIs (type event : String) : SiCase := fun x => x.value logReportType == some type && (type == "periodical" || x.value logEventType == some event)
/-- Facts: the UE checks a geographic area for logged MDT, as its capability says; its location is available; it is in one of the areas of areaConfigurationNTN-List. -/
def logNtnCheck := supporting "geographic area scope checking for logged MDT"
def logInNtnArea := fact "in an area of areaConfigurationNTN-List"
def logInterval : SiCase := fun x => x.is (logHas "areaConfigurationNTN-List") && x.is logNtnCheck
/-- Nothing is logged for this interval: the UE is outside all the geographic areas, or does not know where it is. -/
def logSkips : SiCase := fun x => logInterval x && !(x.is resumeLocationKnown && x.is logInNtnArea)
/-- Facts: the cell where the UE camps, or the last suitable cell where it camped, is in the area of areaConfig, cag-ConfigList or snpn-ConfigList of areaConfiguration; on a cell of NR. -/
def logServingCell := "the cell where the UE camps"
def logLastSuitable := "the last suitable cell"
def logInArea (cell : String) : Act := { verb := "has in the area of areaConfiguration of VarLogMeasConfig", name := cell }
def logOnNr := fact "on an NR cell"
def logAreaAllows (cell : String) : SiCase := fun x => x.isNot (logHas "areaConfiguration") || logInterval x || x.is (logInArea cell)
def logCamped : SiCase := fun x => x.is campedNormally && x.is logOnNr && x.is setupLogsForNetwork && logAreaAllows logServingCell x
def logSuspended := fact "with measurement logging suspended"
/-- Fact: the IDC problems that made the UE suspend the logging were resolved during the last interval. -/
def logIdcOver := fact "with the IDC problems resolved during the last logging interval"
def logL1Met := fact "meeting the conditions of eventL1"
def logActive : SiCase := fun x => x.runs t330 && x.isNot sdtOngoing && siIdleOrInactive x
def logPerforms : SiCase := fun x => logActive x && !logSkips x && (x.isNot logSuspended || (x.cause == logTick && x.is logIdcOver)) &&
  ((x.cause == logTick && ((logIs "periodical" "" x && (x.is inAnyCellSelection || logCamped x)) || (logIs "eventTriggered" "outOfCoverage" x && x.is inAnyCellSelection) || (logIs "eventTriggered" "eventL1" x && logCamped x && x.is logL1Met))) ||
   (x.cause == logBack && logIs "eventTriggered" "outOfCoverage" x && x.is setupLogsForNetwork && logAreaAllows logServingCell x))
def logWhenCases : List (Act × SiCase) := [(resuming "measurement logging", fun x => logActive x && x.cause == logTick && x.is logSuspended && x.is logIdcOver), (logLogs, logPerforms)]
/-- The UE logs while T330 runs, in RRC_IDLE or RRC_INACTIVE and outside SDT, and only so, at the end of each interval of loggingInterval, in these cases.
    With the reportType periodical: in any cell selection state; or camped normally on an NR cell, with the RPLMN in plmn-IdentityList or the registered SNPN in snpn-ConfigID-List of VarLogMeasReport, and in an allowed area.
    With eventTriggered and outOfCoverage: in any cell selection state only; and also once when it passes from this state to camped normally in NR, with the same conditions on the network and the area.
    With eventTriggered and eventL1: camped normally on an NR cell with these same conditions, and only when those of eventL1 are met.
    The area is allowed without areaConfiguration in VarLogMeasConfig, with areaConfigurationNTN-List there and the support of the geographic check, or if the cell is in the area of areaConfig, cag-ConfigList or snpn-ConfigList.
    With areaConfigurationNTN-List and this support, it logs nothing for an interval when its location is outside all these areas or not available. While the logging is suspended it logs nothing, until the IDC problems are resolved during an interval: it then resumes. -/
abbrev logWhen : Rule (RrcDeed (logWhenCases.map (·.1))) where
  sources := [⟨"38.331", "5.5a.3.1"⟩, ⟨"38.331", "5.5a.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = logTick ∨ x.cause = logBack) ∧ siInCases x logWhenCases
  demands x := x.done = siDue x logWhenCases
  respected := siWithValues (siOn logTick logLogs [inRrc idleState, timerRuns t330, campedNormally, logOnNr, setupLogsForNetwork]) [(logReportType, "periodical")]
  broken := siWithValues (siOn logTick logLogs [inRrc idleState, timerRuns t330, campedNormally, logOnNr, setupLogsForNetwork]) [(logReportType, "eventTriggered"), (logEventType, "outOfCoverage")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logWhen.watch : Watch logWhen where read := rrcDeeds (logWhenCases.map (·.1))

/-! ## What an entry holds -/

/-- Facts: the UE detected IDC problems, not resolved since, during the last logging interval; on a frequency of interFreqTargetInfo or on an inter-RAT frequency. measResultServingCell in VarLogMeasReport is not empty. -/
def logIdc := fact "having detected IDC problems during the last logging interval, and not resolved them"
def logIdcThere := fact "having had these IDC problems on a frequency of interFreqTargetInfo or on an inter-RAT frequency"
def logServingStored := hasInfoIn logReport "measResultServingCell"
def logIdcCounts : SiCase := fun x => x.is logIdc && (x.isNot (logHas "interFreqTargetInfo") || x.is logIdcThere)
/-- Facts: location information came during the last interval; the UE, which re-selects with slice-based priorities, could not camp during it on a suitable cell that supports the NSAG of the highest priority; the RPLMN, or the registered SNPN, when it entered the any cell selection state is in the list of VarLogMeasReport. -/
def logNewLocation := fact "with location information that came during the last logging interval"
def logNsagMissed := fact "having failed during the last logging interval to camp on a suitable cell that supports the NSAG of the highest priority"
def logNetworkThen := fact "with the RPLMN or SNPN registered on entering the any cell selection state in the list of VarLogMeasReport"
def logPut (field value : String) : Act := setsValue (field ++ " of the logged entry") value
def logByEvent : SiCase := fun x => x.value logReportType == some "eventTriggered" && x.is logNetworkThen && logAreaAllows logLastSuitable x
/-- The three cells that an entry may name, each in its case. -/
def logCells : List (String × SiCase) :=
  [("last suitable cell where the UE camped", fun x => x.is inAnyCellSelection && logByEvent x), ("last logged cell where the UE camped", fun x => x.is inAnyCellSelection && !logByEvent x && x.value logReportType == some "periodical"), ("cell where the UE camps", fun x => x.isNot inAnyCellSelection)]
def logEntryCases : List (Act × SiCase) :=
  [(logPut "inDeviceCoexDetected" "true", fun x => logIdcCounts x && x.is logServingStored), (suspending "measurement logging from the next logging interval", fun x => logIdcCounts x && x.is logServingStored), (suspending "measurement logging", fun x => logIdcCounts x && x.isNot logServingStored),
   (logPut "relativeTimeStamp" "time since the logged measurement configuration was received", siAlways), (logPut "locationInfo" "location, as in 5.3.3.7", siAll [logNewLocation]), (logPut "anyCellSelectionDetected" "true", siAll [inAnyCellSelection]),
   (logPut "nsag-ID" "NSAG ID of the highest priority from upper layers, of the last failed attempt", siAll [logNsagMissed]), (logPut "reselectedCellId" "cell re-selected after the last failed attempt, before the any cell selection state", siAll [logNsagMissed, inAnyCellSelection]),
   (logPut "reselectedCellId" "cell re-selected after the last failed attempt", fun x => x.is logNsagMissed && x.isNot inAnyCellSelection)] ++
  logCells.flatMap (fun (c, due) => [(logPut "servCellIdentity" ("global cell identity of the " ++ c), due), (logPut "measResultServingCell" ("quantities of the " ++ c), due)]) ++ [(carriesOut "inclusion in the logged entry of the available optional fields of each neighbour cell", siAlways)]
/-- When it logs, the UE sets these fields of the entry, each only in its case.
    If it detected IDC problems during the last interval and did not resolve them, on a frequency of interFreqTargetInfo or an inter-RAT one when interFreqTargetInfo is configured, on any otherwise: with measResultServingCell already in VarLogMeasReport it includes inDeviceCoexDetected and suspends the logging from the next interval; without, it suspends the logging.
    relativeTimeStamp is the time since the configuration was received; locationInfo is there if location information came during the interval; anyCellSelectionDetected, in any cell selection state. If it re-selects with slice-based priorities and could not camp during the interval on a suitable cell that supports the NSAG of the highest priority, nsag-ID and reselectedCellId name this NSAG and the cell that it then re-selected.
    servCellIdentity and measResultServingCell are, outside the any cell selection state, of the cell where it camps; in this state, of the last suitable cell, with eventTriggered, if the RPLMN or SNPN registered on entering the state is in the list of VarLogMeasReport and this cell is in an allowed area; and of the last logged cell with periodical. -/
abbrev logEntry : Rule (RrcDeed (logEntryCases.map (·.1))) where
  sources := [⟨"38.331", "5.5a.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier logLogs = true ∧ siInCases x logEntryCases
  demands x := x.done = siDue x logEntryCases
  respected := siAfterDeeds (siWithValues (siOn logTick (logPut "servCellIdentity" "global cell identity of the last logged cell where the UE camped") [inAnyCellSelection]) [(logReportType, "periodical")]) [logLogs]
  broken := siAfterDeeds (siWithValues (siOn logTick (logPut "servCellIdentity" "global cell identity of the last suitable cell where the UE camped") [inAnyCellSelection]) [(logReportType, "periodical")]) [logLogs]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logEntry.watch : Watch logEntry where read := rrcDeeds (logEntryCases.map (·.1))

/-! ## The neighbour cells of an entry -/

def logNearEutra := "measResultNeighCellListEUTRA"
/-- Fact: this frequency is in this list: SIB4, SIB5, `interFreqTargetInfo`, or a list of VarMeasIdleConfig; or it is the serving one. -/
def logFreqIn (place frequency : String) : Act := { verb := "has the frequency in", name := place, value := frequency }
def logServingFreq := "the NR serving cell"
/-- The frequencies whose cells the UE logs, in this list. -/
def logFreqCounts (list frequency : String) : SiCase := fun x =>
  let here (p : String) : Bool := x.is (logFreqIn p frequency)
  let early := x.is (logHas "earlyMeasIndication")
  if list == failNeighbours then here logServingFreq || ((here "SIB4" || (early && here "measIdleCarrierListNR")) && (x.isNot (logHas "interFreqTargetInfo") || here "interFreqTargetInfo"))
  else here "SIB5" || (early && here "measIdleCarrierListEUTRA")
def logMost (x : RrcDeed []) (list frequency : String) : Nat := if list == failNeighbours && x.is (logFreqIn logServingFreq frequency) then 6 else 3
/-- The best cells by the criterion of the re-selection: the candidates are the facts `failItem` with the number "ranking". -/
def logListRight {l : List Act} (x : RrcDeed l) : Bool :=
  let list := x.deed.name
  let items := (failItems x list).filter fun m => (m.get "frequency").getD "" == failFrequency x
  let said := (unpack x.deed.about : RrcMessage).all "item"
  if logFreqCounts list (failFrequency x) (x.retag []) && !items.isEmpty then x.done && !said.isEmpty && said.length ≤ logMost (x.retag []) list (failFrequency x) && failOrdered [["ranking"]] items said else !x.done
/-- When it logs, the UE puts in measResultNeighCells the neighbour cells whose measurements came during the last interval, if there are some, in decreasing order of the ranking criterion of the cell re-selection: at most 6 on the NR serving frequency, and at most 3 on each other NR or inter-RAT frequency. The other frequencies are, for NR, those of SIB4 and, with earlyMeasIndication in VarLogMeasConfig, those of measIdleCarrierListNR, but only those that are in interFreqTargetInfo if it is configured; for E-UTRA, those of SIB5 and, with earlyMeasIndication, those of measIdleCarrierListEUTRA. It logs no cell of another frequency. -/
abbrev logNeighbours : Rule (RrcDeed [FiveG.NrIdle.kind (failLists failNeighbours []), FiveG.NrIdle.kind (failLists logNearEutra [])]) where
  sources := [⟨"38.331", "5.5a.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier logLogs = true
  demands x := logListRight x = true
  respected := siAfterDeeds (siOn logTick (failListsOn failNeighbours "300" ["7", "5"]) [logFreqIn "SIB4" "300", failItem failNeighbours "5" [("ranking", 40)] [("frequency", "300")], failItem failNeighbours "7" [("ranking", 60)] [("frequency", "300")]]) [logLogs]
  broken := siAfterDeeds (siOn logTick (failListsOn failNeighbours "300" ["7"]) [logFreqIn "SIB4" "300", logHas "interFreqTargetInfo", failItem failNeighbours "7" [("ranking", 60)] [("frequency", "300")]]) [logLogs]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def logNeighbours.watch : Watch logNeighbours where read := rrcDeeds [FiveG.NrIdle.kind (failLists failNeighbours []), FiveG.NrIdle.kind (failLists logNearEutra [])]

/-! ## The subjects -/

def logNetworkSubject : Subject where
  title := "Logged measurements: the network"
  members := [⟨logConfiguredInConnected.watch⟩]
  scenario := FiveG.Nas.story 1 "gNB" (aNetwork ++ knowing [inRrc connectedState, networkSees "UE capable of logged measurements"] ++ uponCause (meetsInRrc "need for logged measurements") [submitsRrc { name := loggedMeasurementConfiguration }])
  together := Or.inr (by decide +kernel)
/-- The full memory and the expiry of T330 end the logging of two UEs; the first discards its report two days later. -/
def logConfiguredScenario : List Event := siCourse
  [siPlay (receivesRrc { name := loggedMeasurementConfiguration, fields := [("bt-NameList", "b"), ("plmn-IdentityList", "00102")] }) [inRrc connectedState] (logStoreCases ++ logEndCases) ++ siPlay (expires t330) [hasInfoIn logConfig, hasInfoIn logReport] logEndCases ++ siPlay logOld [] [(releasing logReport, siAlways)],
   siPlay logFull [inRrc idleState, timerRuns t330, hasInfoIn logConfig, hasInfoIn logReport] logEndCases]
def logConfiguredSubject : Subject where
  title := "Logged measurement configuration"
  members := [⟨logStoresConfiguration.watch⟩, ⟨logDiscardsFirst.watch⟩, ⟨logEnds.watch⟩, ⟨logMayDiscard.watch⟩]
  scenario := logConfiguredScenario
  together := Or.inr (by decide +kernel)

/-- A UE logs periodically in any cell selection state and has an IDC problem; another logs the neighbours of its cell. -/
def logLoggingScenario : List Event := siCourse
  [siPlay logTick [inRrc idleState, timerRuns t330, inAnyCellSelection, logIdc] (logWhenCases ++ logEntryCases) [(logReportType, "periodical")] [logLogs],
   siPlain logTick [inRrc inactiveState, timerRuns t330, campedNormally, logOnNr, setupLogsForNetwork, logFreqIn "SIB5" "9", failItem logNearEutra "3" [("ranking", 5)] [("frequency", "9")]] [logLogs, failListsOn logNearEutra "9" ["3"]] [resuming "measurement logging"] [(logReportType, "periodical")]]
def logLoggingSubject : Subject where
  title := "Logging of measurements"
  members := [⟨logWhen.watch⟩, ⟨logEntry.watch⟩, ⟨logNeighbours.watch⟩]
  scenario := logLoggingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
