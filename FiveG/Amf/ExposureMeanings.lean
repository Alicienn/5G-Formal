import FiveG.Amf.ExposureServices

/-! What the values of the event exposure service of the AMF mean: the flags, the enumerations, and attributes that are not there (29.518 6.2.6.2, 6.2.6.3). Each table gives two rules: the sender writes the value that has the meaning, and the receiver takes this meaning from the value. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)

/-! ## Flags -/

/-- The flags on subscriptions, areas and reports. Each is false when it is absent, but for `active`, which is always there.
From: 29.518 6.2.6.2 -/
def exposureFlags : List AmfFlag := [
  ⟨"AmfEventSubscription", "anyUE", "the subscription is for any UE", "the subscription is not for any UE", true⟩, ⟨"AmfEventSubscription", "termNotifyInd", "the end of the subscription is to be notified", "the end of the subscription is not to be notified", true⟩,
  ⟨"AmfEvent", "immediateFlag", "a report of the current value is wanted at once", "the first report comes when the event is detected", true⟩,
  ⟨"AmfEvent", "reportUeReachable", "the target AMF tells the subscriber when the UE becomes reachable", "the target AMF is silent until the next trigger is detected", true⟩,
  ⟨"AmfEvent", "udmDetectInd", "the UDM detects that the UE is reachable", "the UDM does not detect that the UE is reachable", true⟩, ⟨"AmfEvent", "idleStatusInd", "the idle status is wanted", "the idle status is not wanted", true⟩,
  ⟨"AmfEvent", "adjustAoIOnRa", "the AMF may adjust the area of interest to the registration area", "the area of interest stays as it is", true⟩,
  ⟨"AmfEvent", "ranTimingSynchroStatusChange", "changes of the timing synchronisation status of the RAN are subscribed to", "changes of the timing synchronisation status of the RAN are not subscribed to", true⟩,
  ⟨"AmfEventState", "active", "the event goes on to generate reports", "the event generates no more reports", false⟩, ⟨"AmfCreateEventSubscription", "udrRestartInd", "the UDM subscribes because the data of the UDR were restored", "the subscription is an ordinary one", true⟩,
  ⟨"TargetArea", "anyTa", "any tracking area is meant", "the tracking areas are those of the lists", true⟩, ⟨"SupportedSnssai", "restrictionInd", "the slice is restricted at the AMF", "the slice is not restricted at the AMF", true⟩,
  ⟨"UeInAreaFilter", "aerialSrvDnnInd", "only UEs with PDU sessions to DNNs for aerial service count", "the DNNs of the PDU sessions of the UEs do not matter", true⟩, ⟨"UeInAreaFilter", "ueIdOmitInd", "the identities of the UEs are left out of the reports", "the identities of the UEs are not left out of the reports", true⟩]
/-- Each flag is a flag in the table of its type. -/
example : exposureFlags.all (fun f => (rowsIn exposureObjects f.type).any fun r => r.name == f.field && r.form matches .flagValue) = true := by decide +kernel

/-- The sender who wants to say something with a flag on a subscription, an event, an area or a slice writes the value that means it (`flagMeanings exposureFlags`). A flag that may be absent is false then. -/
abbrev flagsOfEventExposureAreWrittenWithTheirMeaning : Rule (CommonValue "flags of event exposure are written with their meaning") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.7"⟩, ⟨"29.518", "6.2.6.2.12"⟩, ⟨"29.518", "6.2.6.2.24"⟩, ⟨"29.518", "6.2.6.2.26"⟩, ⟨"29.518", "6.2.6.2.27"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (flagMeanings exposureFlags) x).isEmpty
  demands x := saysWhatIsWanted (flagMeanings exposureFlags) x
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\",\"immediateFlag\":true}", known := [("meaning of immediateFlag", "a report of the current value is wanted at once")] }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\"}", known := [("meaning of immediateFlag", "a report of the current value is wanted at once")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfEventExposureAreWrittenWithTheirMeaning.watch : Watch flagsOfEventExposureAreWrittenWithTheirMeaning where read := exposureValues "flags of event exposure are written with their meaning"

/-- The receiver takes from a flag on a subscription, an event, an area or a slice what the table says (`flagMeanings exposureFlags`). A flag that may be absent is false then. -/
abbrev flagsOfEventExposureAreReadWithTheirMeaning : Rule (CommonConclusion "flags of event exposure are read with their meaning") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.7"⟩, ⟨"29.518", "6.2.6.2.12"⟩, ⟨"29.518", "6.2.6.2.24"⟩, ⟨"29.518", "6.2.6.2.26"⟩, ⟨"29.518", "6.2.6.2.27"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (flagMeanings exposureFlags) x).isEmpty
  demands x := (meaningsRead (flagMeanings exposureFlags) x).any fun m => x.result == m.says
  respected := { type := "SupportedSnssai", value := readJson "{\"sNssai\":{\"sst\":1}}", field := "restrictionInd", result := "the slice is not restricted at the AMF" }
  broken := { type := "SupportedSnssai", value := readJson "{\"sNssai\":{\"sst\":1}}", field := "restrictionInd", result := "the slice is restricted at the AMF" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfEventExposureAreReadWithTheirMeaning.watch : Watch flagsOfEventExposureAreReadWithTheirMeaning where read := commonConclusions "flags of event exposure are read with their meaning"

/-- The flag of a dispersion area, whose meaning the table only recommends.
From: 29.518 6.2.6.2.31 -/
def dispersionFlags : List AmfFlag := [⟨"DispersionArea", "n3gaInd", "UEs count for non-3GPP access", "UEs do not count for non-3GPP access", true⟩]

/-- The consumer that wants to say whether the UEs count for non-3GPP access should write the value of `n3gaInd` that means it: true when they do, false or nothing when they do not. -/
abbrev dispersionFlagShouldBeWrittenWithItsMeaning : Rule (CommonValue "dispersion flag should be written with its meaning") where
  sources := [⟨"29.518", "6.2.6.2.31"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := !(meantIn (flagMeanings dispersionFlags) x).isEmpty
  demands x := saysWhatIsWanted (flagMeanings dispersionFlags) x
  respected := { type := "DispersionArea", value := readJson "{\"n3gaInd\":true}", known := [("meaning of n3gaInd", "UEs count for non-3GPP access")] }
  broken := { type := "DispersionArea", value := readJson "{\"n3gaInd\":false}", known := [("meaning of n3gaInd", "UEs count for non-3GPP access")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dispersionFlagShouldBeWrittenWithItsMeaning.watch : Watch dispersionFlagShouldBeWrittenWithItsMeaning where read := exposureValues "dispersion flag should be written with its meaning"

/-- The AMF should take `n3gaInd` as the table says: with true, the UEs count for non-3GPP access; with false or nothing, they do not. -/
abbrev dispersionFlagShouldBeReadWithItsMeaning : Rule (CommonConclusion "dispersion flag should be read with its meaning") where
  sources := [⟨"29.518", "6.2.6.2.31"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := !(meaningsRead (flagMeanings dispersionFlags) x).isEmpty
  demands x := (meaningsRead (flagMeanings dispersionFlags) x).any fun m => x.result == m.says
  respected := { type := "DispersionArea", value := readJson "{\"taiList\":[]}", field := "n3gaInd", result := "UEs do not count for non-3GPP access" }
  broken := { type := "DispersionArea", value := readJson "{\"taiList\":[]}", field := "n3gaInd", result := "UEs count for non-3GPP access" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dispersionFlagShouldBeReadWithItsMeaning.watch : Watch dispersionFlagShouldBeReadWithItsMeaning where read := commonConclusions "dispersion flag should be read with its meaning"

/-! ## Attributes that are not there -/

/-- What the absence of an attribute that is not a flag means, in an object where the conditions of `case` hold.
From: 29.518 6.2.6.2 -/
structure NamfSilence where
  type : String
  field : String
  case : List String
  says : String
def exposureSilences : List NamfSilence := [
  ⟨"AmfEventSubscription", "options", [], "the events are reported once"⟩,
  ⟨"AmfEvent", "locationFilterList", [isEvent "LOCATION_REPORT"], "each change of the tracking area is reported"⟩, ⟨"AmfEvent", "locationTrendsFilterList", [isEvent "UE_LOCATION_TRENDS"], "the trends of the location are reported by tracking area"⟩,
  ⟨"AmfEvent", "reachabilityFilter", [isEvent "REACHABILITY_REPORT"], "the changes of the reachability state of the UE are subscribed to"⟩,
  ⟨"AmfEvent", "notifyForSupiList", [isEvent "PRESENCE_IN_AOI_REPORT", notSo (has "notifyForGroupList")], "the events of the area are reported for any UE"⟩, ⟨"AmfEvent", "notifyForGroupList", [isEvent "PRESENCE_IN_AOI_REPORT", notSo (has "notifyForSupiList")], "the events of the area are reported for any UE"⟩,
  ⟨"AmfEvent", "notifyForSnssaiDnnList", [isEvent "PRESENCE_IN_AOI_REPORT"], "the DNNs and the slices of the PDU sessions do not matter for the events of the area"⟩,
  ⟨"Trajectory", "acceptableDeviationTime", [], "a UE that leaves its trajectory is reported after 0 seconds"⟩,
  ⟨"AmfTimerInfo", "dnn", [notSo (has "snssai")], "the timer applies to the access of the UE"⟩, ⟨"AmfTimerInfo", "snssai", [notSo (has "dnn")], "the timer applies to the access of the UE"⟩]
/-- The rows of this table for an attribute that the value does not have. -/
def silencesRead {a : String} (l : List NamfSilence) (x : CommonConclusion a) : List NamfSilence := l.filter fun s => s.type == x.type && s.field == x.field && !x.value.has x.field && SmPolicy.caseHolds x.value [] s.case
/-- Each row is about an attribute of its type that may be absent. -/
example : exposureSilences.all (fun s => (rowsIn exposureObjects s.type).any fun r => r.name == s.field && !r.mandatory) = true := by decide +kernel

/-- The receiver takes from the absence of an attribute what the table says (`exposureSilences`): a subscription without options is reported once; without filters, the changes or the trends of the location go by tracking area, the reachability is that of the state of the UE, and the events of an area are reported for any UE, whatever its PDU sessions; a trajectory without a time of deviation has one of 0 seconds; a timer with neither a DNN nor a slice applies to the access of the UE. -/
abbrev absencesInEventExposureHaveTheirMeaning : Rule (CommonConclusion "absences in event exposure have their meaning") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.37"⟩, ⟨"29.518", "6.2.6.2.45"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(silencesRead exposureSilences x).isEmpty
  demands x := (silencesRead exposureSilences x).any fun s => x.result == s.says
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\"}", field := "locationFilterList", result := "each change of the tracking area is reported" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\"}", field := "locationFilterList", result := "each change of the cell is reported" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absencesInEventExposureHaveTheirMeaning.watch : Watch absencesInEventExposureHaveTheirMeaning where read := commonConclusions "absences in event exposure have their meaning"

/-! ## Enumerations -/

/-- The sender who wants to say something with a value of an enumeration on subscriptions to events writes the value that means it (`meaningsIn subscriptionEnumerations`). -/
abbrev valuesOfEventSubscriptionsAreWrittenWithTheirMeaning : Rule (CommonValue "values of event subscriptions are written with their meaning") where
  sources := [⟨"29.518", "6.2.6.3.3"⟩, ⟨"29.518", "6.2.6.3.4"⟩, ⟨"29.518", "6.2.6.3.5"⟩, ⟨"29.518", "6.2.6.3.13"⟩, ⟨"29.518", "6.2.6.3.14"⟩, ⟨"29.518", "6.2.6.3.17"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := !(meantIn (meaningsIn subscriptionEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn subscriptionEnumerations) x
  respected := { type := "LocationFilter", value := readJson "\"GLI\"", known := [("meaning", "each change of the global line identity is reported")] }
  broken := { type := "LocationFilter", value := readJson "\"TAI\"", known := [("meaning", "each change of the global line identity is reported")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfEventSubscriptionsAreWrittenWithTheirMeaning.watch : Watch valuesOfEventSubscriptionsAreWrittenWithTheirMeaning where read := exposureValues "values of event subscriptions are written with their meaning"

/-- The receiver takes from a value of an enumeration on subscriptions to events what the table says (`meaningsIn subscriptionEnumerations`). -/
abbrev valuesOfEventSubscriptionsAreReadWithTheirMeaning : Rule (CommonConclusion "values of event subscriptions are read with their meaning") where
  sources := [⟨"29.518", "6.2.6.3.3"⟩, ⟨"29.518", "6.2.6.3.4"⟩, ⟨"29.518", "6.2.6.3.5"⟩, ⟨"29.518", "6.2.6.3.13"⟩, ⟨"29.518", "6.2.6.3.14"⟩, ⟨"29.518", "6.2.6.3.17"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := !(meaningsRead (meaningsIn subscriptionEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn subscriptionEnumerations) x).any fun m => x.result == m.says
  respected := { type := "AmfEventTrigger", value := readJson "\"ONE_TIME\"", field := "", result := "the event is reported once, and its subscription ends then" }
  broken := { type := "AmfEventTrigger", value := readJson "\"ONE_TIME\"", field := "", result := "the event is reported each time until its subscription ends" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfEventSubscriptionsAreReadWithTheirMeaning.watch : Watch valuesOfEventSubscriptionsAreReadWithTheirMeaning where read := commonConclusions "values of event subscriptions are read with their meaning"

/-- A value of an enumeration on subscriptions to events is one of those in its table (`subscriptionEnumerations`). -/
abbrev valuesOfEventSubscriptionsAreInTheirTable : Rule (CommonValue "values of event subscriptions are in their table") where
  sources := [⟨"29.518", "6.2.6.3.3"⟩, ⟨"29.518", "6.2.6.3.4"⟩, ⟨"29.518", "6.2.6.3.5"⟩, ⟨"29.518", "6.2.6.3.13"⟩, ⟨"29.518", "6.2.6.3.14"⟩, ⟨"29.518", "6.2.6.3.17"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := subscriptionEnumerations.any fun e => e.name == x.type
  demands x := exposureBook.fitsType x.type x.value
  respected := { type := "UeType", value := readJson "\"AERIAL_UE\"" }
  broken := { type := "UeType", value := readJson "\"AERIAL\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfEventSubscriptionsAreInTheirTable.watch : Watch valuesOfEventSubscriptionsAreInTheirTable where read := exposureValues "values of event subscriptions are in their table"

/-- The meanings that an AMF gives: without the 5GS user state that says that the AMF has none, which only others send. -/
def amfReportMeanings : List PolicyMeaning := (meaningsIn reportEnumerations).filter fun m => m.written != "NOT_PROVIDED_FROM_AMF"

/-- The AMF that wants to say something with a value of an enumeration on reports of events writes the value that means it (`amfReportMeanings`). -/
abbrev valuesOfEventReportsAreWrittenWithTheirMeaning : Rule (CommonValue "values of event reports are written with their meaning") where
  sources := [⟨"29.518", "6.2.6.3.7"⟩, ⟨"29.518", "6.2.6.3.9"⟩, ⟨"29.518", "6.2.6.3.10"⟩, ⟨"29.518", "6.2.6.3.11"⟩, ⟨"29.518", "6.2.6.3.12"⟩, ⟨"29.518", "6.2.6.3.15"⟩, ⟨"29.518", "6.2.6.3.16"⟩,
    ⟨"29.518", "6.2.6.3.17"⟩, ⟨"29.518", "6.2.6.3.19"⟩, ⟨"29.518", "6.2.6.3.20"⟩, ⟨"29.518", "6.2.6.3.21"⟩, ⟨"29.518", "6.2.6.3.22"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meantIn amfReportMeanings x).isEmpty
  demands x := saysWhatIsWanted amfReportMeanings x
  respected := { type := "CmState", value := readJson "\"IDLE\"", known := [("meaning", "the UE is idle")] }
  broken := { type := "CmState", value := readJson "\"CONNECTED\"", known := [("meaning", "the UE is idle")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfEventReportsAreWrittenWithTheirMeaning.watch : Watch valuesOfEventReportsAreWrittenWithTheirMeaning where read := exposureValues "values of event reports are written with their meaning"

/-- The receiver takes from a value of an enumeration on reports of events what the table says (`meaningsIn reportEnumerations`). -/
abbrev valuesOfEventReportsAreReadWithTheirMeaning : Rule (CommonConclusion "values of event reports are read with their meaning") where
  sources := [⟨"29.518", "6.2.6.3.7"⟩, ⟨"29.518", "6.2.6.3.9"⟩, ⟨"29.518", "6.2.6.3.10"⟩, ⟨"29.518", "6.2.6.3.11"⟩, ⟨"29.518", "6.2.6.3.12"⟩, ⟨"29.518", "6.2.6.3.15"⟩, ⟨"29.518", "6.2.6.3.16"⟩,
    ⟨"29.518", "6.2.6.3.17"⟩, ⟨"29.518", "6.2.6.3.19"⟩, ⟨"29.518", "6.2.6.3.20"⟩, ⟨"29.518", "6.2.6.3.21"⟩, ⟨"29.518", "6.2.6.3.22"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := !(meaningsRead (meaningsIn reportEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn reportEnumerations) x).any fun m => x.result == m.says
  respected := { type := "RmState", value := readJson "\"DEREGISTERED\"", field := "", result := "the UE is not registered" }
  broken := { type := "RmState", value := readJson "\"DEREGISTERED\"", field := "", result := "the UE is registered" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfEventReportsAreReadWithTheirMeaning.watch : Watch valuesOfEventReportsAreReadWithTheirMeaning where read := commonConclusions "values of event reports are read with their meaning"

/-- A value of an enumeration on reports of events is one of those in its table (`reportEnumerations`). -/
abbrev valuesOfEventReportsAreInTheirTable : Rule (CommonValue "values of event reports are in their table") where
  sources := [⟨"29.518", "6.2.6.3.7"⟩, ⟨"29.518", "6.2.6.3.9"⟩, ⟨"29.518", "6.2.6.3.10"⟩, ⟨"29.518", "6.2.6.3.11"⟩, ⟨"29.518", "6.2.6.3.12"⟩, ⟨"29.518", "6.2.6.3.15"⟩, ⟨"29.518", "6.2.6.3.16"⟩,
    ⟨"29.518", "6.2.6.3.17"⟩, ⟨"29.518", "6.2.6.3.19"⟩, ⟨"29.518", "6.2.6.3.20"⟩, ⟨"29.518", "6.2.6.3.21"⟩, ⟨"29.518", "6.2.6.3.22"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := reportEnumerations.any fun e => e.name == x.type
  demands x := exposureBook.fitsType x.type x.value
  respected := { type := "UeReachability", value := readJson "\"REGULATORY_ONLY\"" }
  broken := { type := "UeReachability", value := readJson "\"SLEEPING\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfEventReportsAreInTheirTable.watch : Watch valuesOfEventReportsAreInTheirTable where read := exposureValues "values of event reports are in their table"

/-- An AMF does not send the 5GS user state `NOT_PROVIDED_FROM_AMF`: this value is for other functions. -/
abbrev amfSendsNoMissingUserState : Rule (CommonValue "amf sends no missing user state") where
  sources := [⟨"29.518", "6.2.6.3.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "5GsUserStateInfo" && x.value.has "5gsUserState"
  demands x := (x.text "5gsUserState" == "NOT_PROVIDED_FROM_AMF") == false
  respected := { type := "5GsUserStateInfo", value := readJson "{\"5gsUserState\":\"DEREGISTERED\",\"accessType\":\"3GPP_ACCESS\"}" }
  broken := { type := "5GsUserStateInfo", value := readJson "{\"5gsUserState\":\"NOT_PROVIDED_FROM_AMF\",\"accessType\":\"3GPP_ACCESS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSendsNoMissingUserState.watch : Watch amfSendsNoMissingUserState where read := exposureValues "amf sends no missing user state"

end FiveG.Amf
