import FiveG.Amf.ProceduresServices

/-! The events of the AMF that a network function can subscribe to: for each, whose events they are, how they are reported, what a subscription and a report have, and when the AMF reports; then who owns a subscription to one UE, to a group and to any UE (29.518 5.3.1). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## The events -/

/-- An event of the AMF. `targets`: whose events a subscription may be for; `triggers`: how they can be reported; `inputs`, `report`: what the event of a subscription, with its options, and a report have, where one of each list is enough; `namesUe`: a report says whose event it is; `filters`: what a subscription may add.
From: 29.518 5.3.1.2
Also: 29.518 6.2.6.2.3, 29.518 6.2.6.2.5, for the names of the attributes -/
structure AmfEventKind where
  type : String
  targets : List String
  triggers : List String
  inputs : List (List String)
  report : List (List String)
  namesUe : Bool
  filters : List String
/-- The events of the AMF. Where the text says that the signalling measurements are for any UE and then asks for the identity of a UE or of a group, all three targets stand here. -/
def amfEventKinds : List AmfEventKind := [
  ⟨"LOCATION_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "CONTINUOUS", "PERIODIC"], [], [["location"]], true, ["locationFilterList", "immediateFlag"]⟩,
  ⟨"PRESENCE_IN_AOI_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "CONTINUOUS"], [["areaList", "presenceInfoList"]], [["areaList"]], true, ["adjustAoIOnRa", "ranTimingSynchroStatusChange", "notifyForSupiList", "notifyForGroupList", "notifyForSnssaiDnnList", "immediateFlag", "uePosCapRequestedInd"]⟩,
  ⟨"TIMEZONE_REPORT", ["one UE", "a group"], ["ONE_TIME", "CONTINUOUS"], [], [["timezone"]], true, ["immediateFlag"]⟩,
  ⟨"ACCESS_TYPE_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "CONTINUOUS"], [], [["accessTypeList"]], true, ["areaList", "immediateFlag"]⟩,
  ⟨"REGISTRATION_STATE_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "CONTINUOUS"], [], [["rmInfoList"]], true, ["areaList", "immediateFlag"]⟩,
  ⟨"CONNECTIVITY_STATE_REPORT", ["one UE", "a group"], ["ONE_TIME", "CONTINUOUS"], [], [["cmInfoList"]], true, ["immediateFlag"]⟩,
  ⟨"REACHABILITY_REPORT", ["one UE", "a group"], ["ONE_TIME", "CONTINUOUS"], [], [["reachability"]], true, ["reachabilityFilter", "immediateFlag"]⟩,
  ⟨"COMMUNICATION_FAILURE_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "CONTINUOUS"], [], [["commFailure"]], true, ["areaList"]⟩,
  ⟨"UES_IN_AREA_REPORT", ["any UE"], ["ONE_TIME", "CONTINUOUS", "PERIODIC"], [["areaList", "presenceInfoList"]], [["numberOfUes"]], false, ["ueInAreaFilter", "immediateFlag", "reportingThreshold"]⟩,
  ⟨"LOSS_OF_CONNECTIVITY", ["one UE", "a group"], ["ONE_TIME", "CONTINUOUS"], [], [], true, ["immediateFlag"]⟩,
  ⟨"5GS_USER_STATE_REPORT", ["one UE"], ["ONE_TIME"], [], [["5gsUserStateList"]], true, []⟩,
  ⟨"AVAILABILITY_AFTER_DDN_FAILURE", ["one UE", "a group"], ["ONE_TIME", "CONTINUOUS"], [], [], true, []⟩,
  ⟨"TYPE_ALLOCATION_CODE_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "CONTINUOUS"], [], [["typeCode"]], true, ["areaList"]⟩,
  ⟨"FREQUENT_MOBILITY_REGISTRATION_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "CONTINUOUS"], [["expiry"]], [["registrationNumber"]], true, ["areaList"]⟩,
  ⟨"SNSSAI_TA_MAPPING_REPORT", ["any UE"], ["ONE_TIME", "CONTINUOUS"], [["targetArea"]], [["snssaiTaiList"]], false, ["snssaiFilter"]⟩,
  ⟨"UE_ACCESS_BEHAVIOR_TRENDS", ["one UE", "a group"], ["PERIODIC"], [["expiry"]], [["ueAccessBehaviorTrends"]], true, []⟩,
  ⟨"UE_LOCATION_TRENDS", ["one UE", "a group"], ["PERIODIC"], [["expiry"], ["dispersionArea"]], [["ueLocationTrends"]], true, []⟩,
  ⟨"UE_MM_TRANSACTION_REPORT", ["one UE", "a group"], ["PERIODIC"], [["expiry"], ["dispersionArea", "snssaiFilter"]], [["mmTransLocationReportList", "mmTransSliceReportList"]], true, []⟩,
  ⟨"TRAJECTORY_TRACKING_REPORT", ["one UE"], ["ONE_TIME", "CONTINUOUS"], [["assignTrajectory"]], [["trajRepReason"], ["tai"]], true, []⟩,
  ⟨"SIGNALLING_MEASUREMENT_REPORT", ["one UE", "a group", "any UE"], ["ONE_TIME", "PERIODIC"], [["twList", "expiry", "repPeriod"]], [["signallingMeasurementInfo"]], false, []⟩,
  ⟨"SIGNALLING_MEASUREMENT_UE_RELATED_REPORT", ["one UE", "a group"], ["ONE_TIME", "PERIODIC"], [["twList", "expiry", "repPeriod"]], [["signallingMeasurementUeRelatedInfo"]], false, []⟩,
  ⟨"ALTITUDE_REPORT", ["one UE"], ["CONTINUOUS"], [["uavAltitudeReportingConfig"]], [["altitude", "uavAltRptFailureInd"]], true, []⟩]
def eventKindsOf (e : Json) : List AmfEventKind := amfEventKinds.filter fun k => textAt e "type" == some k.type
def eventHasAll (l : List (List String)) (es : List Json) : Bool := l.all fun alts => alts.any fun n => es.any fun e => (e.values n).any fun | .null => false | _ => true
/-- Whose events the subscription is for, as its attributes say. -/
def targetsOf (s : Json) : List String := (if s.has "supi" || s.has "gpsi" || s.has "pei" then ["one UE"] else []) ++ (if s.has "groupId" then ["a group"] else []) ++ (if (s.values "anyUE").any (plainText · == "true") then ["any UE"] else [])
/-- The report says whose event it is. -/
def reportNamesUe (r : Json) : Bool := ["supi", "gpsi", "pei", "anyUe", "ueIdExt"].any r.has
/-- The operations that create a subscription to events. -/
def eventSubscriptions : List String := ["Event Subscribe", "Event Subscribe for an AMF set"]
/-- The subscription in a request to create one. -/
def AmfSent.newSubscription {a : String} (x : AmfSent a) : Option Json := if x.invokes eventSubscriptions then (x.json.values "subscription").head? else none
def eventsOf (s : Json) : List Json := placesIn ["eventList", "*"] s
/-- The reports of events in a notification, or in the answer to a subscription. -/
def AmfSent.eventReports {a : String} (x : AmfSent a) : List Json := if x.byAmf && ((x.isRequest && x.procedureIn ["Event Notify"]) || (x.isSuccess && x.procedureIn (eventSubscriptions ++ ["Event Subscribe, to change a subscription", "Event Subscribe for an AMF set, to change a subscription"]))) then placesIn ["reportList", "*"] x.json else []

/-- Each event of a subscription is for a target that it can have (`amfEventKinds`): one UE, a group of UEs, any UE, or only some of these. The number of UEs in an area and the slices of the tracking areas are for any UE only; the 5GS state of a user, a trajectory and an altitude are for one UE only. -/
abbrev eventsAreAskedForTheirTargets : Rule (AmfSent "events are asked for their targets") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.newSubscription.any fun s => !(targetsOf s).isEmpty && (eventsOf s).any fun e => !(eventKindsOf e).isEmpty
  demands x := x.newSubscription.any fun s => (eventsOf s).all fun e => (eventKindsOf e).all fun k => (targetsOf s).all k.targets.contains
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\"}}" }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"anyUE\":true}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsAreAskedForTheirTargets.watch : Watch eventsAreAskedForTheirTargets where read := amfMessages "events are asked for their targets"

/-- The trigger of a subscription is one that each of its events can have (`amfEventKinds`): one report, a report at each change, a report in each period, or only some of these. Trends and transactions are reported in periods only, the 5GS state of a user once, an altitude continuously. -/
abbrev eventsAreReportedInTheirWays : Rule (AmfSent "events are reported in their ways") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := (x.newSubscription.any fun s => (eventsOf s).any fun e => !(eventKindsOf e).isEmpty) && x.shows (["subscription", "options", "trigger"], "")
  demands x := x.newSubscription.any fun s => (eventsOf s).all fun e => (eventKindsOf e).all fun k => (placesIn ["options", "trigger"] s).all fun t => k.triggers.contains (plainText t)
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"CONTINUOUS\"}}}" }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"PERIODIC\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsAreReportedInTheirWays.watch : Watch eventsAreReportedInTheirWays where read := amfMessages "events are reported in their ways"

/-- Each event of a subscription has the input that it needs (`amfEventKinds`): an area for the presence in an area and for the number of UEs there; a target area for the slices; a trajectory; the thresholds of the altitude; the time when the subscription ends for the frequency of registrations, for trends and for transactions; the area of dispersion for the trends of the location, and this area or slices for transactions; the time during which signalling is measured. -/
abbrev eventsHaveTheirInput : Rule (AmfSent "events have their input") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.newSubscription.any fun s => (eventsOf s).any fun e => !(eventKindsOf e).isEmpty
  demands x := x.newSubscription.any fun s => (eventsOf s).all fun e => (eventKindsOf e).all fun k => eventHasAll k.inputs (e :: s.values "options")
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{}]}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\"}}" }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsHaveTheirInput.watch : Watch eventsHaveTheirInput where read := amfMessages "events have their input"

/-- An event of a subscription may have the filters and the flags that its description names (`amfEventKinds`), such as the granularity of a location or an area. -/
abbrev eventsMayHaveTheirFilters : Rule (AmfSent "events may have their filters") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.newSubscription.any fun s => (eventsOf s).any fun e => (eventKindsOf e).any fun k => !k.filters.isEmpty
  demands x := x.newSubscription.any fun s => (eventsOf s).any fun e => (eventKindsOf e).any fun k => k.filters.any e.has
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\",\"immediateFlag\":true}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\"}}" }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsMayHaveTheirFilters.watch : Watch eventsMayHaveTheirFilters where read := amfMessages "events may have their filters"

/-- Each report has what its event tells (`amfEventKinds`), such as the location, the time zone, the types of access, the states of registration or connection with their access, the reachability, the release code, the number of UEs, the supported slices, or the reason for a report on a trajectory; and it says whose event it is, except for the number of UEs, the slices of the tracking areas and the signalling measurements. -/
abbrev reportsHaveWhatTheEventTells : Rule (AmfSent "reports have what the event tells") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.eventReports.any fun r => !(eventKindsOf r).isEmpty
  demands x := x.eventReports.all fun r => (eventKindsOf r).all fun k => eventHasAll k.report [r] && (!k.namesUe || reportNamesUe r)
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"TIMEZONE_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"timezone\":\"+01:00\",\"supi\":\"imsi-123450000000001\"}]}" }
  broken := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"TIMEZONE_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"supi\":\"imsi-123450000000001\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsHaveWhatTheEventTells.watch : Watch reportsHaveWhatTheEventTells where read := amfMessages "reports have what the event tells"

/-- A report that a UE is reachable for downlink data has the state `REACHABLE` and the types of access over which the UE is reachable. -/
abbrev reachableForDataNamesItsAccess : Rule (AmfSent "reachable for data names its access") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.is "the report is for UE Reachable for DL Traffic" && x.eventReports.any fun r => textAt r "type" == some "REACHABILITY_REPORT"
  demands x := x.eventReports.all fun r => textAt r "type" != some "REACHABILITY_REPORT" || (textAt r "reachability" == some "REACHABLE" && r.has "accessTypeList")
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"REACHABILITY_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"reachability\":\"REACHABLE\",\"accessTypeList\":[\"3GPP_ACCESS\"],\"supi\":\"imsi-123450000000001\"}]}", told := [("the report is for UE Reachable for DL Traffic", true)] }
  broken := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"REACHABILITY_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"reachability\":\"REACHABLE\",\"supi\":\"imsi-123450000000001\"}]}", told := [("the report is for UE Reachable for DL Traffic", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachableForDataNamesItsAccess.watch : Watch reachableForDataNamesItsAccess where read := amfMessages "reachable for data names its access"

/-- Which changes. -/
def changesAreReportedCases : List CommonDuty := [
  ⟨"reports the change", [["it has a subscription to the location of a UE with continuous reports", "it becomes aware of a change of its location in the granularity asked for"], ["it has a subscription to the time zone of a UE with continuous reports", "it becomes aware of a change of its time zone"], ["it has a subscription to the access types of a UE with continuous reports", "it becomes aware of a change of its access types"], ["it has a subscription to the registration state of a UE with continuous reports", "it becomes aware of a change of its registration state"], ["it has a subscription to the connection state of a UE with continuous reports", "it becomes aware of a change of its connection state"]]⟩]
/-- With a subscription that wants continuous reports, the AMF reports each change that it becomes aware of: of the location with the granularity asked for, of the time zone, of the types of access, of the state of registration, of the state of connection. -/
abbrev changesAreReported : Rule (AmfDeed "changes are reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue changesAreReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the change", told := [("it has a subscription to the location of a UE with continuous reports", true), ("it becomes aware of a change of its location in the granularity asked for", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the change", told := [("it has a subscription to the location of a UE with continuous reports", true), ("it becomes aware of a change of its location in the granularity asked for", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesAreReported.watch : Watch changesAreReported where read := amfDeeds "changes are reported"

/-- Which events. -/
def otherEventsAreReportedWhenTheyHappenCases : List CommonDuty := [
  ⟨"reports the event", [["it has a subscription to communication failures", "it becomes aware of a RAN or NAS failure of the UE"], ["it has a subscription to a trajectory", "the UE deviates from its trajectory"], ["it has a subscription to a trajectory", "the UE moves to another segment of its trajectory"], ["it has a subscription to an altitude", "the UE meets the condition for an altitude report"], ["it has a subscription to the availability after a DDN failure", "the UE is available after a DDN failure"]]⟩]
/-- When the other events happen, the AMF reports them: a failure in the RAN or of NAS; a UE that leaves its trajectory, by its area, its schedule or its range of altitude, or that passes to another segment of it; an aerial UE that meets the condition to report its altitude; a UE that is available again after a failure to notify downlink data. -/
abbrev otherEventsAreReportedWhenTheyHappen : Rule (AmfDeed "other events are reported when they happen") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue otherEventsAreReportedWhenTheyHappenCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the event", told := [("it has a subscription to communication failures", true), ("it becomes aware of a RAN or NAS failure of the UE", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the event", told := [("it has a subscription to communication failures", true), ("it becomes aware of a RAN or NAS failure of the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherEventsAreReportedWhenTheyHappen.watch : Watch otherEventsAreReportedWhenTheyHappen where read := amfDeeds "other events are reported when they happen"

/-- Which location. -/
def locationIsTheOneAskedForCases : List CommonDuty := [
  ⟨"reports the last known location", [["it has a subscription to the location of a UE", "the immediate flag of the event is set"]]⟩,
  ⟨"reports the current location", [["it has a subscription to the location of a UE", "the immediate flag of the event is not set"]]⟩]
/-- For a subscription to the location, the AMF reports the last known location when the immediate flag is set, and the current one when it is not. -/
abbrev locationIsTheOneAskedFor : Rule (AmfDeed "location is the one asked for") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue locationIsTheOneAskedForCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the last known location", told := [("it has a subscription to the location of a UE", true), ("the immediate flag of the event is set", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the current location", told := [("it has a subscription to the location of a UE", true), ("the immediate flag of the event is not set", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationIsTheOneAskedFor.watch : Watch locationIsTheOneAskedFor where read := amfDeeds "location is the one asked for"

/-- How the UEs are counted. -/
def countIsTheOneAskedForCases : List CommonDuty := [
  ⟨"counts the UEs by their last known location", [["it has a subscription to the number of UEs in an area", "the immediate flag of the event is set"]]⟩,
  ⟨"looks for the UEs in the area by their current location", [["it has a subscription to the number of UEs in an area", "the immediate flag of the event is not set"]]⟩]
/-- For a subscription to the number of UEs in an area, the AMF counts them by their last known location when the immediate flag is set, and looks for them by their current one when it is not. -/
abbrev countIsTheOneAskedFor : Rule (AmfDeed "count is the one asked for") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue countIsTheOneAskedForCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "counts the UEs by their last known location", told := [("it has a subscription to the number of UEs in an area", true), ("the immediate flag of the event is set", true)], done := true }
  broken := { nfType := "AMF", deed := "looks for the UEs in the area by their current location", told := [("it has a subscription to the number of UEs in an area", true), ("the immediate flag of the event is not set", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countIsTheOneAskedFor.watch : Watch countIsTheOneAskedFor where read := amfDeeds "count is the one asked for"

/-- What it counts and when it reports. -/
def keyUsersAreCountedCases : List CommonDuty := [
  ⟨"counts the UEs of the area that are subscribed to the keys for broadcast assistance data", [["it supports the feature OBGAD", "it has a subscription to the number of UEs in an area", "the subscription is for UEs subscribed to keys for broadcast assistance data"]]⟩,
  ⟨"reports the number of UEs", [["it supports the feature OBGAD", "it has a subscription to the number of UEs in an area", "the subscription is for UEs subscribed to keys for broadcast assistance data", "the subscription has a reporting threshold", "the number of UEs reaches or exceeds the threshold"], ["it supports the feature OBGAD", "it has a subscription to the number of UEs in an area", "the subscription is for UEs subscribed to keys for broadcast assistance data", "the subscription has a reporting threshold", "the number of UEs falls below the threshold"]]⟩]
/-- An AMF with the feature OBGAD counts for such a subscription the UEs of the area that have subscribed to the keys with which broadcast assistance data are deciphered. When the subscription has a threshold, it watches their number and reports when this reaches or passes the threshold or falls below it. -/
abbrev keyUsersAreCounted : Rule (AmfDeed "key users are counted") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue keyUsersAreCountedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "counts the UEs of the area that are subscribed to the keys for broadcast assistance data", told := [("it supports the feature OBGAD", true), ("it has a subscription to the number of UEs in an area", true), ("the subscription is for UEs subscribed to keys for broadcast assistance data", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the number of UEs", told := [("it supports the feature OBGAD", true), ("it has a subscription to the number of UEs in an area", true), ("the subscription is for UEs subscribed to keys for broadcast assistance data", true), ("the subscription has a reporting threshold", true), ("the number of UEs reaches or exceeds the threshold", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyUsersAreCounted.watch : Watch keyUsersAreCounted where read := amfDeeds "key users are counted"

/-- When it counts. -/
def transactionsAreCountedCases : List CommonDuty := [
  ⟨"counts one more mobility management transaction", [["it has a subscription to the mobility management transactions of a UE", "a NAS transaction of an authentication is completed"], ["it has a subscription to the mobility management transactions of a UE", "a NAS transaction of a registration is completed"], ["it has a subscription to the mobility management transactions of a UE", "a NAS transaction of a deregistration is completed"], ["it has a subscription to the mobility management transactions of a UE", "a NAS transaction of a service request is completed"], ["it has a subscription to the mobility management transactions of a UE", "a NAS transaction of a UE configuration update is completed"]]⟩]
/-- For the number of mobility management transactions, the AMF counts one more when a NAS transaction of an authentication, a registration, a deregistration, a service request or an update of the UE configuration is completed. -/
abbrev transactionsAreCounted : Rule (AmfDeed "transactions are counted") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue transactionsAreCountedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "counts one more mobility management transaction", told := [("it has a subscription to the mobility management transactions of a UE", true), ("a NAS transaction of an authentication is completed", true)], done := true }
  broken := { nfType := "AMF", deed := "counts one more mobility management transaction", told := [("it has a subscription to the mobility management transactions of a UE", true), ("a NAS transaction of an authentication is completed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transactionsAreCounted.watch : Watch transactionsAreCounted where read := amfDeeds "transactions are counted"

/-! ## Presence in an area of interest -/

/-- What counts as presence. -/
def presenceIsReportedAsItsAreaAsksCases : List CommonDuty := [
  ⟨"reports whether the UE is in or out of the tracking areas of its registration area that support the S-NSSAI", [["it has a subscription to the presence in an area", "the area of interest includes a partially allowed S-NSSAI"]]⟩,
  ⟨"reports whether the UE is in or out of the area of service of the S-NSSAI", [["it has a subscription to the presence in an area", "the area of interest includes an S-NSSAI restricted to an area of service"]]⟩,
  ⟨"reports that the UE is in the area", [["it has a subscription to the presence in an area", "it supports the feature AOIEF", "the subscription says that the area may be adjusted to the registration area", "the registration area of the UE has a tracking area of the area of interest"]]⟩,
  ⟨"reports the presence based on the most recent N2 connection", [["it has a subscription to the presence in an area", "it supports the feature AOIEF", "the subscription is for a change of the RAN timing synchronization status", "the UE supports reconnection for a change of the RAN timing synchronization status"]]⟩]
/-- The AMF reports the presence of a UE as the area of interest asks. With an S-NSSAI, it says whether the UE is in or out of the tracking areas of its registration area that support the slice, when it is partially allowed, or in or out of the area of service of the slice, or that this is unknown. With the feature AOIEF: if the area may be adjusted, a UE is in it when its registration area has a tracking area of it; if the subscription is for a change in the timing of the RAN, and the UE supports to reconnect then, the last N2 connection counts. -/
abbrev presenceIsReportedAsItsAreaAsks : Rule (AmfDeed "presence is reported as its area asks") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue presenceIsReportedAsItsAreaAsksCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports whether the UE is in or out of the tracking areas of its registration area that support the S-NSSAI", told := [("it has a subscription to the presence in an area", true), ("the area of interest includes a partially allowed S-NSSAI", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the presence based on the most recent N2 connection", told := [("it has a subscription to the presence in an area", true), ("it supports the feature AOIEF", true), ("the subscription is for a change of the RAN timing synchronization status", true), ("the UE supports reconnection for a change of the RAN timing synchronization status", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceIsReportedAsItsAreaAsks.watch : Watch presenceIsReportedAsItsAreaAsks where read := amfDeeds "presence is reported as its area asks"

/-- What the first report says. -/
def firstPresenceReportHasItsUesCases : List CommonDuty := [
  ⟨"reports the current presence state of each target UE", [["it makes a single report, or the first of continuous ones, on the presence in an area", "the subscription is for one UE"], ["it makes a single report, or the first of continuous ones, on the presence in an area", "the subscription is for a group of UEs"]]⟩,
  ⟨"reports the UEs that are in the area", [["it makes a single report, or the first of continuous ones, on the presence in an area", "the subscription is for any UE", "a UE is in the area"]]⟩,
  ⟨"makes a report without any UE identity", [["it makes a single report, or the first of continuous ones, on the presence in an area", "the subscription is for any UE", "no UE is in the area"]]⟩]
/-- In a single report on presence, or in the first of continuous ones, the AMF tells the present state of the UE or of the UEs of the group. For any UE it reports those in the area; if there is none, it makes a report. -/
abbrev firstPresenceReportHasItsUes : Rule (AmfDeed "first presence report has its ues") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue firstPresenceReportHasItsUesCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the current presence state of each target UE", told := [("it makes a single report, or the first of continuous ones, on the presence in an area", true), ("the subscription is for one UE", true)], done := true }
  broken := { nfType := "AMF", deed := "makes a report without any UE identity", told := [("it makes a single report, or the first of continuous ones, on the presence in an area", true), ("the subscription is for any UE", true), ("no UE is in the area", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstPresenceReportHasItsUes.watch : Watch firstPresenceReportHasItsUes where read := amfDeeds "first presence report has its ues"

/-- What is left out. -/
def presenceReportsLeaveOthersOutCases : List CommonDuty := [
  ⟨"reports this UE", [["it makes a single report, or the first of continuous ones, on the presence in an area", "the subscription is for any UE", "the UE is not in the area"], ["it makes a later report on the presence in an area", "the presence state of the UE has not changed since the previous notification"]]⟩]
/-- What the AMF leaves out of its reports on presence. In the first report for any UE, a UE that is not in the area. In later ones, a UE whose state is the same as in the last notification. -/
abbrev presenceReportsLeaveOthersOut : Rule (AmfDeed "presence reports leave others out") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue presenceReportsLeaveOthersOutCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "reports this UE", told := [("it makes a single report, or the first of continuous ones, on the presence in an area", true), ("the subscription is for any UE", true), ("the UE is not in the area", true)], done := false }
  broken := { nfType := "AMF", deed := "reports this UE", told := [("it makes a single report, or the first of continuous ones, on the presence in an area", true), ("the subscription is for any UE", true), ("the UE is not in the area", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceReportsLeaveOthersOut.watch : Watch presenceReportsLeaveOthersOut where read := amfDeeds "presence reports leave others out"

/-- The first or only report for a subscription to any UE, when none is in the area, has only the indication `anyUe`, without the identity of a UE, and the area of interest with the state `IN_AREA`. -/
abbrev emptyAreaIsReportedForAnyUe : Rule (AmfSent "empty area is reported for any ue") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.holds [["the subscription is for any UE", "it is the first report, or the only one", "no UE is in the area"]] && x.eventReports.any fun r => textAt r "type" == some "PRESENCE_IN_AOI_REPORT"
  demands x := x.eventReports.all fun r => textAt r "type" != some "PRESENCE_IN_AOI_REPORT" || ((r.values "anyUe").any (plainText · == "true") && !["supi", "gpsi", "pei", "ueIdExt", "ueIdExtList"].any r.has && ((placesIn ["areaList", "*", "presenceInfo", "presenceState"] r ++ placesIn ["areaList", "*", "ladnInfo", "presence"] r ++ placesIn ["areaList", "*", "sliceAreaRestrictionInfo", "presence"] r).any (plainText · == "IN_AREA")))
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"anyUe\":true,\"areaList\":[{\"presenceInfo\":{\"presenceState\":\"IN_AREA\"}}]}]}", told := [("the subscription is for any UE", true), ("it is the first report, or the only one", true), ("no UE is in the area", true)] }
  broken := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"anyUe\":true,\"areaList\":[{\"presenceInfo\":{\"presenceState\":\"OUT_OF_AREA\"}}]}]}", told := [("the subscription is for any UE", true), ("it is the first report, or the only one", true), ("no UE is in the area", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyAreaIsReportedForAnyUe.watch : Watch emptyAreaIsReportedForAnyUe where read := amfMessages "empty area is reported for any ue"

/-- Which ones. -/
def positioningCapabilitiesAreReportedCases : List CommonDuty := [
  ⟨"reports the positioning capabilities of each UE in the area", [["it has a subscription to the presence in an area", "the subscription has uePosCapRequestedInd", "the positioning capabilities are available"]]⟩,
  ⟨"reports the user plane positioning capabilities of each UE in the area", [["it has a subscription to the presence in an area", "the subscription has uePosCapRequestedInd", "the user plane positioning capabilities are available"]]⟩]
/-- When the subscription asks for the positioning capabilities, the AMF also reports those of each UE in the area, and its capabilities for positioning over the user plane, if it has them. -/
abbrev positioningCapabilitiesAreReported : Rule (AmfDeed "positioning capabilities are reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue positioningCapabilitiesAreReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the positioning capabilities of each UE in the area", told := [("it has a subscription to the presence in an area", true), ("the subscription has uePosCapRequestedInd", true), ("the positioning capabilities are available", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the user plane positioning capabilities of each UE in the area", told := [("it has a subscription to the presence in an area", true), ("the subscription has uePosCapRequestedInd", true), ("the user plane positioning capabilities are available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningCapabilitiesAreReported.watch : Watch positioningCapabilitiesAreReported where read := amfDeeds "positioning capabilities are reported"

/-- Which UEs are left out. -/
def presenceIsOnlyReportedForListedUesCases : List CommonDuty := [
  ⟨"notifies the event of this UE", [["it has a subscription to the presence in an area", "it supports the feature AOIEF", "the subscription has notifyForSupiList or notifyForGroupList", "the UE belongs to none of the SUPIs in notifyForSupiList and of the groups in notifyForGroupList that the subscription has"], ["it has a subscription to the presence in an area", "it supports the feature AOIEF", "the subscription has notifyForSnssaiDnnList", "the UE has no PDU session for the DNNs and S-NSSAIs in notifyForSnssaiDnnList"]]⟩]
/-- With the feature AOIEF, the AMF does not notify an event of a UE that the lists of the subscription leave out: one that is neither among the SUPIs nor in a group listed, when there is one of these lists, and one without a PDU session for the DNNs and slices listed, when there is this list. With both kinds of list, one of these reasons is enough. -/
abbrev presenceIsOnlyReportedForListedUes : Rule (AmfDeed "presence is only reported for listed ues") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue presenceIsOnlyReportedForListedUesCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "notifies the event of this UE", told := [("it has a subscription to the presence in an area", true), ("it supports the feature AOIEF", true), ("the subscription has notifyForSupiList or notifyForGroupList", true), ("the UE belongs to none of the SUPIs in notifyForSupiList and of the groups in notifyForGroupList that the subscription has", true)], done := false }
  broken := { nfType := "AMF", deed := "notifies the event of this UE", told := [("it has a subscription to the presence in an area", true), ("it supports the feature AOIEF", true), ("the subscription has notifyForSupiList or notifyForGroupList", true), ("the UE belongs to none of the SUPIs in notifyForSupiList and of the groups in notifyForGroupList that the subscription has", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceIsOnlyReportedForListedUes.watch : Watch presenceIsOnlyReportedForListedUes where read := amfDeeds "presence is only reported for listed ues"

/-- An event has `notifyForSupiList` or `notifyForGroupList` only in a subscription for any UE. -/
abbrev listsOfUesAreForAnyUe : Rule (AmfSent "lists of ues are for any ue") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.newSubscription.any fun s => (eventsOf s).any fun e => e.has "notifyForSupiList" || e.has "notifyForGroupList"
  demands x := x.newSubscription.any fun s => targetsOf s == ["any UE"]
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{}],\"notifyForSupiList\":[\"a\"]}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"anyUE\":true}}" }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{}],\"notifyForSupiList\":[\"a\"]}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsOfUesAreForAnyUe.watch : Watch listsOfUesAreForAnyUe where read := amfMessages "lists of ues are for any ue"

/-- A subscription to the presence in an area, or to the changes of the reachability, should ask for continuous reports, unless the consumer only needs the present state. -/
abbrev continuousReportsShouldBeAskedFor : Rule (AmfSent "continuous reports should be asked for") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is "the consumer needs more than the current state" && x.newSubscription.any fun s => (eventsOf s).any fun e => textAt e "type" == some "PRESENCE_IN_AOI_REPORT" || (textAt e "type" == some "REACHABILITY_REPORT" && textAt e "reachabilityFilter" == some "UE_REACHABILITY_STATUS_CHANGE")
  demands x := x.shows (["subscription", "options", "trigger"], "CONTINUOUS")
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{}]}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"CONTINUOUS\"}}}", told := [("the consumer needs more than the current state", true)] }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"REACHABILITY_REPORT\",\"reachabilityFilter\":\"UE_REACHABILITY_STATUS_CHANGE\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"ONE_TIME\"}}}", told := [("the consumer needs more than the current state", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def continuousReportsShouldBeAskedFor.watch : Watch continuousReportsShouldBeAskedFor where read := amfMessages "continuous reports should be asked for"

/-! ## Reachability and loss of connectivity -/

/-- A subscription to know when a UE is reachable for downlink data, whose reports come through the UDM, asks for one report. -/
abbrev indirectReachabilityIsReportedOnce : Rule (AmfSent "indirect reachability is reported once") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is "the reports come indirectly, through the UDM" && x.newSubscription.any fun s => (eventsOf s).any fun e => textAt e "reachabilityFilter" == some "UE_REACHABLE_DL_TRAFFIC"
  demands x := x.newSubscription.any fun s => !s.has "options" || (placesIn ["options", "trigger"] s).any (plainText · == "ONE_TIME")
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"REACHABILITY_REPORT\",\"reachabilityFilter\":\"UE_REACHABLE_DL_TRAFFIC\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"ONE_TIME\"}}}", told := [("the reports come indirectly, through the UDM", true)] }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"REACHABILITY_REPORT\",\"reachabilityFilter\":\"UE_REACHABLE_DL_TRAFFIC\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"CONTINUOUS\"}}}", told := [("the reports come indirectly, through the UDM", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectReachabilityIsReportedOnce.watch : Watch indirectReachabilityIsReportedOnce where read := amfMessages "indirect reachability is reported once"

/-- A subscription to know when a UE is reachable for downlink data, whose reports come directly from the AMF, may ask for continuous reports. -/
abbrev directReachabilityMayBeContinuous : Rule (AmfSent "direct reachability may be continuous") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is "the reports come directly from the AMF" && x.newSubscription.any fun s => (eventsOf s).any fun e => textAt e "reachabilityFilter" == some "UE_REACHABLE_DL_TRAFFIC"
  demands x := x.shows (["subscription", "options", "trigger"], "CONTINUOUS")
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"REACHABILITY_REPORT\",\"reachabilityFilter\":\"UE_REACHABLE_DL_TRAFFIC\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"CONTINUOUS\"}}}", told := [("the reports come directly from the AMF", true)] }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"eventList\":[{\"type\":\"REACHABILITY_REPORT\",\"reachabilityFilter\":\"UE_REACHABLE_DL_TRAFFIC\"}],\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"nfId\":\"n1\",\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":\"ONE_TIME\"}}}", told := [("the reports come directly from the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReachabilityMayBeContinuous.watch : Watch directReachabilityMayBeContinuous where read := amfMessages "direct reachability may be continuous"

/-- What is reported when. -/
def reachabilityChangesAreReportedCases : List CommonDuty := [
  ⟨"reports the current reachability state in a first notification", [["it has a subscription to the changes of the reachability of a UE", "the subscription was just created"]]⟩,
  ⟨"sends a report with UNREACHABLE", [["it has a subscription to the changes of the reachability of a UE", "the mobile reachable timer of the UE expires"], ["it has a subscription to the changes of the reachability of a UE", "the UE enters CM-IDLE", "the UE is only registered over non-3GPP access"]]⟩,
  ⟨"sends a report with REGULATORY_ONLY", [["it has a subscription to the changes of the reachability of a UE", "the UE becomes reachable only for regulatory prioritized services"]]⟩,
  ⟨"sends a report with REACHABLE", [["it has a subscription to the changes of the reachability of a UE", "the UE becomes REACHABLE again after UNREACHABLE or REGULATORY_ONLY"]]⟩]
/-- For a subscription to the changes of the reachability, the AMF reports the present state in a first notification, whatever the immediate flag says. Then it reports `UNREACHABLE` when the mobile reachable timer expires, or when a UE registered over non-3GPP access alone becomes idle; `REGULATORY_ONLY` when the UE becomes reachable for services of regulatory priority alone; and `REACHABLE` when it comes back from one of these states. -/
abbrev reachabilityChangesAreReported : Rule (AmfDeed "reachability changes are reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reachabilityChangesAreReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the current reachability state in a first notification", told := [("it has a subscription to the changes of the reachability of a UE", true), ("the subscription was just created", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a report with REACHABLE", told := [("it has a subscription to the changes of the reachability of a UE", true), ("the UE becomes REACHABLE again after UNREACHABLE or REGULATORY_ONLY", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityChangesAreReported.watch : Watch reachabilityChangesAreReported where read := amfDeeds "reachability changes are reported"

/-- When this is reported. -/
def reachabilityForDataIsReportedCases : List CommonDuty := [
  ⟨"sends an event report immediately", [["it has a subscription to the reachability of a UE for downlink data", "the UE is reachable when the subscription is created"]]⟩,
  ⟨"reports that the UE is reachable", [["it has a subscription to the reachability of a UE for downlink data", "the UE was not reachable when the subscription was created", "the UE enters CM-CONNECTED"], ["it has a subscription to the reachability of a UE for downlink data", "the UE was not reachable when the subscription was created", "the UE will become reachable for paging"], ["it has a subscription to the reachability of a UE for downlink data", "the UE is in CM-CONNECTED with RRC inactive", "the UE is reachable for paging"]]⟩]
/-- For a subscription to know when a UE is reachable for downlink data, the AMF reports at once, whatever the immediate flag says, when the UE is reachable already. Otherwise it reports when the UE goes to CM-CONNECTED or will be reachable for paging; for a UE that is connected with RRC inactive, when it is reachable for paging. -/
abbrev reachabilityForDataIsReported : Rule (AmfDeed "reachability for data is reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reachabilityForDataIsReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends an event report immediately", told := [("it has a subscription to the reachability of a UE for downlink data", true), ("the UE is reachable when the subscription is created", true)], done := true }
  broken := { nfType := "AMF", deed := "reports that the UE is reachable", told := [("it has a subscription to the reachability of a UE for downlink data", true), ("the UE was not reachable when the subscription was created", true), ("the UE enters CM-CONNECTED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityForDataIsReported.watch : Watch reachabilityForDataIsReported where read := amfDeeds "reachability for data is reported"

/-- When this is reported. -/
def lossOfConnectivityIsReportedCases : List CommonDuty := [
  ⟨"reports the loss of connectivity", [["it has a subscription to the loss of connectivity of a UE", "the mobile reachable timer of the UE expires"], ["it has a subscription to the loss of connectivity of a UE", "the UE detaches"], ["it has a subscription to the loss of connectivity of a UE", "it deregisters from the UDM for an active UE"], ["it has a subscription to the loss of connectivity of a UE", "the UE indicated an unavailability period without a start"], ["it has a subscription to the loss of connectivity of a UE", "the UE included a start of its unavailability period", "the unavailability period starts"]]⟩,
  ⟨"reports the loss of connectivity immediately", [["it has a subscription to the loss of connectivity of a UE", "the UE is already not reachable for signalling or user plane communication when the subscription is created"]]⟩]
/-- For a subscription to the loss of connectivity, the AMF reports when the UE can no longer be reached for signalling or user data: its mobile reachable timer expires, it detaches, the AMF deregisters from the UDM for an active UE, or the UE announces a period in which it is unavailable. When the UE gave the start of this period, the report comes at this start, otherwise at once. When the UE cannot be reached already, the AMF reports at once, whatever the immediate flag says. -/
abbrev lossOfConnectivityIsReported : Rule (AmfDeed "loss of connectivity is reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue lossOfConnectivityIsReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the loss of connectivity", told := [("it has a subscription to the loss of connectivity of a UE", true), ("the mobile reachable timer of the UE expires", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the loss of connectivity immediately", told := [("it has a subscription to the loss of connectivity of a UE", true), ("the UE is already not reachable for signalling or user plane communication when the subscription is created", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossOfConnectivityIsReported.watch : Watch lossOfConnectivityIsReported where read := amfDeeds "loss of connectivity is reported"

/-- When it is too early. -/
def unavailabilityIsNotReportedEarlyCases : List CommonDuty := [
  ⟨"reports the loss of connectivity for the unavailability period", [["it has a subscription to the loss of connectivity of a UE", "the UE included a start of its unavailability period", "the unavailability period has not started"]]⟩]
/-- When the UE gave the start of its unavailability period, the AMF does not report the loss of connectivity for this period before it starts. -/
abbrev unavailabilityIsNotReportedEarly : Rule (AmfDeed "unavailability is not reported early") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unavailabilityIsNotReportedEarlyCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "reports the loss of connectivity for the unavailability period", told := [("it has a subscription to the loss of connectivity of a UE", true), ("the UE included a start of its unavailability period", true), ("the unavailability period has not started", true)], done := false }
  broken := { nfType := "AMF", deed := "reports the loss of connectivity for the unavailability period", told := [("it has a subscription to the loss of connectivity of a UE", true), ("the UE included a start of its unavailability period", true), ("the unavailability period has not started", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailabilityIsNotReportedEarly.watch : Watch unavailabilityIsNotReportedEarly where read := amfDeeds "unavailability is not reported early"

/-- The report on a UE that was unavailable already at the time of the subscription has the rest of its unavailability period, where there is one. -/
abbrev remainingUnavailabilityIsReported : Rule (AmfSent "remaining unavailability is reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.is "the UE was already unavailable when the subscription was created, and an unavailability period duration applies" && x.eventReports.any fun r => textAt r "type" == some "LOSS_OF_CONNECTIVITY"
  demands x := x.eventReports.all fun r => textAt r "type" != some "LOSS_OF_CONNECTIVITY" || r.has "unavailabilityPeriod"
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"LOSS_OF_CONNECTIVITY\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"unavailabilityPeriod\":60,\"supi\":\"imsi-123450000000001\"}]}", told := [("the UE was already unavailable when the subscription was created, and an unavailability period duration applies", true)] }
  broken := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"LOSS_OF_CONNECTIVITY\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"supi\":\"imsi-123450000000001\"}]}", told := [("the UE was already unavailable when the subscription was created, and an unavailability period duration applies", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainingUnavailabilityIsReported.watch : Watch remainingUnavailabilityIsReported where read := amfMessages "remaining unavailability is reported"

/-! ## Subscriptions to one UE -/

/-- Which AMF reports. -/
def ueSubscriptionHasItsAmfCases : List CommonDuty := [
  ⟨"provides the event reports for the UE", [["it owns a subscription to events of one UE"]]⟩,
  ⟨"takes over the subscription and the event reports", [["the AMF instance that owned a subscription to events of one UE got out of service", "the UE is reassigned to it in the AMF set"], ["the AMF that owned a subscription to events of one UE is removed or has failed", "it is the backup AMF of this AMF for the UE"]]⟩]
/-- One AMF, in general the one that serves the UE, owns a subscription to this UE and reports its events. When it goes out of service, another AMF of the set takes over the subscription and the reports. Where there are backup AMFs, the backup AMF does so when the first one is removed as planned or fails. -/
abbrev ueSubscriptionHasItsAmf : Rule (AmfDeed "ue subscription has its amf") where
  sources := [⟨"29.518", "5.3.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ueSubscriptionHasItsAmfCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "provides the event reports for the UE", told := [("it owns a subscription to events of one UE", true)], done := true }
  broken := { nfType := "AMF", deed := "takes over the subscription and the event reports", told := [("the AMF instance that owned a subscription to events of one UE got out of service", true), ("the UE is reassigned to it in the AMF set", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSubscriptionHasItsAmf.watch : Watch ueSubscriptionHasItsAmf where read := amfDeeds "ue subscription has its amf"

/-! ## Subscriptions to a group or to any UE -/

/-- How the whole set is covered. -/
def bulkSubscriptionIsMadeAtEachAmfCases : List CommonDuty := [
  ⟨"discovers each AMF instance of the AMF set and creates a bulk subscription there", [["it wants the events of a group of UEs or of any UE in the whole AMF set", "it uses subscriptions that apply to one AMF instance"]]⟩]
/-- To learn the events of a group or of any UE in a whole AMF set, without a subscription for the set, a consumer should find each AMF of the set and create a subscription at each. -/
abbrev bulkSubscriptionIsMadeAtEachAmf : Rule (AmfDeed "bulk subscription is made at each amf") where
  sources := [⟨"29.518", "5.3.1.4.1"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue bulkSubscriptionIsMadeAtEachAmfCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "discovers each AMF instance of the AMF set and creates a bulk subscription there", told := [("it wants the events of a group of UEs or of any UE in the whole AMF set", true), ("it uses subscriptions that apply to one AMF instance", true)], done := true }
  broken := { nfType := "SMF", deed := "discovers each AMF instance of the AMF set and creates a bulk subscription there", told := [("it wants the events of a group of UEs or of any UE in the whole AMF set", true), ("it uses subscriptions that apply to one AMF instance", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bulkSubscriptionIsMadeAtEachAmf.watch : Watch bulkSubscriptionIsMadeAtEachAmf where read := amfDeeds "bulk subscription is made at each amf"

/-- To whom it applies. -/
def bulkSubscriptionHasItsReachCases : List CommonDuty := [
  ⟨"applies the bulk subscription to the target UEs that it serves", [["it accepted a bulk subscription at itself"]]⟩,
  ⟨"applies the bulk subscription to the whole AMF set", [["it accepted an AMF Set level bulk subscription", "no service set is configured"]]⟩,
  ⟨"applies the bulk subscription to the AMF service set of the service instance and to all equivalent service sets in the AMF set", [["it accepted an AMF Set level bulk subscription", "service sets are configured"]]⟩]
/-- A subscription to a group or to any UE applies to the UEs that the AMF serves where it was created. One for the AMF set applies to the whole set, or, where service sets are configured, to the service set of the instance where it was created and to all its equivalent ones in the set. -/
abbrev bulkSubscriptionHasItsReach : Rule (AmfDeed "bulk subscription has its reach") where
  sources := [⟨"29.518", "5.3.1.4.1"⟩, ⟨"29.518", "5.3.1.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue bulkSubscriptionHasItsReachCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "applies the bulk subscription to the target UEs that it serves", told := [("it accepted a bulk subscription at itself", true)], done := true }
  broken := { nfType := "AMF", deed := "applies the bulk subscription to the AMF service set of the service instance and to all equivalent service sets in the AMF set", told := [("it accepted an AMF Set level bulk subscription", true), ("service sets are configured", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bulkSubscriptionHasItsReach.watch : Watch bulkSubscriptionHasItsReach where read := amfDeeds "bulk subscription has its reach"

/-- What is not needed. -/
def setSubscriptionIsCreatedOnceCases : List CommonDuty := [
  ⟨"creates the same bulk subscription at another AMF instance of the AMF set", [["it has an AMF Set level bulk subscription for these UEs and events"]]⟩]
/-- With a subscription for the AMF set, a consumer creates it at one AMF of the set alone. -/
abbrev setSubscriptionIsCreatedOnce : Rule (AmfDeed "set subscription is created once") where
  sources := [⟨"29.518", "5.3.1.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue setSubscriptionIsCreatedOnceCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "creates the same bulk subscription at another AMF instance of the AMF set", told := [("it has an AMF Set level bulk subscription for these UEs and events", true)], done := false }
  broken := { nfType := "SMF", deed := "creates the same bulk subscription at another AMF instance of the AMF set", told := [("it has an AMF Set level bulk subscription for these UEs and events", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setSubscriptionIsCreatedOnce.watch : Watch setSubscriptionIsCreatedOnce where read := amfDeeds "set subscription is created once"

/-- What the consumer may do. -/
def setSubscriptionMayBeAskedForCases : List CommonDuty := [
  ⟨"requests an AMF Set level bulk subscription", [["it and the AMF support the AMF Set level Bulk Subscription feature"]]⟩,
  ⟨"updates or deletes the subscription via another AMF instance of the AMF set", [["it has an AMF Set level bulk subscription"]]⟩]
/-- When both support the feature, a consumer may ask for a subscription that applies to the whole AMF set, and may change or delete it through any AMF of the set, with the same identity. -/
abbrev setSubscriptionMayBeAskedFor : Rule (AmfDeed "set subscription may be asked for") where
  sources := [⟨"29.518", "5.3.1.4.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue setSubscriptionMayBeAskedForCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "requests an AMF Set level bulk subscription", told := [("it and the AMF support the AMF Set level Bulk Subscription feature", true)], done := true }
  broken := { nfType := "SMF", deed := "updates or deletes the subscription via another AMF instance of the AMF set", told := [("it has an AMF Set level bulk subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setSubscriptionMayBeAskedFor.watch : Watch setSubscriptionMayBeAskedFor where read := amfDeeds "set subscription may be asked for"

/-- When there is none. -/
def setSubscriptionNeedsItsFeatureCases : List CommonDuty := [
  ⟨"requests an AMF Set level bulk subscription", [["it or the AMF does not support the AMF Set level Bulk Subscription feature"]]⟩]
/-- A consumer does not ask for a subscription for the AMF set when it or the AMF does not support the feature. -/
abbrev setSubscriptionNeedsItsFeature : Rule (AmfDeed "set subscription needs its feature") where
  sources := [⟨"29.518", "5.3.1.4.1"⟩, ⟨"29.518", "5.3.1.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue setSubscriptionNeedsItsFeatureCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "requests an AMF Set level bulk subscription", told := [("it or the AMF does not support the AMF Set level Bulk Subscription feature", true)], done := false }
  broken := { nfType := "SMF", deed := "requests an AMF Set level bulk subscription", told := [("it or the AMF does not support the AMF Set level Bulk Subscription feature", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setSubscriptionNeedsItsFeature.watch : Watch setSubscriptionNeedsItsFeature where read := amfDeeds "set subscription needs its feature"

/-- How it is taken. -/
def setSubscriptionIsUnderstoodCases : List CommonDuty := [
  ⟨"considers that the subscription applies throughout the AMF set", [["it has an AMF Set level bulk subscription"]]⟩,
  ⟨"considers the subscription as still available", [["it has an AMF Set level bulk subscription", "the AMF instance where it was created has failed or restarted"]]⟩,
  ⟨"accepts an event report of another AMF instance than the one where it was created", [["it has an AMF Set level bulk subscription"]]⟩,
  ⟨"aggregates the reports of all the AMF instances of the AMF set", [["it has an AMF Set level bulk subscription", "it derives the overall report for the AMF set"]]⟩]
/-- How a consumer takes a subscription for the AMF set: it applies throughout the set, it stays when the AMF where it was created fails or restarts, and its reports can come from another AMF. It puts together the whole report from those of all the AMFs of the set. -/
abbrev setSubscriptionIsUnderstood : Rule (AmfDeed "set subscription is understood") where
  sources := [⟨"29.518", "5.3.1.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue setSubscriptionIsUnderstoodCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "considers that the subscription applies throughout the AMF set", told := [("it has an AMF Set level bulk subscription", true)], done := true }
  broken := { nfType := "SMF", deed := "aggregates the reports of all the AMF instances of the AMF set", told := [("it has an AMF Set level bulk subscription", true), ("it derives the overall report for the AMF set", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setSubscriptionIsUnderstood.watch : Watch setSubscriptionIsUnderstood where read := amfDeeds "set subscription is understood"

/-- Who reports. -/
def eachAmfOfTheSetReportsCases : List CommonDuty := [
  ⟨"sends its own reports with the status of all the target UEs that it supports", [["an AMF Set level bulk subscription applies to it"]]⟩]
/-- Each AMF of the set sends its own reports, with the states of all the target UEs that it serves. -/
abbrev eachAmfOfTheSetReports : Rule (AmfDeed "each amf of the set reports") where
  sources := [⟨"29.518", "5.3.1.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue eachAmfOfTheSetReportsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends its own reports with the status of all the target UEs that it supports", told := [("an AMF Set level bulk subscription applies to it", true)], done := true }
  broken := { nfType := "AMF", deed := "sends its own reports with the status of all the target UEs that it supports", told := [("an AMF Set level bulk subscription applies to it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachAmfOfTheSetReports.watch : Watch eachAmfOfTheSetReports where read := amfDeeds "each amf of the set reports"

/-- What the notification has. -/
def setReportsNameTheirAmfContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the subscription is an AMF Set level bulk subscription"]], [], [], ["amfId"], []⟩]
/-- Each notification for a subscription of the AMF set has the instance identity of the AMF that sends it. -/
abbrev setReportsNameTheirAmf : Rule (AmfSent "set reports name their amf") where
  sources := [⟨"29.518", "5.3.1.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents setReportsNameTheirAmfContents).isEmpty
  demands x := (x.contents setReportsNameTheirAmfContents).all x.contains
  respected := { sent := procedureAsk "Event Notify" "{\"amfId\":{\"x\":1}}", told := [("the subscription is an AMF Set level bulk subscription", true)] }
  broken := { sent := procedureAsk "Event Notify", told := [("the subscription is an AMF Set level bulk subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setReportsNameTheirAmf.watch : Watch setReportsNameTheirAmf where read := amfMessages "set reports name their amf"

/-- Which subscription the target has. -/
def groupSubscriptionGoesToAnotherSetCases : List CommonDuty := [
  ⟨"sets amfSetLevelBulkSubs to true for the subscription", [["it transfers an AMF Set level bulk subscription to a group of UEs to an AMF of another AMF set", "it supports the AMF Set level Bulk Subscription feature"]]⟩,
  ⟨"creates a new AMF Set level bulk subscription", [["it takes over a bulk subscription to a group of UEs from the source AMF", "it was an AMF Set level one in the source AMF", "it supports the AMF Set level Bulk Subscription feature", "the source AMF supports the AMF Set level Bulk Subscription feature", "none exists yet for the corresponding subscription"]]⟩,
  ⟨"creates a new subscription that applies only to itself", [["it takes over a bulk subscription to a group of UEs from the source AMF", "it supports the AMF Set level Bulk Subscription feature", "the source AMF does not support the AMF Set level Bulk Subscription feature", "none exists yet for the corresponding subscription"], ["it takes over a bulk subscription to a group of UEs from the source AMF", "it was an AMF Set level one in the source AMF", "it does not support the AMF Set level Bulk Subscription feature", "the source AMF supports the AMF Set level Bulk Subscription feature", "none exists yet for the corresponding subscription"]]⟩]
/-- When a member of a group goes to an AMF of another set, a source AMF with the feature marks the subscription to the group as one of the set (`amfSetLevelBulkSubs`). The target AMF creates the subscription if it has none for it: for its whole set when both AMFs have the feature, and for itself alone when only one of them has it. -/
abbrev groupSubscriptionGoesToAnotherSet : Rule (AmfDeed "group subscription goes to another set") where
  sources := [⟨"29.518", "5.3.1.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue groupSubscriptionGoesToAnotherSetCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sets amfSetLevelBulkSubs to true for the subscription", told := [("it transfers an AMF Set level bulk subscription to a group of UEs to an AMF of another AMF set", true), ("it supports the AMF Set level Bulk Subscription feature", true)], done := true }
  broken := { nfType := "AMF", deed := "creates a new subscription that applies only to itself", told := [("it takes over a bulk subscription to a group of UEs from the source AMF", true), ("it supports the AMF Set level Bulk Subscription feature", true), ("the source AMF does not support the AMF Set level Bulk Subscription feature", true), ("none exists yet for the corresponding subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupSubscriptionGoesToAnotherSet.watch : Watch groupSubscriptionGoesToAnotherSet where read := amfDeeds "group subscription goes to another set"

/-- What it does not create. -/
def groupSubscriptionIsNotCreatedTwiceCases : List CommonDuty := [
  ⟨"creates a new subscription to the group", [["it takes over a bulk subscription to a group of UEs from the source AMF", "it already has one for the corresponding subscription"]]⟩,
  ⟨"creates a new AMF Set level bulk subscription", [["it takes over a bulk subscription to a group of UEs from the source AMF", "the source AMF does not support the AMF Set level Bulk Subscription feature"], ["it takes over a bulk subscription to a group of UEs from the source AMF", "it does not support the AMF Set level Bulk Subscription feature"]]⟩]
/-- The target AMF creates no new subscription to the group when it has one already for the same subscription. When only one of the two AMFs has the feature, it creates none that applies to its set. -/
abbrev groupSubscriptionIsNotCreatedTwice : Rule (AmfDeed "group subscription is not created twice") where
  sources := [⟨"29.518", "5.3.1.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue groupSubscriptionIsNotCreatedTwiceCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "creates a new subscription to the group", told := [("it takes over a bulk subscription to a group of UEs from the source AMF", true), ("it already has one for the corresponding subscription", true)], done := false }
  broken := { nfType := "AMF", deed := "creates a new AMF Set level bulk subscription", told := [("it takes over a bulk subscription to a group of UEs from the source AMF", true), ("the source AMF does not support the AMF Set level Bulk Subscription feature", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupSubscriptionIsNotCreatedTwice.watch : Watch groupSubscriptionIsNotCreatedTwice where read := amfDeeds "group subscription is not created twice"

end FiveG.Amf
