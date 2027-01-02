import FiveG.Amf.ExposureEnumerations

/-! The structured data types of the event exposure service of the AMF: what is subscribed to, and how a subscription is changed (29.518 6.2.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality, with the spelling of the OpenAPI file. A condition on the value itself is written with the words of `FiveG/SmPolicy/Conditions.lean`; the others are told by the sender, or read from the message around the value (`exposurePlaces`). -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (has saysTrue gives lists feature notSo)

/-! ## Circumstances -/

/-- A network function subscribes for another one, such as a UDM for a NEF. -/
def onBehalf : String := "the consumer subscribes for another network function"
def triggerIs (t : String) : String := "the trigger of the subscription is " ++ t
def targetsAnyUe : String := "the subscription is for any UE"
def targetsGroup : String := "the subscription is for a group of UEs"
/-- The event subscription goes from the source AMF to the target AMF in a mobility of the UE. -/
def eventsMove : String := "the event subscription goes from a source AMF to a target AMF"
def inSubscribeRequest : String := "it is in a request to subscribe to events"
def inSubscribeAnswer : String := "it is in an answer about a subscription to events"
def immediateReportsThere : String := "immediate reports are available"
/-- The reports do not go in the answer, but to the other network function. -/
def reportsGoElsewhere : String := "the immediate reports have no place in the answer, since the consumer subscribed for another network function"
def presenceReported : String := "the presence of the UE in the area is reported"
def transactionsBySlice : String := "the numbers of transactions are wanted by slice"
def transactionsByLocation : String := "the numbers of transactions are wanted by location"
def countsLcsUes : String := "the UEs with a subscription to LCS broadcast assistance data are counted"

def isEvent (name : String) : String := gives name "type"
/-- The subscription to the reachability of the UE for downlink traffic. -/
def reachableForDl : List String := [isEvent "REACHABILITY_REPORT", gives "UE_REACHABLE_DL_TRAFFIC" "reachabilityFilter"]

/-! ## Forms -/

/-- A number from 0, without useless zero. -/
def isPlainIndex (s : String) : Bool := decimalTo 1000000000 s
/-- What the path of a change points to: the place behind the last event, an event, a list of an event with its key, or a list of members of the group.
From: 29.518 6.2.6.2.14, 29.518 6.2.6.2.18 -/
inductive ChangedPlace where
  | newEvent | event | area | filter | excluded | included | nowhere
deriving DecidableEq
/-- The place to which this JSON pointer leads.
From: 29.518 6.2.6.2.14 -/
def placeOfPath (s : String) : ChangedPlace := match cut '/' s with
  | ["", "eventList", "-"] => .newEvent
  | ["", "eventList", n] => if isPlainIndex n then .event else .nowhere
  | ["", "eventList", n, "presenceInfoList", k] => if isPlainIndex n && isPlainIndex k then .area else .nowhere
  | ["", "eventList", n, f] => if isPlainIndex n && ["notifyForSupiList", "notifyForGroupList", "notifyForSnssaiDnnList"].contains f then .filter else .nowhere
  | ["", f] => if ["excludeSupiList", "excludeGpsiList"].contains f then .excluded else if ["includeSupiList", "includeGpsiList"].contains f then .included else .nowhere
  | _ => .nowhere
/-- `MM-` or `SM-` and one to three digits. -/
def isNasReleaseCode (s : String) : Bool := match cut '-' s with | [a, n] => (a == "MM" || a == "SM") && digitsIn 1 3 n | _ => false
def isTypeCode (s : String) : Bool := match after "imeitac-" s with | some r => charsIn Char.isDigit 8 8 r | none => false

/-! ## Tables -/

/-- The types of a subscription and of what it is about. -/
def eventSubscriptionTypes : List CommonType := [
  ⟨"AmfEventSubscription", "6.2.6.2.2", [
    need "eventList" (many "AmfEvent") "the events subscribed to, or in an answer those that the AMF accepted", need "eventNotifyUri" (one "Uri") "where the events are notified",
    need "notifyCorrelationId" words "the correlation identity of the notifications", need "nfId" (one "NfInstanceId") "the network function instance that creates the subscription",
    cond "subsChangeNotifyUri" (one "Uri") "where the identity of a new subscription is notified" [[onBehalf]], cond "subsChangeNotifyCorrelationId" words "the correlation identity of the notifications on the identity of a new subscription" [[onBehalf]],
    loose "supi" (one "Supi") "the SUPI of the UE subscribed to", loose "groupId" (one "GroupId") "the group of UEs subscribed to",
    offer "excludeSupiList" (many "Supi") "the SUPIs of the members that the group subscription leaves out" [[has "groupId"]], offer "excludeGpsiList" (many "Gpsi") "the GPSIs of the members that the group subscription leaves out" [[has "groupId"]],
    offer "includeSupiList" (many "Supi") "the SUPIs of the members that the group subscription takes in" [[has "groupId"]], offer "includeGpsiList" (many "Gpsi") "the GPSIs of the members that the group subscription takes in" [[has "groupId"]],
    loose "gpsi" (one "Gpsi") "the GPSI of the UE subscribed to", loose "pei" (one "Pei") "the PEI of the UE subscribed to", cond "anyUE" .flagValue "whether the subscription is for any UE" [[targetsAnyUe]],
    free "options" (one "AmfEventMode") "how the reports are generated",
    { name := "sourceNfType", form := (one "NFType"), says := "the type of the network function for which the consumer subscribes", optional := true, wanted := [[onBehalf]] },
    free "termNotifyInd" .flagValue "whether the end of the subscription is to be notified"], []⟩,
  ⟨"AmfEvent", "6.2.6.2.3", [
    need "type" (one "AmfEventType") "the event to report", free "immediateFlag" .flagValue "whether a report of the current value is wanted at once",
    { name := "areaList", form := (many "AmfEventArea"), says := "the areas of the event", optional := true, barred := [(has "presenceInfoList", true)] },
    free "locationFilterList" (many "LocationFilter") "the changes of the location to report", free "locationTrendsFilterList" (many "LocationFilter") "the granularity of the location trends",
    { name := "refId", form := (one "ReferenceId"), says := "the reference identity of the event", optional := true, needed := [["the UDM subscribes for a monitoring configuration that has a reference identity"]] },
    free "trafficDescriptorList" (many "TrafficDescriptor") "the traffic whose failures count for the availability of the UE",
    { name := "reportUeReachable", form := .flagValue, says := "whether the target AMF is to tell the subscriber when the UE becomes reachable",
      needed := ([[isEvent "AVAILABILITY_AFTER_DDN_FAILURE"], reachableForDl].map fun c => "the source AMF asks the target AMF to tell the subscriber when the UE becomes reachable" :: c), offered := [[isEvent "AVAILABILITY_AFTER_DDN_FAILURE"], reachableForDl] },
    free "reachabilityFilter" (one "ReachabilityFilter") "which reachability is subscribed to", offer "udmDetectInd" .flagValue "whether the UDM detects the reachability of the UE" [reachableForDl],
    offer "maxReports" (.whole none none) "the greatest number of reports of the event" [[triggerIs "CONTINUOUS"], [triggerIs "PERIODIC"]], free "presenceInfoList" (.mapFrom words (one "PresenceInfo")) "the presence reporting areas by their identities",
    cond "maxResponseTime" (one "DurationSec") "the maximum response time that the AF configured" [reachableForDl ++ ["the UDM subscribes for an AF that set a maximum response time"]],
    cond "targetArea" (one "TargetArea") "the tracking areas whose slices are wanted" [[isEvent "SNSSAI_TA_MAPPING_REPORT"]],
    { name := "snssaiFilter", form := (many "ExtSnssai"), says := "the slices that the event is about", optional := true, needed := [[isEvent "UE_MM_TRANSACTION_REPORT", transactionsBySlice]], offered := [[isEvent "SNSSAI_TA_MAPPING_REPORT"]] },
    offer "ueInAreaFilter" (one "UeInAreaFilter") "which UEs of the area count" [[isEvent "UES_IN_AREA_REPORT"]], offer "minInterval" (one "DurationSec") "the least time between two reports" [reachableForDl, [isEvent "LOCATION_REPORT", triggerIs "CONTINUOUS"]],
    offer "nextReport" (one "DateTime") "the time before which no further report is sent" [[eventsMove, has "minInterval"]],
    offer "idleStatusInd" .flagValue "whether the idle status is wanted" [[isEvent "REACHABILITY_REPORT"], [isEvent "AVAILABILITY_AFTER_DDN_FAILURE"]],
    cond "dispersionArea" (one "DispersionArea") "the area of the events for dispersion analytics" [[isEvent "UE_MM_TRANSACTION_REPORT", transactionsByLocation], [isEvent "UE_LOCATION_TRENDS"]],
    { name := "nextPeriodicReportTime", form := (one "DateTime"), says := "when the next periodic report is due", optional := true, wanted := [[eventsMove, "periodic reports of the event are still to come"]] },
    offer "adjustAoIOnRa" .flagValue "whether the AMF may adjust the area of interest to the registration area" [[isEvent "PRESENCE_IN_AOI_REPORT"]],
    offer "ranTimingSynchroStatusChange" .flagValue "whether changes of the timing synchronisation status of the RAN are subscribed to" [[isEvent "PRESENCE_IN_AOI_REPORT"]],
    offer "notifyForSupiList" (many "Supi") "the UEs for which the events of the area are reported" [[isEvent "PRESENCE_IN_AOI_REPORT", targetsAnyUe]], offer "notifyForGroupList" (many "GroupId") "the groups for whose UEs the events of the area are reported" [[isEvent "PRESENCE_IN_AOI_REPORT"]],
    offer "notifyForSnssaiDnnList" (many "SnssaiDnnItem") "the DNNs and slices of the PDU sessions of the UEs for which the events of the area are reported" [[isEvent "PRESENCE_IN_AOI_REPORT"]],
    cond "assignTrajectory" (one "Trajectory") "the trajectory assigned to the UE" [[isEvent "TRAJECTORY_TRACKING_REPORT"]],
    offer "reportingThreshold" (.whole none none) "the number of UEs whose crossing, up or down, causes a report" [[isEvent "UES_IN_AREA_REPORT", countsLcsUes]],
    offer "smCommFailureFilter" (one "SmCommFailureFilter") "the PDU session whose communication failures are to be reported" [[isEvent "COMMUNICATION_FAILURE_REPORT"]],
    offer "uePosCapRequestedInd" .onlyTrue "the positioning capabilities of each UE reported in the area are wanted" [[isEvent "PRESENCE_IN_AOI_REPORT"]],
    offer "twList" (many "TimeWindow") "the time windows in which the signalling statistics are collected" [[isEvent "SIGNALLING_MEASUREMENT_REPORT", triggerIs "ONE_TIME"], [isEvent "SIGNALLING_MEASUREMENT_UE_RELATED_REPORT"]],
    cond "uavAltitudeReportingConfig" (one "UavAltitudeReportingConfig") "how the altitude of the UE is reported" [[isEvent "ALTITUDE_REPORT"]]], []⟩,
  ⟨"AmfEventMode", "6.2.6.2.6", [
    need "trigger" (one "AmfEventTrigger") "what triggers the reports",
    { name := "maxReports", form := (.whole none none), says := "the greatest number of reports of each event", needed := [[gives "CONTINUOUS" "trigger", notSo (has "expiry")]], offered := [[gives "CONTINUOUS" "trigger"], [gives "PERIODIC" "trigger"]] },
    { name := "expiry", form := (one "DateTime"), says := "the time after which the subscription is no longer valid",
      needed := [[inSubscribeAnswer, "the AMF has to give an expiry time, by its policy and the time asked for"]], offered := [[inSubscribeRequest], [inSubscribeAnswer]] },
    cond "repPeriod" (one "DurationSec") "the period of the reports" [[gives "PERIODIC" "trigger"]], offer "sampRatio" (one "SamplingRatio") "the part of the target UEs to report on" [[targetsGroup], [targetsAnyUe]],
    offer "partitioningCriteria" (many "PartitioningCriteria") "the criteria that choose the UEs to which the ratio applies" [[has "sampRatio", targetsGroup], [has "sampRatio", targetsAnyUe]],
    free "notifFlag" (one "NotificationFlag") "whether the notifications are muted, sent, or retrieved",
    { name := "mutingExcInstructions", form := (one "MutingExceptionInstructions"), says := "what the AMF does when an exception occurs while the events are muted", optional := true, offered := [[gives "DEACTIVATE" "notifFlag"]], barred := [(inSubscribeAnswer, true)] },
    { name := "mutingNotSettings", form := (one "MutingNotificationsSettings"), says := "the settings of the AMF for muted notifications", optional := true, offered := [["the notifications are muted"]], barred := [(inSubscribeRequest, true)] },
    offer "varRepPeriodInfo" (many "VarRepPeriod") "how the period of the reports varies" [[gives "PERIODIC" "trigger"]]], [.callsOne "trigger" ["CONTINUOUS"] ["maxReports", "expiry"]]⟩,
  ⟨"AmfEventArea", "6.2.6.2.16", [
    cond "presenceInfo" (one "PresenceInfo") "the presence reporting area, or the tracking areas and cells" [["the area of interest is neither a LADN service area nor the service area of a slice"]],
    cond "ladnInfo" (one "LadnInfo") "the LADN whose service area it is" [["the area of interest is a LADN service area"]],
    cond "sliceAreaRestrictionInfo" (one "SliceAreaRestrictionInfo") "the slice whose service area it is" [["the area of interest is where a slice is supported that is partially allowed or restricted to its area of service"]],
    { name := "sNssai", form := (one "Snssai"), says := "the slice of the area", optional := true, needed := [["the number of UEs of a slice is wanted"], ["the number of UEs of a slice and a network slice instance is wanted"]] },
    { name := "nsiId", form := (one "NsiId"), says := "the network slice instance of the slice of the area", optional := true, needed := [["the number of UEs of a slice and a network slice instance is wanted"]] }], []⟩,
  ⟨"LadnInfo", "6.2.6.2.17", [need "ladn" words "the DNN of the LADN", cond "presence" (one "PresenceState") "the presence of the UE in the area" [[presenceReported]]], []⟩,
  ⟨"TrafficDescriptor", "6.2.6.2.20", [held "dnn" (one "Dnn") "the DNN of the traffic", held "sNssai" (one "Snssai") "the slice of the PDU session of the traffic", held "dddTrafficDescriptorList" (many "DddTrafficDescriptor") "the descriptors of the downlink traffic"], []⟩,
  ⟨"TargetArea", "6.2.6.2.24", [loose "taList" (many "Tai") "the tracking areas", loose "taiRangeList" (many "TaiRange") "the ranges of tracking areas", cond "anyTa" .flagValue "whether any tracking area is meant" [["any tracking area is meant"]]], []⟩,
  ⟨"UeInAreaFilter", "6.2.6.2.27", [
    loose "ueType" (one "UeType") "the type of the UEs to count", { name := "aerialSrvDnnInd", form := .flagValue, says := "whether only UEs with PDU sessions for aerial service count", offered := [[gives "AERIAL_UE" "ueType"]] },
    offer "ueIdOmitInd" .flagValue "whether the reports leave out the identities of the UEs" [[gives "AERIAL_UE" "ueType"]], free "lcsBroadcastingAssistanceDataType" (one "LcsBroadcastAssistanceTypesData") "the types of LCS broadcast assistance data to which the UEs are subscribed"],
    [.oneGroup ["ueType", "aerialSrvDnnInd", "ueIdOmitInd"] ["lcsBroadcastingAssistanceDataType"]]⟩,
  ⟨"DispersionArea", "6.2.6.2.31", [
    loose "taiList" (many "Tai") "the tracking areas where UEs count", loose "ranNodeIdList" (many "GlobalRanNodeId") "the RAN nodes where UEs count", loose "ncgiList" (many "Ncgi") "the NR cells where UEs count", loose "ecgiList" (many "Ecgi") "the E-UTRAN cells where UEs count",
    loose "n3gaInd" .flagValue "whether UEs count over non-3GPP access"], [.oneOnly ["taiList", "ranNodeIdList", "ncgiList", "ecgiList", "n3gaInd"]]⟩,
  ⟨"SliceAreaRestrictionInfo", "6.2.6.2.34", [need "sNssai" (one "Snssai") "the slice that is partially allowed or restricted to its area of service", cond "presence" (one "PresenceState") "the presence of the UE in the area of the slice" [[presenceReported]]], []⟩,
  ⟨"ScheduledArea", "6.2.6.2.35", [
    loose "taiList" (many "Tai") "the tracking areas of the scheduled area", loose "ranNodeIdList" (many "GlobalRanNodeId") "the RAN nodes of the scheduled area", loose "ncgiList" (many "Ncgi") "the NR cells of the scheduled area",
    loose "ecgiList" (many "Ecgi") "the E-UTRAN cells of the scheduled area", free "enterTime" (one "DateTime") "when the UE is to enter the area", free "leaveTime" (one "DateTime") "when the UE is to leave the area",
    free "altitudeLow" (one "Altitude") "the lowest altitude allowed in the area", free "altitudeHigh" (one "Altitude") "the highest altitude allowed in the area"], [.someOf ["taiList", "ranNodeIdList", "ncgiList", "ecgiList"]]⟩,
  ⟨"TrajectorySegment", "6.2.6.2.36", [need "scheduledAreaList" (many "ScheduledArea") "the scheduled areas of the segment"], []⟩,
  ⟨"Trajectory", "6.2.6.2.37", [
    loose "scheduledAreaList" (many "ScheduledArea") "the scheduled areas of the trajectory", loose "segmentList" (many "TrajectorySegment") "the segments of the trajectory",
    free "acceptableDeviationTime" (one "DurationSec") "for how long the UE may be off its trajectory without a report"], [.oneOnly ["scheduledAreaList", "segmentList"]]⟩,
  ⟨"SmCommFailureFilter", "6.2.6.2.38", [need "dnn" (one "Dnn") "the DNN of the PDU session", need "snssai" (one "Snssai") "the slice of the PDU session"], []⟩,
  ⟨"UavAltitudeReportingConfig", "6.2.6.2.39", [
    need "rptThresholdMin" (one "Altitude") "the altitude below which a report is due", need "rptThresholdMax" (one "Altitude") "the altitude above which a report is due",
    free "altReportPeriod" (.whole (some 120) (some 1800000)) "for how many milliseconds the criteria have to be met before a report", free "altReportEventTrigger" (many "AltReportEventTrigger") "the events that cause a report of the altitude"], []⟩]

/-- The types of the messages that create or change a subscription. -/
def subscriptionMessageTypes : List CommonType := [
  ⟨"AmfCreateEventSubscription", "6.2.6.2.12", [
    need "subscription" (one "AmfEventSubscription") "the subscription to create", cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    cond "oldGuami" (one "Guami") "the GUAMI of the AMF that served the UE" [[plannedRemoval]], offer "udrRestartInd" .flagValue "whether the UDM subscribes again because the data of the UDR were restored" [["the UDM sends the message"]]], []⟩,
  ⟨"AmfCreatedEventSubscription", "6.2.6.2.13", [
    need "subscription" (one "AmfEventSubscription") "the subscription that was created", need "subscriptionId" (one "Uri") "the URI of the subscription that was created",
    { name := "reportList", form := (many "AmfEventReport"), says := "the immediate reports", optional := true, offered := [[immediateReportsThere]], barred := [(reportsGoElsewhere, true)] },
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]]], []⟩,
  ⟨"AmfUpdateEventSubscriptionItem", "6.2.6.2.14", [
    need "op" (.oneOf ["add", "remove", "replace"]) "the patch operation", need "path" (.such fun s => placeOfPath s != .nowhere) "the place in the subscription that changes", cond "value" .anyJson "the new value at this place" [[gives "add" "op"], [gives "replace" "op"]]], []⟩,
  ⟨"AmfUpdatedEventSubscription", "6.2.6.2.15", [
    need "subscription" (one "AmfEventSubscription") "the subscription after the change",
    { name := "reportList", form := (many "AmfEventReport"), says := "the immediate reports", optional := true, needed := [["immediate reports are available for an event added with immediateFlag", "the consumer subscribed for itself"]],
      offered := [[immediateReportsThere]], barred := [(onBehalf, true)] }], []⟩,
  ⟨"AmfUpdateEventOptionItem", "6.2.6.2.18", [
    need "op" (.oneOf ["replace"]) "the patch operation", need "path" (.oneOf ["/options/expiry", "/options/notifFlag", "/options/mutingExcInstructions"]) "the option that changes", need "value" .anyJson "the new value of the option"], []⟩]

end FiveG.Amf
