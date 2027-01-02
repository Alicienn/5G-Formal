import FiveG.Amf.ExposureTypes

/-! The structured data types of the event exposure service of the AMF: what is reported, the book of all its types, what its flags and its absent attributes mean (29.518 6.2.6.2).
The rows come from the tables of each clause, with the spelling of the OpenAPI file: `ueIdExt` in a report, where the table writes `ueIdExtList`, and `subsRegTimer` in the idle status, where the table writes `subsregTimer`. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook PolicyBond PolicyMeaning has saysTrue gives lists feature notSo rowsIn meaningsIn)

/-! ## Circumstances -/

/-- The notification tells a consumer the identity of a subscription that the AMF created in a mobility of the UE. -/
def tellsNewSubscription : String := "the notification tells the identity of a new subscription"
def hasChangeCorrelation : String := "the subscription has a correlation identity for its changes"
def idsOmitted : String := "the subscription asked to leave out the identities of the UEs"
/-- The first notification on an area of interest for any UE, when no UE is in it. -/
def nobodyInArea : String := "the subscription is for any UE, and no UE is in the area at the first notification"
def posCapRequested : String := "the subscription asked for the positioning capabilities"
def forDownlink : String := "the report is about the reachability of the UE for downlink traffic"

/-- An identity of the UE in a report: it is there when the AMF has it, and never in the report of a number of UEs. -/
def reportedIdentity (name type says : String) : CommonAttribute :=
  { name := name, form := one type, says := says, needed := [[notSo (isEvent "UES_IN_AREA_REPORT"), isAvailable name]], barred := [(isEvent "UES_IN_AREA_REPORT", true), (nobodyInArea, true)] }
/-- A positioning capability in a report on an area of interest: for a UE that the object names. -/
def reportedCapability (name : String) (form : CommonForm) (says : String) (more : List String) : CommonAttribute :=
  cond name form says [more ++ [posCapRequested, has "supi", isAvailable name], more ++ [posCapRequested, has "gpsi", isAvailable name]]
def inAreaReport : String := "it is in a report of the presence in an area of interest"

/-! ## Tables -/

/-- The types of a notification and of what it reports. -/
def eventReportTypes : List CommonType := [
  ⟨"AmfEventNotification", "6.2.6.2.4", [
    cond "notifyCorrelationId" words "the correlation identity that the consumer gave for the notifications" [[notSo tellsNewSubscription], [tellsNewSubscription, notSo hasChangeCorrelation]],
    cond "subsChangeNotifyCorrelationId" words "the correlation identity that the consumer gave for the changes of the subscription" [[tellsNewSubscription, hasChangeCorrelation]], cond "reportList" (many "AmfEventReport") "the reports" [["an event is reported"]],
    { name := "eventSubsSyncInfo", form := one "AmfEventSubsSyncInfo", says := "the active event subscriptions on the UE", offered := [["the AMF synchronises the event subscriptions with the UDM in a mobility of the UE"]] },
    cond "amfId" (one "NfInstanceId") "the AMF instance that sends the report" [["the subscription is one of the level of the AMF set"]]], []⟩,
  ⟨"AmfEventReport", "6.2.6.2.5", [
    need "type" (one "AmfEventType") "the event that causes the report", need "state" (one "AmfEventState") "the state of the event", need "timeStamp" (one "DateTime") "when the event was generated",
    cond "subscriptionId" (one "Uri") "the URI of the subscription that the AMF created" [[isEvent "SUBSCRIPTION_ID_CHANGE"], [isEvent "SUBSCRIPTION_ID_ADDITION"]],
    cond "anyUe" .flagValue "whether the event is that of one UE of a bulk subscription" [["the event is that of one UE of a bulk subscription"], [nobodyInArea]],
    reportedIdentity "supi" "Supi" "the SUPI of the UE reported on", cond "areaList" (many "AmfEventArea") "the areas of interest, and the presence of the UE there" [[isEvent "PRESENCE_IN_AOI_REPORT"]],
    cond "refId" (one "ReferenceId") "the reference identity of the event" [["a reference identity was associated with the event"]], reportedIdentity "gpsi" "Gpsi" "the GPSI of the UE reported on",
    { name := "pei", form := one "Pei", says := "the PEI of the UE reported on", optional := true, needed := [["the subscription on a single UE names it by its PEI"]], offered := [["the event is that of a certain UE, or of any UE"]],
      barred := [(isEvent "UES_IN_AREA_REPORT", true), (nobodyInArea, true)] },
    free "location" (one "UserLocation") "the location of the UE",
    { name := "additionalLocation", form := one "UserLocation", says := "the location of the UE over non-3GPP access", optional := true, needed := [[has "location", "the AMF reports a location over 3GPP access and one over non-3GPP access"]] },
    free "timezone" (one "TimeZone") "the time zone of the UE",
    { name := "accessTypeList", form := many "AccessType", says := "the access types of the UE, or those over which it is reachable", optional := true, needed := [["the report says that the UE is reachable for downlink traffic"]], barred := [(isEvent "SNSSAI_TA_MAPPING_REPORT", true)] },
    free "rmInfoList" (many "RmInfo") "the registration state of the UE", free "cmInfoList" (many "CmInfo") "the connection management state of the UE", free "reachability" (one "UeReachability") "the reachability of the UE",
    free "commFailure" (one "CommunicationFailure") "the communication failure of the UE",
    { name := "lossOfConnectReason", form := one "LossOfConnectivityReason", says := "why the connectivity was lost", optional := true, wanted := [[isEvent "LOSS_OF_CONNECTIVITY"]] },
    free "numberOfUes" (.whole none none) "the number of UEs in the area", free "5gsUserStateList" (many "5GsUserStateInfo") "the 5GS user state for each access type",
    cond "typeCode" (.such isTypeCode) "the type allocation code of the UE" [[isEvent "TYPE_ALLOCATION_CODE_REPORT"]],
    cond "registrationNumber" (.whole none none) "the number of mobility registrations until the expiry time of the subscription" [[isEvent "FREQUENT_MOBILITY_REGISTRATION_REPORT"]],
    { name := "maxAvailabilityTime", form := one "DateTime", says := "until when the UE is expected to be reachable", optional := true, offered := [[isEvent "REACHABILITY_REPORT", forDownlink]] },
    { name := "ueIdExt", form := many "UEIdExt", says := "further SUPIs and GPSIs", needed := [["several SUPIs or GPSIs have to be given", feature "ENA", notSo idsOmitted]], barred := [(idsOmitted, true), (nobodyInArea, true)] },
    cond "snssaiTaiList" (many "SnssaiTaiMapping") "the slices supported in the tracking areas" [[isEvent "SNSSAI_TA_MAPPING_REPORT"]],
    offer "idleStatusIndication" (one "IdleStatusIndication") "the idle status of the UE" [[isEvent "REACHABILITY_REPORT"], [isEvent "AVAILABILITY_AFTER_DDN_FAILURE"]],
    cond "ueAccessBehaviorTrends" (many "UeAccessBehaviorReportItem") "the trends of the access behaviour of the UE in the period" [[isEvent "UE_ACCESS_BEHAVIOR_TRENDS"]],
    cond "ueLocationTrends" (many "UeLocationTrendsReportItem") "the trends of the location of the UE in the period" [[isEvent "UE_LOCATION_TRENDS"]],
    cond "mmTransLocationReportList" (many "MmTransactionLocationReportItem") "the numbers of transactions by location in the period" [[isEvent "UE_MM_TRANSACTION_REPORT", transactionsByLocation]],
    cond "mmTransSliceReportList" (many "MmTransactionSliceReportItem") "the numbers of transactions by slice in the period" [[isEvent "UE_MM_TRANSACTION_REPORT", transactionsBySlice]],
    offer "termReason" (one "SubTerminationReason") "why the subscription ended" [[isEvent "SUBSCRIPTION_TERMINATION"]],
    { name := "unavailabilityPeriod", form := one "DurationSec", says := "the unavailability period that the UE reported or that the AMF knows, or what is left of it", optional := true, needed := [[isEvent "LOSS_OF_CONNECTIVITY", "the unavailability period of the UE is known"]] },
    cond "trajRepReason" (one "TrajectoryReportReason") "why the trajectory is reported on" [[isEvent "TRAJECTORY_TRACKING_REPORT"]], cond "tai" (one "Tai") "the tracking area of the UE" [[isEvent "TRAJECTORY_TRACKING_REPORT"]],
    { name := "altitude", form := one "Altitude", says := "the altitude of the UE", offered := [[isEvent "TRAJECTORY_TRACKING_REPORT", "the UE left the range of altitudes of its trajectory"], [isEvent "ALTITUDE_REPORT", "the UE meets the condition for a report of its altitude"]] },
    reportedCapability "uePosCap" (one "UePositioningCapabilities") "the positioning capabilities of the UE" [isEvent "PRESENCE_IN_AOI_REPORT"],
    reportedCapability "ueUpPosCap" (many "UeUpPositioningCapabilities") "the user plane positioning capabilities of the UE" [isEvent "PRESENCE_IN_AOI_REPORT"],
    cond "signallingMeasurementInfo" (one "SignallingMeasurementInfo") "the signalling measurements of the AMF" [[isEvent "SIGNALLING_MEASUREMENT_REPORT"]],
    cond "uavAltRptFailureInd" (one "UavAltRptFailureCause") "why the altitude is not reported" [[isEvent "ALTITUDE_REPORT", "the NG-RAN said that the request to report flight information failed"]],
    cond "signallingMeasurementUeRelatedInfo" (one "SignallingMeasurementUeRelatedInfo") "the signalling measurements of the AMF on the UEs" [[isEvent "SIGNALLING_MEASUREMENT_UE_RELATED_REPORT"]],
    cond "expiry" (one "DateTime") "the time after which the added subscription is no longer valid" [[isEvent "SUBSCRIPTION_ID_ADDITION"]]], []⟩,
  ⟨"AmfEventState", "6.2.6.2.7", [need "active" .flagValue "whether the event goes on to generate reports", free "remainReports" (.whole none none) "how many reports are still to come", free "remainDuration" (one "DurationSec") "for how long reports are still to come"], []⟩,
  ⟨"RmInfo", "6.2.6.2.8", [need "rmState" (one "RmState") "the registration state", need "accessType" (one "AccessType") "the access type of the registration state"], []⟩,
  ⟨"CmInfo", "6.2.6.2.9", [need "cmState" (one "CmState") "the connection management state", need "accessType" (one "AccessType") "the access type of the connection management state"], []⟩,
  ⟨"CommunicationFailure", "6.2.6.2.11", [free "nasReleaseCode" (.such isNasReleaseCode) "the NAS release code", free "ranReleaseCode" (one "NgApCause") "the release code of the RAN"], []⟩,
  ⟨"5GsUserStateInfo", "6.2.6.2.19", [need "5gsUserState" (one "5GsUserState") "the 5GS user state", need "accessType" (one "AccessType") "the access type of the 5GS user state"], []⟩,
  ⟨"UEIdExt", "6.2.6.2.21", [
    held "supi" (one "Supi") "the SUPI of the UE reported on", held "gpsi" (one "Gpsi") "the GPSI of the UE reported on",
    reportedCapability "uePosCap" (one "UePositioningCapabilities") "the positioning capabilities of the UE" [inAreaReport], reportedCapability "ueUpPosCap" (many "UeUpPositioningCapabilities") "the user plane positioning capabilities of the UE" [inAreaReport]], []⟩,
  ⟨"AmfEventSubsSyncInfo", "6.2.6.2.22", [need "subscriptionList" (many "AmfEventSubscriptionInfo") "all the active subscriptions of the AMF on the UE"], []⟩,
  ⟨"AmfEventSubscriptionInfo", "6.2.6.2.23", [
    need "subId" (one "Uri") "the URI of the subscription", need "notifyCorrelationId" words "the correlation identity of the subscription", need "refIdList" (many "ReferenceId") "the reference identities of the events of the subscription, one for each",
    cond "oldSubId" (one "Uri") "the URI of the subscription at the source AMF" [["the new AMF created an identity for a subscription that it took from the old AMF"]]], []⟩,
  ⟨"SnssaiTaiMapping", "6.2.6.2.25", [
    need "reportingArea" (one "TargetArea") "the tracking areas of the mapping", free "accessTypeList" (many "AccessType") "the access types of the tracking areas", held "supportedSnssaiList" (many "SupportedSnssai") "the slices of the tracking areas"], []⟩,
  ⟨"SupportedSnssai", "6.2.6.2.26", [need "sNssai" (one "ExtSnssai") "a slice that is supported", free "restrictionInd" .flagValue "whether the AMF restricts the slice"], []⟩,
  ⟨"IdleStatusIndication", "6.2.6.2.28", [
    free "timeStamp" (one "DateTime") "when the UE became idle again", free "activeTime" (one "DurationSec") "the active time granted to the UE", free "subsRegTimer" (one "DurationSec") "the periodic registration time, subscribed or set by local policy",
    free "edrxCycleLength" (.whole none none) "the length of the eDRX cycle in milliseconds", free "suggestedNumOfDlPackets" (.whole none none) "the number of downlink packets that it is suggested to buffer"], []⟩]

/-- The types of statistics in a report. -/
def eventStatisticsTypes : List CommonType :=
  let earlierOccurrences := [thisRelease, eventsMove, "the source AMF has an occurrence of the event"]
  [⟨"UeAccessBehaviorReportItem", "6.2.6.2.29", [
    need "stateTransitionType" (one "AccessStateTransitionType") "the change of state", need "spacing" (one "DurationSec") "the average time between two such changes", cond "spacingVar" (one "Float") "the variance of the time between two such changes" [[thisRelease]],
    need "duration" (one "DurationSec") "the average time in the state after the change", cond "durationVar" (one "Float") "the variance of the time in the state after the change" [[thisRelease]],
    cond "occurrences" (.whole none none) "the number of such changes in the current interval" [earlierOccurrences], cond "timestamp" (one "DateTime") "when the last such change happened" [[thisRelease]]], []⟩,
  ⟨"UeLocationTrendsReportItem", "6.2.6.2.30", [
    loose "tai" (one "Tai") "the tracking area where the UE arrived", loose "ranNodeId" (one "GlobalRanNodeId") "the RAN node where the UE arrived", loose "ncgi" (one "Ncgi") "the NR cell where the UE arrived", loose "ecgi" (one "Ecgi") "the E-UTRAN cell where the UE arrived",
    loose "n3gaLocation" (one "N3gaLocation") "the non-3GPP location where the UE arrived", need "spacing" (one "DurationSec") "the average time between two arrivals", cond "spacingVar" (one "Float") "the variance of the time between two arrivals" [[thisRelease]],
    need "duration" (one "DurationSec") "the average time of the stay", cond "durationVar" (one "Float") "the variance of the time of the stay" [[thisRelease]], cond "occurrences" (.whole none none) "the number of arrivals in the current interval" [earlierOccurrences],
    need "timestamp" (one "DateTime") "when the UE last arrived"], [.someOf ["tai", "ranNodeId", "ncgi", "ecgi", "n3gaLocation"]]⟩,
  ⟨"MmTransactionLocationReportItem", "6.2.6.2.32", [
    loose "tai" (one "Tai") "the tracking area of the transactions", loose "ncgi" (one "Ncgi") "the NR cell of the transactions", loose "ecgi" (one "Ecgi") "the E-UTRAN cell of the transactions", loose "n3gaLocation" (one "N3gaLocation") "the non-3GPP location of the transactions",
    need "timestamp" (one "DateTime") "when the UE entered the location", need "transactions" (.whole none none) "the number of transactions in the location"], [.someOf ["tai", "ncgi", "ecgi"]]⟩,
  ⟨"MmTransactionSliceReportItem", "6.2.6.2.33", [
    need "snssai" (one "Snssai") "the slice of the transactions", need "timestamp" (one "DateTime") "when the slice was assigned to the UE, or when the UE came to this AMF", need "transactions" (.whole none none) "the number of transactions for the slice"], []⟩,
  ⟨"SignallingMeasurementInfo", "6.2.6.2.39", [free "nfSignallingInfo" (one "NfSignallingInfo") "the signalling statistics of the AMF by service"], []⟩,
  ⟨"SignallingMeasurementUeRelatedInfo", "6.2.6.2.41", [free "ueRelatedInfoList" (many "UeRelatedInfo") "the signalling statistics, an entry for each UE"], []⟩,
  ⟨"UeRelatedInfo", "6.2.6.2.42", [
    loose "supi" (one "Supi") "the SUPI of the UE", loose "gpsi" (one "Gpsi") "the GPSI of the UE", loose "pei" (one "Pei") "the PEI of the UE", free "ueSignallingInfoList" (many "UeSignallingInfo") "the signalling received from the UE or the RAN, by type",
    free "ueStateInfoList" (many "UeStateInfo") "the changes of state of the UE", free "timerInfoList" (many "AmfTimerInfo") "the timers set for the UE", free "dnns" (many "Dnn") "the DNNs of the PDU sessions of the UE", free "snssais" (many "Snssai") "the slices allowed for the UE"],
    [.someOf ["supi", "gpsi", "pei"]]⟩,
  ⟨"UeSignallingInfo", "6.2.6.2.43", [
    need "ueSignallingType" (one "UeSignallingType") "the type of the requests counted", need "numOfReq" (one "Uinteger") "the number of requests received in the period", free "avgRespTime" (one "Uinteger") "the average time from a request to its response",
    free "numOfReqUnresp" (one "Uinteger") "the number of requests of the UE or the RAN without a response in the period", free "numOfReqReject" (one "Uinteger") "the number of requests that the AMF rejected", free "numOfPosteriorReq" (one "Uinteger") "the number of requests that an earlier request caused",
    { name := "reasonOfFailure", form := one "FailureReason", says := "why requests of the UE failed", optional := true, barred := [("the latest procedure succeeded", true)] }], []⟩,
  ⟨"UeStateInfo", "6.2.6.2.44", [need "stateChangeType" (one "StateChangeType") "the change of state counted", need "count" (one "Uinteger") "how often the change happened"], []⟩,
  ⟨"AmfTimerInfo", "6.2.6.2.45", [
    need "amfTimerType" words "the mobility management timer or the back-off timer", need "timerDuration" (one "DurationSec") "the duration of the timer",
    { name := "dnn", form := one "Dnn", says := "the DNN of the back-off timer", optional := true, needed := [["the timer is a back-off timer", "the timer belongs to a DNN and a slice"]], offered := [["the timer is a back-off timer"]] },
    { name := "snssai", form := one "Snssai", says := "the slice of the back-off timer", optional := true, needed := [["the timer is a back-off timer", "the timer belongs to a DNN and a slice"]], offered := [["the timer is a back-off timer"]] }], []⟩]

def exposureObjects : List CommonType := eventSubscriptionTypes ++ subscriptionMessageTypes ++ eventReportTypes ++ eventStatisticsTypes
def exposureBook : TypeBook := { simple := exposureTypesFromElsewhere.map fun (t, _, f) => (t, f), enumerations := subscriptionEnumerations ++ reportEnumerations, objects := exposureObjects }

/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : exposureBook.mentioned.all (fun t => exposureBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : exposureBook.names.eraseDups.length = exposureBook.names.length := by decide +kernel

/-! ## What the attributes of an object ask of each other, and what the flags mean -/

/-- The bonds of a list of types, each with its type. -/
def bondsOfTypes (l : List CommonType) : List PolicyBond := l.flatMap fun t => t.bonds.map fun b => ⟨t.name, [], b⟩

end FiveG.Amf
