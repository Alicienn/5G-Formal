import FiveG.Amf.ProceduresServices
import FiveG.Amf.ExposureNotes

/-! What the readings of 29.518 5.3 to 5.5, 6.2 and 6.4 of January 2027 found missing in the events, the reachability and the location services of the AMF: one rule for each demand, beside those of the other files. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## Events -/

/-- What is done and when. -/
def otherUesShouldBeTakenAsOutsideCases : List CommonDuty := [
  ⟨"takes the UEs that are not in the report as outside the area or in an unknown state", [["the event is PRESENCE_IN_AOI_REPORT", "the subscription is for any UE"]]⟩]
/-- When a consumer subscribed to the presence of any UE in an area, the AMF reports those inside only. The consumer should take the other UEs of this AMF as outside, or their state as unknown. -/
abbrev otherUesShouldBeTakenAsOutside : Rule (AmfDeed "other ues should be taken as outside") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue otherUesShouldBeTakenAsOutsideCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the UEs that are not in the report as outside the area or in an unknown state", told := [("the event is PRESENCE_IN_AOI_REPORT", true), ("the subscription is for any UE", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the UEs that are not in the report as outside the area or in an unknown state", told := [("the event is PRESENCE_IN_AOI_REPORT", true), ("the subscription is for any UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUesShouldBeTakenAsOutside.watch : Watch otherUesShouldBeTakenAsOutside where read := amfDeeds "other ues should be taken as outside"

/-- What is done and when. -/
def crossingOfTheAreaIsReportedCases : List CommonDuty := [
  ⟨"reports the new presence state of the UE", [["the event is PRESENCE_IN_AOI_REPORT", "the reports are continuous", "a UE of the subscription enters the area"], ["the event is PRESENCE_IN_AOI_REPORT", "the reports are continuous", "a UE of the subscription leaves the area"]]⟩]
/-- With continuous reports of the presence in an area, the AMF tells the consumer each time that a UE of the subscription enters the area or leaves it. -/
abbrev crossingOfTheAreaIsReported : Rule (AmfDeed "crossing of the area is reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue crossingOfTheAreaIsReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the new presence state of the UE", told := [("the event is PRESENCE_IN_AOI_REPORT", true), ("the reports are continuous", true), ("a UE of the subscription enters the area", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the new presence state of the UE", told := [("the event is PRESENCE_IN_AOI_REPORT", true), ("the reports are continuous", true), ("a UE of the subscription enters the area", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def crossingOfTheAreaIsReported.watch : Watch crossingOfTheAreaIsReported where read := amfDeeds "crossing of the area is reported"

/-- What is done and when. -/
def sliceMayFilterThePresenceCases : List CommonDuty := [
  ⟨"filters the events by an S-NSSAI, alone or with an NSI ID", [["the event is PRESENCE_IN_AOI_REPORT", "it wants the events of this slice"]]⟩]
/-- A consumer may give an S-NSSAI, alone or with the identity of a network slice instance, to filter the events of the presence in an area. -/
abbrev sliceMayFilterThePresence : Rule (AmfDeed "slice may filter the presence") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue sliceMayFilterThePresenceCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "filters the events by an S-NSSAI, alone or with an NSI ID", told := [("the event is PRESENCE_IN_AOI_REPORT", true), ("it wants the events of this slice", true)], done := true }
  broken := { nfType := "SMF", deed := "filters the events by an S-NSSAI, alone or with an NSI ID", told := [("the event is PRESENCE_IN_AOI_REPORT", true), ("it wants the events of this slice", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceMayFilterThePresence.watch : Watch sliceMayFilterThePresence where read := amfDeeds "slice may filter the presence"

/-- What is not done, and when. -/
def unchangedReachabilityIsNotReportedCases : List CommonDuty := [
  ⟨"sends a further report of the reachability of the UE", [["the subscription is to changes of the status of reachability", "the first notification has been sent", "the status of reachability of the UE has not changed since the last report"]]⟩]
/-- After the first notification for a change of the status of reachability, the AMF reports only when this status changes. That the UE goes into extended DRX, power saving or MICO mode, or does not answer a paging, is by itself no change. -/
abbrev unchangedReachabilityIsNotReported : Rule (AmfDeed "unchanged reachability is not reported") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unchangedReachabilityIsNotReportedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends a further report of the reachability of the UE", told := [("the subscription is to changes of the status of reachability", true), ("the first notification has been sent", true), ("the status of reachability of the UE has not changed since the last report", true)], done := false }
  broken := { nfType := "AMF", deed := "sends a further report of the reachability of the UE", told := [("the subscription is to changes of the status of reachability", true), ("the first notification has been sent", true), ("the status of reachability of the UE has not changed since the last report", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unchangedReachabilityIsNotReported.watch : Watch unchangedReachabilityIsNotReported where read := amfDeeds "unchanged reachability is not reported"

/-- What is done and when. -/
def uesInTheAreaAreNamedCases : List CommonDuty := [
  ⟨"gives the identities of the UEs in the report", [["the event is UES_IN_AREA_REPORT", "it supports eNA"]]⟩]
/-- An AMF that supports eNA gives in a report of the UEs in an area their identities too, not only their number. -/
abbrev uesInTheAreaAreNamed : Rule (AmfDeed "ues in the area are named") where
  sources := [⟨"29.518", "5.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue uesInTheAreaAreNamedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the identities of the UEs in the report", told := [("the event is UES_IN_AREA_REPORT", true), ("it supports eNA", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the identities of the UEs in the report", told := [("the event is UES_IN_AREA_REPORT", true), ("it supports eNA", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uesInTheAreaAreNamed.watch : Watch uesInTheAreaAreNamed where read := amfDeeds "ues in the area are named"

/-- What is not done, and when. -/
def failedEventsAreNotConfirmedCases : List CommonDuty := [
  ⟨"gives this event in the AmfEventSubscription of the answer", [["the request to create the subscription has several events", "the AMF accepts the request", "the subscription to this event failed"]]⟩]
/-- When some of the events of a new subscription fail, the AMF accepts the request, and its answer has the events that succeeded and none of the others. -/
abbrev failedEventsAreNotConfirmed : Rule (AmfDeed "failed events are not confirmed") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue failedEventsAreNotConfirmedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "gives this event in the AmfEventSubscription of the answer", told := [("the request to create the subscription has several events", true), ("the AMF accepts the request", true), ("the subscription to this event failed", true)], done := false }
  broken := { nfType := "AMF", deed := "gives this event in the AmfEventSubscription of the answer", told := [("the request to create the subscription has several events", true), ("the AMF accepts the request", true), ("the subscription to this event failed", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedEventsAreNotConfirmed.watch : Watch failedEventsAreNotConfirmed where read := amfDeeds "failed events are not confirmed"

/-- The `subscriptionId` of a report is the absolute URI of one individual subscription of this AMF, not of the subscription of an AMF set. -/
abbrev reportNamesOneSubscription : Rule (CommonValue "report names one subscription") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && x.value.has "subscriptionId"
  demands x := (Http.Uri.read (x.text "subscriptionId")).any fun u => isNamfCreatedPath .subscribe u.path
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_CHANGE\",\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\",\"state\":{\"active\":true}}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_CHANGE\",\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/set-subscriptions/s7\",\"state\":{\"active\":true}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportNamesOneSubscription.watch : Watch reportNamesOneSubscription where read := exposureValues "report names one subscription"

/-- In a report of the slices of the tracking areas, a slice that the AMF restricts has `restrictionInd` true, and one that it does not restrict has not. -/
abbrev restrictedSliceIsMarked : Rule (CommonValue "restricted slice is marked") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && x.value.has "snssaiTaiList" && (!(x.knows "restricted S-NSSAI").isEmpty || !(x.knows "unrestricted S-NSSAI").isEmpty)
  demands x := (placesIn ["snssaiTaiList", "*", "supportedSnssaiList", "*"] x.value).all fun s => (s.values "sNssai").all fun n => let marked := textIn s "restrictionInd" == "true"
    (!(x.knows "restricted S-NSSAI").contains (textIn n "sst" ++ "-" ++ textIn n "sd") || marked) && (!(x.knows "unrestricted S-NSSAI").contains (textIn n "sst" ++ "-" ++ textIn n "sd") || !marked)
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"SNSSAI_TA_MAPPING_REPORT\",\"snssaiTaiList\":[{\"supportedSnssaiList\":[{\"sNssai\":{\"sst\":1,\"sd\":\"000001\"},\"restrictionInd\":true}]}]}", known := [("restricted S-NSSAI", "1-000001")] }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"SNSSAI_TA_MAPPING_REPORT\",\"snssaiTaiList\":[{\"supportedSnssaiList\":[{\"sNssai\":{\"sst\":1,\"sd\":\"000001\"}}]}]}", known := [("restricted S-NSSAI", "1-000001")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictedSliceIsMarked.watch : Watch restrictedSliceIsMarked where read := exposureValues "restricted slice is marked"

/-- What is not done, and when. -/
def trendsIgnoreOtherFiltersCases : List CommonDuty := [
  ⟨"applies this filter to the event UE_LOCATION_TRENDS", [["the filter is in locationTrendsFilterList", "the filter is none of TAI, CELL_ID, RAN_NODE and N3IWF"]]⟩]
/-- Of the filters in `locationTrendsFilterList`, the AMF applies to the trends of the location of a UE those for tracking areas, cells, NG-RAN nodes and N3IWFs, `TAI`, `CELL_ID`, `RAN_NODE` and `N3IWF`, and no other. -/
abbrev trendsIgnoreOtherFilters : Rule (AmfDeed "trends ignore other filters") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue trendsIgnoreOtherFiltersCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "applies this filter to the event UE_LOCATION_TRENDS", told := [("the filter is in locationTrendsFilterList", true), ("the filter is none of TAI, CELL_ID, RAN_NODE and N3IWF", true)], done := false }
  broken := { nfType := "AMF", deed := "applies this filter to the event UE_LOCATION_TRENDS", told := [("the filter is in locationTrendsFilterList", true), ("the filter is none of TAI, CELL_ID, RAN_NODE and N3IWF", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trendsIgnoreOtherFilters.watch : Watch trendsIgnoreOtherFilters where read := amfDeeds "trends ignore other filters"

/-- What is not done, and when. -/
def shortDeviationIsNotReportedCases : List CommonDuty := [
  ⟨"sends a TRAJECTORY_TRACKING_REPORT for this deviation", [["the UE has not been off its trajectory for longer than acceptableDeviationTime, or 0 seconds without it"]]⟩]
/-- The AMF reports that a UE left its trajectory only once the UE has been away from it for longer than `acceptableDeviationTime`, which is 0 seconds when it is absent. -/
abbrev shortDeviationIsNotReported : Rule (AmfDeed "short deviation is not reported") where
  sources := [⟨"29.518", "6.2.6.2.37"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue shortDeviationIsNotReportedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends a TRAJECTORY_TRACKING_REPORT for this deviation", told := [("the UE has not been off its trajectory for longer than acceptableDeviationTime, or 0 seconds without it", true)], done := false }
  broken := { nfType := "AMF", deed := "sends a TRAJECTORY_TRACKING_REPORT for this deviation", told := [("the UE has not been off its trajectory for longer than acceptableDeviationTime, or 0 seconds without it", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortDeviationIsNotReported.watch : Watch shortDeviationIsNotReported where read := amfDeeds "short deviation is not reported"

/-- What is not done, and when. -/
def altitudeReportWaitsForItsCriteriaCases : List CommonDuty := [
  ⟨"has an altitude reported because of the thresholds", [["the altitude is neither below rptThresholdMin nor above rptThresholdMax"], ["altReportPeriod is given", "the altitude has not been beyond a threshold for this time"]]⟩]
/-- A report of the altitude by the thresholds is made only when the UE is below the lower or above the upper one, and, when `altReportPeriod` is given, only once this has been so for that time. -/
abbrev altitudeReportWaitsForItsCriteria : Rule (AmfDeed "altitude report waits for its criteria") where
  sources := [⟨"29.518", "6.2.6.2.40"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue altitudeReportWaitsForItsCriteriaCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "has an altitude reported because of the thresholds", told := [("the altitude is neither below rptThresholdMin nor above rptThresholdMax", true)], done := false }
  broken := { nfType := "AMF", deed := "has an altitude reported because of the thresholds", told := [("the altitude is neither below rptThresholdMin nor above rptThresholdMax", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def altitudeReportWaitsForItsCriteria.watch : Watch altitudeReportWaitsForItsCriteria where read := amfDeeds "altitude report waits for its criteria"

/-- What is not done, and when. -/
def endedSubscriptionGivesNoReportsCases : List CommonDuty := [
  ⟨"sends a further report for the event", [["the trigger is CONTINUOUS or PERIODIC", "the duration of the reports is over"], ["the trigger is CONTINUOUS or PERIODIC", "the largest number of reports has been sent"], ["the trigger is CONTINUOUS or PERIODIC", "the consumer has unsubscribed"]]⟩]
/-- Continuous and periodic reports stop when the subscription to the event ends: at the end of the duration, at the largest number of reports, or when the consumer unsubscribes. -/
abbrev endedSubscriptionGivesNoReports : Rule (AmfDeed "ended subscription gives no reports") where
  sources := [⟨"29.518", "6.2.6.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue endedSubscriptionGivesNoReportsCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends a further report for the event", told := [("the trigger is CONTINUOUS or PERIODIC", true), ("the duration of the reports is over", true)], done := false }
  broken := { nfType := "AMF", deed := "sends a further report for the event", told := [("the trigger is CONTINUOUS or PERIODIC", true), ("the duration of the reports is over", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedSubscriptionGivesNoReports.watch : Watch endedSubscriptionGivesNoReports where read := amfDeeds "ended subscription gives no reports"

/-! ## Reachability and location -/

/-- What is not done, and when. -/
def reachabilityAnswerWaitsForTheUeCases : List CommonDuty := [
  ⟨"answers EnableUEReachability with 200 OK", [["the AMF pages the UE, which was in CM-IDLE", "the UE is not yet in CM-CONNECTED"], ["the AMF pages the UE, which was in CM-IDLE", "the UE rejects the page"]]⟩]
/-- For a UE in CM-IDLE that it pages, the AMF answers the request for the reachability with 200 only once the UE is connected, and not at all when the UE rejects the page. -/
abbrev reachabilityAnswerWaitsForTheUe : Rule (AmfDeed "reachability answer waits for the ue") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reachabilityAnswerWaitsForTheUeCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "answers EnableUEReachability with 200 OK", told := [("the AMF pages the UE, which was in CM-IDLE", true), ("the UE is not yet in CM-CONNECTED", true)], done := false }
  broken := { nfType := "AMF", deed := "answers EnableUEReachability with 200 OK", told := [("the AMF pages the UE, which was in CM-IDLE", true), ("the UE is not yet in CM-CONNECTED", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityAnswerWaitsForTheUe.watch : Watch reachabilityAnswerWaitsForTheUe where read := amfDeeds "reachability answer waits for the ue"

/-- What the answer does not have, and when. -/
def idleUesAreNotListedAsConnectedContents : List ProcedureContent := [
  ⟨"EnableGroupReachability", 200, [["all UEs of the request are in CM-IDLE"]], [], [], ["ueConnectedList"], []⟩]
/-- When every UE of the request is in CM-IDLE, the answer 200 to EnableGroupReachability has no list of connected UEs. -/
abbrev idleUesAreNotListedAsConnected : Rule (AmfSent "idle ues are not listed as connected") where
  sources := [⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents idleUesAreNotListedAsConnectedContents).isEmpty
  demands x := (x.contents idleUesAreNotListedAsConnectedContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "EnableGroupReachability" 200 "{}", told := [("all UEs of the request are in CM-IDLE", true)] }
  broken := { sent := procedureAnswer "EnableGroupReachability" 200 "{\"ueConnectedList\":[\"imsi-123450000000001\"]}", told := [("all UEs of the request are in CM-IDLE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleUesAreNotListedAsConnected.watch : Watch idleUesAreNotListedAsConnected where read := amfMessages "idle ues are not listed as connected"

/-- What is done and when. -/
def lmfOfTheRequestShouldBeTakenCases : List CommonDuty := [
  ⟨"selects the LMF with the LMF ID of the request", [["the request ProvidePositioningInfo has an LMF ID", "the AMF finds an LMF with this identity"]]⟩]
/-- When a request for the position of a UE names an LMF, the AMF should select this LMF, if it finds it. -/
abbrev lmfOfTheRequestShouldBeTaken : Rule (AmfDeed "lmf of the request should be taken") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue lmfOfTheRequestShouldBeTakenCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "selects the LMF with the LMF ID of the request", told := [("the request ProvidePositioningInfo has an LMF ID", true), ("the AMF finds an LMF with this identity", true)], done := true }
  broken := { nfType := "AMF", deed := "selects the LMF with the LMF ID of the request", told := [("the request ProvidePositioningInfo has an LMF ID", true), ("the AMF finds an LMF with this identity", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lmfOfTheRequestShouldBeTaken.watch : Watch lmfOfTheRequestShouldBeTaken where read := amfDeeds "lmf of the request should be taken"

/-- What is done and when. -/
def networkLocationMayBeAskedForCases : List CommonDuty := [
  ⟨"invokes ProvideLocationInfo", [["it wants the location of the UE that the network knows"]]⟩]
/-- A network function such as a UDM can ask the AMF with ProvideLocationInfo for what the network knows of the location of a UE. -/
abbrev networkLocationMayBeAskedFor : Rule (AmfDeed "network location may be asked for") where
  sources := [⟨"29.518", "5.5.1"⟩, ⟨"29.518", "5.5.2.4.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue networkLocationMayBeAskedForCases
  demands x := x.done
  respected := { nfType := "UDM", deed := "invokes ProvideLocationInfo", told := [("it wants the location of the UE that the network knows", true)], done := true }
  broken := { nfType := "UDM", deed := "invokes ProvideLocationInfo", told := [("it wants the location of the UE that the network knows", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkLocationMayBeAskedFor.watch : Watch networkLocationMayBeAskedFor where read := amfDeeds "network location may be asked for"

/-- What is not done, and when. -/
def storedLocationNeedsNoPagingCases : List CommonDuty := [
  ⟨"pages the UE for the sake of this request", [["the request ProvideLocationInfo does not have reqCurrentLoc with the value true"]]⟩,
  ⟨"has the NG-RAN report the location of the UE for the sake of this request", [["the request ProvideLocationInfo does not have reqCurrentLoc with the value true"]]⟩]
/-- Only a request whose `reqCurrentLoc` is true makes the AMF page the UE or have the NG-RAN report where it is. Without it, the answer rests on what the AMF has. -/
abbrev storedLocationNeedsNoPaging : Rule (AmfDeed "stored location needs no paging") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue storedLocationNeedsNoPagingCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "pages the UE for the sake of this request", told := [("the request ProvideLocationInfo does not have reqCurrentLoc with the value true", true)], done := false }
  broken := { nfType := "AMF", deed := "has the NG-RAN report the location of the UE for the sake of this request", told := [("the request ProvideLocationInfo does not have reqCurrentLoc with the value true", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedLocationNeedsNoPaging.watch : Watch storedLocationNeedsNoPaging where read := amfDeeds "stored location needs no paging"

/-- When a UE with periodic or triggered reports of its location moved to another serving node, `servingNode` is the new one, if the AMF has it. -/
abbrev newServingNodeIsGiven : Rule (CommonValue "new serving node is given") where
  sources := [⟨"29.518", "6.4.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "NotifiedPosInfo" && x.holds ["the UE has periodic or triggered location reports", "the UE moved to another serving node"] && !(x.knows "new serving node").isEmpty
  demands x := (x.knows "new serving node").contains (x.text "servingNode")
  respected := { type := "NotifiedPosInfo", value := readJson "{\"locationEvent\":\"DEFERRED_MT_LR_REDIRECTION\",\"servingNode\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}", told := [("the UE has periodic or triggered location reports", true), ("the UE moved to another serving node", true)], known := [("new serving node", "4947a69a-f61b-4bc1-b9da-47c9c5d14b64")] }
  broken := { type := "NotifiedPosInfo", value := readJson "{\"locationEvent\":\"DEFERRED_MT_LR_REDIRECTION\"}", told := [("the UE has periodic or triggered location reports", true), ("the UE moved to another serving node", true)], known := [("new serving node", "4947a69a-f61b-4bc1-b9da-47c9c5d14b64")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newServingNodeIsGiven.watch : Watch newServingNodeIsGiven where read := locationValues "new serving node is given"

/-! ## Subjects -/

def amfRepairSubject4 : Subject where
  title := "5G AMF: what the readings found missing in the events of the AMF (29.518)"
  members := [⟨otherUesShouldBeTakenAsOutside.watch⟩, ⟨crossingOfTheAreaIsReported.watch⟩, ⟨sliceMayFilterThePresence.watch⟩, ⟨unchangedReachabilityIsNotReported.watch⟩, ⟨uesInTheAreaAreNamed.watch⟩, ⟨failedEventsAreNotConfirmed.watch⟩, ⟨reportNamesOneSubscription.watch⟩, ⟨restrictedSliceIsMarked.watch⟩, ⟨trendsIgnoreOtherFilters.watch⟩, ⟨shortDeviationIsNotReported.watch⟩, ⟨altitudeReportWaitsForItsCriteria.watch⟩, ⟨endedSubscriptionGivesNoReports.watch⟩]
  scenario := courseOfAmfDeed 1 otherUesShouldBeTakenAsOutside.respected ++
    courseOfAmfDeed 2 crossingOfTheAreaIsReported.respected ++
    courseOfAmfDeed 3 sliceMayFilterThePresence.respected ++
    courseOfAmfDeed 4 unchangedReachabilityIsNotReported.respected ++
    courseOfAmfDeed 5 uesInTheAreaAreNamed.respected ++
    courseOfAmfDeed 6 failedEventsAreNotConfirmed.respected ++
    SmPolicy.courseOfPolicyValue 7 reportNamesOneSubscription.respected ++
    SmPolicy.courseOfPolicyValue 8 restrictedSliceIsMarked.respected ++
    courseOfAmfDeed 9 trendsIgnoreOtherFilters.respected ++
    courseOfAmfDeed 10 shortDeviationIsNotReported.respected ++
    courseOfAmfDeed 11 altitudeReportWaitsForItsCriteria.respected ++
    courseOfAmfDeed 12 endedSubscriptionGivesNoReports.respected
  together := Or.inr (by decide +kernel)

def amfRepairSubject5 : Subject where
  title := "5G AMF: what the readings found missing in its services for reachability and location (29.518)"
  members := [⟨reachabilityAnswerWaitsForTheUe.watch⟩, ⟨idleUesAreNotListedAsConnected.watch⟩, ⟨lmfOfTheRequestShouldBeTaken.watch⟩, ⟨networkLocationMayBeAskedFor.watch⟩, ⟨storedLocationNeedsNoPaging.watch⟩, ⟨newServingNodeIsGiven.watch⟩]
  scenario := courseOfAmfDeed 1 reachabilityAnswerWaitsForTheUe.respected ++
    courseOfAmfMessage 2 idleUesAreNotListedAsConnected.respected ++
    courseOfAmfDeed 3 lmfOfTheRequestShouldBeTaken.respected ++
    courseOfAmfDeed 4 networkLocationMayBeAskedFor.respected ++
    courseOfAmfDeed 5 storedLocationNeedsNoPaging.respected ++
    SmPolicy.courseOfPolicyValue 6 newServingNodeIsGiven.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
