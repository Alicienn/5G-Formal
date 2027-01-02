import FiveG.Amf.ExposureServices

/-! What the AMF and the consumer do because of the values of a subscription to events: when an event is reported, for which UEs and how often, when it is not, and what becomes of a subscription in a mobility (29.518 6.2.6.2, 6.2.6.3). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)

/-- When an AMF reports an event, and what it reports.
From: 29.518 6.2.6.2.3, 29.518 6.2.6.2.27, 29.518 6.2.6.2.37, 29.518 6.2.6.2.39, 29.518 6.2.6.3.3, 29.518 6.2.6.3.5 -/
def reportsDue : List CommonDuty := [
  ⟨"reports the current value of the event at once", [["immediateFlag of the event is true", "the AMF has a current value of the event"]]⟩,
  ⟨"reports the current state of reachability at once", [["the changes of the reachability state of the UE are subscribed to"]]⟩,
  ⟨"reports the new state of reachability", [["the changes of the reachability state of the UE are subscribed to", "the AMF learns that the state of reachability changed"]]⟩,
  ⟨"reports that the UE is reachable", [["the reachability of the UE for downlink traffic is subscribed to", "the UE is reachable at the time of the subscription"], ["the reachability of the UE for downlink traffic is subscribed to", "the UE was not reachable at the time of the subscription", "the UE becomes connected"], ["the reachability of the UE for downlink traffic is subscribed to", "the UE was not reachable at the time of the subscription", "the UE becomes reachable for paging"], ["the source AMF gave reportUeReachable true to this AMF", "the UE becomes reachable"]]⟩,
  ⟨"reports the loss of connectivity", [["the event LOSS_OF_CONNECTIVITY is subscribed to", "at the time of the subscription, the UE is reachable neither for signalling nor for user data"]]⟩,
  ⟨"reports the number of UEs", [["the event has a reportingThreshold", "the number of UEs rises to the threshold or above it"], ["the event has a reportingThreshold", "the number of UEs falls below the threshold"]]⟩,
  ⟨"reports the transactions by slice", [["the event UE_MM_TRANSACTION_REPORT is subscribed to", "the event has snssaiFilter"]]⟩,
  ⟨"reports the transactions by location", [["the event UE_MM_TRANSACTION_REPORT is subscribed to", "the event has dispersionArea"]]⟩,
  ⟨"counts the UEs of this type in the area", [["the filter of the UEs in the area has ueType"]]⟩,
  ⟨"counts only the UEs that are of this type and have a PDU session for aerial service", [["the filter of the UEs in the area has ueType AERIAL_UE and aerialSrvDnnInd true"]]⟩,
  ⟨"reports the change of the RAN node", [["locationFilterList of the event has RAN_NODE", "the RAN node that serves the UE changed"]]⟩,
  ⟨"reports the deviation from the trajectory", [["the UE is off its trajectory for longer than acceptableDeviationTime"]]⟩,
  ⟨"reports the altitude", [["the altitude of the UE is below rptThresholdMin"], ["the altitude of the UE is above rptThresholdMax"]]⟩,
  ⟨"reports the events of the area for the UE", [["the event PRESENCE_IN_AOI_REPORT is subscribed to", "the event has neither notifyForSupiList nor notifyForGroupList nor notifyForSnssaiDnnList", "an event of the area concerns the UE"], ["the event PRESENCE_IN_AOI_REPORT is subscribed to", "the UE is in a list of the event, or the event has no list of UEs or groups", "the UE has a PDU session of notifyForSnssaiDnnList, or the event has no such list", "an event of the area concerns the UE"]]⟩]

/-- An AMF reports an event in each case of `reportsDue`: the current value at once when `immediateFlag` is true; the state of reachability at once, and at each change, for a subscription to the state; `REACHABLE` at once for a UE that is reachable, and otherwise once it is, for a subscription on downlink traffic; a UE that is reachable again when the source AMF asked for it; the loss of connectivity at once for a UE that is unreachable already; the number of UEs when it crosses the threshold; the transactions by slice or by location as the subscription filters them; the UEs of the type of the filter; each change of the RAN node for the filter `RAN_NODE`; a UE that is off its trajectory for too long; an altitude outside the two thresholds; and the events of an area for any UE when no list limits them. -/
abbrev eventsAreReportedAsAsked : Rule (AmfDeed "events are reported as asked") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.27"⟩, ⟨"29.518", "6.2.6.2.37"⟩, ⟨"29.518", "6.2.6.2.39"⟩, ⟨"29.518", "6.2.6.3.3"⟩, ⟨"29.518", "6.2.6.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reportsDue
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the current value of the event at once", told := [("immediateFlag of the event is true", true), ("the AMF has a current value of the event", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the current value of the event at once", told := [("immediateFlag of the event is true", true), ("the AMF has a current value of the event", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsAreReportedAsAsked.watch : Watch eventsAreReportedAsAsked where read := amfDeeds "events are reported as asked"

/-- The changes of the location that a filter recommends to report. For RAN_NODE the table demands it.
From: 29.518 6.2.6.3.5 -/
def changesToReport : List CommonDuty := [
  ⟨"reports the change of the tracking area", [["locationFilterList of the event has TAI", "the tracking area changed"]]⟩,
  ⟨"reports the change of the cell", [["locationFilterList of the event has CELL_ID", "the cell changed"]]⟩,
  ⟨"reports the change of the N3IWF", [["locationFilterList of the event has N3IWF", "the N3IWF changed"]]⟩,
  ⟨"reports the change of the local IP address of the UE", [["locationFilterList of the event has UE_IP", "the local IP address of the UE changed"]]⟩,
  ⟨"reports the change of the local UDP port of the UE", [["locationFilterList of the event has UDP_PORT", "the local UDP port of the UE changed"]]⟩,
  ⟨"reports the change of the TNAP", [["locationFilterList of the event has TNAP_ID", "the TNAP changed"]]⟩,
  ⟨"reports the change of the global line identity", [["locationFilterList of the event has GLI", "the global line identity changed"]]⟩,
  ⟨"reports the change of the TWAP", [["locationFilterList of the event has TWAP_ID", "the TWAP changed"]]⟩]

/-- An AMF should report each change of what a filter of the subscription names (`changesToReport`): the tracking area, the cell, the N3IWF, the local address and the UDP port of the UE, the TNAP, the global line identity, and the TWAP. -/
abbrev otherChangesOfLocationShouldBeReported : Rule (AmfDeed "other changes of location should be reported") where
  sources := [⟨"29.518", "6.2.6.3.5"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue changesToReport
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the change of the tracking area", told := [("locationFilterList of the event has TAI", true), ("the tracking area changed", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the change of the tracking area", told := [("locationFilterList of the event has TAI", true), ("the tracking area changed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherChangesOfLocationShouldBeReported.watch : Watch otherChangesOfLocationShouldBeReported where read := amfDeeds "other changes of location should be reported"

/-- How the trigger of a subscription governs its reports.
From: 29.518 6.2.6.3.4 -/
def reportsOfTriggers : List CommonDuty := [
  ⟨"reports the event", [["the trigger is CONTINUOUS", "the event happens", "the subscription to the event has not ended"], ["the trigger is PERIODIC", "a period is over", "the subscription to the event has not ended"]]⟩]

/-- An AMF should report an event as the trigger of the subscription says (`reportsOfTriggers`): with `CONTINUOUS`, each time that it happens until the subscription ends; with `PERIODIC`, at each period until then. -/
abbrev triggerSaysHowLongToReport : Rule (AmfDeed "trigger says how long to report") where
  sources := [⟨"29.518", "6.2.6.3.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reportsOfTriggers
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the event", told := [("the trigger is CONTINUOUS", true), ("the event happens", true), ("the subscription to the event has not ended", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the event", told := [("the trigger is CONTINUOUS", true), ("the event happens", true), ("the subscription to the event has not ended", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggerSaysHowLongToReport.watch : Watch triggerSaysHowLongToReport where read := amfDeeds "trigger says how long to report"

/-- The reports that go beyond a single one.
From: 29.518 6.2.6.3.4 -/
def reportsBeyondTheTrigger : List CommonDuty := [
  ⟨"reports the event again", [["the trigger is ONE_TIME", "the AMF reported the event"]]⟩]

/-- With the trigger `ONE_TIME`, an AMF should not report the event again once it reported it. -/
abbrev oneTimeEventIsNotReportedAgain : Rule (AmfDeed "one time event is not reported again") where
  sources := [⟨"29.518", "6.2.6.3.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reportsBeyondTheTrigger
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "reports the event again", told := [("the trigger is ONE_TIME", true), ("the AMF reported the event", true)], done := false }
  broken := { nfType := "AMF", deed := "reports the event again", told := [("the trigger is ONE_TIME", true), ("the AMF reported the event", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTimeEventIsNotReportedAgain.watch : Watch oneTimeEventIsNotReportedAgain where read := amfDeeds "one time event is not reported again"

/-- The reports that a subscription rules out.
From: 29.518 6.2.6.2.3, 29.518 6.2.6.2.6 -/
def reportsForbidden : List CommonDuty := [
  ⟨"sends an immediate report of the event", [["immediateFlag of the event is false or absent", "the event is neither REACHABILITY_REPORT nor LOSS_OF_CONNECTIVITY"]]⟩,
  ⟨"reports that the UE is reachable", [["the source AMF gave reportUeReachable false or absent to this AMF", "the AMF has not detected the next trigger of a report"]]⟩,
  ⟨"sends a further report of the event", [["less time than minInterval has passed since the last report of the event"], ["the time nextReport of the event is still to come"], ["the time expiry of the subscription is past"], ["the number of reports maxReports is reached"]]⟩,
  ⟨"reports the events of the area for the UE", [["the event PRESENCE_IN_AOI_REPORT is subscribed to", "the event has notifyForSupiList or notifyForGroupList", "the UE is in no list of the event"], ["the event PRESENCE_IN_AOI_REPORT is subscribed to", "the event has notifyForSnssaiDnnList", "the UE has no PDU session of this list"]]⟩,
  ⟨"reports on a UE outside the sample of sampRatio", [["the subscription has sampRatio"]]⟩]

/-- An AMF does not report an event in a case of `reportsForbidden`: at once when `immediateFlag` is false or absent, but for events that are always reported at once; that the UE is reachable, before the next trigger, when `reportUeReachable` is false or absent; during `minInterval` after a report, or before `nextReport`; after `expiry`, or beyond `maxReports`; for a UE that no list of the event has, or without a PDU session of its list; and on a UE outside the sample. -/
abbrev eventsAreNotReportedOutOfPlace : Rule (AmfDeed "events are not reported out of place") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reportsForbidden
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends an immediate report of the event", told := [("immediateFlag of the event is false or absent", true), ("the event is neither REACHABILITY_REPORT nor LOSS_OF_CONNECTIVITY", true)], done := false }
  broken := { nfType := "AMF", deed := "sends an immediate report of the event", told := [("immediateFlag of the event is false or absent", true), ("the event is neither REACHABILITY_REPORT nor LOSS_OF_CONNECTIVITY", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsAreNotReportedOutOfPlace.watch : Watch eventsAreNotReportedOutOfPlace where read := amfDeeds "events are not reported out of place"

/-- When the identities of the UEs are left out.
From: 29.518 6.2.6.2.27 -/
def identitiesToOmit : List CommonDuty := [
  ⟨"leaves the identities of the UEs out of the reports", [["ueIdOmitInd of the filter is true"]]⟩]

/-- An AMF should leave the identities of the UEs out of the reports when `ueIdOmitInd` of the filter is true. -/
abbrev identitiesMayBeKeptOutOfReports : Rule (AmfDeed "identities may be kept out of reports") where
  sources := [⟨"29.518", "6.2.6.2.27"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue identitiesToOmit
  demands x := x.done
  respected := { nfType := "AMF", deed := "leaves the identities of the UEs out of the reports", told := [("ueIdOmitInd of the filter is true", true)], done := true }
  broken := { nfType := "AMF", deed := "leaves the identities of the UEs out of the reports", told := [("ueIdOmitInd of the filter is true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitiesMayBeKeptOutOfReports.watch : Watch identitiesMayBeKeptOutOfReports where read := amfDeeds "identities may be kept out of reports"

/-- When the AMF may change an area of interest.
From: 29.518 6.2.6.2.3 -/
def areaAdjustments : List CommonDuty := [
  ⟨"adjusts the area of interest to the registration area of the UE", [["adjustAoIOnRa of the event is true"]]⟩]

/-- An AMF may adjust the area of interest to the registration area of the UE when `adjustAoIOnRa` is true. -/
abbrev areaMayBeAdjusted : Rule (AmfDeed "area may be adjusted") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue areaAdjustments
  demands x := x.done
  respected := { nfType := "AMF", deed := "adjusts the area of interest to the registration area of the UE", told := [("adjustAoIOnRa of the event is true", true)], done := true }
  broken := { nfType := "AMF", deed := "adjusts the area of interest to the registration area of the UE", told := [("adjustAoIOnRa of the event is true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaMayBeAdjusted.watch : Watch areaMayBeAdjusted where read := amfDeeds "area may be adjusted"

/-- When the AMF leaves an area of interest alone.
From: 29.518 6.2.6.2.3 -/
def adjustmentsForbidden : List CommonDuty := [
  ⟨"adjusts the area of interest to the registration area of the UE", [["adjustAoIOnRa of the event is false or absent"]]⟩]

/-- An AMF does not adjust the area of interest to the registration area of the UE when `adjustAoIOnRa` is false or absent. -/
abbrev areaStaysAsItIs : Rule (AmfDeed "area stays as it is") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue adjustmentsForbidden
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "adjusts the area of interest to the registration area of the UE", told := [("adjustAoIOnRa of the event is false or absent", true)], done := false }
  broken := { nfType := "AMF", deed := "adjusts the area of interest to the registration area of the UE", told := [("adjustAoIOnRa of the event is false or absent", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaStaysAsItIs.watch : Watch areaStaysAsItIs where read := amfDeeds "area stays as it is"

/-- To what the AMF applies the options of a subscription, and when it uses them.
From: 29.518 6.2.6.2.3, 29.518 6.2.6.2.6 -/
def optionsApplied : List CommonDuty := [
  ⟨"applies the greatest number of reports to each event", [["the subscription has maxReports", "the subscription has several events"]]⟩,
  ⟨"applies the greatest number of reports to each UE of the group", [["the subscription has maxReports", "the subscription is for a group of UEs"], ["the event has maxReports", "the subscription is for a group of UEs"]]⟩,
  ⟨"applies the period to each UE of the group", [["the subscription has repPeriod", "the subscription is for a group of UEs"]]⟩,
  ⟨"applies the sampling ratio to each event", [["the subscription has sampRatio", "the subscription has several events"]]⟩,
  ⟨"uses repPeriod as the period of the reports", [["the subscription has repPeriod and varRepPeriodInfo", "no condition of varRepPeriodInfo is met"]]⟩]

/-- An AMF applies the options of a subscription to each event and to each UE of the group (`optionsApplied`): the number of reports to both, the period to each UE, the sampling ratio to each event. It uses `repPeriod` when `varRepPeriodInfo` is there too and none of its conditions is met. It reports on the UEs of the sample. -/
abbrev optionsApplyToEachEventAndMember : Rule (AmfDeed "options apply to each event and member") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue optionsApplied
  demands x := x.done
  respected := { nfType := "AMF", deed := "applies the greatest number of reports to each event", told := [("the subscription has maxReports", true), ("the subscription has several events", true)], done := true }
  broken := { nfType := "AMF", deed := "applies the greatest number of reports to each event", told := [("the subscription has maxReports", true), ("the subscription has several events", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsApplyToEachEventAndMember.watch : Watch optionsApplyToEachEventAndMember where read := amfDeeds "options apply to each event and member"

/-- What the AMF does with a subscription, its notifications and its changes.
From: 29.518 6.2.6.2.2, 29.518 6.2.6.2.3, 29.518 6.2.6.2.6, 29.518 6.2.6.2.14, 29.518 6.2.6.2.15, 29.518 6.2.6.2.17, 29.518 6.2.6.2.22, 29.518 6.2.6.2.33, 29.518 6.2.6.3.4 -/
def subscriptionsHandled : List CommonDuty := [
  ⟨"gives notifyCorrelationId of the subscription in the notification", [["the notification is not about a new subscription"]]⟩,
  ⟨"gives subsChangeNotifyCorrelationId of the subscription in the notification", [["the notification tells the identity of a new subscription", "the subscription has subsChangeNotifyCorrelationId"]]⟩,
  ⟨"sends the immediate report in the answer to the subscription", [["the AMF has an immediate report", "the consumer subscribed for itself"]]⟩,
  ⟨"sends the immediate report in a notification to the other network function", [["the AMF has an immediate report", "the event was added by a change of the subscription", "the consumer subscribed for another network function"]]⟩,
  ⟨"ends the subscription to the event", [["the trigger is ONE_TIME", "the AMF reported the event"], ["the time expiry of the subscription is reached"]]⟩,
  ⟨"replaces the earlier list by the new one", [["a change gives a new notifyForSupiList, notifyForGroupList or notifyForSnssaiDnnList"]]⟩,
  ⟨"takes the tracking areas of the LADN from its configuration", [["the area of the event is that of a LADN"]]⟩,
  ⟨"tells all its active subscriptions on the UE", [["the AMF synchronises the event subscriptions of the UE with the UDM"]]⟩,
  ⟨"takes the time of the mobility as the time when the slices were assigned", [["the UE moved to this AMF", "the transactions of the UE are counted by slice"]]⟩]

/-- An AMF handles a subscription as its attributes say (`subscriptionsHandled`): it gives the correlation identities of the subscription back in the notifications; it sends immediate reports in the answer to a consumer that subscribed for itself, and after a change for another function, to this function; it ends the subscription to an event with the trigger `ONE_TIME` once it is reported, and every subscription at its expiry; it takes a new list of UEs, groups or PDU sessions in place of the earlier one; it finds the tracking areas of a LADN in its configuration; it tells all its active subscriptions on the UE in a synchronisation; and after a mobility it takes the time of the mobility as that at which the slices were assigned. -/
abbrev subscriptionIsHandledAsItSays : Rule (AmfDeed "subscription is handled as it says") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.14"⟩, ⟨"29.518", "6.2.6.2.15"⟩, ⟨"29.518", "6.2.6.2.17"⟩, ⟨"29.518", "6.2.6.2.22"⟩,
    ⟨"29.518", "6.2.6.2.33"⟩, ⟨"29.518", "6.2.6.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue subscriptionsHandled
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives notifyCorrelationId of the subscription in the notification", told := [("the notification is not about a new subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "gives notifyCorrelationId of the subscription in the notification", told := [("the notification is not about a new subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsHandledAsItSays.watch : Watch subscriptionIsHandledAsItSays where read := amfDeeds "subscription is handled as it says"

/-- What the AMF does not do with a subscription and its counts.
From: 29.518 6.2.6.2.5, 29.518 6.2.6.2.22, 29.518 6.2.6.2.33, 29.518 6.2.6.2.43 -/
def subscriptionsMishandled : List CommonDuty := [
  ⟨"ends the subscription to ALTITUDE_REPORT", [["the AMF reports a failure of the reports of the altitude", "nothing else ends the subscription"]]⟩,
  ⟨"takes a transferred subscription as active", [["the AMF does not authorize the transferred subscription"]]⟩,
  ⟨"passes the times when the slices were assigned to the new AMF", [["the UE moves to another AMF"]]⟩,
  ⟨"counts a request in numOfReqUnresp", [["the AMF started this signalling"]]⟩]

/-- An AMF does not do what `subscriptionsMishandled` lists: end a subscription to `ALTITUDE_REPORT` because it reported a failure of the reports of altitude; take as active a transferred subscription that it does not authorize; pass to another AMF the times at which slices were assigned; or count its own requests to a UE among those without a response. -/
abbrev subscriptionIsNotMishandled : Rule (AmfDeed "subscription is not mishandled") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.22"⟩, ⟨"29.518", "6.2.6.2.33"⟩, ⟨"29.518", "6.2.6.2.43"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue subscriptionsMishandled
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "ends the subscription to ALTITUDE_REPORT", told := [("the AMF reports a failure of the reports of the altitude", true), ("nothing else ends the subscription", true)], done := false }
  broken := { nfType := "AMF", deed := "ends the subscription to ALTITUDE_REPORT", told := [("the AMF reports a failure of the reports of the altitude", true), ("nothing else ends the subscription", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsNotMishandled.watch : Watch subscriptionIsNotMishandled where read := amfDeeds "subscription is not mishandled"

/-- What the policy of the AMF and of a consumer settles.
From: 29.518 6.2.6.2.22, 29.518 6.2.6.3.3, 29.518 6.2.6.3.16 -/
def subscriptionsLeftToPolicy : List CommonDuty := [
  ⟨"takes the transferred subscription as not authorized", [["the transferred subscription has no access token"], ["the transferred subscription has an invalid access token"]]⟩,
  ⟨"tells a change of the identity of the subscription", [["the consumer did not subscribe to SUBSCRIPTION_ID_CHANGE", "the identity of the subscription changed"]]⟩,
  ⟨"tells a new identity of the subscription", [["the consumer did not subscribe to SUBSCRIPTION_ID_ADDITION", "a new identity of the subscription was made"]]⟩]

/-- By its local policy, a target AMF may take a transferred subscription without a valid access token as not authorized. An AMF may tell a changed or a new identity of a subscription to a consumer that did not subscribe to this event. -/
abbrev transferredSubscriptionMayBeRefused : Rule (AmfDeed "transferred subscription may be refused") where
  sources := [⟨"29.518", "6.2.6.2.22"⟩, ⟨"29.518", "6.2.6.3.3"⟩, ⟨"29.518", "6.2.6.3.16"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue subscriptionsLeftToPolicy
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the transferred subscription as not authorized", told := [("the transferred subscription has no access token", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the transferred subscription as not authorized", told := [("the transferred subscription has no access token", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferredSubscriptionMayBeRefused.watch : Watch transferredSubscriptionMayBeRefused where read := amfDeeds "transferred subscription may be refused"

/-- What a consumer gives to several AMFs.
From: 29.518 6.2.6.2.2 -/
def correlationsKept : List CommonDuty := [
  ⟨"gives this serving AMF the same subsChangeNotifyUri as the others", [["the subscription is for a group of UEs", "one subscription of another network function caused it"]]⟩,
  ⟨"gives this serving AMF the same subsChangeNotifyCorrelationId as the others", [["the subscription is for a group of UEs", "one subscription of another network function caused it"]]⟩]

/-- A consumer that subscribes to a group because of one subscription of another function gives every serving AMF the same `subsChangeNotifyUri` and the same `subsChangeNotifyCorrelationId`. -/
abbrev consumerKeepsItsCorrelationIdentities : Rule (AmfDeed "consumer keeps its correlation identities") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.nfType != "AMF" && x.isDue correlationsKept
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives this serving AMF the same subsChangeNotifyUri as the others", told := [("the subscription is for a group of UEs", true), ("one subscription of another network function caused it", true)], done := true }
  broken := { nfType := "SMF", deed := "gives this serving AMF the same subsChangeNotifyUri as the others", told := [("the subscription is for a group of UEs", true), ("one subscription of another network function caused it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerKeepsItsCorrelationIdentities.watch : Watch consumerKeepsItsCorrelationIdentities where read := amfDeeds "consumer keeps its correlation identities"

/-- What a consumer does not do with its correlation identities. The same value for the serving AMFs of one group is no second use.
From: 29.518 6.2.6.2.2 -/
def correlationsReused : List CommonDuty := [
  ⟨"gives a notifyCorrelationId that another of its subscriptions has", [["the consumer makes a subscription"]]⟩,
  ⟨"gives a subsChangeNotifyCorrelationId that another of its subscriptions has", [["the consumer makes a subscription", "the two subscriptions are not those of one group for one subscription of another network function"]]⟩]

/-- A consumer does not give the `notifyCorrelationId`, nor the `subsChangeNotifyCorrelationId`, of one of its subscriptions to another one. The subscriptions of a group at several AMFs for one subscription of another function share the second value. -/
abbrev correlationIdentityIsNotReused : Rule (AmfDeed "correlation identity is not reused") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.nfType != "AMF" && x.isDue correlationsReused
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "gives a notifyCorrelationId that another of its subscriptions has", told := [("the consumer makes a subscription", true)], done := false }
  broken := { nfType := "SMF", deed := "gives a notifyCorrelationId that another of its subscriptions has", told := [("the consumer makes a subscription", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationIdentityIsNotReused.watch : Watch correlationIdentityIsNotReused where read := amfDeeds "correlation identity is not reused"

/-- What a function may do with the time until which a UE is expected to be reachable.
From: 29.518 6.2.6.2.5 -/
def availabilityUses : List CommonDuty := [
  ⟨"orders the short messages that wait by maxAvailabilityTime", [["the function is the SMS service centre", "the report has maxAvailabilityTime"]]⟩]

/-- The SMS service centre may use `maxAvailabilityTime` to send the short messages that wait for UEs with power saving in a better order. -/
abbrev expectedAvailabilityMayOrderMessages : Rule (AmfDeed "expected availability may order messages") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.nfType != "AMF" && x.isDue availabilityUses
  demands x := x.done
  respected := { nfType := "SMF", deed := "orders the short messages that wait by maxAvailabilityTime", told := [("the function is the SMS service centre", true), ("the report has maxAvailabilityTime", true)], done := true }
  broken := { nfType := "SMF", deed := "orders the short messages that wait by maxAvailabilityTime", told := [("the function is the SMS service centre", true), ("the report has maxAvailabilityTime", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expectedAvailabilityMayOrderMessages.watch : Watch expectedAvailabilityMayOrderMessages where read := amfDeeds "expected availability may order messages"

end FiveG.Amf
