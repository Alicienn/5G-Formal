import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.SmPolicy.Shared
import FiveG.CommonData.Readings

/-! The data of the decisions to which rules refer, beyond the tables of their attributes: alternative QoS, traffic control, steering, usage and QoS monitoring, traffic parameters (29.512 5.6.2.8, 5.6.2.10, 5.6.2.12, 5.6.2.13, 5.6.2.20, 5.6.2.39, 5.6.2.40, 5.6.2.56). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-- The attributes of a QoS decision that count in an alternative set of QoS parameters, those that need ExtQoSR19, and the ones that count in its PDU Set parameters. -/
def alternativeAttributes : List String := ["qosId", "gbrUl", "gbrDl", "packetDelayBudget", "packetErrorRate", "pduSetQosDl", "pduSetQosUl", "averWindow", "maxDataBurstVol", "extMaxDataBurstVol"]
def alternativeOfRelease19 : List String := ["averWindow", "maxDataBurstVol", "extMaxDataBurstVol"]
def alternativePduSet : List String := ["pduSetDelayBudget", "pduSetErrRate"]

/-- A QoS decision that `refAltQosParams` names has no other attribute than those of `alternativeAttributes`; in its `pduSetQosDl` and `pduSetQosUl`, only the delay budget and the error rate of the PDU Set. -/
abbrev alternativeQosKeepsToItsAttributes : Rule (CommonValue "alternative qos keeps to its attributes") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosData" && x.holds ["it is an alternative set of QoS parameters"]
  demands x := (membersOf x.value).all alternativeAttributes.contains && ["pduSetQosDl", "pduSetQosUl"].all fun n => (valuesAlong [n] x.value).all fun v => (membersOf v).all alternativePduSet.contains
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q2\",\"gbrDl\":\"1 Mbps\",\"packetDelayBudget\":50}", told := [("it is an alternative set of QoS parameters", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q2\",\"gbrDl\":\"1 Mbps\",\"qnc\":true}", told := [("it is an alternative set of QoS parameters", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosKeepsToItsAttributes.watch : Watch alternativeQosKeepsToItsAttributes where read := valuesInMessages policyBook "alternative qos keeps to its attributes"

/-- `averWindow`, `maxDataBurstVol` and `extMaxDataBurstVol` are in an alternative set of QoS parameters only when ExtQoSR19 is in use. -/
abbrev alternativeBurstNeedsRelease19 : Rule (CommonValue "alternative burst needs release 19") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosData" && x.holds ["it is an alternative set of QoS parameters"] && x.told.contains (feature "ExtQoSR19", false)
  demands x := hasOneOf x.value alternativeOfRelease19 == false
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q2\",\"gbrDl\":\"1 Mbps\"}", told := [("it is an alternative set of QoS parameters", true), (feature "ExtQoSR19", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q2\",\"averWindow\":2000}", told := [("it is an alternative set of QoS parameters", true), (feature "ExtQoSR19", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeBurstNeedsRelease19.watch : Watch alternativeBurstNeedsRelease19 where read := valuesInMessages policyBook "alternative burst needs release 19"

/-- With ExtQoSR19, an alternative set of QoS parameters may have `averWindow`, `maxDataBurstVol` or `extMaxDataBurstVol`. -/
abbrev alternativeBurstMayBeGiven : Rule (CommonValue "alternative burst may be given") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "QosData" && x.holds ["it is an alternative set of QoS parameters", feature "ExtQoSR19"]
  demands x := hasOneOf x.value alternativeOfRelease19
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q2\",\"averWindow\":2000}", told := [("it is an alternative set of QoS parameters", true), (feature "ExtQoSR19", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q2\"}", told := [("it is an alternative set of QoS parameters", true), (feature "ExtQoSR19", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeBurstMayBeGiven.watch : Watch alternativeBurstMayBeGiven where read := valuesInMessages policyBook "alternative burst may be given"

/-- `flowStatus` of a traffic control decision is ENABLED, DISABLED, ENABLED-UPLINK or ENABLED-DOWNLINK, and not another value of the common type. -/
abbrev flowStatusIsNotRemoved : Rule (CommonValue "flow status is not removed") where
  sources := [⟨"29.512", "5.6.2.10"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && x.value.has "flowStatus"
  demands x := ["ENABLED", "DISABLED", "ENABLED-UPLINK", "ENABLED-DOWNLINK"].contains (x.text "flowStatus")
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"flowStatus\":\"DISABLED\"}" }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"flowStatus\":\"REMOVED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowStatusIsNotRemoved.watch : Watch flowStatusIsNotRemoved where read := valuesInMessages policyBook "flow status is not removed"

/-- With the feature SFC, a traffic control decision may have both a traffic steering policy, for downlink or uplink, and `routeToLocs`. -/
abbrev steeringAndRoutingMayBeTogether : Rule (CommonValue "steering and routing may be together") where
  sources := [⟨"29.512", "5.6.2.10"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && x.holds [feature "SFC"]
  demands x := x.value.has "routeToLocs" && hasOneOf x.value ["trafficSteeringPolIdDl", "trafficSteeringPolIdUl"]
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"trafficSteeringPolIdDl\":\"s1\",\"routeToLocs\":[{\"dnai\":\"d1\"}]}", told := [(feature "SFC", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"trafficSteeringPolIdDl\":\"s1\"}", told := [(feature "SFC", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringAndRoutingMayBeTogether.watch : Watch steeringAndRoutingMayBeTogether where read := valuesInMessages policyBook "steering and routing may be together"

/-- What the SMF does because of a traffic control decision. -/
def trafficDuties : List CommonDuty := [
  ⟨"passes metadata unchanged to the UPF", [["the decision has metadata"]]⟩, ⟨"has the traffic routed to a location of routeToLocs", [["the decision has routeToLocs"]]⟩]

/-- The SMF passes `metadata` to the UPF as the AF gave them, and has the traffic routed to one of the locations of `routeToLocs` (`trafficDuties`). -/
abbrev smfControlsTheTraffic : Rule (PolicyDeed "smf controls the traffic") where
  sources := [⟨"29.512", "5.6.2.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue trafficDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "passes metadata unchanged to the UPF", told := [("the decision has metadata", true)], done := true }
  broken := { nfType := "SMF", deed := "has the traffic routed to a location of routeToLocs", told := [("the decision has routeToLocs", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfControlsTheTraffic.watch : Watch smfControlsTheTraffic where read := policyDeeds "smf controls the traffic"

/-- What the SMF should do because of a traffic control decision. -/
def trafficWishes : List CommonDuty := [
  ⟨"redirects the detected traffic to the controlled address", [["the decision has an enabled redirection"]]⟩, ⟨"correlates the traffic", [["traffCorreInd is true"]]⟩,
  ⟨"keeps the connectivity over both PSAs for a while", [["simConnInd is true"]]⟩]

/-- The SMF should redirect the detected traffic for an enabled redirection, correlate the traffic when `traffCorreInd` is true, and keep the connectivity over the source and the target PSA for a while when `simConnInd` is true (`trafficWishes`). -/
abbrev smfShouldFollowTheIndications : Rule (PolicyDeed "smf should follow the indications") where
  sources := [⟨"29.512", "5.6.2.10"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue trafficWishes
  demands x := x.done
  respected := { nfType := "SMF", deed := "redirects the detected traffic to the controlled address", told := [("the decision has an enabled redirection", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the connectivity over both PSAs for a while", told := [("simConnInd is true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfShouldFollowTheIndications.watch : Watch smfShouldFollowTheIndications where read := policyDeeds "smf should follow the indications"

/-- What the SMF may do with the latency target. -/
def trafficFreedoms : List CommonDuty := [
  ⟨"decides on the edge relocation with maxAllowedUpLat", [["the decision has maxAllowedUpLat"]]⟩]

/-- The SMF may use `maxAllowedUpLat` to decide whether the edge has to be relocated so that the user plane latency stays below it. -/
abbrev latencyMayDecideTheRelocation : Rule (PolicyDeed "latency may decide the relocation") where
  sources := [⟨"29.512", "5.6.2.10"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue trafficFreedoms
  demands x := x.done
  respected := { nfType := "SMF", deed := "decides on the edge relocation with maxAllowedUpLat", told := [("the decision has maxAllowedUpLat", true)], done := true }
  broken := { nfType := "SMF", deed := "decides on the edge relocation with maxAllowedUpLat", told := [("the decision has maxAllowedUpLat", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def latencyMayDecideTheRelocation.watch : Watch latencyMayDecideTheRelocation where read := policyDeeds "latency may decide the relocation"

/-- Of what the SMF sends no notification. -/
def connectivityLimits : List CommonDuty := [
  ⟨"notifies the AF about the simultaneous connectivity", [["the simultaneous connectivity succeeded"]]⟩]

/-- For a subscription to failures of simultaneous connectivity (`simConnFailEvent`), the SMF sends no notification when the connectivity succeeds. -/
abbrev successfulConnectivityIsNotNotified : Rule (PolicyDeed "successful connectivity is not notified") where
  sources := [⟨"29.512", "5.6.2.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue connectivityLimits
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "notifies the AF about the simultaneous connectivity", told := [("the simultaneous connectivity succeeded", true)], done := false }
  broken := { nfType := "SMF", deed := "notifies the AF about the simultaneous connectivity", told := [("the simultaneous connectivity succeeded", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successfulConnectivityIsNotNotified.watch : Watch successfulConnectivityIsNotNotified where read := policyDeeds "successful connectivity is not notified"

/-- How usage monitoring data are used. -/
def usageDuties : List CommonDuty := [
  ⟨"stops the measurement of time", [["no packet was received during inactivityTime"]]⟩, ⟨"leaves the flow out of the usage of the PDU session", [["exUsagePccRuleIds has the PCC rule of the flow"]]⟩]

/-- The SMF stops the measurement of time when no packet was received for `inactivityTime`, and leaves the flows of the PCC rules in `exUsagePccRuleIds` out of the usage of the PDU session (`usageDuties`). -/
abbrev usageIsMeasuredAsDecided : Rule (PolicyDeed "usage is measured as decided") where
  sources := [⟨"29.512", "5.6.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue usageDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "stops the measurement of time", told := [("no packet was received during inactivityTime", true)], done := true }
  broken := { nfType := "SMF", deed := "leaves the flow out of the usage of the PDU session", told := [("exUsagePccRuleIds has the PCC rule of the flow", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsMeasuredAsDecided.watch : Watch usageIsMeasuredAsDecided where read := policyDeeds "usage is measured as decided"

/-- When a redirection is provisioned for the first time, `redirectEnabled` is true. -/
abbrev firstRedirectionIsEnabled : Rule (CommonValue "first redirection is enabled") where
  sources := [⟨"29.512", "5.6.2.13"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "RedirectInformation" && x.holds [firstTime]
  demands x := x.text "redirectEnabled" == "true"
  respected := { type := "RedirectInformation", value := readJson "{\"redirectEnabled\":true,\"redirectAddressType\":\"URL\",\"redirectServerAddress\":\"https://pay.example.com\"}", told := [(firstTime, true)] }
  broken := { type := "RedirectInformation", value := readJson "{\"redirectEnabled\":false}", told := [(firstTime, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstRedirectionIsEnabled.watch : Watch firstRedirectionIsEnabled where read := valuesInMessages policyBook "first redirection is enabled"

/-- What an absent flag means. -/
def redirectionDuties : List CommonDuty := [
  ⟨"keeps the former value of redirectEnabled", [["redirectEnabled is absent from a later redirection"]]⟩]

/-- When a later message leaves `redirectEnabled` out, the SMF keeps the value that it had. -/
abbrev absentRedirectionFlagKeepsItsValue : Rule (PolicyDeed "absent redirection flag keeps its value") where
  sources := [⟨"29.512", "5.6.2.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue redirectionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the former value of redirectEnabled", told := [("redirectEnabled is absent from a later redirection", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the former value of redirectEnabled", told := [("redirectEnabled is absent from a later redirection", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentRedirectionFlagKeepsItsValue.watch : Watch absentRedirectionFlagKeepsItsValue where read := policyDeeds "absent redirection flag keeps its value"

/-- The data type of 29.571 whose form the address of the redirect server has, by the kind of address. -/
def redirectForms : List (String × String) := [("IPV4_ADDR", "Ipv4Addr"), ("IPV6_ADDR", "Ipv6Addr"), ("URL", "Uri"), ("SIP_URI", "Uri")]

/-- The address of the redirect server has the form of the type that belongs to `redirectAddressType`: Ipv4Addr, Ipv6Addr, or Uri for a URL and a SIP URI (`redirectForms`). -/
abbrev redirectAddressFitsItsKind : Rule (CommonValue "redirect address fits its kind") where
  sources := [⟨"29.512", "5.6.2.13"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "RedirectInformation" && x.value.has "redirectServerAddress" && redirectForms.any (·.1 == x.text "redirectAddressType")
  demands x := redirectForms.all fun (k, t) => k != x.text "redirectAddressType" || (x.value.values "redirectServerAddress").all (policyBook.fitsType t)
  respected := { type := "RedirectInformation", value := readJson "{\"redirectAddressType\":\"IPV4_ADDR\",\"redirectServerAddress\":\"198.51.100.1\"}" }
  broken := { type := "RedirectInformation", value := readJson "{\"redirectAddressType\":\"IPV4_ADDR\",\"redirectServerAddress\":\"pay.example.com\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectAddressFitsItsKind.watch : Watch redirectAddressFitsItsKind where read := valuesInMessages policyBook "redirect address fits its kind"

/-- With UeSatUeComm, `notificationUri` of the subscription to user plane path changes may be the address of the PCF, which then receives the event itself. -/
abbrev pathChangesMayGoToThePcf : Rule (CommonValue "path changes may go to the pcf") where
  sources := [⟨"29.512", "5.6.2.20"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "UpPathChgEvent" && x.holds [feature "UeSatUeComm", "the PCF itself receives the event"]
  demands x := !(x.knows "the notification address of the PCF").isEmpty && x.knows "the notification address of the PCF" == [x.text "notificationUri"]
  respected := { type := "UpPathChgEvent", value := readJson "{\"notificationUri\":\"https://pcf1.example.com/n\",\"notifCorreId\":\"c1\",\"dnaiChgType\":\"EARLY\"}", told := [(feature "UeSatUeComm", true), ("the PCF itself receives the event", true)], known := [("the notification address of the PCF", "https://pcf1.example.com/n")] }
  broken := { type := "UpPathChgEvent", value := readJson "{\"notificationUri\":\"https://af.example.com/n\",\"notifCorreId\":\"c1\",\"dnaiChgType\":\"EARLY\"}", told := [(feature "UeSatUeComm", true), ("the PCF itself receives the event", true)], known := [("the notification address of the PCF", "https://pcf1.example.com/n")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathChangesMayGoToThePcf.watch : Watch pathChangesMayGoToThePcf where read := valuesInMessages policyBook "path changes may go to the pcf"

/-! ## Steering -/

/-- `3gLoad` is 0, 10, 20 and so on up to 100. -/
abbrev loadIsInTens : Rule (CommonValue "load is in tens") where
  sources := [⟨"29.512", "5.6.2.39"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SteeringMode" && x.value.has "3gLoad"
  demands x := (decimalNumber (x.text "3gLoad").toList).any fun n => n ≤ 100 && n % 10 == 0
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":50}" }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":55}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadIsInTens.watch : Watch loadIsInTens where read := valuesInMessages policyBook "load is in tens"

/-- With the steering mode REDUNDANT, `thresValue` has the largest round trip time or the largest packet loss rate, not both. -/
abbrev redundancyHasOneThreshold : Rule (CommonValue "redundancy has one threshold") where
  sources := [⟨"29.512", "5.6.2.39"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SteeringMode" && x.text "steerModeValue" == "REDUNDANT" && x.value.has "thresValue"
  demands x := !(hasAlong ["thresValue", "rttThres"] x.value && hasAlong ["thresValue", "plrThres"] x.value)
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"REDUNDANT\",\"thresValue\":{\"rttThres\":20}}" }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"REDUNDANT\",\"thresValue\":{\"rttThres\":20,\"plrThres\":10}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyHasOneThreshold.watch : Watch redundancyHasOneThreshold where read := valuesInMessages policyBook "redundancy has one threshold"

/-- The decision has the steering mode REDUNDANT for one direction. -/
def steersTwice (j : Json) : Bool := ["steerModeDl", "steerModeUl"].any fun n => (valuesAlong [n, "steerModeValue"] j).any (plainText · == "REDUNDANT")

/-- A traffic control decision with the steering mode REDUNDANT does not have the steering functionality ATSSS_LL. -/
abbrev redundancyShutsOutLowLayer : Rule (CommonValue "redundancy shuts out low layer") where
  sources := [⟨"29.512", "5.6.3.19"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && steersTwice x.value
  demands x := x.text "steerFun" != "ATSSS_LL"
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPTCP\",\"steerModeDl\":{\"steerModeValue\":\"REDUNDANT\"}}" }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"ATSSS_LL\",\"steerModeDl\":{\"steerModeValue\":\"REDUNDANT\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyShutsOutLowLayer.watch : Watch redundancyShutsOutLowLayer where read := valuesInMessages policyBook "redundancy shuts out low layer"

/-! ## Monitoring -/

/-- When ExposureToEAS is not in use, `notifyUri` and `notifyCorreId` are never null. -/
abbrev notificationTargetIsNotTakenAway : Rule (CommonValue "notification target is not taken away") where
  sources := [⟨"29.512", "5.6.2.40"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosMonitoringData" && hasOneOf x.value ["notifyUri", "notifyCorreId"] && x.told.contains (feature "ExposureToEAS", false)
  demands x := ["notifyUri", "notifyCorreId"].all fun n => x.text n != "null"
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"UPLINK\"],\"repFreqs\":[\"PERIODIC\"],\"repPeriod\":10,\"notifyUri\":\"https://af.example.com/n\"}", told := [(feature "ExposureToEAS", false), ("the PCF decides that the SMF notifies the AF directly", true)] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"UPLINK\"],\"repFreqs\":[\"PERIODIC\"],\"notifyUri\":null}", told := [(feature "ExposureToEAS", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationTargetIsNotTakenAway.watch : Watch notificationTargetIsNotTakenAway where read := valuesInMessages policyBook "notification target is not taken away"

/-- The parameters to measure, by the kind of parameter. -/
def monitoringParameters : List (String × List String) := [("PACKET_DELAY", ["DOWNLINK", "UPLINK", "ROUND_TRIP"]), ("CONGESTION", ["DOWNLINK_CONGESTION", "UPLINK_CONGESTION"]), ("DATA_RATE", ["DOWNLINK_DATA_RATE", "UPLINK_DATA_RATE"]), ("AVAILABLE_BITRATE", ["DOWNLINK_AVAILABLE_BITRATE", "UPLINK_AVAILABLE_BITRATE"])]
/-- The ones that are only reported on an event. -/
def eventParameters : List String := ["DOWNLINK_CONGESTION", "UPLINK_CONGESTION", "DOWNLINK_AVAILABLE_BITRATE", "UPLINK_AVAILABLE_BITRATE"]
def listed {a : String} (x : CommonValue a) (field : String) : List String := (valuesAlong [field] x.value).map plainText

/-- With EnQoSMon, `reqQosMonParams` has parameters of the kind that `qosMonParamType` gives (`monitoringParameters`). -/
abbrev measuredParametersAreOfTheirKind : Rule (CommonValue "measured parameters are of their kind") where
  sources := [⟨"29.512", "5.6.2.40"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosMonitoringData" && x.holds [feature "EnQoSMon"] && monitoringParameters.any (·.1 == x.text "qosMonParamType")
  demands x := monitoringParameters.all fun (k, l) => k != x.text "qosMonParamType" || (listed x "reqQosMonParams").all l.contains
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"qosMonParamType\":\"CONGESTION\",\"reqQosMonParams\":[\"UPLINK_CONGESTION\"],\"repFreqs\":[\"EVENT_TRIGGERED\"]}", told := [(feature "EnQoSMon", true)] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"qosMonParamType\":\"CONGESTION\",\"reqQosMonParams\":[\"UPLINK\"],\"repFreqs\":[\"EVENT_TRIGGERED\"]}", told := [(feature "EnQoSMon", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measuredParametersAreOfTheirKind.watch : Watch measuredParametersAreOfTheirKind where read := valuesInMessages policyBook "measured parameters are of their kind"

/-- When `reqQosMonParams` asks for congestion or for an available bit rate (`eventParameters`), `repFreqs` has EVENT_TRIGGERED and no other value. -/
abbrev congestionIsReportedOnEvents : Rule (CommonValue "congestion is reported on events") where
  sources := [⟨"29.512", "5.6.2.40"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosMonitoringData" && (listed x "reqQosMonParams").any eventParameters.contains
  demands x := (listed x "repFreqs").all (· == "EVENT_TRIGGERED")
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"qosMonParamType\":\"CONGESTION\",\"reqQosMonParams\":[\"UPLINK_CONGESTION\"],\"repFreqs\":[\"EVENT_TRIGGERED\"]}" }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"UPLINK_CONGESTION\"],\"repFreqs\":[\"EVENT_TRIGGERED\",\"PERIODIC\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionIsReportedOnEvents.watch : Watch congestionIsReportedOnEvents where read := valuesInMessages policyBook "congestion is reported on events"

/-- The thresholds of the available bit rate, each with what the PCF knows of the bit rates that were asked for. -/
def bitrateThresholds : List (String × List String) := [("avlBitrateUlThrs", ["the uplink guaranteed bit rate asked for", "the uplink maximum bit rate asked for"]), ("avlBitrateDlThrs", ["the downlink guaranteed bit rate asked for", "the downlink maximum bit rate asked for"])]

/-- `avlBitrateUlThrs` and `avlBitrateDlThrs` may contain the guaranteed bit rate asked for in their direction, and the maximum one when it is different (`bitrateThresholds`). -/
abbrev thresholdsMayBeTheBitRatesAskedFor : Rule (CommonValue "thresholds may be the bit rates asked for") where
  sources := [⟨"29.512", "5.6.2.40"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "QosMonitoringData" && bitrateThresholds.any fun (n, l) => x.value.has n && l.any fun k => !(x.knows k).isEmpty
  demands x := bitrateThresholds.any fun (n, l) => l.any fun k => (x.knows k).any (listed x n).contains
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"qosMonParamType\":\"AVAILABLE_BITRATE\",\"reqQosMonParams\":[\"UPLINK_AVAILABLE_BITRATE\"],\"repFreqs\":[\"EVENT_TRIGGERED\"],\"avlBitrateUlThrs\":[\"5 Mbps\"]}", known := [("the uplink guaranteed bit rate asked for", "5 Mbps")] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"qosMonParamType\":\"AVAILABLE_BITRATE\",\"reqQosMonParams\":[\"UPLINK_AVAILABLE_BITRATE\"],\"repFreqs\":[\"EVENT_TRIGGERED\"],\"avlBitrateUlThrs\":[\"7 Mbps\"]}", known := [("the uplink guaranteed bit rate asked for", "5 Mbps")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdsMayBeTheBitRatesAskedFor.watch : Watch thresholdsMayBeTheBitRatesAskedFor where read := valuesInMessages policyBook "thresholds may be the bit rates asked for"

/-- The periods that can be measured. -/
def measuredPeriods : List String := ["DL_PERIOD", "UL_PERIOD"]

/-- `reqTrafficParas` asks to measure a period, with DL_PERIOD or UL_PERIOD, only when `periodUl` and `periodDl` are both absent. -/
abbrev givenPeriodsAreNotMeasured : Rule (CommonValue "given periods are not measured") where
  sources := [⟨"29.512", "5.6.2.56"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficParaData" && hasOneOf x.value ["periodUl", "periodDl"]
  demands x := (listed x "reqTrafficParas").any measuredPeriods.contains == false
  respected := { type := "TrafficParaData", value := readJson "{\"periodDl\":20,\"reqTrafficParas\":[\"DL_N6_JITTER\"],\"repFreqs\":[\"PERIODIC\"]}" }
  broken := { type := "TrafficParaData", value := readJson "{\"periodDl\":20,\"reqTrafficParas\":[\"DL_PERIOD\"],\"repFreqs\":[\"PERIODIC\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givenPeriodsAreNotMeasured.watch : Watch givenPeriodsAreNotMeasured where read := valuesInMessages policyBook "given periods are not measured"

/-- When neither `periodUl` nor `periodDl` is given, the PCF may ask to measure the periods with DL_PERIOD and UL_PERIOD. -/
abbrev periodsMayBeMeasured : Rule (CommonValue "periods may be measured") where
  sources := [⟨"29.512", "5.6.2.56"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "TrafficParaData" && !hasOneOf x.value ["periodUl", "periodDl"]
  demands x := (listed x "reqTrafficParas").any measuredPeriods.contains
  respected := { type := "TrafficParaData", value := readJson "{\"reqTrafficParas\":[\"DL_PERIOD\"],\"repFreqs\":[\"PERIODIC\"]}" }
  broken := { type := "TrafficParaData", value := readJson "{\"reqTrafficParas\":[\"DL_N6_JITTER\"],\"repFreqs\":[\"PERIODIC\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodsMayBeMeasured.watch : Watch periodsMayBeMeasured where read := valuesInMessages policyBook "periods may be measured"

end FiveG.SmPolicy
