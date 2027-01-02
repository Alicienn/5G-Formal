import FiveG.SmPolicy.Procedures

/-! How the PCF has the QoS of service data flows monitored, and what it notifies for power saving, slices, offloading, devices behind the UE and the health of the core (29.512 4.2.3.25, 4.2.3.27, 4.2.3.29 to 4.2.3.34). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## Whether and how QoS is monitored -/

/-- What the PCF may do, and when. -/
def pcfMayHaveQosMonitoredTable : List CommonDuty := [
  ⟨"authorizes the monitoring of the packet delay of a service data flow", [[(feature "QosMonitoring"), "the AF asked for QoS monitoring"], [(feature "QosMonitoring"), "the local configuration calls for QoS monitoring"], [(feature "QosMonitoring"), (feature "EnSatBackhaulCatChg"), "dynamic satellite backhaul serves the PDU session", "the local policy or configuration calls for QoS monitoring"]]⟩,
  ⟨"determines whether the SMF or the PCF sends the QoS monitoring reports to the AF or the NEF", [["the AF asked for QoS monitoring"]]⟩,
  ⟨"determines whether the UPF has to duplicate the notification", [[(feature "ExposureToEAS"), "the AF asked for direct notification"]]⟩,
  ⟨"generates a Data Collection Application Identifier", [[(feature "UPEAS")]]⟩,
  ⟨"asks for reports on the packet delay between the UE and the PSA UPF", [[(feature "QosMonitoring"), (feature "EnSatBackhaulCatChg"), "dynamic satellite backhaul serves the PDU session", (provisioned "SAT_CATEGORY_CHG"), "the local policy or configuration calls for QoS monitoring"]]⟩,
  ⟨"takes the reported packet delay into account for the policy decision", [[(feature "QosMonitoring"), (feature "EnSatBackhaulCatChg"), "dynamic satellite backhaul serves the PDU session", "the SMF reported the packet delay"]]⟩]
/-- What the PCF may do for QoS monitoring. With QosMonitoring, it may authorize the monitoring of the packet delay, on the request of an AF, from its configuration, or with EnSatBackhaulCatChg for a dynamic satellite backhaul. On the request of an AF, it may choose whether the SMF reports to the AF or NEF directly or the PCF does and, with ExposureToEAS and a request for direct notification, whether the UPF notifies twice. With UPEAS, it may give an identity of the application whose data are collected. It may use the packet delay reported for its decisions. (`pcfMayHaveQosMonitoredTable`) -/
abbrev pcfMayHaveQosMonitored : Rule (PolicyDeed "pcf may have qos monitored") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩, ⟨"29.512", "4.2.3.25.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayHaveQosMonitoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes the monitoring of the packet delay of a service data flow", told := [(feature "QosMonitoring", true), ("the AF asked for QoS monitoring", true)], done := true }
  broken := { nfType := "PCF", deed := "takes the reported packet delay into account for the policy decision", told := [(feature "QosMonitoring", true), (feature "EnSatBackhaulCatChg", true), ("dynamic satellite backhaul serves the PDU session", true), ("the SMF reported the packet delay", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayHaveQosMonitored.watch : Watch pcfMayHaveQosMonitored where read := policyDeeds "pcf may have qos monitored"

/-- What a value has, and when. -/
def monitoringHasItsDecisionTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF has the QoS of a service data flow monitored", (notSo "the SMF has the QoS monitoring data")], [(["qosMonDecs"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF has the QoS of a service data flow monitored", "the PCF determined that the PCF receives the QoS monitoring reports from the SMF", (notSo (provisioned "QOS_MONITORING"))], [(["policyCtrlReqTriggers"], "QOS_MONITORING")]⟩,
  ⟨"PccRule", ["the PCF has the QoS of this PCC rule monitored", (notSo "refQosMon of the PCC rule names the QoS monitoring data already")], [(["refQosMon"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "QosMonitoring"), (feature "EnSatBackhaulCatChg"), "dynamic satellite backhaul serves the PDU session", "the PCF has the QoS of a service data flow monitored", (provisioned "SAT_CATEGORY_CHG"), (notSo (provisioned "QOS_MONITORING"))], [(["policyCtrlReqTriggers"], "QOS_MONITORING")]⟩]
example : contentsExist monitoringHasItsDecisionTable = true := by decide +kernel

/-- To have QoS monitored, the decision of the PCF has the QoS monitoring data in `qosMonDecs`, if the SMF does not have them yet, and the PCC rule refers to them in `refQosMon`. When the PCF is to receive the reports, or has the packet delay monitored for a dynamic satellite backhaul whose changes it follows, the decision has the trigger QOS_MONITORING, if it is not provisioned yet. (`monitoringHasItsDecisionTable`) -/
abbrev monitoringHasItsDecision : Rule (CommonValue "monitoring has its decision") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩, ⟨"29.512", "4.2.3.25.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn monitoringHasItsDecisionTable x).isEmpty
  demands x := hasContents monitoringHasItsDecisionTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"QOS_MONITORING\"],\"qosMonDecs\":{\"m1\":{\"qmId\":\"m1\",\"reqQosMonParams\":[\"DOWNLINK\"],\"repFreqs\":[\"PERIODIC\"]}}}", told := [("the PCF has the QoS of a service data flow monitored", true), ("the PCF determined that the PCF receives the QoS monitoring reports from the SMF", true), (provisioned "QOS_MONITORING", false)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("the PCF has the QoS of this PCC rule monitored", true), ("refQosMon of the PCC rule names the QoS monitoring data already", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringHasItsDecision.watch : Watch monitoringHasItsDecision where read := valuesInMessages policyBook "monitoring has its decision"

/-- What a value has, and when. -/
def monitoringContents : List PolicyContent := [
  ⟨"QosMonitoringData", [firstTime, (feature "EnQoSMon")], [(["qosMonParamType"], "")]⟩, ⟨"QosMonitoringData", [firstTime], [(["reqQosMonParams"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime], [(["repFreqs"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (notSo (has "qosMonParamType")), (lists "DOWNLINK" "reqQosMonParams")], [(["repThreshDl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "PACKET_DELAY" "qosMonParamType"), (lists "DOWNLINK" "reqQosMonParams")], [(["repThreshDl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (notSo (has "qosMonParamType")), (lists "UPLINK" "reqQosMonParams")], [(["repThreshUl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "PACKET_DELAY" "qosMonParamType"), (lists "UPLINK" "reqQosMonParams")], [(["repThreshUl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (notSo (has "qosMonParamType")), (lists "ROUND_TRIP" "reqQosMonParams")], [(["repThreshRp"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "PACKET_DELAY" "qosMonParamType"), (lists "ROUND_TRIP" "reqQosMonParams")], [(["repThreshRp"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "DATA_RATE" "qosMonParamType"), (lists "DOWNLINK_DATA_RATE" "reqQosMonParams")], [(["repThreshDatRateDl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "DATA_RATE" "qosMonParamType"), (lists "UPLINK_DATA_RATE" "reqQosMonParams")], [(["repThreshDatRateUl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "CONGESTION" "qosMonParamType"), (lists "DOWNLINK_CONGESTION" "reqQosMonParams")], [(["conThreshDl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "CONGESTION" "qosMonParamType"), (lists "UPLINK_CONGESTION" "reqQosMonParams")], [(["conThreshUl"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "AVAILABLE_BITRATE" "qosMonParamType"), (lists "UPLINK_AVAILABLE_BITRATE" "reqQosMonParams")], [(["avlBitrateUlThrs"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (gives "AVAILABLE_BITRATE" "qosMonParamType"), (lists "DOWNLINK_AVAILABLE_BITRATE" "reqQosMonParams")], [(["avlBitrateDlThrs"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs")], [(["waitTime"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "EVENT_TRIGGERED" "repFreqs"), (feature "PacketDelayFailureReport")], [(["repPeriod"], "")]⟩,
  ⟨"QosMonitoringData", [firstTime, (lists "PERIODIC" "repFreqs")], [(["repPeriod"], "")]⟩]
example : contentsExist monitoringContents = true := by decide +kernel

/-- What new QoS monitoring data have: with EnQoSMon the kind of parameter in `qosMonParamType`; what is measured in `reqQosMonParams`; when it is reported in `repFreqs`. For reports on events: for each parameter measured, its threshold, of the packet delay, the data rate, the congestion or the available bit rate; the least time between two reports in `waitTime`; and with PacketDelayFailureReport the longest time without results in `repPeriod`. For periodic reports, the period in `repPeriod`. (`monitoringContents`) -/
abbrev monitoringDataSayWhatToMeasure : Rule (CommonValue "monitoring data say what to measure") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn monitoringContents x).isEmpty
  demands x := hasContents monitoringContents x
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"DOWNLINK\"],\"repFreqs\":[\"EVENT_TRIGGERED\"],\"repThreshDl\":100,\"waitTime\":10}", told := [(firstTime, true)] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"DOWNLINK\"],\"repFreqs\":[\"PERIODIC\"]}", told := [(firstTime, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringDataSayWhatToMeasure.watch : Watch monitoringDataSayWhatToMeasure where read := valuesInMessages policyBook "monitoring data say what to measure"

/-- What is not in a value, and when. -/
def monitoringParametersNeedTheirFeatureTable : List PolicyContent := [
  ⟨"QosMonitoringData", [(notSo (feature "EnQoSMon"))], [(["reqQosMonParams"], "UPLINK_CONGESTION"), (["reqQosMonParams"], "DOWNLINK_CONGESTION"), (["reqQosMonParams"], "UPLINK_DATA_RATE"), (["reqQosMonParams"], "DOWNLINK_DATA_RATE")]⟩,
  ⟨"QosMonitoringData", [(notSo (feature "EnQoSMon_v2"))], [(["reqQosMonParams"], "UPLINK_AVAILABLE_BITRATE"), (["reqQosMonParams"], "DOWNLINK_AVAILABLE_BITRATE"), (["qosMonParamType"], "AVAILABLE_BITRATE")]⟩]
example : contentsExist monitoringParametersNeedTheirFeatureTable = true := by decide +kernel

/-- Without EnQoSMon, the QoS monitoring data ask for no congestion, data rate or available bit rate; without EnQoSMon_v2, for no available bit rate. (`monitoringParametersNeedTheirFeatureTable`) -/
abbrev monitoringParametersNeedTheirFeature : Rule (CommonValue "monitoring parameters need their feature") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn monitoringParametersNeedTheirFeatureTable x).isEmpty
  demands x := lacksContents monitoringParametersNeedTheirFeatureTable x
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"DOWNLINK\"],\"repFreqs\":[\"PERIODIC\"]}", told := [(feature "EnQoSMon", false)] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"qosMonParamType\":\"AVAILABLE_BITRATE\",\"reqQosMonParams\":[\"UPLINK_AVAILABLE_BITRATE\"],\"repFreqs\":[\"EVENT_TRIGGERED\"]}", told := [(feature "EnQoSMon_v2", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringParametersNeedTheirFeature.watch : Watch monitoringParametersNeedTheirFeature where read := valuesInMessages policyBook "monitoring parameters need their feature"

/-- What a value has, and when. -/
def directReportsHaveTheirTargetTable : List PolicyContent := [
  ⟨"QosMonitoringData", ["the PCF determined that the SMF notifies the AF directly"], [(["notifyUri"], "")]⟩,
  ⟨"QosMonitoringData", ["the PCF determined that the SMF notifies the AF directly"], [(["notifyCorreId"], "")]⟩,
  ⟨"QosMonitoringData", [(feature "ExposureToEAS"), "the PCF determined that the UPF notifies the local NEF or the AF directly"], [(["notifyUri"], "")]⟩,
  ⟨"QosMonitoringData", [(feature "ExposureToEAS"), "the PCF determined that the UPF notifies the local NEF or the AF directly"], [(["notifyCorreId"], "")]⟩,
  ⟨"QosMonitoringData", [(feature "ExposureToEAS"), "the PCF determined that the UPF notifies the local NEF or the AF directly"], [(["directNotifInd"], "true")]⟩,
  ⟨"QosMonitoringData", [(feature "EnQoSMon"), "the PCF determined that the UPF notifies the local NEF or the AF directly"], [(["notifyUri"], "")]⟩,
  ⟨"QosMonitoringData", [(feature "EnQoSMon"), "the PCF determined that the UPF notifies the local NEF or the AF directly"], [(["notifyCorreId"], "")]⟩,
  ⟨"QosMonitoringData", [(feature "EnQoSMon"), "the PCF determined that the UPF notifies the local NEF or the AF directly"], [(["directNotifInd"], "true")]⟩,
  ⟨"QosMonitoringData", [(feature "UPEAS"), "the PCF determined that the SMF has to associate the PCC rule with an event exposure subscription for an application"], [(["dataCollAppId"], "")]⟩]
example : contentsExist directReportsHaveTheirTargetTable = true := by decide +kernel

/-- When the PCF determined that the SMF notifies the AF without the PCF, the QoS monitoring data have the URI and the correlation identity of the notification in `notifyUri` and `notifyCorreId`. When, with ExposureToEAS or EnQoSMon, it determined that the UPF does, they have those of the local NEF or AF, and `directNotifInd` with true. With UPEAS, they have the application whose data are collected in `dataCollAppId` when the SMF has to tie the PCC rule to a subscription for it. (`directReportsHaveTheirTargetTable`) -/
abbrev directReportsHaveTheirTarget : Rule (CommonValue "direct reports have their target") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn directReportsHaveTheirTargetTable x).isEmpty
  demands x := hasContents directReportsHaveTheirTargetTable x
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"notifyUri\":\"https://nef.example.com/n/1\",\"notifyCorreId\":\"c1\",\"directNotifInd\":true}", told := [(feature "ExposureToEAS", true), ("the PCF determined that the UPF notifies the local NEF or the AF directly", true)] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"notifyUri\":\"https://nef.example.com/n/1\",\"notifyCorreId\":\"c1\"}", told := [(feature "ExposureToEAS", true), ("the PCF determined that the UPF notifies the local NEF or the AF directly", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReportsHaveTheirTarget.watch : Watch directReportsHaveTheirTarget where read := valuesInMessages policyBook "direct reports have their target"

/-- What a value may have, and when. -/
def monitoringMayHaveMoreTable : List PolicyContent := [
  ⟨"QosMonitoringData", [(feature "EnQoSMon"), (gives "DATA_RATE" "qosMonParamType")], [(["avrgWndw"], "")]⟩,
  ⟨"PccRule", [(feature "NscSupportedFeatures"), "the NEF or the AF gave its features of Nsmf_EventExposure for QoS monitoring"], [(["nscSuppFeats"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "QoSMonCapRepo"), "PCC rules contain a QoS monitoring policy"], [(["policyCtrlReqTriggers"], "QOS_MON_CAP_REPO")]⟩]
example : contentsExist monitoringMayHaveMoreTable = true := by decide +kernel

/-- What the PCF may add: with EnQoSMon, for the data rate, the averaging window in `avrgWndw`; with NscSupportedFeatures, the features of the event exposure service for QoS monitoring that the NEF or the AF supports, in `nscSuppFeats` of the PCC rule; with QoSMonCapRepo, the trigger QOS_MON_CAP_REPO, to hear whether QoS can be monitored or not any more. (`monitoringMayHaveMoreTable`) -/
abbrev monitoringMayHaveMore : Rule (CommonValue "monitoring may have more") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn monitoringMayHaveMoreTable x).isEmpty
  demands x := hasContents monitoringMayHaveMoreTable x
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"qosMonParamType\":\"DATA_RATE\",\"reqQosMonParams\":[\"DOWNLINK_DATA_RATE\"],\"repFreqs\":[\"PERIODIC\"],\"avrgWndw\":2000}", told := [(feature "EnQoSMon", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "QoSMonCapRepo", true), ("PCC rules contain a QoS monitoring policy", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringMayHaveMore.watch : Watch monitoringMayHaveMore where read := valuesInMessages policyBook "monitoring may have more"

/-! ## What the SMF monitors and what ends it -/

/-- What the SMF does, and when. -/
def smfHasQosMonitoredTable : List CommonDuty := [
  ⟨"sends a QoS monitoring request to the PSA UPF as 29.244 says", [["the SMF received a PCC rule with QoS monitoring"]]⟩,
  ⟨"sends a QoS monitoring request to the NG-RAN as 29.502 says", [["the SMF received a PCC rule with QoS monitoring"]]⟩,
  ⟨"asks the UPF as 29.244 says for duplicated notification", [[(feature "ExposureToEAS"), (provisioned "QOS_MONITORING"), "the QoS monitoring data of the PCC rule have directNotifInd with the value true"], [(feature "EnQoSMon"), (provisioned "QOS_MONITORING"), "the QoS monitoring data of the PCC rule have directNotifInd with the value true"]]⟩,
  ⟨"associates the PCC rule as 29.508 says with the event exposure subscription for the application in dataCollAppId", [[(feature "UPEAS"), "the QoS monitoring data of the PCC rule have dataCollAppId"]]⟩]
/-- When the SMF receives a PCC rule with QoS monitoring, it asks the PSA UPF over N4 (29.244) and the NG-RAN over N2 (29.502) to monitor. With ExposureToEAS or EnQoSMon, when it received both the trigger QOS_MONITORING and the indication of direct notification, it has the UPF notify twice. With UPEAS, it ties the PCC rule to the event exposure subscription for the application in `dataCollAppId`, as 29.508 says. (`smfHasQosMonitoredTable`) -/
abbrev smfHasQosMonitored : Rule (PolicyDeed "smf has qos monitored") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfHasQosMonitoredTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends a QoS monitoring request to the PSA UPF as 29.244 says", told := [("the SMF received a PCC rule with QoS monitoring", true)], done := true }
  broken := { nfType := "SMF", deed := "associates the PCC rule as 29.508 says with the event exposure subscription for the application in dataCollAppId", told := [(feature "UPEAS", true), ("the QoS monitoring data of the PCC rule have dataCollAppId", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfHasQosMonitored.watch : Watch smfHasQosMonitored where read := policyDeeds "smf has qos monitored"

/-- What a value has, and when. -/
def monitoringIsTakenBackTable : List PolicyContent := [
  ⟨"PccRule", ["the PCF received the request to end the QoS monitoring for all its parameters", "the QoS monitoring of this PCC rule has to end"], [(["refQosMon"], "null")]⟩]
example : contentsExist monitoringIsTakenBackTable = true := by decide +kernel

/-- When the AF or the local NEF asks to end the monitoring of all its parameters, the PCC rule gets `refQosMon` with null. (`monitoringIsTakenBackTable`) -/
abbrev monitoringIsTakenBack : Rule (CommonValue "monitoring is taken back") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn monitoringIsTakenBackTable x).isEmpty
  demands x := hasContents monitoringIsTakenBackTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosMon\":null}", told := [("the PCF received the request to end the QoS monitoring for all its parameters", true), ("the QoS monitoring of this PCC rule has to end", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("the PCF received the request to end the QoS monitoring for all its parameters", true), ("the QoS monitoring of this PCC rule has to end", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringIsTakenBack.watch : Watch monitoringIsTakenBack where read := valuesInMessages policyBook "monitoring is taken back"

/-- What the PCF may do, and when. -/
def unusedMonitoringDataMayGoTable : List CommonDuty := [
  ⟨"removes the QoS monitoring data", [["the PCF received the request to end the QoS monitoring for all its parameters", "no PCC rule refers to the QoS monitoring data"]]⟩]
/-- After that, the PCF may remove QoS monitoring data to which no PCC rule refers. (`unusedMonitoringDataMayGoTable`) -/
abbrev unusedMonitoringDataMayGo : Rule (PolicyDeed "unused monitoring data may go") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled unusedMonitoringDataMayGoTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the QoS monitoring data", told := [("the PCF received the request to end the QoS monitoring for all its parameters", true), ("no PCC rule refers to the QoS monitoring data", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the QoS monitoring data", told := [("the PCF received the request to end the QoS monitoring for all its parameters", true), ("no PCC rule refers to the QoS monitoring data", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedMonitoringDataMayGo.watch : Watch unusedMonitoringDataMayGo where read := policyDeeds "unused monitoring data may go"

/-- What the PCF does, and when. -/
def senderOfReportsIsChosenAnewTable : List CommonDuty := [
  ⟨"determines whether the PCF or the SMF sends the QoS monitoring reports to the AF or the local NEF", [["the PCF received the request to end the direct notification of the UPF for the QoS monitoring parameter"]]⟩]
/-- When the local NEF or the AF asks to end the direct notification of the UPF, the PCF determines whether it or the SMF sends the reports instead. (`senderOfReportsIsChosenAnewTable`) -/
abbrev senderOfReportsIsChosenAnew : Rule (PolicyDeed "sender of reports is chosen anew") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled senderOfReportsIsChosenAnewTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines whether the PCF or the SMF sends the QoS monitoring reports to the AF or the local NEF", told := [("the PCF received the request to end the direct notification of the UPF for the QoS monitoring parameter", true)], done := true }
  broken := { nfType := "PCF", deed := "determines whether the PCF or the SMF sends the QoS monitoring reports to the AF or the local NEF", told := [("the PCF received the request to end the direct notification of the UPF for the QoS monitoring parameter", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def senderOfReportsIsChosenAnew.watch : Watch senderOfReportsIsChosenAnew where read := policyDeeds "sender of reports is chosen anew"

/-- What a value has, and when. -/
def reportsKeepATargetTable : List PolicyContent := [
  ⟨"QosMonitoringData", ["the direct notification of the UPF has to end for these QoS monitoring data", "the QoS monitoring data have no other parameter", "the SMF sends the reports to the AF without the PCF"], [(["notifyUri"], "")]⟩,
  ⟨"QosMonitoringData", ["the direct notification of the UPF has to end for these QoS monitoring data", "the QoS monitoring data have no other parameter", "the SMF sends the reports to the AF without the PCF"], [(["notifyCorreId"], "")]⟩,
  ⟨"QosMonitoringData", ["the reports that the SMF sent to the PCF have to go to the AF directly"], [(["notifyUri"], "")]⟩,
  ⟨"QosMonitoringData", ["the reports that the SMF sent to the PCF have to go to the AF directly"], [(["notifyCorreId"], "")]⟩]
example : contentsExist reportsKeepATargetTable = true := by decide +kernel

/-- When the direct notification of the UPF ends, and the SMF sends the reports to the AF, the QoS monitoring data to which the PCC rule then refers still have `notifyUri` and `notifyCorreId`. They are given, too, when reports that went to the PCF have to go to the AF directly. (`reportsKeepATargetTable`) -/
abbrev reportsKeepATarget : Rule (CommonValue "reports keep a target") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn reportsKeepATargetTable x).isEmpty
  demands x := hasContents reportsKeepATargetTable x
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"notifyUri\":\"https://nef.example.com/n/1\",\"notifyCorreId\":\"c1\",\"directNotifInd\":false}", told := [("the direct notification of the UPF has to end for these QoS monitoring data", true), ("the QoS monitoring data have no other parameter", true), ("the SMF sends the reports to the AF without the PCF", true)] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"notifyUri\":\"https://nef.example.com/n/1\"}", told := [("the reports that the SMF sent to the PCF have to go to the AF directly", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsKeepATarget.watch : Watch reportsKeepATarget where read := valuesInMessages policyBook "reports keep a target"

/-- What is not in a value, and when. -/
def endedDirectReportsLeaveNoTargetTable : List PolicyContent := [
  ⟨"QosMonitoringData", ["the direct notification of the UPF has to end for these QoS monitoring data", "the QoS monitoring data have no other parameter"], [(["directNotifInd"], "true")]⟩,
  ⟨"QosMonitoringData", ["the direct notification of the UPF has to end for these QoS monitoring data", "the QoS monitoring data have no other parameter", "the PCF sends the reports to the AF"], [(["directNotifInd"], ""), (["notifyUri"], ""), (["notifyCorreId"], "")]⟩,
  ⟨"QosMonitoringData", ["the reports that the SMF sent to the AF directly have to go to the PCF"], [(["notifyUri"], ""), (["notifyCorreId"], "")]⟩]
example : contentsExist endedDirectReportsLeaveNoTargetTable = true := by decide +kernel

/-- When the direct notification of the UPF ends, the QoS monitoring data to which the PCC rule then refers do not have `directNotifInd` with true. When the PCF then sends the reports, or when reports that the SMF sent to the AF directly have to go to the PCF, they have neither `notifyUri` nor `notifyCorreId`, and in the first case no `directNotifInd` either. (`endedDirectReportsLeaveNoTargetTable`) -/
abbrev endedDirectReportsLeaveNoTarget : Rule (CommonValue "ended direct reports leave no target") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn endedDirectReportsLeaveNoTargetTable x).isEmpty
  demands x := lacksContents endedDirectReportsLeaveNoTargetTable x
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\"}", told := [("the direct notification of the UPF has to end for these QoS monitoring data", true), ("the QoS monitoring data have no other parameter", true), ("the PCF sends the reports to the AF", true)] }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"notifyUri\":\"https://nef.example.com/n/1\"}", told := [("the reports that the SMF sent to the AF directly have to go to the PCF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedDirectReportsLeaveNoTarget.watch : Watch endedDirectReportsLeaveNoTarget where read := valuesInMessages policyBook "ended direct reports leave no target"

/-- What a value has, and when. -/
def reportsToThePcfHaveTheirTriggerTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the direct notification of the UPF has to end for these QoS monitoring data", "no other QoS monitoring parameter is in the QosMonitoringData", "the PCF sends the reports to the AF", (notSo (provisioned "QOS_MONITORING"))], [(["policyCtrlReqTriggers"], "QOS_MONITORING")]⟩,
  ⟨"SmPolicyDecision", ["the reports that the SMF sent to the AF directly have to go to the PCF", (notSo (provisioned "QOS_MONITORING"))], [(["policyCtrlReqTriggers"], "QOS_MONITORING")]⟩]
example : contentsExist reportsToThePcfHaveTheirTriggerTable = true := by decide +kernel

/-- When the reports of QoS monitoring now go to the PCF, because the direct notification of the UPF ended for data that have no other parameter to monitor, or because the SMF no longer sends them to the AF itself, the decision has the trigger QOS_MONITORING, if it is not provisioned yet. (`reportsToThePcfHaveTheirTriggerTable`) -/
abbrev reportsToThePcfHaveTheirTrigger : Rule (CommonValue "reports to the pcf have their trigger") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn reportsToThePcfHaveTheirTriggerTable x).isEmpty
  demands x := hasContents reportsToThePcfHaveTheirTriggerTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"QOS_MONITORING\"]}", told := [("the direct notification of the UPF has to end for these QoS monitoring data", true), ("no other QoS monitoring parameter is in the QosMonitoringData", true), ("the PCF sends the reports to the AF", true), (provisioned "QOS_MONITORING", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [("the reports that the SMF sent to the AF directly have to go to the PCF", true), (provisioned "QOS_MONITORING", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsToThePcfHaveTheirTrigger.watch : Watch reportsToThePcfHaveTheirTrigger where read := valuesInMessages policyBook "reports to the pcf have their trigger"

/-- What the PCF does, and when. -/
def triggerGoesWithTheReportsTable : List CommonDuty := [
  ⟨"removes the trigger QOS_MONITORING", [["the reports that the SMF sent to the PCF have to go to the AF directly"]]⟩]
/-- When reports that the SMF sent to the PCF have to go to the AF directly, the PCF removes the trigger QOS_MONITORING. (`triggerGoesWithTheReportsTable`) -/
abbrev triggerGoesWithTheReports : Rule (PolicyDeed "trigger goes with the reports") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled triggerGoesWithTheReportsTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the trigger QOS_MONITORING", told := [("the reports that the SMF sent to the PCF have to go to the AF directly", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the trigger QOS_MONITORING", told := [("the reports that the SMF sent to the PCF have to go to the AF directly", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggerGoesWithTheReports.watch : Watch triggerGoesWithTheReports where read := policyDeeds "trigger goes with the reports"

/-- What the SMF does, and when. -/
def smfEndsTheDirectNotificationTable : List CommonDuty := [
  ⟨"asks the UPF as 29.244 says to disable the notification to the AF or the local NEF", [["the PCF ended the direct notification of the UPF"]]⟩,
  ⟨"sends the QoS monitoring notifications to the PCF", [["the PCF ended the direct notification of the UPF", (provisioned "QOS_MONITORING"), (notSo "the QoS monitoring data have notifyUri")]]⟩,
  ⟨"sends the QoS monitoring notifications to notifyUri with notifyCorreId", [["the PCF ended the direct notification of the UPF", "the QoS monitoring data have notifyUri"]]⟩]
/-- When the direct notification of the UPF ends, the SMF asks the UPF over N4, as 29.244 says, to stop it for the parameters concerned, and starts to send the notifications itself, to the PCF or to the notification URI with its correlation identity. (`smfEndsTheDirectNotificationTable`) -/
abbrev smfEndsTheDirectNotification : Rule (PolicyDeed "smf ends the direct notification") where
  sources := [⟨"29.512", "4.2.3.25.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfEndsTheDirectNotificationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks the UPF as 29.244 says to disable the notification to the AF or the local NEF", told := [("the PCF ended the direct notification of the UPF", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the QoS monitoring notifications to notifyUri with notifyCorreId", told := [("the PCF ended the direct notification of the UPF", true), ("the QoS monitoring data have notifyUri", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfEndsTheDirectNotification.watch : Watch smfEndsTheDirectNotification where read := policyDeeds "smf ends the direct notification"

/-! ## Slices, power saving and offloading -/

/-- What the PCF may do, and when. -/
def sliceControlMayBeCheckedLaterTable : List CommonDuty := [
  ⟨"checks whether the S-NSSAI is subject to data rate control of the slice", [["the authorized session AMBR changes, or PCC rules for GBR service data flows have to be provisioned"], ["the update of the SMF requires another authorized session AMBR, or another MBR of PCC rules for GBR flows"], ["the PCF received the request to delete the policy association"]]⟩,
  ⟨"checks whether the S-NSSAI is subject to usage control of the slice", [[(feature "NetSliceUsageCtrl"), "the PCF initiates a change of the policies"], [(feature "NetSliceUsageCtrl"), "the PCF received an update of the SMF"]]⟩]
/-- When the PCF changes the authorized session AMBR or provisions PCC rules for GBR flows, when an update of the SMF requires this, or when it receives the request to delete the policy association, it may check whether data rate control of the slice applies. With NetSliceUsageCtrl, when it changes policies or receives an update, it may check whether usage control of the slice applies. (`sliceControlMayBeCheckedLaterTable`) -/
abbrev sliceControlMayBeCheckedLater : Rule (PolicyDeed "slice control may be checked later") where
  sources := [⟨"29.512", "4.2.3.27"⟩, ⟨"29.512", "4.2.3.30"⟩, ⟨"29.512", "4.2.4.28"⟩, ⟨"29.512", "4.2.4.31"⟩, ⟨"29.512", "4.2.5.6"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sliceControlMayBeCheckedLaterTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks whether the S-NSSAI is subject to data rate control of the slice", told := [("the authorized session AMBR changes, or PCC rules for GBR service data flows have to be provisioned", true)], done := true }
  broken := { nfType := "PCF", deed := "checks whether the S-NSSAI is subject to usage control of the slice", told := [(feature "NetSliceUsageCtrl", true), ("the PCF received an update of the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceControlMayBeCheckedLater.watch : Watch sliceControlMayBeCheckedLater where read := policyDeeds "slice control may be checked later"

/-- What the PCF does, and when. -/
def sliceDataRateIsControlledLaterTable : List CommonDuty := [
  ⟨"applies data rate control of the slice as 29.512 4.2.6.8 says", [["the authorized session AMBR changes, or PCC rules for GBR service data flows have to be provisioned", "the S-NSSAI is subject to data rate control of the slice"], ["the update of the SMF requires another authorized session AMBR, or another MBR of PCC rules for GBR flows", "the S-NSSAI is subject to data rate control of the slice"], ["the PCF received the request to delete the policy association", "the S-NSSAI is subject to data rate control of the slice"]]⟩]
/-- When the session AMBR or GBR flows change, or the policy association is deleted, and the S-NSSAI is subject to data rate control of the slice, the PCF applies it as 4.2.6.8 says. (`sliceDataRateIsControlledLaterTable`) -/
abbrev sliceDataRateIsControlledLater : Rule (PolicyDeed "slice data rate is controlled later") where
  sources := [⟨"29.512", "4.2.3.27"⟩, ⟨"29.512", "4.2.4.28"⟩, ⟨"29.512", "4.2.5.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sliceDataRateIsControlledLaterTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "applies data rate control of the slice as 29.512 4.2.6.8 says", told := [("the authorized session AMBR changes, or PCC rules for GBR service data flows have to be provisioned", true), ("the S-NSSAI is subject to data rate control of the slice", true)], done := true }
  broken := { nfType := "PCF", deed := "applies data rate control of the slice as 29.512 4.2.6.8 says", told := [("the PCF received the request to delete the policy association", true), ("the S-NSSAI is subject to data rate control of the slice", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceDataRateIsControlledLater.watch : Watch sliceDataRateIsControlledLater where read := policyDeeds "slice data rate is controlled later"

/-- What a value may have, and when. -/
def sliceUsageControlMayChangeTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inNotice, (feature "NetSliceUsageCtrl"), "the S-NSSAI of the policy association is subject to usage control of the slice", "the usage control of the slice has to change"], [(["sliceUsgCtrlInfo"], ""), (["sliceUsgCtrlInfo", "pduSessInactivTimer"], ""), (["sliceUsgCtrlInfo", "pduSessInactivTimer"], "null")]⟩,
  ⟨"SmPolicyDecision", [inUpdateAnswer, (feature "NetSliceUsageCtrl"), "the S-NSSAI of the policy association is subject to usage control of the slice", "the usage control of the slice has to change"], [(["sliceUsgCtrlInfo"], ""), (["sliceUsgCtrlInfo", "pduSessInactivTimer"], ""), (["sliceUsgCtrlInfo", "pduSessInactivTimer"], "null")]⟩]
example : contentsExist sliceUsageControlMayChangeTable = true := by decide +kernel

/-- With NetSliceUsageCtrl and an S-NSSAI subject to usage control of the slice, the notification or the answer to an update may give, change or remove the information for it in `sliceUsgCtrlInfo`. (`sliceUsageControlMayChangeTable`) -/
abbrev sliceUsageControlMayChange : Rule (CommonValue "slice usage control may change") where
  sources := [⟨"29.512", "4.2.3.30"⟩, ⟨"29.512", "4.2.4.31"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn sliceUsageControlMayChangeTable x).isEmpty
  demands x := hasContents sliceUsageControlMayChangeTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"sliceUsgCtrlInfo\":{\"pduSessInactivTimer\":600}}", told := [(inNotice, true), (feature "NetSliceUsageCtrl", true), ("the S-NSSAI of the policy association is subject to usage control of the slice", true), ("the usage control of the slice has to change", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inNotice, true), (feature "NetSliceUsageCtrl", true), ("the S-NSSAI of the policy association is subject to usage control of the slice", true), ("the usage control of the slice has to change", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceUsageControlMayChange.watch : Watch sliceUsageControlMayChange where read := valuesInMessages policyBook "slice usage control may change"

/-- What a value may have, and when. -/
def offloadingPoliciesMayChangeTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inNotice, "the PDU session is in an HR-SBO scenario", (feature "HR-SBO"), "the SMF gave hrsboInd with the value true for the VPLMN that serves the UE", "the offloading policy for the VPLMN has to change"], [(["vplmnOffloadInfos"], ""), (["vplmnOffloadInfos"], "null"), (["vplmnDlAmbr"], ""), (["vplmnDlAmbr"], "null")]⟩,
  ⟨"SmPolicyDecision", [inNotice, "the PDU session is non-roaming", (feature "LocalOffloading"), "the SMF gave locOffloadInd with the value true", "the local offloading policy has to change"], [(["locOffloadInfos"], ""), (["locOffloadInfos"], "null")]⟩]
example : contentsExist offloadingPoliciesMayChangeTable = true := by decide +kernel

/-- The notification may give, change or remove an offloading policy: for HR-SBO, with this feature and `hrsboInd` true for the VPLMN that serves the UE, the one for this VPLMN in `vplmnOffloadInfos` and `vplmnDlAmbr`; for a non-roaming session, with LocalOffloading and `locOffloadInd` true, the local one in `locOffloadInfos`. (`offloadingPoliciesMayChangeTable`) -/
abbrev offloadingPoliciesMayChange : Rule (CommonValue "offloading policies may change") where
  sources := [⟨"29.512", "4.2.3.31"⟩, ⟨"29.512", "4.2.3.32"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn offloadingPoliciesMayChangeTable x).isEmpty
  demands x := hasContents offloadingPoliciesMayChangeTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"vplmnOffloadInfos\":null}", told := [(inNotice, true), ("the PDU session is in an HR-SBO scenario", true), (feature "HR-SBO", true), ("the SMF gave hrsboInd with the value true for the VPLMN that serves the UE", true), ("the offloading policy for the VPLMN has to change", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inNotice, true), ("the PDU session is non-roaming", true), (feature "LocalOffloading", true), ("the SMF gave locOffloadInd with the value true", true), ("the local offloading policy has to change", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingPoliciesMayChange.watch : Watch offloadingPoliciesMayChange where read := valuesInMessages policyBook "offloading policies may change"

/-- What is not in a value, and when. -/
def laterPoliciesStayInTheirCaseTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inNotice, (notSo (feature "NetSliceUsageCtrl"))], [(["sliceUsgCtrlInfo"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (notSo "the S-NSSAI of the policy association is subject to usage control of the slice")], [(["sliceUsgCtrlInfo"], "")]⟩,
  ⟨"SmPolicyDecision", [inUpdateAnswer, (notSo (feature "NetSliceUsageCtrl"))], [(["sliceUsgCtrlInfo"], "")]⟩,
  ⟨"SmPolicyDecision", [inUpdateAnswer, (notSo "the S-NSSAI of the policy association is subject to usage control of the slice")], [(["sliceUsgCtrlInfo"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (notSo "the PDU session is in an HR-SBO scenario")], [(["vplmnOffloadInfos"], ""), (["vplmnDlAmbr"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (notSo (feature "HR-SBO"))], [(["vplmnOffloadInfos"], ""), (["vplmnDlAmbr"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (notSo "the SMF gave hrsboInd with the value true for the VPLMN that serves the UE")], [(["vplmnOffloadInfos"], ""), (["vplmnDlAmbr"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (notSo "the PDU session is non-roaming")], [(["locOffloadInfos"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (notSo (feature "LocalOffloading"))], [(["locOffloadInfos"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (notSo "the SMF gave locOffloadInd with the value true")], [(["locOffloadInfos"], "")]⟩]
example : contentsExist laterPoliciesStayInTheirCaseTable = true := by decide +kernel

/-- The notification, and for usage control also the answer to an update, has no `sliceUsgCtrlInfo` without NetSliceUsageCtrl or for an S-NSSAI that is not subject to usage control; no offloading policy for a VPLMN outside HR-SBO, without this feature or when `hrsboInd` was not true; and no local one for a roaming session, without LocalOffloading or when `locOffloadInd` was not true. (`laterPoliciesStayInTheirCaseTable`) -/
abbrev laterPoliciesStayInTheirCase : Rule (CommonValue "later policies stay in their case") where
  sources := [⟨"29.512", "4.2.3.30"⟩, ⟨"29.512", "4.2.3.31"⟩, ⟨"29.512", "4.2.3.32"⟩, ⟨"29.512", "4.2.4.31"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn laterPoliciesStayInTheirCaseTable x).isEmpty
  demands x := lacksContents laterPoliciesStayInTheirCaseTable x
  respected := { type := "SmPolicyDecision", value := readJson "{}", told := [(inNotice, true), (feature "NetSliceUsageCtrl", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"locOffloadInfos\":[{\"offloadIdentifier\":\"o1\"}]}", told := [(inNotice, true), ("the SMF gave locOffloadInd with the value true", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterPoliciesStayInTheirCase.watch : Watch laterPoliciesStayInTheirCase where read := valuesInMessages policyBook "later policies stay in their case"

/-- What the sender passes on when it knows it, and where. -/
def periodicityIsPassedOnTable : List PolicyGift := [
  ⟨"PccRule", [(feature "PowerSaving"), inNotice], "the periodicity of the uplink that the AF or the NEF gave", [["traffParaData", "periodUl"]]⟩,
  ⟨"PccRule", [(feature "PowerSaving"), inNotice], "the periodicity of the downlink that the AF or the NEF gave", [["traffParaData", "periodDl"]]⟩]
example : giftsExist periodicityIsPassedOnTable = true := by decide +kernel

/-- With PowerSaving, the PCF gives the periodicity of the uplink and of the downlink that it received from the AF or the NEF, in `periodUl` and `periodDl` of `traffParaData` of the PCC rule. (`periodicityIsPassedOnTable`) -/
abbrev periodicityIsPassedOn : Rule (CommonValue "periodicity is passed on") where
  sources := [⟨"29.512", "4.2.3.29"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(giftsIn periodicityIsPassedOnTable x).isEmpty
  demands x := passesOn periodicityIsPassedOnTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"traffParaData\":{\"periodUl\":20}}", told := [(feature "PowerSaving", true), (inNotice, true)], known := [("the periodicity of the uplink that the AF or the NEF gave", "20")] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"traffParaData\":{\"periodUl\":20}}", told := [(feature "PowerSaving", true), (inNotice, true)], known := [("the periodicity of the downlink that the AF or the NEF gave", "20")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicityIsPassedOn.watch : Watch periodicityIsPassedOn where read := valuesInMessages policyBook "periodicity is passed on"

/-- What a value may have, and when. -/
def trafficParametersMayBeMeasuredTable : List PolicyContent := [
  ⟨"TrafficParaData", [(feature "PowerSaving"), "the policies of the operator call for the measurement of traffic parameters"], [(["reqTrafficParas"], "DL_N6_JITTER")]⟩,
  ⟨"TrafficParaData", [(feature "PowerSaving"), "the policies of the operator call for the measurement of traffic parameters", (notSo (has "periodUl")), (notSo (has "periodDl"))], [(["reqTrafficParas"], "UL_PERIOD"), (["reqTrafficParas"], "DL_PERIOD")]⟩,
  ⟨"TrafficParaData", [(feature "PowerSaving"), (lists "PERIODIC" "repFreqs")], [(["repPeriod"], "")]⟩,
  ⟨"TrafficParaData", [(feature "PowerSaving"), (lists "EVENT_TRIGGERED" "repFreqs")], [(["dlN6JitterThr"], "")]⟩]
example : contentsExist trafficParametersMayBeMeasuredTable = true := by decide +kernel

/-- With PowerSaving, the PCF may have the UPF measure traffic parameters: in `reqTrafficParas` the N6 jitter with the downlink periodicity and, when the AF gave no periodicity, the periodicity of the uplink and of the downlink. It may give the reporting period in `repPeriod` for periodic reports, and for reports on events the threshold of the N6 jitter in `dlN6JitterThr`. (`trafficParametersMayBeMeasuredTable`) -/
abbrev trafficParametersMayBeMeasured : Rule (CommonValue "traffic parameters may be measured") where
  sources := [⟨"29.512", "4.2.3.29"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn trafficParametersMayBeMeasuredTable x).isEmpty
  demands x := hasContents trafficParametersMayBeMeasuredTable x
  respected := { type := "TrafficParaData", value := readJson "{\"reqTrafficParas\":[\"DL_N6_JITTER\"],\"repFreqs\":[\"PERIODIC\"],\"repPeriod\":10}", told := [(feature "PowerSaving", true)] }
  broken := { type := "TrafficParaData", value := readJson "{\"reqTrafficParas\":[\"DL_N6_JITTER\"],\"repFreqs\":[\"EVENT_TRIGGERED\"]}", told := [(feature "PowerSaving", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficParametersMayBeMeasured.watch : Watch trafficParametersMayBeMeasured where read := valuesInMessages policyBook "traffic parameters may be measured"

/-- What a value has, and when. -/
def measuredParametersHaveTheirReportTable : List PolicyContent := [
  ⟨"TrafficParaData", [(feature "PowerSaving"), (has "reqTrafficParas")], [(["repFreqs"], "PERIODIC"), (["repFreqs"], "EVENT_TRIGGERED")]⟩]
example : contentsExist measuredParametersHaveTheirReportTable = true := by decide +kernel

/-- With PowerSaving, when the PCC rule asks for the measurement of traffic parameters in `reqTrafficParas`, `repFreqs` says how they are reported: periodically, on events, or both. (`measuredParametersHaveTheirReportTable`) -/
abbrev measuredParametersHaveTheirReport : Rule (CommonValue "measured parameters have their report") where
  sources := [⟨"29.512", "4.2.3.29"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn measuredParametersHaveTheirReportTable x).isEmpty
  demands x := hasContents measuredParametersHaveTheirReportTable x
  respected := { type := "TrafficParaData", value := readJson "{\"reqTrafficParas\":[\"DL_N6_JITTER\"],\"repFreqs\":[\"PERIODIC\"]}", told := [(feature "PowerSaving", true)] }
  broken := { type := "TrafficParaData", value := readJson "{\"reqTrafficParas\":[\"DL_N6_JITTER\"]}", told := [(feature "PowerSaving", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measuredParametersHaveTheirReport.watch : Watch measuredParametersHaveTheirReport where read := valuesInMessages policyBook "measured parameters have their report"

/-- What the SMF does, and when. -/
def powerSavingDuties : List CommonDuty := [
  ⟨"derives the TSCAI and forwards it to the NG-RAN as 29.502 says", [["the PCC rule has periodUl or periodDl in traffParaData"]]⟩,
  ⟨"asks the UPF with the N4 Session Modification procedure of 29.244 to measure and to report the traffic parameters", [["the PCC rule has reqTrafficParas in traffParaData"]]⟩,
  ⟨"sends the downlink periodicity to the UPF as 29.244 says", [["the PCC rule has reqTrafficParas in traffParaData", "the PCC rule has periodDl in traffParaData"]]⟩,
  ⟨"includes the measured N6 jitter in the TSCAI and forwards it to the NG-RAN as 29.502 says", [["the UPF reported the measured traffic parameters"]]⟩,
  ⟨"includes the measured periodicity in the TSCAI and forwards it to the NG-RAN as 29.502 says", [["the UPF reported the measured traffic parameters", "the UPF reported a measured periodicity"]]⟩]
/-- The SMF derives the TSCAI from the periodicity in the PCC rule, and forwards it to the NG-RAN as 29.502 says. When the PCC rule asks for a measurement, it has the UPF measure, report the parameters, and know the downlink periodicity if there is one, with the N4 Session Modification of 29.244. What the UPF measured, the N6 jitter and the periodicity if it applies, it puts into the TSCAI for the NG-RAN. (`powerSavingDuties`) -/
abbrev smfServesPowerSaving : Rule (PolicyDeed "smf serves power saving") where
  sources := [⟨"29.512", "4.2.3.29"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled powerSavingDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the TSCAI and forwards it to the NG-RAN as 29.502 says", told := [("the PCC rule has periodUl or periodDl in traffParaData", true)], done := true }
  broken := { nfType := "SMF", deed := "includes the measured periodicity in the TSCAI and forwards it to the NG-RAN as 29.502 says", told := [("the UPF reported the measured traffic parameters", true), ("the UPF reported a measured periodicity", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfServesPowerSaving.watch : Watch smfServesPowerSaving where read := policyDeeds "smf serves power saving"

/-! ## Devices behind the UE and the health of the core -/

/-- What the PCF does, and when. -/
def deviceChangesReachTheRulesTable : List CommonDuty := [
  ⟨"checks whether PCC rules relate to the information on the device", [[(feature "Non3gppDevice"), "the PCF received from the UDR updated or removed information on a device behind the UE"]]⟩,
  ⟨"updates or removes the PCC rules concerned with a notification as 29.512 4.2.6.2.1 says", [[(feature "Non3gppDevice"), "the PCF received from the UDR updated or removed information on a device behind the UE", "PCC rules relate to the information on the device"]]⟩]
/-- With Non3gppDevice, when the PCF receives from the UDR changed or removed information on a device behind the UE, it checks whether PCC rules relate to it, and updates or removes these rules as 4.2.6.2.1 says with a notification. (`deviceChangesReachTheRulesTable`) -/
abbrev deviceChangesReachTheRules : Rule (PolicyDeed "device changes reach the rules") where
  sources := [⟨"29.512", "4.2.3.33"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled deviceChangesReachTheRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks whether PCC rules relate to the information on the device", told := [(feature "Non3gppDevice", true), ("the PCF received from the UDR updated or removed information on a device behind the UE", true)], done := true }
  broken := { nfType := "PCF", deed := "updates or removes the PCC rules concerned with a notification as 29.512 4.2.6.2.1 says", told := [(feature "Non3gppDevice", true), ("the PCF received from the UDR updated or removed information on a device behind the UE", true), ("PCC rules relate to the information on the device", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceChangesReachTheRules.watch : Watch deviceChangesReachTheRules where read := policyDeeds "device changes reach the rules"

/-- What the SMF does, and when. -/
def smfFollowsTheDeviceRulesTable : List CommonDuty := [
  ⟨"updates or removes the QoS rule information towards the UE as 29.502 says", [["the PCF updated or removed PCC rules of a device behind the UE"]]⟩,
  ⟨"updates or removes the N4 rules in the UPF as 29.564 says", [["the PCF updated or removed PCC rules of a device behind the UE"]]⟩]
/-- The SMF then updates or removes the QoS rules at the UE as 29.502 says, and the N4 rules in the UPF as 29.564 says. (`smfFollowsTheDeviceRulesTable`) -/
abbrev smfFollowsTheDeviceRules : Rule (PolicyDeed "smf follows the device rules") where
  sources := [⟨"29.512", "4.2.3.33"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfFollowsTheDeviceRulesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "updates or removes the QoS rule information towards the UE as 29.502 says", told := [("the PCF updated or removed PCC rules of a device behind the UE", true)], done := true }
  broken := { nfType := "SMF", deed := "updates or removes the N4 rules in the UPF as 29.564 says", told := [("the PCF updated or removed PCC rules of a device behind the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFollowsTheDeviceRules.watch : Watch smfFollowsTheDeviceRules where read := policyDeeds "smf follows the device rules"

/-- What a value has, and when. -/
def healthOfTheCoreIsAskedForTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inNotice, (feature "CnHealthMonitor"), "a consumer asked the PCF whether network functions of the core failed for the PDU session"], [(["sessionRecovStatus"], "REST_REQUEST")]⟩]
example : contentsExist healthOfTheCoreIsAskedForTable = true := by decide +kernel

/-- With CnHealthMonitor, when a consumer asks the PCF whether network functions of the core have failed for a PDU session, the PCF sends the SMF a notification with `sessionRecovStatus` as REST_REQUEST. (`healthOfTheCoreIsAskedForTable`) -/
abbrev healthOfTheCoreIsAskedFor : Rule (CommonValue "health of the core is asked for") where
  sources := [⟨"29.512", "4.2.3.34"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn healthOfTheCoreIsAskedForTable x).isEmpty
  demands x := hasContents healthOfTheCoreIsAskedForTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessionRecovStatus\":\"REST_REQUEST\"}", told := [(inNotice, true), (feature "CnHealthMonitor", true), ("a consumer asked the PCF whether network functions of the core failed for the PDU session", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inNotice, true), (feature "CnHealthMonitor", true), ("a consumer asked the PCF whether network functions of the core failed for the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def healthOfTheCoreIsAskedFor.watch : Watch healthOfTheCoreIsAskedFor where read := valuesInMessages policyBook "health of the core is asked for"

/-- What the SMF does, and when. -/
def recoveryIsCheckedAndPutFirstTable : List CommonDuty := [
  ⟨"checks as 23.380 says whether the PDU session is being recovered", [[(feature "CnHealthMonitor"), "the notification has sessionRecovStatus with the value REST_REQUEST"]]⟩,
  ⟨"prioritizes the recovery of the PDU session", [[(feature "CnHealthMonitor"), "the notification has sessionRecovStatus with the value REST_REQUEST", "the PDU session is being restored"]]⟩]
/-- On this request, the SMF checks as 23.380 says whether the PDU session is being recovered, and gives its recovery priority. (`recoveryIsCheckedAndPutFirstTable`) -/
abbrev recoveryIsCheckedAndPutFirst : Rule (PolicyDeed "recovery is checked and put first") where
  sources := [⟨"29.512", "4.2.3.34"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled recoveryIsCheckedAndPutFirstTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "checks as 23.380 says whether the PDU session is being recovered", told := [(feature "CnHealthMonitor", true), ("the notification has sessionRecovStatus with the value REST_REQUEST", true)], done := true }
  broken := { nfType := "SMF", deed := "prioritizes the recovery of the PDU session", told := [(feature "CnHealthMonitor", true), ("the notification has sessionRecovStatus with the value REST_REQUEST", true), ("the PDU session is being restored", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoveryIsCheckedAndPutFirst.watch : Watch recoveryIsCheckedAndPutFirst where read := policyDeeds "recovery is checked and put first"

/-- What a value has, and when. -/
def healthOfTheCoreIsAnsweredTable : List PolicyContent := [
  ⟨"UeCampingRep", [(feature "CnHealthMonitor"), "the notification has sessionRecovStatus with the value REST_REQUEST", "the PDU session is being restored"], [(["sessionRecovStatus"], "REST_TRIGGERED")]⟩,
  ⟨"UeCampingRep", [(feature "CnHealthMonitor"), "the notification has sessionRecovStatus with the value REST_REQUEST", "the PDU session is found", (notSo "the PDU session is being restored")], [(["sessionRecovStatus"], "REST_NOT_TRIGGERED")]⟩]
example : contentsExist healthOfTheCoreIsAnsweredTable = true := by decide +kernel

/-- The answer of the SMF has a UeCampingRep with `sessionRecovStatus`: REST_TRIGGERED when the PDU session is being restored, REST_NOT_TRIGGERED when it exists and is not. (`healthOfTheCoreIsAnsweredTable`) -/
abbrev healthOfTheCoreIsAnswered : Rule (CommonValue "health of the core is answered") where
  sources := [⟨"29.512", "4.2.3.34"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn healthOfTheCoreIsAnsweredTable x).isEmpty
  demands x := hasContents healthOfTheCoreIsAnsweredTable x
  respected := { type := "UeCampingRep", value := readJson "{\"sessionRecovStatus\":\"REST_TRIGGERED\"}", told := [(feature "CnHealthMonitor", true), ("the notification has sessionRecovStatus with the value REST_REQUEST", true), ("the PDU session is being restored", true)] }
  broken := { type := "UeCampingRep", value := readJson "{\"sessionRecovStatus\":\"REST_TRIGGERED\"}", told := [(feature "CnHealthMonitor", true), ("the notification has sessionRecovStatus with the value REST_REQUEST", true), ("the PDU session is found", true), ("the PDU session is being restored", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def healthOfTheCoreIsAnswered.watch : Watch healthOfTheCoreIsAnswered where read := valuesInMessages policyBook "health of the core is answered"

/-- When the SMF does not find the PDU session, it answers the request for the health of the core with 404 and a ProblemDetails with POLICY_CONTEXT_NOT_FOUND. -/
abbrev lostSessionIsReported : Rule (PolicySent "lost session is reported") where
  sources := [⟨"29.512", "4.2.3.34"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && standsAt x.askedJson (["smPolicyDecision", "sessionRecovStatus"], "REST_REQUEST") && x.isNot "the PDU session is found"
  demands x := x.status == 404 && errorGiven x == some "POLICY_CONTEXT_NOT_FOUND"
  respected := { sent := policyAnswer .notifyUpdate 404 "{\"cause\":\"POLICY_CONTEXT_NOT_FOUND\"}" (asked := "{\"smPolicyDecision\":{\"sessionRecovStatus\":\"REST_REQUEST\"}}"), told := [("the PDU session is found", false)] }
  broken := { sent := policyAnswer .notifyUpdate 200 "{}" (asked := "{\"smPolicyDecision\":{\"sessionRecovStatus\":\"REST_REQUEST\"}}"), told := [("the PDU session is found", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostSessionIsReported.watch : Watch lostSessionIsReported where read := policyMessages "lost session is reported"

end FiveG.SmPolicy
