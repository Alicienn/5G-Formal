import FiveG.SmPolicy.Conditions

/-! The structured data types of the session policy control service: the decisions to which the rules refer: QoS, traffic control, charging, usage and QoS monitoring (29.512 5.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. Where the annex with the OpenAPI file lets a value be null, the form is `orNull`. The circumstances are written with the words of `FiveG/SmPolicy/Conditions.lean`. -/
namespace FiveG.SmPolicy
open FiveG.CommonData

def decisionDataTypes : List CommonType := [
  ⟨"QosData", "5.6.2.8", [
    need "qosId" words "the identity of the QoS decision", cond "5qi" (one "5Qi") "the 5QI of the service data flow" [[firstTime, notSo (saysTrue "defQosFlowIndication")]], free "maxbrUl" (one "BitRateRm") "the largest uplink bit rate",
    free "maxbrDl" (one "BitRateRm") "the largest downlink bit rate", { name := "gbrUl", form := one "BitRateRm", says := "the guaranteed uplink bit rate", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    { name := "gbrDl", form := one "BitRateRm", says := "the guaranteed downlink bit rate", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    cond "arp" (one "Arp") "the allocation and retention priority" [[firstTime, notSo (saysTrue "defQosFlowIndication")]],
    { name := "qnc", form := .flagValue, says := "whether the NG-RAN is asked to notify when it cannot guarantee the GFBR any more, or can again", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    { name := "reflectiveQos", form := .flagValue, says := "whether the QoS information is reflective", optional := true, barred := [("the 5QI has the non-GBR resource type", false)] },
    free "sharingKeyDl" words "the key shared by the PCC rules that may share downlink resources", free "sharingKeyUl" words "the key shared by the PCC rules that may share uplink resources",
    { name := "priorityLevel", form := one "5QiPriorityLevelRm", says := "the priority of the QoS flow for scheduling", optional := true, barred := [("a value other than the standardized one of the 5QI is required for priorityLevel", false)] },
    { name := "averWindow", form := one "AverWindowRm", says := "the time over which the bit rates are calculated", optional := true, barred := [("a value other than the standardized one of the 5QI is required for averWindow", false), ("the 5QI has the non-GBR resource type", true)] },
    { name := "maxDataBurstVol", form := one "MaxDataBurstVolRm", says := "the largest data burst up to 4095 bytes", optional := true, barred := [("a value other than the standardized one of the 5QI is required for the burst volume", false), ("the QoS flow is delay critical GBR", false)] },
    free "maxPacketLossRateDl" (one "PacketLossRateRm") "the largest packet loss rate tolerated in downlink", free "maxPacketLossRateUl" (one "PacketLossRateRm") "the largest packet loss rate tolerated in uplink",
    free "defQosFlowIndication" .flagValue "whether the PCC rule is always bound to the QoS flow of the default QoS rule",
    { name := "extMaxDataBurstVol", form := one "ExtMaxDataBurstVolRm", says := "the largest data burst above 4095 bytes", optional := true, barred := [("a value other than the standardized one of the 5QI is required for the burst volume", false), ("the QoS flow is delay critical GBR", false)] },
    free "packetDelayBudget" (one "PacketDelBudget") "the packet delay budget in milliseconds", free "packetErrorRate" (one "PacketErrRate") "the packet error rate",
    free "pduSetQosDl" (one "PduSetQosParaRm") "the QoS parameters of the downlink PDU Sets", free "pduSetQosUl" (one "PduSetQosParaRm") "the QoS parameters of the uplink PDU Sets"], []⟩,
  ⟨"AuthorizedDefaultQos", "5.6.2.34", [
    cond "5qi" (one "5Qi") "the 5QI of the default QoS flow" [[firstTime]], cond "arp" (one "Arp") "the allocation and retention priority" [[firstTime]], free "priorityLevel" (one "5QiPriorityLevelRm") "the priority level of the 5QI",
    { name := "averWindow", form := one "AverWindowRm", says := "the averaging window", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    { name := "maxDataBurstVol", form := one "MaxDataBurstVolRm", says := "the largest data burst up to 4095 bytes", optional := true, barred := [("the QoS flow is delay critical GBR", false)] },
    { name := "gbrUl", form := one "BitRateRm", says := "the guaranteed uplink bit rate", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    { name := "gbrDl", form := one "BitRateRm", says := "the guaranteed downlink bit rate", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    { name := "maxbrUl", form := one "BitRateRm", says := "the largest uplink bit rate", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    { name := "maxbrDl", form := one "BitRateRm", says := "the largest downlink bit rate", optional := true, barred := [("the 5QI has the non-GBR resource type", true)] },
    { name := "extMaxDataBurstVol", form := one "ExtMaxDataBurstVolRm", says := "the largest data burst above 4095 bytes", optional := true, barred := [("the QoS flow is delay critical GBR", false)] }], []⟩,
  ⟨"QosCharacteristics", "5.6.2.16", [
    need "5qi" (one "5Qi") "the 5QI that is described", need "resourceType" (one "QosResourceType") "the resource type of the 5QI", need "priorityLevel" (one "5QiPriorityLevel") "the priority level of the 5QI",
    need "packetDelayBudget" (one "PacketDelBudget") "the packet delay budget in milliseconds", need "packetErrorRate" (one "PacketErrRate") "the packet error rate",
    offer "averagingWindow" (one "AverWindow") "the averaging window" [[gives "NON_CRITICAL_GBR" "resourceType"], [gives "CRITICAL_GBR" "resourceType"]],
    offer "maxDataBurstVol" (one "MaxDataBurstVol") "the largest data burst up to 4095 bytes" [[gives "CRITICAL_GBR" "resourceType"]],
    offer "extMaxDataBurstVol" (one "ExtMaxDataBurstVol") "the largest data burst above 4095 bytes" [[gives "CRITICAL_GBR" "resourceType"]]], []⟩,
  ⟨"TrafficControlData", "5.6.2.10", [
    need "tcId" words "the identity of the traffic control decision", free "l4sInd" (one "UplinkDownlinkSupport") "for which directions ECN marking for L4S is supported",
    free "flowStatus" (one "FlowStatus") "what is done with the traffic", free "redirectInfo" (one "RedirectInformation") "whether, and to where, the detected traffic is redirected",
    free "addRedirectInfo" (many "RedirectInformation") "more redirections of the detected traffic", free "muteNotif" .flagValue "whether the start and the stop of the application are not notified",
    free "trafficSteeringPolIdDl" (orNull words) "the steering policy of the SMF for downlink traffic", free "trafficSteeringPolIdUl" (orNull words) "the steering policy of the SMF for uplink traffic",
    { name := "metadata", form := one "Metadata", says := "what the AF gives to the service functions of N6", optional := true, barred := [("trafficSteeringPolIdDl or trafficSteeringPolIdUl is provided for the first time", false)] },
    free "routeToLocs" (orNull (many "RouteToLocation")) "the locations to which the traffic is routed", free "maxAllowedUpLat" (one "UintegerRm") "the target of user plane latency in milliseconds",
    free "easIpReplaceInfos" (orNull (many "EasIpReplacementInfo")) "how the IP address of the EAS is replaced",
    { name := "traffCorreInd", form := .flagValue, says := "whether the traffic is correlated between PDU sessions", optional := true, barred := [(feature "TSC", false), ("all the sessions of the UEs of the 5G VN group should be correlated by a common DNAI", false)] },
    free "tfcCorreInfo" (one "TrafficCorrelationInfo") "how the traffic is correlated", free "simConnInd" .flagValue "whether the connectivity over the source and the target PSA is kept at the same time for a while",
    offer "simConnTerm" (one "DurationSec") "the least time without traffic over the source PSA" [[saysTrue "simConnInd"]], free "n6DelayInd" .flagValue "whether the N6 delay has to be considered",
    free "upPathChgEvent" (orNull (one "UpPathChgEvent")) "the subscription of the AF to changes of the user plane path",
    free "outcomeEvent" (orNull (one "TraffRouteReqOutcomeEvent")) "the subscription of the AF to the outcome of the routing requirements",
    offer "simConnFailEvent" (orNull (one "SimConnFailEvent")) "the subscription of the AF to failures of simultaneous connectivity" [[saysTrue "simConnInd"]], free "steerFun" (one "SteeringFunctionality") "the steering functionality",
    { name := "transMode", form := one "TransportMode", says := "the transport mode between the UE and the UPF", needed := [[gives "MPQUIC" "steerFun"], [feature "EnATSSS_v3", gives "MPQUIC_IP" "steerFun"], [feature "EnATSSS_v3", gives "MPQUIC_E" "steerFun"]], offered := [[gives "MPQUIC" "steerFun"], [gives "MPQUIC_IP" "steerFun"], [gives "MPQUIC_E" "steerFun"]] },
    free "steerModeDl" (one "SteeringMode") "how downlink traffic is distributed over the accesses", free "steerModeUl" (one "SteeringMode") "how uplink traffic is distributed over the accesses",
    free "mulAccCtrl" (one "MulticastAccessControl") "whether the multicast flow is allowed", free "candDnaiInd" .flagValue "whether the candidate DNAIs have to be reported",
    free "datEndMarkInd" .flagValue "whether the end of a data burst is marked", free "datBurstSizeInd" .flagValue "whether the size of the downlink data bursts is marked",
    free "timetoNextBurstInd" .flagValue "whether the time to the next downlink burst is supported", free "payloadHdrReq" (orNull (one "AfHeaderHandlingControlInfo")) "how payload headers are handled",
    free "onPathN6SigInfo" (one "OnPathN6SigInfo") "the on-path N6 signalling for the media information"], []⟩,
  ⟨"ChargingData", "5.6.2.11", [
    need "chgId" words "the identity of the charging decision", free "meteringMethod" (orNull (one "MeteringMethod")) "what is measured for charging", free "offline" .flagValue "whether offline charging applies to the PCC rule",
    { name := "online", form := .flagValue, says := "whether online charging applies to the PCC rule", optional := true, barred := [("offlineChOnly is true in the SmPolicyDecision", true)] },
    { name := "sdfHandl", form := .flagValue, says := "whether the flow may start before the answer to the credit request", optional := true, barred := [("online charging applies to the PCC rule", false), (gives "false" "online", true)] },
    cond "ratingGroup" (one "RatingGroup") "the charging key" [[firstTime]], free "reportingLevel" (orNull (one "ReportingLevel")) "the level on which the SMF reports the usage",
    free "serviceId" (one "ServiceId") "the service, or its component, of the flow", free "sponsorId" words "the sponsor", free "appSvcProvId" words "the application service provider",
    { name := "afChargingIdentifier", form := one "ChargingId", says := "the number with which the AF correlates its reports with the charging", barred := [(feature "AF_Charging_Identifier", true)] },
    { name := "afChargId", form := one "ApplicationChargingId", says := "the text with which the AF correlates its reports with the charging", optional := true, needed := [[feature "AF_Charging_Identifier", "the AF gave a charging identifier"]] }], []⟩,
  ⟨"UsageMonitoringData", "5.6.2.12", [
    need "umId" words "the identity of the usage monitoring instance", free "volumeThreshold" (one "VolumeRm") "the threshold of the total volume", free "volumeThresholdUplink" (one "VolumeRm") "the threshold of the uplink volume",
    free "volumeThresholdDownlink" (one "VolumeRm") "the threshold of the downlink volume", free "timeThreshold" (one "DurationSecRm") "the threshold of time",
    free "monitoringTime" (one "DateTimeRm") "when the next thresholds come into use", free "nextVolThreshold" (one "VolumeRm") "the threshold of the total volume after the monitoring time",
    free "nextVolThresholdUplink" (one "VolumeRm") "the threshold of the uplink volume after the monitoring time", free "nextVolThresholdDownlink" (one "VolumeRm") "the threshold of the downlink volume after the monitoring time",
    free "nextTimeThreshold" (one "DurationSecRm") "the threshold of time after the monitoring time", free "inactivityTime" (one "DurationSecRm") "how long without packets before the time measurement stops",
    { name := "exUsagePccRuleIds", form := orNull (.listFrom 1 none words), says := "the PCC rules whose flows do not count in the usage of the session", barred := [("it is for the usage monitoring of the whole session", false)] }], []⟩,
  ⟨"RedirectInformation", "5.6.2.13", [
    { name := "redirectEnabled", form := .flagValue, says := "whether the redirection is enabled", optional := true, needed := [[firstTime]] },
    free "redirectAddressType" (one "RedirectAddressType") "the kind of address of the redirect server", free "redirectServerAddress" words "the address of the redirect server"], []⟩,
  ⟨"FlowInformation", "5.6.2.14", [
    free "flowDescription" (one "FlowDescription") "the packet filters of the IP flow", free "ethFlowDescription" (one "EthFlowDescription") "the packet filter of the Ethernet flow",
    { name := "packFiltId", form := words, says := "the identity of the packet filter", optional := true, barred := [("the PCC rule was created for a resource allocation that the UE asked for", false)] },
    free "packetFilterUsage" .flagValue "whether the packet filters are sent to the UE", free "tosTrafficClass" (orNull (.such (upperHex 4))) "the type of service or traffic class and its mask",
    free "spi" (orNull (.such (upperHex 8))) "the security parameter index", free "flowLabel" (orNull (.such (upperHex 6))) "the IPv6 flow label", free "flowDirection" (one "FlowDirectionRm") "the directions for which the filter applies",
    free "mpxMediaUlInfos" (many "MpxMediaInfo") "the identification of the multiplexed media in uplink", free "mpxMediaDlInfos" (many "MpxMediaInfo") "the identification of the multiplexed media in downlink"], []⟩,
  ⟨"UpPathChgEvent", "5.6.2.20", [
    need "notificationUri" (one "Uri") "where the event is notified", need "notifCorreId" words "the correlation identity of the notification", need "dnaiChgType" (one "DnaiChangeType") "the kind of DNAI change",
    free "afAckInd" .flagValue "whether an acknowledgement of the AF is expected"], []⟩,
  ⟨"SteeringMode", "5.6.2.39", [
    need "steerModeValue" (one "SteerModeValue") "the steering mode", cond "active" (one "AccessType") "the active access" [[gives "ACTIVE_STANDBY" "steerModeValue"]],
    offer "standby" (one "AccessTypeRm") "the standby access" [[gives "ACTIVE_STANDBY" "steerModeValue"]],
    cond "3gLoad" (one "Uinteger") "the percentage of the traffic that goes to the 3GPP access" [[gives "LOAD_BALANCING" "steerModeValue"]],
    cond "prioAcc" (one "AccessType") "the access of high priority" [[gives "PRIORITY_BASED" "steerModeValue"]],
    offer "thresValue" (orNull (one "ThresholdValue")) "the thresholds of round trip time and packet loss" [[gives "LOAD_BALANCING" "steerModeValue"], [gives "PRIORITY_BASED" "steerModeValue"], [feature "EnATSSS_v2", gives "REDUNDANT" "steerModeValue"]],
    offer "steerModeInd" (one "SteerModeIndicator") "whether the load is balanced by the UE and the UPF on their own or with the help of the UE" [[gives "LOAD_BALANCING" "steerModeValue"]],
    offer "primary" (one "AccessTypeRm") "the primary access" [[gives "REDUNDANT" "steerModeValue"]]], []⟩,
  ⟨"ThresholdValue", "5.6.2.52", [
    free "rttThres" (one "UintegerRm") "the largest round trip time in milliseconds", free "plrThres" (one "PacketLossRateRm") "the largest packet loss rate"], []⟩,
  ⟨"QosMonitoringData", "5.6.2.40", [
    need "qmId" words "the identity of the QoS monitoring decision",
    { name := "qosMonParamType", form := one "QosMonitoringParamType", says := "the kind of parameter to monitor", optional := true, needed := [[feature "EnQoSMon", notSo "the parameter to monitor is the packet delay"]] },
    need "reqQosMonParams" (many "RequestedQosMonitoringParameter") "what has to be measured", need "repFreqs" (many "ReportingFrequency") "when the measurements are reported",
    offer "repThreshDl" (orNull (.whole none none)) "the threshold of the downlink packet delay" [[notSo (has "qosMonParamType"), lists "DOWNLINK" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"], [gives "PACKET_DELAY" "qosMonParamType", lists "DOWNLINK" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "repThreshUl" (orNull (.whole none none)) "the threshold of the uplink packet delay" [[notSo (has "qosMonParamType"), lists "UPLINK" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"], [gives "PACKET_DELAY" "qosMonParamType", lists "UPLINK" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "repThreshRp" (orNull (.whole none none)) "the threshold of the round trip delay" [[notSo (has "qosMonParamType"), lists "ROUND_TRIP" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"], [gives "PACKET_DELAY" "qosMonParamType", lists "ROUND_TRIP" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "conThreshDl" (one "UintegerRm") "the threshold of the downlink congestion" [[gives "CONGESTION" "qosMonParamType", lists "DOWNLINK_CONGESTION" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "conThreshUl" (one "UintegerRm") "the threshold of the uplink congestion" [[gives "CONGESTION" "qosMonParamType", lists "UPLINK_CONGESTION" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "waitTime" (one "DurationSecRm") "the least time between two reports" [[lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "repPeriod" (one "DurationSecRm") "the time between two periodic reports" [[lists "PERIODIC" "repFreqs"], [feature "PacketDelayFailureReport", lists "EVENT_TRIGGERED" "repFreqs"]],
    { name := "notifyUri", form := one "UriRm", says := "where the AF or the local NEF receives the notification", optional := true, needed := [["the PCF decides that the SMF notifies the AF directly"], ["the PCF decides that the UPF notifies the local NEF or the AF directly"]] },
    offer "notifyCorreId" (orNull words) "the correlation identity of the notification" [["the PCF decides that the SMF notifies the AF directly"], ["the PCF decides that the UPF notifies the local NEF or the AF directly"]],
    free "directNotifInd" .flagValue "whether the UPF notifies the local NEF or the AF directly", offer "avrgWndw" (one "AverWindowRm") "the averaging window of the data rate" [[has "repThreshDatRateDl"], [has "repThreshDatRateUl"]],
    offer "repThreshDatRateDl" (one "BitRateRm") "the threshold of the downlink data rate" [[gives "DATA_RATE" "qosMonParamType", lists "DOWNLINK_DATA_RATE" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "repThreshDatRateUl" (one "BitRateRm") "the threshold of the uplink data rate" [[gives "DATA_RATE" "qosMonParamType", lists "UPLINK_DATA_RATE" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "avlBitrateUlThrs" (many "BitRateRm") "the thresholds of the available uplink bit rate" [[gives "AVAILABLE_BITRATE" "qosMonParamType", lists "UPLINK_AVAILABLE_BITRATE" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    offer "avlBitrateDlThrs" (many "BitRateRm") "the thresholds of the available downlink bit rate" [[gives "AVAILABLE_BITRATE" "qosMonParamType", lists "DOWNLINK_AVAILABLE_BITRATE" "reqQosMonParams", lists "EVENT_TRIGGERED" "repFreqs"]],
    free "dataCollAppId" (one "ApplicationId") "the identity of the application whose data are collected"], []⟩,
  ⟨"TrafficParaData", "5.6.2.56", [
    free "periodUl" (one "DurationMilliSecRm") "the time between two uplink bursts in milliseconds", free "periodDl" (one "DurationMilliSecRm") "the time between two downlink bursts in milliseconds",
    free "reqTrafficParas" (many "TrafficParameterMeas") "the traffic parameters to measure", cond "repFreqs" (many "ReportingFrequency") "when the measurements are reported" [[has "reqTrafficParas"]],
    offer "dlN6JitterThr" (one "Uinteger") "the threshold of the N6 jitter in downlink" [[lists "EVENT_TRIGGERED" "repFreqs"]], offer "repPeriod" (one "DurationSecRm") "the time between two periodic reports" [[lists "PERIODIC" "repFreqs"]]], []⟩,
  ⟨"TraffRouteReqOutcomeEvent", "5.6.2.62", [
    need "notificationUri" (one "Uri") "where the event is notified", need "notifCorreId" words "the correlation identity of the notification"], []⟩,
  ⟨"SimConnFailEvent", "5.6.2.66", [
    need "notificationUri" (one "Uri") "where the event is notified", need "notifCorreId" words "the correlation identity of the notification"], []⟩]

end FiveG.SmPolicy
