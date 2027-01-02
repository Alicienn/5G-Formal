import FiveG.SmPolicy.Conditions

/-! The structured data types of the session policy control service: what the SMF gives to the PCF when it asks for policies, and the types inside (29.512 5.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. Where the annex with the OpenAPI file lets a value be null, the form is `orNull`. The circumstances are written with the words of `FiveG/SmPolicy/Conditions.lean`. -/
namespace FiveG.SmPolicy
open FiveG.CommonData

def requestTypes : List CommonType := [
  ⟨"SmPolicyContextData", "5.6.2.3", [
    free "accNetChId" (one "AccNetChId") "the access network charging identity of the whole session or, with EPS interworking, of the default QoS flow or default bearer or of the whole session",
    free "chargEntityAddr" (one "AccNetChargingAddress") "the address of the node that charges", free "gpsi" (one "Gpsi") "the external identifier or the MSISDN of the user", need "supi" (one "Supi") "the SUPI of the user",
    cond "invalidSupi" .flagValue "whether supi holds no valid SUPI" [["the SMF has no SUPI"], ["the SUPI is not authenticated"]], need "pduSessionId" (one "PduSessionId") "the identity of the PDU session",
    need "dnn" (one "Dnn") "the DNN of the PDU session", free "dnnSelMode" (one "DnnSelectionMode") "whether the DNN asked for is one to which the user subscribed explicitly",
    free "interGrpIds" (many "GroupId") "the internal groups of the user", need "notificationUri" (one "Uri") "the URI to which the PCF notifies changes of the policies",
    need "pduSessionType" (one "PduSessionType") "the type of the PDU session", free "accessType" (one "AccessType") "the access type on which the UE camps", free "ratType" (one "RatType") "the RAT type on which the UE camps",
    free "addAccessInfo" (one "AdditionalAccessInfo") "the additional access type and RAT type of the MA PDU session", free "servingNetwork" (one "PlmnIdNid") "the network that serves the UE, with the NID for an SNPN",
    free "userLocationInfo" (one "UserLocation") "where the UE camps", free "ueTimeZone" (one "TimeZone") "the time zone where the UE camps", cond "pei" (one "Pei") "the PEI of the UE" [["clause 4.2.2.9 asks for the PEI"]],
    free "ipv4Address" (one "Ipv4Addr") "the IPv4 address of the UE", free "ipv6AddressPrefix" (one "Ipv6Prefix") "the IPv6 prefix of the UE", free "ipDomain" words "the identity of the IPv4 address domain",
    free "subsSessAmbr" (one "Ambr") "the session AMBR of the subscription, or the one that the DN-AAA server authorized", free "authProfIndex" words "the index of the authorization profile of the DN-AAA server",
    free "subsDefQos" (one "SubscribedDefaultQos") "the default QoS of the subscription", free "vplmnQos" (one "VplmnQos") "the QoS limits of the VPLMN",
    free "numOfPackFilter" (.whole none none) "how many packet filters are supported for signalled QoS rules", free "online" .flagValue "whether online charging applies to the PDU session",
    free "offline" .flagValue "whether offline charging applies to the PDU session", free "chargingcharacteristics" words "the charging characteristics of the PDU session",
    free "3gppPsDataOffStatus" .flagValue "whether the UE activated 3GPP PS Data Off", free "refQosIndication" .flagValue "whether the UE supports reflective QoS", need "sliceInfo" (one "Snssai") "the S-NSSAI of the PDU session",
    free "altSliceInfo" (one "Snssai") "the alternative S-NSSAI", free "qosFlowUsage" (one "QosFlowUsage") "what the default QoS flow is used for", free "servNfId" (one "ServingNfIdentity") "the network function that serves the UE",
    { name := "suppFeat", form := one "SupportedFeatures", says := "the features that the SMF supports", barred := [("features have to be negotiated", false)] },
    free "traceReq" (one "TraceData") "the trace control and configuration parameters", free "smfId" (one "NfInstanceId") "the identity of the SMF instance", free "recoveryTime" (one "DateTime") "when the SMF recovered",
    free "maPduInd" (one "MaPduIndication") "whether the UE asked for an MA PDU session or allows an upgrade to one", free "atsssCapab" (one "AtsssCapability") "the ATSSS capability of the MA PDU session",
    free "atsssCapabs" (many "AtsssCapabilityExt") "the ATSSS capabilities of the MA PDU session", free "ipv4FrameRouteList" (many "Ipv4AddrMask") "the IPv4 framed routes",
    free "ipv6FrameRouteList" (many "Ipv6Prefix") "the IPv6 framed routes", free "satBackhaulCategory" (one "SatelliteBackhaulCategory") "the kind of satellite backhaul of the PDU session, or that there is none",
    free "pcfUeInfo" (one "PcfUeCallbackInfo") "the callback URI, and the binding information, of the PCF for the UE", free "pvsInfo" (many "ServerAddressingInfo") "the provisioning servers of the SNPN",
    free "onboardInd" .flagValue "whether the PDU session serves UE onboarding", free "nwdafDatas" (many "NwdafData") "the NWDAF instances that the SMF uses, each with its analytics",
    free "urspEnfInfo" (one "UrspEnforcementInfo") "the report of the UE on the enforcement of URSP rules", cond "sscMode" (one "SscMode") "the SSC mode of the PDU session" [[has "urspEnfInfo"]],
    { name := "ueReqDnn", form := one "Dnn", says := "the DNN that the UE asked for", optional := true, needed := [[has "urspEnfInfo", "the SMF knows the DNN that the UE asked for, and it is not the selected one"]] },
    { name := "ueReqPduSessionType", form := one "PduSessionType", says := "the PDU session type that the UE asked for", optional := true, needed := [[has "urspEnfInfo", "the SMF knows the PDU session type that the UE asked for, and it is not the selected one"]] },
    free "hrsboInd" .flagValue "whether HR-SBO is supported", free "locOffloadInd" .flagValue "whether offloading via an I-SMF is allowed",
    { name := "uePolFailReport", form := one "UePolicyTransferFailureCause", says := "why a UE policy container could not be delivered", optional := true, barred := [(withEpc, false)] },
    { name := "urspProvSuppInd", form := .flagValue, says := "whether URSP provisioning in EPS is supported", optional := true, barred := [(withEpc, false)] },
    free "mpxMediaInd" .flagValue "whether the UE supports the identification of multiplexed (S)RTP media", free "trafficDescriptors" (many "DddTrafficDescriptor") "the traffic descriptors"], []⟩,
  ⟨"SmPolicyUpdateContextData", "5.6.2.19", [
    { name := "repPolicyCtrlReqTriggers", form := many "PolicyControlRequestTrigger", says := "the policy control request triggers that are met", needed := [["a policy control request trigger is met"]], barred := [("a policy control request trigger is met", false)] },
    free "accNetChIds" (many "AccNetChId") "the access network charging identities of the whole session or, with EPS interworking, of PCC rules or of the whole session",
    free "accessType" (one "AccessType") "the access type on which the UE camps", free "ratType" (one "RatType") "the RAT type on which the UE camps",
    free "addAccessInfo" (one "AdditionalAccessInfo") "the access type and RAT type added to the MA PDU session", free "relAccessInfo" (one "AdditionalAccessInfo") "the access type and RAT type released from the MA PDU session",
    free "servingNetwork" (one "PlmnIdNid") "the network that serves the UE, with the NID for an SNPN", free "userLocationInfo" (one "UserLocation") "where the UE camps",
    free "ueTimeZone" (one "TimeZone") "the time zone where the UE camps", free "ipv4Address" (one "Ipv4Addr") "the IPv4 address of the UE", free "ipDomain" words "the identity of the IPv4 address domain",
    free "relIpv4Address" (one "Ipv4Addr") "the released IPv4 address", free "ipv6AddressPrefix" (one "Ipv6Prefix") "the IPv6 prefix of the UE", free "relIpv6AddressPrefix" (one "Ipv6Prefix") "the released IPv6 prefix",
    free "relUeMac" (one "MacAddr48") "the released MAC address", free "ueMac" (one "MacAddr48") "the MAC address of the UE",
    free "subsSessAmbr" (one "Ambr") "the session AMBR of the subscription, or the one that the DN-AAA server authorized", free "authProfIndex" words "the index of the authorization profile of the DN-AAA server",
    free "subsDefQos" (one "SubscribedDefaultQos") "the default QoS of the subscription", free "vplmnQos" (one "VplmnQos") "the QoS limits of the VPLMN", free "vplmnQosNotApp" .flagValue "whether the QoS limits of the VPLMN do not apply",
    { name := "numOfPackFilter", form := .whole none none, says := "how many packet filters are supported for signalled QoS rules", optional := true, barred := [(withEpc, false)] },
    free "accuUsageReports" (many "AccuUsageReport") "the accumulated usage", free "3gppPsDataOffStatus" .flagValue "whether the UE activated 3GPP PS Data Off",
    free "appDetectionInfos" (many "AppDetectionInfo") "the applications whose traffic started or stopped", free "ruleReports" (many "RuleReport") "the PCC rules that failed",
    free "sessRuleReports" (many "SessionRuleReport") "the session rules that failed", free "qncReports" (many "QosNotificationControlInfo") "whether the QoS targets are guaranteed",
    cond "qosMonReports" (many "QosMonitoringReport") "the packet delays that were measured" [[lists "QOS_MONITORING" "repPolicyCtrlReqTriggers", "measurements of the packet delay are available"]],
    cond "qosMonDatRateReps" (many "QosMonitoringReport") "the data rates that were measured" [[lists "QOS_MONITORING" "repPolicyCtrlReqTriggers", "measurements of the data rate are available"]],
    cond "qosMonCongReps" (many "QosMonitoringReport") "the congestion that was measured" [[lists "QOS_MONITORING" "repPolicyCtrlReqTriggers", "measurements of the congestion are available"]],
    free "userLocationInfoTime" (one "DateTime") "when the UE was last known to be in its 3GPP location", free "repPraInfos" (.mapFrom words (one "PresenceInfo")) "the changes of presence in reporting areas",
    free "ueInitResReq" (one "UeInitiatedResourceRequest") "the QoS handling that the UE asks for", free "refQosIndication" .flagValue "whether the UE supports reflective QoS",
    free "qosFlowUsage" (one "QosFlowUsage") "what the default QoS flow is used for", free "creditManageStatus" (one "CreditManagementStatus") "why the credit management of the session failed",
    free "servNfId" (one "ServingNfIdentity") "the network function that serves the UE", cond "traceReq" (one "TraceData") "the complete trace data" [["a trace has to be activated, modified or deactivated"]],
    free "addIpv6AddrPrefixes" (one "Ipv6Prefix") "an additional IPv6 prefix of the UE", free "addRelIpv6AddrPrefixes" (one "Ipv6Prefix") "an additional released IPv6 prefix",
    free "multiIpv6Prefixes" (many "Ipv6Prefix") "the IPv6 prefixes of the UE", free "multiRelIpv6Prefixes" (many "Ipv6Prefix") "the released IPv6 prefixes", free "tsnBridgeInfo" (one "TsnBridgeInfo") "the TSC user plane node",
    free "tsnBridgeManCont" (one "BridgeManagementContainer") "the management information of the TSC user plane node",
    { name := "tsnPortManContDstt", form := one "PortManagementContainer", says := "the management information of the DS-TT port", optional := true, barred := [("the DS-TT functionality is used", false)] },
    { name := "tsnPortManContNwtts", form := many "PortManagementContainer", says := "the management information of NW-TT ports", optional := true, barred := [("the NW-TT functionality is used", false)] },
    free "tscNotifUri" (one "Uri") "where the TSCTSF or TSN AF receives the TSC management information", free "tscNotifCorreId" words "the correlation identity of the notifications of TSC management information",
    { name := "maPduInd", form := one "MaPduIndication", says := "whether the UE asked for an MA PDU session or allows an upgrade to one", optional := true, barred := [(withEpc, false)] },
    { name := "atsssCapab", form := one "AtsssCapability", says := "the ATSSS capability of the MA PDU session", optional := true, barred := [(withEpc, false)] },
    free "atsssCapabs" (many "AtsssCapabilityExt") "the ATSSS capabilities of the MA PDU session", free "mulAddrInfos" (many "IpMulticastAddressInfo") "the IP multicast addresses",
    free "policyDecFailureReports" (many "PolicyDecisionFailureCode") "the kinds of policy decisions and condition data that failed", free "invalidPolicyDecs" (many "InvalidParam") "the invalid parameters of the decisions that failed",
    free "trafficDescriptors" (many "DddTrafficDescriptor") "the traffic descriptors", free "typesOfNotif" (many "DlDataDeliveryStatus") "the delivery statuses to notify",
    free "pccRuleId" words "the PCC rule that detects the traffic of the event", free "interGrpIds" (many "GroupId") "the internal groups of the UE",
    free "satBackhaulCategory" (one "SatelliteBackhaulCategory") "the kind of satellite backhaul of the PDU session, or that there is none",
    free "pcfUeInfo" (one "PcfUeCallbackInfo") "the callback URI, and the binding information, of the PCF for the UE", free "nwdafDatas" (orNull (many "NwdafData")) "the NWDAF instances that the SMF uses, each with its analytics",
    { name := "anGwStatus", form := .flagValue, says := "whether the access network gateway failed", optional := true, barred := [(withEpc, false)] },
    { name := "uePolCont", form := one "UePolicyContainer", says := "the policy container that the UE sent", barred := [(withEpc, false)] },
    { name := "uePolFailReport", form := one "UePolicyTransferFailureCause", says := "why a UE policy container could not be delivered", barred := [(withEpc, false)] },
    free "urspEnfInfo" (one "UrspEnforcementInfo") "the report of the UE on the enforcement of URSP rules", offer "sscMode" (one "SscMode") "the SSC mode of the PDU session" [[has "urspEnfInfo"]],
    offer "ueReqDnn" (one "Dnn") "the DNN that the UE asked for" [[has "urspEnfInfo"]], offer "ueReqPduSessionType" (one "PduSessionType") "the PDU session type that the UE asked for" [[has "urspEnfInfo"]],
    free "l4sReports" (many "L4sSupportInfo") "whether ECN marking for L4S is available", free "altSliceInfo" (one "Snssai") "the alternative S-NSSAI",
    free "batOffsetInfo" (one "BatOffsetInfoPcc") "the offset of the burst arrival time, and the adjusted periodicity if there is one", free "hrsboInd" .flagValue "whether HR-SBO is supported",
    { name := "ueReachStatus", form := one "UeReachabilityStatus", says := "whether the UE is reachable", optional := true, barred := [(lists "UE_REACH_STATUS_CH" "repPolicyCtrlReqTriggers", false)] },
    offer "retryAfter" (one "Uinteger") "for how many seconds the UE is expected to be unreachable" [[gives "UNREACHABLE" "ueReachStatus"]],
    { name := "qosMonCapRepos", form := .mapFrom words (one "CapabilityReport"), says := "which QoS monitoring capabilities are supported", optional := true, barred := [(lists "QOS_MON_CAP_REPO" "repPolicyCtrlReqTriggers", false)] },
    cond "n3gDevInfos" (.mapFrom words (one "Non3gppDeviceInfo")) "the devices behind the UE that are not of 3GPP" [[lists "N3G_DEV_INFO" "repPolicyCtrlReqTriggers"]], free "servSatId" (one "SatelliteId") "the satellite that serves the UE"], []⟩,
  ⟨"SmPolicyDeleteData", "5.6.2.15", [
    free "userLocationInfo" (one "UserLocation") "where the UE camps", free "ueTimeZone" (one "TimeZone") "the time zone where the UE camps",
    free "userLocationInfoTime" (one "DateTime") "when the UE was last known to be in its 3GPP location", free "servingNetwork" (one "PlmnIdNid") "the network that serves the UE, with the NID for an SNPN",
    free "ranNasRelCauses" (many "RanNasRelCause") "the release causes of the RAN and the NAS", free "accuUsageReports" (many "AccuUsageReport") "the accumulated usage",
    free "pduSessRelCause" (one "PduSessionRelCause") "why the PDU session is released", free "servSatId" (one "SatelliteId") "the satellite that serves the UE"], []⟩,
  ⟨"UeCampingRep", "5.6.2.26", [
    cond "accessType" (one "AccessType") "the access type on which the UE camps" [[provisioned "AC_TY_CH"]], cond "ratType" (one "RatType") "the RAT type on which the UE camps" [[provisioned "RAT_TY_CH"], [provisioned "AC_TY_CH"]],
    cond "servNfId" (one "ServingNfIdentity") "the network function that serves the UE" [[provisioned "SCNN_CH"]],
    cond "servingNetwork" (one "PlmnIdNid") "the network that serves the UE, with the NID for an SNPN" [[provisioned "PLMN_CH"]],
    cond "userLocationInfo" (one "UserLocation") "where the UE camps" [[provisioned "SAREA_CH"], [provisioned "SCELL_CH"], [provisioned "USER_LOCATION_CH"]],
    cond "ueTimeZone" (one "TimeZone") "the time zone where the UE camps" [[provisioned "UE_TZ_CH"]], free "netLocAccSupp" (one "NetLocAccessSupport") "that the access network cannot report what was asked",
    cond "satBackhaulCategory" (one "SatelliteBackhaulCategory") "the kind of satellite backhaul of the PDU session, or that there is none" [[provisioned "SAT_CATEGORY_CHG"]],
    cond "urspEnfInfo" (one "UrspEnforcementInfo") "the report of the UE on the enforcement of URSP rules" [[provisioned "URSP_ENFORCEMENT_INFO"]], offer "sscMode" (one "SscMode") "the SSC mode of the PDU session" [[has "urspEnfInfo"]],
    offer "ueReqDnn" (one "Dnn") "the DNN that the UE asked for" [[has "urspEnfInfo"]], offer "ueReqPduSessionType" (one "PduSessionType") "the PDU session type that the UE asked for" [[has "urspEnfInfo"]],
    free "sessionRecovStatus" (one "PcSessionRecoveryStatus") "whether the session is being restored"], []⟩,
  ⟨"AdditionalAccessInfo", "5.6.2.43", [
    need "accessType" (one "AccessType") "the access type on which the UE camps", free "ratType" (one "RatType") "the RAT type on which the UE camps"], []⟩,
  ⟨"ServingNfIdentity", "5.6.2.38", [
    free "servNfInstId" (one "NfInstanceId") "the identity of the AMF instance", free "guami" (one "Guami") "the GUAMI of the AMF",
    { name := "anGwAddr", form := one "AnGwAddress", says := "the address of the S-GW or of the ePDG", optional := true, barred := [(withEpc, false)] },
    { name := "sgsnAddr", form := one "SgsnAddress", says := "the address of the SGSN", optional := true, barred := [(withEpc, false)] }], []⟩,
  ⟨"SgsnAddress", "5.6.2.50", [
    { name := "sgsnIpv4Addr", form := one "Ipv4Addr", says := "the IPv4 address of the SGSN", optional := true, needed := [["the IPv4 address of the node is available"]] },
    { name := "sgsnIpv6Addr", form := one "Ipv6Addr", says := "the IPv6 address of the SGSN", optional := true, needed := [["the IPv6 address of the node is available"]] }], []⟩,
  ⟨"AccNetChId", "5.6.2.23", [
    cond "accNetChaIdValue" (one "ChargingId") "the charging identity as a number" [["the charging identity is in the range of Uint32"]],
    { name := "accNetChargId", form := words, says := "the charging identity as a text", needed := [[feature "AccNetChargId_String", notSo "the charging identity is in the range of Uint32"]], barred := [("the charging identity is in the range of Uint32", true)] },
    { name := "refPccRuleIds", form := .listFrom 1 none words, says := "the PCC rules to which the charging identity belongs", optional := true, barred := [(withEpc, false)] },
    free "sessionChScope" .flagValue "whether the charging identity applies to the whole session"], []⟩,
  ⟨"AccNetChargingAddress", "5.6.2.35", [
    { name := "anChargIpv4Addr", form := one "Ipv4Addr", says := "the IPv4 address of the node that charges", optional := true, needed := [["the IPv4 address of the node is available"]] },
    { name := "anChargIpv6Addr", form := one "Ipv6Addr", says := "the IPv6 address of the node that charges", optional := true, needed := [["the IPv6 address of the node is available"]] }], []⟩,
  ⟨"NwdafData", "5.6.2.53", [
    need "nwdafInstanceId" (one "NfInstanceId") "the identity of the NWDAF instance", free "nwdafEvents" (many "NwdafEvent") "the analytics that the SMF uses"], []⟩,
  ⟨"Non3gppDeviceInfo", "5.6.2.63", [
    need "n3gDevId" words "the identity of the device", need "n3gDevAddr" (one "UserPlaneAddress") "the user plane address of the device"], []⟩,
  ⟨"UserPlaneAddress", "5.6.2.64", [
    loose "ipv4Addr" (one "Ipv4Addr") "the IPv4 address", offer "ipv4PortRanges" (many "PortRange") "the ports of the IPv4 address" [[has "ipv4Addr"]], loose "ipv6Addr" (one "Ipv6Addr") "the IPv6 address",
    loose "ipv6Prefix" (one "Ipv6Prefix") "the IPv6 prefix", offer "ipv6PortRanges" (many "PortRange") "the ports of the IPv6 address" [[has "ipv6Addr"], [has "ipv6Prefix"]], loose "macAddr" (one "MacAddr48") "the MAC address",
    offer "vlanTag" words "the VLAN tag" [[has "macAddr"]]], []⟩,
  ⟨"PortRange", "5.6.2.65", [
    need "startPort" (one "Uinteger") "the first port", need "endPort" (one "Uinteger") "the last port"], []⟩,
  ⟨"IpMulticastAddressInfo", "5.6.2.46", [
    offer "srcIpv4Addr" (one "Ipv4Addr") "the IPv4 source of the multicast flow" [[has "ipv4MulAddr"]], free "ipv4MulAddr" (one "Ipv4Addr") "the IPv4 multicast address of the flow",
    offer "srcIpv6Addr" (one "Ipv6Addr") "the IPv6 source of the multicast flow" [[has "ipv6MulAddr"]], free "ipv6MulAddr" (one "Ipv6Addr") "the IPv6 multicast address of the flow"], []⟩,
  ⟨"TsnBridgeInfo", "5.6.2.41", [
    free "bridgeId" (one "Uint64") "the identity of the TSC user plane node",
    { name := "dsttAddr", form := one "MacAddr48", says := "the MAC address of the DS-TT", optional := true, barred := [("the DS-TT functionality is used", false)] },
    free "dsttPortNum" (one "TsnPortNumber") "the port allocated to the PDU session",
    { name := "dsttResidTime", form := one "Uinteger", says := "the residence time in the UE and the DS-TT", optional := true, barred := [("the DS-TT functionality is used", false)] },
    free "mtuIpv4" (.whole (some 68) (some 65535)) "the largest IPv4 packet of the interface", free "mtuIpv6" (.whole (some 1280) (some 4294967295)) "the largest IPv6 packet of the interface"], []⟩,
  ⟨"PortManagementContainer", "5.6.2.45", [
    need "portManCont" (one "Bytes") "the management information of the port", need "portNum" (one "TsnPortNumber") "the number of the port"], []⟩,
  ⟨"BridgeManagementContainer", "5.6.2.47", [
    need "bridgeManCont" (one "Bytes") "the management service message of the user plane node"], []⟩,
  ⟨"UeInitiatedResourceRequest", "5.6.2.29", [
    free "pccRuleId" words "the PCC rule that the UE wants to modify or delete", need "ruleOp" (one "RuleOperation") "what is asked for the PCC rule", need "packFiltInfo" (many "PacketFilterInfo") "the packet filters",
    free "precedence" (.whole none none) "the place that the UE asks for the PCC rule in the order of the rules", free "reqQos" (one "RequestedQos") "the QoS that the UE asks for"], []⟩,
  ⟨"PacketFilterInfo", "5.6.2.30", [
    free "packFiltId" words "the identity of the packet filter", free "packFiltCont" (one "PacketFilterContent") "the content of the packet filter",
    free "tosTrafficClass" (.such (upperHex 4)) "the type of service or traffic class and its mask", free "spi" (.such (upperHex 8)) "the security parameter index", free "flowLabel" (.such (upperHex 6)) "the IPv6 flow label",
    free "flowDirection" (one "FlowDirection") "the directions for which the filter applies"], []⟩,
  ⟨"RequestedQos", "5.6.2.31", [
    need "5qi" (one "5Qi") "the 5QI that the UE asks for", free "gbrUl" (one "BitRate") "the guaranteed uplink bit rate that the UE asks for", free "gbrDl" (one "BitRate") "the guaranteed downlink bit rate that the UE asks for"], []⟩]

end FiveG.SmPolicy
