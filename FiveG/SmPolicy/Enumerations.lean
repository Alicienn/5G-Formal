import FiveG.SmPolicy.Conditions

/-! The enumerations of the session policy control service, each value with what it means, in our words (29.512 5.6.3). -/
namespace FiveG.SmPolicy
open FiveG.CommonData

/-- The enumerations of the reports and requests of the SMF. `RequestedRuleDataType` stands here too: its values name what the SMF reports. -/
def reportEnumerations : List CommonEnumeration := [
  ⟨"PolicyControlRequestTrigger", "5.6.3.6", [
    ("PLMN_CH", "the serving network changed"), ("RES_MO_RE", "the UE asked for a modification of resources"), ("AC_TY_CH", "the access type changed, or an access of the MA PDU session was added or removed"),
    ("UE_IP_CH", "an IP address of the UE was allocated or released"), ("UE_MAC_CH", "a MAC address of the UE was detected, or is not used any more"), ("AN_CH_COR", "the access network charging identity is there"),
    ("US_RE", "usage has to be reported, because of a threshold or for another reason"), ("APP_STA", "the traffic of an application started"), ("APP_STO", "the traffic of an application stopped"),
    ("AN_INFO", "access network information is there"), ("CM_SES_FAIL", "the credit management of the session failed"), ("PS_DA_OFF", "the status of 3GPP PS Data Off changed"), ("DEF_QOS_CH", "the default QoS changed"),
    ("SE_AMBR_CH", "the session AMBR changed"), ("QOS_NOTIF", "the QoS targets of a flow cannot be guaranteed any more, or can again"), ("NO_CREDIT", "there is no credit any more"), ("REALLO_OF_CREDIT", "there is credit again"),
    ("PRA_CH", "the presence of the UE in a reporting area changed"), ("SAREA_CH", "the serving area changed"), ("SCNN_CH", "the serving core network node changed"), ("RE_TIMEOUT", "the PCC rules have to be validated again"),
    ("RES_RELEASE", "the release of resources had an outcome"), ("SUCC_RES_ALLO", "resources were allocated"), ("RAT_TY_CH", "the RAT type changed"), ("REF_QOS_IND_CH", "the reflective QoS indication changed"),
    ("NUM_OF_PACKET_FILTER", "the number of supported packet filters is there"), ("UE_STATUS_RESUME", "the UE is not suspended any more"), ("UE_TZ_CH", "the time zone of the UE changed"),
    ("AUTH_PROF_CH", "the index of the authorization profile changed"), ("TSN_BRIDGE_INFO", "there is information on the TSC user plane node or its ports"), ("QOS_MONITORING", "there are results of QoS monitoring"),
    ("QOS_MON_CAP_REPO", "the support of QoS monitoring changed"), ("SCELL_CH", "the serving cell changed"), ("USER_LOCATION_CH", "the serving area or the serving cell changed"), ("EPS_FALLBACK", "a fallback to EPS took place"),
    ("MA_PDU", "the UE asked for an MA PDU session"), ("5G_RG_JOIN", "the 5G-RG joined a multicast group"), ("5G_RG_LEAVE", "the 5G-RG left a multicast group"),
    ("DDN_FAILURE", "a subscription to failures of downlink data notification was received"), ("DDN_DELIVERY_STATUS", "a subscription to the delivery status of downlink data was received"),
    ("GROUP_ID_LIST_CHG", "the internal groups of the UE changed"), ("DDN_FAILURE_CANCELLATION", "the subscription to failures of downlink data notification was cancelled"),
    ("DDN_DELIVERY_STATUS_CANCELLATION", "the subscription to the delivery status of downlink data was cancelled"), ("VPLMN_QOS_CH", "the QoS limits of the VPLMN changed, or apply now, or do not apply any more"),
    ("SUCC_QOS_UPDATE", "the QoS was updated for MPS"), ("SAT_CATEGORY_CHG", "the kind of satellite backhaul changed"), ("PCF_UE_NOTIF_IND", "the PCF for the UE wants notifications, or no more, or has another binding"),
    ("NWDAF_DATA_CHG", "the NWDAF instances of the session, or their analytics, changed"), ("UE_POL_CONT_IND", "a UE policy container, or the report that one was not delivered, was received"),
    ("URSP_ENFORCEMENT_INFO", "the UE reported the enforcement of URSP rules"), ("HR_SBO_IND_CHG", "the support of HR-SBO changed"), ("L4S_SUPP", "ECN marking for L4S is not available any more, or is again"),
    ("NET_SLICE_REPL", "the network slice was replaced"), ("BAT_OFFSET_INFO", "there is an offset of the burst arrival time"), ("UE_REACH_STATUS_CH", "the UE became reachable or unreachable"),
    ("N3G_DEV_INFO", "there is information on a device behind the UE")]⟩,
  ⟨"RequestedRuleDataType", "5.6.3.7", [
    ("CH_ID", "the charging identity is asked for"), ("MS_TIME_ZONE", "the time zone of the UE is asked for"), ("USER_LOC_INFO", "the location of the UE is asked for"),
    ("RES_RELEASE", "the outcome of the release of resources is asked for"), ("SUCC_RES_ALLO", "the allocation of resources is asked for"), ("EPS_FALLBACK", "the rejection of the QoS flow for a fallback to EPS is asked for"),
    ("UE_SAT_INFO", "the satellite that serves the UE is asked for")]⟩,
  ⟨"RuleStatus", "5.6.3.8", [
    ("ACTIVE", "the rules are installed or activated"), ("INACTIVE", "the rules are removed or not active")]⟩,
  ⟨"FailureCode", "5.6.3.9", [
    ("UNK_RULE_ID", "the SMF does not know the predefined PCC rule"), ("RA_GR_ERR", "the rating group of the charging decision is unknown or invalid"),
    ("SER_ID_ERR", "the service identifier of the charging decision is unknown, invalid or not applicable"), ("NF_MAL", "the SMF or the UPF does not work properly"), ("RES_LIM", "the resources of the SMF or the UPF are limited"),
    ("MAX_NR_QoS_FLOW", "the PDU session has as many QoS flows as it can have"), ("MISS_FLOW_INFO", "the first installation of the PCC rule gives neither flowInfos nor appId"),
    ("RES_ALLO_FAIL", "the QoS flow could not be established or modified, or was released"), ("UNSUCC_QOS_VAL", "the QoS is not valid, or the guaranteed bandwidth is above the largest one"),
    ("INCOR_FLOW_INFO", "the network does not support the flow information"), ("PS_TO_CS_HAN", "there was a handover from PS to CS"), ("APP_ID_ERR", "the application identifier is unknown, invalid or not applicable"),
    ("NO_QOS_FLOW_BOUND", "the SMF finds no QoS flow for the PCC rule"), ("FILTER_RES", "the flow information breaks a restriction of 29.212 5.4.2"), ("MISS_REDI_SER_ADDR", "no valid redirect address is given or configured"),
    ("UE_TEMPORARILY_UNAVAILABLE", "the SMF was told that the UE is not reachable"), ("CM_END_USER_SER_DENIED", "the charging system denied the service because of restrictions or of limits of the user"),
    ("CM_CREDIT_CON_NOT_APP", "the service needs no more credit control"), ("CM_AUTH_REJ", "the charging system denied the service to end it"), ("CM_USER_UNK", "the charging system does not find the user"),
    ("CM_RAT_FAILED", "the charging system cannot rate the request"), ("UE_STA_SUSP", "the UE is suspended"), ("UNKNOWN_REF_ID", "the SMF does not know a decision or a condition to which the rule refers"),
    ("INCORRECT_COND_DATA", "the condition data of the rule are wrong"), ("REF_ID_COLLISION", "a decision is referred to by a PCC rule and by a session rule"),
    ("TRAFFIC_STEERING_ERROR", "the steering to the N6-LAN or 5G-LAN failed, or its policy is not valid"), ("DNAI_STEERING_ERROR", "the steering to the DNAI failed, or its route is not valid"),
    ("AN_GW_FAILE", "the access network gateway failed"), ("MAX_NR_PACKET_FILTERS_EXCEEDED", "the PDU session has as many packet filters as it can have"),
    ("PACKET_FILTER_TFT_ALLOCATION_EXCEEDED", "the bearer in EPC had no room for the TFT packet filters of the rule"), ("MUTE_CHG_NOT_ALLOWED", "the muting of the application reports cannot be changed")]⟩,
  ⟨"RuleOperation", "5.6.3.11", [
    ("CREATE_PCC_RULE", "a PCC rule has to be created"), ("DELETE_PCC_RULE", "a PCC rule has to be deleted"), ("MODIFY_PCC_RULE_AND_ADD_PACKET_FILTERS", "packet filters have to be added to the PCC rule"),
    ("MODIFY_ PCC_RULE_AND_REPLACE_PACKET_FILTERS", "packet filters of the PCC rule have to be replaced"), ("MODIFY_ PCC_RULE_AND_DELETE_PACKET_FILTERS", "packet filters of the PCC rule have to be deleted"),
    ("MODIFY_PCC_RULE_WITHOUT_MODIFY_PACKET_FILTERS", "the QoS of the PCC rule has to be modified")]⟩,
  ⟨"FailureCause", "5.6.3.14", [
    ("PCC_RULE_EVENT", "some PCC rules cannot be installed or activated, and the request should not be tried again"), ("PCC_QOS_FLOW_EVENT", "some PCC rules cannot be enforced or modified now, and a later request may succeed"),
    ("RULE_PERMANENT_ERROR", "some PCC or session rules cannot be installed or activated, and the request should not be tried again"),
    ("RULE_TEMPORARY_ERROR", "some PCC or session rules cannot be enforced or modified now, and a later request may succeed"), ("POL_DEC_ERROR", "some policy decisions cannot be provisioned")]⟩,
  ⟨"CreditManagementStatus", "5.6.3.16", [
    ("END_USER_SER_DENIED", "the charging system denied the service because of restrictions or of limits of the user"), ("CREDIT_CTRL_NOT_APP", "the service needs no more credit control"),
    ("AUTH_REJECTED", "the charging system denied the service to end it"), ("USER_UNKNOWN", "the charging system does not find the user"), ("RATING_FAILED", "the charging system cannot rate the request")]⟩,
  ⟨"SessionRuleFailureCode", "5.6.3.17", [
    ("NF_MAL", "the SMF or the UPF does not work properly"), ("RES_LIM", "the resources of the SMF or the UPF are limited"),
    ("SESSION_RESOURCE_ALLOCATION_FAILURE", "the UE, the RAN or the AMF could not allocate the resources of the session"), ("UNSUCC_QOS_VAL", "the QoS is not valid"),
    ("INCORRECT_UM", "the session rules do not all have the same usage monitoring decision"), ("UE_STA_SUSP", "the UE is suspended"), ("UNKNOWN_REF_ID", "the SMF does not know a decision or a condition to which the rule refers"),
    ("INCORRECT_COND_DATA", "the condition data of the rule are wrong"), ("REF_ID_COLLISION", "a decision is referred to by a PCC rule and by a session rule"), ("AN_GW_FAILED", "the access network gateway failed"),
    ("DEFAULT_QOS_MODIFICATION_FAILURE", "the modification of the default QoS failed"), ("SESSION_AMBR_MODIFICATION_FAILURE", "the modification of the session AMBR failed")]⟩,
  ⟨"PduSessionRelCause", "5.6.3.24", [
    ("PS_TO_CS_HO", "the session ends because of a handover from PS to CS"), ("RULE_ERROR", "the session ends because a session rule could not be modified")]⟩,
  ⟨"MaPduIndication", "5.6.3.25", [
    ("MA_PDU_REQUEST", "the UE asked for an MA PDU session, which the subscription authorizes"),
    ("MA_PDU_NETWORK_UPGRADE_ALLOWED", "the UE asked for a session over one access and allows the upgrade to an MA PDU session, which the subscription authorizes")]⟩,
  ⟨"AtsssCapability", "5.6.3.26", [
    ("ATSSS_LL", "ATSSS-LL with any mode"), ("MPTCP_ATSSS_LL", "MPTCP with any mode, and ATSSS-LL with any mode"),
    ("MPTCP_ATSSS_LL_WITH_ASMODE_UL", "MPTCP with any mode, and ATSSS-LL with any mode in downlink and active-standby in uplink"),
    ("MPTCP_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL", "MPTCP with any mode, and ATSSS-LL with any mode but smallest delay in downlink and active-standby in uplink"),
    ("MPTCP_ATSSS_LL_WITH_ASMODE_DLUL", "MPTCP with any mode, and ATSSS-LL with active-standby in both directions"), ("MPQUIC_ATSSS_LL", "MPQUIC-UDP with any mode, and ATSSS-LL with any mode"),
    ("MPQUIC_ATSSS_LL_WITH_ASMODE_UL", "MPQUIC-UDP with any mode, and ATSSS-LL with any mode in downlink and active-standby in uplink"),
    ("MPQUIC_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL", "MPQUIC-UDP with any mode, and ATSSS-LL with any mode but smallest delay in downlink and active-standby in uplink"),
    ("MPQUIC_ATSSS_LL_WITH_ASMODE_DLUL", "MPQUIC-UDP with any mode, and ATSSS-LL with active-standby in both directions"), ("MPTCP_MPQUIC_ATSSS_LL", "MPTCP and MPQUIC-UDP with any mode, and ATSSS-LL with any mode"),
    ("MPTCP_MPQUIC_ATSSS_LL_WITH_ASMODE_UL", "MPTCP and MPQUIC-UDP with any mode, and ATSSS-LL with any mode in downlink and active-standby in uplink"),
    ("MPTCP_MPQUIC_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL", "MPTCP and MPQUIC-UDP with any mode, and ATSSS-LL with any mode but smallest delay in downlink and active-standby in uplink"),
    ("MPTCP_MPQUIC_ATSSS_LL_WITH_ASMODE_DLUL", "MPTCP and MPQUIC-UDP with any mode, and ATSSS-LL with active-standby in both directions")]⟩,
  ⟨"NetLocAccessSupport", "5.6.3.27", [
    ("ANR_NOT_SUPPORTED", "the access network cannot report access network information"), ("TZR_NOT_SUPPORTED", "the access network cannot report the time zone of the UE"),
    ("LOC_NOT_SUPPORTED", "the access network cannot report the location of the UE"), ("UE_SAT_NOT_SUPPORTED", "the access network cannot report the satellite of the UE")]⟩,
  ⟨"PolicyDecisionFailureCode", "5.6.3.28", [
    ("TRA_CTRL_DECS_ERR", "a traffic control decision failed"), ("QOS_DECS_ERR", "a QoS decision failed"), ("CHG_DECS_ERR", "a charging decision failed"), ("USA_MON_DECS_ERR", "a usage monitoring decision failed"),
    ("QOS_MON_DECS_ERR", "a QoS monitoring decision failed"), ("CON_DATA_ERR", "condition data failed"), ("POLICY_PARAM_ERR", "a policy parameter is wrong, incomplete or inconsistent")]⟩,
  ⟨"UeReachabilityStatus", "5.6.3.35", [
    ("REACHABLE", "the UE is reachable"), ("UNREACHABLE", "the UE is not reachable")]⟩,
  ⟨"AtsssCapabilityExt", "5.6.3.36", [
    ("MPTCP", "MPTCP is supported"), ("MPQUIC_UDP", "MPQUIC-UDP is supported"), ("MPQUIC_IP", "MPQUIC-IP is supported"), ("MPQUIC_E", "MPQUIC-E is supported"), ("ATSSS_LL", "ATSSS-LL with any mode is supported"),
    ("ATSSS_LL_WITH_ASMODE_UL", "ATSSS-LL with any mode in downlink and active-standby in uplink is supported"),
    ("ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL", "ATSSS-LL with any mode but smallest delay in downlink and active-standby in uplink is supported"), ("ATSSS_LL_WITH_ASMODE_DLUL", "ATSSS-LL with active-standby in both directions is supported")]⟩]

/-- The enumerations of the decisions of the PCF. -/
def decisionEnumerations : List CommonEnumeration := [
  ⟨"FlowDirection", "5.6.3.3", [
    ("DOWNLINK", "the filter applies to traffic towards the UE"), ("UPLINK", "the filter applies to traffic from the UE"), ("BIDIRECTIONAL", "the filter applies in both directions"),
    ("UNSPECIFIED", "the filter applies to traffic towards the UE, without a declared direction")]⟩,
  ⟨"ReportingLevel", "5.6.3.4", [
    ("SER_ID_LEVEL", "usage is reported by service and rating group"), ("RAT_GR_LEVEL", "usage is reported by rating group"), ("SPON_CON_LEVEL", "usage is reported by sponsor and rating group")]⟩,
  ⟨"MeteringMethod", "5.6.3.5", [
    ("DURATION", "the duration is measured"), ("VOLUME", "the volume is measured"), ("DURATION_VOLUME", "the duration and the volume are measured"), ("EVENT", "the events are measured")]⟩,
  ⟨"AfSigProtocol", "5.6.3.10", [
    ("NO_INFORMATION", "nothing is said of the signalling protocol"), ("SIP", "the signalling protocol is SIP")]⟩,
  ⟨"RedirectAddressType", "5.6.3.12", [
    ("IPV4_ADDR", "the address is an IPv4 address"), ("IPV6_ADDR", "the address is an IPv6 address"), ("URL", "the address is a URL"), ("SIP_URI", "the address is a SIP URI")]⟩,
  ⟨"QosFlowUsage", "5.6.3.13", [
    ("GENERAL", "nothing particular is known of the use of the QoS flow"), ("IMS_SIG", "the QoS flow carries IMS signalling only")]⟩,
  ⟨"SteeringFunctionality", "5.6.3.18", [
    ("MPTCP", "the PCF authorizes MPTCP"), ("MPQUIC", "the PCF authorizes MPQUIC-UDP"), ("ATSSS_LL", "the PCF authorizes ATSSS-LL"), ("MPQUIC_IP", "the PCF authorizes MPQUIC-IP"), ("MPQUIC_E", "the PCF authorizes MPQUIC-E")]⟩,
  ⟨"SteerModeValue", "5.6.3.19", [
    ("ACTIVE_STANDBY", "the traffic takes the active access, and the standby one when the active one is not available"), ("LOAD_BALANCING", "the traffic is split over the accesses by percentages"),
    ("SMALLEST_DELAY", "the traffic takes the access with the smallest delay"), ("PRIORITY_BASED", "the traffic takes the access of high priority until it is congested"), ("REDUNDANT", "the traffic may be duplicated on both accesses")]⟩,
  ⟨"MulticastAccessControl", "5.6.3.20", [
    ("ALLOWED", "the flow is allowed"), ("NOT_ALLOWED", "the flow is not allowed")]⟩,
  ⟨"RequestedQosMonitoringParameter", "5.6.3.21", [
    ("DOWNLINK", "the downlink packet delay is monitored"), ("UPLINK", "the uplink packet delay is monitored"), ("ROUND_TRIP", "the round trip packet delay is monitored"), ("DOWNLINK_DATA_RATE", "the downlink data rate is monitored"),
    ("UPLINK_DATA_RATE", "the uplink data rate is monitored"), ("DOWNLINK_CONGESTION", "the percentage of downlink packets to mark as congested is monitored"),
    ("UPLINK_CONGESTION", "the percentage of uplink packets to mark as congested is monitored"), ("DOWNLINK_AVAILABLE_BITRATE", "the available downlink bit rate of a GBR QoS flow is monitored"),
    ("UPLINK_AVAILABLE_BITRATE", "the available uplink bit rate of a GBR QoS flow is monitored")]⟩,
  ⟨"ReportingFrequency", "5.6.3.22", [
    ("EVENT_TRIGGERED", "a report is sent when the threshold is exceeded"), ("PERIODIC", "a report is sent periodically")]⟩,
  ⟨"SmPolicyAssociationReleaseCause", "5.6.3.23", [
    ("UNSPECIFIED", "no reason is specified"), ("UE_SUBSCRIPTION", "the subscription of the UE changed"), ("INSUFFICIENT_RES", "the PCF is overloaded"),
    ("VALIDATION_CONDITION_NOT_MET", "the validation condition of the background data transfer policy is not met"), ("REACTIVATION_REQUESTED", "the PCF cannot keep the PDU session and asks to activate it again")]⟩,
  ⟨"NotificationControlIndication", "5.6.3.29", [
    ("DDN_FAILURE", "failures of downlink data notification are notified"), ("DDD_STATUS", "the delivery status of downlink data is notified")]⟩,
  ⟨"SteerModeIndicator", "5.6.3.31", [
    ("AUTO_LOAD_BALANCE", "the UE and the UPF decide on their own how the load is distributed"), ("UE_ASSISTANCE", "the UE decides how the uplink traffic is distributed, and may tell the UPF")]⟩,
  ⟨"TrafficParameterMeas", "5.6.3.32", [
    ("DL_N6_JITTER", "the downlink N6 jitter is measured"), ("DL_PERIOD", "the time between downlink bursts is measured"), ("UL_PERIOD", "the time between uplink bursts is measured")]⟩,
  ⟨"QosMonitoringParamType", "5.6.3.33", [
    ("PACKET_DELAY", "the packet delay is monitored"), ("CONGESTION", "the congestion is monitored"), ("DATA_RATE", "the data rate is monitored"), ("AVAILABLE_BITRATE", "the available bit rate is monitored")]⟩,
  ⟨"TransportMode", "5.6.3.34", [
    ("DATAGRAM_MODE_1", "QUIC Datagram frames with sequence numbers, and packets put in order without duplicates"), ("DATAGRAM_MODE_2", "QUIC Datagram frames without sequence numbers, and packets not put in order"),
    ("STREAM_MODE", "QUIC Stream frames: reliable, with sequence numbers, and packets put in order without duplicates")]⟩]

end FiveG.SmPolicy
