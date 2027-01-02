import FiveG.Smf.Conditions
import FiveG.Amf.Enumerations

/-! The simple data types and the enumerations of the PDU session service of the SMF, each value with its meaning in our words (29.502 6.1.6.3). -/
namespace FiveG.Smf
open FiveG.CommonData

/-- The simple types of Table 6.1.6.3.2-1. The pattern of a TEID stands for the whole string, as the OpenAPI file writes it, and the bounds of the priority of a PDU session stand only in the table. -/
def sessionSimpleTypes : List (String × CommonForm) := [
  ("ProcedureTransactionId", .whole (some 0) (some 255)), ("EpsBearerId", .whole (some 0) (some 15)), ("EpsPdnCnxContainer", FiveG.Amf.elementBytes), ("EpsBearerContainer", FiveG.Amf.elementBytes), ("Teid", .such (hexIn 8 8)),
  ("EpsBearerContextStatus", .such (hexIn 4 4)), ("DrbId", .whole (some 1) (some 32)), ("AdditionalTnlNb", .whole (some 1) (some 3)), ("ForwardingBearerContainer", FiveG.Amf.elementBytes),
  ("SecondaryRatUsageDataReportContainer", FiveG.Amf.elementBytes), ("DnsServerSecurityInformation", FiveG.Amf.elementBytes), ("PduSessionPriority", .whole (some 0) (some 31)), ("ServiceLevelAaContainer", FiveG.Amf.elementBytes)]
/-- What the octets of each of these types encode: the name of the information element, and the place where it is defined. -/
def encodedSessionElements : List (String × String × String) := [
  ("EpsPdnCnxContainer", "UeEpsPdnConnection", "29.274 7.3.1 or 7.3.6"), ("EpsBearerContainer", "Bearer Context", "29.274 7.3.2"), ("ForwardingBearerContainer", "Bearer Context of the Context Acknowledge", "29.274 7.3.7"),
  ("SecondaryRatUsageDataReportContainer", "Secondary RAT Usage Data Report of the Forward Relocation Complete Acknowledge, from octet 1", "29.274 7.3.4"),
  ("DnsServerSecurityInformation", "DNS server security information with length of two octets", "24.008 10.5.6.3.1"), ("ServiceLevelAaContainer", "Service-level-AA container from octet 2, without its IEI", "24.501 9.11.2.10")]
/-- What the number or the digits of each of these types give, and the place where it is defined. -/
def numberedSessionElements : List (String × String × String) := [
  ("ProcedureTransactionId", "the procedure transaction identity", "24.007"), ("EpsBearerId", "the EPS bearer identity", "24.007 11.2.3.1.5"), ("DrbId", "the data radio bearer identity", "38.413 9.3.1.53"),
  ("AdditionalTnlNb", "which additional tunnel for multi-connectivity it is: the first, the second or the third", "29.502 6.1.6.3.2"), ("PduSessionPriority", "the priority of the PDU session, 0 for the highest", "23.501 5.22.2")]
/-- The types that the service takes from specifications other than 29.571, known here only by the kind of their value: each with the specification that defines it. -/
def sessionTypesFromElsewhere : List (String × String × CommonForm) := [
  ("EcsAddrConfigInfo", "29.503", .anyObject), ("WAgfInfo", "29.510", .anyObject), ("TngfInfo", "29.510", .anyObject), ("TwifInfo", "29.510", .anyObject),
  ("ChargingInformation", "29.512", .anyObject), ("TrafficControlData", "29.512", .anyObject), ("FlowInformation", "29.512", .anyObject), ("MultiModalId", "29.514", words),
  ("NgRanTargetId", "29.518", .anyObject), ("SbiBindingLevel", "29.518", .oneOf ["NF_INSTANCE_BINDING", "NF_SET_BINDING", "NF_SERVICE_SET_BINDING", "NF_SERVICE_INSTANCE_BINDING"]), ("IpIndex", "29.519", .whole none none),
  ("EventType", "29.564", words), ("RoamingChargingProfile", "32.291", .anyObject)]

/-- The enumerations on the state of a PDU session, on requests and on notifications. -/
def stateEnumerations : List CommonEnumeration := [
  ⟨"UpCnxState", "6.1.6.3.3", [("ACTIVATED", "there is an N3 tunnel between the access network and the UPF"), ("DEACTIVATED", "there is no N3 tunnel between the access network and the UPF"),
    ("ACTIVATING", "the N3 tunnel is being set up, and the access network has not given its F-TEID yet"), ("SUSPENDED", "the N3 tunnel between the access network and the UPF is suspended")]⟩,
  ⟨"HoState", "6.1.6.3.4", [("NONE", "no handover of the PDU session is going on"), ("PREPARING", "the handover of the PDU session is being prepared"), ("PREPARED", "the handover of the PDU session is prepared"),
    ("COMPLETED", "the handover is over"), ("CANCELLED", "the handover was given up")]⟩,
  ⟨"RequestType", "6.1.6.3.5", [("INITIAL_REQUEST", "a new PDU session is asked for"), ("EXISTING_PDU_SESSION", "the request is about a PDU session that exists"),
    ("INITIAL_EMERGENCY_REQUEST", "a new PDU session for emergency services is asked for"), ("EXISTING_EMERGENCY_PDU_SESSION", "the request is about a PDU session for emergency services that exists")]⟩,
  ⟨"RequestIndication", "6.1.6.3.6", [("UE_REQ_PDU_SES_MOD", "the UE asked to modify the PDU session"), ("UE_REQ_PDU_SES_REL", "the UE asked to release the PDU session"), ("PDU_SES_MOB", "the PDU session moves between accesses or systems"),
    ("NW_REQ_PDU_SES_AUTH", "the network asks for the authentication of the PDU session"), ("NW_REQ_PDU_SES_MOD", "the network asks to modify the PDU session"), ("NW_REQ_PDU_SES_REL", "the network asks to release the PDU session"),
    ("EBI_ASSIGNMENT_REQ", "EPS bearer identities are to be assigned or taken back"), ("REL_DUE_TO_5G_AN_REQUEST", "the access network asked to release the resources of the PDU session")]⟩,
  ⟨"NotificationCause", "6.1.6.3.7", [("QOS_FULFILLED", "the GBR QoS flow has its QoS again in both directions"), ("QOS_NOT_FULFILLED", "the GBR QoS flow does not have its QoS any more in both directions"),
    ("QOS_NOT_FULFILLED_DL", "the GBR QoS flow does not have its QoS any more in the downlink"), ("QOS_NOT_FULFILLED_UL", "the GBR QoS flow does not have its QoS any more in the uplink"),
    ("UP_SEC_FULFILLED", "the security that the policy prefers for the user plane is there again"), ("UP_SEC_NOT_FULFILLED", "the security that the policy prefers for the user plane, or requires while a handover fails, is not there")]⟩,
  ⟨"ResourceStatus", "6.1.6.3.9", [("RELEASED", "the SM context or the PDU session is released"), ("UNCHANGED", "the status of the SM context or of the PDU session stays as it was"), ("TRANSFERRED", "the SM context has to be transferred"),
    ("UPDATED", "the access type changed, or the SMF changed within its set, or the SM context of the source access goes while the PDU session stays"), ("ALT_ANCHOR_SMF", "the PDU session was established at another anchor SMF than the first one")]⟩,
  ⟨"DnnSelectionMode", "6.1.6.3.10", [("VERIFIED", "the subscription names the DNN"), ("UE_DNN_NOT_VERIFIED", "the UE gave the DNN, and only a wildcard subscription covers it"), ("NW_DNN_NOT_VERIFIED", "the network gave the DNN, and only a wildcard subscription covers it")]⟩,
  ⟨"EpsInterworkingIndication", "6.1.6.3.11", [("NONE", "the PDU session cannot move to EPS, nor to an ePDG"), ("WITH_N26", "the PDU session may move to EPS or to an ePDG, with N26"), ("WITHOUT_N26", "the PDU session may move to EPS or to an ePDG, without N26"),
    ("IWK_NON_3GPP", "the PDU session over non-3GPP access may move to EPS")]⟩,
  ⟨"MaxIntegrityProtectedDataRate", "6.1.6.3.13", [("64_KBPS", "the UE protects the integrity up to 64 kbit/s"), ("MAX_UE_RATE", "the UE protects the integrity at its full rate")]⟩,
  ⟨"MaReleaseIndication", "6.1.6.3.14", [("REL_MAPDU_OVER_3GPP", "the multi-access PDU session is released over 3GPP access"), ("REL_MAPDU_OVER_N3GPP", "the multi-access PDU session is released over non-3GPP access")]⟩,
  ⟨"SmContextType", "6.1.6.3.15", [("EPS_PDN_CONNECTION", "the PDN connection of the UE in EPS is asked for"), ("SM_CONTEXT", "the whole SM context is asked for, with its part for EPS"), ("AF_COORDINATION_INFO", "the coordination between SMF and AF is asked for")]⟩,
  ⟨"QosFlowAccessType", "6.1.6.3.18", [("3GPP", "the QoS flow belongs to 3GPP access only"), ("NON_3GPP", "the QoS flow belongs to non-3GPP access only"), ("3GPP_AND_NON_3GPP", "the QoS flow belongs to both accesses")]⟩,
  ⟨"UnavailableAccessIndication", "6.1.6.3.19", [("3GA_UNAVAILABLE", "the 3GPP access of the multi-access PDU session is not available"), ("N3GA_UNAVAILABLE", "the non-3GPP access of the multi-access PDU session is not available")]⟩,
  ⟨"PduSessionContextType", "6.1.6.3.24", [("AF_COORDINATION_INFO", "the coordination between SMF and AF is asked for")]⟩,
  ⟨"PendingUpdateInfo", "6.1.6.3.25", [("UE_LOCATION", "a new location of the UE need not be told at once"), ("TIMEZONE", "a new time zone need not be told at once"), ("ACCESS_TYPE", "a new access type need not be told at once"),
    ("RAT_TYPE", "a new RAT type need not be told at once"), ("AMF_ID", "a new serving AMF need not be told at once")]⟩,
  ⟨"EstablishmentRejectionCause", "6.1.6.3.26", [("OPERATOR_DETERMINED_BARRING", "the operator barred the establishment")]⟩,
  ⟨"UliChangeGranularity", "6.1.6.3.34", [("GNB", "the location is reported when the gNB changes"), ("TAI", "the location is reported when the tracking area changes")]⟩]

/-- Why a PDU session is changed or released.
Differs: the causes of an error, which stand in Problem Details (29.502 6.1.7.3) -/
def sessionCauses : CommonEnumeration := ⟨"Cause", "6.1.6.3.8", [
  ("REL_DUE_TO_HO", "released because of a handover"), ("EPS_FALLBACK", "a fallback to EPS for IMS voice is going on"), ("REL_DUE_TO_UP_SEC", "released because the security asked for the user plane cannot be had"),
  ("DNN_CONGESTION", "released by the congestion control for the DNN"), ("S_NSSAI_CONGESTION", "released by the congestion control for the slice"), ("REL_DUE_TO_REACTIVATION", "released so that the PDU session is activated anew"),
  ("5G_AN_NOT_RESPONDING", "the access network did not answer the network"), ("REL_DUE_TO_SLICE_NOT_AVAILABLE", "released because the slice is not available any more"),
  ("REL_DUE_TO_DUPLICATE_SESSION_ID", "released because the UE asks for a new PDU session with the same identity"), ("PDU_SESSION_STATUS_MISMATCH", "released because the UE and the AMF do not agree on the status of the PDU session"),
  ("HO_FAILURE", "the preparation of the handover failed"), ("INSUFFICIENT_UP_RESOURCES", "the user plane connection could not be activated for lack of resources"), ("PDU_SESSION_HANDED_OVER", "the PDU session went to another system or access"),
  ("PDU_SESSION_RESUMED", "the user plane connection is resumed"), ("CN_ASSISTED_RAN_PARAMETER_TUNING", "the SMF derived parameters that help the RAN"), ("ISMF_CONTEXT_TRANSFER", "the PDU session goes from the old I-SMF to the new one"),
  ("SMF_CONTEXT_TRANSFER", "the PDU session goes from the old SMF to the new one"), ("REL_DUE_TO_PS_TO_CS_HO", "released because of 5G SRVCC to UTRAN"), ("REL_DUE_TO_SUBSCRIPTION_CHANGE", "released because the subscription changed"),
  ("HO_CANCEL", "the handover is given up"), ("REL_DUE_TO_SLICE_NOT_AUTHORIZED", "released because the authorization for the slice failed or was revoked"), ("PDU_SESSION_HAND_OVER_FAILURE", "the PDU session could not go to the other access"),
  ("DDN_FAILURE_STATUS", "a failure of a downlink data notification is reported"), ("REL_DUE_TO_CP_ONLY_NOT_APPLICABLE", "released because the restriction to the control plane does not apply any more"),
  ("NOT_SUPPORTED_WITH_ISMF", "released because something asked for does not work with an I-SMF or a V-SMF"), ("CHANGED_ANCHOR_SMF", "the anchor SMF changed"), ("CHANGED_INTERMEDIATE_SMF", "the I-SMF or the V-SMF changed"),
  ("TARGET_DNAI_NOTIFICATION", "the target DNAI for the selection of an I-SMF or an SMF is told"), ("REL_DUE_TO_VPLMN_QOS_FAILURE", "released because the QoS of the home network breaks the limits of the visited one"),
  ("REL_DUE_TO_SMF_NOT_SUPPORT_PSETR", "released because the I-SMF or V-SMF failed and the anchor SMF does not support PSETR"), ("REL_DUE_TO_SNPN_SNPN_MOBILITY", "released because the PDU session cannot go on between two SNPNs"),
  ("REL_DUE_TO_NO_HR_AGREEMENT", "released because the new network has no agreement on home routing"), ("REL_DUE_TO_SNSSAI_DENIED", "released because the subscription does not have the slice"),
  ("REL_DUE_TO_DNN_DENIED", "released because the subscription does not have the DNN"), ("REL_DUE_TO_PDUTYPE_DENIED", "released because the subscription does not have the type of PDU session"),
  ("REL_DUE_TO_SSC_DENIED", "released because the subscription does not have the SSC mode"), ("REL_DUE_TO_SUBSCRIPTION_DENIED", "released because the subscription lacks something that has no cause of its own"),
  ("REL_DUE_TO_DNN_NOT_SUPPORTED", "released because the SMF does not support the DNN"), ("REL_DUE_TO_PDUTYPE_NOT_SUPPORTED", "released because the SMF does not support the type of PDU session for the DNN"),
  ("REL_DUE_TO_SSC_NOT_SUPPORTED", "released because the SMF does not support the SSC mode for the DNN"), ("REL_DUE_TO_INSUFFICIENT_RESOURCES_SLICE", "released because the slice lacks resources"),
  ("REL_DUE_TO_INSUFFICIENT_RESOURCES_SLICE_DNN", "released because the slice and the DNN lack resources"), ("REL_DUE_TO_DNN_CONGESTION", "the overload control of the SMF for the DNN keeps the PDU session from being established"),
  ("REL_DUE_TO_S_NSSAI_CONGESTION", "the overload control of the SMF for the slice keeps the PDU session from being established"), ("REL_DUE_TO_PEER_NOT_RESPONDING", "the remote peer does not answer or cannot be reached"),
  ("REL_DUE_TO_NETWORK_FAILURE", "rejected because of a problem in the network"), ("REL_DUE_TO_UPF_NOT_RESPONDING", "rejected because the UPF does not answer"),
  ("REL_DUE_TO_NO_EPS_5GS_CONTINUITY", "the PDU session cannot go on from EPS to 5GS without a break"), ("REL_DUE_TO_NOT_SUPPORTED_WITH_ISMF", "rejected because something asked for does not work with an I-SMF or a V-SMF"),
  ("REL_DUE_TO_EXCEEDED_UE_SLICE_DATA_RATE", "rejected because the PCF reports that the UE exceeds its bit rate for the slice"), ("REL_DUE_TO_EXCEEDED_SLICE_DATA_RATE", "rejected because the PCF reports that the slice exceeds its bit rate"),
  ("REL_DUE_TO_CONTEXT_NOT_FOUND", "the SMF has no context for the request"), ("REL_DUE_TO_UNSPECIFIED_REASON", "released for a reason that is not said"), ("REL_DUE_TO_MOB_ACCESS_RESTRICTIONS", "released because of restrictions of mobility or access"),
  ("REL_DUE_TO_SLICE_INACTIVITY", "released because the PDU session was inactive for the time that the slice allows"), ("REL_DUE_TO_NSI_NOT_AVAILABLE", "released because the network slice instance is congested or not available"),
  ("REL_DUE_TO_MBSR_NOT_AUTHORIZED", "released because the MBSR is not authorized any more"), ("DEACT_DUE_TO_UE_OUT_OF_SLICE_SUPPORT_AREA", "the user plane is deactivated because the UE left the area of the slice"),
  ("REJECT_DUE_TO_N1_SM_ERROR", "rejected because of an error in the N1 SM information"), ("REL_DUE_TO_DUPLICATE_SESSION_EPDG", "released because a PDU session with the same identity was established at another anchor SMF through an ePDG"),
  ("REL_DUE_TO_AF_REQUESTED_SLICE_REPLACEMENT", "released because the AF asked for a change of the slices")]⟩

/-- The enumerations on N2 and N4 information. -/
def informationEnumerations : List CommonEnumeration := [
  ⟨"N2SmInfoType", "6.1.6.3.12", [("PDU_RES_SETUP_REQ", "PDU Session Resource Setup Request Transfer"), ("PDU_RES_SETUP_RSP", "PDU Session Resource Setup Response Transfer"), ("PDU_RES_SETUP_FAIL", "PDU Session Resource Setup Unsuccessful Transfer"),
    ("PDU_RES_REL_CMD", "PDU Session Resource Release Command Transfer"), ("PDU_RES_REL_RSP", "PDU Session Resource Release Response Transfer"), ("PDU_RES_MOD_REQ", "PDU Session Resource Modify Request Transfer"),
    ("PDU_RES_MOD_RSP", "PDU Session Resource Modify Response Transfer"), ("PDU_RES_MOD_FAIL", "PDU Session Resource Modify Unsuccessful Transfer"), ("PDU_RES_NTY", "PDU Session Resource Notify Transfer"),
    ("PDU_RES_NTY_REL", "PDU Session Resource Notify Released Transfer"), ("PDU_RES_MOD_IND", "PDU Session Resource Modify Indication Transfer"), ("PDU_RES_MOD_CFM", "PDU Session Resource Modify Confirm Transfer"),
    ("PATH_SWITCH_REQ", "Path Switch Request Transfer"), ("PATH_SWITCH_SETUP_FAIL", "Path Switch Request Setup Failed Transfer"), ("PATH_SWITCH_REQ_ACK", "Path Switch Request Acknowledge Transfer"),
    ("PATH_SWITCH_REQ_FAIL", "Path Switch Request Unsuccessful Transfer"), ("HANDOVER_REQUIRED", "Handover Required Transfer"), ("HANDOVER_CMD", "Handover Command Transfer"), ("HANDOVER_PREP_FAIL", "Handover Preparation Unsuccessful Transfer"),
    ("HANDOVER_REQ_ACK", "Handover Request Acknowledge Transfer"), ("HANDOVER_RES_ALLOC_FAIL", "Handover Resource Allocation Unsuccessful Transfer"), ("SECONDARY_RAT_USAGE", "Secondary RAT Data Usage Report Transfer"),
    ("PDU_RES_MOD_IND_FAIL", "PDU Session Resource Modify Indication Unsuccessful Transfer"), ("UE_CONTEXT_RESUME_REQ", "UE Context Resume Request Transfer"), ("UE_CONTEXT_RESUME_RSP", "UE Context Resume Response Transfer"),
    ("UE_CONTEXT_SUSPEND_REQ", "UE Context Suspend Request Transfer")]⟩,
  ⟨"N4MessageType", "6.1.6.3.17", [("PFCP_SES_EST_REQ", "PFCP Session Establishment Request"), ("PFCP_SES_EST_RSP", "PFCP Session Establishment Response"), ("PFCP_SES_MOD_REQ", "PFCP Session Modification Request"),
    ("PFCP_SES_MOD_RSP", "PFCP Session Modification Response"), ("PFCP_SES_DEL_REQ", "PFCP Session Deletion Request"), ("PFCP_SES_DEL_RSP", "PFCP Session Deletion Response"), ("PFCP_SES_REP_REQ", "PFCP Session Report Request"),
    ("PFCP_SES_REP_RSP", "PFCP Session Report Response")]⟩,
  ⟨"PsaIndication", "6.1.6.3.16", [("PSA_INSERTED", "an anchor UPF came into the data path with a branching point or uplink classifier"), ("PSA_REMOVED", "an anchor UPF left the data path with its branching point or uplink classifier"),
    ("PSA_INSERTED_ONLY", "an anchor UPF came into the data path, and the branching point or uplink classifier stays"), ("PSA_REMOVED_ONLY", "an anchor UPF left the data path, and the branching point or uplink classifier stays")]⟩,
  ⟨"SmfSelectionType", "6.1.6.3.23", [("CURRENT_PDU_SESSION", "an I-SMF is selected or removed for the present PDU session"), ("NEXT_PDU_SESSION", "an SMF is selected for the PDU session that follows in SSC mode 2 or 3")]⟩,
  ⟨"Rsn", "6.1.6.3.22", [("V1", "the redundancy sequence number is v1"), ("V2", "the redundancy sequence number is v2"), ("NONE", "there is no redundancy sequence number")]⟩]

/-- The enumerations on the protection and on the monitoring of the user plane. -/
def monitoringEnumerations : List CommonEnumeration := [
  ⟨"ProtectionResult", "6.1.6.3.20", [("PERFORMED", "the protection that the policy prefers is carried out"), ("NOT_PERFORMED", "the protection that the policy prefers is not carried out")]⟩,
  ⟨"QosMonitoringReq", "6.1.6.3.21", [("UL", "the delay of the uplink is measured"), ("DL", "the delay of the downlink is measured"), ("BOTH", "the delays of both directions are measured"), ("NONE", "no delay is measured, and a measurement that goes on stops")]⟩,
  ⟨"EcnMarkingReq", "6.1.6.3.27", [("UL", "the uplink is marked with ECN for L4S"), ("DL", "the downlink is marked with ECN for L4S"), ("BOTH", "both directions are marked with ECN for L4S"), ("STOP", "the marking with ECN for L4S stops")]⟩,
  ⟨"CongestionInfoReq", "6.1.6.3.28", [("UL", "the NG-RAN reports the congestion of the uplink"), ("DL", "the NG-RAN reports the congestion of the downlink"), ("BOTH", "the NG-RAN reports the congestion of both directions"), ("STOP", "the NG-RAN stops reporting the congestion")]⟩,
  ⟨"ActivationStatus", "6.1.6.3.29", [("ACTIVE", "the marking or the monitoring is active for the QoS flow"), ("NOT_ACTIVE", "the marking or the monitoring is not active for the QoS flow")]⟩,
  ⟨"QosMonitoringPdSupported", "6.1.6.3.30", [("SUPPORTED", "the monitoring of the packet delay is supported"), ("NOT_SUPPORTED", "the monitoring of the packet delay is not supported"), ("UNKNOWN", "it is not known whether the monitoring of the packet delay is supported")]⟩,
  ⟨"QosMonitoringCongestionSupported", "6.1.6.3.31", [("SUPPORTED", "the monitoring of congestion is supported"), ("NOT_SUPPORTED", "the monitoring of congestion is not supported"), ("UNKNOWN", "it is not known whether the monitoring of congestion is supported")]⟩,
  ⟨"AvailableBitrateRequest", "6.1.6.3.32", [("UL", "the available bit rate of the uplink is monitored"), ("DL", "the available bit rate of the downlink is monitored"), ("BOTH", "the available bit rate of both directions is monitored"),
    ("STOP", "the monitoring of the available bit rate stops")]⟩,
  ⟨"AvailBitRateMonSupported", "6.1.6.3.33", [("SUPPORTED", "the monitoring of the available bit rate is supported"), ("NOT_SUPPORTED", "the monitoring of the available bit rate is not supported"),
    ("UNKNOWN", "it is not known whether the monitoring of the available bit rate is supported")]⟩,
  ⟨"QosMonitoringPdMethod", "6.1.6.3.35", [("USING_TIMESTAMP", "the packet delay is monitored with the times that the UPF and the RAN write into the GTP-U packets"), ("USING_GTP_U_PATH", "the packet delay is monitored along the GTP-U path, and accumulated end to end in the uplink packets")]⟩]
def sessionEnumerations : List CommonEnumeration := stateEnumerations ++ [sessionCauses] ++ informationEnumerations ++ monitoringEnumerations

end FiveG.Smf
