import FiveG.Amf.Conditions

/-! The simple data types and the enumerations of the communication service of the AMF, each value with its meaning in our words (29.518 6.1.6.3). -/
namespace FiveG.Amf
open FiveG.CommonData

/-- Base64 characters for the octets of an information element of 24.501, from its first octet on. -/
def elementBytes : CommonForm := .such isBase64
/-- The simple types of Table 6.1.6.3.2-1. -/
def commSimpleTypes : List (String × CommonForm) := [
  ("EpsBearerId", .whole (some 0) (some 15)), ("Ppi", .whole (some 0) (some 7)), ("NasCount", one "Uinteger"), ("5GMmCapability", elementBytes), ("UeSecurityCapability", elementBytes), ("S1UeNetworkCapability", elementBytes),
  ("DrxParameter", elementBytes), ("OmcIdentifier", .such fun s => 1 ≤ s.toList.length && s.toList.length ≤ 20), ("MSClassmark2", elementBytes), ("SupportedCodec", elementBytes), ("UePolicyContainer", elementBytes)]
/-- What the octets of each of these types encode: the name of the information element, and its clause in 24.501. -/
def encodedElements : List (String × String × String) := [
  ("5GMmCapability", "5GMM capability", "9.11.3.1"), ("UeSecurityCapability", "UE security capability", "9.11.3.54"), ("S1UeNetworkCapability", "S1 UE network capability", "9.11.3.48"), ("DrxParameter", "5GS DRX Parameters", "9.11.3.2A"),
  ("MSClassmark2", "Mobile Station Classmark 2", "9.11.3.31C"), ("SupportedCodec", "Supported Codec", "9.11.3.51A"), ("UePolicyContainer", "UE policy container", "9.11.3.40")]
/-- The types that the service takes from specifications other than 29.571, known here only by the kind of their value: each with the specification that defines it. -/
def commTypesFromElsewhere : List (String × String × CommonForm) := [
  ("EbiArpMapping", "29.502", .anyObject), ("CnAssistedRanPara", "29.502", .anyObject), ("PduSessionPriority", "29.502", .whole none none), ("CagData", "29.503", .anyObject), ("EpsInterworkingInfo", "29.503", .anyObject),
  ("IpAddress", "29.503", .anyObject), ("PruInd", "29.503", words), ("MbsrOperationAllowed", "29.503", .anyObject), ("SmfSelectionData", "29.507", .anyObject), ("AsTimeDistributionParam", "29.507", .anyObject),
  ("TaiRange", "29.510", .anyObject), ("NnwdafEventsSubscription", "29.520", .anyObject), ("AllowedNssai", "29.531", .anyObject), ("ConfiguredSnssai", "29.531", .anyObject), ("NsiId", "29.531", words),
  ("CorrelationID", "29.572", .such fun s => 1 ≤ s.toList.length && s.toList.length ≤ 255), ("LMFIdentification", "29.572", words), ("UePositioningCapabilities", "29.572", elementBytes), ("UpConnectionStatus", "29.572", words),
  ("UeAccessBehaviorReportItem", "29.518 6.2", .anyObject), ("UeLocationTrendsReportItem", "29.518 6.2", .anyObject)]

/-- The enumerations on messages, transfers and notifications. -/
def messageEnumerations : List CommonEnumeration := [
  ⟨"StatusChange", "6.1.6.3.3", [("AMF_UNAVAILABLE", "the AMF cannot serve the UEs of these GUAMIs"), ("AMF_AVAILABLE", "the AMF can serve the UEs of these GUAMIs")]⟩,
  ⟨"N2InformationClass", "6.1.6.3.4", [("SM", "N2 information for session management"), ("NRPPa", "N2 information with NRPPa"), ("PWS", "N2 information on public warnings"), ("PWS-BCAL", "a list of areas where a warning was broadcast or cancelled"),
    ("PWS-RF", "an indication of a restart or of a failure"), ("RAN", "N2 information about the RAN"), ("V2X", "N2 information on V2X"), ("PROSE", "N2 information on 5G ProSe"), ("TSS", "N2 information on the timing synchronisation status"),
    ("RANGING_SL", "N2 information on ranging and sidelink positioning"), ("A2X", "N2 information on A2X")]⟩,
  ⟨"N1MessageClass", "6.1.6.3.5", [("5GMM", "a whole NAS message as it was received"), ("SM", "an N1 message of session management"), ("LPP", "an N1 message of the LTE positioning protocol"), ("SMS", "an N1 message with SMS"),
    ("UPDP", "an N1 message of UE policy delivery"), ("LCS", "an N1 message of the location services"), ("UPP-CM", "an N1 message of UPP-CM")]⟩,
  ⟨"N1N2MessageTransferCause", "6.1.6.3.6", [("ATTEMPTING_TO_REACH_UE", "the AMF pages the UE to deliver the message"), ("N1_N2_TRANSFER_INITIATED", "the AMF started the transfer to the UE or to the access network"),
    ("WAITING_FOR_ASYNCHRONOUS_TRANSFER", "the AMF stored the message for an asynchronous transfer"), ("UE_NOT_RESPONDING", "the UE was paged and did not answer"),
    ("N1_MSG_NOT_TRANSFERRED", "the AMF left out the N1 message because the UE is idle and the request said to skip it"), ("N2_MSG_NOT_TRANSFERRED", "the AMF left out the message because the connected UE is outside the area of validity"),
    ("UE_NOT_REACHABLE_FOR_SESSION", "the UE is idle over non-3GPP access, and its PDU session may not move to 3GPP access"), ("TEMPORARY_REJECT_REGISTRATION_ONGOING", "the AMF started paging, but a registration is going on"),
    ("TEMPORARY_REJECT_HANDOVER_ONGOING", "the N1 message could not be delivered because of a handover"), ("REJECTION_DUE_TO_PAGING_RESTRICTION", "the UE rejected the paging"), ("AN_NOT_RESPONDING", "the access network does not answer the N2 request"),
    ("FAILURE_CAUSE_UNSPECIFIED", "the transfer failed for a reason that is not said")]⟩,
  ⟨"UeContextTransferStatus", "6.1.6.3.7", [("TRANSFERRED", "the transfer of the UE context was completed"), ("NOT_TRANSFERRED", "the transfer of the UE context failed, or the registration was sent to another AMF")]⟩,
  ⟨"N2InformationTransferResult", "6.1.6.3.8", [("N2_INFO_TRANSFER_INITIATED", "the AMF started the transfer to the access network"), ("PARTIAL_N2_INFO_TRANSFER", "the AMF started the transfer, and it failed for some RAN nodes")]⟩,
  ⟨"RatSelector", "6.1.6.3.16", [("E-UTRA", "only ng-eNBs are to be reached"), ("NR", "only gNBs are to be reached")]⟩,
  ⟨"NgapIeType", "6.1.6.3.17", [("PDU_RES_SETUP_REQ", "PDU Session Resource Setup Request Transfer"), ("PDU_RES_REL_CMD", "PDU Session Resource Release Command Transfer"), ("PDU_RES_MOD_REQ", "PDU Session Resource Modify Request Transfer"),
    ("HANDOVER_CMD", "Handover Command Transfer"), ("HANDOVER_REQUIRED", "Handover Required Transfer"), ("HANDOVER_PREP_FAIL", "Handover Preparation Unsuccessful Transfer"), ("SRC_TO_TAR_CONTAINER", "Source to Target Transparent Container"),
    ("TAR_TO_SRC_CONTAINER", "Target to Source Transparent Container"), ("TAR_TO_SRC_FAIL_CONTAINER", "Target to Source Failure Transparent Container"), ("RAN_STATUS_TRANS_CONTAINER", "RAN Status Transfer Transparent Container"),
    ("SON_CONFIG_TRANSFER", "SON Configuration Transfer"), ("NRPPA_PDU", "NRPPa-PDU"), ("UE_RADIO_CAPABILITY", "UE Radio Capability"), ("RIM_INFO_TRANSFER", "RIM Information Transfer"),
    ("SECONDARY_RAT_USAGE", "Secondary RAT Data Usage Report Transfer"), ("PC5_QOS_PARA", "PC5 QoS Parameters"), ("EARLY_STATUS_TRANS_CONTAINER", "Early Status Transfer Transparent Container"),
    ("UE_RADIO_CAPABILITY_FOR_PAGING", "UE Radio Capability for Paging")]⟩,
  ⟨"N2InfoNotifyReason", "6.1.6.3.18", [("HANDOVER_COMPLETED", "the handover was completed with success")]⟩,
  ⟨"NgranFailureInfo", "6.1.6.3.26", [("NG_RAN_NOT_REACHABLE", "the AMF did not reach the NG-RAN with N2 information"), ("NG_RAN_FAILURE_WITH_RESTART", "the NG-RAN restarted"), ("NG_RAN_FAILURE_WITHOUT_RESTART", "the NG-RAN failed without a restart")]⟩,
  ⟨"NrppaTransFailure", "6.1.6.3.28", [("NG_RAN_NODE_NOT_REACHABLE", "the AMF did not reach the NG-RAN with N2 information"), ("NG_RAN_NODE_UNKNOWN", "the AMF does not know the RAN nodes asked for")]⟩]

/-- The enumerations on the context of a UE. -/
def contextEnumerations : List CommonEnumeration := [
  ⟨"CipheringAlgorithm", "6.1.6.3.9", [("NEA0", "no ciphering"), ("NEA1", "ciphering with SNOW 3G of 128 bits"), ("NEA2", "ciphering with AES of 128 bits"), ("NEA3", "ciphering with ZUC of 128 bits")]⟩,
  ⟨"IntegrityAlgorithm", "6.1.6.3.10", [("NIA0", "no integrity protection"), ("NIA1", "integrity with SNOW 3G of 128 bits"), ("NIA2", "integrity with AES of 128 bits"), ("NIA3", "integrity with ZUC of 128 bits")]⟩,
  ⟨"ScType", "6.1.6.3.12", [("NATIVE", "a native security context"), ("MAPPED", "a mapped security context")]⟩,
  ⟨"KeyAmfType", "6.1.6.3.13", [("KAMF", "the key is KAMF"), ("KPRIMEAMF", "the key is K'AMF")]⟩,
  ⟨"TransferReason", "6.1.6.3.14", [("INIT_REG", "an initial registration, for disaster roaming or not"), ("MOBI_REG", "a mobility registration, for disaster roaming or not"),
    ("MOBI_REG_UE_VALIDATED", "a mobility registration of a UE already validated, for disaster roaming or not")]⟩,
  ⟨"PolicyReqTrigger", "6.1.6.3.15", [("LOCATION_CHANGE", "the tracking area of the UE changes"), ("PRA_CHANGE", "the UE enters or leaves a presence reporting area"), ("ALLOWED_NSSAI_CHANGE", "the allowed NSSAI of the UE changed"),
    ("NWDAF_DATA_CHANGE", "the NWDAF instances of the UE or their analytics changed"), ("PLMN_CHANGE", "the serving PLMN of the UE changed"), ("CON_STATE_CHANGE", "the connectivity state of the UE changed"),
    ("SMF_SELECT_CHANGE", "the UE asks for a DNN that is not supported or that is a candidate for replacement"), ("ACCESS_TYPE_CHANGE", "the access types and RAT types of a UE with 3GPP and non-3GPP access changed"),
    ("SAT_BACKHAUL_CHANGE", "the satellite backhaul category of the UE changes"), ("CONF_NSSAI_CHANGE", "the configured NSSAI changed"), ("LBO_INFO_CHANGE", "the permission of local breakout for DNNs and slices changed")]⟩,
  ⟨"SmfChangeIndication", "6.1.6.3.19", [("CHANGED", "the I-SMF or V-SMF changed"), ("REMOVED", "the I-SMF or V-SMF is removed")]⟩,
  ⟨"SbiBindingLevel", "6.1.6.3.20", [("NF_INSTANCE_BINDING", "binding to an NF instance"), ("NF_SET_BINDING", "binding to an NF set"), ("NF_SERVICE_SET_BINDING", "binding to an NF service set"), ("NF_SERVICE_INSTANCE_BINDING", "binding to an NF service instance")]⟩,
  ⟨"EpsNasCipheringAlgorithm", "6.1.6.3.21", [("EEA0", "no ciphering"), ("EEA1", "ciphering with SNOW 3G of 128 bits"), ("EEA2", "ciphering with AES of 128 bits"), ("EEA3", "ciphering with ZUC of 128 bits")]⟩,
  ⟨"EpsNasIntegrityAlgorithm", "6.1.6.3.22", [("EIA0", "no integrity protection"), ("EIA1", "integrity with SNOW 3G of 128 bits"), ("EIA2", "integrity with AES of 128 bits"), ("EIA3", "integrity with ZUC of 128 bits")]⟩,
  ⟨"PeriodicCommunicationIndicator", "6.1.6.3.23", [("PIORIODICALLY", "the UE communicates periodically"), ("ON_DEMAND", "the UE communicates on demand")]⟩,
  ⟨"UuaaMmStatus", "6.1.6.3.24", [("SUCCESS", "the UUAA-MM succeeded"), ("PENDING", "the UUAA-MM is pending"), ("FAILED", "the UUAA-MM failed")]⟩,
  ⟨"ReleaseCause", "6.1.6.3.25", [("SNPN_SNPN_MOBILITY", "the PDU sessions cannot go on because of a move between SNPNs"), ("NO_HR_AGREEMENT", "the PDU sessions cannot go on because the new PLMN has no agreement on home routing"),
    ("UNSPECIFIED", "the PDU sessions cannot go on for a reason that is not said")]⟩,
  ⟨"XrDeviceWith2Rx", "6.1.6.3.27", [("TRUE", "the UE is an XR device with two receive antennas")]⟩]
def commEnumerations : List CommonEnumeration := messageEnumerations ++ contextEnumerations

end FiveG.Amf
