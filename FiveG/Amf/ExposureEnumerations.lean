import FiveG.Amf.Enumerations

/-! The enumerations of the event exposure service of the AMF, each value with its meaning in our words, and the types that the service takes from other specifications than 29.571 (29.518 6.2.6.1, 6.2.6.3).
The values are spelled as in the OpenAPI file, which wins over the tables on the encoding. `AltReportEventTrigger` has `RAN_NODE` there, and `RAN_NODE_CHANGE` in the table. `FailureReason` has there a value with a stray quotation mark at its end; both spellings stand here with the same meaning. -/
namespace FiveG.Amf
open FiveG.CommonData

/-- The types that the event exposure service takes from specifications other than 29.571, known here only by the kind of their value: each with the specification that defines it. -/
def exposureTypesFromElsewhere : List (String × String × CommonForm) := [
  ("ReferenceId", "29.503", .whole none none), ("LcsBroadcastAssistanceTypesData", "29.503", .anyObject), ("NsiId", "29.531", words), ("NFType", "29.510", words), ("TaiRange", "29.510", .anyObject), ("Altitude", "29.572", .numeral),
  ("UePositioningCapabilities", "29.572", elementBytes), ("UeUpPositioningCapabilities", "29.572", words), ("TimeWindow", "29.122", .anyObject)]

/-- The enumerations on what is subscribed to. -/
def subscriptionEnumerations : List CommonEnumeration := [
  ⟨"AmfEventType", "6.2.6.3.3", [
    ("LOCATION_REPORT", "the last known or the current location of the UE, and its changes that the AMF learns"), ("PRESENCE_IN_AOI_REPORT", "the presence of the UE in an area of interest, and when it enters or leaves the area"),
    ("TIMEZONE_REPORT", "the time zone of the UE, and its changes that the AMF learns"), ("ACCESS_TYPE_REPORT", "the access types of the UE, and their changes that the AMF learns"),
    ("REGISTRATION_STATE_REPORT", "the registration state of the UE, and its changes that the AMF learns"), ("CONNECTIVITY_STATE_REPORT", "the connection management state of the UE, and its changes that the AMF learns"),
    ("REACHABILITY_REPORT", "the reachability of the UE, and its changes that the AMF learns"), ("COMMUNICATION_FAILURE_REPORT", "the failures of the communication with the UE"), ("UES_IN_AREA_REPORT", "the number of UEs in an area"),
    ("SUBSCRIPTION_ID_CHANGE", "the identity of the subscription changed"), ("SUBSCRIPTION_ID_ADDITION", "an identity of a subscription was added"), ("SUBSCRIPTION_TERMINATION", "the AMF ended the subscription"),
    ("LOSS_OF_CONNECTIVITY", "the UE is no longer reachable, neither for signalling nor for user data"), ("5GS_USER_STATE_REPORT", "the 5GS user state of the UE"), ("AVAILABILITY_AFTER_DDN_FAILURE", "the UE is available again after downlink data could not be notified"),
    ("TYPE_ALLOCATION_CODE_REPORT", "the type allocation code of the UE"), ("FREQUENT_MOBILITY_REGISTRATION_REPORT", "the number of mobility registrations of the UE in a period"),
    ("SNSSAI_TA_MAPPING_REPORT", "the access types and the slices supported in tracking areas, with those that the AMF restricts"), ("UE_ACCESS_BEHAVIOR_TRENDS", "the trends of the access behaviour of the UE in a period"),
    ("UE_LOCATION_TRENDS", "the trends of the location of the UE in a period"), ("UE_MM_TRANSACTION_REPORT", "the total number of mobility management transactions in a period"),
    ("TRAJECTORY_TRACKING_REPORT", "how the UE follows the trajectory assigned to it"), ("SIGNALLING_MEASUREMENT_REPORT", "the signalling measurements of the AMF"), ("SIGNALLING_MEASUREMENT_UE_RELATED_REPORT", "the signalling measurements of the AMF on the UEs"),
    ("ALTITUDE_REPORT", "the altitude of an aerial UE that meets the condition for a report")]⟩,
  ⟨"AmfEventTrigger", "6.2.6.3.4", [("ONE_TIME", "the event is reported once, and its subscription ends then"), ("CONTINUOUS", "the event is reported each time until its subscription ends"), ("PERIODIC", "the event is reported periodically until its subscription ends")]⟩,
  ⟨"LocationFilter", "6.2.6.3.5", [("TAI", "each change of the tracking area is reported"), ("CELL_ID", "each change of the cell is reported"), ("RAN_NODE", "each change of the RAN node is reported"), ("N3IWF", "each change of the N3IWF is reported"),
    ("UE_IP", "each change of the local IP address of the UE is reported"), ("UDP_PORT", "each change of the local UDP port of the UE is reported"), ("TNAP_ID", "each change of the TNAP is reported"), ("GLI", "each change of the global line identity is reported"),
    ("TWAP_ID", "each change of the TWAP is reported")]⟩,
  ⟨"ReachabilityFilter", "6.2.6.3.13", [("UE_REACHABILITY_STATUS_CHANGE", "the changes of the reachability state of the UE are subscribed to"), ("UE_REACHABLE_DL_TRAFFIC", "the reachability of the UE for downlink traffic is subscribed to")]⟩,
  ⟨"UeType", "6.2.6.3.14", [("AERIAL_UE", "the UE is an aerial one")]⟩,
  ⟨"AltReportEventTrigger", "6.2.6.3.17", [("TA_CHANGE", "the tracking area that serves the aerial UE changes"), ("RAN_NODE", "the RAN node that serves the aerial UE changes")]⟩]

/-- The enumerations on what is reported. -/
def reportEnumerations : List CommonEnumeration := [
  ⟨"UeReachability", "6.2.6.3.7", [("UNREACHABLE", "the UE is not reachable"), ("REACHABLE", "the UE is reachable for services and downlink traffic"), ("REGULATORY_ONLY", "the UE is in a non-allowed area, and reachable for regulatory prioritized services only")]⟩,
  ⟨"RmState", "6.2.6.3.9", [("REGISTERED", "the UE is registered"), ("DEREGISTERED", "the UE is not registered")]⟩,
  ⟨"CmState", "6.2.6.3.10", [("IDLE", "the UE is idle"), ("CONNECTED", "the UE is connected")]⟩,
  ⟨"5GsUserState", "6.2.6.3.11", [("DEREGISTERED", "the UE is not registered"), ("CONNECTED_NOT_REACHABLE_FOR_PAGING", "the UE is registered and cannot be paged"), ("CONNECTED_REACHABLE_FOR_PAGING", "the UE is registered and can be paged"),
    ("NOT_PROVIDED_FROM_AMF", "the state cannot be obtained from the AMF")]⟩,
  ⟨"LossOfConnectivityReason", "6.2.6.3.12", [("DEREGISTERED", "the UE was deregistered"), ("MAX_DETECTION_TIME_EXPIRED", "the mobile reachable timer expired"), ("PURGED", "the UE was purged"), ("UNAVAILABLE_PERIOD", "the UE is in a period of unavailability")]⟩,
  ⟨"AccessStateTransitionType", "6.2.6.3.15", [("ACCESS_TYPE_CHANGE_3GPP", "the UE went to 3GPP access"), ("ACCESS_TYPE_CHANGE_N3GPP", "the UE went to non-3GPP access"), ("RM_STATE_CHANGE_DEREGISTERED", "the UE became deregistered"),
    ("RM_STATE_CHANGE_REGISTERED", "the UE became registered"), ("CM_STATE_CHANGE_IDLE", "the UE became idle"), ("CM_STATE_CHANGE_CONNECTED", "the UE became connected"), ("HANDOVER", "a handover of the UE succeeded"),
    ("MOBILITY_REGISTRATION_UPDATE", "a mobility registration of the UE succeeded")]⟩,
  ⟨"SubTerminationReason", "6.2.6.3.16", [("INVALID_SUBSCRIPTION", "the function at the notification URI does not have the subscription any more"), ("SUBSCRIPTION_NOT_AUTHORIZED", "the subscription is no longer authorized"),
    ("CONFLICT_SUBSCRIPTION", "the subscription conflicts with another one")]⟩,
  ⟨"TrajectoryReportReason", "6.2.6.3.17", [("TRAJECTORY_DEVIATED", "the UE left its trajectory"), ("TRAJECTORY_SEGMENT_CHANGE", "the UE went to another segment of its trajectory")]⟩,
  ⟨"UavAltRptFailureCause", "6.2.6.3.19", [("AERIAL_UE_FLIGHT_INFORMATION_REPORTING_FAILED", "the NG-RAN did not perform the report of flight information asked for"), ("AERIAL_UE_FLIGHT_INFORMATION_REPORTING_STOPPED", "a report of flight information that was going on failed")]⟩,
  ⟨"FailureReason", "6.2.6.3.20", [("SUBSCRIPTION_REJECT", "a restriction of the subscription caused the rejection"), ("AUTHENTICATION_FAILURE", "the authentication failed"), ("SECURITY_MODE_REJECT", "the security procedure failed"),
    ("SECURITY_MODE_REJECT\"", "the security procedure failed"), ("MISSING_OR_INVALID_INFORMATION", "mandatory information was missing or wrong in the request"), ("CONGESTION_REJECT", "congestion control caused the rejection"),
    ("POLICY_REJECT", "a policy decision caused the rejection"), ("RESOURCES_EXHAUSTED", "the AMF had no resources left"), ("INTERNAL_ERROR", "the processing in the AMF failed"), ("UNSPECIFIED", "the reason is none of the others")]⟩,
  ⟨"UeSignallingType", "6.2.6.3.21", [("INITIAL_REGISTRATION", "an initial registration"), ("PERIODIC_REGISTRATION", "a periodic registration"), ("MOBILITY_REGISTRATION", "a mobility registration"), ("SERVICE_REQUEST", "a service request"),
    ("UL_NAS_TRANSPORT", "an uplink NAS transport")]⟩,
  ⟨"StateChangeType", "6.2.6.3.22", [("ACCESS_TYPE_CHANGE_TO_3GPP_ACCESS", "the UE went to 3GPP access"), ("ACCESS_TYPE_CHANGE_TO_NON3GPP_ACCESS", "the UE went to non-3GPP access"), ("RM_STATE_CHANGE_TO_RM_DEREGISTERED", "the UE became deregistered"),
    ("RM_STATE_CHANGE_TO_RM_REGISTERED", "the UE became registered"), ("CM_STATE_CHANGE_TO_CM_IDLE", "the UE became idle"), ("CM_STATE_CHANGE_TO_CM_CONNECTED", "the UE became connected"), ("HANDOVER", "a handover of the UE"),
    ("MOBILITY_REGISTRATION_UPDATE", "a mobility registration of the UE")]⟩]

end FiveG.Amf
