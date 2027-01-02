import FiveG.SmPolicy.RequestTypes
import FiveG.SmPolicy.ReportTypes
import FiveG.SmPolicy.DecisionTypes
import FiveG.SmPolicy.DecisionDataTypes
import FiveG.SmPolicy.Enumerations

/-! The book of the data types of 29.512, and the tables that go with the types: what attributes ask of each other, what flags mean, and which feature each part needs (29.512 5.6, 5.8). -/
namespace FiveG.SmPolicy
open FiveG.CommonData

/-- The simple types of Table 5.6.3.2-1. `FlowDescription` is among the common types already. -/
def policySimpleTypes : List (String × CommonForm) := [
  ("5GSmCause", one "Uinteger"), ("EpsRanNasRelCause", words), ("PacketFilterContent", words), ("TsnPortNumber", one "Uinteger"), ("ApplicationDescriptor", one "Bytes"), ("UePolicyContainer", one "Bytes"),
  ("UrspEnforcementInfo", one "Bytes")]
/-- Types of 29.122, 29.502, 29.514, 29.519, 29.520, 29.525 and 32.291 in the tables of 29.512, known here only by the kind of their value. The value `REMOVED` of `FlowStatus` has no place in this service. -/
def policyTypesFromElsewhere : List (String × CommonForm) := [
  ("AfHeaderHandlingControlInfo", orNull .anyObject), ("AnGwAddress", .anyObject), ("CapabilityReport", .anyObject), ("ContentVersion", .whole none none), ("DnnSelectionMode", words), ("DurationMilliSecRm", orNull (.whole none none)),
  ("EthFlowDescription", .anyObject), ("FinalUnitAction", words), ("FlowStatus", .oneOf ["ENABLED", "ENABLED-UPLINK", "ENABLED-DOWNLINK", "DISABLED"]), ("IpIndex", .either words (.whole none none)), ("L4sNotifType", words),
  ("MpxMediaInfo", .anyObject), ("MultiModalId", words), ("NotifCapType", words), ("NwdafEvent", words), ("OnPathN6SigInfo", orNull .anyObject), ("PcSessionRecoveryStatus", words), ("QosNotifType", words),
  ("TrafficCorrelationInfo", orNull .anyObject), ("TscaiInputContainer", orNull .anyObject), ("UePolicyTransferFailureCause", .anyJson), ("UplinkDownlinkSupport", .oneOf ["UL", "DL", "UL_DL"]),
  ("Volume", .whole (some 0) none), ("VolumeRm", orNull (.whole (some 0) none)), ("VplmnQos", .anyObject)]
def policyNullables : List (String × String) := [("FlowDirectionRm", "FlowDirection")]

/-- The data types of 29.512. -/
def policyBook : TypeBook := ⟨policySimpleTypes ++ policyTypesFromElsewhere, reportEnumerations ++ decisionEnumerations, requestTypes ++ reportTypes ++ decisionTypes ++ decisionDataTypes, policyNullables⟩

/-- The data types of 29.512 as the OpenAPI file of annex A writes them, where `null` may also stand for the attributes of a type that exists to take something away: `ddNotifCtrl2` of a PCC rule, whose type `DownlinkDataNotificationControlRm` can be null. -/
def policyBookWithRemovals : TypeBook := { policyBook with objects := policyBook.objects.map fun t => { t with attributes := t.attributes.map fun a => if a.name == "ddNotifCtrl2" then { a with form := orNull a.form } else a } }
example : ["{\"pccRuleId\":\"r1\",\"ddNotifCtrl2\":null}", "{\"pccRuleId\":\"r1\",\"ddNotifCtrl2\":{\"notifCtrlInds\":[\"DDN_FAILURE\"],\"typesOfNotif\":null}}", "{\"pccRuleId\":\"r1\",\"ddNotifCtrl2\":7}"].map (fun s => policyBookWithRemovals.fitsType "PccRule" (readJson s)) = [true, true, false] := by decide +kernel

/-! Every type that a table names is in the book or is a common type, and no name of the book stands twice. Only one name has two meanings: `AtsssCapability` is an object in 29.571 and an enumeration here; the tables of 29.512 mean their own. -/
example : policyBook.mentioned.all (fun t => policyBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : policyBook.names.Nodup := by decide +kernel
example : policyBook.names.filter typeNames.contains = ["AtsssCapability"] := by decide +kernel
example : policyBook.fitsType "TerminationNotification" (readJson "{\"resourceUri\":\"https://a.b/c\",\"cause\":\"UNSPECIFIED\"}") = true ∧ policyBook.fitsType "TerminationNotification" (readJson "{\"cause\":\"UNSPECIFIED\"}") = false := by decide +kernel

/-! ## What attributes ask of each other -/

/-- In what the SMF sends. -/
def requestBonds : List PolicyBond := [
  ⟨"SmPolicyContextData", [], .neverBoth "atsssCapab" "atsssCapabs"⟩, ⟨"SmPolicyUpdateContextData", [], .neverBoth "atsssCapab" "atsssCapabs"⟩, ⟨"SmPolicyUpdateContextData", [], .neverBoth "vplmnQos" "vplmnQosNotApp"⟩,
  ⟨"SmPolicyUpdateContextData", [], .neverBoth "uePolCont" "uePolFailReport"⟩, ⟨"SmPolicyUpdateContextData", [], .neverBoth "multiIpv6Prefixes" "ipv6AddressPrefix"⟩,
  ⟨"SmPolicyUpdateContextData", [], .neverBoth "multiIpv6Prefixes" "addIpv6AddrPrefixes"⟩, ⟨"SmPolicyUpdateContextData", [], .neverBoth "multiRelIpv6Prefixes" "relIpv6AddressPrefix"⟩,
  ⟨"SmPolicyUpdateContextData", [], .neverBoth "multiRelIpv6Prefixes" "addRelIpv6AddrPrefixes"⟩, ⟨"AccNetChargingAddress", [], .someOf ["anChargIpv4Addr", "anChargIpv6Addr"]⟩,
  ⟨"SgsnAddress", [], .someOf ["sgsnIpv4Addr", "sgsnIpv6Addr"]⟩, ⟨"IpMulticastAddressInfo", [], .oneOnly ["ipv4MulAddr", "ipv6MulAddr"]⟩, ⟨"UserPlaneAddress", [], .oneGroup ["ipv4Addr", "ipv6Addr", "ipv6Prefix"] ["macAddr"]⟩]
/-- In what the PCF sends. -/
def decisionBonds : List PolicyBond := [
  ⟨"SmPolicyDecision", [feature "OfflineChOnly"], .shuts "offlineChOnly" ["true"] ["online", "offline"]⟩, ⟨"PccRule", [firstTime], .oneOnly ["flowInfos", "appId"]⟩,
  ⟨"ConditionData", ["it conditions a session rule by access type"], .someOf ["accessType", "ratType"]⟩, ⟨"SliceUsgCtrlInfo", [], .someOf ["pduSessInactivTimer"]⟩, ⟨"TrafficControlData", [], .neverBoth "flowStatus" "mulAccCtrl"⟩,
  ⟨"TrafficControlData", [notSo (feature "SFC")], .neverBoth "routeToLocs" "trafficSteeringPolIdDl"⟩, ⟨"TrafficControlData", [notSo (feature "SFC")], .neverBoth "routeToLocs" "trafficSteeringPolIdUl"⟩,
  ⟨"QosData", [], .neverBoth "maxDataBurstVol" "extMaxDataBurstVol"⟩, ⟨"QosCharacteristics", [], .neverBoth "maxDataBurstVol" "extMaxDataBurstVol"⟩, ⟨"AuthorizedDefaultQos", [], .neverBoth "maxDataBurstVol" "extMaxDataBurstVol"⟩,
  ⟨"SteeringMode", [], .neverBoth "thresValue" "steerModeInd"⟩, ⟨"ThresholdValue", [], .someOf ["rttThres", "plrThres"]⟩]

/-! ## What flags mean -/

/-- What the flags that the SMF sends mean, and what their absence means. For a flag of which the text describes only one value, only this one is here. -/
def reportMeanings : List PolicyMeaning := [
  ⟨"SmPolicyContextData", "invalidSupi", "true", "supi holds no valid SUPI", false⟩, ⟨"SmPolicyContextData", "invalidSupi", "false", "supi holds a valid SUPI", false⟩,
  ⟨"SmPolicyContextData", "invalidSupi", "", "supi holds a valid SUPI", false⟩, ⟨"SmPolicyContextData", "online", "true", "online charging applies to the session", false⟩,
  ⟨"SmPolicyContextData", "offline", "true", "offline charging applies to the session", false⟩, ⟨"SmPolicyContextData", "3gppPsDataOffStatus", "true", "the UE activated 3GPP PS Data Off", false⟩,
  ⟨"SmPolicyContextData", "refQosIndication", "true", "the UE supports reflective QoS", false⟩, ⟨"SmPolicyContextData", "onboardInd", "true", "the session serves UE onboarding", false⟩,
  ⟨"SmPolicyContextData", "hrsboInd", "true", "HR-SBO is supported", false⟩, ⟨"SmPolicyContextData", "hrsboInd", "false", "HR-SBO is not supported", false⟩, ⟨"SmPolicyContextData", "hrsboInd", "", "HR-SBO is not supported", false⟩,
  ⟨"SmPolicyContextData", "locOffloadInd", "true", "offloading via an I-SMF is allowed", false⟩, ⟨"SmPolicyContextData", "locOffloadInd", "false", "offloading via an I-SMF is not allowed", false⟩,
  ⟨"SmPolicyContextData", "locOffloadInd", "", "offloading via an I-SMF is not allowed", false⟩, ⟨"SmPolicyContextData", "urspProvSuppInd", "true", "URSP provisioning in EPS is supported", false⟩,
  ⟨"SmPolicyContextData", "urspProvSuppInd", "false", "URSP provisioning in EPS is not supported", false⟩, ⟨"SmPolicyContextData", "urspProvSuppInd", "", "URSP provisioning in EPS is not supported", false⟩,
  ⟨"SmPolicyContextData", "mpxMediaInd", "true", "the UE supports the identification of multiplexed media", false⟩,
  ⟨"SmPolicyContextData", "mpxMediaInd", "false", "the UE does not support the identification of multiplexed media", false⟩,
  ⟨"SmPolicyContextData", "mpxMediaInd", "", "the UE does not support the identification of multiplexed media", false⟩, ⟨"SmPolicyContextData", "satBackhaulCategory", "", "the session has no satellite backhaul", false⟩,
  ⟨"SmPolicyContextData", "satBackhaulCategory", "NON_SATELLITE", "the session has no satellite backhaul", false⟩, ⟨"SmPolicyUpdateContextData", "vplmnQosNotApp", "true", "the QoS limits of the VPLMN do not apply", false⟩,
  ⟨"SmPolicyUpdateContextData", "3gppPsDataOffStatus", "true", "the UE activated 3GPP PS Data Off", false⟩, ⟨"SmPolicyUpdateContextData", "refQosIndication", "true", "the UE supports reflective QoS", false⟩,
  ⟨"SmPolicyUpdateContextData", "refQosIndication", "false", "the UE revoked reflective QoS", false⟩, ⟨"SmPolicyUpdateContextData", "anGwStatus", "true", "the access network gateway failed", false⟩,
  ⟨"SmPolicyUpdateContextData", "hrsboInd", "true", "HR-SBO is supported", false⟩, ⟨"SmPolicyUpdateContextData", "hrsboInd", "false", "HR-SBO is not supported", false⟩,
  ⟨"AccNetChId", "sessionChScope", "true", "the charging identity applies to the whole session", false⟩, ⟨"AccNetChId", "sessionChScope", "false", "the charging identity does not apply to the whole session", false⟩,
  ⟨"AccNetChId", "sessionChScope", "", "the charging identity does not apply to the whole session", false⟩, ⟨"QosNotificationControlInfo", "altQosNotSuppInd", "true", "the NG-RAN does not support alternative QoS profiles", false⟩,
  ⟨"QosNotificationControlInfo", "altQosNotSuppInd", "false", "nothing is said against the support of alternative QoS profiles", false⟩,
  ⟨"QosNotificationControlInfo", "altQosNotSuppInd", "", "nothing is said against the support of alternative QoS profiles", false⟩, ⟨"QosMonitoringReport", "pdmf", "true", "the packet delay could not be measured", false⟩,
  ⟨"QosMonitoringReport", "pdmf", "false", "no failure of the measurement is reported", false⟩, ⟨"QosMonitoringReport", "pdmf", "", "no failure of the measurement is reported", false⟩]

/-- What the flags of a decision, of a PCC rule and of a request for usage mean, and what their absence means: for some, only as long as the attribute was never supplied. -/
def ruleMeanings : List PolicyMeaning := [
  ⟨"SmPolicyDecision", "offline", "true", "offline charging applies to the session", false⟩, ⟨"SmPolicyDecision", "offline", "false", "offline charging does not apply to the session", false⟩,
  ⟨"SmPolicyDecision", "online", "true", "online charging applies to the session", false⟩, ⟨"SmPolicyDecision", "online", "false", "online charging does not apply to the session", false⟩,
  ⟨"SmPolicyDecision", "offlineChOnly", "true", "online charging is never used for a PCC rule of the session", false⟩, ⟨"SmPolicyDecision", "offlineChOnly", "false", "online charging is not excluded for the session", false⟩,
  ⟨"SmPolicyDecision", "offlineChOnly", "", "online charging is not excluded for the session", false⟩, ⟨"SmPolicyDecision", "pcscfRestIndication", "true", "P-CSCF restoration is asked for", false⟩,
  ⟨"SmPolicyDecision", "pcscfRestIndication", "false", "P-CSCF restoration is not asked for", false⟩, ⟨"SmPolicyDecision", "pcscfRestIndication", "", "P-CSCF restoration is not asked for", true⟩,
  ⟨"SmPolicyDecision", "redSessIndication", "true", "the session is redundant from end to end", false⟩, ⟨"SmPolicyDecision", "redSessIndication", "false", "the session is not redundant from end to end", false⟩,
  ⟨"SmPolicyDecision", "redSessIndication", "", "the session is not redundant from end to end", false⟩, ⟨"PccRule", "afSigProtocol", "", "nothing is said of the signalling protocol", true⟩,
  ⟨"PccRule", "afSigProtocol", "NO_INFORMATION", "nothing is said of the signalling protocol", false⟩, ⟨"PccRule", "appReloc", "true", "the application is not relocated once its location is selected", false⟩,
  ⟨"PccRule", "appReloc", "false", "the application is relocated once its location is selected", false⟩, ⟨"PccRule", "appReloc", "", "the application is relocated once its location is selected", true⟩,
  ⟨"PccRule", "easRedisInd", "true", "the EAS has to be discovered again", false⟩, ⟨"PccRule", "easRedisInd", "false", "the EAS need not be discovered again", false⟩,
  ⟨"PccRule", "easRedisInd", "", "the EAS need not be discovered again", false⟩, ⟨"PccRule", "addrPreserInd", "true", "the IP address of the UE should be preserved", false⟩,
  ⟨"PccRule", "addrPreserInd", "false", "the IP address of the UE should not be preserved", false⟩, ⟨"PccRule", "addrPreserInd", "", "the IP address of the UE should not be preserved", true⟩,
  ⟨"PccRule", "capBatAdaptation", "true", "the AF can adjust when it sends its bursts", false⟩, ⟨"PccRule", "capBatAdaptation", "false", "the AF cannot adjust when it sends its bursts", false⟩,
  ⟨"PccRule", "capBatAdaptation", "", "the AF cannot adjust when it sends its bursts", false⟩, ⟨"PccRule", "disUeNotif", "true", "the UE is not told of changed QoS flow parameters", false⟩,
  ⟨"PccRule", "disUeNotif", "false", "the UE is told of changed QoS flow parameters", false⟩, ⟨"PccRule", "disUeNotif", "", "the UE is told of changed QoS flow parameters", true⟩,
  ⟨"PccRule", "expTranInd", "true", "expedited transfer is enabled for the flow", false⟩, ⟨"PccRule", "expTranInd", "false", "expedited transfer is not enabled for the flow", false⟩,
  ⟨"PccRule", "expTranInd", "", "expedited transfer is not enabled for the flow", false⟩, ⟨"PccRule", "ulBrRecInd", "true", "the recommendation of an uplink bit rate by the RAN is supported", false⟩,
  ⟨"PccRule", "ulBrRecInd", "false", "the recommendation of an uplink bit rate by the RAN is not supported", false⟩, ⟨"PccRule", "ulBrRecInd", "", "the recommendation of an uplink bit rate by the RAN is not supported", false⟩,
  ⟨"RequestedUsageData", "allUmIds", "true", "the usage of every monitoring instance is asked for", false⟩, ⟨"RequestedUsageData", "allUmIds", "false", "only the usage of the instances in refUmIds is asked for", false⟩,
  ⟨"RequestedUsageData", "allUmIds", "", "only the usage of the instances in refUmIds is asked for", false⟩]

/-- What the flags of the decisions to which the rules refer mean, and what their absence means: for some, only as long as the attribute was never supplied. -/
def dataMeanings : List PolicyMeaning := [
  ⟨"QosData", "qnc", "true", "the NG-RAN is asked to notify", false⟩, ⟨"QosData", "qnc", "false", "the NG-RAN is not asked to notify", false⟩, ⟨"QosData", "qnc", "", "the NG-RAN is not asked to notify", true⟩,
  ⟨"QosData", "reflectiveQos", "true", "the QoS information is reflective", false⟩, ⟨"QosData", "reflectiveQos", "false", "the QoS information is not reflective", false⟩,
  ⟨"QosData", "reflectiveQos", "", "the QoS information is not reflective", true⟩, ⟨"QosData", "defQosFlowIndication", "true", "the PCC rule is always bound to the QoS flow of the default QoS rule", false⟩,
  ⟨"QosData", "defQosFlowIndication", "false", "the PCC rule is not tied to the QoS flow of the default QoS rule", false⟩, ⟨"QosData", "defQosFlowIndication", "", "the PCC rule is not tied to the QoS flow of the default QoS rule", true⟩,
  ⟨"TrafficControlData", "flowStatus", "ENABLED", "the flow may pass in both directions", false⟩, ⟨"TrafficControlData", "flowStatus", "ENABLED-UPLINK", "the flow may pass in uplink only", false⟩,
  ⟨"TrafficControlData", "flowStatus", "ENABLED-DOWNLINK", "the flow may pass in downlink only", false⟩, ⟨"TrafficControlData", "flowStatus", "DISABLED", "the flow may not pass", false⟩,
  ⟨"TrafficControlData", "flowStatus", "", "the flow may pass in both directions", true⟩, ⟨"TrafficControlData", "muteNotif", "true", "the start and the stop of the application are not notified", false⟩,
  ⟨"TrafficControlData", "muteNotif", "false", "the start and the stop of the application are notified", false⟩, ⟨"TrafficControlData", "muteNotif", "", "the start and the stop of the application are notified", true⟩,
  ⟨"TrafficControlData", "traffCorreInd", "true", "the traffic should be correlated", false⟩, ⟨"TrafficControlData", "traffCorreInd", "false", "the traffic is not correlated", false⟩,
  ⟨"TrafficControlData", "traffCorreInd", "", "the traffic is not correlated", true⟩, ⟨"TrafficControlData", "simConnInd", "true", "the connectivity over both PSAs should be kept for a while", false⟩,
  ⟨"TrafficControlData", "simConnInd", "false", "the connectivity over both PSAs is not kept", false⟩, ⟨"TrafficControlData", "simConnInd", "", "the connectivity over both PSAs is not kept", true⟩,
  ⟨"TrafficControlData", "n6DelayInd", "true", "the N6 delay has to be considered", false⟩, ⟨"TrafficControlData", "n6DelayInd", "false", "the N6 delay need not be considered", false⟩,
  ⟨"TrafficControlData", "n6DelayInd", "", "the N6 delay need not be considered", false⟩, ⟨"TrafficControlData", "mulAccCtrl", "ALLOWED", "the multicast flow is allowed", false⟩,
  ⟨"TrafficControlData", "mulAccCtrl", "NOT_ALLOWED", "the multicast flow is not allowed", false⟩, ⟨"TrafficControlData", "mulAccCtrl", "", "the multicast flow is not allowed", true⟩,
  ⟨"TrafficControlData", "candDnaiInd", "true", "the candidate DNAIs have to be reported", false⟩, ⟨"TrafficControlData", "candDnaiInd", "false", "the candidate DNAIs need not be reported", false⟩,
  ⟨"TrafficControlData", "candDnaiInd", "", "the candidate DNAIs need not be reported", false⟩, ⟨"TrafficControlData", "datEndMarkInd", "true", "the end of a data burst is marked", false⟩,
  ⟨"TrafficControlData", "datEndMarkInd", "false", "the end of a data burst is not marked", false⟩, ⟨"TrafficControlData", "datEndMarkInd", "", "the end of a data burst is not marked", false⟩,
  ⟨"TrafficControlData", "datBurstSizeInd", "true", "marking the size of the downlink bursts is supported", false⟩, ⟨"TrafficControlData", "datBurstSizeInd", "false", "marking the size of the downlink bursts is not supported", false⟩,
  ⟨"TrafficControlData", "datBurstSizeInd", "", "marking the size of the downlink bursts is not supported", false⟩, ⟨"TrafficControlData", "timetoNextBurstInd", "true", "the time to the next downlink burst is supported", false⟩,
  ⟨"TrafficControlData", "timetoNextBurstInd", "false", "the time to the next downlink burst is not supported", false⟩, ⟨"TrafficControlData", "timetoNextBurstInd", "", "the time to the next downlink burst is not supported", false⟩,
  ⟨"ChargingData", "offline", "true", "offline charging applies to the PCC rule", false⟩, ⟨"ChargingData", "offline", "false", "offline charging does not apply to the PCC rule", false⟩,
  ⟨"ChargingData", "online", "true", "online charging applies to the PCC rule", false⟩, ⟨"ChargingData", "online", "false", "online charging does not apply to the PCC rule", false⟩,
  ⟨"ChargingData", "sdfHandl", "true", "the flow may start before the answer to the credit request", false⟩, ⟨"ChargingData", "sdfHandl", "false", "the flow waits for the answer to the credit request", false⟩,
  ⟨"ChargingData", "sdfHandl", "", "the flow waits for the answer to the credit request", false⟩, ⟨"RedirectInformation", "redirectEnabled", "true", "the redirection is enabled", false⟩,
  ⟨"RedirectInformation", "redirectEnabled", "false", "the redirection is disabled", false⟩, ⟨"FlowInformation", "packetFilterUsage", "true", "the packet filters are sent to the UE", false⟩,
  ⟨"FlowInformation", "packetFilterUsage", "false", "the packet filters are not sent to the UE", false⟩, ⟨"FlowInformation", "packetFilterUsage", "", "the packet filters are not sent to the UE", true⟩,
  ⟨"UpPathChgEvent", "afAckInd", "true", "an acknowledgement of the AF is expected", false⟩, ⟨"UpPathChgEvent", "afAckInd", "false", "no acknowledgement of the AF is expected", false⟩,
  ⟨"UpPathChgEvent", "afAckInd", "", "no acknowledgement of the AF is expected", false⟩, ⟨"QosMonitoringData", "directNotifInd", "true", "the UPF is asked to notify the local NEF or the AF directly", false⟩]

/-! ## Features -/

/-- The features of the API, each with its number in the mask of `suppFeat`. -/
def policyFeatures : List (Nat × String) := [
  (1, "TSC"), (2, "ResShare"), (3, "3GPP-PS-Data-Off"), (4, "ADC"), (5, "UMC"), (6, "NetLoc"), (7, "RAN-NAS-Cause"), (8, "ProvAFsignalFlow"), (9, "PCSCF-Restoration-Enhancement"), (10, "PRA"), (11, "RuleVersioning"),
  (12, "SponsoredConnectivity"), (13, "RAN-Support-Info"), (14, "PolicyUpdateWhenUESuspends"), (15, "AccessTypeCondition"), (16, "MultiIpv6AddrPrefix"), (17, "SessionRuleErrorHandling"), (18, "AF_Charging_Identifier"), (19, "ATSSS"),
  (20, "PendingTransaction"), (21, "URLLC"), (22, "MacAddressRange"), (23, "WWC"), (24, "QosMonitoring"), (25, "AuthorizationWithRequiredQoS"), (26, "EnhancedBackgroundDataTransfer"), (27, "DN-Authorization"), (28, "PDUSessionRelCause"),
  (29, "SamePcf"), (30, "ADCmultiRedirection"), (31, "RespBasedSessionRel"), (32, "TimeSensitiveNetworking"), (33, "EMDBV"), (34, "DNNSelectionMode"), (35, "EPSFallbackReport"), (36, "PolicyDecisionErrorHandling"),
  (37, "DDNEventPolicyControl"), (38, "ReallocationOfCredit"), (39, "BDTPolicyRenegotiation"), (40, "ExtPolicyDecisionErrorHandling"), (41, "ImmediateTermination"), (42, "AggregatedUELocChanges"), (43, "ES3XX"),
  (44, "GroupIdListChange"), (45, "DisableUENotification"), (46, "OfflineChOnly"), (47, "Dual-Connectivity-redundant-UP-paths"), (48, "DDNEventPolicyControl2"), (49, "VPLMN-QoS-Control"), (50, "2G3GIWK"),
  (51, "TimeSensitiveCommunication"), (52, "AF_latency"), (53, "SatBackhaulCategoryChg"), (54, "CHFsetSupport"), (55, "EnATSSS"), (56, "MPSforDTS"), (57, "RoutingInfoRemoval"), (58, "ePRA"), (59, "AMInfluence"), (60, "PvsSupport"),
  (61, "EneNA"), (62, "BIUMR"), (63, "EASIPreplacement"), (64, "ExposureToEAS"), (65, "SimultConnectivity"), (66, "SGWRest"), (67, "ReleaseToReactivate"), (68, "EASDiscovery"), (69, "AccNetChargId_String"), (70, "WLAN_Location"),
  (71, "PackFiltAllocPrecedence"), (72, "SatBackhaulCategoryChg_v2"), (73, "PacketDelayFailureReport"), (74, "AltQoSProfilesSupportReport"), (75, "Ext2PolicyDecisionErrorHandling"), (76, "UEUnreachable"), (77, "EnTSCAC"),
  (78, "MTU_Size"), (79, "EnSatBackhaulCatChg"), (80, "SFC"), (81, "EpsUrsp"), (82, "CommonEASDNAI"), (83, "UnlimitedMultiIpv6Prefix"), (84, "NscSupportedFeatures"), (85, "URSPEnforcement"), (86, "VBCforIMS"), (87, "ExposureToTSC"),
  (88, "NetSliceRepl"), (89, "SessQoSModEnforcementFailure"), (90, "HR-SBO"), (91, "EnATSSS_v2"), (92, "NetSliceUsageCtrl"), (93, "VPLMN-5QIPrioLevel"), (94, "PDUSetHandling"), (95, "EnQoSMon"), (96, "PowerSaving"), (97, "L4S"),
  (98, "UPEAS"), (99, "QoSMonCapRepo"), (100, "LocalOffloading"), (101, "TraffRouteReqOutcome"), (102, "EnATSSS_v3"), (103, "EnEpsUrsp"), (104, "MpxMedia"), (105, "N6DelayMeasurement"), (106, "Non3gppDevice"), (107, "TrafficCharChange"),
  (108, "HeaderHandling"), (109, "UeSatUeComm"), (110, "ExtQoSR19"), (111, "SimConnFailure"), (112, "CHFGroupID"), (113, "EnQoSMon_v2"), (114, "MultiModaIId"), (115, "OnPathN6MediaInfo"), (116, "RuleVersioning_Ext"), (117, "2G3GIWK_2"),
  (118, "DDN_failure_SMPolicy_creation"), (119, "CnHealthMonitor")]
/-- The data types that only exist with a feature, as Table 5.6.1-1 says: with one of these at least. Where the text writes PRA, ePRA does too. `ReportingFrequency` serves the measurement of traffic parameters as well, which belongs to PowerSaving. -/
def typeFeatures : List (List String × List String) := [
  (["5GSmCause", "EpsRanNasRelCause", "RanNasRelCause"], ["RAN-NAS-Cause"]), (["AdditionalAccessInfo", "ApplicationDescriptor", "AtsssCapability", "MaPduIndication", "SteeringFunctionality", "SteeringMode", "SteerModeValue"], ["ATSSS"]),
  (["AccuUsageReport", "RequestedUsageData", "UsageMonitoringData"], ["UMC"]), (["AtsssCapabilityExt"], ["EnATSSS_v3"]), (["AfSigProtocol"], ["ProvAFsignalFlow"]),
  (["AppDetectionInfo", "RedirectAddressType", "RedirectInformation"], ["ADC"]), (["BatOffsetInfoPcc"], ["EnTSCAC"]),
  (["BridgeManagementContainer", "PortManagementContainer", "TsnBridgeInfo", "TsnPortNumber"], ["TimeSensitiveNetworking"]), (["CalleeInfo", "CallInfo"], ["VBCforIMS"]),
  (["DownlinkDataNotificationControl", "NotificationControlIndication"], ["DDNEventPolicyControl"]), (["DownlinkDataNotificationControlRm"], ["DDNEventPolicyControl2"]), (["IpMulticastAddressInfo", "MulticastAccessControl"], ["WWC"]),
  (["L4sSupportInfo"], ["L4S"]), (["NetLocAccessSupport"], ["NetLoc"]), (["Non3gppDeviceInfo", "PortRange", "UserPlaneAddress"], ["Non3gppDevice"]), (["NwdafData"], ["EneNA"]),
  (["PduSessionRelCause"], ["PDUSessionRelCause", "ImmediateTermination"]), (["PolicyDecisionFailureCode"], ["PolicyDecisionErrorHandling"]),
  (["QosMonitoringData", "QosMonitoringReport", "RequestedQosMonitoringParameter"], ["QosMonitoring"]), (["QosMonitoringParamType"], ["EnQoSMon"]), (["ReportingFrequency"], ["QosMonitoring", "PowerSaving"]),
  (["SessionRuleFailureCode", "SessionRuleReport"], ["SessionRuleErrorHandling"]), (["SgsnAddress"], ["2G3GIWK"]), (["SimConnFailEvent"], ["SimConnFailure"]), (["SliceUsgCtrlInfo"], ["NetSliceUsageCtrl"]),
  (["SteerModeIndicator", "ThresholdValue"], ["EnATSSS"]), (["TrafficParaData", "TrafficParameterMeas"], ["PowerSaving"]), (["TraffRouteReqOutcomeEvent"], ["TraffRouteReqOutcome"]), (["TransportMode"], ["EnATSSS_v2"]),
  (["UePolicyContainer"], ["EpsUrsp"]), (["UeReachabilityStatus"], ["UEUnreachable"]), (["UpPathChgEvent"], ["TSC", "UeSatUeComm"]), (["UrspEnforcementInfo"], ["URSPEnforcement"])]
/-- The attributes that only exist with a feature, as the last column of the table of each type says: with one of these at least. `PRA` stands for both features on presence reporting areas, and `CHFGroup` is read as `CHFGroupID`. -/
def attributeFeatures : List (String × List String × List String) := [
  ("SmPolicyContextData", ["dnnSelMode"], ["DNNSelectionMode"]), ("SmPolicyContextData", ["addAccessInfo", "maPduInd", "atsssCapab"], ["ATSSS"]), ("SmPolicyContextData", ["authProfIndex"], ["DN-Authorization"]),
  ("SmPolicyContextData", ["vplmnQos"], ["VPLMN-QoS-Control"]), ("SmPolicyContextData", ["3gppPsDataOffStatus"], ["3GPP-PS-Data-Off"]), ("SmPolicyContextData", ["altSliceInfo"], ["NetSliceRepl"]),
  ("SmPolicyContextData", ["atsssCapabs"], ["EnATSSS_v3"]), ("SmPolicyContextData", ["satBackhaulCategory"], ["SatBackhaulCategoryChg"]), ("SmPolicyContextData", ["pcfUeInfo"], ["AMInfluence"]),
  ("SmPolicyContextData", ["pvsInfo", "onboardInd"], ["PvsSupport"]), ("SmPolicyContextData", ["nwdafDatas"], ["EneNA"]), ("SmPolicyContextData", ["urspEnfInfo", "sscMode", "ueReqDnn", "ueReqPduSessionType"], ["URSPEnforcement"]),
  ("SmPolicyContextData", ["hrsboInd"], ["HR-SBO"]), ("SmPolicyContextData", ["locOffloadInd"], ["LocalOffloading"]), ("SmPolicyContextData", ["uePolFailReport"], ["EpsUrsp"]), ("SmPolicyContextData", ["urspProvSuppInd"], ["EnEpsUrsp"]),
  ("SmPolicyContextData", ["mpxMediaInd"], ["MpxMedia"]), ("SmPolicyContextData", ["trafficDescriptors"], ["DDN_failure_SMPolicy_creation"]),
  ("SmPolicyUpdateContextData", ["addAccessInfo", "relAccessInfo", "maPduInd", "atsssCapab"], ["ATSSS"]), ("SmPolicyUpdateContextData", ["authProfIndex"], ["DN-Authorization"]),
  ("SmPolicyUpdateContextData", ["vplmnQos", "vplmnQosNotApp"], ["VPLMN-QoS-Control"]), ("SmPolicyUpdateContextData", ["accuUsageReports"], ["UMC"]), ("SmPolicyUpdateContextData", ["3gppPsDataOffStatus"], ["3GPP-PS-Data-Off"]),
  ("SmPolicyUpdateContextData", ["appDetectionInfos"], ["ADC"]), ("SmPolicyUpdateContextData", ["sessRuleReports"], ["SessionRuleErrorHandling"]), ("SmPolicyUpdateContextData", ["qosMonReports"], ["QosMonitoring"]),
  ("SmPolicyUpdateContextData", ["qosMonDatRateReps", "qosMonCongReps"], ["EnQoSMon"]), ("SmPolicyUpdateContextData", ["repPraInfos"], ["PRA", "ePRA"]),
  ("SmPolicyUpdateContextData", ["addIpv6AddrPrefixes", "addRelIpv6AddrPrefixes"], ["MultiIpv6AddrPrefix"]), ("SmPolicyUpdateContextData", ["multiIpv6Prefixes", "multiRelIpv6Prefixes"], ["UnlimitedMultiIpv6Prefix"]),
  ("SmPolicyUpdateContextData", ["tsnBridgeInfo", "tsnBridgeManCont", "tsnPortManContDstt", "tsnPortManContNwtts"], ["TimeSensitiveNetworking"]), ("SmPolicyUpdateContextData", ["tscNotifUri", "tscNotifCorreId"], ["ExposureToTSC"]),
  ("SmPolicyUpdateContextData", ["atsssCapabs"], ["EnATSSS_v3"]), ("SmPolicyUpdateContextData", ["mulAddrInfos"], ["WWC"]), ("SmPolicyUpdateContextData", ["policyDecFailureReports"], ["PolicyDecisionErrorHandling"]),
  ("SmPolicyUpdateContextData", ["invalidPolicyDecs"], ["ExtPolicyDecisionErrorHandling"]), ("SmPolicyUpdateContextData", ["trafficDescriptors", "typesOfNotif"], ["DDNEventPolicyControl"]),
  ("SmPolicyUpdateContextData", ["pccRuleId"], ["DDNEventPolicyControl2"]), ("SmPolicyUpdateContextData", ["interGrpIds"], ["GroupIdListChange"]), ("SmPolicyUpdateContextData", ["satBackhaulCategory"], ["SatBackhaulCategoryChg"]),
  ("SmPolicyUpdateContextData", ["pcfUeInfo"], ["AMInfluence"]), ("SmPolicyUpdateContextData", ["nwdafDatas"], ["EneNA"]), ("SmPolicyUpdateContextData", ["anGwStatus"], ["SGWRest"]),
  ("SmPolicyUpdateContextData", ["uePolCont", "uePolFailReport"], ["EpsUrsp"]), ("SmPolicyUpdateContextData", ["urspEnfInfo", "sscMode", "ueReqDnn", "ueReqPduSessionType"], ["URSPEnforcement"]),
  ("SmPolicyUpdateContextData", ["l4sReports"], ["L4S"]), ("SmPolicyUpdateContextData", ["altSliceInfo"], ["NetSliceRepl"]), ("SmPolicyUpdateContextData", ["batOffsetInfo"], ["EnTSCAC"]),
  ("SmPolicyUpdateContextData", ["hrsboInd"], ["HR-SBO"]), ("SmPolicyUpdateContextData", ["ueReachStatus", "retryAfter"], ["UEUnreachable"]), ("SmPolicyUpdateContextData", ["qosMonCapRepos"], ["QoSMonCapRepo"]),
  ("SmPolicyUpdateContextData", ["n3gDevInfos"], ["Non3gppDevice"]), ("SmPolicyUpdateContextData", ["servSatId"], ["UeSatUeComm"]),
  ("SmPolicyDeleteData", ["userLocationInfo", "ueTimeZone", "userLocationInfoTime"], ["RAN-NAS-Cause", "NetLoc"]), ("SmPolicyDeleteData", ["servingNetwork"], ["NetLoc"]), ("SmPolicyDeleteData", ["ranNasRelCauses"], ["RAN-NAS-Cause"]),
  ("SmPolicyDeleteData", ["accuUsageReports"], ["UMC"]), ("SmPolicyDeleteData", ["pduSessRelCause"], ["PDUSessionRelCause", "ImmediateTermination"]), ("SmPolicyDeleteData", ["servSatId"], ["UeSatUeComm"]),
  ("UeCampingRep", ["netLocAccSupp"], ["NetLoc"]), ("UeCampingRep", ["satBackhaulCategory"], ["SatBackhaulCategoryChg_v2"]), ("UeCampingRep", ["urspEnfInfo", "sscMode", "ueReqDnn", "ueReqPduSessionType"], ["URSPEnforcement"]),
  ("UeCampingRep", ["sessionRecovStatus"], ["CnHealthMonitor"]), ("ServingNfIdentity", ["sgsnAddr"], ["2G3GIWK"]), ("AccNetChId", ["accNetChargId"], ["AccNetChargId_String"]), ("TsnBridgeInfo", ["mtuIpv4", "mtuIpv6"], ["MTU_Size"]),
  ("RuleReport", ["contVers"], ["RuleVersioning"]), ("RuleReport", ["retryAfter"], ["UEUnreachable"]), ("RuleReport", ["ranNasRelCauses"], ["RAN-NAS-Cause"]), ("RuleReport", ["altQosParamId"], ["AuthorizationWithRequiredQoS"]),
  ("RanNasRelCause", ["ngApCause", "5gMmCause", "5gSmCause", "epsCause"], ["RAN-NAS-Cause"]), ("QosNotificationControlInfo", ["contVer"], ["RuleVersioning"]), ("QosNotificationControlInfo", ["extContVers"], ["RuleVersioning_Ext"]),
  ("QosNotificationControlInfo", ["altQosParamId"], ["AuthorizationWithRequiredQoS"]), ("QosNotificationControlInfo", ["altQosNotSuppInd"], ["AltQoSProfilesSupportReport"]),
  ("PartialSuccessReport", ["sessRuleReports"], ["SessionRuleErrorHandling"]), ("PartialSuccessReport", ["policyDecFailureReports"], ["PolicyDecisionErrorHandling"]),
  ("PartialSuccessReport", ["invalidPolicyDecs"], ["ExtPolicyDecisionErrorHandling"]), ("ErrorReport", ["sessRuleReports"], ["SessionRuleErrorHandling"]), ("ErrorReport", ["polDecFailureReports"], ["PolicyDecisionErrorHandling"]),
  ("ErrorReport", ["invalidPolicyDecs"], ["ExtPolicyDecisionErrorHandling"]), ("QosMonitoringReport", ["ulCongInfo", "dlCongInfo", "ulDataRate", "dlDataRate"], ["EnQoSMon"]),
  ("QosMonitoringReport", ["pdmf"], ["PacketDelayFailureReport"]), ("SmPolicyDecision", ["chfGroupId"], ["CHFGroupID"]), ("SmPolicyDecision", ["umDecs", "lastReqUsageData"], ["UMC"]),
  ("SmPolicyDecision", ["qosMonDecs"], ["QosMonitoring"]), ("SmPolicyDecision", ["offlineChOnly"], ["OfflineChOnly"]), ("SmPolicyDecision", ["pcscfRestIndication"], ["PCSCF-Restoration-Enhancement"]),
  ("SmPolicyDecision", ["praInfos"], ["PRA", "ePRA"]), ("SmPolicyDecision", ["qosMonCapRepoTypes"], ["QoSMonCapRepo"]), ("SmPolicyDecision", ["relCause"], ["RespBasedSessionRel"]),
  ("SmPolicyDecision", ["tsnBridgeManCont", "tsnPortManContDstt", "tsnPortManContNwtts"], ["TimeSensitiveNetworking"]), ("SmPolicyDecision", ["tscNotifUri", "tscNotifCorreId"], ["ExposureToTSC"]),
  ("SmPolicyDecision", ["redSessIndication"], ["Dual-Connectivity-redundant-UP-paths"]), ("SmPolicyDecision", ["uePolCont"], ["EpsUrsp"]), ("SmPolicyDecision", ["vplmnOffloadInfos", "vplmnDlAmbr"], ["HR-SBO"]),
  ("SmPolicyDecision", ["locOffloadInfos"], ["LocalOffloading"]), ("SmPolicyDecision", ["sliceUsgCtrlInfo"], ["NetSliceUsageCtrl"]), ("SmPolicyDecision", ["sessionRecovStatus"], ["CnHealthMonitor"]), ("PccRule", ["appId"], ["ADC"]),
  ("PccRule", ["appDescriptor", "refChgN3gData"], ["ATSSS"]), ("PccRule", ["contVer"], ["RuleVersioning"]), ("PccRule", ["afSigProtocol"], ["ProvAFsignalFlow"]), ("PccRule", ["appReloc"], ["TSC"]),
  ("PccRule", ["easRedisInd"], ["EASDiscovery"]), ("PccRule", ["addrPreserInd"], ["URLLC"]), ("PccRule", ["refAltQosParams"], ["AuthorizationWithRequiredQoS"]), ("PccRule", ["refUmData"], ["UMC"]),
  ("PccRule", ["refUmN3gData"], ["UMC", "ATSSS"]), ("PccRule", ["refQosMon"], ["QosMonitoring"]), ("PccRule", ["protoDescDl"], ["PDUSetHandling", "PowerSaving", "TrafficCharChange", "OnPathN6MediaInfo"]),
  ("PccRule", ["protoDescUl"], ["PDUSetHandling"]), ("PccRule", ["tscaiInputUl", "tscaiInputDl"], ["TimeSensitiveNetworking"]), ("PccRule", ["tscaiTimeDom"], ["TimeSensitiveCommunication"]),
  ("PccRule", ["capBatAdaptation"], ["EnTSCAC"]), ("PccRule", ["ddNotifCtrl"], ["DDNEventPolicyControl"]), ("PccRule", ["ddNotifCtrl2"], ["DDNEventPolicyControl2"]), ("PccRule", ["disUeNotif"], ["DisableUENotification"]),
  ("PccRule", ["packFiltAllPrec"], ["PackFiltAllocPrecedence"]), ("PccRule", ["nscSuppFeats"], ["NscSupportedFeatures"]), ("PccRule", ["callInfo"], ["VBCforIMS"]), ("PccRule", ["traffParaData"], ["PowerSaving"]),
  ("PccRule", ["multiModalId"], ["MultiModaIId"]), ("PccRule", ["expTranInd"], ["TrafficCharChange"]), ("PccRule", ["ulBrRecInd"], ["ExtQoSR19"]), ("SessionRule", ["refUmData"], ["UMC"]),
  ("SessionRule", ["refUmN3gData"], ["UMC", "ATSSS"]), ("ConditionData", ["accessType", "ratType"], ["AccessTypeCondition"]), ("QosData", ["sharingKeyDl", "sharingKeyUl"], ["ResShare"]),
  ("QosData", ["maxPacketLossRateDl", "maxPacketLossRateUl"], ["RAN-Support-Info"]), ("QosData", ["extMaxDataBurstVol"], ["EMDBV"]), ("QosData", ["packetDelayBudget", "packetErrorRate"], ["AuthorizationWithRequiredQoS"]),
  ("QosData", ["pduSetQosDl", "pduSetQosUl"], ["PDUSetHandling"]), ("AuthorizedDefaultQos", ["extMaxDataBurstVol"], ["EMDBV"]), ("QosCharacteristics", ["extMaxDataBurstVol"], ["EMDBV"]), ("TrafficControlData", ["l4sInd"], ["L4S"]),
  ("TrafficControlData", ["redirectInfo", "muteNotif"], ["ADC"]), ("TrafficControlData", ["addRedirectInfo"], ["ADCmultiRedirection"]), ("TrafficControlData", ["trafficSteeringPolIdDl", "trafficSteeringPolIdUl", "routeToLocs"], ["TSC"]),
  ("TrafficControlData", ["metadata"], ["SFC"]), ("TrafficControlData", ["maxAllowedUpLat"], ["AF_latency"]), ("TrafficControlData", ["easIpReplaceInfos"], ["EASIPreplacement"]),
  ("TrafficControlData", ["tfcCorreInfo", "candDnaiInd"], ["CommonEASDNAI"]), ("TrafficControlData", ["simConnInd", "simConnTerm"], ["SimultConnectivity"]), ("TrafficControlData", ["n6DelayInd"], ["N6DelayMeasurement"]),
  ("TrafficControlData", ["upPathChgEvent"], ["TSC", "UeSatUeComm"]), ("TrafficControlData", ["outcomeEvent"], ["TraffRouteReqOutcome"]), ("TrafficControlData", ["simConnFailEvent"], ["SimConnFailure"]),
  ("TrafficControlData", ["steerFun", "steerModeDl", "steerModeUl"], ["ATSSS"]), ("TrafficControlData", ["transMode"], ["EnATSSS_v2"]), ("TrafficControlData", ["mulAccCtrl"], ["WWC"]),
  ("TrafficControlData", ["datEndMarkInd"], ["PowerSaving"]), ("TrafficControlData", ["datBurstSizeInd", "timetoNextBurstInd"], ["TrafficCharChange"]), ("TrafficControlData", ["payloadHdrReq"], ["HeaderHandling"]),
  ("TrafficControlData", ["onPathN6SigInfo"], ["OnPathN6MediaInfo"]), ("ChargingData", ["sponsorId", "appSvcProvId"], ["SponsoredConnectivity"]), ("ChargingData", ["afChargId"], ["AF_Charging_Identifier"]),
  ("FlowInformation", ["mpxMediaUlInfos", "mpxMediaDlInfos"], ["MpxMedia"]), ("UpPathChgEvent", ["afAckInd"], ["URLLC"]), ("SteeringMode", ["thresValue", "steerModeInd"], ["EnATSSS"]), ("SteeringMode", ["primary"], ["EnATSSS_v2"]),
  ("QosMonitoringData", ["qosMonParamType", "conThreshDl", "conThreshUl", "avrgWndw", "repThreshDatRateDl", "repThreshDatRateUl"], ["EnQoSMon"]), ("QosMonitoringData", ["directNotifInd"], ["ExposureToEAS", "EnQoSMon"]),
  ("QosMonitoringData", ["avlBitrateUlThrs", "avlBitrateDlThrs"], ["EnQoSMon_v2"]), ("QosMonitoringData", ["dataCollAppId"], ["UPEAS"])]
/-- The values of enumerations that only exist with a feature. -/
def valueFeatures : List (String × List String × List String) := [
  ("PolicyControlRequestTrigger", ["US_RE"], ["UMC"]), ("PolicyControlRequestTrigger", ["APP_STA", "APP_STO"], ["ADC"]), ("PolicyControlRequestTrigger", ["AN_INFO"], ["NetLoc"]),
  ("PolicyControlRequestTrigger", ["PS_DA_OFF"], ["3GPP-PS-Data-Off"]), ("PolicyControlRequestTrigger", ["REALLO_OF_CREDIT"], ["ReallocationOfCredit"]), ("PolicyControlRequestTrigger", ["PRA_CH"], ["PRA", "ePRA"]),
  ("PolicyControlRequestTrigger", ["RES_RELEASE"], ["RAN-NAS-Cause"]), ("PolicyControlRequestTrigger", ["UE_STATUS_RESUME"], ["PolicyUpdateWhenUESuspends"]), ("PolicyControlRequestTrigger", ["AUTH_PROF_CH"], ["DN-Authorization"]),
  ("PolicyControlRequestTrigger", ["TSN_BRIDGE_INFO"], ["TimeSensitiveNetworking"]), ("PolicyControlRequestTrigger", ["QOS_MONITORING"], ["QosMonitoring"]), ("PolicyControlRequestTrigger", ["QOS_MON_CAP_REPO"], ["QoSMonCapRepo"]),
  ("PolicyControlRequestTrigger", ["USER_LOCATION_CH"], ["AggregatedUELocChanges"]), ("PolicyControlRequestTrigger", ["EPS_FALLBACK"], ["EPSFallbackReport"]), ("PolicyControlRequestTrigger", ["MA_PDU"], ["ATSSS"]),
  ("PolicyControlRequestTrigger", ["5G_RG_JOIN", "5G_RG_LEAVE"], ["WWC"]), ("PolicyControlRequestTrigger", ["DDN_FAILURE", "DDN_DELIVERY_STATUS"], ["DDNEventPolicyControl"]),
  ("PolicyControlRequestTrigger", ["GROUP_ID_LIST_CHG"], ["GroupIdListChange"]), ("PolicyControlRequestTrigger", ["DDN_FAILURE_CANCELLATION", "DDN_DELIVERY_STATUS_CANCELLATION"], ["DDNEventPolicyControl2"]),
  ("PolicyControlRequestTrigger", ["VPLMN_QOS_CH"], ["VPLMN-QoS-Control"]), ("PolicyControlRequestTrigger", ["SUCC_QOS_UPDATE"], ["MPSforDTS"]), ("PolicyControlRequestTrigger", ["SAT_CATEGORY_CHG"], ["SatBackhaulCategoryChg"]),
  ("PolicyControlRequestTrigger", ["PCF_UE_NOTIF_IND"], ["AMInfluence"]), ("PolicyControlRequestTrigger", ["NWDAF_DATA_CHG"], ["EneNA"]), ("PolicyControlRequestTrigger", ["UE_POL_CONT_IND"], ["EpsUrsp"]),
  ("PolicyControlRequestTrigger", ["URSP_ENFORCEMENT_INFO"], ["URSPEnforcement"]), ("PolicyControlRequestTrigger", ["HR_SBO_IND_CHG"], ["HR-SBO"]), ("PolicyControlRequestTrigger", ["L4S_SUPP"], ["L4S"]),
  ("PolicyControlRequestTrigger", ["NET_SLICE_REPL"], ["NetSliceRepl"]), ("PolicyControlRequestTrigger", ["BAT_OFFSET_INFO"], ["EnTSCAC"]), ("PolicyControlRequestTrigger", ["UE_REACH_STATUS_CH"], ["UEUnreachable"]),
  ("PolicyControlRequestTrigger", ["N3G_DEV_INFO"], ["Non3gppDevice"]), ("RequestedRuleDataType", ["EPS_FALLBACK"], ["EPSFallbackReport"]), ("RequestedRuleDataType", ["UE_SAT_INFO"], ["UeSatUeComm"]),
  ("FailureCode", ["APP_ID_ERR", "MISS_REDI_SER_ADDR", "MUTE_CHG_NOT_ALLOWED"], ["ADC"]), ("FailureCode", ["UE_TEMPORARILY_UNAVAILABLE"], ["UEUnreachable"]), ("FailureCode", ["UE_STA_SUSP"], ["PolicyUpdateWhenUESuspends"]),
  ("FailureCode", ["TRAFFIC_STEERING_ERROR", "DNAI_STEERING_ERROR"], ["TSC"]), ("FailureCode", ["AN_GW_FAILE"], ["SGWRest"]), ("FailureCode", ["PACKET_FILTER_TFT_ALLOCATION_EXCEEDED"], ["PackFiltAllocPrecedence"]),
  ("AfSigProtocol", ["NO_INFORMATION", "SIP"], ["ProvAFsignalFlow"]), ("FailureCause", ["RULE_PERMANENT_ERROR", "RULE_TEMPORARY_ERROR"], ["SessionRuleErrorHandling"]), ("FailureCause", ["POL_DEC_ERROR"], ["PolicyDecisionErrorHandling"]),
  ("SessionRuleFailureCode", ["INCORRECT_UM"], ["UMC"]), ("SessionRuleFailureCode", ["UE_STA_SUSP"], ["PolicyUpdateWhenUESuspends"]), ("SessionRuleFailureCode", ["AN_GW_FAILED"], ["SGWRest"]),
  ("SessionRuleFailureCode", ["DEFAULT_QOS_MODIFICATION_FAILURE", "SESSION_AMBR_MODIFICATION_FAILURE"], ["SessQoSModEnforcementFailure"]), ("SteeringFunctionality", ["MPQUIC"], ["EnATSSS_v2"]),
  ("SteeringFunctionality", ["MPQUIC_IP", "MPQUIC_E"], ["EnATSSS_v3"]), ("SteerModeValue", ["ACTIVE_STANDBY", "LOAD_BALANCING", "SMALLEST_DELAY", "PRIORITY_BASED"], ["ATSSS"]), ("SteerModeValue", ["REDUNDANT"], ["EnATSSS_v2"]),
  ("MulticastAccessControl", ["ALLOWED", "NOT_ALLOWED"], ["WWC"]), ("RequestedQosMonitoringParameter", ["DOWNLINK_DATA_RATE", "UPLINK_DATA_RATE", "DOWNLINK_CONGESTION", "UPLINK_CONGESTION"], ["EnQoSMon"]),
  ("RequestedQosMonitoringParameter", ["DOWNLINK_AVAILABLE_BITRATE", "UPLINK_AVAILABLE_BITRATE"], ["EnQoSMon_v2"]), ("SmPolicyAssociationReleaseCause", ["VALIDATION_CONDITION_NOT_MET"], ["EnhancedBackgroundDataTransfer"]),
  ("SmPolicyAssociationReleaseCause", ["REACTIVATION_REQUESTED"], ["ReleaseToReactivate"]), ("PduSessionRelCause", ["PS_TO_CS_HO"], ["PDUSessionRelCause"]), ("PduSessionRelCause", ["RULE_ERROR"], ["ImmediateTermination"]),
  ("AtsssCapability", ["MPQUIC_ATSSS_LL", "MPQUIC_ATSSS_LL_WITH_ASMODE_UL", "MPQUIC_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL", "MPQUIC_ATSSS_LL_WITH_ASMODE_DLUL", "MPTCP_MPQUIC_ATSSS_LL", "MPTCP_MPQUIC_ATSSS_LL_WITH_ASMODE_UL", "MPTCP_MPQUIC_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL", "MPTCP_MPQUIC_ATSSS_LL_WITH_ASMODE_DLUL"], ["EnATSSS_v2"]),
  ("NetLocAccessSupport", ["UE_SAT_NOT_SUPPORTED"], ["UeSatUeComm"]), ("PolicyDecisionFailureCode", ["USA_MON_DECS_ERR"], ["UMC"]), ("PolicyDecisionFailureCode", ["POLICY_PARAM_ERR"], ["ExtPolicyDecisionErrorHandling"]),
  ("QosMonitoringParamType", ["AVAILABLE_BITRATE"], ["EnQoSMon_v2"])]
/-- The values of an attribute of a common type, or of a type of 29.514, that only exist with a feature. -/
def attributeValueFeatures : List (String × String × List String × List String) :=
  ["SmPolicyContextData", "SmPolicyUpdateContextData", "UeCampingRep"].map (fun t => (t, "satBackhaulCategory", ["DYNAMIC_GEO", "DYNAMIC_MEO", "DYNAMIC_LEO", "DYNAMIC_OTHER_SAT"], ["EnSatBackhaulCatChg"])) ++
  [("QosNotificationControlInfo", "notifType", ["NOT_GUARANTEED_DL", "NOT_GUARANTEED_UL"], ["ExtQoSR19"])]

/-! Every feature, type, attribute and value of these tables exists. -/
example : (typeFeatures.flatMap (·.2) ++ attributeFeatures.flatMap (·.2.2) ++ valueFeatures.flatMap (·.2.2) ++ attributeValueFeatures.flatMap (·.2.2.2)).all (policyFeatures.map (·.2)).contains = true := by decide +kernel
example : (typeFeatures.flatMap (·.1)).all policyBook.names.contains = true := by decide +kernel
example : attributeFeatures.all (fun (t, l, _) => l.all ((rowsIn policyBook.objects t).map (·.name)).contains) = true := by decide +kernel
example : valueFeatures.all (fun (t, l, _) => (policyBook.enumerations.find? (·.name == t)).any fun e => l.all (e.values.map (·.1)).contains) = true := by decide +kernel
example : (reportMeanings ++ ruleMeanings ++ dataMeanings).all (fun m => ((rowsIn policyBook.objects m.type).map (·.name)).contains m.field) = true := by decide +kernel

end FiveG.SmPolicy
