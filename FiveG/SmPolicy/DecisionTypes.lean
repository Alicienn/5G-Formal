import FiveG.SmPolicy.Conditions

/-! The structured data types of the session policy control service: what the PCF sends: the decision, the PCC rules, the session rules and what goes with them (29.512 5.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. Where the annex with the OpenAPI file lets a value be null, the form is `orNull`. The circumstances are written with the words of `FiveG/SmPolicy/Conditions.lean`. -/
namespace FiveG.SmPolicy
open FiveG.CommonData

def decisionTypes : List CommonType := [
  ⟨"SmPolicyControl", "5.6.2.2", [
    need "context" (one "SmPolicyContextData") "what the SMF gave to ask for the policies", need "policy" (one "SmPolicyDecision") "the policies that the PCF authorized"], []⟩,
  ⟨"SmPolicyDecision", "5.6.2.4", [
    free "sessRules" (.mapFrom words (orNull (one "SessionRule"))) "the session rules by their identity", free "pccRules" (orNull (.mapFrom words (orNull (one "PccRule")))) "the PCC rules by their identity",
    free "qosDecs" (.mapFrom words (orNull (one "QosData"))) "the QoS decisions by their identity", free "chgDecs" (orNull (.mapFrom words (orNull (one "ChargingData")))) "the charging decisions by their identity",
    { name := "chargingInfo", form := one "ChargingInformation", says := "the addresses of the charging function", optional := true, barred := [(inUpdateAnswer, true), (inNotice, true)] },
    { name := "chfGroupId", form := one "NfGroupId", says := "the CHF group", optional := true, barred := [(inUpdateAnswer, true), (inNotice, true)] },
    free "traffContDecs" (.mapFrom words (orNull (one "TrafficControlData"))) "the traffic control decisions by their identity",
    free "umDecs" (orNull (.mapFrom words (orNull (one "UsageMonitoringData")))) "the usage monitoring decisions by their identity",
    free "qosChars" (.mapFrom words (one "QosCharacteristics")) "the characteristics of the 5QIs that are neither standardized nor preconfigured, by 5QI",
    free "qosMonDecs" (orNull (.mapFrom words (orNull (one "QosMonitoringData")))) "the QoS monitoring decisions by their identity",
    free "reflectiveQoSTimer" (one "DurationSec") "how long a QoS rule that the UE derived for reflective QoS lives",
    { name := "offline", form := .flagValue, says := "whether offline charging applies to the PDU session", optional := true, barred := [(inUpdateAnswer, true), (inNotice, true)] },
    { name := "online", form := .flagValue, says := "whether online charging applies to the PDU session", optional := true, barred := [(inUpdateAnswer, true), (inNotice, true)] },
    { name := "offlineChOnly", form := .flagValue, says := "whether the PDU session never has online charging", optional := true, barred := [(inUpdateAnswer, true), (inNotice, true)] },
    free "conds" (orNull (.mapFrom words (orNull (one "ConditionData")))) "the condition data by their identity", free "revalidationTime" (one "DateTime") "the time before which the SMF asks again for PCC rules",
    free "pcscfRestIndication" .flagValue "whether P-CSCF restoration is asked for", free "policyCtrlReqTriggers" (orNull (many "PolicyControlRequestTrigger")) "the policy control request triggers to which the PCF subscribes",
    free "lastReqRuleData" (many "RequestedRuleData") "the rule data that the PCF asked for last", free "lastReqUsageData" (one "RequestedUsageData") "the usage monitoring instances for which the PCF asks for the accumulated usage",
    free "praInfos" (orNull (.mapFrom words (one "PresenceInfoRm"))) "the presence reporting areas by their identity",
    { name := "ipv4Index", form := one "IpIndex", says := "how the IPv4 address is allocated", barred := [(inUpdateAnswer, true), (inNotice, true)] },
    { name := "ipv6Index", form := one "IpIndex", says := "how the IPv6 address is allocated", barred := [(inUpdateAnswer, true), (inNotice, true)] },
    cond "qosMonCapRepoTypes" (many "NotifCapType") "the kinds of QoS monitoring capability to report" [[lists "QOS_MON_CAP_REPO" "policyCtrlReqTriggers"]], free "qosFlowUsage" (one "QosFlowUsage") "what the default QoS flow is used for",
    free "relCause" (one "SmPolicyAssociationReleaseCause") "why the PCF asks to end the policy association",
    { name := "suppFeat", form := one "SupportedFeatures", says := "the features that both sides support", barred := [("features have to be negotiated", false)] },
    free "tsnBridgeManCont" (one "BridgeManagementContainer") "the management information of the TSC user plane node", free "tsnPortManContDstt" (one "PortManagementContainer") "the management information of the DS-TT port",
    free "tsnPortManContNwtts" (many "PortManagementContainer") "the management information of NW-TT ports", free "tscNotifUri" (one "Uri") "where the TSCTSF or TSN AF receives the TSC management information",
    cond "tscNotifCorreId" words "the correlation identity of the notifications of TSC management information" [[has "tscNotifUri"]],
    { name := "redSessIndication", form := .flagValue, says := "whether the PDU session is redundant from end to end", optional := true, barred := [(inUpdateAnswer, true), (inNotice, true)] },
    { name := "uePolCont", form := one "UePolicyContainer", says := "the policy container for the UE", optional := true, barred := [(withEpc, false)] },
    free "vplmnOffloadInfos" (orNull (many "VplmnOffloadingInfo")) "the offloading policies of the VPLMN", free "vplmnDlAmbr" (one "VplmnDlAmbr") "the downlink session AMBR for the traffic offloaded in the VPLMN",
    free "locOffloadInfos" (orNull (many "LocalOffloadingManagementInfo")) "the policies of local offloading management", free "sliceUsgCtrlInfo" (one "SliceUsgCtrlInfo") "the information that controls the use of the network slice",
    free "sessionRecovStatus" (one "PcSessionRecoveryStatus") "that the session has to be restored"], []⟩,
  ⟨"SmPolicyNotification", "5.6.2.5", [
    need "resourceUri" (one "Uri") "the URI of the policy resource concerned", need "smPolicyDecision" (one "SmPolicyDecision") "the decision of the PCF"], []⟩,
  ⟨"TerminationNotification", "5.6.2.21", [
    need "resourceUri" (one "Uri") "the URI of the policy resource concerned", need "cause" (one "SmPolicyAssociationReleaseCause") "why the PCF asks to end the policy association"], []⟩,
  ⟨"PccRule", "5.6.2.6", [
    loose "flowInfos" (many "FlowInformation") "the packet filters of the Ethernet or IP flows", loose "appId" words "the identity of the application detection filter of the UPF",
    cond "appDescriptor" (one "ApplicationDescriptor") "the application descriptor of the ATSSS rule" [["the PDU session is an MA PDU session", has "appId"]],
    free "contVer" (one "ContentVersion") "the version of the content of the PCC rule", need "pccRuleId" words "the identity of the PCC rule",
    { name := "precedence", form := one "Uinteger", says := "the place of the PCC rule in the order in which the rules of the session apply", optional := true, needed := [[has "flowInfos", firstTime]] },
    free "afSigProtocol" (orNull (one "AfSigProtocol")) "the signalling protocol between the UE and the AF", free "appReloc" .flagValue "whether the application stays where it is once its location is selected",
    free "easRedisInd" .flagValue "whether the EAS has to be discovered again", free "addrPreserInd" (orNull .flagValue) "whether the IP address of the UE should be preserved",
    free "refQosData" (.listFrom 1 (some 1) words) "the QoS decision of the PCC rule", free "refAltQosParams" (.listFrom 1 none words) "the alternative sets of QoS parameters, the preferred one first",
    free "refTcData" (.listFrom 1 (some 1) words) "the traffic control decision of the PCC rule", free "refChgData" (orNull (.listFrom 1 (some 1) words)) "the charging decision of the PCC rule",
    free "refChgN3gData" (orNull (.listFrom 1 (some 1) words)) "the charging decision of the PCC rule for non-3GPP access", free "refUmData" (orNull (.listFrom 1 (some 1) words)) "the usage monitoring decision of the PCC rule",
    free "refUmN3gData" (orNull (.listFrom 1 (some 1) words)) "the usage monitoring decision of the PCC rule for non-3GPP access", free "refCondData" (orNull words) "the condition data of the PCC rule",
    free "refQosMon" (orNull (.listFrom 1 none words)) "the QoS monitoring decisions of the PCC rule", free "protoDescDl" (one "ProtocolDescription") "the protocol of the downlink media",
    free "protoDescUl" (one "ProtocolDescription") "the protocol of the uplink media", free "tscaiInputUl" (one "TscaiInputContainer") "the TSCAI input for the uplink traffic",
    free "tscaiInputDl" (one "TscaiInputContainer") "the TSCAI input for the downlink traffic", free "tscaiTimeDom" (one "Uinteger") "the (g)PTP domain of the AF",
    free "capBatAdaptation" .flagValue "whether the AF can adjust when it sends its bursts",
    { name := "ddNotifCtrl", form := one "DownlinkDataNotificationControl", says := "the control of the notifications about downlink data", optional := true, barred := [(feature "DDNEventPolicyControl2", true)] },
    free "ddNotifCtrl2" (one "DownlinkDataNotificationControlRm") "the control of the notifications about downlink data, which may be removed",
    free "disUeNotif" (orNull .flagValue) "whether the UE is not told of changed QoS flow parameters",
    cond "packFiltAllPrec" (one "Uinteger") "the order in which TFT packet filters are allocated to PCC rules" [[feature "PackFiltAllocPrecedence", firstTime]],
    free "nscSuppFeats" (.mapFrom words (one "SupportedFeatures")) "the features that the consumer supports, by service", free "callInfo" (orNull (one "CallInfo")) "the caller and the callee",
    free "traffParaData" (one "TrafficParaData") "the measurement of traffic parameters", free "multiModalId" (one "MultiModalId") "the multi-modal service",
    free "expTranInd" (orNull .flagValue) "whether expedited transfer is enabled for the downlink traffic", free "ulBrRecInd" (orNull .flagValue) "whether the recommendation of an uplink bit rate by the RAN is supported"], []⟩,
  ⟨"SessionRule", "5.6.2.7", [
    cond "authSessAmbr" (one "Ambr") "the authorized session AMBR" [[firstTime, "the SMF gave subsDefQos and subsSessAmbr to the PCF"]],
    cond "authDefQos" (one "AuthorizedDefaultQos") "the authorized default QoS" [[firstTime, "the SMF gave subsDefQos and subsSessAmbr to the PCF"]], need "sessRuleId" words "the identity of the session rule",
    free "refUmData" (orNull words) "the usage monitoring decision of the session rule", free "refCondData" (orNull words) "the condition data of the session rule",
    free "refUmN3gData" (orNull words) "the usage monitoring decision of the session rule for non-3GPP access"], []⟩,
  ⟨"ConditionData", "5.6.2.9", [
    need "condId" words "the identity of the condition data", free "activationTime" (one "DateTimeRm") "when the decision becomes active",
    { name := "deactivationTime", form := one "DateTimeRm", says := "when the decision stops being active", optional := true, barred := [("it conditions a PCC rule", false)] },
    free "accessType" (one "AccessType") "the access type on which the session AMBR is enforced", free "ratType" (one "RatType") "the RAT type on which the session AMBR is enforced"], []⟩,
  ⟨"ChargingInformation", "5.6.2.17", [
    need "primaryChfAddress" (one "Uri") "the root of the URIs of the primary CHF instance",
    { name := "secondaryChfAddress", form := one "Uri", says := "the root of the URIs of the secondary CHF instance", optional := true, needed := [[notSo (feature "CHFsetSupport")]] },
    cond "primaryChfSetId" (one "NfSetId") "the CHF set of the primary CHF instance" [["the PCF knows the CHF set of the primary CHF instance"]],
    cond "primaryChfInstanceId" (one "NfInstanceId") "the identity of the primary CHF instance" [["the PCF knows the identity of the primary CHF instance"]],
    { name := "secondaryChfSetId", form := one "NfSetId", says := "the CHF set of the secondary CHF instance", optional := true, needed := [["the PCF knows the CHF set of the secondary CHF instance", notSo (feature "CHFsetSupport")]] },
    { name := "secondaryChfInstanceId", form := one "NfInstanceId", says := "the identity of the secondary CHF instance", optional := true, needed := [["the PCF knows the identity of the secondary CHF instance", notSo (feature "CHFsetSupport")]] }], []⟩,
  ⟨"RequestedRuleData", "5.6.2.24", [
    need "refPccRuleIds" (.listFrom 1 none words) "the PCC rules concerned", need "reqData" (many "RequestedRuleDataType") "the kinds of data that are asked for"], []⟩,
  ⟨"RequestedUsageData", "5.6.2.25", [
    { name := "refUmIds", form := .listFrom 1 none words, says := "the usage monitoring instances for which usage is asked", barred := [(saysTrue "allUmIds", true)] },
    loose "allUmIds" .flagValue "whether the usage of all instances is asked for"], []⟩,
  ⟨"SliceUsgCtrlInfo", "5.6.2.59", [
    loose "pduSessInactivTimer" (one "DurationSecRm") "how long the PDU session may be inactive in the slice"], []⟩,
  ⟨"CallInfo", "5.6.2.54", [
    free "callingPartyAddrs" (.listFrom 1 none words) "the addresses of the caller", free "calleeInfo" (orNull (one "CalleeInfo")) "the callee"], []⟩,
  ⟨"CalleeInfo", "5.6.2.55", [
    free "calledPartyAddr" words "the address to which the SIP transaction is posted", free "requestPartyAddrs" (.listFrom 1 none words) "the addresses to which the SIP transaction was posted first",
    free "calledAssertIds" (.listFrom 1 none words) "the addresses of the party that was finally asserted"], []⟩,
  ⟨"DownlinkDataNotificationControl", "5.6.2.48", [
    need "notifCtrlInds" (many "NotificationControlIndication") "the events to notify", free "typesOfNotif" (many "DlDataDeliveryStatus") "the delivery statuses to notify"], []⟩,
  ⟨"DownlinkDataNotificationControlRm", "5.6.2.49", [
    need "notifCtrlInds" (orNull (many "NotificationControlIndication")) "the events to notify", free "typesOfNotif" (orNull (many "DlDataDeliveryStatus")) "the delivery statuses to notify"], []⟩]

end FiveG.SmPolicy
