import FiveG.Smf.Conditions

/-! The structured data types of the PDU session service of the SMF: the QoS flows (29.502 6.1.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality; the bounds and the patterns are those of the OpenAPI file, and so are the flags that may only be true. The circumstances are written with the words of `FiveG/Smf/Conditions.lean`; an attribute that is called for and has a feature in the column on applicability has it among the circumstances. -/
namespace FiveG.Smf
open FiveG.CommonData
open FiveG.SmPolicy (has gives feature notSo)
open FiveG.Amf (homeRouted)

/-- The types for the QoS flows. -/
def flowItemTypes : List CommonType := [
  ⟨"QosFlowItem", "6.1.6.2.18", [
    need "qfi" (one "Qfi") "the QoS flow", free "cause" (one "Cause") "what happened to the QoS flow",
    { name := "currentQosProfileIndex", form := .whole (some 1) (some 8), says := "the alternative QoS profile that is fulfilled now", optional := true, barred := [(has "nullQoSProfileIndex", true)] },
    { name := "nullQoSProfileIndex", form := .flagValue, says := "that not even the lowest alternative QoS profile is fulfilled", needed := [[nothingFulfilled]], barred := [(has "currentQosProfileIndex", true)] },
    cond "ngApCause" (one "NgApCause") "the NGAP cause of the failure" [[withIsmf, isAvailable "ngApCause"], [homeRouted, isAvailable "ngApCause", policyForwards]]], []⟩,
  ⟨"QosFlowSetupItem", "6.1.6.2.19", [
    need "qfi" (one "Qfi") "the QoS flow", need "qosRules" (one "Bytes") "the QoS rules for the UE", free "protocDesc" (one "Bytes") "the protocol description for the UE",
    cond "ebi" (one "EpsBearerId") "the EPS bearer identity of the QoS flow" [["an EPS bearer identity is assigned to the QoS flow"]], free "qosFlowDescription" (one "Bytes") "the QoS flow description for the UE",
    free "qosFlowProfile" (one "QosFlowProfile") "the QoS of the flow", offer "associatedAnType" (one "QosFlowAccessType") "the access type of the QoS flow" [[maSession]],
    held "defaultQosRuleInd" .flagValue "whether the QoS flow has the default QoS rule", free "ecnMarkingCongestInfoReq" (one "EcnMarkingCongestionInfoReq") "whether ECN marking or the monitoring of congestion is asked for",
    free "transpLevelMarkInd" .onlyTrue "that transport level marking applies to the QoS flow"], []⟩,
  ⟨"QosFlowAddModifyRequestItem", "6.1.6.2.20", [
    need "qfi" (one "Qfi") "the QoS flow", cond "ebi" (one "EpsBearerId") "the EPS bearer identity of the QoS flow" [["the EPS bearer identity of the QoS flow is modified"]],
    free "qosRules" (one "Bytes") "the QoS rules for the UE", free "protocDesc" (one "Bytes") "the protocol description for the UE", free "qosFlowDescription" (one "Bytes") "the QoS flow description for the UE",
    free "qosFlowProfile" (one "QosFlowProfile") "the QoS of the flow", offer "associatedAnType" (one "QosFlowAccessType") "the access type of the QoS flow" [[maSession]],
    free "ecnMarkingCongestInfoReq" (one "EcnMarkingCongestionInfoReq") "whether ECN marking or the monitoring of congestion is asked for", free "tscaiUl" (one "TscAssistanceInformation") "the TSCAI parameters of the uplink",
    free "tscaiDl" (one "TscAssistanceInformation") "the TSCAI parameters of the downlink", free "transpLevelMarkInd" .onlyTrue "that transport level marking applies to the QoS flow"], []⟩,
  ⟨"QosFlowReleaseRequestItem", "6.1.6.2.21", [
    need "qfi" (one "Qfi") "the QoS flow", free "qosRules" (one "Bytes") "the QoS rules for the UE", free "qosFlowDescription" (one "Bytes") "the QoS flow description for the UE"], []⟩,
  ⟨"QosFlowProfile", "6.1.6.2.22", [
    need "5qi" (one "5Qi") "the 5QI of the QoS flow", loose "nonDynamic5Qi" (one "NonDynamic5Qi") "the QoS characteristics of a standardised or configured 5QI",
    loose "dynamic5Qi" (one "Dynamic5Qi") "the QoS characteristics of another 5QI", cond "arp" (one "Arp") "the priority of the QoS flow" [[flowEstablished]],
    cond "gbrQosFlowInfo" (one "GbrQosFlowInformation") "the bit rates of the GBR QoS flow" [[gbrFlow, flowEstablished], [gbrFlow, "the bit rates of the QoS flow are modified"]],
    offer "rqa" (one "ReflectiveQosAttribute") "whether reflective QoS may apply" [[notSo gbrFlow]],
    offer "additionalQosFlowInfo" (one "AdditionalQosFlowInfo") "that the traffic of the QoS flow comes more often" [[notSo gbrFlow]], free "qosMonitoringReq" (one "QosMonitoringReq") "which delays are measured",
    { name := "qosRepPeriod", form := one "DurationSec", says := "the period of the reports", optional := true, wanted := [["the monitoring of the QoS is required"]] },
    { name := "pduSetQosDl", form := one "PduSetQosPara", says := "the QoS of the PDU sets in the downlink", optional := true, wanted := [[feature "PDUSH", pduSetDl]] },
    { name := "pduSetQosUl", form := one "PduSetQosPara", says := "the QoS of the PDU sets in the uplink", optional := true, wanted := [[feature "PDUSH", "PDU sets are handled as such on the QoS flow in the uplink"]] },
    cond "dlPduSetMarkSupInd" .onlyTrue "that PDU sets are handled in the downlink without parameters" [[pduSetDl, notSo (has "pduSetQosDl")]],
    offer "multiModalId" (one "MultiModalId") "the multi-modal service of the QoS flow" [["the QoS flow belongs to a multi-modal service"]],
    free "ulBitrateAdaptInd" .flagValue "whether the NG-RAN may recommend an uplink bit rate", free "noQosMonPdWoN3DlTeid" .onlyTrue "that the state of the resources in the NG-RAN has to be reported"], []⟩,
  ⟨"GbrQosFlowInformation", "6.1.6.2.23", [
    need "maxFbrDl" (one "BitRate") "the maximum bit rate of the downlink", need "maxFbrUl" (one "BitRate") "the maximum bit rate of the uplink", need "guaFbrDl" (one "BitRate") "the guaranteed bit rate of the downlink",
    need "guaFbrUl" (one "BitRate") "the guaranteed bit rate of the uplink", free "notifControl" (one "NotificationControl") "whether the RAN notifies when the bit rates are missed or met again",
    free "maxPacketLossRateDl" (one "PacketLossRate") "the greatest packet loss rate of the downlink", free "maxPacketLossRateUl" (one "PacketLossRate") "the greatest packet loss rate of the uplink",
    free "alternativeQosProfileList" (.listFrom 0 none (one "AlternativeQosProfile")) "the alternative QoS profiles",
    free "availBitrateMonReq" (one "AvailableBitrateMonitoringRequest") "whether the monitoring of the available bit rate is asked for"], []⟩,
  ⟨"QosFlowNotifyItem", "6.1.6.2.24", [
    need "qfi" (one "Qfi") "the QoS flow", need "notificationCause" (one "NotificationCause") "whether the targets are missed or met",
    { name := "currentQosProfileIndex", form := .whole (some 1) (some 8), says := "the alternative QoS profile that is fulfilled now", optional := true, barred := [(has "nullQoSProfileIndex", true)] },
    { name := "nullQoSProfileIndex", form := .flagValue, says := "that not even the lowest alternative QoS profile is fulfilled", needed := [[nothingFulfilled]], barred := [(has "currentQosProfileIndex", true)] }], []⟩,
  ⟨"AlternativeQosProfile", "6.1.6.2.61", [
    need "index" (.whole (some 1) (some 8)) "the rank of the alternative QoS profile", free "guaFbrDl" (one "BitRate") "the guaranteed bit rate of the downlink",
    free "guaFbrUl" (one "BitRate") "the guaranteed bit rate of the uplink", free "packetDelayBudget" (one "PacketDelBudget") "the packet delay budget", free "packetErrRate" (one "PacketErrRate") "the packet error rate",
    offer "maxDataBurstVol" (.whole (some 1) (some 2000000)) "the maximum data burst volume" [[delayCritical]],
    cond "pduSetQosDl" (one "PduSetQosPara") "the QoS of the PDU sets in the downlink" [["the QoS profile has the delay budget and the error rate of PDU sets in the downlink"]],
    cond "pduSetQosUl" (one "PduSetQosPara") "the QoS of the PDU sets in the uplink" [["the QoS profile has the delay budget and the error rate of PDU sets in the uplink"]]], []⟩,
  ⟨"QosFlowTunnel", "6.1.6.2.67", [
    need "qfiList" (many "Qfi") "the QoS flows of the tunnel", need "tunnelInfo" (one "TunnelInfo") "the tunnel of the RAN"], []⟩,
  ⟨"EcnMarkingCongestionInfoReq", "6.1.6.2.75", [
    cond "ecnMarkingRanReq" (one "EcnMarkingReq") "which direction the NG-RAN marks" [[feature "EMECI", "ECN marking in the NG-RAN is asked for"]],
    cond "ecnMarkingUpfReq" (one "EcnMarkingReq") "which direction the UPF marks" [[feature "EMECI", monitorCongestion "so that the UPF marks with ECN"]],
    cond "congestionInfoReq" (one "CongestionInfoReq") "for which direction congestion is reported" [[feature "EMECI", monitorCongestion "for the exposure of network information"]]], []⟩,
  ⟨"EcnMarkingCongestionInfoStatus", "6.1.6.2.76", [
    need "qfi" (one "Qfi") "the QoS flow", need "activationStatus" (one "ActivationStatus") "whether the marking or the monitoring is active"], []⟩,
  ⟨"TscAssistanceInformation", "6.1.6.2.77", [
    free "periodicity" (one "Uint32") "the time between two bursts", free "n6JitterInformation" (one "N6JitterInformation") "the jitter of the downlink on N6"], []⟩,
  ⟨"N6JitterInformation", "6.1.6.2.78", [
    free "lowerJitterInfo" (one "Int32") "the lower bound of the downlink jitter", free "higherJitterInfo" (one "Int32") "the upper bound of the downlink jitter"], []⟩,
  ⟨"AvailableBitrateMonitoringRequest", "6.1.6.2.83", [
    need "availBitrateReq" (one "AvailableBitrateRequest") "which direction is monitored",
    cond "availBitrateUlThrs" (.listFrom 1 (some 8) (one "BitRate")) "the thresholds of the uplink" [[gives "UL" "availBitrateReq"], [gives "BOTH" "availBitrateReq"]],
    cond "availBitrateDlThrs" (.listFrom 1 (some 8) (one "BitRate")) "the thresholds of the downlink" [[gives "DL" "availBitrateReq"], [gives "BOTH" "availBitrateReq"]]], []⟩]

end FiveG.Smf
