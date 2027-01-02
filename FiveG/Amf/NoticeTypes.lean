import FiveG.Amf.Conditions

/-! The structured data types of the communication service of the AMF: what is subscribed to and what is notified (29.518 6.1.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. The circumstances are written with the words of `FiveG/Amf/Conditions.lean`; an attribute with a feature in the column on applicability has it among the circumstances that call for it. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (has saysTrue gives lists feature notSo)

def noticeTypes : List CommonType := [
  ⟨"SubscriptionData", "6.1.6.2.2", [
    need "amfStatusUri" (one "Uri") "where changes of the status of the AMF are notified",
    { name := "guamiList", form := (many "Guami"), says := "the GUAMIs of the AMF whose status is subscribed to", needed := [["the subscription is for certain GUAMIs of the AMF"]], barred := [("the subscription is for every GUAMI of the AMF", true)] }], []⟩,
  ⟨"AmfStatusChangeNotification", "6.1.6.2.3", [
    need "amfStatusInfoList" (many "AmfStatusInfo") "what changed in the status of the AMF"], []⟩,
  ⟨"AmfStatusInfo", "6.1.6.2.4", [
    need "guamiList" (many "Guami") "the GUAMIs whose status changed", need "statusChange" (one "StatusChange") "the new status of these GUAMIs",
    cond "targetAmfRemoval" (one "AmfName") "the name of the AMF that takes over after a planned removal" [["the AMF is removed as planned, without UDSF"]],
    cond "targetAmfFailure" (one "AmfName") "the name of the AMF that takes over after a failure" [["the AMF recovers from a failure by itself, without UDSF"]]], []⟩,
  ⟨"NonUeN2InfoSubscriptionCreateData", "6.1.6.2.10", [
    cond "globalRanNodeList" (many "GlobalRanNodeId") "the RAN nodes whose N2 information is subscribed to" [["the subscription is for the N2 information of certain RAN nodes"]],
    cond "anTypeList" (many "AccessType") "the access types of the networks whose N2 information is subscribed to" [[notSo (has "globalRanNodeList"), "the subscription is for the N2 information of a certain access network"]],
    need "n2InformationClass" (one "N2InformationClass") "the class of N2 information to notify", need "n2NotifyCallbackUri" (one "Uri") "where the N2 information is notified",
    { name := "nfId", form := (one "NfInstanceId"), says := "the network function instance that subscribes", needed := [[gives "NRPPa" "n2InformationClass"], [gives "TSS" "n2InformationClass"]], wanted := [[gives "PWS" "n2InformationClass", severalBroadcastCentres]], offered := [[gives "PWS" "n2InformationClass"]] },
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]], free "notifCorrelationId" words "the correlation identity of the notifications"], []⟩,
  ⟨"NonUeN2InfoSubscriptionCreatedData", "6.1.6.2.11", [
    need "n2NotifySubscriptionId" words "the identity that the AMF gave to the subscription",
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    free "n2InformationClass" (one "N2InformationClass") "the class of N2 information that was subscribed to"], []⟩,
  ⟨"UeN1N2InfoSubscriptionCreateData", "6.1.6.2.12", [
    cond "n2InformationClass" (one "N2InformationClass") "the class of N2 information to notify" [[subscribesToN2]], cond "n2NotifyCallbackUri" (one "Uri") "where the N2 information is notified" [[subscribesToN2]],
    cond "n1MessageClass" (one "N1MessageClass") "the class of N1 messages to notify" [[subscribesToN1]], cond "n1NotifyCallbackUri" (one "Uri") "where the N1 messages are notified" [[subscribesToN1]],
    cond "nfId" (one "NfInstanceId") "the network function instance that handles the NRPPa or LPP data" [[gives "NRPPa" "n2InformationClass"], [gives "LPP" "n1MessageClass"]],
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    cond "oldGuami" (one "Guami") "the GUAMI of the AMF that served the UE" [[plannedRemoval]]], []⟩,
  ⟨"UeN1N2InfoSubscriptionCreatedData", "6.1.6.2.13", [
    need "n1n2NotifySubscriptionId" words "the identity that the AMF gave to the subscription",
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]]], []⟩,
  ⟨"N2InformationNotification", "6.1.6.2.14", [
    need "n2NotifySubscriptionId" words "the identity of the subscription", cond "n2InfoContainer" (one "N2InfoContainer") "the N2 information" [[notSo n2Handover]],
    cond "toReleaseSessionList" (many "PduSessionId") "the PDU sessions whose slices are no longer available" [[n2Handover, slicesAreLost]],
    cond "lcsCorrelationId" (one "CorrelationID") "the LCS correlation identity of the message transfer" [["an LCS correlation identity was received in the message transfer"]],
    { name := "notifyReason", form := (one "N2InfoNotifyReason"), says := "why the AMF notifies", optional := true, needed := [[notSo (has "n2InfoContainer")]] },
    cond "smfChangeInfoList" (many "SmfChangeInfo") "what became of the I-SMF or V-SMF of the PDU sessions" [[feature "DTSSA", n2Handover, smfChanges]],
    cond "ranNodeId" (one "GlobalRanNodeId") "the RAN node that sent the message" [[plannedRemovalWithUdsf], ["the notification is part of the location service procedure"]],
    cond "initialAmfName" (one "AmfName") "the name of the initial AMF" [[plannedRemovalWithUdsf]],
    cond "anN2IPv4Addr" (one "Ipv4Addr") "the IPv4 address of the access network on N2" [[plannedRemovalWithUdsf, "the N2 interface of the access network has an IPv4 address"]],
    cond "anN2IPv6Addr" (one "Ipv6Addr") "the IPv6 address of the access network on N2" [[plannedRemovalWithUdsf, "the N2 interface of the access network has an IPv6 address"]],
    { name := "guami", form := (one "Guami"), says := "the GUAMI that serves the UE", optional := true, needed := [["the notification is part of a location services procedure"]] },
    cond "notifySourceNgRan" .flagValue "whether the source NG-RAN is to be told of the success of the handover" [["it is an N2 based DAPS handover between NG-RAN nodes", "the target NG-RAN node asked in its Handover Notify to tell the source"]],
    free "notifCorrelationId" words "the correlation identity of the subscription",
    cond "toReleaseSessionInfo" (many "ReleaseSessionInfo") "the PDU sessions to release, each group with its cause" [["a handover is going on", sessionsAreLost]]], []⟩,
  ⟨"N1MessageNotification", "6.1.6.2.16", [
    cond "n1NotifySubscriptionId" words "the identity of the subscription" [["the notification rests on a subscription to N1 messages", notSo "the initial AMF forwards a NAS message to the target AMF in an AMF re-allocation"]],
    need "n1MessageContainer" (one "N1MessageContainer") "the N1 message and its class", offer "lcsCorrelationId" (one "CorrelationID") "the LCS correlation identity" [[forLcs], [forPru]],
    cond "registrationCtxtContainer" (one "RegistrationContextContainer") "the registration context" [["the N1 message is of the class 5GMM", isAvailable "registrationCtxtContainer"]],
    offer "newLmfIdentification" (one "LMFIdentification") "the LMF that the AMF selected anew" [["the AMF selected a new LMF"]],
    { name := "guami", form := (one "Guami"), says := "the GUAMI that serves the UE", optional := true, needed := [["the notification is part of a UE assisted or UE based positioning procedure"], ["the notification is part of an LCS event report, a report in RRC INACTIVE state, a cancellation or an invocation of periodic or triggered location"]] },
    cond "cIoT5GSOptimisation" .flagValue "whether the UE used the Control Plane CIoT 5GS Optimisation with nothing pending at the AMF" [["the N1 message is of the class LPP or LCS", "the N1 message came with the Control Plane CIoT 5GS Optimisation"]],
    offer "ecgi" (one "Ecgi") "the E-UTRAN cell that serves the UE" [[forLcs]], offer "ncgi" (one "Ncgi") "the NR cell that serves the UE or the PRU" [[forLcs], [forPru]],
    offer "tai" (one "Tai") "the tracking area that serves the PRU" [[forPru]],
    { name := "supi", form := (one "Supi"), says := "the SUPI of the UE or of the PRU", optional := true, needed := [["the N1 message is of the class LCS", "any LMF is used by default in the deferred procedure for a location asked for by the network"], ["the N1 message is of the class UPP-CM"]], offered := [[forPru]] },
    offer "pruInd" (one "PruInd") "whether the UE may serve as a PRU" [[forPru]]], []⟩,
  ⟨"N1N2MsgTxfrFailureNotification", "6.1.6.2.30", [
    need "cause" (one "N1N2MessageTransferCause") "why the transfer failed", need "n1n2MsgDataUri" (.either (one "Uri") (.such isDummyUri)) "the URI that the Location header gave in the answer to the transfer that failed",
    offer "retryAfter" (one "Uinteger") "for how many seconds no new transfer is to be sent" [[asksToWait]],
    offer "maxWaitingTime" (one "DurationSec") "in how many seconds at most the UE is expected to be reachable" [["extended buffering was allowed in the transfer request", "the paging failed"]]], []⟩,
  ⟨"N2InfoNotificationRspData", "6.1.6.2.54", [
    cond "secRatDataUsageList" (many "N2SmInformation") "the reports on the data usage of the secondary RAT for each PDU session" [["the source AMF answers the target AMF in an N2 based handover between NG-RAN nodes", "data on the usage of the secondary RAT are available for a PDU session"]]], []⟩]

end FiveG.Amf
