import FiveG.Amf.Conditions

/-! The structured data types of the communication service of the AMF: what is asked and answered when messages are transferred to a UE or to the RAN (29.518 6.1.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. The circumstances are written with the words of `FiveG/Amf/Conditions.lean`; an attribute with a feature in the column on applicability has it among the circumstances that call for it. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (has saysTrue gives lists feature notSo)

def transferTypes : List CommonType := [
  ⟨"N2InformationTransferReqData", "6.1.6.2.9", [
    cond "taiList" (many "Tai") "the tracking areas to reach" [["the N2 information is for the nodes of certain tracking areas"]],
    cond "ratSelector" (one "RatSelector") "whether only ng-eNBs or only gNBs are to be reached" [["the N2 information is for ng-eNBs only, or for gNBs only"]],
    cond "globalRanNodeList" (many "GlobalRanNodeId") "the RAN nodes to reach" [["the N2 information is for certain RAN nodes"]], need "n2Information" (one "N2InfoContainer") "the N2 information to send",
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]]], []⟩,
  ⟨"N2InformationTransferRspData", "6.1.6.2.33", [
    need "result" (one "N2InformationTransferResult") "what came of the N2 information transfer",
    { name := "nrppaRspPerNgranList", form := (many "NrppaRspPerNgran"), says := "the failures of the NRPPa transfer at NG-RAN nodes", offered := [[askedClass "NRPPa", gives "PARTIAL_N2_INFO_TRANSFER" "result"]] },
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    cond "pwsRspData" (one "PWSResponseData") "the answer on the warning message" [[askedClass "PWS"]],
    offer "tssRspPerNgranList" (.listFrom 1 (some 10) (one "TssRspPerNgran")) "the answers of NG-RAN nodes on the timing synchronisation status" [[askedClass "TSS"]]], []⟩,
  ⟨"N2InformationTransferError", "6.1.6.2.45", [
    need "error" (one "ProblemDetails") "what went wrong", cond "pwsErrorInfo" (one "PWSErrorData") "the error on the warning message" [[askedClass "PWS"]],
    offer "nrppaErrorInfo" (many "NrppaRspPerNgran") "the failures of the NRPPa transfer at NG-RAN nodes" [[askedClass "NRPPa"]]], []⟩,
  ⟨"N1MessageContainer", "6.1.6.2.17", [
    need "n1MessageClass" (one "N1MessageClass") "the class of the N1 message", need "n1MessageContent" (one "RefToBinaryData") "the binary part with the N1 message",
    { name := "nfId", form := (one "NfInstanceId"), says := "the network function instance that sends the N1 message", optional := true, needed := [[gives "LPP" "n1MessageClass"], [gives "LCS" "n1MessageClass"], [gives "UPP-CM" "n1MessageClass"]], wanted := [[gives "SM" "n1MessageClass"]] },
    free "serviceInstanceId" words "the service instance that sends the N1 message"], []⟩,
  ⟨"N1N2MessageTransferReqData", "6.1.6.2.18", [
    cond "n1MessageContainer" (one "N1MessageContainer") "the N1 message to transfer" [["an N1 message has to be transferred"]],
    cond "n2InfoContainer" (one "N2InfoContainer") "the N2 information to transfer" [["N2 information has to be transferred"]],
    cond "mtData" (one "RefToBinaryData") "the binary part with the mobile terminated data" [[feature "CIOT", "mobile terminated data have to be transferred"]],
    cond "skipInd" .flagValue "whether the N1 message is left out when the UE is idle" [[onlyWhenConnected]], free "lastMsgIndication" .flagValue "whether the message is the last one",
    offer "pduSessionId" (one "PduSessionId") "the PDU session of the message" [[ofClassSm]],
    offer "lcsCorrelationId" (one "CorrelationID") "the LCS correlation identity of the message" [[lppOrLcsMessage], [nrppaInformation]],
    cond "servingLMFIdentification" (one "LMFIdentification") "the LCS user plane connection between the UE and the LMF" [["the UE supports several LCS user plane connections", "the message is for an LCS positioning over the user plane"]],
    free "ppi" (one "Ppi") "the paging policy to apply", { name := "arp", form := (one "Arp"), says := "the allocation and retention priority of the PDU session", optional := true, barred := [(ofClassSm, false)] },
    { name := "5qi", form := (one "5Qi"), says := "the 5QI of the PDU session", optional := true, barred := [(ofClassSm, false)] }, free "n1n2FailureTxfNotifURI" (one "Uri") "where a failure of the transfer is notified",
    free "smfReallocationInd" .flagValue "whether the SMF is asked to be reallocated", free "areaOfValidity" (one "AreaOfValidity") "where the N2 information is valid",
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    cond "oldGuami" (one "Guami") "the GUAMI of the AMF that served the UE" [[plannedRemoval]],
    cond "maAcceptedInd" .flagValue "whether the PDU session is a multi-access one" [[feature "MAPDU", "a multi-access PDU session was accepted, or a single access one was upgraded to it"]],
    free "extBufSupport" .flagValue "whether extended buffering applies",
    { name := "targetAccess", form := (one "AccessType"), says := "the access over which the message is to go, or the old access", needed := [[bySmf, "the PDU session is a multi-access one"], [bySmf, "the N2 resources in the old access are released in a handover between 3GPP and non-3GPP access in one AMF"]], offered := [["an LMF sends the message"]] },
    { name := "nfId", form := (one "NfInstanceId"), says := "the network function instance that asks for the transfer", optional := true, wanted := [[bySmf, notSo (has "n1MessageContainer")]] },
    free "pruInd" .onlyTrue "that the LMF starts a positioning procedure towards a PRU",
    cond "pduSessionPrio" (one "PduSessionPriority") "the new priority of the PDU session" [[bySmf, "the priority of the PDU session has to change"]]], []⟩,
  ⟨"N1N2MessageTransferRspData", "6.1.6.2.19", [
    need "cause" (one "N1N2MessageTransferCause") "what came of the transfer", cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]]], []⟩,
  ⟨"N1N2MessageTransferError", "6.1.6.2.31", [
    need "error" (one "ProblemDetails") "what went wrong", free "errInfo" (one "N1N2MsgTxfrErrDetail") "more about the error"], []⟩,
  ⟨"N1N2MsgTxfrErrDetail", "6.1.6.2.32", [
    offer "retryAfter" (one "Uinteger") "in how many seconds the transfer may be tried again" [[asksToWait]],
    offer "highestPrioArp" (one "Arp") "the ARP of the QoS flow of highest priority for which the UE is paged" [["the error is HIGHER_PRIORITY_REQUEST_ONGOING"]],
    cond "maxWaitingTime" (one "DurationSec") "in how many seconds at most the UE is expected to be reachable" [["extended buffering was allowed in the transfer request", "the UE is not reachable because of the MICO mode or of extended idle mode DRX"]]], []⟩,
  ⟨"AreaOfValidity", "6.1.6.2.21", [
    need "taiList" (.listFrom 0 none (one "Tai")) "the tracking areas where the N2 information is valid", free "taiRangeList" (many "TaiRange") "the ranges of tracking areas where the N2 information is valid"], []⟩,
  ⟨"PWSResponseData", "6.1.6.2.46", [
    need "ngapMessageType" (one "Uinteger") "the NGAP procedure code of the message", need "serialNumber" (one "Uint16") "the serial number of the warning message",
    need "messageIdentifier" (.whole none none) "the identifier of the warning message", free "unknownTAIList" (many "Tai") "the tracking areas that are unknown",
    { name := "n2PwsSubMissInd", form := .onlyTrue, says := "that the subscription to the answers of the RAN is missing at the AMF", optional := true, wanted := [[ranAnswersExpected, "the AMF has no subscription to this N2 information"]] }], []⟩,
  ⟨"PWSErrorData", "6.1.6.2.47", [
    need "namfCause" (.whole (some 0) (some 15)) "the cause of the error that the AMF found"], []⟩,
  ⟨"NrppaRspPerNgran", "6.1.6.2.89", [
    need "ngranId" (one "GlobalRanNodeId") "the NG-RAN node", free "cause" (one "NrppaTransFailure") "the failure of the transfer to the NG-RAN node"], []⟩,
  ⟨"TssRspPerNgran", "6.1.6.2.86", [
    need "ngranId" (one "GlobalRanNodeId") "the NG-RAN node", free "ngranFailureInfo" (one "NgranFailureInfo") "the failure of the NG-RAN node",
    free "tssContainer" (one "N2InfoContent") "the N2 information on the timing synchronisation status"], []⟩]

end FiveG.Amf
